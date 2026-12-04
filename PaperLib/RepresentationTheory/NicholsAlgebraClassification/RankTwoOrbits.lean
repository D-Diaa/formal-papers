module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoSteps
import Mathlib.Tactic.LinearCombination

/-!
# Sporadic Rank-2 Weyl Orbits

This file verifies closedness under `reflMatrix · 0` and `reflMatrix · 1` for the finite-order
sporadic rank-2 Weyl groupoid orbits arising from small patterns `[1, 1]`, `[1, 2]`, and `[1, 3, 1]`
over any characteristic-zero field.
-/

@[expose] public section

namespace NicholsAlgebra

section SporadicOrbits

variable {K : Type*} [Field K] [CharZero K]

/-! ### Reusable Closed Orbits for Patterns 1, 2, and 3 -/

/-- Super-`A_2` 3-chamber orbit `{(a, -1, a⁻¹), (-1, -1, a), (-1, a, a⁻¹)}`. -/
theorem orbit_superA2 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ a : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    {w : List (Fin 2)}
    (hw : rankTwoTriple (reflMatrixWord q₀ w) = (a, -1, a⁻¹) ∨
          rankTwoTriple (reflMatrixWord q₀ w) = (-1, -1, a) ∨
          rankTwoTriple (reflMatrixWord q₀ w) = (-1, a, a⁻¹)) : False := by
  let S : Set (K × K × K) := {(a, -1, a⁻¹), (-1, -1, a), (-1, a, a⁻¹)}
  have hmem : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q hfin hq ↦ by
      rcases hq with hq | hq | hq
      · refine ⟨Or.inl (step0_cartan1 hq hfin (mul_inv_cancel₀ ha0)), ?_⟩
        have h1 := step1_neg_one hq hfin (inv_ne_one.mpr ha1)
        refine Or.inr (Or.inl ?_)
        rw [h1]; ext <;> simp [inv_inv, inv_mul_cancel₀ ha0]
      · refine ⟨Or.inr (Or.inr ?_), Or.inl ?_⟩
        · have h0 := step0_neg_one hq hfin ha1
          rw [h0]; simp
        · have h1 := step1_neg_one hq hfin ha1
          rw [h1]; simp
      · refine ⟨Or.inr (Or.inl ?_), Or.inr (Or.inr (step1_cartan1 hq hfin (mul_inv_cancel₀ ha0)))⟩
        have h0 := step0_neg_one hq hfin (inv_ne_one.mpr ha1)
        rw [h0]; ext <;> simp [inv_inv, inv_mul_cancel₀ ha0]) hw
  rw [hpt₀] at hmem
  rcases hmem with h | h | h
  · exact not_mem_of_second_neg_one hζ h
  · exact not_mem_of_first_neg_one hζ h
  · exact not_mem_of_first_neg_one hζ h

/-- Orbit `2d-1` (`b = w`): `{(-1, w, -1), (-w, w, -w^2)}`. -/
theorem orbit_2d1 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ w : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, w, -1)) : False := by
  let S : Set (K × K × K) := {(-1, w, -1), (-w, w, -w ^ 2)}
  have hw_neg : -w ≠ 1 := fun h ↦ cubeRoot_ne_neg_one hw3 (by linear_combination -h)
  have hw2_neg : -w ^ 2 ≠ 1 := fun h ↦ cubeRoot_ne_neg_one hw3
    (by linear_combination -hw3 - w * h)
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q hfin hq ↦ by
      rcases hq with hq | hq
      · refine ⟨Or.inl (step0_cartan1 hq hfin (by norm_num)), Or.inr ?_⟩
        have h1 := step1_ord2 hq hfin hw3 hw1 neg_one_ne_one_of_charZero (by simpa using hw_neg)
        rw [h1]; ext <;> simp
      · refine ⟨Or.inr (step0_cartan1 hq hfin (by linear_combination hw3)), Or.inl ?_⟩
        have h1 := step1_ord2 hq hfin hw3 hw1 hw2_neg (by
          intro h; exact neg_one_ne_one_of_charZero (by linear_combination h + hw3))
        have hinv : (-w ^ 2)⁻¹ = -w := inv_eq_of_mul_eq_one_right (by linear_combination hw3)
        rw [h1, hinv]; refine Prod.ext ?_ (Prod.ext rfl ?_)
        · linear_combination -(w ^ 3 + 1) * hw3
        · linear_combination -hw3)
      (Or.inl hmem)
  rw [hpt₀] at h0
  rcases h0 with h | h
  · exact not_mem_of_first_neg_one hζ h
  · rcases Prod.mk.inj h with ⟨h1, h2⟩
    have h2' := (Prod.mk.inj h2).1
    have h0' : (2 : K) * w = 0 := by linear_combination h1 - h2'
    have hw0 : w = 0 := (mul_eq_zero.mp h0').resolve_left two_ne_zero
    exact absurd hw3 (by rw [hw0]; simp)

/-- Orbit `2d-2` (`b = w^2`): `{(-1, w, -w), (-1, w^2, -w^2)}`. -/
theorem orbit_2d2 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ w : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, w, -w)) : False := by
  let S : Set (K × K × K) := {(-1, w, -w), (-1, w ^ 2, -w ^ 2)}
  have hstep : ∀ u : K, u ^ 3 = 1 → u ≠ 1 → ∀ q : Matrix (Fin 2) (Fin 2) Kˣ,
      Module.Finite K (NicholsAlgebra (valMatrix q)) → rankTwoTriple q = (-1, u, -u) →
      rankTwoTriple (reflMatrix q 0) = (-1, u ^ 2, -u ^ 2) ∧
      rankTwoTriple (reflMatrix q 1) = (-1, u, -u) := by
    intro u hu3 hu1 q hfin hq
    have hne1 : -u ≠ 1 := fun h ↦ cubeRoot_ne_neg_one hu3 (by linear_combination -h)
    have hne2 : -u ^ 2 ≠ 1 := fun h ↦ cubeRoot_ne_neg_one hu3 (by linear_combination -hu3 - u * h)
    have hinv : (-u)⁻¹ = -u ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination hu3)
    refine ⟨?_, ?_⟩
    · rw [step0_neg_one hq hfin hne1, hinv]; ext <;> simp [sq]
    · rw [step1_ord2 hq hfin hu3 hu1 hne1 (by simpa [sq] using hne2), hinv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · linear_combination -hu3
      · rfl
      · linear_combination -u * hu3
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q hfin hq ↦ by
      rcases hq with hq | hq
      · have hs := hstep w hw3 hw1 q hfin hq
        exact ⟨Or.inr hs.1, Or.inl hs.2⟩
      · have hs := hstep (w ^ 2) (by linear_combination (w ^ 3 + 1) * hw3)
          (cubeRoot_sq_ne_one hw3 hw1) q hfin hq
        have hw4 : (w ^ 2) ^ 2 = w := by linear_combination w * hw3
        exact ⟨Or.inl (by simpa [hw4] using hs.1), Or.inr hs.2⟩)
      (Or.inl hmem)
  rw [hpt₀] at h0
  rcases h0 with h | h <;> exact not_mem_of_first_neg_one hζ h

/-- Orbit `2d-3` (`b = -w^2`): `{(-1, w, w), (-1, -w^2, w^2)}`. -/
theorem orbit_2d3 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ w : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, w, w)) : False := by
  let S : Set (K × K × K) := {(-1, w, w), (-1, -w ^ 2, w ^ 2)}
  have hinv1 : w⁻¹ = w ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination hw3)
  have hinv2 : (w ^ 2)⁻¹ = w := inv_eq_of_mul_eq_one_right (by linear_combination hw3)
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q hfin hq ↦ by
      rcases hq with hq | hq
      · refine ⟨Or.inr ?_, Or.inl (step1_cartan hq hfin (m := 2) (by linear_combination hw3)
          (fun j hj1 hj2 ↦ by
            interval_cases j
            · simpa using hw1
            · exact cubeRoot_sq_ne_one hw3 hw1))⟩
        rw [step0_neg_one hq hfin hw1, hinv1]; ext <;> simp [sq]
      · refine ⟨Or.inl ?_, Or.inr (step1_cartan hq hfin (m := 2)
          (by linear_combination (w ^ 3 + 1) * hw3) (fun j hj1 hj2 ↦ by
            interval_cases j
            · intro h; exact cubeRoot_ne_neg_one hw3 (by linear_combination -hw3 - w * h)
            · intro h
              exact cubeRoot_sq_ne_one hw3 hw1
                (by linear_combination -w ^ 2 * h + (w ^ 3 + 1) * hw3)))⟩
        rw [step0_neg_one hq hfin (cubeRoot_sq_ne_one hw3 hw1), hinv2]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination w * hw3
        · rfl)
      (Or.inl hmem)
  rw [hpt₀] at h0
  rcases h0 with h | h <;> exact not_mem_of_first_neg_one hζ h

/-- Orbit `2d-4` (`b^2 = -1`, `w^3 = 1, w ≠ 1`): 10-chamber orbit (5 pairs via `u ∈ {w, w^2}`).
Also covers `3B(i)` since `(-1, b, w * b)` is in this orbit! -/
theorem orbit_2d4 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ w b : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) (hb2 : b ^ 2 = -1) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, w, -w ^ 2 * b) ∨
            rankTwoTriple (reflMatrixWord q₀ word) = (-1, b, w * b)) : False := by
  let S : Set (K × K × K) :=
    { p | ∃ u : K, u ^ 3 = 1 ∧ u ≠ 1 ∧
      (p = (-1, u, -u ^ 2 * b) ∨ p = (-1, b, u * b) ∨ p = (u ^ 2, u, b) ∨
       p = (u ^ 2, -1, -u * b) ∨ p = (b, -1, u ^ 2 * b)) }
  have hb_not_pm_cube : ∀ s : K, s ^ 2 = 1 → ∀ u : K, u ^ 3 = 1 → s * u * b ≠ 1 := by
    intro s hs u hu h
    have h6 : (s * u * b) ^ 6 = -1 := by
      calc (s * u * b) ^ 6 = (s ^ 2) ^ 3 * (u ^ 3) ^ 2 * (b ^ 2) ^ 3 := by ring
        _ = 1 ^ 3 * 1 ^ 2 * (-1) ^ 3 := by rw [hs, hu, hb2]
        _ = -1 := by norm_num
    rw [h, one_pow] at h6
    exact neg_one_ne_one_of_charZero h6.symm
  have hb_ne1 : b ≠ 1 := by simpa using hb_not_pm_cube 1 (by norm_num) 1 (by norm_num)
  have hb_neg_ne1 : -b ≠ 1 := by simpa using hb_not_pm_cube (-1) (by norm_num) 1 (by norm_num)
  have hclosed : ∀ q : Matrix (Fin 2) (Fin 2) Kˣ,
      Module.Finite K (NicholsAlgebra (valMatrix q)) → rankTwoTriple q ∈ S →
      rankTwoTriple (reflMatrix q 0) ∈ S ∧ rankTwoTriple (reflMatrix q 1) ∈ S := by
    rintro q hfin ⟨u, hu3, hu1, hq⟩
    have hu2_3 : (u ^ 2) ^ 3 = 1 := by linear_combination (u ^ 3 + 1) * hu3
    have hu2_1 : u ^ 2 ≠ 1 := cubeRoot_sq_ne_one hu3 hu1
    have hu4 : u ^ 4 = u := by linear_combination u * hu3
    have hub_ne : u * b ≠ 1 := by simpa using hb_not_pm_cube 1 (by norm_num) u hu3
    have hu2b_ne : u ^ 2 * b ≠ 1 := by simpa using hb_not_pm_cube 1 (by norm_num) (u ^ 2) hu2_3
    have h_nub : -u * b ≠ 1 := by simpa using hb_not_pm_cube (-1) (by norm_num) u hu3
    have h_nu2b : -u ^ 2 * b ≠ 1 := by simpa using hb_not_pm_cube (-1) (by norm_num) (u ^ 2) hu2_3
    rcases hq with hq | hq | hq | hq | hq
    · -- (-1, u, -u^2 b)
      have hinv : (-u ^ 2 * b)⁻¹ = u * b :=
        inv_eq_of_mul_eq_one_right (by linear_combination -b ^ 2 * hu3 - hb2)
      refine ⟨⟨u, hu3, hu1, Or.inr (Or.inl ?_)⟩, ⟨u, hu3, hu1, Or.inr (Or.inr (Or.inl ?_))⟩⟩
      · rw [step0_neg_one hq hfin h_nu2b, hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination b * hu3
        · rfl
      · rw [step1_ord2 hq hfin hu3 hu1 h_nu2b (by
            rw [show u * (-u ^ 2 * b) = -u ^ 3 * b by ring, hu3]; simpa using hb_neg_ne1), hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -u ^ 2 * b ^ 2 * hu3 - u ^ 2 * hb2
        · rfl
        · linear_combination b * hu3
    · -- (-1, b, u b)
      have hinv : (u * b)⁻¹ = -u ^ 2 * b :=
        inv_eq_of_mul_eq_one_right (by linear_combination -b ^ 2 * hu3 - hb2)
      refine ⟨⟨u, hu3, hu1, Or.inl ?_⟩, ⟨u ^ 2, hu2_3, hu2_1, Or.inr (Or.inl ?_)⟩⟩
      · rw [step0_neg_one hq hfin hub_ne, hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination -u * hb2
        · rfl
      · rw [step1_ord3 hq hfin hb2 hub_ne
            (by simpa [show b * (u * b) = u * b ^ 2 by ring, hb2] using
              (fun h : -u = 1 ↦ cubeRoot_ne_neg_one hu3 (by linear_combination -h)))
            (by simpa using h_nub), hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -b ^ 4 * hu3 - (b ^ 2 - 1) * hb2
        · rfl
        · ring
    · -- (u^2, u, b)
      have hinv : b⁻¹ = -b := inv_eq_of_mul_eq_one_right (by linear_combination -hb2)
      refine ⟨⟨u, hu3, hu1, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩,
              ⟨u, hu3, hu1, Or.inl ?_⟩⟩
      · rw [step0_ord2 hq hfin hu2_3 hu2_1 hb_ne1 hu2b_ne, hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination u ^ 2 * u * hb2 - hu3
        · linear_combination -u * b * hu3
      · rw [step1_ord2 hq hfin hu3 hu1 hb_ne1 hub_ne, hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination u ^ 3 * hb2 - hu3
        · rfl
        · ring
    · -- (u^2, -1, -u b)
      have hinv : (-u * b)⁻¹ = u ^ 2 * b :=
        inv_eq_of_mul_eq_one_right (by linear_combination -b ^ 2 * hu3 - hb2)
      refine ⟨⟨u, hu3, hu1, Or.inr (Or.inr (Or.inl ?_))⟩,
              ⟨u, hu3, hu1, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩⟩
      · rw [step0_ord2 hq hfin hu2_3 hu2_1 h_nub (by
            rw [show u ^ 2 * (-u * b) = -u ^ 3 * b by ring, hu3]; simpa using hb_neg_ne1), hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination -u * b ^ 2 * hu3 - u * hb2
        · linear_combination b * (u ^ 3 + 1) * hu3
      · rw [step1_neg_one hq hfin h_nub, hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination b * hu3
        · rfl
        · rfl
    · -- (b, -1, u^2 b)
      have hinv : (u ^ 2 * b)⁻¹ = -u * b :=
        inv_eq_of_mul_eq_one_right (by linear_combination -b ^ 2 * hu3 - hb2)
      refine ⟨⟨u ^ 2, hu2_3, hu2_1, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩,
              ⟨u, hu3, hu1, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩⟩
      · rw [step0_ord3 hq hfin hb2 hu2b_ne
            (by simpa [show b * (u ^ 2 * b) = u ^ 2 * b ^ 2 by ring, hb2] using
              (fun h : -u ^ 2 = 1 ↦ cubeRoot_ne_neg_one hu3 (by linear_combination -hu3 - u * h)))
            (by simpa using h_nu2b), hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination -b ^ 4 * (u ^ 3 + 1) * hu3 - (b ^ 2 - 1) * hb2
        · linear_combination -u * b * hu3
      · rw [step1_neg_one hq hfin hu2b_ne, hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -u ^ 2 * hb2
        · rfl
        · rfl
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ hclosed
      (⟨w, hw3, hw1, hmem.elim Or.inl (fun h ↦ Or.inr (Or.inl h))⟩)
  rw [hpt₀] at h0
  rcases h0 with ⟨u, hu3, hu1, h | h | h | h | h⟩
  · exact not_mem_of_first_neg_one hζ h
  · exact not_mem_of_first_neg_one hζ h
  · rcases Prod.mk.inj h with ⟨h1, hrest⟩
    exact cubeRoot_sq_ne_self hu3 hu1 (by rw [← h1, (Prod.mk.inj hrest).1])
  · exact not_mem_of_second_neg_one hζ h
  · exact not_mem_of_second_neg_one hζ h

/-- Orbit `2d-5` (`b^2 = -w^2`, `w^3 = 1, w ≠ 1`): the unique 5-chamber sporadic orbit containing
a uniform cube-root chamber `(w, w, w * b)`, which forces `r₀^2 = -ζ`!
Also covers `3A-k2` since `(-1, b, w^2 * b)` is in this orbit! -/
theorem orbit_2d5 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ w b : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) (hb2 : b ^ 2 = -w ^ 2) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, w, -w ^ 2 * b) ∨
            rankTwoTriple (reflMatrixWord q₀ word) = (-1, b, w ^ 2 * b)) :
    r₀ ^ 2 = -ζ := by
  let S : Set (K × K × K) :=
    {(-1, w, -w ^ 2 * b), (-1, b, w ^ 2 * b), (w, w, w * b),
     (w, -1, -w ^ 2 * b), (b, -1, w ^ 2 * b)}
  have hb_not_pm_cube : ∀ s : K, s ^ 2 = 1 → ∀ u : K, u ^ 3 = 1 → s * u * b ≠ 1 := by
    intro s hs u hu h
    have h6 : (s * u * b) ^ 6 = -1 := by
      calc (s * u * b) ^ 6 = (s ^ 2) ^ 3 * (u ^ 3) ^ 2 * (b ^ 2) ^ 3 := by ring
        _ = 1 ^ 3 * 1 ^ 2 * (-w ^ 2) ^ 3 := by rw [hs, hu, hb2]
        _ = -(w ^ 3) ^ 2 := by ring
        _ = -1 := by rw [hw3]; norm_num
    rw [h, one_pow] at h6
    exact neg_one_ne_one_of_charZero h6.symm
  have hb_ne1 : b ≠ 1 := by simpa using hb_not_pm_cube 1 (by norm_num) 1 (by norm_num)
  have hwb_ne : w * b ≠ 1 := by simpa using hb_not_pm_cube 1 (by norm_num) w hw3
  have hw2b_ne : w ^ 2 * b ≠ 1 := by
    simpa using hb_not_pm_cube 1 (by norm_num) (w ^ 2) (by linear_combination (w ^ 3 + 1) * hw3)
  have h_nwb : -w * b ≠ 1 := by simpa using hb_not_pm_cube (-1) (by norm_num) w hw3
  have h_nw2b : -w ^ 2 * b ≠ 1 := by
    simpa using hb_not_pm_cube (-1) (by norm_num) (w ^ 2) (by linear_combination (w ^ 3 + 1) * hw3)
  have h_nb : -b ≠ 1 := by simpa using hb_not_pm_cube (-1) (by norm_num) 1 (by norm_num)
  have hb_pow_ne1 : ∀ j, 1 ≤ j → j ≤ 3 → b ^ j ≠ 1 := by
    intro j hj1 hj3
    interval_cases j
    · simpa using hb_ne1
    · intro h; exact cubeRoot_ne_neg_one hw3 (by linear_combination -hw3 - w * (h - hb2))
    · simpa [pow_succ, hb2] using h_nw2b
  have hinv_nw2b : (-w ^ 2 * b)⁻¹ = w ^ 2 * b :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w ^ 4 * hb2 + (w ^ 3 + 1) * hw3)
  have hinv_wb : (w * b)⁻¹ = -b :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w * hb2 + hw3)
  have hinv_w2b : (w ^ 2 * b)⁻¹ = -w ^ 2 * b :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w ^ 4 * hb2 + (w ^ 3 + 1) * hw3)
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q hfin hq ↦ by
      rcases hq with hq | hq | hq | hq | hq
      · -- C0 = (-1, w, -w^2 b)
        refine ⟨Or.inr (Or.inl ?_), Or.inr (Or.inr (Or.inl ?_))⟩
        · rw [step0_neg_one hq hfin h_nw2b, hinv_nw2b]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rfl
          · linear_combination b * hw3
          · rfl
        · rw [step1_ord2 hq hfin hw3 hw1 h_nw2b (by
              rw [show w * (-w ^ 2 * b) = -w ^ 3 * b by ring, hw3]; simpa using h_nb), hinv_nw2b]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination -w ^ 5 * hb2 + w ^ 4 * hw3 + w * hw3
          · rfl
          · linear_combination w * b * hw3
      · -- C1 = (-1, b, w^2 b)
        refine ⟨Or.inl ?_, Or.inr (Or.inl (step1_cartan hq hfin (m := 3)
          (by linear_combination w ^ 2 * (b ^ 2 - w ^ 2) * hb2 + (w ^ 3 + 1) * hw3) hb_pow_ne1))⟩
        rw [step0_neg_one hq hfin hw2b_ne, hinv_w2b]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination -w ^ 2 * hb2 + w * hw3
        · rfl
      · -- C2 = (w, w, w b)
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ?_))), Or.inl ?_⟩
        · rw [step0_ord2 hq hfin hw3 hw1 hwb_ne (by rw [← mul_assoc, ← sq]; exact hw2b_ne), hinv_wb]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rfl
          · linear_combination w ^ 4 * hb2 - (w ^ 3 + 1) * hw3
          · ring
        · rw [step1_ord2 hq hfin hw3 hw1 hwb_ne (by rw [← mul_assoc, ← sq]; exact hw2b_ne), hinv_wb]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination w ^ 4 * hb2 - (w ^ 3 + 1) * hw3
          · rfl
          · ring
      · -- C3 = (w, -1, -w^2 b)
        refine ⟨Or.inr (Or.inr (Or.inl ?_)), Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
        · rw [step0_ord2 hq hfin hw3 hw1 h_nw2b (by
              rw [show w * (-w ^ 2 * b) = -w ^ 3 * b by ring, hw3]; simpa using h_nb), hinv_nw2b]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rfl
          · linear_combination -w ^ 5 * hb2 + w ^ 4 * hw3 + w * hw3
          · linear_combination w * b * hw3
        · rw [step1_neg_one hq hfin h_nw2b, hinv_nw2b]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination b * hw3
          · rfl
          · rfl
      · -- C4 = (b, -1, w^2 b)
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (step0_cartan hq hfin (m := 3)
          (by linear_combination w ^ 2 * (b ^ 2 - w ^ 2) * hb2 + (w ^ 3 + 1) * hw3)
          hb_pow_ne1)))), Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
        rw [step1_neg_one hq hfin hw2b_ne, hinv_w2b]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -w ^ 2 * hb2 + w * hw3
        · rfl
        · rfl)
      (hmem.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
  rw [hpt₀] at h0
  rcases h0 with h | h | h | h | h
  · exact absurd h (not_mem_of_first_neg_one hζ)
  · exact absurd h (not_mem_of_first_neg_one hζ)
  · rcases Prod.mk.inj h with ⟨hwζ, hrest⟩
    have hr_eq : r₀ = w * b := (Prod.mk.inj hrest).2
    rw [hr_eq, hwζ]; linear_combination w ^ 2 * hb2 - w * hw3
  · exact absurd h (not_mem_of_second_neg_one hζ)
  · exact absurd h (not_mem_of_second_neg_one hζ)

/-- Orbit `2d-6` (`b^3 = -w^2`, `w^3 = 1, w ≠ 1`): 3-chamber orbit. -/
theorem orbit_2d6 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ w b : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) (hb3 : b ^ 3 = -w ^ 2) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, w, -w ^ 2 * b)) : False := by
  let S : Set (K × K × K) :=
    {(-1, w, -w ^ 2 * b), (-1, b, w ^ 2 * b ^ 2), (-w ^ 2 * b ^ 2, w, w * b ^ 2)}
  have hb_ne_pm_cube : ∀ s : K, s ^ 2 = 1 → ∀ u : K, u ^ 3 = 1 → s * u * b ≠ 1 := by
    intro s hs u hu h
    have h6 : (s * u * b) ^ 6 = w := by
      calc (s * u * b) ^ 6 = (s ^ 2) ^ 3 * (u ^ 3) ^ 2 * (b ^ 3) ^ 2 := by ring
        _ = 1 ^ 3 * 1 ^ 2 * (-w ^ 2) ^ 2 := by rw [hs, hu, hb3]
        _ = w * w ^ 3 := by ring
        _ = w := by rw [hw3, mul_one]
    rw [h, one_pow] at h6
    exact hw1 h6.symm
  have hb2_ne_pm_cube : ∀ s : K, s ^ 2 = 1 → ∀ u : K, u ^ 3 = 1 → s * u * b ^ 2 ≠ 1 := by
    intro s hs u hu h
    have h3 : (s * u * b ^ 2) ^ 3 = s * w := by
      calc (s * u * b ^ 2) ^ 3 = s * s ^ 2 * u ^ 3 * (b ^ 3) ^ 2 := by ring
        _ = s * 1 * 1 * (-w ^ 2) ^ 2 := by rw [hs, hu, hb3]
        _ = s * w * w ^ 3 := by ring
        _ = s * w := by rw [hw3, mul_one]
    rw [h, one_pow] at h3
    have hsq : w ^ 2 = 1 := by
      calc w ^ 2 = (s * w) ^ 2 / s ^ 2 := by rw [mul_pow, hs, div_one, one_mul]
        _ = 1 ^ 2 / 1 := by rw [← h3, hs]
        _ = 1 := by norm_num
    exact cubeRoot_sq_ne_one hw3 hw1 hsq
  have hu2_3 : (w ^ 2) ^ 3 = 1 := by linear_combination (w ^ 3 + 1) * hw3
  have h_nw2b : -w ^ 2 * b ≠ 1 := by simpa using hb_ne_pm_cube (-1) (by norm_num) (w ^ 2) hu2_3
  have h_nb : -b ≠ 1 := by simpa using hb_ne_pm_cube (-1) (by norm_num) 1 (by norm_num)
  have h_w2b2 : w ^ 2 * b ^ 2 ≠ 1 := by simpa using hb2_ne_pm_cube 1 (by norm_num) (w ^ 2) hu2_3
  have h_wb2 : w * b ^ 2 ≠ 1 := by simpa using hb2_ne_pm_cube 1 (by norm_num) w hw3
  have hb_pow : ∀ j, 1 ≤ j → j ≤ 4 → b ^ j ≠ 1 := by
    intro j hj1 hj4
    interval_cases j
    · simpa using hb_ne_pm_cube 1 (by norm_num) 1 (by norm_num)
    · simpa using hb2_ne_pm_cube 1 (by norm_num) 1 (by norm_num)
    · intro h; exact cubeRoot_ne_neg_one hw3 (by linear_combination -hw3 - w * (h - hb3))
    · rw [show b ^ 4 = b * b ^ 3 by ring, hb3]
      simpa [mul_comm] using h_nw2b
  have hinv1 : (-w ^ 2 * b)⁻¹ = w ^ 2 * b ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w ^ 4 * hb3 + (w ^ 3 + 1) * hw3)
  have hinv2 : (w ^ 2 * b ^ 2)⁻¹ = -w ^ 2 * b :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w ^ 4 * hb3 + (w ^ 3 + 1) * hw3)
  have hinv3 : (w * b ^ 2)⁻¹ = -b :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w * hb3 + hw3)
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q hfin hq ↦ by
      rcases hq with hq | hq | hq
      · refine ⟨Or.inr (Or.inl ?_), Or.inr (Or.inr ?_)⟩
        · rw [step0_neg_one hq hfin h_nw2b, hinv1]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rfl
          · linear_combination b * hw3
          · rfl
        · rw [step1_ord2 hq hfin hw3 hw1 h_nw2b (by
              rw [show w * (-w ^ 2 * b) = -w ^ 3 * b by ring, hw3]; simpa using h_nb), hinv1]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination -w ^ 2 * b ^ 2 * hw3
          · rfl
          · linear_combination w * b ^ 2 * hw3
      · refine ⟨Or.inl ?_, Or.inr (Or.inl (step1_cartan hq hfin (m := 4)
          (by linear_combination w ^ 2 * (b ^ 3 - w ^ 2) * hb3 + (w ^ 3 + 1) * hw3) hb_pow))⟩
        rw [step0_neg_one hq hfin h_w2b2, hinv2]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination -w ^ 2 * hb3 + w * hw3
        · rfl
      · refine ⟨Or.inr (Or.inr (step0_cartan hq hfin (m := 2)
          (by linear_combination w ^ 5 * (b ^ 3 - w ^ 2) * hb3 + (w ^ 6 + w ^ 3 + 1) * hw3)
          (fun j hj1 hj2 ↦ by
            interval_cases j
            · simpa using hb2_ne_pm_cube (-1) (by norm_num) (w ^ 2) hu2_3
            · rw [show (-w ^ 2 * b ^ 2) ^ 2 = w ^ 4 * b ^ 3 * b by ring, hb3]
              have hsimp : w ^ 4 * (-w ^ 2) * b = -b := by linear_combination -(w ^ 3 + 1) * b * hw3
              rw [hsimp]; exact h_nb))), Or.inl ?_⟩
        rw [step1_ord2 hq hfin hw3 hw1 h_wb2 (by rw [← mul_assoc, ← sq]; exact h_w2b2), hinv3]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -w ^ 5 * (b ^ 3 - w ^ 2) * hb3 - (w ^ 6 + w ^ 3 + 1) * hw3
        · rfl
        · ring)
      (Or.inl hmem)
  rw [hpt₀] at h0
  rcases h0 with h | h | h
  · exact not_mem_of_first_neg_one hζ h
  · exact not_mem_of_first_neg_one hζ h
  · rcases Prod.mk.inj h with ⟨h1, hrest⟩
    have h2 : ζ = w := (Prod.mk.inj hrest).1
    exact hb2_ne_pm_cube (-1) (by norm_num) w hw3
      (by linear_combination w ^ 2 * (h1.symm.trans h2) + w * b ^ 2 * hw3 + hw3)

/-- Orbit `2d-7` (`b^4 = -w^2`, `w^3 = 1, w ≠ 1`): 4-chamber orbit. -/
theorem orbit_2d7 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ w b : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) (hb4 : b ^ 4 = -w ^ 2) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, w, -w ^ 2 * b)) : False := by
  let S : Set (K × K × K) :=
    {(-1, w, -w ^ 2 * b), (-1, b, w ^ 2 * b ^ 3),
     (-w ^ 2 * b ^ 2, w, w * b ^ 3), (-w ^ 2 * b ^ 2, -w * b ^ 3, b)}
  have hb_pow_ne_pm_cube : ∀ k, 1 ≤ k → k ≤ 3 → ∀ s : K, s ^ 2 = 1 → ∀ u : K, u ^ 3 = 1 →
      s * u * b ^ k ≠ 1 := by
    intro k hk1 hk3 s hs u hu h
    have h12 : (s * u * b ^ k) ^ 12 = (-1 : K) ^ (3 * k) := by
      have hk12 : (b ^ k) ^ 12 = (b ^ 4) ^ (3 * k) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      have h1 : (s * u * b ^ k) ^ 12 = (s ^ 2) ^ 6 * (u ^ 3) ^ 4 * (b ^ k) ^ 12 := by ring
      rw [h1, hs, hu, one_pow, one_pow, one_mul, one_mul, hk12, hb4]
      have h2 : (-w ^ 2) ^ (3 * k) = ((-w ^ 2) ^ 3) ^ k := by rw [← pow_mul, mul_comm]
      have h3 : (-w ^ 2) ^ 3 = -1 := by linear_combination -(w ^ 3 + 1) * hw3
      rw [h2, h3]
      interval_cases k <;> norm_num
    rw [h, one_pow] at h12
    interval_cases k
    · norm_num at h12
    · have h6 : (s * u * b ^ 2) ^ 6 = -1 := by
        calc (s * u * b ^ 2) ^ 6 = (s ^ 2) ^ 3 * (u ^ 3) ^ 2 * (b ^ 4) ^ 3 := by ring
          _ = 1 ^ 3 * 1 ^ 2 * (-w ^ 2) ^ 3 := by rw [hs, hu, hb4]
          _ = -(w ^ 3) ^ 2 := by ring
          _ = -1 := by rw [hw3]; norm_num
      rw [h, one_pow] at h6; exact neg_one_ne_one_of_charZero h6.symm
    · norm_num at h12
  have hu2_3 : (w ^ 2) ^ 3 = 1 := by linear_combination (w ^ 3 + 1) * hw3
  have hb1_ne : b ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 1 (by omega) (by omega) 1 (by norm_num) 1 (by norm_num)
  have h_nb : -b ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 1 (by omega) (by omega) (-1) (by norm_num) 1 (by norm_num)
  have h_nw2b : -w ^ 2 * b ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 1 (by omega) (by omega) (-1) (by norm_num) (w ^ 2) hu2_3
  have h_w2b3 : w ^ 2 * b ^ 3 ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 3 (by omega) (by omega) 1 (by norm_num) (w ^ 2) hu2_3
  have h_wb3 : w * b ^ 3 ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 3 (by omega) (by omega) 1 (by norm_num) w hw3
  have h_nwb3 : -w * b ^ 3 ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 3 (by omega) (by omega) (-1) (by norm_num) w hw3
  have hb_pow5 : ∀ j, 1 ≤ j → j ≤ 5 → b ^ j ≠ 1 := by
    intro j hj1 hj5
    interval_cases j
    · simpa using hb1_ne
    · simpa using hb_pow_ne_pm_cube 2 (by omega) (by omega) 1 (by norm_num) 1 (by norm_num)
    · simpa using hb_pow_ne_pm_cube 3 (by omega) (by omega) 1 (by norm_num) 1 (by norm_num)
    · intro h; exact cubeRoot_ne_neg_one hw3 (by linear_combination -hw3 - w * (h - hb4))
    · rw [show b ^ 5 = b * b ^ 4 by ring, hb4]
      simpa [mul_comm] using h_nw2b
  have h_sq_neg : (-w ^ 2 * b ^ 2) ^ 2 = -1 := by
    linear_combination w ^ 4 * hb4 - (w ^ 3 + 1) * hw3
  have hinv1 : (-w ^ 2 * b)⁻¹ = w ^ 2 * b ^ 3 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w ^ 4 * hb4 + (w ^ 3 + 1) * hw3)
  have hinv2 : (w ^ 2 * b ^ 3)⁻¹ = -w ^ 2 * b :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w ^ 4 * hb4 + (w ^ 3 + 1) * hw3)
  have hinv3 : (w * b ^ 3)⁻¹ = -b :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w * hb4 + hw3)
  have hinv4 : b⁻¹ = -w * b ^ 3 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -w * hb4 + hw3)
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q hfin hq ↦ by
      rcases hq with hq | hq | hq | hq
      · refine ⟨Or.inr (Or.inl ?_), Or.inr (Or.inr (Or.inl ?_))⟩
        · rw [step0_neg_one hq hfin h_nw2b, hinv1]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rfl
          · linear_combination b * hw3
          · rfl
        · rw [step1_ord2 hq hfin hw3 hw1 h_nw2b (by
              rw [show w * (-w ^ 2 * b) = -w ^ 3 * b by ring, hw3]; simpa using h_nb), hinv1]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination -w ^ 2 * b ^ 2 * hw3
          · rfl
          · linear_combination w * b ^ 3 * hw3
      · refine ⟨Or.inl ?_, Or.inr (Or.inl (step1_cartan hq hfin (m := 5)
          (by linear_combination w ^ 2 * (b ^ 4 - w ^ 2) * hb4 + (w ^ 3 + 1) * hw3) hb_pow5))⟩
        rw [step0_neg_one hq hfin h_w2b3, hinv2]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination -w ^ 2 * hb4 + w * hw3
        · rfl
      · refine ⟨Or.inr (Or.inr (Or.inr ?_)), Or.inl ?_⟩
        · rw [step0_ord3 hq hfin h_sq_neg h_wb3 (by
              have hs : (-w ^ 2 * b ^ 2) * (w * b ^ 3) = w ^ 2 * b := by
                linear_combination -w ^ 3 * b * hb4 + w ^ 2 * b * hw3
              rw [hs]
              simpa using hb_pow_ne_pm_cube 1 (by omega) (by omega) 1 (by norm_num) (w ^ 2) hu2_3)
              (by simpa using h_nwb3), hinv3]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rfl
          · calc (-w ^ 2 * b ^ 2) * (w * b ^ 3) ^ 3 * w
                = -(w ^ 3) ^ 2 * (b ^ 4) ^ 2 * b ^ 3 := by ring
              _ = -(1 : K) ^ 2 * (-w ^ 2) ^ 2 * b ^ 3 := by rw [hw3, hb4]
              _ = -w * w ^ 3 * b ^ 3 := by ring
              _ = -w * b ^ 3 := by rw [hw3, mul_one]
          · ring
        · rw [step1_ord2 hq hfin hw3 hw1 h_wb3 (by rw [← mul_assoc, ← sq]; exact h_w2b3), hinv3]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination -w ^ 5 * (b ^ 4 - w ^ 2) * hb4 - (w ^ 6 + w ^ 3 + 1) * hw3
          · rfl
          · ring
      · refine ⟨Or.inr (Or.inr (Or.inl ?_)), Or.inr (Or.inr (Or.inr (step1_cartan1 hq hfin
          (by linear_combination -w * hb4 + hw3))))⟩
        rw [step0_ord3 hq hfin h_sq_neg hb1_ne
          (by
            rw [show (-w ^ 2 * b ^ 2) * b = (-1 : K) * w ^ 2 * b ^ 3 by ring]
            exact hb_pow_ne_pm_cube 3 (by omega) (by omega) (-1) (by norm_num) (w ^ 2) hu2_3)
          h_nb, hinv4]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination w ^ 3 * (b ^ 4 - w ^ 2) * hb4 + (w ^ 4 + w) * hw3
        · ring)
      (Or.inl hmem)
  rw [hpt₀] at h0
  rcases h0 with h | h | h | h
  · exact not_mem_of_first_neg_one hζ h
  · exact not_mem_of_first_neg_one hζ h
  · rcases Prod.mk.inj h with ⟨h1, hrest⟩
    have h2 : ζ = w := (Prod.mk.inj hrest).1
    exact hb_pow_ne_pm_cube 2 (by omega) (by omega) (-1) (by norm_num) w hw3
      (by linear_combination w ^ 2 * (h1.symm.trans h2) + w * b ^ 2 * hw3 + hw3)
  · rcases Prod.mk.inj h with ⟨h1, hrest⟩
    have h2 : ζ = -w * b ^ 3 := (Prod.mk.inj hrest).1
    have h3 : -w ^ 2 * b ^ 2 = -w * b ^ 3 := h1.symm.trans h2
    have h4 : w * b ^ 2 * (b - w) = 0 := by linear_combination h3
    have hb0 : b ≠ 0 := fun hz ↦ one_ne_zero (by rw [hz] at hb4; linear_combination -hw3 + w * hb4)
    have hw0 : w ≠ 0 := fun hz ↦ by rw [hz] at hw3; simp at hw3
    have hbw : b = w :=
      sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (mul_ne_zero hw0 (pow_ne_zero 2 hb0)))
    exact hb_pow_ne_pm_cube 1 (by omega) (by omega) 1 (by norm_num) (w ^ 2) hu2_3
      (by rw [hbw]; linear_combination hw3)

/-- Orbit `2d-8` (`b^5 = 1, b ≠ 1`, `w^3 = 1, w ≠ 1`): 4-chamber orbit. -/
theorem orbit_2d8 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ w b : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) (hb5 : b ^ 5 = 1) (hb1 : b ≠ 1) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, w, -w ^ 2 * b)) : False := by
  let S : Set (K × K × K) :=
    {(-1, w, -w ^ 2 * b), (-1, b, -w * b ^ 4),
     (-w ^ 2 * b ^ 2, w, -b ^ 4), (-w * b ^ 2, b, -w ^ 2 * b ^ 3)}
  have hb_pow_ne_pm_cube : ∀ k, 1 ≤ k → k ≤ 4 → ∀ s : K, s ^ 2 = 1 → ∀ u : K, u ^ 3 = 1 →
      s * u * b ^ k ≠ 1 := by
    intro k hk1 hk4 s hs u hu h
    have h5 : (s * u * b ^ k) ^ 5 = s * u ^ 2 := by
      have hbk : (b ^ k) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hb5, one_pow]
      have hs5 : s ^ 5 = s := by linear_combination s * (s ^ 2 + 1) * hs
      have hu5 : u ^ 5 = u ^ 2 := by linear_combination u ^ 2 * hu
      calc (s * u * b ^ k) ^ 5 = s ^ 5 * u ^ 5 * (b ^ k) ^ 5 := by ring
        _ = s * u ^ 2 * 1 := by rw [hs5, hu5, hbk]
        _ = s * u ^ 2 := mul_one _
    rw [h, one_pow] at h5
    have h3 : (s * u ^ 2) ^ 3 = s := by
      calc (s * u ^ 2) ^ 3 = s * s ^ 2 * (u ^ 3) ^ 2 := by ring
        _ = s * 1 * 1 ^ 2 := by rw [hs, hu]
        _ = s := by ring
    rw [← h5, one_pow] at h3
    have hs1 : s = 1 := h3.symm
    rw [hs1, one_mul] at h5
    have hu1 : u = 1 := by linear_combination hu + u * h5
    rw [hs1, hu1, one_mul, one_mul] at h
    have hb_eq1 : b = 1 := by
      interval_cases k
      · simpa using h
      · have h4 : b ^ 4 = 1 := by linear_combination (b ^ 2 + 1) * h
        linear_combination hb5 - b * h4
      · have h6 : b ^ 6 = 1 := by linear_combination (b ^ 3 + 1) * h
        linear_combination h6 - b * hb5
      · linear_combination hb5 - b * h
    exact hb1 hb_eq1
  have hu2_3 : (w ^ 2) ^ 3 = 1 := by linear_combination (w ^ 3 + 1) * hw3
  have h_nw2b : -w ^ 2 * b ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 1 (by omega) (by omega) (-1) (by norm_num) (w ^ 2) hu2_3
  have h_nb : -b ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 1 (by omega) (by omega) (-1) (by norm_num) 1 (by norm_num)
  have h_nwb4 : -w * b ^ 4 ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 4 (by omega) (by omega) (-1) (by norm_num) w hw3
  have h_nb4 : -b ^ 4 ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 4 (by omega) (by omega) (-1) (by norm_num) 1 (by norm_num)
  have h_nw2b3 : -w ^ 2 * b ^ 3 ≠ 1 := by
    simpa using hb_pow_ne_pm_cube 3 (by omega) (by omega) (-1) (by norm_num) (w ^ 2) hu2_3
  have hinv1 : (-w ^ 2 * b)⁻¹ = -w * b ^ 4 :=
    inv_eq_of_mul_eq_one_right (by linear_combination b ^ 5 * hw3 + hb5)
  have hinv2 : (-w * b ^ 4)⁻¹ = -w ^ 2 * b :=
    inv_eq_of_mul_eq_one_right (by linear_combination b ^ 5 * hw3 + hb5)
  have hinv3 : (-b ^ 4)⁻¹ = -b :=
    inv_eq_of_mul_eq_one_right (by linear_combination hb5)
  have hinv4 : (-w ^ 2 * b ^ 3)⁻¹ = -w * b ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination b ^ 5 * hw3 + hb5)
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q hfin hq ↦ by
      rcases hq with hq | hq | hq | hq
      · refine ⟨Or.inr (Or.inl ?_), Or.inr (Or.inr (Or.inl ?_))⟩
        · rw [step0_neg_one hq hfin h_nw2b, hinv1]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rfl
          · linear_combination b * hw3
          · rfl
        · rw [step1_ord2 hq hfin hw3 hw1 h_nw2b (by
              rw [show w * (-w ^ 2 * b) = -w ^ 3 * b by ring, hw3]; simpa using h_nb), hinv1]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination -w ^ 2 * b ^ 2 * hw3
          · rfl
          · linear_combination -b ^ 4 * hw3
      · refine ⟨Or.inl ?_, Or.inr (Or.inr (Or.inr ?_))⟩
        · rw [step0_neg_one hq hfin h_nwb4, hinv2]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rfl
          · linear_combination w * hb5
          · rfl
        · rw [step1_ord hq hfin (m := 4) (by omega) hb5 (fun k hk ↦ by
              interval_cases k
              · exact ⟨by simpa using hb1, by simpa using h_nwb4⟩
              · exact ⟨by
                  simpa using hb_pow_ne_pm_cube 2 (by omega) (by omega) 1 (by norm_num) 1
                    (by norm_num),
                  by rw [pow_one]; intro h
                     exact cubeRoot_ne_neg_one hw3 (by linear_combination -h - w * hb5)⟩
              · exact ⟨by
                  simpa using hb_pow_ne_pm_cube 3 (by omega) (by omega) 1 (by norm_num) 1
                    (by norm_num),
                  by rw [show b ^ 2 * (-w * b ^ 4) = -w * b * b ^ 5 by ring, hb5, mul_one]
                     simpa using hb_pow_ne_pm_cube 1 (by omega) (by omega) (-1) (by norm_num)
                       w hw3⟩
              · exact ⟨by
                  simpa using hb_pow_ne_pm_cube 4 (by omega) (by omega) 1 (by norm_num) 1
                    (by norm_num),
                  by rw [show b ^ 3 * (-w * b ^ 4) = -w * b ^ 2 * b ^ 5 by ring, hb5, mul_one]
                     simpa using hb_pow_ne_pm_cube 2 (by omega) (by omega) (-1) (by norm_num)
                       w hw3⟩),
            hinv2]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination -w * b ^ 2 * (b ^ 10 + b ^ 5 + 1) * hb5 - w * b ^ 2 * b ^ 15 * hw3
          · rfl
          · ring
      · refine ⟨Or.inr (Or.inr (Or.inl (step0_cartan hq hfin (m := 3)
          (by linear_combination (b ^ 5 + 1) * hb5 + b ^ 10 * (w ^ 3 + 1) * hw3)
          (fun j hj1 hj3 ↦ by
            interval_cases j
            · simpa using hb_pow_ne_pm_cube 2 (by omega) (by omega) (-1) (by norm_num) (w ^ 2) hu2_3
            · rw [show (-w ^ 2 * b ^ 2) ^ 2 = w * b ^ 4 * w ^ 3 by ring, hw3, mul_one]
              simpa using hb_pow_ne_pm_cube 4 (by omega) (by omega) 1 (by norm_num) w hw3
            · rw [show (-w ^ 2 * b ^ 2) ^ 3 = -(w ^ 3) ^ 2 * b * b ^ 5 by ring, hw3, hb5]
              simpa using h_nb)))), Or.inl ?_⟩
        rw [step1_ord2 hq hfin hw3 hw1 h_nb4 (by simpa using h_nwb4), hinv3]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -w ^ 3 * (b ^ 5 + 1) * hb5 - hw3
        · rfl
        · ring
      · refine ⟨Or.inr (Or.inr (Or.inr (step0_cartan1 hq hfin
          (by linear_combination b ^ 5 * hw3 + hb5)))), Or.inr (Or.inl ?_)⟩
        rw [step1_ord hq hfin (m := 4) (by omega) hb5 (fun k hk ↦ by
            interval_cases k
            · exact ⟨by simpa using hb1, by simpa using h_nw2b3⟩
            · exact ⟨by
                simpa using hb_pow_ne_pm_cube 2 (by omega) (by omega) 1 (by norm_num) 1
                  (by norm_num),
                by rw [show b ^ 1 * (-w ^ 2 * b ^ 3) = -w ^ 2 * b ^ 4 by ring]
                   simpa using hb_pow_ne_pm_cube 4 (by omega) (by omega) (-1) (by norm_num)
                     (w ^ 2) hu2_3⟩
            · exact ⟨by
                simpa using hb_pow_ne_pm_cube 3 (by omega) (by omega) 1 (by norm_num) 1
                  (by norm_num),
                by rw [show b ^ 2 * (-w ^ 2 * b ^ 3) = -w ^ 2 * b ^ 5 by ring, hb5, mul_one]
                   intro h; exact cubeRoot_ne_neg_one hw3 (by linear_combination -hw3 - w * h)⟩
            · exact ⟨by
                simpa using hb_pow_ne_pm_cube 4 (by omega) (by omega) 1 (by norm_num) 1
                  (by norm_num),
                by rw [show b ^ 3 * (-w ^ 2 * b ^ 3) = -w ^ 2 * b * b ^ 5 by ring, hb5, mul_one]
                   exact h_nw2b⟩), hinv4]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -w ^ 9 * (b ^ 10 + b ^ 5 + 1) * hb5 - (w ^ 6 + w ^ 3 + 1) * hw3
        · rfl
        · ring)
      (Or.inl hmem)
  rw [hpt₀] at h0
  rcases h0 with h | h | h | h
  · exact not_mem_of_first_neg_one hζ h
  · exact not_mem_of_first_neg_one hζ h
  · rcases Prod.mk.inj h with ⟨h1, hrest⟩
    have h2 : ζ = w := (Prod.mk.inj hrest).1
    exact hb_pow_ne_pm_cube 2 (by omega) (by omega) (-1) (by norm_num) w hw3
      (by linear_combination w ^ 2 * (h1.symm.trans h2) + w * b ^ 2 * hw3 + hw3)
  · rcases Prod.mk.inj h with ⟨h1, hrest⟩
    have h2 : ζ = b := (Prod.mk.inj hrest).1
    exact hb_pow_ne_pm_cube 1 (by omega) (by omega) (-1) (by norm_num) w hw3
      (by linear_combination b ^ 4 * (h1.symm.trans h2) + w * b * hb5 + hb5)

/-- Orbit `3A-k3` (`t^4 = -1`): 3-chamber orbit `{(-1, t, -t), (-1, t^2, t^3), (-t^3, t^2, t)}`.
Also covers `3B(ii)` and `3B(iii)`! -/
theorem orbit_3Ak3 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ t : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (ht4 : t ^ 4 = -1) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, t, -t) ∨
            rankTwoTriple (reflMatrixWord q₀ word) = (-1, t ^ 2, t ^ 3)) : False := by
  let S : Set (K × K × K) := {(-1, t, -t), (-1, t ^ 2, t ^ 3), (-t ^ 3, t ^ 2, t)}
  have ht_pow_ne : ∀ k, 1 ≤ k → k ≤ 3 → ∀ s : K, s ^ 2 = 1 → s * t ^ k ≠ 1 := by
    intro k hk1 hk3 s hs h
    have h4 : (s * t ^ k) ^ 4 = (-1 : K) ^ k := by
      have hk4 : (t ^ k) ^ 4 = (t ^ 4) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      calc (s * t ^ k) ^ 4 = (s ^ 2) ^ 2 * (t ^ k) ^ 4 := by ring
        _ = 1 ^ 2 * (-1) ^ k := by rw [hs, hk4, ht4]
        _ = (-1) ^ k := by norm_num
    rw [h, one_pow] at h4
    interval_cases k
    · norm_num at h4
    · have h2 : (s * t ^ 2) ^ 2 = -1 := by
        calc (s * t ^ 2) ^ 2 = s ^ 2 * t ^ 4 := by ring
          _ = 1 * (-1) := by rw [hs, ht4]
          _ = -1 := one_mul _
      rw [h, one_pow] at h2; exact neg_one_ne_one_of_charZero h2.symm
    · norm_num at h4
  have ht1 : t ≠ 1 := by simpa using ht_pow_ne 1 (by omega) (by omega) 1 (by norm_num)
  have h_nt : -t ≠ 1 := by simpa using ht_pow_ne 1 (by omega) (by omega) (-1) (by norm_num)
  have ht3 : t ^ 3 ≠ 1 := by simpa using ht_pow_ne 3 (by omega) (by omega) 1 (by norm_num)
  have h_nt3 : -t ^ 3 ≠ 1 := by simpa using ht_pow_ne 3 (by omega) (by omega) (-1) (by norm_num)
  have hinv_nt : (-t)⁻¹ = t ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination -ht4)
  have hinv_t3 : (t ^ 3)⁻¹ = -t := inv_eq_of_mul_eq_one_right (by linear_combination -ht4)
  have hinv_t : t⁻¹ = -t ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination -ht4)
  have ht2_sq : (t ^ 2) ^ 2 = -1 := by linear_combination ht4
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q hfin hq ↦ by
      rcases hq with hq | hq | hq
      · refine ⟨Or.inr (Or.inl ?_), Or.inl (step1_cartan hq hfin (m := 3)
          (by linear_combination -ht4) (fun j hj1 hj3 ↦ by
            simpa using ht_pow_ne j hj1 hj3 1 (by norm_num)))⟩
        rw [step0_neg_one hq hfin h_nt, hinv_nt]; ext <;> simp [sq]
      · refine ⟨Or.inl ?_, Or.inr (Or.inr ?_)⟩
        · rw [step0_neg_one hq hfin ht3, hinv_t3]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rfl
          · linear_combination -t * ht4
          · rfl
        · rw [step1_ord3 hq hfin ht2_sq ht3 (by
              rw [show t ^ 2 * t ^ 3 = t * t ^ 4 by ring, ht4]
              simpa using h_nt) h_nt3, hinv_t3]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination -t ^ 3 * (t ^ 4 - 1) * ht4
          · rfl
          · ring
      · refine ⟨Or.inr (Or.inr (step0_cartan1 hq hfin (by linear_combination -ht4))),
                Or.inr (Or.inl ?_)⟩
        rw [step1_ord3 hq hfin ht2_sq ht1 (by simpa [pow_succ] using ht3) h_nt, hinv_t]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -t ^ 4 * ht4 + ht4
        · rfl
        · ring)
      (hmem.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
  rw [hpt₀] at h0
  rcases h0 with h | h | h
  · exact not_mem_of_first_neg_one hζ h
  · exact not_mem_of_first_neg_one hζ h
  · rcases Prod.mk.inj h with ⟨h1, hrest⟩
    have h2 : ζ = t ^ 2 := (Prod.mk.inj hrest).1
    have h3 : ζ ^ 4 = 1 := by rw [h2]; linear_combination (t ^ 4 - 1) * ht4
    have h4 : ζ = 1 := by linear_combination h3 - ζ * hζ
    have h5 : t ^ 2 = 1 := h2.symm.trans h4
    exact ht_pow_ne 2 (by omega) (by omega) 1 (by norm_num) (by simpa using h5)

/-- Orbit `3A-k4` (`t^10 = -1, t^2 ≠ -1`): 4-chamber orbit (2 pairs via `s ∈ {t, -t}`). -/
theorem orbit_3Ak4 {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ t : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (ht10 : t ^ 10 = -1) (ht2 : t ^ 2 ≠ -1) {word : List (Fin 2)}
    (hmem : rankTwoTriple (reflMatrixWord q₀ word) = (-1, t, -t ^ 7)) : False := by
  let S : Set (K × K × K) :=
    { p | ∃ s : K, s ^ 10 = -1 ∧ s ^ 2 ≠ -1 ∧
      (p = (-1, s, -s ^ 7) ∨ p = (-1, s ^ 8, s ^ 3)) }
  have hs_pow_ne1 : ∀ s : K, s ^ 10 = -1 → s ^ 2 ≠ -1 → ∀ k, 1 ≤ k → k ≤ 9 → s ^ k ≠ 1 := by
    intro s hs10 hs2 k hk1 hk9 h
    have h_even : ∀ d : ℕ, d ∣ 10 → s ^ d ≠ 1 := by
      intro d ⟨q, hq⟩ hd
      have : s ^ 10 = 1 := by rw [hq, pow_mul, hd, one_pow]
      exact neg_one_ne_one_of_charZero (hs10.symm.trans this)
    have h_odd : s ^ 2 = 1 → False := fun h2 ↦ h_even 2 ⟨5, rfl⟩ h2
    have h_five : s ^ 5 = 1 → False := fun h5 ↦ h_even 5 ⟨2, rfl⟩ h5
    interval_cases k
    · exact h_even 1 ⟨10, rfl⟩ h
    · exact h_odd h
    · have h1 : s = 1 := by
        have h9 : s ^ 9 = 1 := by linear_combination (s ^ 6 + s ^ 3 + 1) * h
        have h10' : s ^ 10 = s := by rw [pow_succ, h9, one_mul]
        have hs_neg : s = -1 := h10'.symm.trans hs10
        exact absurd (by rw [hs_neg]; norm_num : s ^ 2 = 1) h_odd
      exact h_even 1 ⟨10, rfl⟩ (by simpa using h1)
    · have h2 : s ^ 2 = -1 := by
        have h8 : s ^ 8 = 1 := by linear_combination (s ^ 4 + 1) * h
        have : s ^ 10 = s ^ 2 := by rw [show (10 : ℕ) = 8 + 2 by rfl, pow_add, h8, one_mul]
        exact this.symm.trans hs10
      exact hs2 h2
    · exact h_five h
    · have h2 : s ^ 2 = 1 := by
        have h12 : s ^ 12 = 1 := by linear_combination (s ^ 6 + 1) * h
        have h12' : s ^ 12 = -s ^ 2 := by
          rw [show (12 : ℕ) = 10 + 2 by rfl, pow_add, hs10]; ring
        exact absurd (by linear_combination h12' - h12 : s ^ 2 = -1) hs2
      exact h_odd h2
    · have h1 : s ^ 14 = 1 := by linear_combination (s ^ 7 + 1) * h
      have h4 : s ^ 4 = -1 := by
        have : s ^ 14 = -s ^ 4 := by rw [show (14 : ℕ) = 10 + 4 by rfl, pow_add, hs10]; ring
        linear_combination this - h1
      have h3 : s ^ 3 = -1 := by
        have : s ^ 7 = s ^ 4 * s ^ 3 := by ring
        rw [h, h4] at this; linear_combination this
      have h6 : s ^ 6 = 1 := by linear_combination (s ^ 3 - 1) * h3
      have h2' : s ^ 2 = -1 := by
        have : s ^ 10 = s ^ 6 * s ^ 4 := by ring
        rw [hs10, h6, one_mul] at this
        have h2a : s ^ 2 = 1 := by
          have h8 : s ^ 8 = 1 := by linear_combination (s ^ 4 - 1) * h4
          have h10a : s ^ 10 = s ^ 8 * s ^ 2 := by ring
          rw [hs10, h8, one_mul] at h10a; exact absurd h10a.symm hs2
        exact absurd h2a h_odd
      exact hs2 h2'
    · have h2 : s ^ 2 = -1 := by
        have : s ^ 10 = s ^ 8 * s ^ 2 := by ring
        rw [hs10, h, one_mul] at this; exact this.symm
      exact hs2 h2
    · have hs_neg : s = -1 := by
        have : s ^ 10 = s ^ 9 * s := by ring
        rw [hs10, h, one_mul] at this; exact this.symm
      exact h_odd (by rw [hs_neg]; norm_num)
  have hs_pow_ne_neg1 : ∀ s : K, s ^ 10 = -1 → s ^ 2 ≠ -1 → ∀ k, 1 ≤ k → k ≤ 9 →
      s ^ k ≠ -1 := by
    intro s hs10 hs2 k hk1 hk9 h
    have hsq : s ^ (2 * k) = 1 := by rw [mul_comm, pow_mul, h]; norm_num
    interval_cases k
    · exact hs_pow_ne1 s hs10 hs2 2 (by omega) (by omega) hsq
    · exact hs2 h
    · exact hs_pow_ne1 s hs10 hs2 6 (by omega) (by omega) hsq
    · exact hs_pow_ne1 s hs10 hs2 8 (by omega) (by omega) hsq
    · have : s ^ 10 = 1 := hsq
      exact neg_one_ne_one_of_charZero (hs10.symm.trans this)
    · have h2 : s ^ 2 = 1 := by
        have : s ^ 12 = -s ^ 2 := by rw [show (12 : ℕ) = 10 + 2 by rfl, pow_add, hs10]; ring
        have h2a : s ^ 2 = -1 := by linear_combination this - hsq
        exact absurd h2a hs2
      exact hs_pow_ne1 s hs10 hs2 2 (by omega) (by omega) h2
    · have h4 : s ^ 4 = -1 := by
        have : s ^ 14 = -s ^ 4 := by rw [show (14 : ℕ) = 10 + 4 by rfl, pow_add, hs10]; ring
        linear_combination this - hsq
      exact hs_pow_ne1 s hs10 hs2 8 (by omega) (by omega) (by linear_combination (s ^ 4 - 1) * h4)
    · have h6 : s ^ 6 = -1 := by
        have : s ^ 16 = -s ^ 6 := by rw [show (16 : ℕ) = 10 + 6 by rfl, pow_add, hs10]; ring
        linear_combination this - hsq
      have h2' : s ^ 2 = 1 := by
        have : s ^ 8 = s ^ 6 * s ^ 2 := by ring
        rw [h, h6] at this; linear_combination this
      exact hs_pow_ne1 s hs10 hs2 2 (by omega) (by omega) h2'
    · have h8 : s ^ 8 = -1 := by
        have : s ^ 18 = -s ^ 8 := by rw [show (18 : ℕ) = 10 + 8 by rfl, pow_add, hs10]; ring
        linear_combination this - hsq
      have h1 : s = 1 := by
        have : s ^ 9 = s ^ 8 * s := by ring
        rw [h, h8] at this; linear_combination this
      exact hs_pow_ne1 s hs10 hs2 1 (by omega) (by omega) (by simpa using h1)
  have hclosed : ∀ q : Matrix (Fin 2) (Fin 2) Kˣ,
      Module.Finite K (NicholsAlgebra (valMatrix q)) → rankTwoTriple q ∈ S →
      rankTwoTriple (reflMatrix q 0) ∈ S ∧ rankTwoTriple (reflMatrix q 1) ∈ S := by
    rintro q hfin ⟨s, hs10, hs2, hq⟩
    have hinv1 : (-s ^ 7)⁻¹ = s ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination -hs10)
    have hinv2 : (s ^ 3)⁻¹ = -s ^ 7 := inv_eq_of_mul_eq_one_right (by linear_combination -hs10)
    rcases hq with hq | hq
    · refine ⟨⟨s, hs10, hs2, Or.inr ?_⟩, ⟨s, hs10, hs2, Or.inl (step1_cartan hq hfin (m := 3)
        (by linear_combination -hs10) (fun j hj1 hj3 ↦ hs_pow_ne1 s hs10 hs2 j hj1 (by omega)))⟩⟩
      rw [step0_neg_one hq hfin (fun h ↦ hs_pow_ne_neg1 s hs10 hs2 7 (by omega) (by omega)
        (by linear_combination -h)), hinv1]
      ext <;> simp [show s ^ 7 * s = s ^ 8 by ring]
    · have hs8_5 : (s ^ 8) ^ 5 = 1 := by
        calc (s ^ 8) ^ 5 = (s ^ 10) ^ 4 := by ring
          _ = (-1) ^ 4 := by rw [hs10]
          _ = 1 := by norm_num
      refine ⟨⟨s, hs10, hs2, Or.inl ?_⟩,
              ⟨-s, by rw [Even.neg_pow (by decide), hs10], by simpa using hs2, Or.inr ?_⟩⟩
      · rw [step0_neg_one hq hfin (hs_pow_ne1 s hs10 hs2 3 (by omega) (by omega)), hinv2]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · linear_combination -s * hs10
        · rfl
      · rw [step1_ord hq hfin (m := 4) (by omega) hs8_5 (fun k hk ↦ by
            interval_cases k
            · exact ⟨by simpa using hs_pow_ne1 s hs10 hs2 8 (by omega) (by omega),
                     by simpa using hs_pow_ne1 s hs10 hs2 3 (by omega) (by omega)⟩
            · exact ⟨by rw [show (s ^ 8) ^ 2 = -s ^ 6 + s ^ 6 * (s ^ 10 + 1) by ring, hs10]
                        simpa using fun h ↦ hs_pow_ne_neg1 s hs10 hs2 6 (by omega) (by omega)
                          (by linear_combination -h),
                     by rw [show (s ^ 8) ^ 1 * s ^ 3 = -s + s * (s ^ 10 + 1) by ring, hs10]
                        simpa using fun h ↦ hs_pow_ne_neg1 s hs10 hs2 1 (by omega) (by omega)
                          (by linear_combination -h)⟩
            · exact ⟨by rw [show (s ^ 8) ^ 3 = s ^ 4 + s ^ 4 * (s ^ 10 - 1) * (s ^ 10 + 1) by ring,
                          hs10]
                        simpa using hs_pow_ne1 s hs10 hs2 4 (by omega) (by omega),
                     by rw [show (s ^ 8) ^ 2 * s ^ 3 = -s ^ 9 + s ^ 9 * (s ^ 10 + 1) by ring, hs10]
                        simpa using fun h ↦ hs_pow_ne_neg1 s hs10 hs2 9 (by omega) (by omega)
                          (by linear_combination -h)⟩
            · exact ⟨by rw [show (s ^ 8) ^ 4 = -s ^ 2 + s ^ 2 * (s ^ 20 - s ^ 10 + 1) * (s ^ 10 + 1)
                          by ring, hs10]
                        simpa using fun h ↦ hs2 (by linear_combination -h),
                     by rw [show (s ^ 8) ^ 3 * s ^ 3 = s ^ 7 + s ^ 7 * (s ^ 10 - 1) * (s ^ 10 + 1)
                          by ring, hs10]
                        simpa using hs_pow_ne1 s hs10 hs2 7 (by omega) (by omega)⟩), hinv2]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -(s ^ 10 - 1) * hs10
        · ring
        · linear_combination -s ^ 3 * (s ^ 10 - 1) * hs10
  have h0 : rankTwoTriple q₀ ∈ S :=
    rankTwoTriple_mem_of_closed hfin₀ hclosed ⟨t, ht10, ht2, Or.inl hmem⟩
  rw [hpt₀] at h0
  rcases h0 with ⟨s, _, _, h | h⟩ <;> exact not_mem_of_first_neg_one hζ h

end SporadicOrbits

end NicholsAlgebra
