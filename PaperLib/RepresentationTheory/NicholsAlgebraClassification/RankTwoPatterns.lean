module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoOrbits
import Mathlib.Tactic.LinearCombination

/-!
# Rank-2 Small-Pattern Classification

This file proves the three pattern elimination theorems `pattern11_imp`, `pattern12_imp`, and
`pattern131_imp` for rank-2 diagonal Nichols algebras reachable from a uniform cube-root chamber
`(ζ, ζ, r₀)`.
-/

@[expose] public section

namespace NicholsAlgebra

section PatternClassification

variable {K : Type*} [Field K] [CharZero K]

private theorem mutualBraiding_reflMatrixWord_ne_one {q₀ : Matrix (Fin 2) (Fin 2) Kˣ}
    (w : List (Fin 2)) (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hr₀ : (q₀ 0 1 : K) * (q₀ 1 0 : K) ≠ 1) :
    (reflMatrixWord q₀ w 0 1 : K) * (reflMatrixWord q₀ w 1 0 : K) ≠ 1 := by
  induction w generalizing q₀ with
  | nil => exact hr₀
  | cons i w ih =>
    exact ih (finite_nicholsAlgebra_reflMatrix q₀ i hfin₀)
      (mutualBraiding_reflMatrix_ne_one q₀ i hfin₀ hr₀)

/-- **Pattern `[1, 1]`**: if `m(q, 0) = 1` and `m(R_0 q, 1) = 1` at a chamber `q` reachable from
`q₀ = (ζ, ζ, r₀)`, then `r₀ = ζ^2`. -/
theorem pattern11_imp {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hr₀ : r₀ ≠ 1) {w : List (Fin 2)}
    (hm0 : rootStringLen (valMatrix (reflMatrixWord q₀ w)) 0 1 = 1)
    (hm1 : rootStringLen (valMatrix (reflMatrix (reflMatrixWord q₀ w) 0)) 1 0 = 1) :
    r₀ = ζ ^ 2 := by
  set q := reflMatrixWord q₀ w
  have hfin : Module.Finite K (NicholsAlgebra (valMatrix q)) :=
    finite_nicholsAlgebra_reflMatrixWord q₀ w hfin₀
  have hfin1 := finite_nicholsAlgebra_reflMatrix q 0 hfin
  have ha0 : (q 0 0 : K) ≠ 0 := (q 0 0).ne_zero
  have hb0 : (q 1 1 : K) ≠ 0 := (q 1 1).ne_zero
  have hr₀' : (q₀ 0 1 : K) * (q₀ 1 0 : K) ≠ 1 := by
    rwa [(Prod.mk.inj (Prod.mk.inj hpt₀).2).2]
  have hr_ne1 : (q 0 1 : K) * (q 1 0 : K) ≠ 1 :=
    mutualBraiding_reflMatrixWord_ne_one w hfin₀ hr₀'
  have hspec0 := (rootStringLen_spec_of_finite (by decide : (0 : Fin 2) ≠ 1) hfin).1
  rw [hm0] at hspec0
  rcases hspec0 with ha2 | har
  · have ha_neg : (q 0 0 : K) = -1 := by
      have hfac : ((q 0 0 : K) - 1) * ((q 0 0 : K) + 1) = 0 := by linear_combination ha2
      have hne := diag_ne_one_of_finite q 0 hfin
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
    have hpq : rankTwoTriple q = (-1, (q 1 1 : K), (q 0 1 : K) * (q 1 0 : K)) :=
      Prod.ext ha_neg (Prod.ext rfl rfl)
    have hq1 := step0_neg_one hpq hfin hr_ne1
    have hspec1 := (rootStringLen_spec_of_finite (by decide : (1 : Fin 2) ≠ 0) hfin1).1
    rw [hm1] at hspec1
    have hb1_eq : (reflMatrix q 0 1 1 : K) = -((q 0 1 : K) * (q 1 0 : K)) * (q 1 1 : K) :=
      (Prod.mk.inj (Prod.mk.inj hq1).2).1
    have hr1_eq : (reflMatrix q 0 1 0 : K) * (reflMatrix q 0 0 1 : K) =
        ((q 0 1 : K) * (q 1 0 : K))⁻¹ := by
      rw [mul_comm]; exact (Prod.mk.inj (Prod.mk.inj hq1).2).2
    rw [hb1_eq, hr1_eq] at hspec1
    rcases hspec1 with hb1_2 | hbr1
    · have hb1_neg : -((q 0 1 : K) * (q 1 0 : K)) * (q 1 1 : K) = -1 := by
        have hne := diag_ne_one_of_finite (reflMatrix q 0) 1 hfin1
        rw [hb1_eq] at hne
        have hfac : (-((q 0 1 : K) * (q 1 0 : K)) * (q 1 1 : K) - 1) *
            (-((q 0 1 : K) * (q 1 0 : K)) * (q 1 1 : K) + 1) = 0 := by linear_combination hb1_2
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
      have hq1' : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) =
          (-1, -1, ((q 0 1 : K) * (q 1 0 : K))⁻¹) := by
        rw [reflMatrixWord_append]; simpa [q, hb1_neg] using hq1
      exact False.elim (orbit_superA2 hζ hpt₀ hfin₀
        (inv_ne_zero (mul_ne_zero (q 0 1).ne_zero (q 1 0).ne_zero)) (inv_ne_one.mpr hr_ne1)
        (Or.inr (Or.inl hq1')))
    · have hb_neg : (q 1 1 : K) = -1 := by
        have hr0 : (q 0 1 : K) * (q 1 0 : K) ≠ 0 := mul_ne_zero (q 0 1).ne_zero (q 1 0).ne_zero
        have hsimp : (-((q 0 1 : K) * (q 1 0 : K)) * (q 1 1 : K)) ^ 1 *
            ((q 0 1 : K) * (q 1 0 : K))⁻¹ = -(q 1 1 : K) := by
          rw [pow_one, neg_mul, neg_mul, mul_right_comm, mul_inv_cancel₀ hr0, one_mul]
        rw [hsimp] at hbr1
        linear_combination -hbr1
      have hpq' : rankTwoTriple (reflMatrixWord q₀ w) = (-1, -1, (q 0 1 : K) * (q 1 0 : K)) := by
        simpa [hb_neg] using hpq
      exact False.elim (orbit_superA2 hζ hpt₀ hfin₀
        (mul_ne_zero (q 0 1).ne_zero (q 1 0).ne_zero) hr_ne1 (Or.inr (Or.inl hpq')))
  · -- Cartan case: a * r = 1
    have har' : (q 0 0 : K) * ((q 0 1 : K) * (q 1 0 : K)) = 1 := by simpa using har
    have hq1_eq := rankTwoTriple_reflMatrix_zero_of_cartan q hm0 (by simpa using har')
    have hspec1 := (rootStringLen_spec_of_finite (by decide : (1 : Fin 2) ≠ 0) hfin1).1
    rw [hm1] at hspec1
    have hb1_eq : (reflMatrix q 0 1 1 : K) = (q 1 1 : K) :=
      (Prod.mk.inj (Prod.mk.inj hq1_eq).2).1
    have hr1_eq : (reflMatrix q 0 1 0 : K) * (reflMatrix q 0 0 1 : K) = (q 0 0 : K)⁻¹ := by
      rw [mul_comm, (Prod.mk.inj (Prod.mk.inj hq1_eq).2).2]
      exact (inv_eq_of_mul_eq_one_right har').symm
    rw [hb1_eq, hr1_eq] at hspec1
    rcases hspec1 with hb2 | hba
    · have hb_neg : (q 1 1 : K) = -1 := by
        have hne := diag_ne_one_of_finite q 1 hfin
        have hfac : ((q 1 1 : K) - 1) * ((q 1 1 : K) + 1) = 0 := by linear_combination hb2
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
      have hpq' : rankTwoTriple (reflMatrixWord q₀ w) = ((q 0 0 : K), -1, (q 0 0 : K)⁻¹) :=
        Prod.ext rfl (Prod.ext hb_neg (inv_eq_of_mul_eq_one_right har').symm)
      exact False.elim (orbit_superA2 hζ hpt₀ hfin₀ ha0 (diag_ne_one_of_finite q 0 hfin)
        (Or.inl hpq'))
    · have hba' : (q 1 1 : K) = (q 0 0 : K) := by
        have h1 : (q 1 1 : K) * (q 0 0 : K)⁻¹ = 1 := by simpa using hba
        calc (q 1 1 : K) = (q 1 1 : K) * (q 0 0 : K)⁻¹ * (q 0 0 : K) := by
              rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
          _ = (q 0 0 : K) := by rw [h1, one_mul]
      let a := (q 0 0 : K)
      let S : Set (K × K × K) := {(a, a, a⁻¹)}
      have hmem : rankTwoTriple q₀ ∈ S :=
        rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q' hfin' hq' ↦ by
          rw [Set.mem_singleton_iff] at hq'
          exact ⟨step0_cartan1 hq' hfin' (mul_inv_cancel₀ ha0),
                 step1_cartan1 hq' hfin' (mul_inv_cancel₀ ha0)⟩)
          (show rankTwoTriple q = (a, a, a⁻¹) from
            Prod.ext rfl (Prod.ext hba' (inv_eq_of_mul_eq_one_right har').symm))
      rw [hpt₀, Set.mem_singleton_iff] at hmem
      rcases Prod.mk.inj hmem with ⟨hζa, hrest⟩
      have hr_inv : r₀ = ζ⁻¹ := by rw [hζa]; exact (Prod.mk.inj hrest).2
      rw [hr_inv]; exact inv_eq_of_mul_eq_one_right (by linear_combination hζ)

/-- **Pattern `[1, 2]` with neighbor bound `m_{-1} ≤ 5 ∨ m_2 ≤ 3`**: if `m(q, 0) = 1`,
`m(R_0 q, 1) = 2`, and either `m(q, 1) ≤ 5` or `m(R_1 (R_0 q), 0) ≤ 3`, then
`r₀ = ζ^2 ∨ r₀^2 = -ζ`. -/
theorem pattern12_imp {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hr₀ : r₀ ≠ 1) {w : List (Fin 2)}
    (hm0 : rootStringLen (valMatrix (reflMatrixWord q₀ w)) 0 1 = 1)
    (hm1 : rootStringLen (valMatrix (reflMatrix (reflMatrixWord q₀ w) 0)) 1 0 = 2)
    (hbnd : rootStringLen (valMatrix (reflMatrixWord q₀ w)) 1 0 ≤ 5 ∨
      rootStringLen (valMatrix (reflMatrix (reflMatrix (reflMatrixWord q₀ w) 0) 1)) 0 1 ≤ 3) :
    r₀ = ζ ^ 2 ∨ r₀ ^ 2 = -ζ := by
  set q := reflMatrixWord q₀ w
  have hfin : Module.Finite K (NicholsAlgebra (valMatrix q)) :=
    finite_nicholsAlgebra_reflMatrixWord q₀ w hfin₀
  have hfin1 := finite_nicholsAlgebra_reflMatrix q 0 hfin
  have hfin2 := finite_nicholsAlgebra_reflMatrix (reflMatrix q 0) 1 hfin1
  have hr₀' : (q₀ 0 1 : K) * (q₀ 1 0 : K) ≠ 1 := by
    rwa [(Prod.mk.inj (Prod.mk.inj hpt₀).2).2]
  have hr_ne1 : (q 0 1 : K) * (q 1 0 : K) ≠ 1 :=
    mutualBraiding_reflMatrixWord_ne_one w hfin₀ hr₀'
  have hspec0 := (rootStringLen_spec_of_finite (by decide : (0 : Fin 2) ≠ 1) hfin).1
  rw [hm0] at hspec0
  rcases hspec0 with ha2 | har
  · -- Subcase 2b: a = -1
    have ha_neg : (q 0 0 : K) = -1 := by
      have hne := diag_ne_one_of_finite q 0 hfin
      have hfac : ((q 0 0 : K) - 1) * ((q 0 0 : K) + 1) = 0 := by linear_combination ha2
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
    set b : K := (q 1 1 : K)
    set r : K := (q 0 1 : K) * (q 1 0 : K)
    have hpq : rankTwoTriple q = (-1, b, r) := Prod.ext ha_neg (Prod.ext rfl rfl)
    have hq1 := step0_neg_one hpq hfin hr_ne1
    set b1 : K := -r * b
    set r1 : K := r⁻¹
    have hspec1 := rootStringLen_spec_of_finite (by decide : (1 : Fin 2) ≠ 0) hfin1
    rw [hm1] at hspec1
    have hb1_eq : (reflMatrix q 0 1 1 : K) = b1 := (Prod.mk.inj (Prod.mk.inj hq1).2).1
    have hr1_eq : (reflMatrix q 0 1 0 : K) * (reflMatrix q 0 0 1 : K) = r1 := by
      rw [mul_comm]; exact (Prod.mk.inj (Prod.mk.inj hq1).2).2
    have hb1_ne1 : b1 ≠ 1 := by rw [← hb1_eq]; exact diag_ne_one_of_finite (reflMatrix q 0) 1 hfin1
    have hb1_ne0 : b1 ≠ 0 := by rw [← hb1_eq]; exact (reflMatrix q 0 1 1).ne_zero
    have hr1_ne1 : r1 ≠ 1 := inv_ne_one.mpr hr_ne1
    have hbr1_ne1 : b1 * r1 ≠ 1 := by
      have h := (hspec1.2 1 (by omega)).2
      rwa [hb1_eq, hr1_eq, pow_one] at h
    have hb1_sq_ne1 : b1 ^ 2 ≠ 1 := by
      have h := (hspec1.2 1 (by omega)).1
      rwa [hb1_eq] at h
    have hspec1_end : b1 ^ 3 = 1 ∨ b1 ^ 2 * r1 = 1 := by
      have h := hspec1.1
      rwa [hb1_eq, hr1_eq] at h
    rcases hspec1_end with hb1_3 | hb1_cart
    · -- Subcase 2d: b1^3 = 1 (write w1 = b1)
      set w1 : K := b1
      have hw1_3 : w1 ^ 3 = 1 := hb1_3
      have hw1_1 : w1 ≠ 1 := hb1_ne1
      have hw1_ne0 : w1 ≠ 0 := hb1_ne0
      have hb_ne1 : b ≠ 1 := diag_ne_one_of_finite q 1 hfin
      have hb_ne0 : b ≠ 0 := (q 1 1).ne_zero
      have hr1_eq' : r1 = -w1 ^ 2 * b := by
        have h1 : w1 = -r * b := rfl
        have hr0 : r ≠ 0 := mul_ne_zero (q 0 1).ne_zero (q 1 0).ne_zero
        calc r1 = 1 * r⁻¹ := (one_mul _).symm
          _ = w1 ^ 3 * r⁻¹ := by rw [hw1_3]
          _ = w1 ^ 2 * (-r * b) * r⁻¹ := by rw [show w1 ^ 3 = w1 ^ 2 * w1 by ring, h1]
          _ = -w1 ^ 2 * b * (r * r⁻¹) := by ring
          _ = -w1 ^ 2 * b := by rw [mul_inv_cancel₀ hr0, mul_one]
      have hr_eq' : r = -w1 * b⁻¹ := by
        have hr0 : r ≠ 0 := mul_ne_zero (q 0 1).ne_zero (q 1 0).ne_zero
        have h1 : r * (-w1 ^ 2 * b) = 1 := by rw [← hr1_eq']; exact mul_inv_cancel₀ hr0
        calc r = r * (-w1 ^ 2 * b) * (-w1 * b⁻¹) := by
              have hprod : (-w1 ^ 2 * b) * (-w1 * b⁻¹) = 1 := by
                rw [show (-w1 ^ 2 * b) * (-w1 * b⁻¹) = w1 ^ 3 * (b * b⁻¹) by ring,
                  hw1_3, mul_inv_cancel₀ hb_ne0, mul_one]
              rw [mul_assoc, hprod, mul_one]
          _ = -w1 * b⁻¹ := by rw [h1, one_mul]
      have hq1_pt : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-1, w1, -w1 ^ 2 * b) := by
        rw [reflMatrixWord_append]; simpa [q, hr1_eq'] using hq1
      have hq2 := step1_ord2 hq1 hfin1 hw1_3 hw1_1 hr1_ne1 hbr1_ne1
      have hq2_pt : rankTwoTriple (reflMatrix (reflMatrix q 0) 1) =
          (-w1 ^ 2 * b ^ 2, w1, -b⁻¹) := by
        rw [hq2, hr1_eq']
        have hinv : (-w1 ^ 2 * b)⁻¹ = -w1 * b⁻¹ := by rw [← hr1_eq', inv_inv]; exact hr_eq'
        rw [hinv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · linear_combination -w1 ^ 2 * b ^ 2 * hw1_3
        · rfl
        · linear_combination -b⁻¹ * hw1_3
      have ha2_ne1 : -w1 ^ 2 * b ^ 2 ≠ 1 := by
        have h := diag_ne_one_of_finite (reflMatrix (reflMatrix q 0) 1) 0 hfin2
        rwa [show (reflMatrix (reflMatrix q 0) 1 0 0 : K) = -w1 ^ 2 * b ^ 2 from
          (Prod.mk.inj hq2_pt).1] at h
      have hb_ne_neg1 : b ≠ -1 := by
        intro h; apply hbr1_ne1; rw [hr1_eq', h]; linear_combination hw1_3
      have hb_ne_negw : b ≠ -w1 := by
        intro h; apply hr1_ne1; rw [hr1_eq', h]; linear_combination hw1_3
      -- Dispatch on the 8 algebraic families of (2d)!
      have hdispatch : b = w1 ∨ b = w1 ^ 2 ∨ b = -w1 ^ 2 ∨ b ^ 2 = -1 ∨ b ^ 2 = -w1 ^ 2 ∨
          b ^ 3 = -w1 ^ 2 ∨ b ^ 4 = -w1 ^ 2 ∨ b ^ 5 = 1 := by
        rcases hbnd with hm_p0 | hm_p2
        · -- m(q, 1) ≤ 5 at q = (-1, b, -w1 * b⁻¹)
          have hspec_p0 := (rootStringLen_spec_of_finite (by decide : (1 : Fin 2) ≠ 0) hfin).1
          have hmul_comm : (q 1 0 : K) * (q 0 1 : K) = -w1 * b⁻¹ := by
            rw [mul_comm]; exact hr_eq'
          rw [hmul_comm] at hspec_p0
          have hm_pos : 1 ≤ rootStringLen (valMatrix q) 1 0 :=
            rootStringLen_pos_of_ne_one (by decide) (isAdmissibleAt_of_finite _ 1 0 hfin)
              (by rwa [mul_comm])
          set k := rootStringLen (valMatrix q) 1 0
          interval_cases k
          · rcases hspec_p0 with h1 | h2
            · exfalso
              have hfac : (b - 1) * (b + 1) = 0 := by linear_combination h1
              rcases mul_eq_zero.mp hfac with h | h
              · exact hb_ne1 (sub_eq_zero.mp h)
              · exact hb_ne_neg1 (eq_neg_of_add_eq_zero_left h)
            · exfalso
              have h3 : -w1 = 1 := by
                have : b ^ 1 * (-w1 * b⁻¹) = -w1 := by
                  rw [pow_one, mul_left_comm, mul_inv_cancel₀ hb_ne0, mul_one]
                rwa [this] at h2
              exact cubeRoot_ne_neg_one hw1_3 (by linear_combination -h3)
          · rcases hspec_p0 with h1 | h2
            · have hfac : (b - 1) * (b - w1) * (b - w1 ^ 2) = 0 := by
                have hsum := cubeRoot_add_sq_add_one hw1_3 hw1_1
                linear_combination h1 - (b ^ 2 - b) * hsum + b * hw1_3 - hw1_3
              rcases mul_eq_zero.mp hfac with h12 | h3
              · rcases mul_eq_zero.mp h12 with h1' | h2'
                · exact absurd (sub_eq_zero.mp h1') hb_ne1
                · exact Or.inl (sub_eq_zero.mp h2')
              · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
            · have hb_eq : b = -w1 ^ 2 := by
                have h3 : -w1 * b = 1 := by
                  have : b ^ 2 * (-w1 * b⁻¹) = -w1 * b := by
                    rw [sq, mul_left_comm, mul_assoc, mul_inv_cancel₀ hb_ne0, mul_one, mul_comm]
                  rwa [this] at h2
                linear_combination -w1 ^ 2 * h3 - b * hw1_3
              exact Or.inr (Or.inr (Or.inl hb_eq))
          · rcases hspec_p0 with h1 | h2
            · have hfac : (b ^ 2 - 1) * (b ^ 2 + 1) = 0 := by linear_combination h1
              rcases mul_eq_zero.mp hfac with h1' | h2'
              · exfalso
                have hf2 : (b - 1) * (b + 1) = 0 := by linear_combination h1'
                rcases mul_eq_zero.mp hf2 with ha | hb'
                · exact hb_ne1 (sub_eq_zero.mp ha)
                · exact hb_ne_neg1 (eq_neg_of_add_eq_zero_left hb')
              · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2'))))
            · have hb2_eq : b ^ 2 = -w1 ^ 2 := by
                have h3 : -w1 * b ^ 2 = 1 := by
                  have : b ^ 3 * (-w1 * b⁻¹) = -w1 * b ^ 2 := by
                    rw [show b ^ 3 = b ^ 2 * b by ring, mul_left_comm, mul_assoc,
                      mul_inv_cancel₀ hb_ne0, mul_one, mul_comm]
                  rwa [this] at h2
                linear_combination -w1 ^ 2 * h3 - b ^ 2 * hw1_3
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb2_eq))))
          · rcases hspec_p0 with h1 | h2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
            · have hb3_eq : b ^ 3 = -w1 ^ 2 := by
                have h3 : -w1 * b ^ 3 = 1 := by
                  have : b ^ 4 * (-w1 * b⁻¹) = -w1 * b ^ 3 := by
                    rw [show b ^ 4 = b ^ 3 * b by ring, mul_left_comm, mul_assoc,
                      mul_inv_cancel₀ hb_ne0, mul_one, mul_comm]
                  rwa [this] at h2
                linear_combination -w1 ^ 2 * h3 - b ^ 3 * hw1_3
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb3_eq)))))
          · rcases hspec_p0 with h1 | h2
            · have hfac : (b ^ 3 - 1) * (b ^ 3 + 1) = 0 := by linear_combination h1
              rcases mul_eq_zero.mp hfac with h3p | h3n
              · have hfac' : (b - 1) * (b - w1) * (b - w1 ^ 2) = 0 := by
                  have hsum := cubeRoot_add_sq_add_one hw1_3 hw1_1
                  linear_combination h3p - (b ^ 2 - b) * hsum + b * hw1_3 - hw1_3
                rcases mul_eq_zero.mp hfac' with h12 | h3
                · rcases mul_eq_zero.mp h12 with h1' | h2'
                  · exact absurd (sub_eq_zero.mp h1') hb_ne1
                  · exact Or.inl (sub_eq_zero.mp h2')
                · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
              · have hfac' : (b + 1) * (b + w1) * (b + w1 ^ 2) = 0 := by
                  have hsum := cubeRoot_add_sq_add_one hw1_3 hw1_1
                  linear_combination h3n + (b ^ 2 + b) * hsum + b * hw1_3 + hw1_3
                rcases mul_eq_zero.mp hfac' with h12 | h3
                · rcases mul_eq_zero.mp h12 with h1' | h2'
                  · exact absurd (eq_neg_of_add_eq_zero_left h1') hb_ne_neg1
                  · exact absurd (eq_neg_of_add_eq_zero_left h2') hb_ne_negw
                · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h3)))
            · have hb4_eq : b ^ 4 = -w1 ^ 2 := by
                have h3 : -w1 * b ^ 4 = 1 := by
                  have : b ^ 5 * (-w1 * b⁻¹) = -w1 * b ^ 4 := by
                    rw [show b ^ 5 = b ^ 4 * b by ring, mul_left_comm, mul_assoc,
                      mul_inv_cancel₀ hb_ne0, mul_one, mul_comm]
                  rwa [this] at h2
                linear_combination -w1 ^ 2 * h3 - b ^ 4 * hw1_3
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb4_eq))))))
        · -- m(q2, 0) ≤ 3 at q2 = (-w1^2 * b^2, w1, -b⁻¹)
          have hspec_p2 := (rootStringLen_spec_of_finite (by decide : (0 : Fin 2) ≠ 1) hfin2).1
          have ha2_eq : (reflMatrix (reflMatrix q 0) 1 0 0 : K) = -w1 ^ 2 * b ^ 2 :=
            (Prod.mk.inj hq2_pt).1
          have hr2_eq : (reflMatrix (reflMatrix q 0) 1 0 1 : K) *
              (reflMatrix (reflMatrix q 0) 1 1 0 : K) = -b⁻¹ :=
            (Prod.mk.inj (Prod.mk.inj hq2_pt).2).2
          rw [ha2_eq, hr2_eq] at hspec_p2
          have hr2_ne1 : -b⁻¹ ≠ 1 := fun h ↦ hb_ne_neg1 (by
            have : b * (-b⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel₀ hb_ne0]
            linear_combination -b * h + this)
          have hm_pos : 1 ≤ rootStringLen (valMatrix (reflMatrix (reflMatrix q 0) 1)) 0 1 :=
            rootStringLen_pos_of_ne_one (by decide) (isAdmissibleAt_of_finite _ 0 1 hfin2)
              (by rwa [hr2_eq])
          set k := rootStringLen (valMatrix (reflMatrix (reflMatrix q 0) 1)) 0 1
          interval_cases k
          · rcases hspec_p2 with h1 | h2
            · have hfac : (-w1 ^ 2 * b ^ 2 - 1) * (-w1 ^ 2 * b ^ 2 + 1) = 0 := by
                linear_combination h1
              have hneg : -w1 ^ 2 * b ^ 2 = -1 :=
                eq_neg_of_add_eq_zero_left
                  ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ha2_ne1))
              have hfac2 : (b - w1 ^ 2) * (b + w1 ^ 2) = 0 := by
                linear_combination -w1 * hneg - b ^ 2 * hw1_3 - w1 * hw1_3
              rcases mul_eq_zero.mp hfac2 with hpos | hng
              · exact Or.inr (Or.inl (sub_eq_zero.mp hpos))
              · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left hng)))
            · have hbw : b = w1 := by
                have h3 : w1 ^ 2 * b = 1 := by
                  have : (-w1 ^ 2 * b ^ 2) ^ 1 * (-b⁻¹) = w1 ^ 2 * b := by
                    rw [pow_one, show (-w1 ^ 2 * b ^ 2) * (-b⁻¹) = w1 ^ 2 * b * (b * b⁻¹) by ring,
                      mul_inv_cancel₀ hb_ne0, mul_one]
                  rwa [this] at h2
                linear_combination w1 * h3 - b * hw1_3
              exact Or.inl hbw
          · rcases hspec_p2 with h1 | h2
            · have hb6 : b ^ 6 = -1 := by
                linear_combination -h1 - b ^ 6 * (w1 ^ 3 + 1) * hw1_3
              have hfac : (b ^ 2 + 1) * (b ^ 2 + w1) * (b ^ 2 + w1 ^ 2) = 0 := by
                have hsum := cubeRoot_add_sq_add_one hw1_3 hw1_1
                linear_combination hb6 + (b ^ 4 + b ^ 2) * hsum + b ^ 2 * hw1_3 + hw1_3
              rcases mul_eq_zero.mp hfac with h12 | h3
              · rcases mul_eq_zero.mp h12 with h1' | h2'
                · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h1'))))
                · exfalso
                  exact ha2_ne1 (by linear_combination -w1 ^ 2 * h2' + hw1_3)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h3)))))
            · have hb3_eq : b ^ 3 = -w1 ^ 2 := by
                have h3 : -w1 * b ^ 3 = 1 := by
                  have : (-w1 ^ 2 * b ^ 2) ^ 2 * (-b⁻¹) = -w1 * b ^ 3 := by
                    rw [show (-w1 ^ 2 * b ^ 2) ^ 2 * (-b⁻¹) =
                        -w1 * w1 ^ 3 * b ^ 3 * (b * b⁻¹) by ring,
                      hw1_3, mul_inv_cancel₀ hb_ne0, mul_one, mul_one]
                  rwa [this] at h2
                linear_combination -w1 ^ 2 * h3 - b ^ 3 * hw1_3
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb3_eq)))))
          · rcases hspec_p2 with h1 | h2
            · have hfac : ((-w1 ^ 2 * b ^ 2) ^ 2 - 1) * ((-w1 ^ 2 * b ^ 2) ^ 2 + 1) = 0 := by
                linear_combination h1
              rcases mul_eq_zero.mp hfac with h1' | h2'
              · have hfac2 : (-w1 ^ 2 * b ^ 2 - 1) * (-w1 ^ 2 * b ^ 2 + 1) = 0 := by
                  linear_combination h1'
                have hneg : -w1 ^ 2 * b ^ 2 = -1 :=
                  eq_neg_of_add_eq_zero_left
                    ((mul_eq_zero.mp hfac2).resolve_left (sub_ne_zero.mpr ha2_ne1))
                have hfac3 : (b - w1 ^ 2) * (b + w1 ^ 2) = 0 := by
                  linear_combination -w1 * hneg - b ^ 2 * hw1_3 - w1 * hw1_3
                rcases mul_eq_zero.mp hfac3 with hpos | hng
                · exact Or.inr (Or.inl (sub_eq_zero.mp hpos))
                · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left hng)))
              · have hb4_eq : b ^ 4 = -w1 ^ 2 := by
                  linear_combination w1 ^ 2 * h2' - b ^ 4 * (w1 ^ 3 + 1) * hw1_3
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb4_eq))))))
            · have hb5_eq : b ^ 5 = 1 := by
                have : (-w1 ^ 2 * b ^ 2) ^ 3 * (-b⁻¹) = b ^ 5 := by
                  rw [show (-w1 ^ 2 * b ^ 2) ^ 3 * (-b⁻¹) =
                      (w1 ^ 3) ^ 2 * b ^ 5 * (b * b⁻¹) by ring,
                    hw1_3, one_pow, one_mul, mul_inv_cancel₀ hb_ne0, mul_one]
                rwa [this] at h2
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb5_eq))))))
      rcases hdispatch with hbw | hbw | hbw | hb2 | hb2 | hb3 | hb4 | hb5
      · have hq1' : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-1, w1, -1) := by
          rw [hq1_pt, hbw]; refine Prod.ext rfl (Prod.ext rfl (by linear_combination -hw1_3))
        exact False.elim (orbit_2d1 hζ hpt₀ hfin₀ hw1_3 hw1_1 hq1')
      · have hq1' : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-1, w1, -w1) := by
          rw [hq1_pt, hbw]; refine Prod.ext rfl (Prod.ext rfl (by linear_combination -w1 * hw1_3))
        exact False.elim (orbit_2d2 hζ hpt₀ hfin₀ hw1_3 hw1_1 hq1')
      · have hq1' : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-1, w1, w1) := by
          rw [hq1_pt, hbw]; refine Prod.ext rfl (Prod.ext rfl (by linear_combination w1 * hw1_3))
        exact False.elim (orbit_2d3 hζ hpt₀ hfin₀ hw1_3 hw1_1 hq1')
      · exact False.elim (orbit_2d4 hζ hpt₀ hfin₀ hw1_3 hw1_1 hb2 (Or.inl hq1_pt))
      · exact Or.inr (orbit_2d5 hζ hpt₀ hfin₀ hw1_3 hw1_1 hb2 (Or.inl hq1_pt))
      · exact False.elim (orbit_2d6 hζ hpt₀ hfin₀ hw1_3 hw1_1 hb3 hq1_pt)
      · exact False.elim (orbit_2d7 hζ hpt₀ hfin₀ hw1_3 hw1_1 hb4 hq1_pt)
      · exact False.elim (orbit_2d8 hζ hpt₀ hfin₀ hw1_3 hw1_1 hb5 hb_ne1 hq1_pt)
    · -- Subcase 2b(i): b1^2 * r1 = 1 -> 2-chamber super-B_2 orbit
      have hr1_eq' : r1 = (b1 ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hb1_cart
      have hr_eq' : r = b1 ^ 2 := by
        have h1 : r⁻¹ = (b1 ^ 2)⁻¹ := hr1_eq'
        exact inv_injective h1
      have hb_eq' : b = -b1⁻¹ := by
        have h1 : b1 = -r * b := rfl
        rw [hr_eq'] at h1
        calc b = -b1⁻¹ * (-(b1 ^ 2) * b) * b1⁻¹ := by
              rw [show -b1⁻¹ * (-(b1 ^ 2) * b) * b1⁻¹ = b * (b1 * b1⁻¹) * (b1 * b1⁻¹) by ring,
                mul_inv_cancel₀ hb1_ne0, mul_one, mul_one]
          _ = -b1⁻¹ := by rw [← h1, mul_assoc, mul_inv_cancel₀ hb1_ne0, mul_one]
      let S : Set (K × K × K) := {(-1, b1, (b1 ^ 2)⁻¹), (-1, -b1⁻¹, b1 ^ 2)}
      have h0 : rankTwoTriple q₀ ∈ S :=
        rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q' hfin' hq' ↦ by
          rcases hq' with hq' | hq'
          · refine ⟨Or.inr ?_, Or.inl (step1_cartan hq' hfin' (m := 2)
              (mul_inv_cancel₀ (pow_ne_zero 2 hb1_ne0)) (fun j hj1 hj2 ↦ by
                interval_cases j
                · simpa using hb1_ne1
                · exact hb1_sq_ne1))⟩
            rw [step0_neg_one hq' hfin' (by rwa [← hr1_eq']), inv_inv]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rfl
            · rw [sq, neg_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hb1_ne0, mul_one]
            · rfl
          · refine ⟨Or.inl ?_, Or.inr (step1_cartan hq' hfin' (m := 2)
              (by rw [neg_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hb1_ne0)])
              (fun j hj1 hj2 ↦ by
                interval_cases j
                · rw [pow_one]; intro h
                  exact hb1_sq_ne1 (by
                    have : b1 = -1 := by
                      have h' : -b1⁻¹ * b1 = 1 * b1 := congrArg (· * b1) h
                      rw [neg_mul, inv_mul_cancel₀ hb1_ne0, one_mul] at h'; exact h'.symm
                    rw [this]; norm_num)
                · rw [neg_sq, inv_pow]; exact inv_ne_one.mpr hb1_sq_ne1))⟩
            rw [step0_neg_one hq' hfin' hb1_sq_ne1]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rfl
            · rw [sq, neg_mul, mul_neg, neg_neg, mul_assoc, mul_inv_cancel₀ hb1_ne0, mul_one]
            · rfl)
          (Or.inr (by rw [hpq, hb_eq', hr_eq']; rfl))
      rw [hpt₀] at h0
      rcases h0 with h | h <;> exact False.elim (not_mem_of_first_neg_one hζ h)
  · -- Subcase 2a: a * r = 1
    have har' : (q 0 0 : K) * ((q 0 1 : K) * (q 1 0 : K)) = 1 := by simpa using har
    set a : K := (q 0 0 : K)
    set b : K := (q 1 1 : K)
    have ha0 : a ≠ 0 := (q 0 0).ne_zero
    have ha1 : a ≠ 1 := diag_ne_one_of_finite q 0 hfin
    have hb1 : b ≠ 1 := diag_ne_one_of_finite q 1 hfin
    have hq1_eq := rankTwoTriple_reflMatrix_zero_of_cartan q hm0 (by simpa using har')
    have hpq : rankTwoTriple q = (a, b, a⁻¹) :=
      Prod.ext rfl (Prod.ext rfl (inv_eq_of_mul_eq_one_right har').symm)
    have hspec1 := rootStringLen_spec_of_finite (by decide : (1 : Fin 2) ≠ 0) hfin1
    rw [hm1] at hspec1
    have hb_eq1 : (reflMatrix q 0 1 1 : K) = b := (Prod.mk.inj (Prod.mk.inj hq1_eq).2).1
    have hr_eq1 : (reflMatrix q 0 1 0 : K) * (reflMatrix q 0 0 1 : K) = a⁻¹ := by
      rw [mul_comm, (Prod.mk.inj (Prod.mk.inj hq1_eq).2).2]
      exact (inv_eq_of_mul_eq_one_right har').symm
    have hb2_ne1 : b ^ 2 ≠ 1 := by have h := (hspec1.2 1 (by omega)).1; rwa [hb_eq1] at h
    have hba_ne1 : b * a⁻¹ ≠ 1 := by
      have h := (hspec1.2 1 (by omega)).2; rwa [hb_eq1, hr_eq1, pow_one] at h
    have hspec1_end : b ^ 3 = 1 ∨ b ^ 2 * a⁻¹ = 1 := by
      have h := hspec1.1
      rwa [hb_eq1, hr_eq1] at h
    rcases hspec1_end with hb3 | hb2a
    · -- Subcase 2a(ii): b^3 = 1 -> 2-chamber orbit {(a, b, a⁻¹), (b * a⁻¹, b, b^2 * a)}
      let S : Set (K × K × K) := {(a, b, a⁻¹), (b * a⁻¹, b, b ^ 2 * a)}
      have h0 : rankTwoTriple q₀ ∈ S :=
        rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q' hfin' hq' ↦ by
          rcases hq' with hq' | hq'
          · refine ⟨Or.inl (step0_cartan1 hq' hfin' (mul_inv_cancel₀ ha0)), Or.inr ?_⟩
            rw [step1_ord2 hq' hfin' hb3 hb1 (inv_ne_one.mpr ha1) hba_ne1, inv_inv]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rw [show b * (a⁻¹) ^ 2 * a = b * a⁻¹ * (a⁻¹ * a) by ring,
                inv_mul_cancel₀ ha0, mul_one]
            · rfl
            · rfl
          · have hinv : (b ^ 2 * a)⁻¹ = b * a⁻¹ := inv_eq_of_mul_eq_one_right (by
              rw [show (b ^ 2 * a) * (b * a⁻¹) = b ^ 3 * (a * a⁻¹) by ring,
                hb3, mul_inv_cancel₀ ha0, mul_one])
            have hb2a_ne1 : b ^ 2 * a ≠ 1 := by
              intro h; apply hba_ne1
              have : (b * a⁻¹) * (b ^ 2 * a) = 1 := by
                rw [show (b * a⁻¹) * (b ^ 2 * a) = b ^ 3 * (a⁻¹ * a) by ring,
                  hb3, inv_mul_cancel₀ ha0, mul_one]
              rwa [h, mul_one] at this
            have hba_ne1' : b * (b ^ 2 * a) ≠ 1 := by
              rw [show b * (b ^ 2 * a) = b ^ 3 * a by ring, hb3, one_mul]; exact ha1
            refine ⟨Or.inr (step0_cartan1 hq' hfin' (by
              rw [show (b * a⁻¹) * (b ^ 2 * a) = b ^ 3 * (a⁻¹ * a) by ring,
                hb3, inv_mul_cancel₀ ha0, mul_one])), Or.inl ?_⟩
            rw [step1_ord2 hq' hfin' hb3 hb1 hb2a_ne1 hba_ne1', hinv]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rw [show b * (b ^ 2 * a) ^ 2 * (b * a⁻¹) = (b ^ 3) ^ 2 * a * (a * a⁻¹) by ring,
                hb3, one_pow, one_mul, mul_inv_cancel₀ ha0, mul_one]
            · rfl
            · linear_combination a⁻¹ * hb3)
          (Or.inl hpq)
      rw [hpt₀] at h0
      rcases h0 with h | h
      · rcases Prod.mk.inj h with ⟨hζa, hrest⟩
        have hr_inv : r₀ = ζ⁻¹ := by rw [hζa]; exact (Prod.mk.inj hrest).2
        exact Or.inl (by rw [hr_inv]; exact inv_eq_of_mul_eq_one_right (by linear_combination hζ))
      · rcases Prod.mk.inj h with ⟨h1, hrest⟩
        have h2 : ζ = b := (Prod.mk.inj hrest).1
        have h3 : r₀ = b ^ 2 * a := (Prod.mk.inj hrest).2
        have ha_eq1 : a = 1 := by
          have hb0 : b ≠ 0 := (q 1 1).ne_zero
          have hba : b * a⁻¹ = b := h1.symm.trans h2
          have : a⁻¹ = 1 := mul_left_cancel₀ hb0 (by simpa using hba)
          exact inv_eq_one.mp this
        exact absurd ha_eq1 ha1
    · -- Subcase 2a(i): b^2 * a⁻¹ = 1 (a = b^2) -> 1-chamber B_2 orbit {(b^2, b, (b^2)⁻¹)}
      have ha_eq : a = b ^ 2 := by
        calc a = b ^ 2 * a⁻¹ * a := by rw [hb2a, one_mul]
          _ = b ^ 2 := by rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
      let S : Set (K × K × K) := {(b ^ 2, b, (b ^ 2)⁻¹)}
      have h0 : rankTwoTriple q₀ ∈ S :=
        rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q' hfin' hq' ↦ by
          rw [Set.mem_singleton_iff] at hq'
          exact ⟨step0_cartan1 hq' hfin' (mul_inv_cancel₀ (ha_eq ▸ ha0)),
                 step1_cartan hq' hfin' (m := 2) (mul_inv_cancel₀ (ha_eq ▸ ha0))
                   (fun j hj1 hj2 ↦ by
                     interval_cases j
                     · simpa using hb1
                     · exact hb2_ne1)⟩)
          (Set.mem_singleton_iff.mpr (by rw [← ha_eq]; exact hpq))
      rw [hpt₀, Set.mem_singleton_iff] at h0
      rcases Prod.mk.inj h0 with ⟨h1, hrest⟩
      have h2 : ζ = b := (Prod.mk.inj hrest).1
      exact False.elim (cubeRoot_sq_ne_self hζ hζ_ne (by rw [h2]; exact h1.symm.trans h2))

/-- **Pattern `[1, 3, 1]` with neighbor bound `m_{-1} ≤ 5`**: if `m(q, 0) = 1`, `m(R_0 q, 1) = 3`,
`m(R_1 (R_0 q), 0) = 1`, and `m(q, 1) ≤ 5`, then `r₀ = ζ^2 ∨ r₀^2 = -ζ`. -/
theorem pattern131_imp {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hr₀ : r₀ ≠ 1) {w : List (Fin 2)}
    (hm0 : rootStringLen (valMatrix (reflMatrixWord q₀ w)) 0 1 = 1)
    (hm1 : rootStringLen (valMatrix (reflMatrix (reflMatrixWord q₀ w) 0)) 1 0 = 3)
    (hm2 : rootStringLen (valMatrix (reflMatrix (reflMatrix (reflMatrixWord q₀ w) 0) 1)) 0 1 = 1)
    (hbnd : rootStringLen (valMatrix (reflMatrixWord q₀ w)) 1 0 ≤ 5) :
    r₀ = ζ ^ 2 ∨ r₀ ^ 2 = -ζ := by
  set q := reflMatrixWord q₀ w
  set q1 := reflMatrix q 0
  set q2 := reflMatrix q1 1
  have hfin := finite_nicholsAlgebra_reflMatrixWord q₀ w hfin₀
  have hfin1 := finite_nicholsAlgebra_reflMatrix q 0 hfin
  have hfin2 := finite_nicholsAlgebra_reflMatrix q1 1 hfin1
  have hr₀' : (q₀ 0 1 : K) * (q₀ 1 0 : K) ≠ 1 := by
    rwa [(Prod.mk.inj (Prod.mk.inj hpt₀).2).2]
  have hr_ne1 : (q 0 1 : K) * (q 1 0 : K) ≠ 1 :=
    mutualBraiding_reflMatrixWord_ne_one w hfin₀ hr₀'
  have hr1_ne1 : (q1 0 1 : K) * (q1 1 0 : K) ≠ 1 :=
    mutualBraiding_reflMatrix_ne_one q 0 hfin hr_ne1
  have hr2_ne1 : (q2 0 1 : K) * (q2 1 0 : K) ≠ 1 :=
    mutualBraiding_reflMatrix_ne_one q1 1 hfin1 hr1_ne1
  -- Analyze at q1 = (a1, b1, r1), where m(q1, 0) = 1 (by rootStringLen_reflMatrix!), m(q1, 1) = 3,
  -- q = R_0(q1), q2 = R_1(q1), m(q2, 0) = 1.
  have hm1_0 : rootStringLen (valMatrix q1) 0 1 = 1 := by
    rw [rootStringLen_reflMatrix q 0 1 (isAdmissibleAt_of_finite _ 0 1 hfin), hm0]
  set a1 : K := (q1 0 0 : K)
  set b1 : K := (q1 1 1 : K)
  set r1 : K := (q1 0 1 : K) * (q1 1 0 : K)
  have ha1_ne0 : a1 ≠ 0 := (q1 0 0).ne_zero
  have hb1_ne0 : b1 ≠ 0 := (q1 1 1).ne_zero
  have hr1_ne0 : r1 ≠ 0 := mul_ne_zero (q1 0 1).ne_zero (q1 1 0).ne_zero
  have ha1_ne1 : a1 ≠ 1 := diag_ne_one_of_finite q1 0 hfin1
  have hb1_ne1 : b1 ≠ 1 := diag_ne_one_of_finite q1 1 hfin1
  have hspec1_0 := (rootStringLen_spec_of_finite (by decide : (0 : Fin 2) ≠ 1) hfin1).1
  rw [hm1_0] at hspec1_0
  have hspec1_1 := rootStringLen_spec_of_finite (by decide : (1 : Fin 2) ≠ 0) hfin1
  rw [hm1] at hspec1_1
  have hb1_sq_ne1 : b1 ^ 2 ≠ 1 := (hspec1_1.2 1 (by omega)).1
  have hb1_cube_ne1 : b1 ^ 3 ≠ 1 := (hspec1_1.2 2 (by omega)).1
  have hspec1_1_end : b1 ^ 4 = 1 ∨ b1 ^ 3 * r1 = 1 := by
    have h := hspec1_1.1
    change b1 ^ 4 = 1 ∨ b1 ^ 3 * ((q1 1 0 : K) * (q1 0 1 : K)) = 1 at h
    rwa [mul_comm (q1 1 0 : K) (q1 0 1 : K)] at h
  rcases hspec1_1_end with hb1_4 | hb1_cart
  · -- Case 3B: b1^4 = 1, so b1^2 = -1 (write i = b1)
    have hi2 : b1 ^ 2 = -1 := by
      have hfac : (b1 ^ 2 - 1) * (b1 ^ 2 + 1) = 0 := by linear_combination hb1_4
      exact eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hb1_sq_ne1))
    have hq2_pt : rankTwoTriple q2 = (b1 * r1 ^ 3 * a1, b1, -r1⁻¹) := by
      have h := rankTwoTriple_reflMatrix_one_of_ord q1 hm1 (by omega) hb1_4
      change rankTwoTriple q2 = (b1 * r1 ^ 3 * a1, b1, b1 ^ 2 * r1⁻¹) at h
      rw [h, hi2, neg_one_mul]
    have ha2_eq : (q2 0 0 : K) = b1 * r1 ^ 3 * a1 := (Prod.mk.inj hq2_pt).1
    have hr2_eq : (q2 0 1 : K) * (q2 1 0 : K) = -r1⁻¹ := (Prod.mk.inj (Prod.mk.inj hq2_pt).2).2
    have hspec2 := (rootStringLen_spec_of_finite (by decide : (0 : Fin 2) ≠ 1) hfin2).1
    rw [hm2, ha2_eq, hr2_eq] at hspec2
    have ha2_ne1 : b1 * r1 ^ 3 * a1 ≠ 1 := by
      rw [← ha2_eq]; exact diag_ne_one_of_finite q2 0 hfin2
    have h1_0_or : a1 = -1 ∨ a1 * r1 = 1 := by
      rcases hspec1_0 with h | h
      · have hfac : (a1 - 1) * (a1 + 1) = 0 := by linear_combination h
        exact Or.inl (eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ha1_ne1)))
      · exact Or.inr (by change a1 ^ 1 * r1 = 1 at h; rwa [pow_one] at h)
    have h2_0_or : b1 * r1 ^ 3 * a1 = -1 ∨ (b1 * r1 ^ 3 * a1) * (-r1⁻¹) = 1 := by
      rcases hspec2 with h | h
      · have hfac : (b1 * r1 ^ 3 * a1 - 1) * (b1 * r1 ^ 3 * a1 + 1) = 0 := by linear_combination h
        exact Or.inl (eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ha2_ne1)))
      · exact Or.inr (by simpa using h)
    rcases h1_0_or with ha1_neg | ha1_cart
    · rcases h2_0_or with ha2_neg | ha2_cart
      · -- 3B(i): a1 = -1, -b1 * r1^3 = -1 => r1^3 = -b1 = b1^3 => (r1 * (-b1))^3 = 1
        set w1 : K := -b1 * r1
        have hr1_eq : r1 = w1 * b1 := by
          have : w1 * b1 = -b1 ^ 2 * r1 := by ring
          rw [hi2] at this; linear_combination -this
        have hw1_3 : w1 ^ 3 = 1 := by
          have h1 : b1 * r1 ^ 3 = 1 := by
            rw [ha1_neg] at ha2_neg; linear_combination -ha2_neg
          calc w1 ^ 3 = -b1 ^ 3 * r1 ^ 3 := by ring
            _ = -b1 ^ 2 * (b1 * r1 ^ 3) := by ring
            _ = 1 := by rw [hi2, h1]; norm_num
        by_cases hw1_1 : w1 = 1
        · exfalso
          have hr1_i : r1 = b1 := by rw [hr1_eq, hw1_1, one_mul]
          have hq_pt : rankTwoTriple q = (-1, 1, -b1) := by
            have hback := reflMatrix_reflMatrix q 0 hfin
            have hq1_eq' : rankTwoTriple q1 = (-1, b1, b1) :=
              Prod.ext ha1_neg (Prod.ext rfl hr1_i)
            have hstep := step0_neg_one (q := q1) hq1_eq' hfin1 hb1_ne1
            change rankTwoTriple (reflMatrix (reflMatrix q 0) 0) = _ at hstep
            rw [hback] at hstep
            have hinv : b1⁻¹ = -b1 := inv_eq_of_mul_eq_one_right (by linear_combination -hi2)
            rw [hstep, hinv]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rfl
            · linear_combination -hi2
            · rfl
          exact diag_ne_one_of_finite q 1 hfin (Prod.mk.inj (Prod.mk.inj hq_pt).2).1
        · have hq1_pt : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-1, b1, w1 * b1) := by
            rw [reflMatrixWord_append]; exact Prod.ext ha1_neg (Prod.ext rfl hr1_eq)
          exact False.elim (orbit_2d4 hζ hpt₀ hfin₀ hw1_3 hw1_1 hi2 (Or.inr hq1_pt))
      · -- 3B(ii): a1 = -1, b1 * r1^2 = 1 => r1^2 = -b1, r1^4 = -1
        have hr1_2 : r1 ^ 2 = -b1 := by
          rw [ha1_neg] at ha2_cart
          have h1 : b1 * r1 ^ 2 = 1 := by
            have : b1 * r1 ^ 3 * (-1) * (-r1⁻¹) = b1 * r1 ^ 2 * (r1 * r1⁻¹) := by ring
            rw [this, mul_inv_cancel₀ hr1_ne0, mul_one] at ha2_cart; exact ha2_cart
          linear_combination -b1 * h1 + r1 ^ 2 * hi2
        have hr1_4 : r1 ^ 4 = -1 := by linear_combination (r1 ^ 2 - b1) * hr1_2 + hi2
        set t : K := r1 ^ 3
        have ht4 : t ^ 4 = -1 := by
          calc t ^ 4 = (r1 ^ 4) ^ 3 := by ring
            _ = (-1) ^ 3 := by rw [hr1_4]
            _ = -1 := by norm_num
        have hq1_pt : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-1, t ^ 2, t ^ 3) := by
          rw [reflMatrixWord_append]
          refine Prod.ext ha1_neg (Prod.ext ?_ ?_)
          · calc b1 = -r1 ^ 2 := by linear_combination hr1_2
              _ = r1 ^ 4 * r1 ^ 2 := by rw [hr1_4]; ring
              _ = t ^ 2 := by ring
          · calc r1 = r1 * (r1 ^ 4) ^ 2 := by rw [hr1_4]; ring
              _ = t ^ 3 := by ring
        exact False.elim (orbit_3Ak3 hζ hpt₀ hfin₀ ht4 (Or.inr hq1_pt))
    · rcases h2_0_or with ha2_neg | ha2_cart
      · -- 3B(iii): a1 * r1 = 1, a2 = -1 => b1 * r1^2 = -1 => r1^2 = b1, r1^4 = -1
        have hr1_2 : r1 ^ 2 = b1 := by
          have h1 : b1 * r1 ^ 2 = -1 := by
            have : b1 * r1 ^ 3 * a1 = b1 * r1 ^ 2 * (a1 * r1) := by ring
            rw [this, ha1_cart, mul_one] at ha2_neg; exact ha2_neg
          linear_combination -b1 * h1 + r1 ^ 2 * hi2
        have hr1_4 : r1 ^ 4 = -1 := by linear_combination (r1 ^ 2 + b1) * hr1_2 + hi2
        have hq2_pt' : rankTwoTriple (reflMatrixWord q₀ (w ++ [0, 1])) =
            (-1, r1 ^ 2, r1 ^ 3) := by
          rw [reflMatrixWord_append]
          have : reflMatrixWord q [0, 1] = q2 := rfl
          rw [this, hq2_pt]
          have hinv : -r1⁻¹ = r1 ^ 3 := by
            have : r1⁻¹ = -r1 ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination -hr1_4)
            rw [this, neg_neg]
          exact Prod.ext ha2_neg (Prod.ext hr1_2.symm hinv)
        exact False.elim (orbit_3Ak3 hζ hpt₀ hfin₀ hr1_4 (Or.inr hq2_pt'))
      · -- 3B(iv): a1 * r1 = 1 and a2 * r2 = 1 => r1 = b1, a1 = -b1 -> orbit {(-b1, b1, b1)}
        have hr1_i : r1 = b1 := by
          have h1 : -b1 * r1 = 1 := by
            have : b1 * r1 ^ 3 * a1 * (-r1⁻¹) = -b1 * r1 * (a1 * r1) * (r1 * r1⁻¹) := by ring
            rw [this, ha1_cart, mul_inv_cancel₀ hr1_ne0, mul_one, mul_one] at ha2_cart
            exact ha2_cart
          linear_combination b1 * h1 + r1 * hi2
        have ha1_ni : a1 = -b1 := by
          rw [hr1_i] at ha1_cart
          linear_combination -b1 * ha1_cart + a1 * hi2
        let S : Set (K × K × K) := {(-b1, b1, b1)}
        have h0 : rankTwoTriple q₀ ∈ S :=
          rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q' hfin' hq' ↦ by
            rw [Set.mem_singleton_iff] at hq'
            exact ⟨step0_cartan1 hq' hfin' (by linear_combination -hi2),
                   step1_cartan hq' hfin' (m := 3) (by linear_combination (b1 ^ 2 - 1) * hi2)
                     (fun j hj1 hj3 ↦ by
                       interval_cases j
                       · simpa using hb1_ne1
                       · exact hb1_sq_ne1
                       · exact hb1_cube_ne1)⟩)
            (show rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-b1, b1, b1) by
              rw [reflMatrixWord_append]; exact Prod.ext ha1_ni (Prod.ext rfl hr1_i))
        rw [hpt₀, Set.mem_singleton_iff] at h0
        rcases Prod.mk.inj h0 with ⟨h1, hrest⟩
        have h2 : ζ = b1 := (Prod.mk.inj hrest).1
        have h3 : (2 : K) * b1 = 0 := by linear_combination h1 - h2
        exact False.elim (hb1_ne0 ((mul_eq_zero.mp h3).resolve_left two_ne_zero))
  · -- Case 3A: b1^3 * r1 = 1 (write t = b1, r1 = t^-3)
    set t : K := b1
    have ht0 : t ≠ 0 := hb1_ne0
    have hr1_eq : r1 = (t ^ 3)⁻¹ := eq_inv_of_mul_eq_one_right hb1_cart
    have h1_0_or : a1 = -1 ∨ a1 * r1 = 1 := by
      rcases hspec1_0 with h | h
      · have hfac : (a1 - 1) * (a1 + 1) = 0 := by linear_combination h
        exact Or.inl (eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ha1_ne1)))
      · exact Or.inr (by change a1 ^ 1 * r1 = 1 at h; rwa [pow_one] at h)
    rcases h1_0_or with ha1_neg | ha1_cart
    · -- Subcase 3A(ii): p1 = (-1, t, t^-3), p0 = R_0(p1) = (-1, -t^-2, t^3)
      have hp1 : rankTwoTriple q1 = (-1, t, (t ^ 3)⁻¹) :=
        Prod.ext ha1_neg (Prod.ext rfl hr1_eq)
      have hq_pt : rankTwoTriple q = (-1, -(t ^ 2)⁻¹, t ^ 3) := by
        have hback := reflMatrix_reflMatrix q 0 hfin
        have hstep := step0_neg_one hp1 hfin1 (by rwa [← hr1_eq])
        change rankTwoTriple (reflMatrix (reflMatrix q 0) 0) = _ at hstep
        rw [hback] at hstep
        rw [hstep, inv_inv]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · rw [show (t ^ 3)⁻¹ = (t ^ 2)⁻¹ * t⁻¹ by rw [pow_succ, mul_inv],
            neg_mul, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
        · rfl
      set b0 : K := -(t ^ 2)⁻¹
      have hb0_eq : (q 1 1 : K) = b0 := (Prod.mk.inj (Prod.mk.inj hq_pt).2).1
      have hr0_eq : (q 1 0 : K) * (q 0 1 : K) = t ^ 3 := by
        rw [mul_comm]; exact (Prod.mk.inj (Prod.mk.inj hq_pt).2).2
      have hb0_ne1 : b0 ≠ 1 := by rw [← hb0_eq]; exact diag_ne_one_of_finite q 1 hfin
      have ht2_ne_neg1 : t ^ 2 ≠ -1 := fun h ↦ hb0_ne1 (by simp [b0, h])
      have hspec0_1 := rootStringLen_spec_of_finite (by decide : (1 : Fin 2) ≠ 0) hfin
      set k := rootStringLen (valMatrix q) 1 0
      have hk_pos : 1 ≤ k :=
        rootStringLen_pos_of_ne_one (by decide) (isAdmissibleAt_of_finite _ 1 0 hfin)
          (by rwa [mul_comm])
      have hspec0_end : b0 ^ (k + 1) = 1 ∨ b0 ^ k * t ^ 3 = 1 := by
        have h := hspec0_1.1
        change (q 1 1 : K) ^ (k + 1) = 1 ∨
          (q 1 1 : K) ^ k * ((q 1 0 : K) * (q 0 1 : K)) = 1 at h
        rwa [hb0_eq, hr0_eq] at h
      rcases hspec0_end with hb0_ord | hb0_cart
      · -- Order case: b0^(k+1) = 1 for k ∈ {1, 2, 3, 4, 5}
        have hpow_t : ∀ n : ℕ, b0 ^ n = 1 → t ^ (2 * n) = (-1 : K) ^ n := by
          intro n hn
          have h1 : (-1 : K) ^ n * ((t ^ 2) ^ n)⁻¹ = 1 := by
            have : b0 ^ n = (-1 : K) ^ n * ((t ^ 2) ^ n)⁻¹ := by
              rw [show b0 = (-1 : K) * (t ^ 2)⁻¹ by ring, mul_pow, inv_pow]
            rwa [← this]
          calc t ^ (2 * n) = (t ^ 2) ^ n := by rw [pow_mul]
            _ = (-1 : K) ^ n * ((t ^ 2) ^ n)⁻¹ * (t ^ 2) ^ n := by rw [h1, one_mul]
            _ = (-1 : K) ^ n := by
                  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 ht0)), mul_one]
        interval_cases k
        · exfalso
          have ht4 : t ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, hpow_t 2 hb0_ord]; norm_num
          have hfac : (t ^ 2 - 1) * (t ^ 2 + 1) = 0 := by linear_combination ht4
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact hb1_sq_ne1 (sub_eq_zero.mp h1)
          · exact ht2_ne_neg1 (eq_neg_of_add_eq_zero_left h2)
        · -- k = 2: b0^3 = 1 => w1 = b0 is a primitive cube root, and t^2 = -w1^2!
          have hw1_3 : b0 ^ 3 = 1 := hb0_ord
          have hw1_1 : b0 ≠ 1 := hb0_ne1
          have ht2_eq : t ^ 2 = -b0 ^ 2 := by
            have h1 : b0 * t ^ 2 = -1 := by
              rw [show b0 = -(t ^ 2)⁻¹ by rfl, neg_mul, inv_mul_cancel₀ (pow_ne_zero 2 ht0)]
            linear_combination b0 ^ 2 * h1 - t ^ 2 * hw1_3
          have hr1_eq' : (t ^ 3)⁻¹ = b0 ^ 2 * t := by
            apply inv_eq_of_mul_eq_one_right
            calc t ^ 3 * (b0 ^ 2 * t) = (t ^ 2) ^ 2 * b0 ^ 2 := by ring
              _ = (-b0 ^ 2) ^ 2 * b0 ^ 2 := by rw [ht2_eq]
              _ = (b0 ^ 3) ^ 2 := by ring
              _ = 1 := by rw [hw1_3, one_pow]
          have hq1_pt' : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-1, t, b0 ^ 2 * t) := by
            rw [reflMatrixWord_append]; simpa [hr1_eq'] using hp1
          exact Or.inr (orbit_2d5 hζ hpt₀ hfin₀ hw1_3 hw1_1 ht2_eq (Or.inr hq1_pt'))
        · -- k = 3: t^8 = 1, t^4 != 1 => t^4 = -1 -> orbit_3Ak3!
          have ht8 : t ^ 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 by rfl, hpow_t 4 hb0_ord]; norm_num
          have ht4 : t ^ 4 = -1 := by
            have hfac : (t ^ 4 - 1) * (t ^ 4 + 1) = 0 := by linear_combination ht8
            refine eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left
              (sub_ne_zero.mpr fun ht4_1 ↦ ?_))
            have hf2 : (t ^ 2 - 1) * (t ^ 2 + 1) = 0 := by linear_combination ht4_1
            rcases mul_eq_zero.mp hf2 with h1 | h2
            · exact hb1_sq_ne1 (sub_eq_zero.mp h1)
            · exact ht2_ne_neg1 (eq_neg_of_add_eq_zero_left h2)
          have hq1_pt' : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-1, t, -t) := by
            rw [reflMatrixWord_append]
            have hinv : (t ^ 3)⁻¹ = -t := inv_eq_of_mul_eq_one_right (by linear_combination -ht4)
            simpa [hinv] using hp1
          exact False.elim (orbit_3Ak3 hζ hpt₀ hfin₀ ht4 (Or.inl hq1_pt'))
        · -- k = 4: t^10 = -1, t^2 != -1 -> orbit_3Ak4!
          have ht10 : t ^ 10 = -1 := by
            rw [show (10 : ℕ) = 2 * 5 by rfl, hpow_t 5 hb0_ord]; norm_num
          have hq1_pt' : rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (-1, t, -t ^ 7) := by
            rw [reflMatrixWord_append]
            have hinv : (t ^ 3)⁻¹ = -t ^ 7 :=
              inv_eq_of_mul_eq_one_right (by linear_combination -ht10)
            simpa [hinv] using hp1
          exact False.elim (orbit_3Ak4 hζ hpt₀ hfin₀ ht10 ht2_ne_neg1 hq1_pt')
        · -- k = 5: b0^6 = 1 => b0^3 = 1 (contra k = 5 > 2) or b0^3 = -1 (contra k = 5 > 3)
          exfalso
          have hfac : (b0 ^ 3 - 1) * (b0 ^ 3 + 1) = 0 := by linear_combination hb0_ord
          rcases mul_eq_zero.mp hfac with h3p | h3n
          · have h2 := (hspec0_1.2 2 (by omega)).1
            rw [hb0_eq] at h2; exact h2 (sub_eq_zero.mp h3p)
          · have hb0_3 : b0 ^ 3 = -1 := eq_neg_of_add_eq_zero_left h3n
            have ht6 : t ^ 6 = 1 := by
              have h1 : b0 ^ 3 * (t ^ 2) ^ 3 = -1 := by
                rw [show b0 = (-1 : K) * (t ^ 2)⁻¹ by ring, mul_pow, inv_pow, mul_assoc,
                  inv_mul_cancel₀ (pow_ne_zero 3 (pow_ne_zero 2 ht0)), mul_one]; norm_num
              rw [hb0_3] at h1; linear_combination -h1
            have hfac2 : (t ^ 3 - 1) * (t ^ 3 + 1) = 0 := by linear_combination ht6
            have ht3_neg : t ^ 3 = -1 :=
              eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac2).resolve_left
                (sub_ne_zero.mpr hb1_cube_ne1))
            have h3 := (hspec0_1.2 3 (by omega)).2
            rw [hb0_eq, hr0_eq, hb0_3, ht3_neg] at h3
            exact h3 (by norm_num)
      · -- Cartan fixed point at q for ANY k: R_1(q) = q, R_1(q1) = q1 => 2-chamber orbit {q1, q}!
        let S : Set (K × K × K) := {(-1, t, (t ^ 3)⁻¹), (-1, b0, t ^ 3)}
        have hb0_pow : ∀ j, 1 ≤ j → j ≤ k → b0 ^ j ≠ 1 := fun j hj1 hjk ↦ by
          have h := (hspec0_1.2 (j - 1) (by omega)).1
          rw [hb0_eq, Nat.sub_add_cancel hj1] at h; exact h
        have h0 : rankTwoTriple q₀ ∈ S :=
          rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q' hfin' hq' ↦ by
            rcases hq' with hq' | hq'
            · refine ⟨Or.inr ?_, Or.inl (step1_cartan hq' hfin' (m := 3)
                (mul_inv_cancel₀ (pow_ne_zero 3 ht0)) (fun j hj1 hj3 ↦ by
                  interval_cases j
                  · simpa using hb1_ne1
                  · exact hb1_sq_ne1
                  · exact hb1_cube_ne1))⟩
              rw [step0_neg_one hq' hfin' (inv_ne_one.mpr hb1_cube_ne1), inv_inv]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · rfl
              · rw [show b0 = -(t ^ 2)⁻¹ by rfl, show (t ^ 3)⁻¹ = (t ^ 2)⁻¹ * t⁻¹ by
                  rw [pow_succ, mul_inv], neg_mul, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
              · rfl
            · refine ⟨Or.inl ?_, Or.inr (step1_cartan hq' hfin' (m := k) hb0_cart hb0_pow)⟩
              rw [step0_neg_one hq' hfin' hb1_cube_ne1]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · rfl
              · rw [show b0 = -(t ^ 2)⁻¹ by rfl, show t ^ 3 = t ^ 2 * t by ring,
                  neg_mul, mul_neg, neg_neg, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 2 ht0),
                  one_mul]
              · rfl)
            (Or.inr hq_pt)
        rw [hpt₀] at h0
        rcases h0 with h | h <;> exact False.elim (not_mem_of_first_neg_one hζ h)
    · -- Subcase 3A(i): a1 * r1 = 1 and t^3 * r1 = 1 => a1 = t^3 -> 1-chamber orbit {(t^3, t, t^-3)}
      have ha1_eq : a1 = t ^ 3 := by
        rw [hr1_eq] at ha1_cart
        calc a1 = a1 * (t ^ 3)⁻¹ * t ^ 3 := by
              rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 ht0), mul_one]
          _ = t ^ 3 := by rw [ha1_cart, one_mul]
      let S : Set (K × K × K) := {(t ^ 3, t, (t ^ 3)⁻¹)}
      have h0 : rankTwoTriple q₀ ∈ S :=
        rankTwoTriple_mem_of_closed hfin₀ (S := S) (fun q' hfin' hq' ↦ by
          rw [Set.mem_singleton_iff] at hq'
          exact ⟨step0_cartan1 hq' hfin' (mul_inv_cancel₀ (pow_ne_zero 3 ht0)),
                 step1_cartan hq' hfin' (m := 3) (mul_inv_cancel₀ (pow_ne_zero 3 ht0))
                   (fun j hj1 hj3 ↦ by
                     interval_cases j
                     · simpa using hb1_ne1
                     · exact hb1_sq_ne1
                     · exact hb1_cube_ne1)⟩)
          (show rankTwoTriple (reflMatrixWord q₀ (w ++ [0])) = (t ^ 3, t, (t ^ 3)⁻¹) by
            rw [reflMatrixWord_append]; exact Prod.ext ha1_eq (Prod.ext rfl hr1_eq))
      rw [hpt₀, Set.mem_singleton_iff] at h0
      rcases Prod.mk.inj h0 with ⟨h1, hrest⟩
      have h2 : ζ = t := (Prod.mk.inj hrest).1
      exact False.elim (hζ_ne (by rw [h1, ← h2, hζ]))

end PatternClassification

end NicholsAlgebra
