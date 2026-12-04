module

public import PaperLib.AlgebraicGeometry.Singularity.FoliationIndex.Halphen

import TauCeti.RingTheory.PowerSeries.Order

/-!
# Formal Cusp Branch Witness and Non-Vacuity for Foliation Indices

This module constructs the classical plane cusp `f = X₁² - X₀³` and its formal branch
parametrization `γ(t) = (t², t³)` over an arbitrary field `𝕂` under standard Lean axioms, proves
`IsPrimitiveBranchParam f γ` via explicit formal Weierstrass division in `𝕂⟦X₀, X₁⟧`, and packages
explicit non-vacuity and sharpness witnesses over `ℚ` demonstrating negative and positive GSV
indices, Halphen colength computations, branch--algebraic GSV coincidence, and a non-invariant
foliation.

## Main definitions

* `MvPowerSeries.cuspCurve`: formal plane cusp `X₁² - X₀³ ∈ 𝕂⟦X₀, X₁⟧`.
* `MvPowerSeries.cuspBranchParam`: formal cusp branch parametrization `γ(t) = (t², t³) ∈ 𝕂⟦t⟧²`.

## Main results

* `MvPowerSeries.constantCoeff_cuspBranchParam`: vanishing of constant terms of `cuspBranchParam`.
* `MvPowerSeries.isPrimitiveBranchParam_cuspBranchParam`: primitivity of `cuspBranchParam` for
  `cuspCurve` over any field `𝕂` (with normalization codimension `δ = 1`).
* `MvPowerSeries.exists_nontrivial_foliationIndex_witnesses`: simultaneous witnesses over `ℚ` for
  the weighted Euler foliation `ℱ_rad = (3 X₁, -2 X₀)` (`GSV = GSV^alg = -1`), Halphen colengths
  `dim_ℚ(ℚ⟦X₀, X₁⟧ / ⟨f, X₀⟩) = 2` and `dim_ℚ(ℚ⟦X₀, X₁⟧ / ⟨f, X₁⟩) = 3`, a non-invariant
  horizontal foliation `ℱ_hor = (0, 1)` along `X₀`, and a scaled Hamiltonian foliation
  `ℱ_pos = (X₀ ∂₀ f, X₀ ∂₁ f)` with positive GSV index `2`.

## Implementation notes

* Primitivity of `cuspBranchParam` is established directly from an explicit coefficient formula
  for formal Weierstrass division by `X₁² - X₀³`, requiring no characteristic hypothesis on `𝕂`
  and no external Puiseux or Weierstrass preparation machinery.
* The witness theorem over `ℚ` exercises both `branchGSVIndex_eq_algebraicGSVIndex` and
  `IsGSVDecomposition.branchGSVIndex_eq_intOrder_sub`, verifying that the hypotheses of the main
  theorems in `Basic` and `Halphen` are jointly satisfiable on non-degenerate plane curve germs.

## References

* X. Gómez-Mont, J. Seade, and A. Verjovsky, *The index of a holomorphic flow with an isolated
  singularity*, Math. Ann. 291 (1991), 737--751.
* M. Brunella, *Some remarks on indices of holomorphic vector fields*, Publ. Mat. 41 (1997),
  527--544.
* T. Suwa, *Indices of Vector Fields and Residues of Singular Holomorphic Foliations*, Hermann,
  Paris, 1998.
* E. Casas-Alvero, *Singularities of Plane Curves*, London Math. Soc. Lecture Note Ser. 276,
  Cambridge Univ. Press, 2000.
-/

@[expose] public section

namespace MvPowerSeries

section Field

variable {𝕂 : Type*} [Field 𝕂]

/-- The formal plane cusp power series `X₁² - X₀³ ∈ 𝕂⟦X₀, X₁⟧`. -/
noncomputable def cuspCurve : MvPowerSeries (Fin 2) 𝕂 :=
  X 1 ^ 2 - X 0 ^ 3

/-- Definitional unfolding of the formal plane cusp `cuspCurve` as `X 1 ^ 2 - X 0 ^ 3`. -/
theorem cuspCurve_def : (cuspCurve : MvPowerSeries (Fin 2) 𝕂) = X 1 ^ 2 - X 0 ^ 3 :=
  rfl

/-- The formal cusp branch parametrization `γ(t) = (t², t³) ∈ 𝕂⟦t⟧²`. -/
noncomputable def cuspBranchParam : Fin 2 → PowerSeries 𝕂 :=
  ![PowerSeries.X ^ 2, PowerSeries.X ^ 3]

/-- Definitional unfolding of `cuspBranchParam` as `![PowerSeries.X ^ 2, PowerSeries.X ^ 3]`. -/
theorem cuspBranchParam_def :
    (cuspBranchParam : Fin 2 → PowerSeries 𝕂) = ![PowerSeries.X ^ 2, PowerSeries.X ^ 3] :=
  rfl

/-- The zeroth coordinate of `cuspBranchParam` is `PowerSeries.X ^ 2`. -/
@[simp, grind =]
theorem cuspBranchParam_zero :
    (cuspBranchParam : Fin 2 → PowerSeries 𝕂) 0 = PowerSeries.X ^ 2 :=
  rfl

/-- The first coordinate of `cuspBranchParam` is `PowerSeries.X ^ 3`. -/
@[simp, grind =]
theorem cuspBranchParam_one :
    (cuspBranchParam : Fin 2 → PowerSeries 𝕂) 1 = PowerSeries.X ^ 3 :=
  rfl

/-- Every coordinate of `cuspBranchParam` has zero constant coefficient. -/
theorem constantCoeff_cuspBranchParam (i : Fin 2) :
    PowerSeries.constantCoeff ((cuspBranchParam : Fin 2 → PowerSeries 𝕂) i) = 0 := by
  fin_cases i <;> simp [cuspBranchParam]

private lemma coeff_X_pow_mul_fin2 {i : Fin 2} {n : ℕ} (ψ : MvPowerSeries (Fin 2) 𝕂)
    (d : Fin 2 →₀ ℕ) :
    coeff d (X i ^ n * ψ) = if n ≤ d i then coeff (d - Finsupp.single i n) ψ else 0 := by
  rw [coeff_mul]
  by_cases hn : n ≤ d i
  · rw [ite_eq_left hn, Finset.sum_eq_single (Finsupp.single i n, d - Finsupp.single i n)]
    · rw [coeff_X_pow, ite_eq_left rfl, one_mul]
    · rintro ⟨a, b⟩ hab hne
      rw [coeff_X_pow]
      split_ifs with ha
      · exfalso; apply hne
        rw [Finset.mem_antidiagonal] at hab
        subst ha
        exact Prod.ext rfl (by ext j; have := congrArg (· j) hab; simp at this ⊢; omega)
      · exact zero_mul _
    · intro hmem; exfalso; apply hmem
      rw [Finset.mem_antidiagonal]
      ext j; fin_cases i <;> fin_cases j <;> simp at hn ⊢ <;> omega
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    rw [coeff_X_pow]
    split_ifs with ha
    · exfalso; apply hn
      rw [Finset.mem_antidiagonal] at hab
      have := congrArg (· i) hab
      rw [ha] at this; simp at this; omega
    · exact zero_mul _

private noncomputable def cuspDivQuot (φ : MvPowerSeries (Fin 2) 𝕂) : MvPowerSeries (Fin 2) 𝕂 :=
  fun d ↦ ∑ k ∈ Finset.range (d 0 / 3 + 1),
    coeff (Finsupp.single 0 (d 0 - 3 * k) + Finsupp.single 1 (d 1 + 2 * k + 2)) φ

private lemma coeff_cuspDivQuot (φ : MvPowerSeries (Fin 2) 𝕂) (d : Fin 2 →₀ ℕ) :
    coeff d (cuspDivQuot φ) = ∑ k ∈ Finset.range (d 0 / 3 + 1),
      coeff (Finsupp.single 0 (d 0 - 3 * k) + Finsupp.single 1 (d 1 + 2 * k + 2)) φ :=
  rfl

private lemma coeff_cusp_rem (φ : MvPowerSeries (Fin 2) 𝕂) (d : Fin 2 →₀ ℕ) (hd : 2 ≤ d 1) :
    coeff d (φ - cuspCurve * cuspDivQuot φ) = 0 := by
  rw [cuspCurve_def, sub_mul, map_sub, map_sub, coeff_X_pow_mul_fin2, coeff_X_pow_mul_fin2,
    ite_eq_left hd, coeff_cuspDivQuot]
  let d12 : Fin 2 →₀ ℕ := d - Finsupp.single 1 2
  have hd0 : d12 0 = d 0 := by simp [d12]
  have hd1 : d12 1 = d 1 - 2 := by simp [d12]
  change coeff d φ -
    (∑ k ∈ Finset.range (d12 0 / 3 + 1),
      coeff (Finsupp.single 0 (d12 0 - 3 * k) + Finsupp.single 1 (d12 1 + 2 * k + 2)) φ -
     if 3 ≤ d 0 then coeff (d - Finsupp.single 0 3) (cuspDivQuot φ) else 0) = 0
  rw [hd0, hd1]
  by_cases h3 : 3 ≤ d 0
  · rw [ite_eq_left h3, coeff_cuspDivQuot]
    let d03 : Fin 2 →₀ ℕ := d - Finsupp.single 0 3
    have hs0 : d03 0 = d 0 - 3 := by simp [d03]
    have hs1 : d03 1 = d 1 := by simp [d03]
    change coeff d φ -
      (∑ k ∈ Finset.range (d 0 / 3 + 1),
        coeff (Finsupp.single 0 (d 0 - 3 * k) + Finsupp.single 1 (d 1 - 2 + 2 * k + 2)) φ -
       ∑ k ∈ Finset.range (d03 0 / 3 + 1),
        coeff (Finsupp.single 0 (d03 0 - 3 * k) + Finsupp.single 1 (d03 1 + 2 * k + 2)) φ) = 0
    rw [hs0, hs1]
    have hdiv : d 0 / 3 = (d 0 - 3) / 3 + 1 := by omega
    rw [hdiv, Finset.sum_range_succ']
    have hsum_eq : ∑ k ∈ Finset.range ((d 0 - 3) / 3 + 1),
        coeff (Finsupp.single 0 (d 0 - 3 * (k + 1)) +
          Finsupp.single 1 (d 1 - 2 + 2 * (k + 1) + 2)) φ =
        ∑ k ∈ Finset.range ((d 0 - 3) / 3 + 1),
        coeff (Finsupp.single 0 (d 0 - 3 - 3 * k) +
          Finsupp.single 1 (d 1 + 2 * k + 2)) φ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2; ext i; fin_cases i <;> (simp; omega)
    have hzero_term : Finsupp.single (0 : Fin 2) (d 0 - 3 * 0) +
        Finsupp.single 1 (d 1 - 2 + 2 * 0 + 2) = d := by
      ext i; fin_cases i
      · simp
      · simp; omega
    rw [hsum_eq, hzero_term]
    ring
  · rw [ite_eq_right h3]
    have hdiv : d 0 / 3 = 0 := by omega
    rw [hdiv, Finset.range_one, Finset.sum_singleton]
    have hzero_term : Finsupp.single (0 : Fin 2) (d 0 - 3 * 0) +
        Finsupp.single 1 (d 1 - 2 + 2 * 0 + 2) = d := by
      ext i; fin_cases i
      · simp
      · simp; omega
    rw [hzero_term]
    ring

private lemma coeff_subst_cuspBranchParam_of_deg1 (R : MvPowerSeries (Fin 2) 𝕂)
    (hR : ∀ d : Fin 2 →₀ ℕ, 2 ≤ d 1 → coeff d R = 0) (m : ℕ) :
    PowerSeries.coeff m (subst (cuspBranchParam (𝕂 := 𝕂)) R) =
      if m % 2 = 0 then coeff (Finsupp.single 0 (m / 2)) R
      else if 3 ≤ m then coeff (Finsupp.single 0 ((m - 3) / 2) + Finsupp.single 1 1) R
      else 0 := by
  have hsub := hasSubst_of_branchParam (constantCoeff_cuspBranchParam (𝕂 := 𝕂))
  rw [PowerSeries.coeff, coeff_subst hsub]
  have hprod (d : Fin 2 →₀ ℕ) :
      coeff (Finsupp.single () m) (d.prod fun i e ↦ (cuspBranchParam (𝕂 := 𝕂) i) ^ e) =
      if 2 * d 0 + 3 * d 1 = m then 1 else 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [cuspBranchParam_zero, cuspBranchParam_one, ← pow_mul, ← pow_add]
    change PowerSeries.coeff m (PowerSeries.X ^ (2 * d 0 + 3 * d 1)) = _
    rw [PowerSeries.coeff_X_pow]
    by_cases h1 : m = 2 * d 0 + 3 * d 1
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
    · have h2 : 2 * d 0 + 3 * d 1 ≠ m := Ne.symm h1
      rw [ite_eq_right h1, ite_eq_right h2]
  simp_rw [hprod, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm : m % 2 = 0
  · rw [ite_eq_left hm, finsum_eq_single _ (Finsupp.single 0 (m / 2))]
    · let d_even : Fin 2 →₀ ℕ := Finsupp.single 0 (m / 2)
      have h0 : 2 * d_even 0 + 3 * d_even 1 = m := by simp [d_even]; omega
      exact ite_eq_left h0
    · intro d hd
      split_ifs with hdeg
      · refine hR d ?_
        by_contra hlt
        have hd1 : d 1 = 0 := by omega
        have hd0 : d 0 = m / 2 := by omega
        exact hd (by ext i; fin_cases i <;> simp_all)
      · rfl
  · rw [ite_eq_right hm]
    by_cases h3 : 3 ≤ m
    · let d_odd : Fin 2 →₀ ℕ := Finsupp.single 0 ((m - 3) / 2) + Finsupp.single 1 1
      rw [ite_eq_left h3, finsum_eq_single _ d_odd]
      · have h0 : 2 * d_odd 0 + 3 * d_odd 1 = m := by simp [d_odd]; omega
        exact ite_eq_left h0
      · intro d hd
        split_ifs with hdeg
        · refine hR d ?_
          by_contra hlt
          have hd1 : d 1 = 1 := by omega
          have hd0 : d 0 = (m - 3) / 2 := by omega
          exact hd (by ext i; fin_cases i <;> simp_all [d_odd])
        · rfl
    · rw [ite_eq_right h3]
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      split_ifs with hdeg
      · omega
      · rfl

/-- Over any field `𝕂`, `cuspBranchParam` `γ(t) = (t², t³)` is a primitive formal branch
parametrization of `cuspCurve` `f = X₁² - X₀³` (with `δ`-codimension `1`). -/
theorem isPrimitiveBranchParam_cuspBranchParam :
    IsPrimitiveBranchParam (cuspCurve : MvPowerSeries (Fin 2) 𝕂) cuspBranchParam := by
  have hconst := constantCoeff_cuspBranchParam (𝕂 := 𝕂)
  have hsub := hasSubst_of_branchParam hconst
  let ψ := branchPullbackAlgHom hconst
  have hcusp_ker : (cuspCurve : MvPowerSeries (Fin 2) 𝕂) ∈ RingHom.ker ψ.toRingHom := by
    rw [RingHom.mem_ker]
    change ψ cuspCurve = 0
    rw [cuspCurve_def, map_sub, map_pow, map_pow, substAlgHom_X, substAlgHom_X,
      cuspBranchParam_zero, cuspBranchParam_one]
    ring
  refine ⟨hconst, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hcusp_ker), ?_⟩
  · intro φ hφ
    rw [RingHom.mem_ker] at hφ
    change ψ φ = 0 at hφ
    let R := φ - cuspCurve * cuspDivQuot φ
    have hR0 : subst (cuspBranchParam (𝕂 := 𝕂)) R = 0 := by
      rw [← substAlgHom_apply hsub]
      change ψ (φ - cuspCurve * cuspDivQuot φ) = 0
      have hc0 : ψ cuspCurve = 0 := hcusp_ker
      rw [map_sub, map_mul, hφ, hc0, zero_mul, sub_zero]
    have hR_eq0 : R = 0 := by
      ext d
      by_cases hd : 2 ≤ d 1
      · simpa [R] using coeff_cusp_rem φ d hd
      · have hd1 : d 1 = 0 ∨ d 1 = 1 := by omega
        rcases hd1 with hd1 | hd1
        · have hm := congrArg (PowerSeries.coeff (2 * d 0)) hR0
          rw [coeff_subst_cuspBranchParam_of_deg1 R (fun e he ↦ coeff_cusp_rem φ e he) (2 * d 0),
            (PowerSeries.coeff _).map_zero] at hm
          have hpar : (2 * d 0) % 2 = 0 := by omega
          have hdiv : (2 * d 0) / 2 = d 0 := by omega
          rw [ite_eq_left hpar, hdiv] at hm
          have hdeq : Finsupp.single (0 : Fin 2) (d 0) = d := by
            ext i; fin_cases i <;> simp [hd1]
          rwa [hdeq] at hm
        · have hm := congrArg (PowerSeries.coeff (2 * d 0 + 3)) hR0
          rw [coeff_subst_cuspBranchParam_of_deg1 R (fun e he ↦ coeff_cusp_rem φ e he)
            (2 * d 0 + 3), (PowerSeries.coeff _).map_zero] at hm
          have hpar : ¬ ((2 * d 0 + 3) % 2 = 0) := by omega
          have h3 : 3 ≤ 2 * d 0 + 3 := by omega
          have hdiv : (2 * d 0 + 3 - 3) / 2 = d 0 := by omega
          rw [ite_eq_right hpar, ite_eq_left h3, hdiv] at hm
          have hdeq : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 1 = d := by
            ext i; fin_cases i <;> simp [hd1]
          rwa [hdeq] at hm
    have hφ_eq : φ = cuspCurve * cuspDivQuot φ := sub_eq_zero.mp hR_eq0
    rw [hφ_eq]
    exact Ideal.mem_span_singleton.mpr ⟨cuspDivQuot φ, rfl⟩
  · refine Module.Finite.of_fg_top <| ⟨{ψ.range.toSubmodule.mkQ PowerSeries.X}, ?_⟩
    rw [eq_top_iff]
    rintro q -
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let R : MvPowerSeries (Fin 2) 𝕂 := fun d ↦
      if d 1 = 0 then PowerSeries.coeff (2 * d 0) g
      else if d 1 = 1 then PowerSeries.coeff (2 * d 0 + 3) g
      else 0
    have hR_deg : ∀ d : Fin 2 →₀ ℕ, 2 ≤ d 1 → coeff d R = 0 := fun d hd ↦ by
      change (if d 1 = 0 then _ else if d 1 = 1 then _ else 0) = 0
      have h0 : d 1 ≠ 0 := by omega
      have h1 : d 1 ≠ 1 := by omega
      simp [h0, h1]
    have hg_eq : g - subst cuspBranchParam R = PowerSeries.coeff 1 g • PowerSeries.X := by
      ext m
      rw [map_sub, coeff_subst_cuspBranchParam_of_deg1 R hR_deg m, map_smul,
        PowerSeries.coeff_X, smul_eq_mul]
      by_cases hm : m % 2 = 0
      · have hm1 : m ≠ 1 := by omega
        rw [ite_eq_left hm, ite_eq_right hm1, mul_zero, sub_eq_zero]
        let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (m / 2)
        change PowerSeries.coeff m g = if d₀ 1 = 0 then PowerSeries.coeff (2 * d₀ 0) g else _
        have hs1 : d₀ 1 = 0 := by simp [d₀]
        have hs0 : 2 * d₀ 0 = m := by simp [d₀]; omega
        rw [ite_eq_left hs1, hs0]
      · rw [ite_eq_right hm]
        by_cases h3 : 3 ≤ m
        · have hm1 : m ≠ 1 := by omega
          rw [ite_eq_left h3, ite_eq_right hm1, mul_zero, sub_eq_zero]
          let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 ((m - 3) / 2) + Finsupp.single 1 1
          change PowerSeries.coeff m g = if d₀ 1 = 0 then _ else if d₀ 1 = 1 then _ else 0
          have hs1 : d₀ 1 = 1 := by simp [d₀]
          have hs0 : d₀ 1 ≠ 0 := by rw [hs1]; decide
          have hm_eq : 2 * d₀ 0 + 3 = m := by simp [d₀]; omega
          rw [ite_eq_right hs0, ite_eq_left hs1, hm_eq]
        · have hm1 : m = 1 := by omega
          subst hm1
          simp
    have hmemS : subst cuspBranchParam R ∈ ψ.range.toSubmodule := ⟨R, substAlgHom_apply hsub R⟩
    have hmk_eq : ψ.range.toSubmodule.mkQ g =
        PowerSeries.coeff 1 g • ψ.range.toSubmodule.mkQ PowerSeries.X := by
      have h0 : ψ.range.toSubmodule.mkQ (subst cuspBranchParam R) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmemS
      calc ψ.range.toSubmodule.mkQ g
          = ψ.range.toSubmodule.mkQ ((g - subst cuspBranchParam R) + subst cuspBranchParam R) := by
            rw [sub_add_cancel]
        _ = ψ.range.toSubmodule.mkQ (PowerSeries.coeff 1 g • PowerSeries.X) + 0 := by
            rw [map_add, hg_eq, h0]
        _ = PowerSeries.coeff 1 g • ψ.range.toSubmodule.mkQ PowerSeries.X := by
            rw [add_zero, map_smul]
    change ψ.range.toSubmodule.mkQ g ∈ _
    rw [hmk_eq, Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨PowerSeries.coeff 1 g, rfl⟩

/-- Non-vacuity and non-tautology witnesses over `ℚ`:
1. The weighted Euler foliation `ℱ_rad = (3 X₁, -2 X₀)` leaves the cusp `f = X₁² - X₀³` invariant
   (`v_{ℱ_rad}(f) = 6 f`) with `GSV(ℱ_rad, f, γ) = GSV^alg(ℱ_rad, f) = -1` and Halphen colengths
   `dim_ℚ(ℚ⟦X₀, X₁⟧ / ⟨f, X₀⟩) = 2` and `dim_ℚ(ℚ⟦X₀, X₁⟧ / ⟨f, X₁⟩) = 3`.
2. The horizontal foliation `ℱ_hor = (0, 1)` is NOT tangent to `X₀` (`¬ ℱ_hor.IsInvariantCurve X₀`).
3. The scaled Hamiltonian foliation `(X₀ ∂₀ f, X₀ ∂₁ f)` has positive GSV index `+2` along `γ`. -/
theorem exists_nontrivial_foliationIndex_witnesses :
    let f : MvPowerSeries (Fin 2) ℚ := cuspCurve
    let γ : Fin 2 → PowerSeries ℚ := cuspBranchParam
    let ℱ_rad : FoliationGerm ℚ := ⟨3 * X 1, -2 * X 0⟩
    let ℱ_pos : FoliationGerm ℚ := ⟨X 0 * pderiv 0 f, X 0 * pderiv 1 f⟩
    let ℱ_hor : FoliationGerm ℚ := ⟨0, 1⟩
    Nontrivial (MvPowerSeries (Fin 2) ℚ) ∧
      IsPrimitiveBranchParam f γ ∧
      ℱ_rad.IsInvariantCurve f ∧
      ¬ ℱ_hor.IsInvariantCurve (X 0) ∧
      Module.finrank ℚ (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {f, X 0}) = 2 ∧
      Module.finrank ℚ (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {f, X 1}) = 3 ∧
      ℱ_rad.branchGSVIndex f γ = -1 ∧
      ℱ_rad.algebraicGSVIndex f = -1 ∧
      ℱ_pos.branchGSVIndex f γ = 2 := by
  intro f γ ℱ_rad ℱ_pos ℱ_hor
  have hprim : IsPrimitiveBranchParam f γ := isPrimitiveBranchParam_cuspBranchParam
  have hsub : HasSubst γ := hasSubst_of_branchParam hprim.constantCoeff_zero
  have hXpow_ne (n : ℕ) : (PowerSeries.X : PowerSeries ℚ) ^ n ≠ 0 := fun h ↦ by
    have := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_X_pow_self, map_zero] at this
    exact one_ne_zero this
  have hγ0 : γ 0 ≠ 0 := hXpow_ne 2
  have hγX0 : subst γ (X 0 : MvPowerSeries (Fin 2) ℚ) = PowerSeries.X ^ 2 := by
    rw [subst_X hsub]; rfl
  have hγX1 : subst γ (X 1 : MvPowerSeries (Fin 2) ℚ) = PowerSeries.X ^ 3 := by
    rw [subst_X hsub]; rfl
  have hc_subst (q : ℚ) : subst γ (C q : MvPowerSeries (Fin 2) ℚ) = PowerSeries.C q := by
    rw [← substAlgHom_apply hsub]
    change branchPullbackAlgHom hprim.constantCoeff_zero (algebraMap ℚ _ q) = PowerSeries.C q
    rw [AlgHom.commutes]; rfl
  have hp1_f : pderiv 1 f = 2 * X 1 := by
    change pderiv 1 (X 1 ^ 2 - X 0 ^ 3 : MvPowerSeries (Fin 2) ℚ) = 2 * X 1
    rw [map_sub, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide)]
    ring
  have hp0_f : pderiv 0 f = -3 * X 0 ^ 2 := by
    change pderiv 0 (X 1 ^ 2 - X 0 ^ 3 : MvPowerSeries (Fin 2) ℚ) = -3 * X 0 ^ 2
    rw [map_sub, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide)]
    ring
  have hrad_inv : ℱ_rad.IsInvariantCurve f := by
    refine ⟨6, ?_⟩
    rw [FoliationGerm.foliationDeriv_def, hp1_f, hp0_f]
    change 3 * X 1 * (2 * X 1) - (-2 * X 0) * (-3 * X 0 ^ 2) = (X 1 ^ 2 - X 0 ^ 3) * 6
    ring
  have hnot_inv : ¬ ℱ_hor.IsInvariantCurve (X 0) := by
    rintro ⟨g, hg⟩
    rw [FoliationGerm.foliationDeriv_def, pderiv_X_of_ne (by decide), pderiv_X_self] at hg
    change 0 * 0 - 1 * 1 = X 0 * g at hg
    have hc := congrArg constantCoeff hg
    simp at hc
  have hfr_X0 : Module.finrank ℚ (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {f, X 0}) = 2 := by
    have hne : subst γ (X 0 : MvPowerSeries (Fin 2) ℚ) ≠ 0 := hγX0 ▸ hXpow_ne 2
    rw [hprim.finrank_quotient_span_pair hne, hγX0, PowerSeries.order_X_pow, ENat.toNat_natCast]
  have hfr_X1 : Module.finrank ℚ (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {f, X 1}) = 3 := by
    have hne : subst γ (X 1 : MvPowerSeries (Fin 2) ℚ) ≠ 0 := hγX1 ▸ hXpow_ne 3
    rw [hprim.finrank_quotient_span_pair hne, hγX1, PowerSeries.order_X_pow, ENat.toNat_natCast]
  have hQ_rad : subst γ ℱ_rad.Q = PowerSeries.C (-2 : ℚ) * PowerSeries.X ^ 2 := by
    change subst γ (-2 * X 0) = _
    have h2 : (-2 : MvPowerSeries (Fin 2) ℚ) = C (-2 : ℚ) := by
      rw [← map_ofNat C 2, ← map_neg]
    rw [h2, subst_mul hsub, hc_subst, hγX0]
  have hQ_rad_ord : PowerSeries.order (subst γ ℱ_rad.Q) = 2 := by
    rw [hQ_rad, mul_comm]
    exact PowerSeries.order_X_pow_mul_of_constantCoeff_ne_zero (by simp) 2
  have hQ_rad_ne : subst γ ℱ_rad.Q ≠ 0 := by
    intro h0
    have := hQ_rad_ord
    rw [show subst γ ℱ_rad.Q = 0 from h0, PowerSeries.order_zero] at this
    exact absurd this (by simp)
  have hp1_subst : subst γ (pderiv 1 f) = PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 3 := by
    rw [hp1_f]
    have h2 : (2 : MvPowerSeries (Fin 2) ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
    rw [h2, subst_mul hsub, hc_subst, hγX1]
  have hp1_ord : PowerSeries.order (subst γ (pderiv 1 f)) = 3 := by
    rw [hp1_subst, mul_comm]
    exact PowerSeries.order_X_pow_mul_of_constantCoeff_ne_zero (by simp) 3
  have hp1_ne : subst γ (pderiv 1 f) ≠ 0 := by
    intro h0
    have := hp1_ord
    rw [show subst γ (pderiv 1 f) = 0 from h0, PowerSeries.order_zero] at this
    exact absurd this (by simp)
  have hgsv_rad : ℱ_rad.branchGSVIndex f γ = -1 := by
    rw [FoliationGerm.branchGSVIndex_of_ne_zero ℱ_rad f hγ0,
      PowerSeries.intOrder_of_ne_zero hQ_rad_ne, PowerSeries.intOrder_of_ne_zero hp1_ne]
    rw [hQ_rad_ord, hp1_ord]
    norm_num
  have hgsv_alg : ℱ_rad.algebraicGSVIndex f = -1 := by
    rw [← hprim.branchGSVIndex_eq_algebraicGSVIndex ℱ_rad hγ0 hQ_rad_ne hp1_ne, hgsv_rad]
  have hgsv_pos : ℱ_pos.branchGSVIndex f γ = 2 := by
    have hdecomp : ℱ_pos.IsGSVDecomposition f 1 (X 0) 0 0 := by
      simp [FoliationGerm.isGSVDecomposition_iff, ℱ_pos]
    have hQ_pos : subst γ ℱ_pos.Q = PowerSeries.X ^ 2 * subst γ (pderiv 1 f) := by
      change subst γ (X 0 * pderiv 1 f) = _
      rw [subst_mul hsub, hγX0]
    have hQ_pos_ne : subst γ ℱ_pos.Q ≠ 0 :=
      hQ_pos ▸ mul_ne_zero (hXpow_ne 2) hp1_ne
    have h1_subst : subst γ (1 : MvPowerSeries (Fin 2) ℚ) = 1 :=
      (substAlgHom_apply hsub 1).symm.trans (map_one _)
    have h1_ne : subst γ (1 : MvPowerSeries (Fin 2) ℚ) ≠ 0 :=
      h1_subst ▸ (one_ne_zero : (1 : PowerSeries ℚ) ≠ 0)
    have hX0_ne : subst γ (X 0 : MvPowerSeries (Fin 2) ℚ) ≠ 0 := hγX0 ▸ hXpow_ne 2
    rw [hdecomp.branchGSVIndex_eq_intOrder_sub hprim.constantCoeff_zero hprim.subst_self_eq_zero
      hγ0 hQ_pos_ne h1_ne hX0_ne]
    rw [hγX0, h1_subst, PowerSeries.intOrder_X_pow, PowerSeries.intOrder_one]
    norm_num
  exact ⟨inferInstance, hprim, hrad_inv, hnot_inv, hfr_X0, hfr_X1, hgsv_rad, hgsv_alg, hgsv_pos⟩

end Field

end MvPowerSeries
