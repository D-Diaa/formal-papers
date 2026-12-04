module

public import PaperLib.AlgebraicGeometry.Toric.StackyCohomology.Cohomology

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Characteristic-Class Invertibility, Nilpotent Calculus, Involution, and Gorenstein Reflection

Building on `PaperLib.AlgebraicGeometry.Toric.StackyCohomology.Cohomology`, this module
establishes the structural and calculational properties of formal power-series evaluation,
twisted-sector characteristic classes, and the orbifold involution on a finite simplicial fan `Φ`:

- **Nilpotent power-series calculus (`evalPowerSeriesOrbifold`)**: rescaling, zero evaluation,
  additivity of the formal exponential `exp(x + y) = exp(x) * exp(y)` on nilpotent classes,
  shifted `1 / Γ` and `Γ` recurrences (`X * invGammaDivX = invGamma`, `Γ(a + k + c x)`).
- **Invertibility**: both `orbifoldGammaClass` (`\hat{Γ}_γ`) and `orbifoldToddClass`
  (`\mathrm{Td}(γ)`) are units in `H_γ` for every twisted sector `γ ∈ Box(Φ)`.
- **Involution**: `orbifoldInvolution_lof` and `orbifoldInvolution_involutive` (`(a^*)^* = a`).
- **Gorenstein / Calabi–Yau Gamma–Todd reflection**: when a degree character `deg : N →+ ℤ` takes
  value `1` on every ray generator, `∑_ρ D_ρ = 0`, `∑_{ρ ∈ σ(γ)} γ_ρ = deg(γ)`, and
  `(\hat{Γ}_γ)^* * \hat{Γ}_{γ^∨} = (2πi)^{|σ(γ)(1)|} (-1)^{deg(γ^∨)} \mathrm{Td}(γ^∨)`.

## Main declarations

- `TauCeti.Toric.Fan.evalPowerSeriesOrbifold_rescale`,
  `TauCeti.Toric.Fan.evalPowerSeriesOrbifold_zero`,
  `TauCeti.Toric.Fan.evalPowerSeriesOrbifold_exp_add`,
  `TauCeti.Toric.Fan.isNilpotent_sum_sector`,
  `TauCeti.Toric.Fan.evalPowerSeriesOrbifold_exp_sum`,
  `TauCeti.Toric.Fan.evalPowerSeriesOrbifold_invGammaDivX_mul`,
  `TauCeti.Toric.Fan.evalPowerSeriesOrbifold_invGammaDivX_shift`,
  `TauCeti.Toric.Fan.evalPowerSeriesOrbifold_invGamma_shift`,
  `TauCeti.Toric.Fan.evalPowerSeriesOrbifold_gamma_shift_nat_add`.
- `TauCeti.Toric.Fan.isUnit_orbifoldGammaClass`,
  `TauCeti.Toric.Fan.isUnit_orbifoldToddClass`.
- `TauCeti.Toric.Fan.orbifoldInvolution_lof`,
  `TauCeti.Toric.Fan.orbifoldInvolution_involutive`.
- `TauCeti.Toric.Fan.sum_orbifoldDivisorClass_eq_zero_of_gorenstein`,
  `TauCeti.Toric.Fan.sum_coord_eq_deg_of_gorenstein`,
  `TauCeti.Toric.Fan.orbifoldGammaClass_star_mul_of_gorenstein`.
-/

@[expose] public section

namespace TauCeti.Toric.Fan

section NilpotentPowerSeriesCalculus

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Evaluating a rescaled formal power series `rescale c φ` at a nilpotent class `x ∈ H_γ` agrees
with evaluating `φ` at `c • x`. -/
theorem evalPowerSeriesOrbifold_rescale (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) {x : Φ.SectorCohomology hsim γ} (hx : IsNilpotent x)
    (c : ℂ) (φ : PowerSeries ℂ) :
    Φ.evalPowerSeriesOrbifold hsim γ x hx (PowerSeries.rescale c φ) =
      Φ.evalPowerSeriesOrbifold hsim γ (c • x) (hx.smul c) φ := by
  classical
  let n := Nat.find hx
  have hxn : x ^ n = 0 := Nat.find_spec hx
  have hcxn : (c • x) ^ n = 0 := by rw [smul_pow, hxn, smul_zero]
  rw [Φ.evalPowerSeriesOrbifold_eq_trunc hsim γ x hx _ hxn,
    Φ.evalPowerSeriesOrbifold_eq_trunc hsim γ (c • x) (hx.smul c) φ hcxn]
  simp only [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, PowerSeries.coeff_rescale]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, smul_pow, Algebra.smul_def (A := Φ.SectorCohomology hsim γ)]
  ring

/-- Evaluating any formal power series `φ` at `0 ∈ H_γ` extracts its constant coefficient. -/
@[simp]
theorem evalPowerSeriesOrbifold_zero (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (φ : PowerSeries ℂ) :
    Φ.evalPowerSeriesOrbifold hsim γ 0 IsNilpotent.zero φ =
      algebraMap ℂ (Φ.SectorCohomology hsim γ) (PowerSeries.constantCoeff φ) := by
  rw [Φ.evalPowerSeriesOrbifold_eq_trunc hsim γ 0 IsNilpotent.zero φ (pow_one (0 : _))]
  simp [Polynomial.aeval_def, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Evaluating a formal power series at a nilpotent element is independent of the nilpotency
witness. -/
theorem evalPowerSeriesOrbifold_proof_irrel (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) {x : Φ.SectorCohomology hsim γ} (hx₁ hx₂ : IsNilpotent x)
    (φ : PowerSeries ℂ) :
    Φ.evalPowerSeriesOrbifold hsim γ x hx₁ φ = Φ.evalPowerSeriesOrbifold hsim γ x hx₂ φ := rfl

private theorem evalPowerSeriesOrbifold_congr_arg (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) {x y : Φ.SectorCohomology hsim γ}
    (hx : IsNilpotent x) (hy : IsNilpotent y) (hxy : x = y) (φ : PowerSeries ℂ) :
    Φ.evalPowerSeriesOrbifold hsim γ x hx φ = Φ.evalPowerSeriesOrbifold hsim γ y hy φ := by
  subst hxy
  rfl

private theorem constantCoeff_rescale_complex (c : ℂ) (φ : PowerSeries ℂ) :
    PowerSeries.constantCoeff (PowerSeries.rescale c φ) = PowerSeries.constantCoeff φ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- **Formal exponential additivity on nilpotent classes**:
`exp(x + y) = exp(x) * exp(y)` in `H_γ` for all nilpotent `x, y ∈ H_γ`. -/
theorem evalPowerSeriesOrbifold_exp_add (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) {x y : Φ.SectorCohomology hsim γ} (hx : IsNilpotent x) (hy : IsNilpotent y) :
    Φ.evalPowerSeriesOrbifold hsim γ (x + y)
        (Commute.isNilpotent_add (Commute.all x y) hx hy) (PowerSeries.exp ℂ) =
      Φ.evalPowerSeriesOrbifold hsim γ x hx (PowerSeries.exp ℂ) *
        Φ.evalPowerSeriesOrbifold hsim γ y hy (PowerSeries.exp ℂ) := by
  classical
  let m := Nat.find hx
  let n := Nat.find hy
  have hxm : x ^ m = 0 := Nat.find_spec hx
  have hyn : y ^ n = 0 := Nat.find_spec hy
  have hpow_x : ∀ a : ℕ, m ≤ a → x ^ a = 0 := fun a ha ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha; rw [pow_add, hxm, zero_mul]
  have hpow_y : ∀ b : ℕ, n ≤ b → y ^ b = 0 := fun b hb ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb; rw [pow_add, hyn, zero_mul]
  have hxy : (x + y) ^ (m + n) = 0 := by
    rw [add_pow]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkm : m ≤ k
    · rw [hpow_x k hkm, zero_mul, zero_mul]
    · rw [hpow_y (m + n - k) (by omega), mul_zero, zero_mul]
  rw [Φ.evalPowerSeriesOrbifold_eq_trunc hsim γ (x + y) _ _ hxy,
    Φ.evalPowerSeriesOrbifold_eq_trunc hsim γ x hx _ hxm,
    Φ.evalPowerSeriesOrbifold_eq_trunc hsim γ y hy _ hyn]
  simp only [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, PowerSeries.coeff_exp,
    one_div, map_inv₀, map_natCast]
  rw [Finset.sum_mul_sum]
  have hterm : ∀ k ∈ Finset.range (m + n),
      algebraMap ℂ (Φ.SectorCohomology hsim γ) ((k.factorial : ℂ)⁻¹) * (x + y) ^ k =
        ∑ p ∈ Finset.antidiagonal k,
          (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((p.1.factorial : ℂ)⁻¹) * x ^ p.1) *
            (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((p.2.factorial : ℂ)⁻¹) * y ^ p.2) := by
    intro k _
    rw [add_pow, Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((a.factorial : ℂ)⁻¹) * x ^ a) *
        (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((b.factorial : ℂ)⁻¹) * y ^ b)) k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have hfac : ((k.choose j : ℂ)) * (k.factorial : ℂ)⁻¹ =
        (j.factorial : ℂ)⁻¹ * ((k - j).factorial : ℂ)⁻¹ := by
      have h1 : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) =
          (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
      have hjne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
      have hkj_ne : ((k - j).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k - j))
      have hkne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      field_simp [hjne, hkj_ne, hkne]
      linear_combination h1
    have hmap : algebraMap ℂ (Φ.SectorCohomology hsim γ) ((k.factorial : ℂ)⁻¹) * (k.choose j : _) =
        algebraMap ℂ (Φ.SectorCohomology hsim γ) ((j.factorial : ℂ)⁻¹) *
          algebraMap ℂ (Φ.SectorCohomology hsim γ) (((k - j).factorial : ℂ)⁻¹) := by
      rw [← map_natCast (algebraMap ℂ (Φ.SectorCohomology hsim γ)), ← map_mul, mul_comm, hfac,
        map_mul]
    calc algebraMap ℂ (Φ.SectorCohomology hsim γ) ((k.factorial : ℂ)⁻¹) *
            (x ^ j * y ^ (k - j) * (k.choose j : _))
        = (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((k.factorial : ℂ)⁻¹) * (k.choose j : _)) *
            (x ^ j * y ^ (k - j)) := by ring
      _ = (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((j.factorial : ℂ)⁻¹) *
            algebraMap ℂ (Φ.SectorCohomology hsim γ) (((k - j).factorial : ℂ)⁻¹)) *
            (x ^ j * y ^ (k - j)) := by rw [hmap]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm]
  have hbi : ∑ k ∈ Finset.range (m + n), ∑ p ∈ Finset.antidiagonal k,
        (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((p.1.factorial : ℂ)⁻¹) * x ^ p.1) *
          (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((p.2.factorial : ℂ)⁻¹) * y ^ p.2) =
      ∑ p ∈ (Finset.range (m + n)).biUnion Finset.antidiagonal,
        (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((p.1.factorial : ℂ)⁻¹) * x ^ p.1) *
          (algebraMap ℂ (Φ.SectorCohomology hsim γ) ((p.2.factorial : ℂ)⁻¹) * y ^ p.2) := by
    symm
    refine Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ ?_
    rw [Finset.mem_antidiagonal] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)
  rw [hbi]
  have hsub : Finset.range m ×ˢ Finset.range n ⊆
      (Finset.range (m + n)).biUnion Finset.antidiagonal := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact Finset.mem_biUnion.2 ⟨p.1 + p.2, Finset.mem_range.2 (by omega),
      Finset.mem_antidiagonal.2 rfl⟩
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_subset hsub fun p _ hpnot ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hpnot
  rcases hpnot with h1 | h2
  · rw [hpow_x p.1 h1, mul_zero, zero_mul]
  · rw [hpow_y p.2 h2, mul_zero, mul_zero]

/-- A finite sum of nilpotent classes in `H_γ` is nilpotent. -/
theorem isNilpotent_sum_sector {ι : Type*} (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    {s : Finset ι} {f : ι → Φ.SectorCohomology hsim γ}
    (hf : ∀ j ∈ s, IsNilpotent (f j)) : IsNilpotent (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact Commute.isNilpotent_add (Commute.all _ _) (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Product of rescaled exponentials**: for any finite family of nilpotent classes `f j ∈ H_γ`
and scalar `c : ℂ`, `∏ j ∈ s, exp(c f_j) = exp(c ∑ j ∈ s, f_j)`. -/
theorem evalPowerSeriesOrbifold_exp_sum {ι : Type*} (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) (s : Finset ι) (c : ℂ)
    (f : ι → Φ.SectorCohomology hsim γ) (hf : ∀ j, IsNilpotent (f j)) :
    ∏ j ∈ s, Φ.evalPowerSeriesOrbifold hsim γ (f j) (hf j)
        (PowerSeries.rescale c (PowerSeries.exp ℂ)) =
      Φ.evalPowerSeriesOrbifold hsim γ (∑ j ∈ s, f j)
        (Φ.isNilpotent_sum_sector hsim γ fun j _ ↦ hf j)
        (PowerSeries.rescale c (PowerSeries.exp ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [Φ.evalPowerSeriesOrbifold_zero, constantCoeff_rescale_complex,
      PowerSeries.constantCoeff_exp, map_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, ih,
      Φ.evalPowerSeriesOrbifold_rescale hsim γ (hf a),
      Φ.evalPowerSeriesOrbifold_rescale hsim γ (Φ.isNilpotent_sum_sector hsim γ fun j _ ↦ hf j),
      ← Φ.evalPowerSeriesOrbifold_exp_add hsim γ,
      Φ.evalPowerSeriesOrbifold_rescale hsim γ (Φ.isNilpotent_sum_sector hsim γ fun j _ ↦ hf j)]
    exact evalPowerSeriesOrbifold_congr_arg Φ hsim γ _ _
      (by rw [Finset.sum_insert hat, smul_add]) _

/-- Evaluation identity for `invGammaDivXPowerSeries`: for `m ≤ 0` and any `c : ℂ`,
`(c • x) * (1 / (X Γ(m + X)))(c x) = (1 / Γ(m + X))(c x)` in `H_γ`. -/
theorem evalPowerSeriesOrbifold_invGammaDivX_mul (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) {x : Φ.SectorCohomology hsim γ}
    (hx : IsNilpotent x) (c : ℂ) {m : ℤ} (hm : m ≤ 0) :
    (c • x) * Φ.evalPowerSeriesOrbifold hsim γ x hx
        (PowerSeries.rescale c (Complex.invGammaDivXPowerSeries m)) =
      Φ.evalPowerSeriesOrbifold hsim γ x hx
        (PowerSeries.rescale c (Complex.invGammaPowerSeries (m : ℂ))) := by
  have h1 := congrArg (Φ.evalPowerSeriesOrbifold hsim γ (c • x) (hx.smul c))
    (Complex.X_mul_invGammaDivXPowerSeries hm)
  simpa [Φ.evalPowerSeriesOrbifold_rescale, Φ.evalPowerSeriesOrbifold_X] using h1

/-- Functional shift for `invGammaDivXPowerSeries` on negative integers `m < 0`:
`(m + c x) * invGammaDivX(m + 1)(c x) = invGammaDivX(m)(c x)` in `H_γ`. -/
theorem evalPowerSeriesOrbifold_invGammaDivX_shift (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) {x : Φ.SectorCohomology hsim γ}
    (hx : IsNilpotent x) (c : ℂ) {m : ℤ} (hm : m < 0) :
    (algebraMap ℂ (Φ.SectorCohomology hsim γ) (m : ℂ) + c • x) *
        Φ.evalPowerSeriesOrbifold hsim γ x hx
          (PowerSeries.rescale c (Complex.invGammaDivXPowerSeries (m + 1))) =
      Φ.evalPowerSeriesOrbifold hsim γ x hx
        (PowerSeries.rescale c (Complex.invGammaDivXPowerSeries m)) := by
  have h1 := congrArg (Φ.evalPowerSeriesOrbifold hsim γ (c • x) (hx.smul c))
    (Complex.mul_invGammaDivXPowerSeries_add_one hm)
  simpa [Φ.evalPowerSeriesOrbifold_rescale, Φ.evalPowerSeriesOrbifold_C,
    Φ.evalPowerSeriesOrbifold_X] using h1

/-- Functional shift for `invGammaPowerSeries` at any `a : ℂ`:
`(a + c x) * invGamma(a + 1)(c x) = invGamma(a)(c x)` in `H_γ`. -/
theorem evalPowerSeriesOrbifold_invGamma_shift (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) {x : Φ.SectorCohomology hsim γ}
    (hx : IsNilpotent x) (c a : ℂ) :
    (algebraMap ℂ (Φ.SectorCohomology hsim γ) a + c • x) *
        Φ.evalPowerSeriesOrbifold hsim γ x hx
          (PowerSeries.rescale c (Complex.invGammaPowerSeries (a + 1))) =
      Φ.evalPowerSeriesOrbifold hsim γ x hx
        (PowerSeries.rescale c (Complex.invGammaPowerSeries a)) := by
  have h1 := congrArg (Φ.evalPowerSeriesOrbifold hsim γ (c • x) (hx.smul c))
    (Complex.mul_invGammaPowerSeries_add_one a)
  simpa [Φ.evalPowerSeriesOrbifold_rescale, Φ.evalPowerSeriesOrbifold_C,
    Φ.evalPowerSeriesOrbifold_X] using h1

private theorem gammaPowerSeries_add_one {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    Complex.gammaPowerSeries (a + 1) =
      (PowerSeries.C a + PowerSeries.X) * Complex.gammaPowerSeries a := by
  have ha1 : ∀ m : ℕ, a + 1 ≠ -(m : ℂ) := fun m h ↦ by
    refine ha (m + 1) ?_
    push_cast
    linear_combination h
  have hu : IsUnit (Complex.invGammaPowerSeries (a + 1)) :=
    Complex.isUnit_invGammaPowerSeries ha1
  apply hu.mul_left_cancel
  rw [Complex.invGammaPowerSeries_mul_gammaPowerSeries ha1]
  symm
  calc Complex.invGammaPowerSeries (a + 1) *
          ((PowerSeries.C a + PowerSeries.X) * Complex.gammaPowerSeries a)
      = ((PowerSeries.C a + PowerSeries.X) * Complex.invGammaPowerSeries (a + 1)) *
          Complex.gammaPowerSeries a := by ring
    _ = Complex.invGammaPowerSeries a * Complex.gammaPowerSeries a := by
        rw [Complex.mul_invGammaPowerSeries_add_one a]
    _ = 1 := Complex.invGammaPowerSeries_mul_gammaPowerSeries ha

/-- **Pochhammer shift for `gammaPowerSeries` on nilpotent classes**: for any `a : ℂ` avoiding
nonpositive integers and any `k : ℕ`,
`Γ(a + k + c x) = (∏_{j=0}^{k-1} (a + j + c x)) * Γ(a + c x)` in `H_γ`. -/
theorem evalPowerSeriesOrbifold_gamma_shift_nat_add (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector) {x : Φ.SectorCohomology hsim γ}
    (hx : IsNilpotent x) (c : ℂ) {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (k : ℕ) :
    Φ.evalPowerSeriesOrbifold hsim γ x hx
        (PowerSeries.rescale c (Complex.gammaPowerSeries (a + (k : ℂ)))) =
      (∏ j ∈ Finset.range k, (algebraMap ℂ (Φ.SectorCohomology hsim γ) (a + (j : ℂ)) + c • x)) *
        Φ.evalPowerSeriesOrbifold hsim γ x hx
          (PowerSeries.rescale c (Complex.gammaPowerSeries a)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hak : ∀ m : ℕ, a + (k : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
      refine ha (m + k) ?_
      push_cast
      linear_combination h
    have hstep : Complex.gammaPowerSeries (a + ((k + 1 : ℕ) : ℂ)) =
        (PowerSeries.C (a + (k : ℂ)) + PowerSeries.X) *
          Complex.gammaPowerSeries (a + (k : ℂ)) := by
      rw [show a + ((k + 1 : ℕ) : ℂ) = (a + (k : ℂ)) + 1 by push_cast; ring]
      exact gammaPowerSeries_add_one hak
    rw [Φ.evalPowerSeriesOrbifold_rescale hsim γ hx, hstep, map_mul, map_add,
      Φ.evalPowerSeriesOrbifold_C, Φ.evalPowerSeriesOrbifold_X,
      ← Φ.evalPowerSeriesOrbifold_rescale hsim γ hx, ih, Finset.prod_range_succ, mul_assoc]
    ring

end NilpotentPowerSeriesCalculus

section CharacteristicUnitsAndInvolution

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem real_ne_neg_nat_of_pos {r : ℝ} (hr : 0 < r) : ∀ m : ℕ, (r : ℂ) ≠ -(m : ℂ) := by
  intro m h
  have hre : r = -(m : ℝ) := by simpa using congrArg Complex.re h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- Every twisted-sector Gamma class `\hat{Γ}_γ` is a unit in `H_γ`. -/
theorem isUnit_orbifoldGammaClass (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : IsUnit (Φ.orbifoldGammaClass hsim γ) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  change IsUnit (∏ ρ : Φ.Ray,
    if ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then
      Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
        (gammaShiftSeries ((γ.coord hsim ρ : ℚ) : ℂ))
    else if ρ ∈ Φ.starLinkRays (γ.minCone hsim) then
      Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
        (gammaShiftSeries 1)
    else 1)
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun ρ _ ↦ ?_
  split_ifs with hcone hlink
  · have hc0 : (0 : ℝ) < (γ.coord hsim ρ : ℝ) :=
      Rat.cast_pos.2 (γ.coord_mem_Ioo_of_mem hsim hcone).1
    have hnp : ∀ m : ℕ, ((γ.coord hsim ρ : ℚ) : ℂ) ≠ -(m : ℂ) := by
      simpa using real_ne_neg_nat_of_pos hc0
    have hu : IsUnit (gammaShiftSeries ((γ.coord hsim ρ : ℚ) : ℂ)) := by
      change IsUnit (PowerSeries.rescale ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)
        (Complex.gammaPowerSeries ((γ.coord hsim ρ : ℚ) : ℂ)))
      exact (Complex.isUnit_gammaPowerSeries hnp).map
        (PowerSeries.rescale ((2 * (Real.pi : ℂ) * Complex.I)⁻¹))
    exact hu.map (Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
      (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ))
  · have hnp : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by simpa using real_ne_neg_nat_of_pos one_pos
    have hu : IsUnit (gammaShiftSeries 1) := by
      change IsUnit (PowerSeries.rescale ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)
        (Complex.gammaPowerSeries 1))
      exact (Complex.isUnit_gammaPowerSeries hnp).map
        (PowerSeries.rescale ((2 * (Real.pi : ℂ) * Complex.I)⁻¹))
    exact hu.map (Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
      (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ))
  · exact isUnit_one

/-- Every twisted-sector Todd class `\mathrm{Td}(γ)` is a unit in `H_γ`. -/
theorem isUnit_orbifoldToddClass (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) : IsUnit (Φ.orbifoldToddClass hsim γ) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  change IsUnit (∏ ρ : Φ.Ray,
    if hcone : ρ ∈ Φ.coneRayFinset (γ.minCone hsim) then
      have hc0 : (0 : ℝ) < (γ.coord hsim ρ : ℝ) :=
        Rat.cast_pos.2 (γ.coord_mem_Ioo_of_mem hsim hcone).1
      have hc1 : (γ.coord hsim ρ : ℝ) < 1 :=
        (Rat.cast_lt.2 (γ.coord_mem_Ioo_of_mem hsim hcone).2).trans_eq Rat.cast_one
      Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
        (twistedToddSeries hc0 hc1)
    else if ρ ∈ Φ.starLinkRays (γ.minCone hsim) then
      Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ)
        untwistedToddSeries
    else 1)
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun ρ _ ↦ ?_
  split_ifs with hcone hlink
  · have hc0 : (0 : ℝ) < (γ.coord hsim ρ : ℝ) :=
      Rat.cast_pos.2 (γ.coord_mem_Ioo_of_mem hsim hcone).1
    have hc1 : (γ.coord hsim ρ : ℝ) < 1 :=
      (Rat.cast_lt.2 (γ.coord_mem_Ioo_of_mem hsim hcone).2).trans_eq Rat.cast_one
    have hu : IsUnit (twistedToddSeries hc0 hc1) :=
      Units.isUnit (Complex.isUnit_one_sub_exp_twist (γ := 1 - (γ.coord hsim ρ : ℝ))
        (sub_pos.mpr hc1) (sub_lt_self 1 hc0)).unit⁻¹
    exact hu.map (Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
      (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ))
  · have hu : IsUnit untwistedToddSeries := by
      change IsUnit (bernoulli'PowerSeries ℂ)
      have hprod : IsUnit (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ) *
          bernoulli'PowerSeries ℂ) := by
        rw [← Complex.gammaPowerSeries_one_mul_eq_todd]
        have h1 : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by simpa using real_ne_neg_nat_of_pos one_pos
        exact ((Complex.isUnit_gammaPowerSeries h1).map _).mul
          ((Complex.isUnit_gammaPowerSeries h1).map _)
      exact isUnit_of_mul_isUnit_right hprod
    exact hu.map (Φ.evalPowerSeriesOrbifold hsim γ (Φ.orbifoldDivisorClass hsim γ ρ)
      (Φ.isNilpotent_orbifoldDivisorClass hsim γ ρ))
  · exact isUnit_one

/-- Action of `orbifoldInvolution` on a single twisted-sector summand `DirectSum.lof`. -/
@[simp]
theorem orbifoldInvolution_lof (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    [inst : DecidableEq Φ.BoxSector] (γ : Φ.BoxSector) (a : Φ.SectorCohomology hsim γ) :
    Φ.orbifoldInvolution hsim
        (DirectSum.lof ℂ Φ.BoxSector (fun δ ↦ Φ.SectorCohomology hsim δ) γ a) =
      DirectSum.lof ℂ Φ.BoxSector (fun δ ↦ Φ.SectorCohomology hsim δ) (γ.dual hsim)
        (Φ.sectorInvolution hsim γ a) := by
  obtain rfl : inst = Classical.decEq Φ.BoxSector := Subsingleton.elim _ _
  classical
  change DirectSum.toModule ℂ Φ.BoxSector _ (fun δ ↦
    (DirectSum.lof ℂ Φ.BoxSector _ (δ.dual hsim)).comp (Φ.sectorInvolution hsim δ).toLinearMap)
      (DirectSum.lof ℂ Φ.BoxSector _ γ a) = _
  rw [DirectSum.toModule_lof]
  rfl

private noncomputable def sectorCast (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {γ₁ γ₂ : Φ.BoxSector} (h : γ₁ = γ₂) :
    Φ.SectorCohomology hsim γ₁ ≃ₐ[ℂ] Φ.SectorCohomology hsim γ₂ := by
  subst h
  exact AlgEquiv.refl

private theorem sectorCast_lof (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    [DecidableEq Φ.BoxSector] {γ₁ γ₂ : Φ.BoxSector} (h : γ₁ = γ₂)
    (x : Φ.SectorCohomology hsim γ₁) :
    DirectSum.lof ℂ Φ.BoxSector (fun δ ↦ Φ.SectorCohomology hsim δ) γ₁ x =
      DirectSum.lof ℂ Φ.BoxSector (fun δ ↦ Φ.SectorCohomology hsim δ) γ₂
        (sectorCast Φ hsim h x) := by
  subst h
  rfl

private theorem sectorCast_sectorLinkDivisor (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    {γ₁ γ₂ : Φ.BoxSector} (h : γ₁ = γ₂) (r : Φ.sectorLinkRays hsim γ₁) :
    sectorCast Φ hsim h (Φ.sectorLinkDivisor hsim γ₁ r) =
      Φ.sectorLinkDivisor hsim γ₂ ⟨r.1, by subst h; exact r.2⟩ := by
  subst h
  rfl

private theorem sectorInvolution_dual_lof (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    [DecidableEq Φ.BoxSector] (γ : Φ.BoxSector) (a : Φ.SectorCohomology hsim γ) :
    DirectSum.lof ℂ Φ.BoxSector (fun δ ↦ Φ.SectorCohomology hsim δ) ((γ.dual hsim).dual hsim)
        (Φ.sectorInvolution hsim (γ.dual hsim) (Φ.sectorInvolution hsim γ a)) =
      DirectSum.lof ℂ Φ.BoxSector (fun δ ↦ Φ.SectorCohomology hsim δ) γ a := by
  have hdd : (γ.dual hsim).dual hsim = γ := γ.dual_dual hsim
  rw [sectorCast_lof Φ hsim hdd]
  congr 1
  let ψ : Φ.SectorCohomology hsim γ →ₐ[ℂ] Φ.SectorCohomology hsim γ :=
    (sectorCast Φ hsim hdd).toAlgHom.comp
      ((Φ.sectorInvolution hsim (γ.dual hsim)).comp (Φ.sectorInvolution hsim γ))
  suffices hψ : ψ = AlgHom.id ℂ (Φ.SectorCohomology hsim γ) by
    exact AlgHom.congr_fun hψ a
  have hlink : ∀ ρ : Φ.sectorLinkRays hsim γ,
      ψ (Φ.sectorLinkDivisor hsim γ ρ) = Φ.sectorLinkDivisor hsim γ ρ := fun ρ ↦ by
    change sectorCast Φ hsim hdd (Φ.sectorInvolution hsim (γ.dual hsim)
      (Φ.sectorInvolution hsim γ (Φ.sectorLinkDivisor hsim γ ρ))) = _
    rw [Φ.sectorInvolution_sectorLinkDivisor, map_neg, Φ.sectorInvolution_sectorLinkDivisor,
      neg_neg, sectorCast_sectorLinkDivisor]
  ext x
  refine Quotient.inductionOn' x fun p ↦ ?_
  change ψ (Φ.toSectorCohomology hsim γ p) = Φ.toSectorCohomology hsim γ p
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.monomial_eq, map_mul, map_mul,
      show Φ.toSectorCohomology hsim γ (MvPolynomial.C c) =
        algebraMap ℂ (Φ.SectorCohomology hsim γ) c from (Φ.toSectorCohomology hsim γ).commutes c,
      AlgHom.commutes, Finsupp.prod, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun ρ _ ↦ ?_
    rw [map_pow, map_pow]
    exact congrArg (· ^ m ρ) (hlink ρ)
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- The orbifold involution `*` on `OrbifoldCohomology` is involutive: `(a^*)^* = a`. -/
theorem orbifoldInvolution_involutive (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) :
    Function.Involutive (Φ.orbifoldInvolution hsim) := by
  classical
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp
  | of γ a =>
    rw [← DirectSum.lof_eq_of ℂ, Φ.orbifoldInvolution_lof, Φ.orbifoldInvolution_lof,
      sectorInvolution_dual_lof]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end CharacteristicUnitsAndInvolution

section GorensteinReflection

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- On a Gorenstein (Calabi–Yau) simplicial fan with degree character `deg : N →+ ℤ` satisfying
`deg(v_ρ) = 1` for every ray `ρ`, the sum of all ray divisor classes vanishes in `H_γ`. -/
theorem sum_orbifoldDivisorClass_eq_zero_of_gorenstein (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    (deg : N →+ ℤ) (hdeg : ∀ ρ : Φ.Ray, deg (Φ.rayGenerator ρ) = 1) :
    let _ := Fintype.ofFinite Φ.Ray
    ∑ ρ : Φ.Ray, Φ.orbifoldDivisorClass hsim γ ρ = 0 := by
  let _ := Fintype.ofFinite Φ.Ray
  have hrel := Φ.orbifoldDivisorLinearRel hsim γ deg
  simpa [hdeg] using hrel

/-- On a Gorenstein simplicial fan (`deg(v_ρ) = 1` for all `ρ`), the sum of the box coordinates of
any twisted sector `γ` equals the integer degree `deg(γ.val)`. -/
theorem sum_coord_eq_deg_of_gorenstein (Φ : Fan i) (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial)
    (γ : Φ.BoxSector) (deg : N →+ ℤ) (hdeg : ∀ ρ : Φ.Ray, deg (Φ.rayGenerator ρ) = 1) :
    ∑ ρ ∈ Φ.coneRayFinset (γ.minCone hsim), γ.coord hsim ρ = (deg γ.val : ℚ) := by
  have hreal : (deg γ.val : ℝ) =
      ∑ ρ ∈ Φ.coneRayFinset (γ.minCone hsim), (γ.coord hsim ρ : ℝ) := by
    have h1 := congrArg (Φ.lattice.realCharacter deg) (γ.map_val_eq_sum_coord hsim)
    rw [Φ.lattice.realCharacter_apply, map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun ρ _ ↦ ?_)
    rw [map_smul, Φ.lattice.realCharacter_apply, hdeg ρ, Int.cast_one, smul_eq_mul, mul_one]
  exact Rat.cast_injective (α := ℝ) (by simpa [Rat.cast_sum] using hreal.symm)

private theorem exp_neg_pi_mul_I_mul_int (k : ℤ) :
    Complex.exp (-(↑Real.pi * Complex.I * (k : ℂ))) = (-1 : ℂ) ^ k := by
  rw [show -(↑Real.pi * Complex.I * (k : ℂ)) = (k : ℂ) * (-(↑Real.pi * Complex.I)) by ring,
    Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- **Gorenstein / Calabi–Yau Gamma–Todd reflection identity**: when `deg : N →+ ℤ` takes value
`1` on every primitive ray generator, the exponential divisor factor collapses to `1` and the
twisted phase simplifies to `(-1)^{deg(γ^∨)}`:
`(\hat{Γ}_γ)^* * \hat{Γ}_{γ^∨} = (2πi)^{|σ(γ)(1)|} (-1)^{deg(γ^∨)} \mathrm{Td}(γ^∨)` in
`H_{γ^∨}`. -/
theorem orbifoldGammaClass_star_mul_of_gorenstein (Φ : Fan i)
    (hsim : ∀ σ ∈ Φ.cones, σ.IsSimplicial) (γ : Φ.BoxSector)
    (deg : N →+ ℤ) (hdeg : ∀ ρ : Φ.Ray, deg (Φ.rayGenerator ρ) = 1) :
    Φ.sectorInvolution hsim γ (Φ.orbifoldGammaClass hsim γ) *
      Φ.orbifoldGammaClass hsim (γ.dual hsim) =
      algebraMap ℂ (Φ.SectorCohomology hsim (γ.dual hsim))
        ((2 * ↑Real.pi * Complex.I) ^ (Φ.coneRayFinset (γ.minCone hsim)).card *
          (-1 : ℂ) ^ (deg (γ.dual hsim).val)) *
        Φ.orbifoldToddClass hsim (γ.dual hsim) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  let τ := γ.minCone hsim
  let γ' := γ.dual hsim
  rw [Φ.orbifoldGammaClass_star_mul hsim γ, mul_comm]
  congr 1
  have hsplit :
      (∏ ρ : Φ.Ray,
        if ρ ∈ Φ.coneRayFinset τ then
          algebraMap ℂ (Φ.SectorCohomology hsim γ')
            (2 * ↑Real.pi * Complex.I *
              Complex.exp (-(↑Real.pi * Complex.I * ((γ'.coord hsim ρ : ℚ) : ℂ)))) *
            Φ.evalPowerSeriesOrbifold hsim γ' (Φ.orbifoldDivisorClass hsim γ' ρ)
              (Φ.isNilpotent_orbifoldDivisorClass hsim γ' ρ)
              (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ))
        else if ρ ∈ Φ.starLinkRays τ then
          Φ.evalPowerSeriesOrbifold hsim γ' (Φ.orbifoldDivisorClass hsim γ' ρ)
            (Φ.isNilpotent_orbifoldDivisorClass hsim γ' ρ)
            (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ))
        else 1) =
      (∏ ρ ∈ Φ.coneRayFinset τ,
        algebraMap ℂ (Φ.SectorCohomology hsim γ')
          (2 * ↑Real.pi * Complex.I *
            Complex.exp (-(↑Real.pi * Complex.I * ((γ'.coord hsim ρ : ℚ) : ℂ))))) *
      (∏ ρ : Φ.Ray,
        Φ.evalPowerSeriesOrbifold hsim γ' (Φ.orbifoldDivisorClass hsim γ' ρ)
          (Φ.isNilpotent_orbifoldDivisorClass hsim γ' ρ)
          (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ))) := by
    have hfactor : ∀ ρ : Φ.Ray,
        (if ρ ∈ Φ.coneRayFinset τ then
          algebraMap ℂ (Φ.SectorCohomology hsim γ')
            (2 * ↑Real.pi * Complex.I *
              Complex.exp (-(↑Real.pi * Complex.I * ((γ'.coord hsim ρ : ℚ) : ℂ)))) *
            Φ.evalPowerSeriesOrbifold hsim γ' (Φ.orbifoldDivisorClass hsim γ' ρ)
              (Φ.isNilpotent_orbifoldDivisorClass hsim γ' ρ)
              (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ))
        else if ρ ∈ Φ.starLinkRays τ then
          Φ.evalPowerSeriesOrbifold hsim γ' (Φ.orbifoldDivisorClass hsim γ' ρ)
            (Φ.isNilpotent_orbifoldDivisorClass hsim γ' ρ)
            (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ))
        else 1) =
        (if ρ ∈ Φ.coneRayFinset τ then
          algebraMap ℂ (Φ.SectorCohomology hsim γ')
            (2 * ↑Real.pi * Complex.I *
              Complex.exp (-(↑Real.pi * Complex.I * ((γ'.coord hsim ρ : ℚ) : ℂ))))
        else 1) *
        Φ.evalPowerSeriesOrbifold hsim γ' (Φ.orbifoldDivisorClass hsim γ' ρ)
          (Φ.isNilpotent_orbifoldDivisorClass hsim γ' ρ)
          (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ)) := fun ρ ↦ by
      by_cases hc : ρ ∈ Φ.coneRayFinset τ
      · simp [hc]
      · by_cases hl : ρ ∈ Φ.starLinkRays τ
        · simp [hc, hl]
        · have hnot : ρ ∉ Φ.starRays (γ'.minCone hsim) := by
            rw [γ.minCone_dual hsim]
            intro hs
            exact hl ((Φ.mem_starLinkRays τ ρ).2 ⟨hs, hc⟩)
          have hzero : Φ.orbifoldDivisorClass hsim γ' ρ = 0 :=
            Φ.orbifoldDivisorClass_of_notMem_starRays hsim γ' hnot
          have hexp1 : Φ.evalPowerSeriesOrbifold hsim γ' (Φ.orbifoldDivisorClass hsim γ' ρ)
              (Φ.isNilpotent_orbifoldDivisorClass hsim γ' ρ)
              (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ)) = 1 := by
            rw [evalPowerSeriesOrbifold_congr_arg Φ hsim γ' _ IsNilpotent.zero hzero,
              Φ.evalPowerSeriesOrbifold_zero, constantCoeff_rescale_complex,
              PowerSeries.constantCoeff_exp, map_one]
          simp only [hc, hl, ↓reduceIte]
          rw [hexp1, one_mul]
    simp_rw [hfactor, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext ρ; simp) fun _ _ ↦ rfl
  rw [hsplit]
  have hexp_prod : (∏ ρ : Φ.Ray,
      Φ.evalPowerSeriesOrbifold hsim γ' (Φ.orbifoldDivisorClass hsim γ' ρ)
        (Φ.isNilpotent_orbifoldDivisorClass hsim γ' ρ)
        (PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ))) = 1 := by
    rw [Φ.evalPowerSeriesOrbifold_exp_sum hsim γ' Finset.univ (-(1 / 2 : ℂ))
      (fun ρ ↦ Φ.orbifoldDivisorClass hsim γ' ρ)
      (fun ρ ↦ Φ.isNilpotent_orbifoldDivisorClass hsim γ' ρ)]
    have hsum0 : ∑ ρ : Φ.Ray, Φ.orbifoldDivisorClass hsim γ' ρ = 0 :=
      Φ.sum_orbifoldDivisorClass_eq_zero_of_gorenstein hsim γ' deg hdeg
    rw [evalPowerSeriesOrbifold_congr_arg Φ hsim γ' _ IsNilpotent.zero hsum0,
      Φ.evalPowerSeriesOrbifold_zero, constantCoeff_rescale_complex,
      PowerSeries.constantCoeff_exp, map_one]
  rw [hexp_prod, mul_one, ← map_prod, Finset.prod_mul_distrib, Finset.prod_const,
    ← Complex.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  have hsum_coord : ∑ ρ ∈ Φ.coneRayFinset τ, ((γ'.coord hsim ρ : ℚ) : ℂ) =
      ((deg γ'.val : ℤ) : ℂ) := by
    have hq := Φ.sum_coord_eq_deg_of_gorenstein hsim γ' deg hdeg
    rw [γ.minCone_dual hsim] at hq
    exact_mod_cast hq
  rw [hsum_coord, exp_neg_pi_mul_I_mul_int]

end GorensteinReflection

end TauCeti.Toric.Fan
