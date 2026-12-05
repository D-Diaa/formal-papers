/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicInterpolation.OperatorAction
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Rescale

/-!
# Nilpotent Derivations on Restricted Power Series Balls

This module constructs the restricted power series polyball algebras
`PolyBall p m S = S⟨X/p^m, Y/p^m, Z/p^m⟩` over an ultrametric commutative Banach algebra `S`,
their radius-shrinking transitions, their filtered colimit `PolyBallColimit`, the isometric
rescaling equivalence to the unit polyball `PolyBall p 0 S`, and the upper-triangular nilpotent
derivation `∇_θ = θ + X_1 ∂_{X_0}`. We establish the exact Mahler polynomial formula in both
subset-product and maximal-contiguous-block forms, and deduce polyradius independence of Gauss
norms and operator norms of `mahlerPoly p (nilpDeriv p m θ) k`.

## Main declarations

* `Padic.polyBallRadius`, `Padic.PolyBall`, `Padic.polyBallVar`, `Padic.polyBallMonomial`,
  `Padic.polyBallNormMonomial`, `Padic.polyBallRestrict`, `Padic.PolyBallColimit`: restricted
  power series polyballs on `MvPowerSeries.IsRestricted.subring`, radius-shrinking transitions,
  and filtered colimit.
* `Padic.polyBallRescaleEquiv`, `Padic.isometry_polyBallRescaleEquiv`,
  `Padic.polyBallRescaleEquiv_eq_restrictedRescaleEquiv`: isometric `S`-algebra equivalence from
  `PolyBall p m S` to `PolyBall p 0 S`.
* `Padic.nilpDeriv`, `Padic.nilpDeriv_mul`, `Padic.nilpDerivColimit`: the continuous nilpotent
  derivation `θ + X_1 ∂_{X_0}`, its Leibniz rule, transition commutation, and colimit lift.
* `Padic.maximalBlocks`, `Padic.nilpSubsetOp`, `Padic.nilpBlockOp`,
  `Padic.mahlerPoly_nilpDeriv_monomial`, `Padic.mahlerPoly_nilpDeriv_monomial_blocks`,
  `Padic.mahlerPoly_nilpDeriv_normMonomial_blocks`: exact Mahler polynomial formulas.
* `Padic.norm_mahlerPoly_nilpDeriv_eq`, `Padic.norm_mahlerPoly_nilpDeriv_normMonomial_eq`:
  polyradius independence of operator norms and normalized-monomial Gauss norms.

## Source correspondence

* `\label{def:nilp-deriv-ball}`: `Padic.PolyBall`, `Padic.polyBallRestrict`, `Padic.nilpDeriv`,
  `Padic.PolyBallColimit`, `Padic.nilpDerivColimit`
* `\label{lem:nilp-deriv-mahler}`: `Padic.mahlerPoly_nilpDeriv_monomial`,
  `Padic.mahlerPoly_nilpDeriv_monomial_blocks`, `Padic.mahlerPoly_nilpDeriv_normMonomial_blocks`
* `\label{cor:nilp-deriv-norm-indep}`: `Padic.norm_mahlerPoly_nilpDeriv_normMonomial_eq`,
  `Padic.norm_mahlerPoly_nilpDeriv_eq`
-/

@[expose] public section

open Filter Topology Finset
open scoped TauCeti.RingOpNorm

namespace Padic

/-! ### Section 1: Restricted power series polyballs, transitions, and `nilpDeriv` -/

section PolyBallDefs

/-- Bounded scalar multiplication of a base normed commutative ring `R` on a restricted power
series ring over an `R`-algebra `S`. -/
instance instIsBoundedSMulIsRestrictedSubring {σ R S : Type*}
    [NormedCommRing R] [NormedCommRing S] [IsUltrametricDist S]
    [Algebra R S] [IsBoundedSMul R S] {c : σ → ℝ} [∀ i, Fact (0 < c i)] :
    IsBoundedSMul R (MvPowerSeries.IsRestricted.subring (R := S) c) :=
  IsBoundedSMul.of_norm_smul_le fun r f ↦
    MvPowerSeries.norm_le_iff.mpr fun t ↦ by
      rw [TauCeti.MvPowerSeries.coe_smul_isRestrictedSubring, ← algebraMap_smul S r,
        MvPowerSeries.coeff_smul, ← Algebra.smul_def]
      calc ‖r • MvPowerSeries.coeff t (f : MvPowerSeries σ S)‖ * t.prod (c · ^ ·)
          ≤ ‖r‖ * (‖MvPowerSeries.coeff t (f : MvPowerSeries σ S)‖ * t.prod (c · ^ ·)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (norm_smul_le r _) (MvPowerSeries.prod_pow_pos t).le
        _ ≤ ‖r‖ * ‖f‖ :=
            mul_le_mul_of_nonneg_left (MvPowerSeries.norm_coeff_mul_prod_le f t) (norm_nonneg r)

/-- Constant 3-variable polyradius `i ↦ (p ^ m)⁻¹`. -/
noncomputable def polyBallRadius (p m : ℕ) : Fin 3 → ℝ := fun _ ↦ ((p : ℝ) ^ m)⁻¹

theorem polyBallRadius_def (p m : ℕ) :
    polyBallRadius p m = fun _ : Fin 3 ↦ ((p : ℝ) ^ m)⁻¹ := rfl

@[simp, grind =]
theorem polyBallRadius_apply (p m : ℕ) (i : Fin 3) : polyBallRadius p m i = ((p : ℝ) ^ m)⁻¹ := rfl

@[simp]
theorem polyBallRadius_zero (p : ℕ) : polyBallRadius p 0 = fun _ : Fin 3 ↦ (1 : ℝ) := by
  ext i; simp [polyBallRadius]

/-- Positivity of `polyBallRadius p m i` when `p` is prime. -/
instance instFactPosPolyBallRadius (p m : ℕ) [hp : Fact p.Prime] (i : Fin 3) :
    Fact (0 < polyBallRadius p m i) :=
  ⟨inv_pos.mpr (pow_pos (by exact_mod_cast hp.out.pos) m)⟩

theorem polyBallRadius_anti {p : ℕ} [hp : Fact p.Prime] {m m' : ℕ} (hmm' : m ≤ m') :
    polyBallRadius p m' ≤ polyBallRadius p m := fun _ ↦
  inv_anti₀ (pow_pos (by exact_mod_cast hp.out.pos) m)
    (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) hmm')

theorem prod_polyBallRadius (p m : ℕ) (n : Fin 3 →₀ ℕ) :
    n.prod (polyBallRadius p m · ^ ·) = (((p : ℝ) ^ m)⁻¹) ^ (n 0 + n 1 + n 2) := by
  have hsum : ∑ i ∈ n.support, n i = n 0 + n 1 + n 2 := by
    rw [Finset.sum_subset (Finset.subset_univ n.support)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_three]
  rw [Finsupp.prod]
  simp only [polyBallRadius_apply, Finset.prod_pow_eq_pow_sum, hsum]

/-- Canonical `S`-Banach algebra `S⟨X/p^m, Y/p^m, Z/p^m⟩` of 3-variable restricted power series
on the closed polyball of radius `p ^ (-m)` (`\label{def:nilp-deriv-ball}`). -/
abbrev PolyBall (p m : ℕ) (S : Type*) [NormedCommRing S] [IsUltrametricDist S] : Type _ :=
  MvPowerSeries.IsRestricted.subring (R := S) (polyBallRadius p m)

/-- Exponent vector `(a, b, c)` in `Fin 3 →₀ ℕ`. -/
noncomputable def monomialExp (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

theorem monomialExp_def (a b c : ℕ) :
    monomialExp a b c = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c := rfl

@[simp, grind =] theorem monomialExp_zero (a b c : ℕ) : monomialExp a b c 0 = a := by
  simp [monomialExp]

@[simp, grind =] theorem monomialExp_one (a b c : ℕ) : monomialExp a b c 1 = b := by
  simp [monomialExp]

@[simp, grind =] theorem monomialExp_two (a b c : ℕ) : monomialExp a b c 2 = c := by
  simp [monomialExp]

theorem eq_monomialExp (n : Fin 3 →₀ ℕ) : n = monomialExp (n 0) (n 1) (n 2) := by
  ext i; fin_cases i <;> simp

theorem monomialExp_eq_iff {a b c a' b' c' : ℕ} :
    monomialExp a b c = monomialExp a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h,
    by simpa using congrArg (· 2) h⟩, fun ⟨h1, h2, h3⟩ ↦ by subst h1; subst h2; subst h3; rfl⟩

/-- Coordinate variable `X_i` (`i : Fin 3`) in `PolyBall p m S`. -/
noncomputable def polyBallVar (p : ℕ) (S : Type*) [NormedCommRing S] [IsUltrametricDist S]
    (m : ℕ) (i : Fin 3) : PolyBall p m S :=
  ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ i⟩

section BasicBall

variable {S : Type*} [NormedCommRing S] [IsUltrametricDist S]

@[simp] theorem coe_polyBallVar (p m : ℕ) (i : Fin 3) :
    (polyBallVar p S m i : MvPowerSeries (Fin 3) S) = MvPowerSeries.X i := rfl

/-- Monomial `s * X_0^a * X_1^b * X_2^c` in `PolyBall p m S`. -/
noncomputable def polyBallMonomial (p m a b c : ℕ) (s : S) : PolyBall p m S :=
  ⟨MvPowerSeries.monomial (monomialExp a b c) s, MvPowerSeries.isRestricted_monomial _ _ _⟩

theorem polyBallMonomial_def (p m a b c : ℕ) (s : S) :
    (polyBallMonomial p m a b c s : MvPowerSeries (Fin 3) S) =
      MvPowerSeries.monomial (monomialExp a b c) s := rfl

@[simp] theorem coe_polyBallMonomial (p m a b c : ℕ) (s : S) :
    (polyBallMonomial p m a b c s : MvPowerSeries (Fin 3) S) =
      MvPowerSeries.monomial (monomialExp a b c) s := rfl

@[simp] theorem polyBallMonomial_zero_coeff (p m a b c : ℕ) :
    polyBallMonomial p m a b c (0 : S) = 0 := Subtype.ext (by simp)

theorem polyBallMonomial_add_coeff (p m a b c : ℕ) (s₁ s₂ : S) :
    polyBallMonomial p m a b c (s₁ + s₂) =
      polyBallMonomial p m a b c s₁ + polyBallMonomial p m a b c s₂ :=
  Subtype.ext (by simp [map_add])

theorem polyBallMonomial_smul_coeff {R : Type*} [CommSemiring R] [Algebra R S]
    (p m a b c : ℕ) (r : R) (s : S) :
    polyBallMonomial p m a b c (r • s) = r • polyBallMonomial p m a b c s :=
  Subtype.ext <| by
    rw [TauCeti.MvPowerSeries.coe_smul_isRestrictedSubring, coe_polyBallMonomial,
      coe_polyBallMonomial, ← algebraMap_smul S r s, map_smul, algebraMap_smul]

variable {p : ℕ} [hp : Fact p.Prime]

@[simp] theorem norm_polyBallMonomial (m a b c : ℕ) (s : S) :
    ‖polyBallMonomial p m a b c s‖ = ‖s‖ * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c) := by
  rw [polyBallMonomial, MvPowerSeries.norm_monomial, prod_polyBallRadius]; simp

variable (p) in
/-- Normalized monomial `s * (X_0/p^m)^a * (X_1/p^m)^b * (X_2/p^m)^c` in `PolyBall p m S`, having
Gauss norm exactly `‖s‖`. -/
noncomputable def polyBallNormMonomial [NormedAlgebra ℚ_[p] S]
    (m a b c : ℕ) (s : S) : PolyBall p m S :=
  polyBallMonomial p m a b c (((p : ℚ_[p]) ^ (m * (a + b + c)))⁻¹ • s)

theorem polyBallNormMonomial_def [NormedAlgebra ℚ_[p] S] (m a b c : ℕ) (s : S) :
    polyBallNormMonomial p m a b c s =
      polyBallMonomial p m a b c (((p : ℚ_[p]) ^ (m * (a + b + c)))⁻¹ • s) := rfl

@[simp] theorem norm_polyBallNormMonomial [NormedAlgebra ℚ_[p] S] (m a b c : ℕ) (s : S) :
    ‖polyBallNormMonomial p m a b c s‖ = ‖s‖ := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [polyBallNormMonomial_def, norm_polyBallMonomial, norm_smul, norm_inv, norm_pow,
    Padic.norm_p, inv_pow, inv_inv, inv_pow, ← pow_mul, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hp0.ne'), one_mul]

variable (R : Type*) [NormedCommRing R] [Algebra R S]

/-- Radius-shrinking restriction map `PolyBall p m S →L[R] PolyBall p m' S` for `m ≤ m'`
(`\label{def:nilp-deriv-ball}`). -/
noncomputable def polyBallRestrict {m m' : ℕ} (hmm' : m ≤ m') :
    PolyBall p m S →L[R] PolyBall p m' S :=
  (TauCeti.MvPowerSeries.restrictedRadiusCLM (R := S) (polyBallRadius_anti hmm')).restrictScalars R

@[simp] theorem coe_polyBallRestrict {m m' : ℕ} (hmm' : m ≤ m') (f : PolyBall p m S) :
    (polyBallRestrict R hmm' f : MvPowerSeries (Fin 3) S) = f := by
  change (TauCeti.MvPowerSeries.restrictedRadiusCLM (R := S) (polyBallRadius_anti hmm') f :
    MvPowerSeries (Fin 3) S) = f
  rw [TauCeti.MvPowerSeries.restrictedRadiusCLM_apply,
    TauCeti.MvPowerSeries.coe_restrictedRadiusHom]

theorem polyBallRestrict_injective {m m' : ℕ} (hmm' : m ≤ m') :
    Function.Injective (polyBallRestrict (p := p) (S := S) R hmm') :=
  fun _ _ h ↦ Subtype.ext <| by
    have := congrArg Subtype.val h; rwa [coe_polyBallRestrict, coe_polyBallRestrict] at this

@[simp] theorem polyBallRestrict_refl (m : ℕ) :
    polyBallRestrict (p := p) (S := S) R (le_refl m) = ContinuousLinearMap.id R (PolyBall p m S) :=
  ContinuousLinearMap.ext fun f ↦ Subtype.ext (coe_polyBallRestrict R (le_refl m) f)

@[simp] theorem polyBallRestrict_comp {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (polyBallRestrict (p := p) (S := S) R h₂₃).comp (polyBallRestrict R h₁₂) =
      polyBallRestrict R (h₁₂.trans h₂₃) :=
  ContinuousLinearMap.ext fun f ↦ Subtype.ext (by simp)

theorem norm_polyBallRestrict_le {m m' : ℕ} (hmm' : m ≤ m') (f : PolyBall p m S) :
    ‖polyBallRestrict R hmm' f‖ ≤ ‖f‖ :=
  MvPowerSeries.norm_le_iff.mpr fun t ↦ by
    rw [coe_polyBallRestrict]
    have hprod : t.prod (polyBallRadius p m' · ^ ·) ≤ t.prod (polyBallRadius p m · ^ ·) := by
      rw [prod_polyBallRadius, prod_polyBallRadius]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
        (inv_anti₀ (pow_pos (Nat.cast_pos (α := ℝ).mpr hp.out.pos) _)
          (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le : (1 : ℝ) ≤ p) hmm')) _
    exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans
      (MvPowerSeries.norm_coeff_mul_prod_le f t)

@[simp] theorem polyBallRestrict_mul {m m' : ℕ} (hmm' : m ≤ m') (f g : PolyBall p m S) :
    polyBallRestrict R hmm' (f * g) = polyBallRestrict R hmm' f * polyBallRestrict R hmm' g :=
  Subtype.ext (by simp)

@[simp] theorem polyBallRestrict_one {m m' : ℕ} (hmm' : m ≤ m') :
    polyBallRestrict (p := p) (S := S) R hmm' 1 = 1 := Subtype.ext (by simp)

@[simp] theorem polyBallRestrict_monomial {m m' : ℕ} (hmm' : m ≤ m') (a b c : ℕ) (s : S) :
    polyBallRestrict R hmm' (polyBallMonomial p m a b c s) = polyBallMonomial p m' a b c s :=
  Subtype.ext (by simp)

theorem polyBallRestrict_normMonomial [NormedAlgebra ℚ_[p] S] {m m' : ℕ} (hmm' : m ≤ m')
    (a b c : ℕ) (s : S) :
    polyBallRestrict R hmm' (polyBallNormMonomial p m a b c s) =
      ((p : ℚ_[p]) ^ ((m' - m) * (a + b + c))) • polyBallNormMonomial p m' a b c s := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply Subtype.ext
  rw [coe_polyBallRestrict, polyBallNormMonomial_def, polyBallNormMonomial_def,
    TauCeti.MvPowerSeries.coe_smul_isRestrictedSubring, coe_polyBallMonomial, coe_polyBallMonomial,
    ← algebraMap_smul S ((p : ℚ_[p]) ^ ((m' - m) * (a + b + c))), ← map_smul, algebraMap_smul,
    smul_smul]
  congr 2
  rw [show m' * (a + b + c) = (m' - m) * (a + b + c) + m * (a + b + c) by
    rw [← add_mul, Nat.sub_add_cancel hmm'], pow_add, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]

/-- The restriction maps `(polyBallRestrict R h).toLinearMap` form a `DirectedSystem`. -/
instance instDirectedSystemPolyBall :
    DirectedSystem (fun m : ℕ ↦ PolyBall p m S)
      (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap) where
  map_self _ f := Subtype.ext (by simp)
  map_map _ _ _ _ _ f := Subtype.ext (by simp)

end BasicBall

/-- The filtered colimit `V_∞ = lim_{m → ∞} PolyBall p m S` (`\label{def:nilp-deriv-ball}`(b)). -/
abbrev PolyBallColimit (p : ℕ) [Fact p.Prime] (R S : Type*)
    [NormedCommRing R] [NormedCommRing S] [IsUltrametricDist S] [Algebra R S] : Type _ :=
  Module.DirectLimit (fun m : ℕ ↦ PolyBall p m S)
    (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap)

/-! #### Isometric rescaling from `PolyBall p m S` to `PolyBall p 0 S` -/

section Rescale

variable (p m : ℕ) [hp : Fact p.Prime] (S : Type*) [NormedCommRing S] [IsUltrametricDist S]
  [NormedAlgebra ℚ_[p] S]

omit [IsUltrametricDist S] in
/-- Rescaling by `p^m` preserves weighted coefficient norms from radius `p ^ (-m)` to `1`. -/
theorem norm_coeff_rescale_pPow (f : MvPowerSeries (Fin 3) S) (n : Fin 3 →₀ ℕ) :
    ‖MvPowerSeries.coeff n (MvPowerSeries.rescale
        (fun _ : Fin 3 ↦ algebraMap ℚ_[p] S ((p : ℚ_[p]) ^ m)) f)‖ *
        n.prod (polyBallRadius p 0 · ^ ·) =
      ‖MvPowerSeries.coeff n f‖ * n.prod (polyBallRadius p m · ^ ·) := by
  rw [MvPowerSeries.coeff_rescale]
  have hsmul : (n.prod fun _ k ↦ (algebraMap ℚ_[p] S ((p : ℚ_[p]) ^ m)) ^ k) *
        MvPowerSeries.coeff n f =
      (n.prod fun _ k ↦ ((p : ℚ_[p]) ^ m) ^ k) • MvPowerSeries.coeff n f := by
    rw [Algebra.smul_def, map_finsuppProd]
    congr 1; exact Finsupp.prod_congr fun _ _ ↦ (map_pow _ _ _).symm
  rw [hsmul]
  exact TauCeti.MvPowerSeries.norm_prod_pow_smul_mul_prod (E := S) (s := polyBallRadius p 0)
    (r := polyBallRadius p m) (fun _ : Fin 3 ↦ (p : ℚ_[p]) ^ m)
    (fun _ s ↦ by
      simp only [polyBallRadius_apply, pow_zero, inv_one, mul_one, norm_smul, norm_pow,
        Padic.norm_p, inv_pow, mul_comm])
    n _

/-- Isometric `S`-algebra equivalence `PolyBall p m S ≃ₐ[S] PolyBall p 0 S` sending
`(X_0/p^m, X_1/p^m, X_2/p^m) ↦ (X_0, X_1, X_2)`. -/
noncomputable def polyBallRescaleEquiv : PolyBall p m S ≃ₐ[S] PolyBall p 0 S :=
  let u : ℚ_[p]ˣ :=
    Units.mk0 ((p : ℚ_[p]) ^ m) (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  let uS : Sˣ := Units.map (algebraMap ℚ_[p] S).toMonoidHom u
  have hiff : ∀ f : MvPowerSeries (Fin 3) S,
      MvPowerSeries.IsRestricted (polyBallRadius p 0) (MvPowerSeries.rescale (fun _ ↦ (uS : S)) f) ↔
        MvPowerSeries.IsRestricted (polyBallRadius p m) f := fun f ↦
    tendsto_congr' (Eventually.of_forall fun n ↦ norm_coeff_rescale_pPow p m S f n)
  { toFun f := ⟨MvPowerSeries.rescale (fun _ ↦ (uS : S)) f, (hiff f).mpr f.2⟩
    invFun f := ⟨MvPowerSeries.rescale (fun _ ↦ ((uS⁻¹ : Sˣ) : S)) f,
      (hiff _).mp <| by
        have hc := MvPowerSeries.rescale_inv_rescale (fun _ : Fin 3 ↦ uS⁻¹)
          (f : MvPowerSeries (Fin 3) S)
        simp only [inv_inv] at hc; exact hc.symm ▸ f.2⟩
    left_inv f := Subtype.ext (MvPowerSeries.rescale_inv_rescale (fun _ : Fin 3 ↦ uS) f)
    right_inv f := Subtype.ext <| by
      simpa using MvPowerSeries.rescale_inv_rescale (fun _ : Fin 3 ↦ uS⁻¹)
        (f : MvPowerSeries (Fin 3) S)
    map_mul' f g := Subtype.ext (map_mul _ (f : MvPowerSeries (Fin 3) S) g)
    map_add' f g := Subtype.ext (map_add _ (f : MvPowerSeries (Fin 3) S) g)
    commutes' a := Subtype.ext <| by
      change MvPowerSeries.rescale (fun _ ↦ (uS : S)) (MvPowerSeries.C a) = MvPowerSeries.C a
      ext n; rw [MvPowerSeries.coeff_rescale]; by_cases hn : n = 0 <;>
        simp [hn, MvPowerSeries.coeff_C] }

@[simp] theorem coe_polyBallRescaleEquiv (f : PolyBall p m S) :
    (polyBallRescaleEquiv p m S f : MvPowerSeries (Fin 3) S) =
      MvPowerSeries.rescale (fun _ : Fin 3 ↦ algebraMap ℚ_[p] S ((p : ℚ_[p]) ^ m)) f := rfl

@[simp] theorem norm_polyBallRescaleEquiv (f : PolyBall p m S) :
    ‖polyBallRescaleEquiv p m S f‖ = ‖f‖ := by
  rw [MvPowerSeries.norm_eq_gaussNorm, MvPowerSeries.norm_eq_gaussNorm, MvPowerSeries.gaussNorm,
    MvPowerSeries.gaussNorm]
  congr 1; funext n; exact norm_coeff_rescale_pPow p m S f n

theorem isometry_polyBallRescaleEquiv : Isometry (polyBallRescaleEquiv p m S) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr (norm_polyBallRescaleEquiv p m S)

/-- When `NormOneClass S` holds, `polyBallRescaleEquiv` coincides with
`TauCeti.MvPowerSeries.restrictedRescaleEquiv`. -/
theorem polyBallRescaleEquiv_eq_restrictedRescaleEquiv [NormOneClass S] :
    let u : Sˣ := Units.map (algebraMap ℚ_[p] S).toMonoidHom
      (Units.mk0 ((p : ℚ_[p]) ^ m) (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
    polyBallRescaleEquiv p m S =
      TauCeti.MvPowerSeries.restrictedRescaleEquiv (fun _ : Fin 3 ↦ u)
        (fun _ ↦ (TauCeti.isNormMulUnit_iff _).mpr ⟨u.isUnit, fun x ↦ by
          change ‖algebraMap ℚ_[p] S ((p : ℚ_[p]) ^ m) * x‖ =
            ‖algebraMap ℚ_[p] S ((p : ℚ_[p]) ^ m)‖ * ‖x‖
          rw [← Algebra.smul_def, norm_smul, norm_algebraMap']⟩)
        (fun _ ↦ by
          simp only [polyBallRadius_apply, pow_zero, inv_one, mul_one]
          change ‖algebraMap ℚ_[p] S ((p : ℚ_[p]) ^ m)‖ = ((p : ℝ) ^ m)⁻¹
          rw [norm_algebraMap', norm_pow, Padic.norm_p, inv_pow]) :=
  AlgEquiv.ext fun f ↦ Subtype.ext <| by
    rw [coe_polyBallRescaleEquiv, TauCeti.MvPowerSeries.coe_restrictedRescaleEquiv]; rfl

end Rescale

/-! #### Nilpotent upper-triangular derivation `nilpDeriv` -/

section NilpDeriv

/-- Exponent shift `(n_0, n_1, n_2) ↦ (n_0 + 1, n_1 - 1, n_2)` used in `X_1 ∂_{X_0}`. -/
noncomputable def shift01 (n : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  monomialExp (n 0 + 1) (n 1 - 1) (n 2)

private lemma shift01_sum {n : Fin 3 →₀ ℕ} (hn : n 1 ≠ 0) :
    shift01 n 0 + shift01 n 1 + shift01 n 2 = n 0 + n 1 + n 2 := by
  simp only [shift01, monomialExp_zero, monomialExp_one, monomialExp_two]; omega

private lemma shift01_injOn : Set.InjOn shift01 {n : Fin 3 →₀ ℕ | n 1 ≠ 0} := by
  intro n₁ hn₁ n₂ hn₂ h
  simp only [Set.mem_ofPred_eq] at hn₁ hn₂
  rw [shift01, shift01, monomialExp_eq_iff] at h
  rw [eq_monomialExp n₁, eq_monomialExp n₂, monomialExp_eq_iff]; omega

variable {p : ℕ} [hp : Fact p.Prime]
variable {R S : Type*} [NormedCommRing R] [TauCeti.NormedRing.IsTate R]
  [NormedCommRing S] [IsUltrametricDist S] [Algebra R S] [IsBoundedSMul R S]

/-- Coefficientwise action of `θ + X_1 ∂_{X_0}` on formal power series in 3 variables. -/
noncomputable def nilpDerivSeries (θ : S →L[R] S) (f : MvPowerSeries (Fin 3) S) :
    MvPowerSeries (Fin 3) S :=
  fun n ↦ θ (MvPowerSeries.coeff n f) +
    if n 1 = 0 then 0 else (n 0 + 1) • MvPowerSeries.coeff (shift01 n) f

/-- `nilpDerivSeries θ` preserves restrictedness on `PolyBall p m S`. -/
theorem isRestricted_nilpDerivSeries (m : ℕ) (θ : S →L[R] S)
    {f : MvPowerSeries (Fin 3) S} (hf : MvPowerSeries.IsRestricted (polyBallRadius p m) f) :
    MvPowerSeries.IsRestricted (polyBallRadius p m) (nilpDerivSeries θ f) := by
  have h1 : Tendsto (fun n : Fin 3 →₀ ℕ ↦
      ‖θ (MvPowerSeries.coeff n f)‖ * n.prod (polyBallRadius p m · ^ ·)) cofinite (𝓝 0) :=
    squeeze_zero (fun n ↦ mul_nonneg (norm_nonneg _) (MvPowerSeries.prod_pow_pos n).le)
      (fun n ↦ (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_ringOpNorm θ _)
        (MvPowerSeries.prod_pow_pos n).le).trans_eq (mul_assoc _ _ _))
      (by simpa using hf.const_mul ‖θ‖)
  have h2 : Tendsto (fun n : Fin 3 →₀ ℕ ↦
      ‖if n 1 = 0 then (0 : S) else (n 0 + 1) • MvPowerSeries.coeff (shift01 n) f‖ *
        n.prod (polyBallRadius p m · ^ ·)) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hfin : {t : Fin 3 →₀ ℕ | δ ≤ ‖MvPowerSeries.coeff t f‖ *
        t.prod (polyBallRadius p m · ^ ·)}.Finite := by
      simpa [eventually_cofinite, not_lt] using hf.eventually (gt_mem_nhds hδ)
    let bad : Set (Fin 3 →₀ ℕ) :=
      {n | ¬ dist (‖if n 1 = 0 then (0 : S) else (n 0 + 1) • MvPowerSeries.coeff (shift01 n) f‖ *
        n.prod (polyBallRadius p m · ^ ·)) 0 < δ}
    have hsub1 : bad ⊆ {n : Fin 3 →₀ ℕ | n 1 ≠ 0} := fun n hn ↦ by
      simp only [bad, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hn
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (MvPowerSeries.prod_pow_pos n).le)] at hn
      intro hn1; simp only [hn1, ↓reduceIte, norm_zero, zero_mul] at hn; linarith
    have hsub2 : shift01 '' bad ⊆ {t : Fin 3 →₀ ℕ | δ ≤ ‖MvPowerSeries.coeff t f‖ *
        t.prod (polyBallRadius p m · ^ ·)} := by
      rintro _ ⟨n, hn, rfl⟩
      have hn1 : n 1 ≠ 0 := hsub1 hn
      simp only [bad, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt, hn1, ↓reduceIte] at hn ⊢
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (MvPowerSeries.prod_pow_pos n).le)] at hn
      rw [prod_polyBallRadius, shift01_sum hn1, ← prod_polyBallRadius]
      exact hn.trans (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_nsmul_le _ _)
        (MvPowerSeries.prod_pow_pos n).le)
    exact eventually_cofinite.mpr
      ((hfin.subset hsub2).of_finite_image (shift01_injOn.mono hsub1))
  refine squeeze_zero (fun n ↦ mul_nonneg (norm_nonneg _) (MvPowerSeries.prod_pow_pos n).le)
    (fun n ↦ ?_) (by simpa only [add_zero] using h1.add h2)
  change ‖θ (MvPowerSeries.coeff n f) +
    if n 1 = 0 then 0 else (n 0 + 1) • MvPowerSeries.coeff (shift01 n) f‖ *
    n.prod (polyBallRadius p m · ^ ·) ≤ _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (MvPowerSeries.prod_pow_pos n).le

/-- Operator-norm bound on `nilpDerivSeries` in the polyball Gauss norm. -/
theorem norm_nilpDerivSeries_le (m : ℕ) (θ : S →L[R] S) (f : PolyBall p m S) :
    ‖(⟨nilpDerivSeries θ f, isRestricted_nilpDerivSeries m θ f.2⟩ : PolyBall p m S)‖ ≤
      max ‖θ‖ 1 * ‖f‖ :=
  MvPowerSeries.norm_le_iff.mpr fun n ↦ by
    change ‖θ (MvPowerSeries.coeff n (f : MvPowerSeries (Fin 3) S)) +
      if n 1 = 0 then 0 else (n 0 + 1) • MvPowerSeries.coeff (shift01 n) f‖ *
        n.prod (polyBallRadius p m · ^ ·) ≤ max ‖θ‖ 1 * ‖f‖
    have h1 : ‖θ (MvPowerSeries.coeff n (f : MvPowerSeries (Fin 3) S))‖ *
          n.prod (polyBallRadius p m · ^ ·) ≤ max ‖θ‖ 1 * ‖f‖ :=
      calc ‖θ (MvPowerSeries.coeff n (f : MvPowerSeries (Fin 3) S))‖ *
            n.prod (polyBallRadius p m · ^ ·)
        _ ≤ ‖θ‖ * (‖MvPowerSeries.coeff n (f : MvPowerSeries (Fin 3) S)‖ *
              n.prod (polyBallRadius p m · ^ ·)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.le_ringOpNorm θ
                (MvPowerSeries.coeff n (f : MvPowerSeries (Fin 3) S)))
              (MvPowerSeries.prod_pow_pos n).le
        _ ≤ max ‖θ‖ 1 * ‖f‖ :=
            mul_le_mul (le_max_left _ _) (MvPowerSeries.norm_coeff_mul_prod_le f n)
              (mul_nonneg (norm_nonneg _) (MvPowerSeries.prod_pow_pos n).le)
              (zero_le_one.trans (le_max_right _ _))
    have h2 : ‖if n 1 = 0 then (0 : S) else (n 0 + 1) • MvPowerSeries.coeff (shift01 n) f‖ *
          n.prod (polyBallRadius p m · ^ ·) ≤ max ‖θ‖ 1 * ‖f‖ := by
      split_ifs with hn1
      · simp only [norm_zero, zero_mul]
        exact mul_nonneg (zero_le_one.trans (le_max_right _ _)) (norm_nonneg f)
      · have hprod : (shift01 n).prod (polyBallRadius p m · ^ ·) =
            n.prod (polyBallRadius p m · ^ ·) := by
          rw [prod_polyBallRadius, prod_polyBallRadius, shift01_sum hn1]
        calc ‖(n 0 + 1) • MvPowerSeries.coeff (shift01 n) (f : MvPowerSeries (Fin 3) S)‖ *
              n.prod (polyBallRadius p m · ^ ·)
          _ ≤ ‖MvPowerSeries.coeff (shift01 n) (f : MvPowerSeries (Fin 3) S)‖ *
                (shift01 n).prod (polyBallRadius p m · ^ ·) := by
              rw [hprod]
              exact mul_le_mul_of_nonneg_right
                (IsUltrametricDist.norm_nsmul_le
                  (MvPowerSeries.coeff (shift01 n) (f : MvPowerSeries (Fin 3) S)) (n 0 + 1))
                (MvPowerSeries.prod_pow_pos n).le
          _ ≤ ‖f‖ := MvPowerSeries.norm_coeff_mul_prod_le f (shift01 n)
          _ ≤ max ‖θ‖ 1 * ‖f‖ := by
              simpa using mul_le_mul_of_nonneg_right (le_max_right ‖θ‖ 1) (norm_nonneg f)
    calc _ ≤ max (‖θ (MvPowerSeries.coeff n (f : MvPowerSeries (Fin 3) S))‖ *
                n.prod (polyBallRadius p m · ^ ·))
            (‖if n 1 = 0 then (0 : S) else (n 0 + 1) • MvPowerSeries.coeff (shift01 n) f‖ *
              n.prod (polyBallRadius p m · ^ ·)) := by
          rw [← max_mul_of_nonneg _ _ (MvPowerSeries.prod_pow_pos n).le]
          exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
            (MvPowerSeries.prod_pow_pos n).le
      _ ≤ max ‖θ‖ 1 * ‖f‖ := max_le h1 h2

variable (p) in
/-- The nilpotent upper-triangular derivation `∇_θ = θ + X_1 ∂_{X_0}` on `PolyBall p m S`
(`\label{def:nilp-deriv-ball}`). -/
noncomputable def nilpDeriv (m : ℕ) (θ : S →L[R] S) : PolyBall p m S →L[R] PolyBall p m S :=
  LinearMap.mkContinuous
    { toFun f := ⟨nilpDerivSeries θ f, isRestricted_nilpDerivSeries m θ f.2⟩
      map_add' f g := Subtype.ext <| by
        ext n
        change θ (MvPowerSeries.coeff n ((f + g : PolyBall p m S) : MvPowerSeries (Fin 3) S)) +
            (if n 1 = 0 then 0 else (n 0 + 1) •
              MvPowerSeries.coeff (shift01 n)
                ((f + g : PolyBall p m S) : MvPowerSeries (Fin 3) S)) =
          (θ (MvPowerSeries.coeff n f) +
            if n 1 = 0 then 0 else (n 0 + 1) • MvPowerSeries.coeff (shift01 n) f) +
          (θ (MvPowerSeries.coeff n g) +
            if n 1 = 0 then 0 else (n 0 + 1) • MvPowerSeries.coeff (shift01 n) g)
        simp only [Subring.coe_add, map_add, smul_add]; split_ifs <;> abel
      map_smul' r f := Subtype.ext <| by
        ext n
        change θ (MvPowerSeries.coeff n ((r • f : PolyBall p m S) : MvPowerSeries (Fin 3) S)) +
            (if n 1 = 0 then 0 else (n 0 + 1) •
              MvPowerSeries.coeff (shift01 n)
                ((r • f : PolyBall p m S) : MvPowerSeries (Fin 3) S)) =
          MvPowerSeries.coeff n
            ((r • (⟨nilpDerivSeries θ f, isRestricted_nilpDerivSeries m θ f.2⟩ : PolyBall p m S) :
              PolyBall p m S) : MvPowerSeries (Fin 3) S)
        simp only [TauCeti.MvPowerSeries.coe_smul_isRestrictedSubring]
        change θ (r • MvPowerSeries.coeff n (f : MvPowerSeries (Fin 3) S)) +
            (if n 1 = 0 then 0 else
              (n 0 + 1) • (r • MvPowerSeries.coeff (shift01 n) (f : MvPowerSeries (Fin 3) S))) =
          r • (θ (MvPowerSeries.coeff n (f : MvPowerSeries (Fin 3) S)) +
            if n 1 = 0 then 0 else
              (n 0 + 1) • MvPowerSeries.coeff (shift01 n) (f : MvPowerSeries (Fin 3) S))
        rw [map_smul, smul_add]; congr 1; split_ifs <;> simp [smul_comm] }
    (max ‖θ‖ 1) (norm_nilpDerivSeries_le m θ)

theorem coeff_nilpDeriv (m : ℕ) (θ : S →L[R] S) (f : PolyBall p m S) (n : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff n (nilpDeriv p m θ f : MvPowerSeries (Fin 3) S) =
      θ (MvPowerSeries.coeff n (f : MvPowerSeries (Fin 3) S)) +
        if n 1 = 0 then 0
        else (n 0 + 1) • MvPowerSeries.coeff (monomialExp (n 0 + 1) (n 1 - 1) (n 2))
          (f : MvPowerSeries (Fin 3) S) := rfl

theorem norm_nilpDeriv_le (m : ℕ) (θ : S →L[R] S) : ‖nilpDeriv p m θ‖ ≤ max ‖θ‖ 1 :=
  ContinuousLinearMap.ringOpNorm_le_bound _ (zero_le_one.trans (le_max_right _ _))
    (norm_nilpDerivSeries_le m θ)

theorem norm_nilpDeriv_le_one (m : ℕ) {θ : S →L[R] S} (hθ : ‖θ‖ ≤ 1) : ‖nilpDeriv p m θ‖ ≤ 1 :=
  (norm_nilpDeriv_le m θ).trans (max_le hθ le_rfl)

/-- Explicit action of `nilpDeriv` on monomials `s * X_0^a * X_1^b * X_2^c`. -/
theorem nilpDeriv_monomial (m : ℕ) (θ : S →L[R] S) (a b c : ℕ) (s : S) :
    nilpDeriv p m θ (polyBallMonomial p m a b c s) =
      polyBallMonomial p m a b c (θ s) +
        if a = 0 then 0 else polyBallMonomial p m (a - 1) (b + 1) c (a • s) := by
  apply Subtype.ext; ext n
  rw [coeff_nilpDeriv, Subring.coe_add, map_add, coe_polyBallMonomial, coe_polyBallMonomial,
    MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial,
    show θ (if n = monomialExp a b c then s else 0) =
      if n = monomialExp a b c then θ s else 0 by split_ifs <;> simp]
  congr 1
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte, ZeroMemClass.coe_zero, map_zero]
    split_ifs with hn1 heq
    · rfl
    · rw [monomialExp_eq_iff] at heq; omega
    · simp
  · simp only [ha, ↓reduceIte, coe_polyBallMonomial, MvPowerSeries.coeff_monomial]
    by_cases hn : n = monomialExp (a - 1) (b + 1) c
    · subst hn
      simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]
    · simp only [hn, ↓reduceIte]
      split_ifs with hn1 heq
      · rfl
      · rw [monomialExp_eq_iff] at heq
        exfalso; apply hn; rw [eq_monomialExp n, monomialExp_eq_iff]; omega
      · simp

@[simp] theorem nilpDeriv_algebraMap (m : ℕ) (θ : S →L[R] S) (s : S) :
    nilpDeriv p m θ (algebraMap S (PolyBall p m S) s) =
      algebraMap S (PolyBall p m S) (θ s) := by
  have heq (x : S) : algebraMap S (PolyBall p m S) x = polyBallMonomial p m 0 0 0 x :=
    Subtype.ext <| by
      ext n
      rw [MvPowerSeries.coe_algebraMap_isRestrictedSubring, coe_polyBallMonomial,
        MvPowerSeries.coeff_C, MvPowerSeries.coeff_monomial,
        show monomialExp 0 0 0 = 0 by simp [monomialExp]]
  simp [heq, nilpDeriv_monomial]

@[simp] theorem nilpDeriv_var_zero (m : ℕ) (θ : S →L[R] S) (hθ1 : θ 1 = 0) :
    nilpDeriv p m θ (polyBallVar p S m 0) = polyBallVar p S m 1 := by
  have h0 : polyBallVar p S m 0 = polyBallMonomial p m 1 0 0 1 :=
    Subtype.ext <| by
      ext n; rw [coe_polyBallVar, coe_polyBallMonomial, MvPowerSeries.coeff_X,
        MvPowerSeries.coeff_monomial, show monomialExp 1 0 0 = Finsupp.single 0 1 by
          simp [monomialExp]]
  have h1 : polyBallVar p S m 1 = polyBallMonomial p m 0 1 0 1 :=
    Subtype.ext <| by
      ext n; rw [coe_polyBallVar, coe_polyBallMonomial, MvPowerSeries.coeff_X,
        MvPowerSeries.coeff_monomial, show monomialExp 0 1 0 = Finsupp.single 1 1 by
          simp [monomialExp]]
  rw [h0, h1, nilpDeriv_monomial, hθ1]; simp

@[simp] theorem nilpDeriv_var_one (m : ℕ) (θ : S →L[R] S) (hθ1 : θ 1 = 0) :
    nilpDeriv p m θ (polyBallVar p S m 1) = 0 := by
  have h1 : polyBallVar p S m 1 = polyBallMonomial p m 0 1 0 1 :=
    Subtype.ext <| by
      ext n; rw [coe_polyBallVar, coe_polyBallMonomial, MvPowerSeries.coeff_X,
        MvPowerSeries.coeff_monomial, show monomialExp 0 1 0 = Finsupp.single 1 1 by
          simp [monomialExp]]
  rw [h1, nilpDeriv_monomial, hθ1]; simp

@[simp] theorem nilpDeriv_var_two (m : ℕ) (θ : S →L[R] S) (hθ1 : θ 1 = 0) :
    nilpDeriv p m θ (polyBallVar p S m 2) = 0 := by
  have h2 : polyBallVar p S m 2 = polyBallMonomial p m 0 0 1 1 :=
    Subtype.ext <| by
      ext n; rw [coe_polyBallVar, coe_polyBallMonomial, MvPowerSeries.coeff_X,
        MvPowerSeries.coeff_monomial, show monomialExp 0 0 1 = Finsupp.single 2 1 by
          simp [monomialExp]]
  rw [h2, nilpDeriv_monomial, hθ1]; simp

/-- Explicit action of `nilpDeriv` on normalized monomials. -/
theorem nilpDeriv_normMonomial [NormedAlgebra ℚ_[p] R] [NormedAlgebra ℚ_[p] S]
    [IsScalarTower ℚ_[p] R S] (m : ℕ) (θ : S →L[R] S) (a b c : ℕ) (s : S) :
    nilpDeriv p m θ (polyBallNormMonomial p m a b c s) =
      polyBallNormMonomial p m a b c (θ s) +
        if a = 0 then 0 else polyBallNormMonomial p m (a - 1) (b + 1) c (a • s) := by
  have hθ_smul (q : ℚ_[p]) (x : S) : θ (q • x) = q • θ x := by
    rw [← algebraMap_smul R q x, map_smul, algebraMap_smul]
  rw [polyBallNormMonomial_def, nilpDeriv_monomial, hθ_smul, ← polyBallNormMonomial_def]
  congr 1
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte, polyBallNormMonomial_def,
      show a - 1 + (b + 1) + c = a + b + c by omega]
    rw [smul_comm]

omit [IsUltrametricDist S] in
private lemma sum_antidiagonal_shift01 {n : Fin 3 →₀ ℕ} (hn1 : n 1 ≠ 0)
    (F : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) → S) :
    ∑ x ∈ Finset.antidiagonal n,
        (if x.1 1 = 0 then 0 else (x.1 0 + 1) • F (shift01 x.1) x.2) =
      ∑ x ∈ Finset.antidiagonal (shift01 n), x.1 0 • F x.1 x.2 := by
  classical
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := Finset.antidiagonal _)]
  refine Finset.sum_bij (fun x _ ↦ (shift01 x.1, x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
    have hx1 : x.1 1 ≠ 0 := fun h0 ↦ by simp [h0] at hx
    refine ⟨?_, by simpa [hx1, shift01] using hx.2⟩
    have h := congrArg (fun u : Fin 3 →₀ ℕ ↦ (u 0, u 1, u 2)) hx.1
    rw [eq_monomialExp (shift01 x.1 + x.2), shift01, shift01, monomialExp_eq_iff]
    simp only [Finsupp.coe_add, Pi.add_apply, Prod.mk.injEq, monomialExp_zero, monomialExp_one,
      monomialExp_two] at h ⊢; omega
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Prod.mk.injEq] at hx hy hxy
    exact Prod.ext (shift01_injOn (fun h0 ↦ by simp [h0] at hx) (fun h0 ↦ by simp [h0] at hy) hxy.1)
      hxy.2
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hy
    have hy0 : y.1 0 ≠ 0 := fun h0 ↦ by simp [h0] at hy
    let u : Fin 3 →₀ ℕ := monomialExp (y.1 0 - 1) (y.1 1 + 1) (y.1 2)
    have hsu : shift01 u = y.1 := by
      rw [eq_monomialExp y.1, shift01, monomialExp_eq_iff]; simp [u]; omega
    refine ⟨(u, y.2), ?_, Prod.ext hsu rfl⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    refine ⟨?_, by simpa [u, hsu, Nat.sub_add_cancel (Nat.pos_of_ne_zero hy0)] using hy.2⟩
    have h := congrArg (fun w : Fin 3 →₀ ℕ ↦ (w 0, w 1, w 2)) hy.1
    rw [eq_monomialExp (u + y.2), eq_monomialExp n, monomialExp_eq_iff]
    simp only [Finsupp.coe_add, Pi.add_apply, shift01, u, monomialExp_zero, monomialExp_one,
      monomialExp_two, Prod.mk.injEq] at h ⊢; omega
  · intro x hx
    simp only [Finset.mem_filter] at hx
    have hx1 : x.1 1 ≠ 0 := fun h0 ↦ by simp [h0] at hx
    simp only [hx1, ↓reduceIte, shift01, monomialExp_zero]

/-- Leibniz rule: when `θ` is a derivation on `S`, `nilpDeriv p m θ` is a derivation on
`PolyBall p m S`. -/
theorem nilpDeriv_mul (m : ℕ) {θ : S →L[R] S}
    (hθ_mul : ∀ a b : S, θ (a * b) = θ a * b + a * θ b) (f g : PolyBall p m S) :
    nilpDeriv p m θ (f * g) = nilpDeriv p m θ f * g + f * nilpDeriv p m θ g := by
  classical
  apply Subtype.ext; ext n
  rw [coeff_nilpDeriv, Subring.coe_add, map_add]
  conv_lhs => arg 1; rw [Subring.coe_mul, MvPowerSeries.coeff_mul, map_sum]
  conv_rhs =>
    rw [Subring.coe_mul, Subring.coe_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp_rw [hθ_mul, Finset.sum_add_distrib, coeff_nilpDeriv, add_mul, mul_add,
    Finset.sum_add_distrib]
  have hcomb :
      (∑ x ∈ Finset.antidiagonal n,
        (if x.1 1 = 0 then 0 else (x.1 0 + 1) • MvPowerSeries.coeff (shift01 x.1) f) *
          MvPowerSeries.coeff x.2 g) +
      (∑ x ∈ Finset.antidiagonal n,
        MvPowerSeries.coeff x.1 f *
          if x.2 1 = 0 then 0 else (x.2 0 + 1) • MvPowerSeries.coeff (shift01 x.2) g) =
      if n 1 = 0 then 0 else
        (n 0 + 1) • MvPowerSeries.coeff (shift01 n)
          ((f * g : PolyBall p m S) : MvPowerSeries (Fin 3) S) := by
    by_cases hn1 : n 1 = 0
    · simp only [hn1, ↓reduceIte]
      have h1 : ∀ x ∈ Finset.antidiagonal n, x.1 1 = 0 ∧ x.2 1 = 0 := fun x hx ↦ by
        have := congrArg (· 1) (Finset.mem_antidiagonal.mp hx)
        simp only [Finsupp.coe_add, Pi.add_apply, hn1] at this; omega
      rw [Finset.sum_eq_zero fun x hx ↦ by simp [(h1 x hx).1],
        Finset.sum_eq_zero fun x hx ↦ by simp [(h1 x hx).2], add_zero]
    · simp only [hn1, ↓reduceIte, Subring.coe_mul, MvPowerSeries.coeff_mul, Finset.smul_sum]
      have hL : ∑ x ∈ Finset.antidiagonal n,
            (if x.1 1 = 0 then 0 else (x.1 0 + 1) • MvPowerSeries.coeff (shift01 x.1) f) *
              MvPowerSeries.coeff x.2 (g : MvPowerSeries (Fin 3) S) =
          ∑ x ∈ Finset.antidiagonal (shift01 n),
            (x.1 0 • MvPowerSeries.coeff x.1 (f : MvPowerSeries (Fin 3) S)) *
              MvPowerSeries.coeff x.2 (g : MvPowerSeries (Fin 3) S) := by
        simpa [ite_mul, zero_mul, smul_mul_assoc, mul_assoc] using
          sum_antidiagonal_shift01 (S := S) hn1
            (fun u v ↦ MvPowerSeries.coeff u (f : MvPowerSeries (Fin 3) S) *
              MvPowerSeries.coeff v (g : MvPowerSeries (Fin 3) S))
      have hR : ∑ x ∈ Finset.antidiagonal n,
            MvPowerSeries.coeff x.1 (f : MvPowerSeries (Fin 3) S) *
              (if x.2 1 = 0 then 0 else (x.2 0 + 1) • MvPowerSeries.coeff (shift01 x.2) g) =
          ∑ x ∈ Finset.antidiagonal (shift01 n),
            MvPowerSeries.coeff x.1 (f : MvPowerSeries (Fin 3) S) *
              (x.2 0 • MvPowerSeries.coeff x.2 (g : MvPowerSeries (Fin 3) S)) := by
        have hswap : ∀ m : Fin 3 →₀ ℕ, ∀ F : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) → S,
            ∑ x ∈ Finset.antidiagonal m, F x = ∑ x ∈ Finset.antidiagonal m, F (x.2, x.1) :=
          fun m F ↦ Finset.sum_equiv (Equiv.prodComm _ _)
            (fun x ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun _ _ ↦ rfl)
        rw [hswap n, hswap (shift01 n)]
        simpa [mul_ite, mul_zero, mul_smul_comm, mul_assoc, mul_left_comm] using
          sum_antidiagonal_shift01 (S := S) hn1
            (fun u v ↦ MvPowerSeries.coeff v (f : MvPowerSeries (Fin 3) S) *
              MvPowerSeries.coeff u (g : MvPowerSeries (Fin 3) S))
      rw [hL, hR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have h0 : x.1 0 + x.2 0 = n 0 + 1 := by
        have := congrArg (· 0) (Finset.mem_antidiagonal.mp hx)
        simpa only [Finsupp.coe_add, Pi.add_apply, shift01, monomialExp_zero] using this
      rw [← h0, add_smul, smul_mul_assoc, mul_smul_comm]
  dsimp only [shift01] at hcomb
  rw [← hcomb]; abel

theorem polyBallRestrict_comp_nilpDeriv {m m' : ℕ} (hmm' : m ≤ m') (θ : S →L[R] S) :
    (polyBallRestrict R hmm').comp (nilpDeriv p m θ) =
      (nilpDeriv p m' θ).comp (polyBallRestrict R hmm') :=
  ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
    ext n; simp [coeff_nilpDeriv, coe_polyBallRestrict]

/-- The induced nilpotent derivation `∇_θ` on `PolyBallColimit p R S`. -/
noncomputable def nilpDerivColimit (θ : S →L[R] S) :
    Module.End R (PolyBallColimit p R S) :=
  Module.DirectLimit.lift R ℕ (fun m ↦ PolyBall p m S)
    (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap)
    (fun m ↦ (Module.DirectLimit.of R ℕ (fun m ↦ PolyBall p m S)
      (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap) m).comp (nilpDeriv p m θ).toLinearMap)
    fun m m' hmm' f ↦ by
      change Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S)
          (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap) m'
          (nilpDeriv p m' θ (polyBallRestrict R hmm' f)) =
        Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S)
          (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap) m (nilpDeriv p m θ f)
      rw [← ContinuousLinearMap.comp_apply, ← polyBallRestrict_comp_nilpDeriv hmm' θ,
        ContinuousLinearMap.comp_apply]
      exact Module.DirectLimit.of_f (G := fun k ↦ PolyBall p k S)
        (f := fun _ _ h ↦ (polyBallRestrict R h).toLinearMap) (i := m) (j := m') (hij := hmm')

@[simp] theorem nilpDerivColimit_of (θ : S →L[R] S) (m : ℕ) (f : PolyBall p m S) :
    nilpDerivColimit θ (Module.DirectLimit.of R ℕ (fun m ↦ PolyBall p m S)
        (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap) m f) =
      Module.DirectLimit.of R ℕ (fun m ↦ PolyBall p m S)
        (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap) m (nilpDeriv p m θ f) :=
  Module.DirectLimit.lift_of _ _ _

theorem polyBallRescaleEquiv_nilpDeriv [NormedAlgebra ℚ_[p] R] [NormedAlgebra ℚ_[p] S]
    [IsScalarTower ℚ_[p] R S] (m : ℕ) (θ : S →L[R] S) (f : PolyBall p m S) :
    polyBallRescaleEquiv p m S (nilpDeriv p m θ f) =
      nilpDeriv p 0 θ (polyBallRescaleEquiv p m S f) := by
  apply Subtype.ext; ext n
  rw [coe_polyBallRescaleEquiv, MvPowerSeries.coeff_rescale, coeff_nilpDeriv, coeff_nilpDeriv,
    coe_polyBallRescaleEquiv, MvPowerSeries.coeff_rescale]
  have hsmul (t : Fin 3 →₀ ℕ) (x : S) :
      (t.prod fun _ k ↦ (algebraMap ℚ_[p] S ((p : ℚ_[p]) ^ m)) ^ k) * x =
        ((p : ℚ_[p]) ^ (m * (t 0 + t 1 + t 2))) • x := by
    have hsum : ∑ i ∈ t.support, t i = t 0 + t 1 + t 2 := by
      rw [Finset.sum_subset (Finset.subset_univ t.support)
        (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_three]
    rw [Algebra.smul_def, Finsupp.prod, Finset.prod_pow_eq_pow_sum, hsum, ← map_pow, ← pow_mul]
  have hθ_smul (q : ℚ_[p]) (x : S) : θ (q • x) = q • θ x := by
    rw [← algebraMap_smul R q x, map_smul, algebraMap_smul]
  rw [mul_add, hsmul n, hsmul n, hsmul n, hθ_smul]; congr 1
  by_cases hn1 : n 1 = 0
  · simp [hn1]
  · simp only [hn1, ↓reduceIte, MvPowerSeries.coeff_rescale, hsmul]
    rw [show (monomialExp (n 0 + 1) (n 1 - 1) (n 2)) 0 +
      (monomialExp (n 0 + 1) (n 1 - 1) (n 2)) 1 +
      (monomialExp (n 0 + 1) (n 1 - 1) (n 2)) 2 = n 0 + n 1 + n 2 by simp; omega, smul_comm]

end NilpDeriv

end PolyBallDefs

/-! ### Section 2: Maximal contiguous blocks, exact Mahler formula, and norm independence -/

section MahlerFormula

/-- Decompose a list of natural numbers into contiguous ascending runs `(start, length)`. -/
def maximalBlocksList : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l =>
    match maximalBlocksList l with
    | [] => [(a, 1)]
    | (b, len) :: rest =>
      if a + 1 = b then (a, len + 1) :: rest else (a, 1) :: (b, len) :: rest

private lemma maximalBlocksList_head (a : ℕ) (l : List ℕ) :
    ∃ len rest, maximalBlocksList (a :: l) = (a, len) :: rest := by
  cases h : maximalBlocksList l with
  | nil => exact ⟨1, [], by simp [maximalBlocksList, h]⟩
  | cons hd tl =>
    rcases hd with ⟨b, len⟩
    by_cases hab : a + 1 = b
    · exact ⟨len + 1, tl, by simp [maximalBlocksList, h, hab]⟩
    · exact ⟨1, (b, len) :: tl, by simp [maximalBlocksList, h, hab]⟩

private lemma maximalBlocksList_sum_snd (l : List ℕ) :
    ((maximalBlocksList l).map Prod.snd).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [maximalBlocksList]
    cases h : maximalBlocksList l with
    | nil => simp [h] at ih; simp [ih]; omega
    | cons hd tl =>
      rcases hd with ⟨b, len⟩; rw [h] at ih
      by_cases hab : a + 1 = b <;> simp [hab] at ih ⊢ <;> omega

private lemma maximalBlocksList_length_le (l : List ℕ) :
    (maximalBlocksList l).length ≤ l.length := by
  induction l with
  | nil => simp [maximalBlocksList]
  | cons a l ih =>
    simp only [maximalBlocksList]
    cases h : maximalBlocksList l with
    | nil => simp
    | cons hd tl =>
      rcases hd with ⟨b, len⟩; rw [h] at ih
      by_cases hab : a + 1 = b <;> simp [hab] at ih ⊢ <;> omega

private lemma maximalBlocksList_gap_aux {k : ℕ} (l : List ℕ) (hl : l.Pairwise (· < ·))
    (hk : ∀ x ∈ l, x < k) :
    ∀ a l', l = a :: l' → a + l.length + (maximalBlocksList l).length ≤ k + 1 := by
  induction l with
  | nil => intro _ _ h; cases h
  | cons a l' ih =>
    intro a₀ l₀ heq; cases heq
    cases l' with
    | nil =>
      have ha : a < k := hk a List.mem_cons_self
      simp [maximalBlocksList]; omega
    | cons b t =>
      have hab : a < b := (List.pairwise_cons.mp hl).1 b List.mem_cons_self
      have hih := ih (List.pairwise_cons.mp hl).2 (fun x hx ↦ hk x (List.mem_cons_of_mem a hx))
        b t rfl
      obtain ⟨len, rest, hbt⟩ := maximalBlocksList_head b t
      rw [maximalBlocksList, hbt]; dsimp only
      by_cases h1 : a + 1 = b
      · rw [ite_eq_left h1]; rw [hbt] at hih; simp at hih ⊢; omega
      · rw [ite_eq_right h1]; rw [hbt] at hih; simp at hih ⊢; omega

/-- Maximal contiguous interval decomposition of `I : Finset ℕ` into `(start, length)` pairs in
strictly increasing order (`\label{lem:nilp-deriv-mahler}`). -/
def maximalBlocks (I : Finset ℕ) : List (ℕ × ℕ) :=
  maximalBlocksList (I.sort (· ≤ ·))

@[simp] theorem maximalBlocks_empty : maximalBlocks ∅ = [] := by
  simp [maximalBlocks, maximalBlocksList]

theorem maximalBlocks_sum_snd (I : Finset ℕ) : ((maximalBlocks I).map Prod.snd).sum = I.card := by
  rw [maximalBlocks, maximalBlocksList_sum_snd, Finset.length_sort]

theorem maximalBlocks_length_le_card (I : Finset ℕ) : (maximalBlocks I).length ≤ I.card := by
  rw [maximalBlocks, ← Finset.length_sort (· ≤ ·) (s := I)]
  exact maximalBlocksList_length_le _

/-- Every maximal block is separated from the next by at least one missing index in `range k`,
so `(maximalBlocks I).length ≤ k - I.card + 1`. -/
theorem maximalBlocks_length_le_gap {k : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.range k) :
    (maximalBlocks I).length ≤ k - I.card + 1 := by
  rw [maximalBlocks]
  have hlen : (I.sort (· ≤ ·)).length = I.card := Finset.length_sort (· ≤ ·)
  have hcard : I.card ≤ k := (Finset.card_le_card hI).trans (by simp)
  have hlt : (I.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((I.pairwise_sort (· ≤ ·)).and (I.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
  have hk : ∀ x ∈ I.sort (· ≤ ·), x < k := fun x hx ↦
    Finset.mem_range.mp (hI ((I.mem_sort (· ≤ ·)).mp hx))
  cases hs : I.sort (· ≤ ·) with
  | nil => simp [maximalBlocksList]
  | cons a l' =>
    have hgap := maximalBlocksList_gap_aux (I.sort (· ≤ ·)) hlt hk a l' hs
    rw [hs] at hgap hlen; omega

section SubsetAndBlockOps

variable {p : ℕ} [hp : Fact p.Prime]
variable {R S : Type*} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [NormedCommRing S] [Algebra R S] [IsBoundedSMul R S]

/-- Subset product operator `∏_{i ∈ I} (θ - i • id)` on `S`. -/
noncomputable def nilpSubsetOp (θ : S →L[R] S) (I : Finset ℕ) : S →L[R] S :=
  Polynomial.aeval θ (∏ i ∈ I, (Polynomial.X - Polynomial.C (i : R)))

theorem nilpSubsetOp_def (θ : S →L[R] S) (I : Finset ℕ) :
    nilpSubsetOp θ I = Polynomial.aeval θ (∏ i ∈ I, (Polynomial.X - Polynomial.C (i : R))) := rfl

@[simp] theorem nilpSubsetOp_empty (θ : S →L[R] S) :
    nilpSubsetOp θ ∅ = ContinuousLinearMap.id R S := by
  simp [nilpSubsetOp, ContinuousLinearMap.one_def]

theorem nilpSubsetOp_insert (θ : S →L[R] S) {k : ℕ} {I : Finset ℕ} (hk : k ∉ I) :
    nilpSubsetOp θ (insert k I) =
      (θ - (k : R) • ContinuousLinearMap.id R S).comp (nilpSubsetOp θ I) := by
  simp only [nilpSubsetOp, Finset.prod_insert hk, map_mul, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.mul_def]

variable (p) in
/-- Maximal-block Mahler operator `∏_{(a, len) ∈ maximalBlocks I} mahlerPoly p (θ - a • id) len`
(`\label{lem:nilp-deriv-mahler}`). -/
noncomputable def nilpBlockOp (θ : S →L[R] S) (I : Finset ℕ) : S →L[R] S :=
  ((maximalBlocks I).map fun b ↦
    ContinuousLinearMap.mahlerPoly p (θ - (b.1 : R) • ContinuousLinearMap.id R S) b.2).prod

theorem nilpBlockOp_def (θ : S →L[R] S) (I : Finset ℕ) :
    nilpBlockOp p θ I =
      ((maximalBlocks I).map fun b ↦
        ContinuousLinearMap.mahlerPoly p (θ - (b.1 : R) • ContinuousLinearMap.id R S) b.2).prod :=
  rfl

@[simp] theorem nilpBlockOp_empty (θ : S →L[R] S) :
    nilpBlockOp p θ ∅ = ContinuousLinearMap.id R S := by
  simp [nilpBlockOp, ContinuousLinearMap.one_def]

private lemma descPochhammer_comp_X_sub_C_succ (a len : ℕ) :
    (Polynomial.X - Polynomial.C (a : R)) *
        (descPochhammer R len).comp (Polynomial.X - Polynomial.C ((a + 1 : ℕ) : R)) =
      (descPochhammer R (len + 1)).comp (Polynomial.X - Polynomial.C (a : R)) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right,
      Polynomial.mul_comp, Polynomial.mul_comp, ← mul_assoc, ih]
    congr 1
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Nat.cast_add, Nat.cast_one,
      Polynomial.add_comp, Polynomial.one_comp, Polynomial.natCast_comp, map_add, map_one]; ring

private lemma prod_list_eq_prod_maximalBlocksList (l : List ℕ) :
    (l.map fun i : ℕ ↦ Polynomial.X - Polynomial.C (i : R)).prod =
      ((maximalBlocksList l).map fun b ↦
        (descPochhammer R b.2).comp (Polynomial.X - Polynomial.C (b.1 : R))).prod := by
  induction l with
  | nil => simp [maximalBlocksList]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, maximalBlocksList]
    cases h : maximalBlocksList l with
    | nil => simp
    | cons hd tl =>
      rcases hd with ⟨b, len⟩
      by_cases hab : a + 1 = b
      · subst hab
        simp only [↓reduceIte, List.map_cons, List.prod_cons, ← mul_assoc,
          descPochhammer_comp_X_sub_C_succ]
      · simp [hab]

/-- Exact block factorization:
`nilpSubsetOp θ I = (∏ b ∈ maximalBlocks I, b.2!) • nilpBlockOp p θ I`
(`\label{lem:nilp-deriv-mahler}`). -/
theorem nilpSubsetOp_eq_prod_factorial_smul_nilpBlockOp (θ : S →L[R] S) (I : Finset ℕ) :
    nilpSubsetOp θ I =
      ((maximalBlocks I).map fun b ↦ b.2.factorial).prod • nilpBlockOp p θ I := by
  have hpoly : ∏ i ∈ I, (Polynomial.X - Polynomial.C (i : R)) =
      ((maximalBlocks I).map fun b ↦
        (descPochhammer R b.2).comp (Polynomial.X - Polynomial.C (b.1 : R))).prod := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList I, Multiset.map_coe, Multiset.prod_coe,
      ← ((I.sort_perm_toList (· ≤ ·)).map fun i : ℕ ↦ Polynomial.X - Polynomial.C (i : R)).prod_eq,
      prod_list_eq_prod_maximalBlocksList, maximalBlocks]
  rw [nilpSubsetOp_def, hpoly, nilpBlockOp_def]
  have haeval_block (b : ℕ × ℕ) :
      Polynomial.aeval θ ((descPochhammer R b.2).comp (Polynomial.X - Polynomial.C (b.1 : R))) =
        b.2.factorial •
          ContinuousLinearMap.mahlerPoly p (θ - (b.1 : R) • ContinuousLinearMap.id R S) b.2 := by
    rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.factorial_smul_mahlerPoly (p := p)]
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, haeval_block]
  induction (maximalBlocks I) with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, smul_mul_assoc, mul_smul_comm, mul_smul]

end SubsetAndBlockOps

section ExactMahler

variable {p : ℕ} [hp : Fact p.Prime]
variable {R S : Type*} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [TauCeti.NormedRing.IsTate R]
  [NormedCommRing S] [IsUltrametricDist S] [Algebra R S] [IsBoundedSMul R S]

private lemma mahlerPoly_nilpDeriv_monomial_powerset (m : ℕ) (θ : S →L[R] S) (k a b c : ℕ) (s : S) :
    ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k (polyBallMonomial p m a b c s) =
      ∑ I ∈ (Finset.range k).powerset,
        polyBallMonomial p m (a - (k - I.card)) (b + (k - I.card)) c
          ((algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) * (a.descFactorial (k - I.card) : R)) •
            nilpSubsetOp θ I s) := by
  classical
  induction k with
  | zero => simp [ContinuousLinearMap.mahlerPoly_zero]
  | succ k ih =>
    have hstep : ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) (k + 1) =
        algebraMap ℚ_[p] R (((k + 1 : ℕ) : ℚ_[p])⁻¹) •
          (nilpDeriv p m θ - (k : R) • ContinuousLinearMap.id R (PolyBall p m S)).comp
            (ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k) := by
      rw [ContinuousLinearMap.mahlerPoly_succ, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.mul_def]
      congr 1
      exact ((ContinuousLinearMap.commute_mahlerPoly (p := p) (nilpDeriv p m θ) k).sub_left
        (Commute.smul_left (Commute.one_left _) _)).symm.eq
    have hfac : algebraMap ℚ_[p] R (((k + 1 : ℕ) : ℚ_[p])⁻¹) *
        algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) =
        algebraMap ℚ_[p] R (((k + 1).factorial : ℚ_[p])⁻¹) := by
      rw [← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    rw [hstep, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, ih,
      map_sum, Finset.smul_sum, Finset.range_add_one,
      Finset.powerset_insert (Finset.range k) k, Finset.sum_union]
    swap
    · rw [Finset.disjoint_left]; intro I hI hIimg
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hIimg
      exact (lt_irrefl k) (Finset.mem_range.mp ((Finset.mem_powerset.mp hI)
        (Finset.mem_insert_self k J)))
    rw [Finset.sum_image (fun I₁ hI₁ I₂ hI₂ h ↦ by
        have hk₁ : k ∉ I₁ := fun hm ↦
          (lt_irrefl k) (Finset.mem_range.mp (Finset.mem_powerset.mp hI₁ hm))
        have hk₂ : k ∉ I₂ := fun hm ↦
          (lt_irrefl k) (Finset.mem_range.mp (Finset.mem_powerset.mp hI₂ hm))
        simpa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] using congrArg (·.erase k) h),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hkI : k ∉ I := fun hm ↦ (lt_irrefl k) (Finset.mem_range.mp (Finset.mem_powerset.mp hI hm))
    have hcard : I.card ≤ k := (Finset.card_le_card (Finset.mem_powerset.mp hI)).trans (by simp)
    set r : ℕ := k - I.card
    rw [show k + 1 - (insert k I).card = r by rw [Finset.card_insert_of_notMem hkI]; omega,
      show k + 1 - I.card = r + 1 by omega]
    change algebraMap ℚ_[p] R _ • (nilpDeriv p m θ _ - (k : R) • _) = _
    rw [nilpDeriv_monomial]
    have hsub :
        polyBallMonomial p m (a - r) (b + r) c
          (θ ((algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) * (a.descFactorial r : R)) •
            nilpSubsetOp θ I s)) -
        (k : R) • polyBallMonomial p m (a - r) (b + r) c
          ((algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) * (a.descFactorial r : R)) •
            nilpSubsetOp θ I s) =
        polyBallMonomial p m (a - r) (b + r) c
          ((algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) * (a.descFactorial r : R)) •
            nilpSubsetOp θ (insert k I) s) := by
      rw [← polyBallMonomial_smul_coeff, map_smul, nilpSubsetOp_insert θ hkI]
      apply Subtype.ext; ext n
      simp only [AddSubgroupClass.coe_sub, map_sub, coe_polyBallMonomial,
        MvPowerSeries.coeff_monomial, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_comm (k : R)]
    rw [ContinuousLinearMap.coe_id, LinearMap.id_apply, add_sub_right_comm, hsub, smul_add,
      ← polyBallMonomial_smul_coeff, smul_smul, ← mul_assoc, hfac, add_comm]
    congr 1
    by_cases hlt : r < a
    · simp only [show a - r ≠ 0 by omega, ↓reduceIte, ← polyBallMonomial_smul_coeff,
        show a - r - 1 = a - (r + 1) by omega, show b + r + 1 = b + (r + 1) by omega,
        ← Nat.cast_smul_eq_nsmul R (a - r), smul_smul, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub hlt.le]
      congr 2; rw [← hfac]; ring
    · simp [show a - r = 0 by omega]

/-- **Exact Mahler polynomial formula for `nilpDeriv` in subset-product form
(`\label{lem:nilp-deriv-mahler}`)**. -/
theorem mahlerPoly_nilpDeriv_monomial (m : ℕ) (θ : S →L[R] S) (k a b c : ℕ) (s : S) :
    ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k (polyBallMonomial p m a b c s) =
      ∑ r ∈ Finset.range (min k a + 1),
        ∑ I ∈ (Finset.range k).powersetCard (k - r),
          polyBallMonomial p m (a - r) (b + r) c
            ((algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) * (a.descFactorial r : R)) •
              nilpSubsetOp θ I s) := by
  classical
  rw [mahlerPoly_nilpDeriv_monomial_powerset,
    ← Finset.sum_fiberwise_of_maps_to (g := fun I : Finset ℕ ↦ k - I.card)
      (t := Finset.range (k + 1)) (fun I _ ↦ Finset.mem_range.mpr (by omega))]
  have hpart : ∀ r ∈ Finset.range (k + 1),
      ∑ I ∈ (Finset.range k).powerset.filter (fun I ↦ k - I.card = r),
          polyBallMonomial p m (a - (k - I.card)) (b + (k - I.card)) c
            ((algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) * (a.descFactorial (k - I.card) : R)) •
              nilpSubsetOp θ I s) =
        ∑ I ∈ (Finset.range k).powersetCard (k - r),
          polyBallMonomial p m (a - r) (b + r) c
            ((algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) * (a.descFactorial r : R)) •
              nilpSubsetOp θ I s) := fun r hr ↦ by
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hfilt : (Finset.range k).powerset.filter (fun I ↦ k - I.card = r) =
        (Finset.range k).powersetCard (k - r) := by
      ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      refine ⟨fun ⟨hsub, hc⟩ ↦ ⟨hsub, ?_⟩, fun ⟨hsub, hc⟩ ↦ ⟨hsub, by omega⟩⟩
      have hle : I.card ≤ k := (Finset.card_le_card hsub).trans (by simp)
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [show k - I.card = r by have := (Finset.mem_powersetCard.mp hI).2; omega]
  rw [Finset.sum_congr rfl hpart]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot ↦ ?_).symm
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  simp only [Finset.mem_range] at hr hnot
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : a < r)]

/-- **Exact Mahler polynomial formula for `nilpDeriv` in maximal-block form
(`\label{lem:nilp-deriv-mahler}`)**. -/
theorem mahlerPoly_nilpDeriv_monomial_blocks (m : ℕ) (θ : S →L[R] S) (k a b c : ℕ) (s : S) :
    ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k (polyBallMonomial p m a b c s) =
      ∑ r ∈ Finset.range (min k a + 1),
        ∑ I ∈ (Finset.range k).powersetCard (k - r),
          polyBallMonomial p m (a - r) (b + r) c
            (algebraMap ℚ_[p] R
              ((((r.factorial * ((maximalBlocks I).map fun x ↦ x.2.factorial).prod : ℕ) : ℚ_[p]) /
                (k.factorial : ℚ_[p])) * (a.choose r : ℚ_[p])) •
              nilpBlockOp p θ I s) := by
  rw [mahlerPoly_nilpDeriv_monomial]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  congr 1
  rw [nilpSubsetOp_eq_prod_factorial_smul_nilpBlockOp (p := p), FunLike.coe_smul, Pi.smul_apply,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.descFactorial_eq_factorial_mul_choose]
  congr 1; simp only [div_eq_mul_inv, Nat.cast_mul, map_mul, map_natCast]; ring

/-- **Exact Mahler polynomial formula for `nilpDeriv` in normalized coordinates
`(X_0/p^m, X_1/p^m, X_2/p^m)` (`\label{lem:nilp-deriv-mahler}`)**. -/
theorem mahlerPoly_nilpDeriv_normMonomial_blocks [NormedAlgebra ℚ_[p] S] [IsScalarTower ℚ_[p] R S]
    (m : ℕ) (θ : S →L[R] S) (k a b c : ℕ) (s : S) :
    ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k (polyBallNormMonomial p m a b c s) =
      ∑ r ∈ Finset.range (min k a + 1),
        ∑ I ∈ (Finset.range k).powersetCard (k - r),
          polyBallNormMonomial p m (a - r) (b + r) c
            (algebraMap ℚ_[p] R
              ((((r.factorial * ((maximalBlocks I).map fun x ↦ x.2.factorial).prod : ℕ) : ℚ_[p]) /
                (k.factorial : ℚ_[p])) * (a.choose r : ℚ_[p])) •
              nilpBlockOp p θ I s) := by
  have hsmul (q : ℚ_[p]) (I : Finset ℕ) (x : S) :
      nilpBlockOp p θ I (q • x) = q • nilpBlockOp p θ I x := by
    rw [← algebraMap_smul R q x, map_smul, algebraMap_smul]
  rw [polyBallNormMonomial_def, mahlerPoly_nilpDeriv_monomial_blocks]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  have hra : r ≤ a := by have := Finset.mem_range.mp hr; omega
  rw [polyBallNormMonomial_def, show a - r + (b + r) + c = a + b + c by omega, hsmul, smul_comm]

private lemma polyBallRescaleEquiv_mahlerPoly [NormedAlgebra ℚ_[p] S] [IsScalarTower ℚ_[p] R S]
    (m : ℕ) (θ : S →L[R] S) (k : ℕ) (f : PolyBall p m S) :
    polyBallRescaleEquiv p m S (ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k f) =
      ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 θ) k (polyBallRescaleEquiv p m S f) := by
  have he_smul (r : R) (x : PolyBall p m S) :
      polyBallRescaleEquiv p m S (r • x) = r • polyBallRescaleEquiv p m S x := by
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply R S (PolyBall p m S),
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply R S (PolyBall p 0 S), ← Algebra.smul_def]
  have hpow (n : ℕ) (x : PolyBall p m S) :
      polyBallRescaleEquiv p m S ((nilpDeriv p m θ ^ n) x) =
        (nilpDeriv p 0 θ ^ n) (polyBallRescaleEquiv p m S x) := by
    induction n generalizing x with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        polyBallRescaleEquiv_nilpDeriv, ih]
  have haeval (P : Polynomial R) (x : PolyBall p m S) :
      polyBallRescaleEquiv p m S (Polynomial.aeval (nilpDeriv p m θ) P x) =
        Polynomial.aeval (nilpDeriv p 0 θ) P (polyBallRescaleEquiv p m S x) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | monomial n r =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, FunLike.coe_smul, Pi.smul_apply, he_smul, hpow]
  rw [ContinuousLinearMap.mahlerPoly_def, ContinuousLinearMap.mahlerPoly_def,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, he_smul, haeval]

/-- **Polyradius independence of operator norms (`\label{cor:nilp-deriv-norm-indep}`)**:
`‖mahlerPoly p (nilpDeriv p m θ) k‖ = ‖mahlerPoly p (nilpDeriv p 0 θ) k‖` for all `m, k : ℕ`. -/
theorem norm_mahlerPoly_nilpDeriv_eq [NormedAlgebra ℚ_[p] S] [IsScalarTower ℚ_[p] R S]
    (m : ℕ) (θ : S →L[R] S) (k : ℕ) :
    ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k‖ =
      ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 θ) k‖ := by
  let e := polyBallRescaleEquiv p m S
  apply le_antisymm
  · refine ContinuousLinearMap.ringOpNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    rw [← norm_polyBallRescaleEquiv p m S (ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k f),
      polyBallRescaleEquiv_mahlerPoly, ← norm_polyBallRescaleEquiv p m S f]
    exact ContinuousLinearMap.le_ringOpNorm _ _
  · refine ContinuousLinearMap.ringOpNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    have hnorm_symm : ‖e.symm g‖ = ‖g‖ := by
      simpa [e] using (norm_polyBallRescaleEquiv p m S (e.symm g)).symm
    rw [show ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 θ) k g =
      e (ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k (e.symm g)) by
        rw [polyBallRescaleEquiv_mahlerPoly]; simp [e],
      norm_polyBallRescaleEquiv, ← hnorm_symm]
    exact ContinuousLinearMap.le_ringOpNorm _ _

/-- **Polyradius independence of normalized-monomial Gauss norms
(`\label{cor:nilp-deriv-norm-indep}`)**: for any `m, m', k, a, b, c : ℕ` and `s : S`, the Gauss
norm of `mahlerPoly p (nilpDeriv p m θ) k (polyBallNormMonomial p m a b c s)` is independent of
`m`. -/
theorem norm_mahlerPoly_nilpDeriv_normMonomial_eq [NormedAlgebra ℚ_[p] S] [IsScalarTower ℚ_[p] R S]
    (m m' : ℕ) (θ : S →L[R] S) (k a b c : ℕ) (s : S) :
    ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k (polyBallNormMonomial p m a b c s)‖ =
      ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p m' θ) k
        (polyBallNormMonomial p m' a b c s)‖ := by
  have h0 (n : ℕ) :
      ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p n θ) k (polyBallNormMonomial p n a b c s)‖ =
        ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 θ) k
          (polyBallNormMonomial p 0 a b c s)‖ := by
    rw [← norm_polyBallRescaleEquiv p n S, polyBallRescaleEquiv_mahlerPoly]
    congr 2; apply Subtype.ext; ext t
    rw [coe_polyBallRescaleEquiv, MvPowerSeries.coeff_rescale, polyBallNormMonomial_def,
      polyBallNormMonomial_def, coe_polyBallMonomial, coe_polyBallMonomial,
      MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
    by_cases ht : t = monomialExp a b c
    · subst ht
      have hsum : ∑ i ∈ (monomialExp a b c).support, monomialExp a b c i = a + b + c := by
        rw [Finset.sum_subset (Finset.subset_univ (monomialExp a b c).support)
          (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_three]; simp
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      simp only [↓reduceIte, zero_mul, pow_zero, inv_one, one_smul]
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hsum, ← map_pow, ← pow_mul, ← Algebra.smul_def,
        smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_smul]
    · simp [ht]
  rw [h0 m, h0 m']

end ExactMahler

end MahlerFormula

end Padic
