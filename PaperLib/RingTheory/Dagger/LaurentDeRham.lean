module

public import PaperLib.RingTheory.Dagger.LaurentBridge.Hyperbola
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.RingTheory.Dagger.Omega.Basic

import PaperLib.RingTheory.Dagger.OmegaSequence.Functoriality
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Analysis.Normed.Field.NatCast

/-!
# Overconvergent Bilateral Laurent de Rham Cohomology

Formal differentiation, logarithmic differentiation, formal residue, residue-adjusted termwise
integration, and the two-term de Rham cochain complex on the overconvergent bilateral Laurent
algebra $R\langle T^{\pm 1}\rangle^\dagger$ (`AlgebraicGeometry.OverconvergentLaurent R`), together
with hyperbola-presentation descent, universally finite differential comparison on
$K\langle T^{\pm 1}\rangle^\dagger$, $2$-adic `[Nontrivial]` witnesses, and characteristic-$p$
sharpness counterexamples.

## Main declarations

* `AlgebraicGeometry.IsOverconvergentLaurentRadius.logDeriv`,
  `AlgebraicGeometry.IsOverconvergentLaurentRadius.deriv`,
  `AlgebraicGeometry.IsOverconvergentLaurent.logDeriv`,
  `AlgebraicGeometry.IsOverconvergentLaurent.deriv`,
  `AlgebraicGeometry.IsOverconvergentLaurent.primitive`
* `AlgebraicGeometry.OverconvergentLaurent.deriv`, `logDeriv`, `derivation`, `logDerivation`,
  `residue`, `logDeriv_laurentHyperbolaProj`, `deriv_laurentHyperbolaProj`
* `AlgebraicGeometry.OverconvergentLaurent.primitive`, `deriv_primitive`, `primitive_deriv`,
  `ker_deriv_eq_range_C`, `kerDerivEquiv`, `range_deriv_eq_ker_residue`, `cokerDerivEquiv`
* `AlgebraicGeometry.OverconvergentLaurent.laurentDeRhamComplex`,
  `laurentDeRhamCohomologyZeroEquiv`, `laurentDeRhamCohomologyZeroIso`,
  `laurentDeRhamCohomologyOneEquiv`, `laurentDeRhamCohomologyOneIso`,
  `isZero_laurentDeRhamCohomology_of_two_le`, `omegaEquiv`
* `AlgebraicGeometry.OverconvergentLaurent.padicTwo_varTInv_coker_ne_zero`,
  `monomial_charP_not_mem_range_deriv`, `exists_charP_complete_ultrametric_field_witness`
-/

public section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry
open PaperLib.AlgebraicGeometry

/-! ### 1. Coefficient-level overconvergence for derivatives and primitives -/

section UnbundledOverconvergence
section SeminormedRing
variable {R : Type*} [SeminormedRing R] [IsUltrametricDist R]

/-- Radius-$r$ overconvergence ($r \ge 0$) is preserved under $n \mapsto (n : R) \cdot a_n$. -/
theorem IsOverconvergentLaurentRadius.logDeriv {r : ℝ} (hr : 0 ≤ r) {a : ℤ → R}
    (ha : IsOverconvergentLaurentRadius r a) :
    IsOverconvergentLaurentRadius r (fun n : ℤ ↦ (n : R) * a n) := by
  rw [isOverconvergentLaurentRadius_iff] at ha ⊢
  refine squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) (fun n ↦ ?_)
    (by simpa using ha.const_mul ‖(1 : R)‖)
  exact ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (pow_nonneg hr _)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (IsUltrametricDist.norm_intCast_le_norm_one n) (norm_nonneg _)) (pow_nonneg hr _))).trans_eq
    (mul_assoc _ _ _)

/-- Radius-$r$ overconvergence ($r \ge 1$) is preserved under
$n \mapsto ((n + 1 : \mathbb{Z}) : R) \cdot a_{n + 1}$. -/
theorem IsOverconvergentLaurentRadius.deriv {r : ℝ} (hr : 1 ≤ r) {a : ℤ → R}
    (ha : IsOverconvergentLaurentRadius r a) :
    IsOverconvergentLaurentRadius r (fun n : ℤ ↦ ((n + 1 : ℤ) : R) * a (n + 1)) := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hshift :=
    (isOverconvergentLaurentRadius_iff.mp (IsOverconvergentLaurentRadius.logDeriv hr₀ ha)).comp
      (Equiv.addRight (1 : ℤ)).injective.tendsto_cofinite
  rw [isOverconvergentLaurentRadius_iff]
  refine squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₀ _)) (fun n ↦ ?_)
    (by simpa only [Function.comp_def, Equiv.coe_addRight, mul_zero] using hshift.const_mul r)
  have hpow : r ^ n.natAbs ≤ r * r ^ (n + 1).natAbs :=
    (pow_le_pow_right₀ hr (by omega : n.natAbs ≤ (n + 1).natAbs + 1)).trans_eq (pow_succ' r _)
  exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans_eq (by ring)

/-- Overconvergence of bilateral Laurent series is preserved under $n \mapsto (n : R) \cdot a_n$. -/
theorem IsOverconvergentLaurent.logDeriv {a : ℤ → R} (ha : IsOverconvergentLaurent a) :
    IsOverconvergentLaurent (fun n : ℤ ↦ (n : R) * a n) := by
  rw [isOverconvergentLaurent_iff] at ha ⊢
  exact let ⟨r, hr, har⟩ := ha
    ⟨r, hr, IsOverconvergentLaurentRadius.logDeriv (zero_le_one.trans hr.le) har⟩

/-- Overconvergence of bilateral Laurent series is preserved under
$n \mapsto ((n + 1 : \mathbb{Z}) : R) \cdot a_{n + 1}$. -/
theorem IsOverconvergentLaurent.deriv {a : ℤ → R} (ha : IsOverconvergentLaurent a) :
    IsOverconvergentLaurent (fun n : ℤ ↦ ((n + 1 : ℤ) : R) * a (n + 1)) := by
  rw [isOverconvergentLaurent_iff] at ha ⊢
  exact let ⟨r, hr, har⟩ := ha; ⟨r, hr, IsOverconvergentLaurentRadius.deriv hr.le har⟩

end SeminormedRing

section PrimitiveOverconvergence
private lemma norm_inv_intCast_eq_natAbs {K : Type*} [NormedField K] (m : ℤ) :
    ‖(m : K)⁻¹‖ = ‖(m.natAbs : K)⁻¹‖ := by
  rcases Int.natAbs_eq m with hm | hm
  · conv_lhs => rw [hm, Int.cast_natCast]
  · conv_lhs => rw [hm, Int.cast_neg, Int.cast_natCast, inv_neg, norm_neg]

/-- Over a normed $K$-space $R$, overconvergence is preserved under
residue-adjusted termwise integration $m \mapsto [m \ne 0]\, (m : K)^{-1} \cdot b_{m - 1}$. -/
theorem IsOverconvergentLaurent.primitive (K : Type*) {R : Type*} [NormedField K]
    [SeminormedRing R] [NormedSpace K R] {b : ℤ → R} (hb : IsOverconvergentLaurent b) :
    IsOverconvergentLaurent (fun m : ℤ ↦ if m = 0 then 0 else (m : K)⁻¹ • b (m - 1)) := by
  rw [isOverconvergentLaurent_iff] at hb ⊢
  obtain ⟨r, hr, hbr⟩ := hb; rw [isOverconvergentLaurentRadius_iff] at hbr
  obtain ⟨r₁, hr₁, hrr₁⟩ := exists_between hr
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁
  let q : ℝ := r₁ / r
  have hq₀ : 0 ≤ q := div_nonneg hr₁_pos.le hr_pos.le
  have hnatAbs : Tendsto Int.natAbs cofinite atTop := tendsto_atTop.mpr fun N ↦
    eventually_cofinite.mpr <| (Finset.Icc (-(N : ℤ)) (N : ℤ)).finite_toSet.subset fun n hn ↦ by
      simp only [Set.mem_ofPred_eq, not_le] at hn
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hinv := (NormedField.tendsto_norm_inv_natCast_mul_pow K hq₀
    ((div_lt_one hr_pos).mpr hrr₁)).comp hnatAbs
  have hb_shift := hbr.comp (Equiv.subRight (1 : ℤ)).injective.tendsto_cofinite
  refine ⟨r₁, hr₁, isOverconvergentLaurentRadius_iff.mpr <|
    squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₁_pos.le _)) (fun m ↦ ?_)
      (by simpa only [Function.comp_def, Equiv.subRight_apply, mul_zero] using
        (hinv.const_mul r).mul hb_shift)⟩
  split_ifs with hm
  · rw [norm_zero, zero_mul]; positivity
  · have hr_pow : r₁ ^ m.natAbs ≤ q ^ m.natAbs * (r * r ^ (m - 1).natAbs) := by
      rw [← div_mul_cancel₀ r₁ hr_pos.ne', mul_pow, ← pow_succ']
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr.le (by omega : m.natAbs ≤ (m - 1).natAbs + 1)) (pow_nonneg hq₀ _)
    have hsmul : ‖(m : K)⁻¹ • b (m - 1)‖ ≤ ‖(m.natAbs : K)⁻¹‖ * ‖b (m - 1)‖ :=
      (norm_smul_le _ _).trans_eq (by rw [norm_inv_intCast_eq_natAbs])
    exact (mul_le_mul hsmul hr_pow (pow_nonneg hr₁_pos.le _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
end PrimitiveOverconvergence
end UnbundledOverconvergence

/-! ### 2. Formal derivative, logarithmic derivative, formal residue, and hyperbola descent -/

namespace OverconvergentLaurent
open PaperLib.AlgebraicGeometry.OverconvergentLaurent

section DerivAndResidue
private def derivFun {S : Type*} [SeminormedRing S] [IsUltrametricDist S]
    (f : OverconvergentLaurent S) : OverconvergentLaurent S :=
  ⟨fun n ↦ ((n + 1 : ℤ) : S) * f.coeff (n + 1), IsOverconvergentLaurent.deriv f.isOverconvergent⟩

private lemma coeff_derivFun {S : Type*} [SeminormedRing S] [IsUltrametricDist S]
    (f : OverconvergentLaurent S) (n : ℤ) :
    (derivFun f).coeff n = ((n + 1 : ℤ) : S) * f.coeff (n + 1) := coeff_mk _ _ n

private def logDerivFun {S : Type*} [SeminormedRing S] [IsUltrametricDist S]
    (f : OverconvergentLaurent S) : OverconvergentLaurent S :=
  ⟨fun n ↦ (n : S) * f.coeff n, IsOverconvergentLaurent.logDeriv f.isOverconvergent⟩

private lemma coeff_logDerivFun {S : Type*} [SeminormedRing S] [IsUltrametricDist S]
    (f : OverconvergentLaurent S) (n : ℤ) :
    (logDerivFun f).coeff n = (n : S) * f.coeff n := coeff_mk _ _ n

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- Formal $R$-linear Laurent derivative
$\frac{d}{d T} : R\langle T^{\pm 1}\rangle^\dagger \to R\langle T^{\pm 1}\rangle^\dagger$
sending $\sum_{m \in \mathbb{Z}} a_m T^m \mapsto \sum_{n \in \mathbb{Z}} (n + 1) a_{n + 1} T^n$. -/
noncomputable def deriv : OverconvergentLaurent R →ₗ[R] OverconvergentLaurent R where
  toFun := derivFun
  map_add' f g := ext fun n ↦ by
    rw [coeff_derivFun, coeff_add, coeff_add, coeff_derivFun, coeff_derivFun, mul_add]
  map_smul' c f := ext fun n ↦ by
    rw [coeff_derivFun, coeff_smul, RingHom.id_apply, coeff_smul, coeff_derivFun, mul_left_comm]

/-- Explicit coefficient sequence of `OverconvergentLaurent.deriv`. -/
theorem deriv_def (f : OverconvergentLaurent R) :
    (deriv f).coeff = fun n : ℤ ↦ ((n + 1 : ℤ) : R) * f.coeff (n + 1) := (rfl)

@[simp, grind =] theorem coeff_deriv (f : OverconvergentLaurent R) (n : ℤ) :
    (deriv f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := (rfl)

/-- Shifted coefficient formula `(deriv f).coeff (n - 1) = (n : R) * f.coeff n`. -/
theorem coeff_deriv_sub_one (f : OverconvergentLaurent R) (n : ℤ) :
    (deriv f).coeff (n - 1) = (n : R) * f.coeff n := by simp

/-- Logarithmic derivative (Euler operator)
$T \frac{d}{d T} : R\langle T^{\pm 1}\rangle^\dagger \to R\langle T^{\pm 1}\rangle^\dagger$
sending $\sum_{n \in \mathbb{Z}} a_n T^n \mapsto \sum_{n \in \mathbb{Z}} n a_n T^n$. -/
noncomputable def logDeriv : OverconvergentLaurent R →ₗ[R] OverconvergentLaurent R where
  toFun := logDerivFun
  map_add' f g := ext fun n ↦ by
    rw [coeff_logDerivFun, coeff_add, coeff_add, coeff_logDerivFun, coeff_logDerivFun, mul_add]
  map_smul' c f := ext fun n ↦ by
    rw [coeff_logDerivFun, coeff_smul, RingHom.id_apply, coeff_smul, coeff_logDerivFun,
      mul_left_comm]

/-- Explicit coefficient sequence of `OverconvergentLaurent.logDeriv`. -/
theorem logDeriv_def (f : OverconvergentLaurent R) :
    (logDeriv f).coeff = fun n : ℤ ↦ (n : R) * f.coeff n := (rfl)

@[simp, grind =] theorem coeff_logDeriv (f : OverconvergentLaurent R) (n : ℤ) :
    (logDeriv f).coeff n = (n : R) * f.coeff n := (rfl)

private lemma coeff_varT_mul (f : OverconvergentLaurent R) (m : ℤ) :
    (varT R * f).coeff m = f.coeff (m - 1) := by
  rw [varT_def, coeff_mul, tsum_eq_single 1]
  · simp
  · exact fun n hn ↦ by simp [Pi.single_eq_of_ne hn]

/-- The logarithmic derivative satisfies $\vartheta_T(f) = T \cdot \frac{d f}{d T}$. -/
theorem logDeriv_eq_varT_mul_deriv (f : OverconvergentLaurent R) :
    logDeriv f = varT R * deriv f :=
  ext fun m ↦ by rw [coeff_logDeriv, coeff_varT_mul, coeff_deriv_sub_one]

/-- Inverse relation $\frac{d f}{d T} = T^{-1} \cdot \vartheta_T(f)$. -/
theorem deriv_eq_varTInv_mul_logDeriv (f : OverconvergentLaurent R) :
    deriv f = varTInv R * logDeriv f := by
  rw [logDeriv_eq_varT_mul_deriv, ← mul_assoc, varTInv_mul_varT, one_mul]

@[simp, grind =] theorem logDeriv_monomial (k : ℤ) (c : R) :
    logDeriv (monomial k c) = monomial k ((k : R) * c) := by
  ext n; rw [coeff_logDeriv, coeff_monomial, coeff_monomial]
  by_cases h : n = k <;> simp [h]

@[simp, grind =] theorem logDeriv_C (c : R) : logDeriv (C c) = 0 := by
  rw [C_def, logDeriv_monomial, Int.cast_zero, zero_mul, monomial_zero_right]

@[simp, grind =] theorem logDeriv_one : logDeriv (1 : OverconvergentLaurent R) = 0 := by
  rw [← map_one C, logDeriv_C]

@[simp, grind =] theorem logDeriv_varT : logDeriv (varT R) = varT R := by
  rw [varT_def, logDeriv_monomial, Int.cast_one, one_mul]

@[simp, grind =] theorem logDeriv_varTInv : logDeriv (varTInv R) = -varTInv R := by
  rw [varTInv_def, logDeriv_monomial, Int.cast_neg, Int.cast_one, neg_one_mul]
  ext n; simp [Pi.single_neg]

/-- Leibniz rule for `OverconvergentLaurent.logDeriv`. -/
theorem logDeriv_mul (f g : OverconvergentLaurent R) :
    logDeriv (f * g) = logDeriv f * g + f * logDeriv g := by
  ext m
  rw [coeff_logDeriv, coeff_mul, coeff_add, coeff_mul, coeff_mul,
    ← (f.isOverconvergent.summable_mul_sub g.isOverconvergent m).tsum_mul_left (m : R),
    ← ((logDeriv f).isOverconvergent.summable_mul_sub g.isOverconvergent m).tsum_add
      (f.isOverconvergent.summable_mul_sub (logDeriv g).isOverconvergent m)]
  refine tsum_congr fun n ↦ ?_
  have hm : (m : R) = (n : R) + ((m - n : ℤ) : R) := by rw [← Int.cast_add]; congr 1; omega
  rw [coeff_logDeriv, coeff_logDeriv, hm]; ring

/-- Leibniz rule for `OverconvergentLaurent.deriv`. -/
theorem deriv_mul (f g : OverconvergentLaurent R) :
    deriv (f * g) = deriv f * g + f * deriv g := by
  calc deriv (f * g)
      = varTInv R * logDeriv (f * g) := deriv_eq_varTInv_mul_logDeriv _
    _ = varTInv R * (varT R * deriv f * g + f * (varT R * deriv g)) := by
        rw [logDeriv_mul, logDeriv_eq_varT_mul_deriv f, logDeriv_eq_varT_mul_deriv g]
    _ = (varTInv R * varT R) * (deriv f * g + f * deriv g) := by ring
    _ = deriv f * g + f * deriv g := by rw [varTInv_mul_varT, one_mul]

/-- Formal derivative of a single Laurent monomial $c T^k$. -/
@[simp, grind =] theorem deriv_monomial (k : ℤ) (c : R) :
    deriv (monomial k c) = monomial (k - 1) ((k : R) * c) := by
  ext n; rw [coeff_deriv, coeff_monomial, coeff_monomial]
  by_cases h : n = k - 1
  · subst h; rw [sub_add_cancel, Pi.single_eq_same, Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun heq : n + 1 = k ↦ h (by omega))]

/-- Constants have zero formal Laurent derivative. -/
@[simp, grind =] theorem deriv_C (c : R) : deriv (C c) = 0 := by
  rw [C_def, deriv_monomial, Int.cast_zero, zero_mul, monomial_zero_right]

@[simp, grind =] theorem deriv_one : deriv (1 : OverconvergentLaurent R) = 0 := by
  rw [← map_one C, deriv_C]

/-- Formal derivative of the coordinate $T$ equals $1$. -/
@[simp, grind =] theorem deriv_varT : deriv (varT R) = 1 := by
  rw [varT_def, deriv_monomial, sub_self, Int.cast_one, one_mul, monomial_zero_eq_C, map_one]

/-- Formal derivative of the inverse coordinate $T^{-1}$ equals $-T^{-2}$. -/
@[simp, grind =] theorem deriv_varTInv : deriv (varTInv R) = -(varTInv R ^ 2) := by
  rw [deriv_eq_varTInv_mul_logDeriv, logDeriv_varTInv, mul_neg, ← sq]

variable (R) in
/-- Formal Laurent differentiation bundled as an $R$-derivation of
$R\langle T^{\pm 1}\rangle^\dagger$. -/
noncomputable def derivation :
    Derivation R (OverconvergentLaurent R) (OverconvergentLaurent R) where
  toLinearMap := deriv
  map_one_eq_zero' := deriv_one
  leibniz' f g := by simp only [smul_eq_mul]; rw [deriv_mul]; ring

@[simp] theorem derivation_toLinearMap : (derivation R).toLinearMap = deriv (R := R) := (rfl)

@[simp, grind =] theorem derivation_apply (f : OverconvergentLaurent R) :
    derivation R f = deriv f := (rfl)

variable (R) in
/-- Logarithmic Laurent differentiation bundled as an $R$-derivation of
$R\langle T^{\pm 1}\rangle^\dagger$. -/
noncomputable def logDerivation :
    Derivation R (OverconvergentLaurent R) (OverconvergentLaurent R) where
  toLinearMap := logDeriv
  map_one_eq_zero' := logDeriv_one
  leibniz' f g := by simp only [smul_eq_mul]; rw [logDeriv_mul]; ring

@[simp] theorem logDerivation_toLinearMap :
    (logDerivation R).toLinearMap = logDeriv (R := R) := (rfl)

@[simp, grind =] theorem logDerivation_apply (f : OverconvergentLaurent R) :
    logDerivation R f = logDeriv f := (rfl)

/-- Formal $R$-linear Laurent residue $\mathrm{res}_T : R\langle T^{\pm 1}\rangle^\dagger \to R$
extracting the coefficient of $T^{-1}$. -/
noncomputable def residue : OverconvergentLaurent R →ₗ[R] R where
  toFun f := f.coeff (-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional coefficient formula for `OverconvergentLaurent.residue`. -/
theorem residue_def (f : OverconvergentLaurent R) : residue f = f.coeff (-1) := (rfl)

/-- The formal residue of every formal Laurent derivative vanishes. -/
@[simp, grind =] theorem residue_deriv (f : OverconvergentLaurent R) : residue (deriv f) = 0 := by
  rw [residue_def, coeff_deriv]; simp

@[simp] theorem residue_comp_deriv : (residue (R := R)).comp (deriv (R := R)) = 0 :=
  LinearMap.ext residue_deriv

@[simp, grind =] theorem residue_monomial (k : ℤ) (c : R) :
    residue (monomial k c) = if k = -1 then c else 0 := by
  rw [residue_def, coeff_monomial]; by_cases h : k = -1 <;> simp [h]

@[simp, grind =] theorem residue_C (c : R) : residue (C c) = 0 := by
  rw [C_def, residue_monomial]; simp

@[simp, grind =] theorem residue_one : residue (1 : OverconvergentLaurent R) = 0 := by
  rw [← map_one C, residue_C]

@[simp, grind =] theorem residue_varT : residue (varT R) = 0 := by
  rw [varT_def, residue_monomial]; simp

/-- The inverse coordinate $T^{-1}$ has formal residue $1$. -/
@[simp, grind =] theorem residue_varTInv : residue (varTInv R) = 1 := by
  rw [varTInv_def, residue_monomial]; simp

@[simp, grind =] theorem residue_logDeriv (f : OverconvergentLaurent R) :
    residue (logDeriv f) = -residue f := by rw [residue_def, coeff_logDeriv, residue_def]; simp
end DerivAndResidue

section HyperbolaDescent
open TauCeti.Dagger
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

private lemma coeff_X_mul_pderiv_washnitzerFin2 (i : Fin 2)
    (h : washnitzerAlgebra (Fin 2) R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
      (((washnitzerAlgebra.X (Fin 2) R i * washnitzerAlgebra.pderiv (Fin 2) R i h :
          washnitzerAlgebra (Fin 2) R) : MvPowerSeries (Fin 2) R)) =
      (e i : R) * MvPowerSeries.coeff e (h : MvPowerSeries (Fin 2) R) := by
  simp only [Subalgebra.coe_mul, washnitzerAlgebra.coe_X, washnitzerAlgebra.coe_pderiv]
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases hi : Finsupp.single i 1 ≤ e
  · rw [ite_eq_left hi, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hi, Finsupp.coe_tsub,
      Pi.sub_apply, Finsupp.single_eq_same, Nat.cast_sub (by simpa using hi i), Nat.cast_one,
      sub_add_cancel, mul_comm]
  · rw [ite_eq_right hi]
    have hei0 : e i = 0 := by
      by_contra hne; apply hi; intro j
      by_cases hij : j = i
      · subst hij; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hij]; exact Nat.zero_le _
    rw [hei0, Nat.cast_zero, zero_mul]

variable [CompleteSpace R]

/-- Along `laurentHyperbolaProj : W_2(R) →ₐ[R] R⟨T^{±1}⟩†`, `logDeriv` corresponds to the
hyperbolic Euler derivation $X_0 \partial_0 - X_1 \partial_1$. -/
theorem logDeriv_laurentHyperbolaProj (h : washnitzerAlgebra (Fin 2) R) :
    logDeriv (laurentHyperbolaProj h) =
      laurentHyperbolaProj
        (washnitzerAlgebra.X (Fin 2) R 0 * washnitzerAlgebra.pderiv (Fin 2) R 0 h -
          washnitzerAlgebra.X (Fin 2) R 1 * washnitzerAlgebra.pderiv (Fin 2) R 1 h) := by
  have hsum : Summable (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e (h : MvPowerSeries (Fin 2) R)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_zero_iff_norm_tendsto_zero.mpr
      (MvPowerSeries.isRestricted_one_iff.mp
        (isRestricted_of_mem_washnitzerAlgebra h.2 zero_le_one le_rfl)))
  ext m
  have hsum_sub :
      Summable (fun ab : { e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m } ↦
        MvPowerSeries.coeff (ab : Fin 2 →₀ ℕ) (h : MvPowerSeries (Fin 2) R)) :=
    hsum.subtype _
  rw [coeff_logDeriv, coeff_laurentHyperbolaProj, coeff_laurentHyperbolaProj,
    ← hsum_sub.tsum_mul_left (m : R)]
  exact tsum_congr fun ⟨e, he⟩ ↦ by
    dsimp only
    rw [Subalgebra.coe_sub, map_sub, coeff_X_mul_pderiv_washnitzerFin2,
      coeff_X_mul_pderiv_washnitzerFin2, ← he, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      sub_mul]

/-- Along `laurentHyperbolaProj : W_2(R) →ₐ[R] R⟨T^{±1}⟩†`, `deriv` corresponds to
$\partial_0 - X_1^2 \partial_1$. -/
theorem deriv_laurentHyperbolaProj (h : washnitzerAlgebra (Fin 2) R) :
    deriv (laurentHyperbolaProj h) =
      laurentHyperbolaProj (washnitzerAlgebra.pderiv (Fin 2) R 0 h -
        washnitzerAlgebra.X (Fin 2) R 1 ^ 2 * washnitzerAlgebra.pderiv (Fin 2) R 1 h) := by
  rw [deriv_eq_varTInv_mul_logDeriv, logDeriv_laurentHyperbolaProj]
  simp only [map_sub, map_mul, laurentHyperbolaProj_X_zero, laurentHyperbolaProj_X_one, mul_sub,
    ← mul_assoc, varTInv_mul_varT, one_mul, sq]

/-- Compatibility of `deriv` with `washnitzerQuotientHyperbolaAlgEquiv R`. -/
theorem deriv_washnitzerQuotientHyperbolaAlgEquiv_mk (h : washnitzerAlgebra (Fin 2) R) :
    deriv (washnitzerQuotientHyperbolaAlgEquiv R (Ideal.Quotient.mk _ h)) =
      washnitzerQuotientHyperbolaAlgEquiv R (Ideal.Quotient.mk _
        (washnitzerAlgebra.pderiv (Fin 2) R 0 h -
          washnitzerAlgebra.X (Fin 2) R 1 ^ 2 * washnitzerAlgebra.pderiv (Fin 2) R 1 h)) := by
  rw [washnitzerQuotientHyperbolaAlgEquiv_mk, washnitzerQuotientHyperbolaAlgEquiv_mk,
    deriv_laurentHyperbolaProj]
end HyperbolaDescent

/-! ### 3. Kernel under torsion-freeness, termwise integration, and exactness in char `0` -/

section TorsionFreeKernel
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- A bilateral Laurent series has zero formal derivative iff $n \cdot a_n = 0$ for all $n$. -/
theorem deriv_eq_zero_iff {f : OverconvergentLaurent R} :
    deriv f = 0 ↔ ∀ n : ℤ, n • f.coeff n = 0 :=
  ⟨fun h n ↦ by
    simpa only [coeff_deriv_sub_one, zsmul_eq_mul, coeff_zero] using
      congrArg (fun g : OverconvergentLaurent R ↦ g.coeff (n - 1)) h,
   fun h ↦ ext fun n ↦ by simpa only [coeff_deriv, zsmul_eq_mul, coeff_zero] using h (n + 1)⟩

variable [HasUniqueDiv R]

/-- Over an additively torsion-free complete ultrametric normed commutative ring $R$,
$\frac{d f}{d T} = 0$ iff $f$ is a constant series $C(c)$. -/
theorem deriv_eq_zero_iff_exists_C {f : OverconvergentLaurent R} :
    deriv f = 0 ↔ ∃ c : R, C c = f := by
  rw [deriv_eq_zero_iff]
  refine ⟨fun h ↦ ⟨f.coeff 0, ext fun n ↦ ?_⟩, fun ⟨c, hc⟩ n ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn; simp
    · rw [coeff_C, Pi.single_eq_of_ne hn]
      exact (smul_eq_zero_iff_right hn |>.mp (h n)).symm
  · subst hc; by_cases hn : n = 0 <;> simp [hn]

/-- Over an additively torsion-free complete ultrametric normed commutative ring $R$,
$\ker(\mathrm{deriv}) = \mathrm{range}(C)$ (via `Algebra.linearMap R (OverconvergentLaurent R)`). -/
theorem ker_deriv_eq_range_C :
    LinearMap.ker (deriv (R := R)) =
      LinearMap.range (Algebra.linearMap R (OverconvergentLaurent R)) := by
  ext f; simp only [LinearMap.mem_ker, LinearMap.mem_range, Algebra.linearMap_apply,
    algebraMap_eq_C, deriv_eq_zero_iff_exists_C]

/-- Explicit $R$-linear equivalence $\ker(\mathrm{deriv}) \simeq_R R$ sending $f \mapsto a_0(f)$
with inverse $c \mapsto C(c)$. -/
noncomputable def kerDerivEquiv : LinearMap.ker (deriv (R := R)) ≃ₗ[R] R where
  toFun f := f.1.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨C c, LinearMap.mem_ker.mpr (deriv_C c)⟩
  left_inv f := Subtype.ext <| by
    dsimp only; obtain ⟨c, hc⟩ := deriv_eq_zero_iff_exists_C.mp (LinearMap.mem_ker.mp f.2)
    rw [← hc, coeff_C, Pi.single_eq_same]
  right_inv c := by dsimp only; rw [coeff_C, Pi.single_eq_same]

@[simp, grind =] theorem kerDerivEquiv_apply (f : LinearMap.ker (deriv (R := R))) :
    kerDerivEquiv f = f.1.coeff 0 := (rfl)

@[simp, grind =] theorem coe_kerDerivEquiv_symm_apply (c : R) :
    ((kerDerivEquiv (R := R)).symm c : OverconvergentLaurent R) = C c := (rfl)
end TorsionFreeKernel

section PrimitiveAndCokernel
private noncomputable def primitiveFun (K : Type*) {S : Type*} [NormedField K]
    [SeminormedRing S] [NormedSpace K S] (g : OverconvergentLaurent S) : OverconvergentLaurent S :=
  ⟨fun m ↦ if m = 0 then 0 else (m : K)⁻¹ • g.coeff (m - 1),
    IsOverconvergentLaurent.primitive K g.isOverconvergent⟩

private lemma coeff_primitiveFun (K : Type*) {S : Type*} [NormedField K]
    [SeminormedRing S] [NormedSpace K S] (g : OverconvergentLaurent S) (m : ℤ) :
    (primitiveFun K g).coeff m = if m = 0 then 0 else (m : K)⁻¹ • g.coeff (m - 1) :=
  coeff_mk _ _ m

section Defs
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- Residue-adjusted termwise integration
$\int_{\mathrm{Laur}} : R\langle T^{\pm 1}\rangle^\dagger \to R\langle T^{\pm 1}\rangle^\dagger$
sending $g = \sum_{n \in \mathbb{Z}} b_n T^n \mapsto \sum_{m \ne 0} (m : K)^{-1} b_{m - 1} T^m$. -/
noncomputable def primitive (K : Type*) [NormedField K] [NormedAlgebra K R] :
    OverconvergentLaurent R →ₗ[R] OverconvergentLaurent R where
  toFun := primitiveFun K
  map_add' g₁ g₂ := ext fun m ↦ by
    rw [coeff_primitiveFun, coeff_add, coeff_add, coeff_primitiveFun, coeff_primitiveFun]
    split_ifs <;> simp [smul_add]
  map_smul' r g := ext fun m ↦ by
    rw [coeff_primitiveFun, coeff_smul, RingHom.id_apply, coeff_smul, coeff_primitiveFun]
    split_ifs
    · rw [mul_zero]
    · rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
end Defs

section API
variable (K : Type*) {R : Type*} [NormedField K]
  [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra K R]

/-- Explicit coefficient sequence of `OverconvergentLaurent.primitive`. -/
theorem primitive_def (g : OverconvergentLaurent R) :
    (primitive K g).coeff = fun m : ℤ ↦ if m = 0 then 0 else (m : K)⁻¹ • g.coeff (m - 1) := (rfl)

@[grind =] theorem coeff_primitive (g : OverconvergentLaurent R) (m : ℤ) :
    (primitive K g).coeff m = if m = 0 then 0 else (m : K)⁻¹ • g.coeff (m - 1) := (rfl)

@[simp, grind =] theorem coeff_primitive_zero (g : OverconvergentLaurent R) :
    (primitive K g).coeff 0 = 0 := (rfl)

@[simp, grind =] theorem coeff_primitive_of_ne_zero (g : OverconvergentLaurent R) {m : ℤ}
    (hm : m ≠ 0) : (primitive K g).coeff m = (m : K)⁻¹ • g.coeff (m - 1) := ite_eq_right hm

/-- Differentiating `primitive K g` recovers `g` minus its residue term `residue g • varTInv R`. -/
@[simp, grind =] theorem deriv_primitive [CharZero K] (g : OverconvergentLaurent R) :
    deriv (primitive K g) = g - residue g • varTInv R := by
  ext n; rw [coeff_deriv, coeff_primitive, coeff_sub, coeff_smul, coeff_varTInv, residue_def]
  by_cases hn : n + 1 = 0
  · obtain rfl : n = -1 := by omega
    simp
  · rw [ite_eq_right hn, Pi.single_eq_of_ne (by omega : n ≠ -1), mul_zero, sub_zero,
      add_sub_cancel_right, Algebra.smul_def, ← map_intCast (algebraMap K R) (n + 1), ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), map_one, one_mul]

/-- Integrating `deriv f` recovers `f` minus its degree-$0$ constant term `C (f.coeff 0)`. -/
@[simp, grind =] theorem primitive_deriv [CharZero K] (f : OverconvergentLaurent R) :
    primitive K (deriv f) = f - C (f.coeff 0) := by
  ext m; rw [coeff_primitive, coeff_sub, coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm, Pi.single_eq_of_ne hm, sub_zero, coeff_deriv_sub_one, Algebra.smul_def,
      ← map_intCast (algebraMap K R) m, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Int.cast_ne_zero.mpr hm), map_one, one_mul]
end API

section Cokernel
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- In characteristic zero, `range(deriv) = ker(residue)`. -/
theorem range_deriv_eq_ker_residue (K : Type*) [NormedField K] [CharZero K] [NormedAlgebra K R] :
    LinearMap.range (deriv (R := R)) = LinearMap.ker (residue (R := R)) := by
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr residue_comp_deriv) fun g hg ↦ ?_
  rw [LinearMap.mem_ker] at hg
  exact ⟨primitive K g, by rw [deriv_primitive K g, hg, zero_smul, sub_zero]⟩

/-- Explicit $R$-linear cokernel equivalence
`(OverconvergentLaurent R ⧸ LinearMap.range deriv) ≃ₗ[R] R` induced by `residue`, with inverse
sending $c \in R$ to the class of $c \cdot T^{-1}$. -/
noncomputable def cokerDerivEquiv (K : Type*) [NormedField K] [CharZero K] [NormedAlgebra K R] :
    (OverconvergentLaurent R ⧸ LinearMap.range (deriv (R := R))) ≃ₗ[R] R where
  toLinearMap := Submodule.liftQ (LinearMap.range (deriv (R := R))) (residue (R := R))
    (LinearMap.range_le_ker_iff.mpr residue_comp_deriv)
  invFun c := Submodule.Quotient.mk (c • varTInv R)
  left_inv q := by
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    dsimp only
    rw [LinearMap.toFun_eq_coe, Submodule.liftQ_apply, Submodule.Quotient.eq]
    exact ⟨-primitive K g, by rw [map_neg, deriv_primitive K g, neg_sub]⟩
  right_inv c := by
    dsimp only
    rw [LinearMap.toFun_eq_coe, Submodule.liftQ_apply, LinearMap.map_smul, residue_varTInv,
      smul_eq_mul, mul_one]

@[simp, grind =] theorem cokerDerivEquiv_mk (K : Type*) [NormedField K] [CharZero K]
    [NormedAlgebra K R] (g : OverconvergentLaurent R) :
    cokerDerivEquiv K (Submodule.Quotient.mk g) = residue g := (rfl)

@[simp, grind =] theorem cokerDerivEquiv_symm_apply (K : Type*) [NormedField K] [CharZero K]
    [NormedAlgebra K R] (c : R) :
    (cokerDerivEquiv K).symm c = Submodule.Quotient.mk (c • varTInv R) := (rfl)
end Cokernel
end PrimitiveAndCokernel

/-! ### 4. Two-term bilateral Laurent de Rham cochain complex and cohomology -/

section CochainComplex
universe u

/-- Graded $R$-module terms of the bilateral Laurent de Rham complex:
$R\langle T^{\pm 1}\rangle^\dagger$ in degrees $0$ and $1$, and `PUnit` in degrees $p \ge 2$. -/
@[expose] def laurentDeRhamModule (R : Type u) [SeminormedRing R] : ℕ → Type u
  | 0 => OverconvergentLaurent R
  | 1 => OverconvergentLaurent R
  | _ + 2 => PUnit.{u + 1}

@[simp] theorem laurentDeRhamModule_zero (R : Type u) [SeminormedRing R] :
    laurentDeRhamModule R 0 = OverconvergentLaurent R := rfl

@[simp] theorem laurentDeRhamModule_one (R : Type u) [SeminormedRing R] :
    laurentDeRhamModule R 1 = OverconvergentLaurent R := rfl

@[simp] theorem laurentDeRhamModule_add_two (R : Type u) [SeminormedRing R] (n : ℕ) :
    laurentDeRhamModule R (n + 2) = PUnit.{u + 1} := rfl

section GeneralRing
variable (R : Type u) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- Additive group structure on each graded piece `laurentDeRhamModule R p`. -/
noncomputable instance instAddCommGroupLaurentDeRhamModule :
    (p : ℕ) → AddCommGroup (laurentDeRhamModule R p)
  | 0 => inferInstanceAs (AddCommGroup (OverconvergentLaurent R))
  | 1 => inferInstanceAs (AddCommGroup (OverconvergentLaurent R))
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit.{u + 1})

/-- $R$-module structure on each graded piece `laurentDeRhamModule R p`. -/
noncomputable instance instModuleLaurentDeRhamModule :
    (p : ℕ) → Module R (laurentDeRhamModule R p)
  | 0 => inferInstanceAs (Module R (OverconvergentLaurent R))
  | 1 => inferInstanceAs (Module R (OverconvergentLaurent R))
  | _ + 2 => inferInstanceAs (Module R PUnit.{u + 1})

/-- Degree-$p$ differential of the bilateral Laurent de Rham complex (`deriv` in degree $0$). -/
@[expose] noncomputable def laurentDeRhamDiff :
    (p : ℕ) → laurentDeRhamModule R p →ₗ[R] laurentDeRhamModule R (p + 1)
  | 0 => deriv (R := R)
  | 1 | _ + 2 => 0

@[simp] theorem laurentDeRhamDiff_zero : laurentDeRhamDiff R 0 = deriv (R := R) := rfl

@[simp] theorem laurentDeRhamDiff_one : laurentDeRhamDiff R 1 = 0 := rfl

@[simp] theorem laurentDeRhamDiff_add_two (n : ℕ) : laurentDeRhamDiff R (n + 2) = 0 := rfl

@[simp] theorem laurentDeRhamDiff_comp_laurentDeRhamDiff :
    (p : ℕ) → (laurentDeRhamDiff R (p + 1)).comp (laurentDeRhamDiff R p) = 0
  | 0 | 1 | _ + 2 => LinearMap.ext fun _ ↦ rfl

/-- The two-term **overconvergent bilateral Laurent de Rham cochain complex**
$R\langle T^{\pm 1}\rangle^\dagger \xrightarrow{d/dT} R\langle T^{\pm 1}\rangle^\dagger \to 0 \to
\cdots$ in `CochainComplex (ModuleCat R) ℕ`. -/
noncomputable def laurentDeRhamComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of R (laurentDeRhamModule R p))
    (fun p ↦ ModuleCat.ofHom (laurentDeRhamDiff R p))
    (fun p ↦ ModuleCat.hom_ext (laurentDeRhamDiff_comp_laurentDeRhamDiff R p))

/-- Definitional unfolding of `laurentDeRhamComplex R`. -/
theorem laurentDeRhamComplex_def :
    laurentDeRhamComplex R =
      CochainComplex.of (fun p ↦ ModuleCat.of R (laurentDeRhamModule R p))
        (fun p ↦ ModuleCat.ofHom (laurentDeRhamDiff R p))
        (fun p ↦ ModuleCat.hom_ext (laurentDeRhamDiff_comp_laurentDeRhamDiff R p)) := (rfl)

/-- Canonical identification of `(laurentDeRhamComplex R).X p` with `laurentDeRhamModule R p`. -/
noncomputable def laurentDeRhamComplexXIso (p : ℕ) :
    (laurentDeRhamComplex R).X p ≅ ModuleCat.of R (laurentDeRhamModule R p) := by
  dsimp [laurentDeRhamComplex]; exact Iso.refl _

/-- Under `laurentDeRhamComplexXIso`, `(laurentDeRhamComplex R).d p (p + 1)` is
`laurentDeRhamDiff R p`. -/
theorem laurentDeRhamComplex_d (p : ℕ) :
    (laurentDeRhamComplex R).d p (p + 1) ≫ (laurentDeRhamComplexXIso R (p + 1)).hom =
      (laurentDeRhamComplexXIso R p).hom ≫ ModuleCat.ofHom (laurentDeRhamDiff R p) := by
  dsimp +instances [laurentDeRhamComplexXIso, laurentDeRhamComplex]; simp

private noncomputable def laurentCocycles (p : ℕ) : Submodule R (laurentDeRhamModule R p) :=
  LinearMap.ker (laurentDeRhamDiff R p)

private noncomputable def laurentCoboundaries : (p : ℕ) → Submodule R (laurentDeRhamModule R p)
  | 0 => ⊥
  | p + 1 => LinearMap.range (laurentDeRhamDiff R p)

private theorem laurent_d_inv_eq_zero_iff (p : ℕ) (z : laurentDeRhamModule R p) :
    z ∈ laurentCocycles R p ↔
      (laurentDeRhamComplex R).d p (p + 1) ((laurentDeRhamComplexXIso R p).inv z) = 0 :=
  ((laurentDeRhamComplex R).moduleCat_d_inv_eq_zero_iff (laurentDeRhamDiff R)
    (laurentDeRhamComplex_d R) z).symm

private theorem laurent_mem_coboundaries_iff (p : ℕ) (z : laurentDeRhamModule R p) :
    z ∈ laurentCoboundaries R p ↔
      ∃ y : (laurentDeRhamComplex R).X ((ComplexShape.up ℕ).prev p),
        (laurentDeRhamComplex R).d ((ComplexShape.up ℕ).prev p) p y =
          (laurentDeRhamComplexXIso R p).inv z :=
  (laurentDeRhamComplex R).moduleCat_mem_iff_exists_d_eq_inv (laurentCoboundaries R)
    (laurentDeRhamDiff R) (laurentDeRhamComplex_d R) rfl (fun _ ↦ rfl) p z

private noncomputable def laurentCohomologyClass (p : ℕ) :
    laurentCocycles R p →ₗ[R] (laurentDeRhamComplex R).homology p :=
  (laurentDeRhamComplex R).moduleCatCohomologyClassOfIso (laurentDeRhamModule R)
    (laurentCocycles R) (laurentDeRhamComplexXIso R) (laurent_d_inv_eq_zero_iff R) p

private theorem laurentCohomologyClass_surjective (p : ℕ) :
    Function.Surjective (laurentCohomologyClass R p) :=
  (laurentDeRhamComplex R).moduleCatCohomologyClassOfIso_surjective (laurentDeRhamModule R)
    (laurentCocycles R) (laurentDeRhamComplexXIso R) (laurent_d_inv_eq_zero_iff R) p

private theorem laurentCohomologyClass_eq_zero_iff (p : ℕ) (z : laurentCocycles R p) :
    laurentCohomologyClass R p z = 0 ↔ z.1 ∈ laurentCoboundaries R p :=
  (laurentDeRhamComplex R).moduleCatCohomologyClassOfIso_eq_zero_iff (laurentDeRhamModule R)
    (laurentCocycles R) (laurentCoboundaries R) (laurentDeRhamComplexXIso R)
    (laurent_d_inv_eq_zero_iff R) (laurent_mem_coboundaries_iff R) p z

/-- Canonical $R$-linear equivalence between $\ker(\mathrm{deriv})$ and
`(laurentDeRhamComplex R).homology 0`. -/
noncomputable def laurentDeRhamCohomologyZeroKerEquiv :
    LinearMap.ker (deriv (R := R)) ≃ₗ[R] (laurentDeRhamComplex R).homology 0 :=
  LinearEquiv.ofBijective (laurentCohomologyClass R 0)
    ⟨(LinearMap.ker_eq_bot).mp <| eq_bot_iff.mpr fun z hz ↦ Subtype.ext <| by
        simpa [laurentCoboundaries] using
          (Submodule.mem_bot R).mp ((laurentCohomologyClass_eq_zero_iff R 0 z).mp hz),
      laurentCohomologyClass_surjective R 0⟩

/-- Canonical $R$-linear equivalence between `OverconvergentLaurent R ⧸ LinearMap.range deriv` and
`(laurentDeRhamComplex R).homology 1` over any complete ultrametric normed commutative ring $R$. -/
noncomputable def laurentDeRhamCohomologyOneCokerEquiv :
    (OverconvergentLaurent R ⧸ LinearMap.range (deriv (R := R))) ≃ₗ[R]
      (laurentDeRhamComplex R).homology 1 := by
  have htop : laurentCocycles R 1 = ⊤ := eq_top_iff.mpr fun _ _ ↦ rfl
  let π₁ : laurentDeRhamModule R 1 →ₗ[R] (laurentDeRhamComplex R).homology 1 :=
    (laurentCohomologyClass R 1).comp
      (LinearEquiv.ofTop (laurentCocycles R 1) htop).symm.toLinearMap
  have hsurj : Function.Surjective π₁ :=
    (laurentCohomologyClass_surjective R 1).comp
      (LinearEquiv.ofTop (laurentCocycles R 1) htop).symm.surjective
  have hker : LinearMap.ker π₁ = laurentCoboundaries R 1 := by
    ext g; rw [LinearMap.mem_ker]; dsimp only [π₁]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, laurentCohomologyClass_eq_zero_iff]; rfl
  exact Submodule.quotEquivOfEq (laurentCoboundaries R 1) (LinearMap.ker π₁) hker.symm ≪≫ₗ
    π₁.quotKerEquivOfSurjective hsurj

/-- Every cochain group `(laurentDeRhamComplex R).X i` vanishes for $i \ge 2$. -/
theorem isZero_laurentDeRhamComplex_X_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    Limits.IsZero ((laurentDeRhamComplex R).X i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have : Subsingleton (laurentDeRhamModule R (k + 2)) :=
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  exact (ModuleCat.isZero_of_subsingleton
    (ModuleCat.of R (laurentDeRhamModule R (k + 2)))).of_iso (laurentDeRhamComplexXIso R (k + 2))

/-- **Vanishing of higher bilateral Laurent de Rham cohomology**: `IsZero (H^i)` for $i \ge 2$. -/
theorem isZero_laurentDeRhamCohomology_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    Limits.IsZero ((laurentDeRhamComplex R).homology i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have : Subsingleton (laurentDeRhamModule R (k + 2)) :=
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  have : Subsingleton ((laurentDeRhamComplex R).homology (k + 2)) :=
    subsingleton_of_forall_eq 0 fun c ↦ by
      obtain ⟨z, rfl⟩ := laurentCohomologyClass_surjective R (k + 2) c
      rw [show z = 0 from Subtype.ext (Subsingleton.elim z.1 0), map_zero]
  exact ModuleCat.isZero_of_subsingleton _
end GeneralRing

section TorsionFreeH0
variable (R : Type u) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [HasUniqueDiv R]

/-- Over an additively torsion-free ring $R$, $H^0(C^\bullet_{\mathrm{Laur}}(R)) \simeq_R R$. -/
@[expose] noncomputable def laurentDeRhamCohomologyZeroEquiv :
    (laurentDeRhamComplex R).homology 0 ≃ₗ[R] R :=
  (laurentDeRhamCohomologyZeroKerEquiv R).symm.trans (kerDerivEquiv (R := R))

theorem laurentDeRhamCohomologyZeroEquiv_def :
    laurentDeRhamCohomologyZeroEquiv R =
      (laurentDeRhamCohomologyZeroKerEquiv R).symm.trans (kerDerivEquiv (R := R)) := rfl

@[simp] theorem laurentDeRhamCohomologyZeroEquiv_symm_apply (c : R) :
    (laurentDeRhamCohomologyZeroEquiv R).symm c =
      laurentDeRhamCohomologyZeroKerEquiv R ((kerDerivEquiv (R := R)).symm c) := rfl

/-- Categorical `ModuleCat R` isomorphism `(laurentDeRhamComplex R).homology 0 ≅ R`. -/
@[expose] noncomputable def laurentDeRhamCohomologyZeroIso :
    (laurentDeRhamComplex R).homology 0 ≅ ModuleCat.of R R :=
  (laurentDeRhamCohomologyZeroEquiv R).toModuleIso

theorem laurentDeRhamCohomologyZeroIso_def :
    laurentDeRhamCohomologyZeroIso R = (laurentDeRhamCohomologyZeroEquiv R).toModuleIso := rfl

@[simp] theorem laurentDeRhamCohomologyZeroIso_hom_apply
    (x : (laurentDeRhamComplex R).homology 0) :
    (laurentDeRhamCohomologyZeroIso R).hom x = laurentDeRhamCohomologyZeroEquiv R x := rfl

@[simp] theorem laurentDeRhamCohomologyZeroIso_inv_apply (c : R) :
    (laurentDeRhamCohomologyZeroIso R).inv c =
      (laurentDeRhamCohomologyZeroEquiv R).symm c := rfl
end TorsionFreeH0

section CharZeroCohomology
/-- Over a normed $K$-algebra $R$ in characteristic zero,
$H^0(C^\bullet_{\mathrm{Laur}}(R)) \cong R$ in `ModuleCat R`. -/
noncomputable def laurentDeRhamCohomologyZeroIsoOfNormedAlgebra (K : Type*) (R : Type u)
    [NormedField K] [CharZero K] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
    [NormedAlgebra K R] :
    (laurentDeRhamComplex R).homology 0 ≅ ModuleCat.of R R := by
  have : HasUniqueDiv R := .of_isTorsionFree K R
  exact laurentDeRhamCohomologyZeroIso R

/-- Over a normed $K$-algebra $R$ in characteristic zero,
$H^1(C^\bullet_{\mathrm{Laur}}(R)) \simeq_R R$ via the formal residue. -/
@[expose] noncomputable def laurentDeRhamCohomologyOneEquiv (K : Type*) (R : Type u) [NormedField K]
    [CharZero K] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra K R] :
    (laurentDeRhamComplex R).homology 1 ≃ₗ[R] R :=
  (laurentDeRhamCohomologyOneCokerEquiv R).symm.trans (cokerDerivEquiv K (R := R))

theorem laurentDeRhamCohomologyOneEquiv_def (K : Type*) (R : Type u) [NormedField K]
    [CharZero K] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra K R] :
    laurentDeRhamCohomologyOneEquiv K R =
      (laurentDeRhamCohomologyOneCokerEquiv R).symm.trans (cokerDerivEquiv K (R := R)) := rfl

@[simp] theorem laurentDeRhamCohomologyOneEquiv_symm_apply (K : Type*) (R : Type u) [NormedField K]
    [CharZero K] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra K R]
    (c : R) :
    (laurentDeRhamCohomologyOneEquiv K R).symm c =
      laurentDeRhamCohomologyOneCokerEquiv R (Submodule.Quotient.mk (c • varTInv R)) := by
  rw [laurentDeRhamCohomologyOneEquiv_def, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    cokerDerivEquiv_symm_apply, LinearEquiv.symm_symm]

/-- Over a normed $K$-algebra $R$ in characteristic zero,
`(laurentDeRhamComplex R).homology 1 ≅ ModuleCat.of R R` in `ModuleCat R`. -/
@[expose] noncomputable def laurentDeRhamCohomologyOneIso (K : Type*) (R : Type u) [NormedField K]
    [CharZero K] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra K R] :
    (laurentDeRhamComplex R).homology 1 ≅ ModuleCat.of R R :=
  (laurentDeRhamCohomologyOneEquiv K R).toModuleIso

theorem laurentDeRhamCohomologyOneIso_def (K : Type*) (R : Type u) [NormedField K]
    [CharZero K] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra K R] :
    laurentDeRhamCohomologyOneIso K R = (laurentDeRhamCohomologyOneEquiv K R).toModuleIso := rfl

@[simp] theorem laurentDeRhamCohomologyOneIso_hom_apply (K : Type*) (R : Type u) [NormedField K]
    [CharZero K] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra K R]
    (x : (laurentDeRhamComplex R).homology 1) :
    (laurentDeRhamCohomologyOneIso K R).hom x = laurentDeRhamCohomologyOneEquiv K R x := rfl

@[simp] theorem laurentDeRhamCohomologyOneIso_inv_apply (K : Type*) (R : Type u) [NormedField K]
    [CharZero K] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra K R]
    (c : R) :
    (laurentDeRhamCohomologyOneIso K R).inv c =
      (laurentDeRhamCohomologyOneEquiv K R).symm c := rfl
end CharZeroCohomology
end CochainComplex

/-! ### 5. Universally finite differential module `Omega K (OverconvergentLaurent K)` -/

section FiniteDifferentials
open TauCeti.Dagger
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

private lemma d_varTInv_eq :
    Omega.d K (OverconvergentLaurent K) (varTInv K) =
      -(varTInv K ^ 2) • Omega.d K (OverconvergentLaurent K) (varT K) := by
  let dL := Omega.d K (OverconvergentLaurent K)
  have h1 : dL (varT K * varTInv K) = 0 := by rw [varT_mul_varTInv]; exact dL.map_one_eq_zero
  rw [dL.leibniz] at h1
  have h2 := congrArg (fun ω ↦ varTInv K • ω) h1
  rw [smul_add, smul_smul, smul_smul, varTInv_mul_varT, one_smul, ← sq, smul_zero] at h2
  exact (eq_neg_of_add_eq_zero_left h2).trans (neg_smul _ _).symm

/-- Over a complete ultrametric normed field $K$, the universal derivation into
$\Omega^1_{K\langle T^{\pm 1}\rangle^\dagger / K}$ satisfies $d f = \frac{d f}{d T} \cdot d T$. -/
theorem d_eq_deriv_smul_d_varT (f : OverconvergentLaurent K) :
    Omega.d K (OverconvergentLaurent K) f =
      deriv f • Omega.d K (OverconvergentLaurent K) (varT K) := by
  obtain ⟨h, rfl⟩ := laurentHyperbolaProj_surjective (R := K) f
  let π := laurentHyperbolaProj (R := K)
  rw [← Omega.mapSemilinear_d π h, Omega.d_eq_sum h, Fin.sum_univ_two, map_add,
    Omega.mapSemilinear_smul, Omega.mapSemilinear_smul, Omega.mapSemilinear_d,
    Omega.mapSemilinear_d, laurentHyperbolaProj_X_zero, laurentHyperbolaProj_X_one, d_varTInv_eq K,
    smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg, ← sub_smul, deriv_laurentHyperbolaProj]
  congr 1
  simp only [π, map_sub, map_mul, map_pow, laurentHyperbolaProj_X_one, mul_comm]

/-- Over a complete ultrametric normed field $K$, $\Omega^1_{K\langle T^{\pm 1}\rangle^\dagger / K}$
is canonically isomorphic as a $K\langle T^{\pm 1}\rangle^\dagger$-module to
$K\langle T^{\pm 1}\rangle^\dagger$ via $df \mapsto df / dT$ and $g \mapsto g \cdot dT$. -/
noncomputable def omegaEquiv :
    Omega K (OverconvergentLaurent K) ≃ₗ[OverconvergentLaurent K] OverconvergentLaurent K :=
  let u : Omega K (OverconvergentLaurent K) →ₗ[OverconvergentLaurent K] OverconvergentLaurent K :=
    Omega.lift (derivation K)
  let v : OverconvergentLaurent K →ₗ[OverconvergentLaurent K] Omega K (OverconvergentLaurent K) :=
    LinearMap.smulRight LinearMap.id (Omega.d K (OverconvergentLaurent K) (varT K))
  LinearEquiv.ofLinearMap u v
    (LinearMap.ext fun g ↦ by
      simp only [u, v, LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
        LinearMap.map_smul, Omega.lift_d, derivation_apply, deriv_varT, smul_eq_mul, mul_one])
    (Omega.hom_ext fun f ↦ by
      simp only [u, v, LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
        Omega.lift_d, derivation_apply]
      exact (d_eq_deriv_smul_d_varT K f).symm)

@[simp, grind =] theorem omegaEquiv_d (f : OverconvergentLaurent K) :
    omegaEquiv K (Omega.d K (OverconvergentLaurent K) f) = deriv f := Omega.lift_d (derivation K) f

@[simp, grind =] theorem omegaEquiv_symm_apply (g : OverconvergentLaurent K) :
    (omegaEquiv K).symm g = g • Omega.d K (OverconvergentLaurent K) (varT K) := (rfl)
end FiniteDifferentials

/-! ### 6. Concrete $2$-adic `[Nontrivial]` witnesses and characteristic-$p$ sharpness -/

section WitnessesAndSharpness

/-- Over any nontrivial complete ultrametric normed commutative ring $R$, $T^{-1}$ does not lie in
`LinearMap.range deriv`. -/
theorem varTInv_not_mem_range_deriv {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [CompleteSpace R] [Nontrivial R] : varTInv R ∉ LinearMap.range (deriv (R := R)) := by
  rintro ⟨f, hf⟩
  have hres := congrArg (residue (R := R)) hf
  rw [residue_deriv, residue_varTInv] at hres
  exact zero_ne_one hres

/-- Concrete `[Nontrivial]` witness on $\mathbb{Q}_2$: $\ker(\mathrm{deriv})$ is nontrivial. -/
scoped instance instNontrivialKerDerivPadicTwo : Nontrivial (LinearMap.ker (deriv (R := ℚ_[2]))) :=
  (kerDerivEquiv (R := ℚ_[2])).toEquiv.nontrivial

/-- Concrete `[Nontrivial]` witness on $\mathbb{Q}_2$: $\mathrm{coker}(\mathrm{deriv})$ is
nontrivial. -/
scoped instance instNontrivialCokerDerivPadicTwo :
    Nontrivial (OverconvergentLaurent ℚ_[2] ⧸ LinearMap.range (deriv (R := ℚ_[2]))) :=
  (cokerDerivEquiv ℚ_[2] (R := ℚ_[2])).toEquiv.nontrivial

/-- Concrete `[Nontrivial]` witness for $H^0$ of `laurentDeRhamComplex ℚ_[2]`. -/
scoped instance instNontrivialLaurentDeRhamCohomologyZeroPadicTwo :
    Nontrivial ((laurentDeRhamComplex ℚ_[2]).homology 0) :=
  (laurentDeRhamCohomologyZeroEquiv ℚ_[2]).toEquiv.nontrivial

/-- Concrete `[Nontrivial]` witness for $H^1$ of `laurentDeRhamComplex ℚ_[2]`. -/
scoped instance instNontrivialLaurentDeRhamCohomologyOnePadicTwo :
    Nontrivial ((laurentDeRhamComplex ℚ_[2]).homology 1) :=
  (laurentDeRhamCohomologyOneEquiv ℚ_[2] ℚ_[2]).toEquiv.nontrivial

/-- Over $\mathbb{Q}_2$, $T^{-1}$ represents a nonzero cohomology class in
`OverconvergentLaurent ℚ_[2] ⧸ LinearMap.range deriv` with formal residue $1$. -/
theorem padicTwo_varTInv_coker_ne_zero :
    (Submodule.Quotient.mk (varTInv ℚ_[2]) :
        OverconvergentLaurent ℚ_[2] ⧸ LinearMap.range (deriv (R := ℚ_[2]))) ≠ 0 ∧
      residue (varTInv ℚ_[2]) = 1 :=
  ⟨by rw [Ne, Submodule.Quotient.mk_eq_zero]; exact varTInv_not_mem_range_deriv, residue_varTInv⟩

section CharP
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- For every prime $p$, the monomial $T^{p - 1}$ has zero formal residue. -/
@[grind =] theorem residue_monomial_charP (p : ℕ) [Fact p.Prime] :
    residue (monomial (p - 1 : ℤ) (1 : R)) = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [residue_monomial, ite_eq_right (by omega : (p - 1 : ℤ) ≠ -1)]

/-- **Characteristic-$p$ sharpness for $H^1$**: over any complete ultrametric normed commutative
ring $R$ of prime characteristic $p$, $T^{p - 1}$ has `residue = 0` yet does not lie in
`LinearMap.range deriv`. -/
theorem monomial_charP_not_mem_range_deriv (p : ℕ) [Fact p.Prime] [CharP R p] :
    monomial (p - 1 : ℤ) (1 : R) ∉ LinearMap.range (deriv (R := R)) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  rintro ⟨f, hf⟩
  have hcoeff := congrArg (fun g : OverconvergentLaurent R ↦ g.coeff (p - 1 : ℤ)) hf
  rw [coeff_deriv, sub_add_cancel, Int.cast_natCast, CharP.cast_eq_zero R p, zero_mul,
    coeff_monomial, Pi.single_eq_same] at hcoeff
  exact zero_ne_one hcoeff

/-- In prime characteristic $p$, `LinearMap.range deriv ≠ LinearMap.ker residue`. -/
theorem range_deriv_ne_ker_residue_of_charP (p : ℕ) [Fact p.Prime] [CharP R p] :
    LinearMap.range (deriv (R := R)) ≠ LinearMap.ker (residue (R := R)) :=
  fun heq ↦ monomial_charP_not_mem_range_deriv p
    (heq ▸ LinearMap.mem_ker.mpr (residue_monomial_charP p))

/-- In characteristic $p$, $\frac{d}{d T}(T^p) = 0$. -/
@[grind =] theorem deriv_monomial_natCast_charP (p : ℕ) [CharP R p] :
    deriv (monomial (p : ℤ) (1 : R)) = 0 := by
  rw [deriv_monomial, Int.cast_natCast, CharP.cast_eq_zero R p, zero_mul, monomial_zero_right]

/-- **Characteristic-$p$ sharpness for $H^0$**: in prime characteristic $p$, $T^p \in \ker(d/dT)$
does not lie in the constant subring `LinearMap.range (Algebra.linearMap R _)`. -/
theorem monomial_natCast_charP_not_mem_range_C (p : ℕ) [Fact p.Prime] [CharP R p] :
    monomial (p : ℤ) (1 : R) ∉ LinearMap.range (Algebra.linearMap R (OverconvergentLaurent R)) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rintro ⟨c, hc⟩
  have hcoeff := congrArg (fun g : OverconvergentLaurent R ↦ g.coeff (p : ℤ)) hc
  rw [Algebra.linearMap_apply, algebraMap_eq_C, coeff_C, Pi.single_eq_of_ne hp, coeff_monomial,
    Pi.single_eq_same] at hcoeff
  exact zero_ne_one hcoeff
end CharP

/-- Concrete characteristic-$p$ non-vacuity witness (`ZMod p` with `AbsoluteValue.trivial`): there
exists a complete ultrametric normed commutative ring $R$ of prime characteristic $p$ whose
bilateral Laurent algebra satisfies `residue (T^{p-1}) = 0` and `T^{p-1} ∉ range deriv`. -/
theorem exists_charP_complete_ultrametric_field_witness (p : ℕ) [Fact p.Prime] :
    ∃ (R : Type) (ncr : NormedCommRing R) (hu : @IsUltrametricDist R ncr.toDist)
      (hc : @CompleteSpace R ncr.toUniformSpace) (_ : @CharP R ncr.toAddMonoidWithOne p),
      @residue R ncr hu hc (@monomial R ncr.toSeminormedRing (p - 1 : ℤ) 1) = 0 ∧
        @monomial R ncr.toSeminormedRing (p - 1 : ℤ) 1 ∉
          LinearMap.range (@deriv R ncr hu hc) := by
  let nf : NormedField (ZMod p) := (AbsoluteValue.trivial : AbsoluteValue (ZMod p) ℝ).toNormedField
  let _ : NormedField (ZMod p) := nf
  have hu : IsUltrametricDist (ZMod p) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ by
      by_cases h : (n : ZMod p) = 0
      · simp [h]
      · have hn : ‖(n : ZMod p)‖ = 1 := AbsoluteValue.trivial_apply h
        rw [hn]
  have : DiscreteTopology (ZMod p) :=
    discreteTopology_iff_forall_isOpen.mpr fun s ↦
      Metric.isOpen_iff.mpr fun x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
        have hd : ‖y - x‖ < 1 / 2 := by simpa [dist_eq_norm] using hy
        by_cases hsub : y - x = 0
        · rwa [sub_eq_zero.mp hsub]
        · have hn : ‖y - x‖ = 1 := AbsoluteValue.trivial_apply hsub
          linarith⟩
  exact ⟨ZMod p, nf.toNormedCommRing, hu, inferInstance, inferInstance,
    residue_monomial_charP p, monomial_charP_not_mem_range_deriv p⟩

end WitnessesAndSharpness
end OverconvergentLaurent
end AlgebraicGeometry
