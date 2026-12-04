module

public import PaperLib.AlgebraicTopology.CharacteristicClass.BottIntegrality
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series

import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Away-from-6 Modular Invariant Algebra and $\mathrm{KO}((q))$ Parity Obstruction

This module develops the away-from-$6$ modular forms ring $\mathbb{Z}[1/6][c_4, c_6]$, the
integral modular forms subring $\mathbb{Z}[c_4, c_6, \Delta]$, its discriminant localization
$\mathbb{Z}[1/6][c_4, c_6, \Delta^{-1}]$, specialization to universal and arbitrary Weierstrass
elliptic curves, formal Eisenstein and discriminant $q$-expansions in $\mathbb{Z}[1/6]((q))$, and
the Bott spinor-index parity obstruction at weight $6$ in $\mathrm{KO}_{12}((q))$.

## Main definitions

- `PaperLib.AlgebraicTopology.ChromaticHomotopy.ZInvertSix`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.AwaySixModularRing`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.IntegralModularFormsRing`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.AwaySixPeriodicTMFRing`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.AwaySixEllipticRing`: away-from-$6$ modular algebra
  $\mathbb{Z}[1/6][c_4, c_6]$, integral subring $\mathbb{Z}[c_4, c_6, \Delta]$, periodic
  discriminant localization, and universal elliptic ring with $6$ inverted.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.universalAwaySixCurveEval`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.weierstrassModularEval`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.eisensteinE4Series`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.eisensteinE6Series`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.discriminantQSeries`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.modularQExpansion`: Weierstrass curve
  specializations and formal $q$-expansions.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.KOGroupLaurent`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.koLaurentComplexification`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.laurentIntToInvertSix`: $\mathrm{KO}_*((q))$
  Tate-cusp groups and complexification $\mathrm{KO}_{4m}((q)) \to \mathbb{Z}((q))$.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.lemniscateCurveInvSix`: CM $j = 1728$ lemniscate
  elliptic curve $y^2 = x^3 - x$ over $\mathbb{Z}[1/6]$.

## Main results

- `PaperLib.AlgebraicTopology.ChromaticHomotopy.zInvertSixToRat_injective`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.intCast_zInvertSix_injective`: injectivity of
  $\mathbb{Z}[1/6] \hookrightarrow \mathbb{Q}$ and $\mathbb{Z} \hookrightarrow \mathbb{Z}[1/6]$.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.modular_c4_cube_discriminant_linearIndep`: linear
  independence of $c_4^3$ and $\Delta$ in weight $12$ (topological degree $24$).
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.weightedHomogeneous_four_eq_zero`: vanishing in
  topological degree $4$ ($\mathrm{MF}_2(\mathbb{Z}[1/6]) = 0$).
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.isElliptic_iff_isUnit_c4_cube_sub_c6_sq`: over any
  $\mathbb{Z}[1/6]$-algebra, $W$ is elliptic iff $W.c_4^3 - W.c_6^2$ is a unit.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.universalAwaySixCurveEval_discriminantGen`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.universalAwaySixCurveEval_injective`: universal
  specialization maps $\Delta$ to the universal Weierstrass discriminant and is injective.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.eisensteinE4Series_cube_sub_eisensteinE6Series_sq`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.modularQExpansion_discriminantGen`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.modularQExpansion_injective`: integral Ramanujan
  identity $E_4(q)^3 - E_6(q)^2 = 1728 \Delta(q)$, compatibility with $q$-expansion, and
  injectivity of the formal $q$-expansion homomorphism.
- `modularQExpansion_coeff_mem_range_intCast_of_mem_integral`,
  `not_inv_two_smul_c6Gen_mem_integralModularFormsRing` (in
  `PaperLib.AlgebraicTopology.ChromaticHomotopy`): elements of $\mathbb{Z}[c_4, c_6, \Delta]$ have
  integer $q$-expansion coefficients, so $\frac{1}{2} c_6 \notin \mathbb{Z}[c_4, c_6, \Delta]$ and
  the integral subring is proper.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.not_exists_koPowerSeries_complexify_eq_E6`: Bott
  spinor index `2` in degree `12` obstructs $E_6(q)$ from lifting to $\mathrm{KO}_{12}((q))$, while
  $2 E_6(q)$ lifts.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.lemniscateCurveInvSix_Δ`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.isElliptic_lemniscateCurveInvSix`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.discriminantGen_ne_zero`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.nontrivial_awaySixPeriodicTMFRing`: smooth
  lemniscate curve witnesses under standard Lean axioms.

## References

- P. Deligne, *Courbes elliptiques: formulaire d'après J. Tate*, in *Modular Functions of One
  Variable IV*, Lecture Notes in Math. 476, Springer, 1975, pp. 53–73.
- T. Bauer, *Computation of the homotopy of the spectrum tmf*, Geom. Topol. Monogr. 13 (2008),
  11–40.
- C. L. Douglas, J. Francis, A. G. Henriques, and M. A. Hill (eds.), *Topological Modular Forms*,
  AMS Math. Surveys Monogr. 201, 2014.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.ChromaticHomotopy

/-! ### 1. Away-from-$6$ Ring $\mathbb{Z}[1/6]$ and Modular Invariant Algebra -/

/-- Subring $\mathbb{Z}[1/6] = \mathrm{Localization.Away}\,(6 : \mathbb{Z})$ obtained by inverting
the primes $2$ and $3$ in $\mathbb{Z}$. -/
abbrev ZInvertSix : Type :=
  Localization.Away (6 : ℤ)

/-- Invertibility of $6$ in $\mathbb{Z}[1/6]$. -/
theorem isUnit_six_zInvertSix : IsUnit (6 : ZInvertSix) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (6 : ℤ) (S := ZInvertSix)

/-- Invertibility of $2$ in $\mathbb{Z}[1/6]$. -/
theorem isUnit_two_zInvertSix : IsUnit (2 : ZInvertSix) := by
  obtain ⟨u, hu⟩ := isUnit_six_zInvertSix
  refine IsUnit.of_mul_eq_one (3 * ↑u⁻¹) ?_
  calc
    (2 : ZInvertSix) * (3 * ↑u⁻¹) = (6 : ZInvertSix) * ↑u⁻¹ := by ring
    _ = ↑u * ↑u⁻¹ := by rw [hu]
    _ = 1 := Units.mul_inv u

/-- Invertibility of $3$ in $\mathbb{Z}[1/6]$. -/
theorem isUnit_three_zInvertSix : IsUnit (3 : ZInvertSix) := by
  obtain ⟨u, hu⟩ := isUnit_six_zInvertSix
  refine IsUnit.of_mul_eq_one (2 * ↑u⁻¹) ?_
  calc
    (3 : ZInvertSix) * (2 * ↑u⁻¹) = (6 : ZInvertSix) * ↑u⁻¹ := by ring
    _ = ↑u * ↑u⁻¹ := by rw [hu]
    _ = 1 := Units.mul_inv u

/-- Invertibility of the Weierstrass discriminant factor $1728 = 2^6 \cdot 3^3$ in
$\mathbb{Z}[1/6]$. -/
theorem isUnit_1728_zInvertSix : IsUnit (1728 : ZInvertSix) := by
  have h1728 : (1728 : ZInvertSix) = (2 : ZInvertSix) ^ 6 * (3 : ZInvertSix) ^ 3 := by norm_num
  rw [h1728]
  exact (isUnit_two_zInvertSix.pow 6).mul (isUnit_three_zInvertSix.pow 3)

/-- Explicit multiplicative inverse $1728^{-1} \in \mathbb{Z}[1/6]$. -/
def inv1728ZInvertSix : ZInvertSix :=
  ↑(isUnit_1728_zInvertSix.unit⁻¹)

@[simp, grind =]
theorem mul_inv1728ZInvertSix : (1728 : ZInvertSix) * inv1728ZInvertSix = 1 := by
  exact IsUnit.mul_val_inv isUnit_1728_zInvertSix

@[simp, grind =]
theorem inv1728ZInvertSix_mul : inv1728ZInvertSix * (1728 : ZInvertSix) = 1 := by
  exact IsUnit.val_inv_mul isUnit_1728_zInvertSix

/-- Every commutative $\mathbb{Z}[1/6]$-algebra has $1728$ invertible. -/
theorem isUnit_1728_of_algebra_zInvertSix (R : Type*) [CommRing R] [Algebra ZInvertSix R] :
    IsUnit (1728 : R) := by
  simpa [map_ofNat] using isUnit_1728_zInvertSix.map (algebraMap ZInvertSix R)

/-- Canonical ring embedding $\mathbb{Z}[1/6] \hookrightarrow \mathbb{Q}$. -/
def zInvertSixToRat : ZInvertSix →+* ℚ :=
  IsLocalization.Away.lift (6 : ℤ) (g := Int.castRingHom ℚ) (by norm_num)

/-- Action of `zInvertSixToRat` on integers. -/
theorem zInvertSixToRat_intCast (m : ℤ) : zInvertSixToRat (m : ZInvertSix) = (m : ℚ) := by
  unfold zInvertSixToRat
  rw [← eq_intCast (algebraMap ℤ ZInvertSix) m, IsLocalization.Away.lift_eq]
  rfl

/-- The canonical embedding $\mathbb{Z}[1/6] \hookrightarrow \mathbb{Q}$ is injective. -/
theorem zInvertSixToRat_injective : Function.Injective zInvertSixToRat := by
  intro x y hxy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (6 : ℤ)) x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (6 : ℤ)) y
  dsimp only at hxy ⊢
  have hmul : zInvertSixToRat (algebraMap ℤ ZInvertSix t * (algebraMap ℤ ZInvertSix s *
      IsLocalization.mk' ZInvertSix a s)) =
      zInvertSixToRat (algebraMap ℤ ZInvertSix s * (algebraMap ℤ ZInvertSix t *
        IsLocalization.mk' ZInvertSix b t)) := by
    rw [map_mul, map_mul, map_mul, map_mul, hxy]
    ring
  rw [IsLocalization.mk'_spec', IsLocalization.mk'_spec'] at hmul
  have hab : (t : ℤ) * a = (s : ℤ) * b := by
    have hq : (((t : ℤ) * a : ℤ) : ℚ) = (((s : ℤ) * b : ℤ) : ℚ) := by
      simpa [map_mul, eq_intCast, zInvertSixToRat_intCast] using hmul
    exact Int.cast_injective hq
  rw [IsLocalization.mk'_eq_iff_eq]
  simpa [map_mul, mul_comm] using congrArg (algebraMap ℤ ZInvertSix) hab

/-- `Int.cast : ℤ → ZInvertSix` is injective. -/
theorem intCast_zInvertSix_injective : Function.Injective (Int.cast : ℤ → ZInvertSix) := by
  intro a b hab
  have hq := congrArg zInvertSixToRat hab
  simpa using hq

/-- Away-from-$6$ modular invariant polynomial ring
$\mathbb{Z}[1/6][c_4, c_6] = \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z}[1/6]$. -/
abbrev AwaySixModularRing : Type :=
  MvPolynomial (Fin 2) ZInvertSix

/-- Topological stem weights $(8, 12)$ of the modular generators $(c_4, c_6)$ in
$\pi_*(\mathrm{tmf}[1/6])$ (twice their modular weights $(4, 6)$). -/
@[expose]
def tmfGeneratorWeight : Fin 2 → ℕ :=
  ![8, 12]

@[simp, grind =]
theorem tmfGeneratorWeight_zero : tmfGeneratorWeight 0 = 8 := rfl

@[simp, grind =]
theorem tmfGeneratorWeight_one : tmfGeneratorWeight 1 = 12 := rfl

/-- Eisenstein invariant generator $c_4 \in \mathbb{Z}[1/6][c_4, c_6]$ of topological degree $8$. -/
def c4Gen : AwaySixModularRing :=
  MvPolynomial.X 0

/-- Eisenstein invariant generator $c_6 \in \mathbb{Z}[1/6][c_4, c_6]$ of topological
degree $12$. -/
def c6Gen : AwaySixModularRing :=
  MvPolynomial.X 1

/-- Universal modular discriminant $\Delta = 1728^{-1}(c_4^3 - c_6^2) \in
\mathbb{Z}[1/6][c_4, c_6]$ of topological degree $24$. -/
def discriminantGen : AwaySixModularRing :=
  inv1728ZInvertSix • (c4Gen ^ 3 - c6Gen ^ 2)

/-- Clearing the unit factor $1728$ recovers $1728 \Delta = c_4^3 - c_6^2$. -/
@[simp, grind =]
theorem mul_1728_discriminantGen :
    (1728 : AwaySixModularRing) * discriminantGen = c4Gen ^ 3 - c6Gen ^ 2 := by
  have h1728 : (1728 : AwaySixModularRing) =
      algebraMap ZInvertSix AwaySixModularRing (1728 : ZInvertSix) :=
    (map_ofNat (algebraMap ZInvertSix AwaySixModularRing) 1728).symm
  rw [discriminantGen, Algebra.smul_def, h1728, ← mul_assoc, ← map_mul,
    mul_inv1728ZInvertSix, map_one, one_mul]

/-- Integral modular forms subring $\mathbb{Z}[c_4, c_6, \Delta] \subset \mathbb{Z}[1/6][c_4, c_6]$,
isomorphic to $\mathrm{H}^0(\overline{\mathcal{M}}_{\mathrm{ell}}, \omega^{\otimes *})$. -/
def IntegralModularFormsRing : Subring AwaySixModularRing :=
  Subring.closure ({c4Gen, c6Gen, discriminantGen} : Set AwaySixModularRing)

theorem c4Gen_mem_integralModularFormsRing : c4Gen ∈ IntegralModularFormsRing := by
  unfold IntegralModularFormsRing
  exact Subring.subset_closure (by simp)

theorem c6Gen_mem_integralModularFormsRing : c6Gen ∈ IntegralModularFormsRing := by
  unfold IntegralModularFormsRing
  exact Subring.subset_closure (by simp)

theorem discriminantGen_mem_integralModularFormsRing :
    discriminantGen ∈ IntegralModularFormsRing := by
  unfold IntegralModularFormsRing
  exact Subring.subset_closure (by simp)

/-- Linear independence of $\{c_4^3, \Delta\}$ in modular weight $12$ (topological degree $24$). -/
theorem modular_c4_cube_discriminant_linearIndep :
    ∀ a b : ℤ,
      (a : AwaySixModularRing) * c4Gen ^ 3 + (b : AwaySixModularRing) * discriminantGen = 0 →
        a = 0 ∧ b = 0 := by
  intro a b h
  have hc6 : ((a : AwaySixModularRing) * c4Gen ^ 3 +
      (b : AwaySixModularRing) * discriminantGen).coeff (Finsupp.single 1 2) = 0 := by
    simp [h]
  have hc4_zero : ((a : AwaySixModularRing) * c4Gen ^ 3).coeff (Finsupp.single 1 2) = 0 := by
    have haC : (a : AwaySixModularRing) = MvPolynomial.C (a : ZInvertSix) := by simp
    rw [haC, c4Gen, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
    simp [Finsupp.single_eq_single_iff]
  have hdisc_c6 : ((b : AwaySixModularRing) * discriminantGen).coeff (Finsupp.single 1 2) =
      -(b : ZInvertSix) * inv1728ZInvertSix := by
    have hbC : (b : AwaySixModularRing) = MvPolynomial.C (b : ZInvertSix) := by simp
    rw [hbC, discriminantGen, c4Gen, c6Gen, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_X_pow]
    simp [Finsupp.single_eq_single_iff]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc4_zero, zero_add, hdisc_c6] at hc6
  have hb0 : (b : ZInvertSix) = 0 := by
    have hmul := congrArg (· * (-1728 : ZInvertSix)) hc6
    simp only [zero_mul] at hmul
    calc
      (b : ZInvertSix) = (b : ZInvertSix) * (inv1728ZInvertSix * 1728) := by
        rw [inv1728ZInvertSix_mul, mul_one]
      _ = -(b : ZInvertSix) * inv1728ZInvertSix * (-1728) := by ring
      _ = 0 := hmul
  have hb : b = 0 := intCast_zInvertSix_injective (by simpa using hb0)
  subst hb
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  have hc4 : ((a : AwaySixModularRing) * c4Gen ^ 3).coeff (Finsupp.single 0 3) = 0 := by
    simp [h]
  have haC : (a : AwaySixModularRing) = MvPolynomial.C (a : ZInvertSix) := by simp
  rw [haC, c4Gen, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow] at hc4
  have ha0 : (a : ZInvertSix) = 0 := by simpa using hc4
  exact ⟨intCast_zInvertSix_injective (by simpa using ha0), rfl⟩

/-- `c4Gen` is weighted homogeneous of topological degree $8$. -/
theorem isWeightedHomogeneous_c4Gen :
    MvPolynomial.IsWeightedHomogeneous tmfGeneratorWeight c4Gen 8 := by
  unfold c4Gen
  exact MvPolynomial.isWeightedHomogeneous_X ZInvertSix tmfGeneratorWeight 0

/-- `c6Gen` is weighted homogeneous of topological degree $12$. -/
theorem isWeightedHomogeneous_c6Gen :
    MvPolynomial.IsWeightedHomogeneous tmfGeneratorWeight c6Gen 12 := by
  unfold c6Gen
  exact MvPolynomial.isWeightedHomogeneous_X ZInvertSix tmfGeneratorWeight 1

/-- `discriminantGen` is weighted homogeneous of topological degree $24$. -/
theorem isWeightedHomogeneous_discriminantGen :
    MvPolynomial.IsWeightedHomogeneous tmfGeneratorWeight discriminantGen 24 := by
  have hc4 : MvPolynomial.IsWeightedHomogeneous tmfGeneratorWeight (c4Gen ^ 3) 24 := by
    simpa using isWeightedHomogeneous_c4Gen.pow 3
  have hc6 : MvPolynomial.IsWeightedHomogeneous tmfGeneratorWeight (c6Gen ^ 2) 24 := by
    simpa using isWeightedHomogeneous_c6Gen.pow 2
  unfold discriminantGen
  exact (MvPolynomial.weightedHomogeneousSubmodule ZInvertSix tmfGeneratorWeight 24).smul_mem
    inv1728ZInvertSix (hc4.sub hc6)

private lemma four_dvd_weight_tmfGeneratorWeight (d : Fin 2 →₀ ℕ) :
    4 ∣ Finsupp.weight tmfGeneratorWeight d := by
  have hw : Finsupp.weight tmfGeneratorWeight d = d 0 * 8 + d 1 * 12 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Fin.sum_univ_two]
    rfl
  rw [hw]
  exact ⟨d 0 * 2 + d 1 * 3, by omega⟩

/-- Every weighted-homogeneous element of $\mathbb{Z}[1/6][c_4, c_6]$ in a topological degree not
divisible by $4$ vanishes identically. -/
theorem weightedHomogeneous_eq_zero_of_not_four_dvd {n : ℕ} (hn : ¬ 4 ∣ n)
    {φ : AwaySixModularRing} (hφ : MvPolynomial.IsWeightedHomogeneous tmfGeneratorWeight φ n) :
    φ = 0 :=
  hφ.eq_zero_of_no_monomials fun d hd ↦ hn (hd ▸ four_dvd_weight_tmfGeneratorWeight d)

/-- Vanishing of topological degree $4$ ($\mathrm{MF}_2(\mathbb{Z}[1/6]) = 0$). -/
theorem weightedHomogeneous_four_eq_zero {φ : AwaySixModularRing}
    (hφ : MvPolynomial.IsWeightedHomogeneous tmfGeneratorWeight φ 4) :
    φ = 0 := by
  refine hφ.eq_zero_of_no_monomials fun d hd ↦ ?_
  have hw : Finsupp.weight tmfGeneratorWeight d = d 0 * 8 + d 1 * 12 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Fin.sum_univ_two]
    rfl
  rw [hw] at hd
  omega

/-- Away-from-$6$ periodic topological modular forms homotopy ring
$\mathbb{Z}[1/6][c_4, c_6, \Delta^{-1}] = \mathrm{Localization.Away}\,\Delta$. -/
abbrev AwaySixPeriodicTMFRing : Type :=
  Localization.Away discriminantGen

/-- Universal Weierstrass elliptic ring with $6$ inverted. -/
abbrev AwaySixEllipticRing : Type :=
  Localization.Away (6 : WeierstrassCurve.Universal.EllipticRing)

/-- Canonical ring homomorphism $\mathbb{Z}[1/6] \to \mathrm{EllipticRing}[1/6]$. -/
def zInvertSixToAwaySixElliptic : ZInvertSix →+* AwaySixEllipticRing :=
  IsLocalization.Away.lift (6 : ℤ)
    (g := (algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing).comp
      (Int.castRingHom WeierstrassCurve.Universal.EllipticRing))
    (by
      change IsUnit (algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing
        (6 : WeierstrassCurve.Universal.EllipticRing))
      exact IsLocalization.Away.algebraMap_isUnit _)

/-- Action of `zInvertSixToAwaySixElliptic` on integers. -/
theorem zInvertSixToAwaySixElliptic_intCast (m : ℤ) :
    zInvertSixToAwaySixElliptic (m : ZInvertSix) = (m : AwaySixEllipticRing) := by
  rw [← eq_intCast (algebraMap ℤ ZInvertSix) m]
  change IsLocalization.Away.lift (6 : ℤ)
    (g := (algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing).comp
      (Int.castRingHom WeierstrassCurve.Universal.EllipticRing)) _ (algebraMap ℤ ZInvertSix m) =
    (m : AwaySixEllipticRing)
  rw [IsLocalization.Away.lift_eq]
  simp

/-- Specialization ring homomorphism $\mathbb{Z}[1/6][c_4, c_6] \to
\mathrm{EllipticRing}[1/6]$ sending $(c_4, c_6)$ to the universal Weierstrass invariants. -/
def universalAwaySixCurveEval : AwaySixModularRing →+* AwaySixEllipticRing :=
  MvPolynomial.eval₂Hom zInvertSixToAwaySixElliptic
    ![algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing
        WeierstrassCurve.Universal.ellipticCurve.c₄,
      algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing
        WeierstrassCurve.Universal.ellipticCurve.c₆]

@[simp]
theorem universalAwaySixCurveEval_c4Gen :
    universalAwaySixCurveEval c4Gen =
      algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing
        WeierstrassCurve.Universal.ellipticCurve.c₄ := by
  simp [universalAwaySixCurveEval, c4Gen]

@[simp]
theorem universalAwaySixCurveEval_c6Gen :
    universalAwaySixCurveEval c6Gen =
      algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing
        WeierstrassCurve.Universal.ellipticCurve.c₆ := by
  simp [universalAwaySixCurveEval, c6Gen]

/-- `universalAwaySixCurveEval` sends `discriminantGen` to the universal Weierstrass discriminant
in `AwaySixEllipticRing`. -/
@[simp]
theorem universalAwaySixCurveEval_discriminantGen :
    universalAwaySixCurveEval discriminantGen =
      algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing
        WeierstrassCurve.Universal.ellipticCurve.Δ := by
  have h1728Unit : IsUnit (1728 : AwaySixEllipticRing) := by
    simpa [map_ofNat] using isUnit_1728_zInvertSix.map zInvertSixToAwaySixElliptic
  have hmul : (1728 : AwaySixEllipticRing) * universalAwaySixCurveEval discriminantGen =
      (1728 : AwaySixEllipticRing) *
        algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing
          WeierstrassCurve.Universal.ellipticCurve.Δ := by
    have hmap := congrArg universalAwaySixCurveEval mul_1728_discriminantGen
    simp only [map_mul, map_ofNat, map_sub, map_pow, universalAwaySixCurveEval_c4Gen,
      universalAwaySixCurveEval_c6Gen] at hmap
    rw [hmap, ← map_pow, ← map_pow, ← map_sub,
      ← WeierstrassCurve.Universal.ellipticCurve.c_relation, map_mul, map_ofNat]
  exact h1728Unit.mul_left_cancel hmul

/-- Specialization $\mathbb{Z}[1/6]$-algebra homomorphism $\mathbb{Z}[1/6][c_4, c_6] \to R$
evaluating $(c_4, c_6)$ on any Weierstrass curve $W$ over a commutative $\mathbb{Z}[1/6]$-algebra
$R$. -/
def weierstrassModularEval {R : Type*} [CommRing R] [Algebra ZInvertSix R]
    (W : WeierstrassCurve R) : AwaySixModularRing →ₐ[ZInvertSix] R :=
  MvPolynomial.aeval ![W.c₄, W.c₆]

@[simp, grind =]
theorem weierstrassModularEval_c4Gen {R : Type*} [CommRing R] [Algebra ZInvertSix R]
    (W : WeierstrassCurve R) :
    weierstrassModularEval W c4Gen = W.c₄ := by
  simp [weierstrassModularEval, c4Gen]

@[simp, grind =]
theorem weierstrassModularEval_c6Gen {R : Type*} [CommRing R] [Algebra ZInvertSix R]
    (W : WeierstrassCurve R) :
    weierstrassModularEval W c6Gen = W.c₆ := by
  simp [weierstrassModularEval, c6Gen]

/-- Specializing `discriminantGen` along `weierstrassModularEval W` recovers `W.Δ`. -/
@[simp, grind =]
theorem weierstrassModularEval_discriminantGen {R : Type*} [CommRing R] [Algebra ZInvertSix R]
    (W : WeierstrassCurve R) :
    weierstrassModularEval W discriminantGen = W.Δ := by
  obtain ⟨u, hu⟩ := isUnit_1728_of_algebra_zInvertSix R
  have hmul : (1728 : R) * weierstrassModularEval W discriminantGen = (1728 : R) * W.Δ := by
    have hmap := congrArg (weierstrassModularEval W) mul_1728_discriminantGen
    simp only [map_mul, map_ofNat, map_sub, map_pow, weierstrassModularEval_c4Gen,
      weierstrassModularEval_c6Gen] at hmap
    exact hmap.trans W.c_relation.symm
  rw [← hu] at hmul
  exact Units.mul_right_inj u |>.mp hmul

/-- Over any commutative $\mathbb{Z}[1/6]$-algebra $R$, a Weierstrass curve $W$ is elliptic
(`IsUnit W.Δ`) if and only if $W.c_4^3 - W.c_6^2$ is a unit in $R$. -/
theorem isElliptic_iff_isUnit_c4_cube_sub_c6_sq {R : Type*} [CommRing R] [Algebra ZInvertSix R]
    (W : WeierstrassCurve R) :
    W.IsElliptic ↔ IsUnit (W.c₄ ^ 3 - W.c₆ ^ 2) := by
  rw [WeierstrassCurve.isElliptic_iff, ← W.c_relation, IsUnit.mul_iff]
  exact (and_iff_right (isUnit_1728_of_algebra_zInvertSix R)).symm

/-! ### 2. Formal Eisenstein and Discriminant $q$-Expansions -/

/-- Integral normalized Eisenstein series $E_4(q) = 1 + 240 \sum_{n \ge 1} \sigma_3(n) q^n$ in
$\mathbb{Z}\llbracket q \rrbracket$. -/
def eisensteinE4Series : PowerSeries ℤ :=
  1 + 240 * TauCeti.divisorSumSeries 3

@[simp]
theorem eisensteinE4Series_constantCoeff :
    PowerSeries.constantCoeff eisensteinE4Series = 1 := by
  simp [eisensteinE4Series, TauCeti.constantCoeff_divisorSumSeries]

/-- Integral normalized Eisenstein series $E_6(q) = 1 - 504 \sum_{n \ge 1} \sigma_5(n) q^n$ in
$\mathbb{Z}\llbracket q \rrbracket$. -/
def eisensteinE6Series : PowerSeries ℤ :=
  1 - 504 * TauCeti.divisorSumSeries 5

@[simp]
theorem eisensteinE6Series_constantCoeff :
    PowerSeries.constantCoeff eisensteinE6Series = 1 := by
  simp [eisensteinE6Series, TauCeti.constantCoeff_divisorSumSeries]

/-- Integral modular discriminant $q$-expansion $\Delta(q) = \sum_{n \ge 1} \tau(n) q^n$ in
$\mathbb{Z}\llbracket q \rrbracket$. -/
def discriminantQSeries : PowerSeries ℤ :=
  PowerSeries.mk ModularForm.ramanujanTau

@[simp]
theorem discriminantQSeries_coeff (n : ℕ) :
    PowerSeries.coeff n discriminantQSeries = ModularForm.ramanujanTau n := by
  simp [discriminantQSeries]

/-- Exact integral Ramanujan identity $E_4(q)^3 - E_6(q)^2 = 1728 \Delta(q)$ in
$\mathbb{Z}\llbracket q \rrbracket$. -/
theorem eisensteinE4Series_cube_sub_eisensteinE6Series_sq :
    eisensteinE4Series ^ 3 - eisensteinE6Series ^ 2 = 1728 * discriminantQSeries := by
  have hC : (eisensteinE4Series ^ 3 - eisensteinE6Series ^ 2).map (Int.castRingHom ℂ) =
      (1728 * discriminantQSeries).map (Int.castRingHom ℂ) := by
    have hE4 : eisensteinE4Series.map (Int.castRingHom ℂ) =
        UpperHalfPlane.qExpansion 1 ModularForm.E₄ := by
      simpa [eisensteinE4Series] using TauCeti.ModularForm.qExpansion_E₄_eq.symm
    have hE6 : eisensteinE6Series.map (Int.castRingHom ℂ) =
        UpperHalfPlane.qExpansion 1 ModularForm.E₆ := by
      simpa [eisensteinE6Series] using TauCeti.ModularForm.qExpansion_E₆_eq.symm
    have hD : discriminantQSeries.map (Int.castRingHom ℂ) =
        UpperHalfPlane.qExpansion 1 ModularForm.discriminant := by
      ext n
      simp [ModularForm.coe_ramanujanTau]
    simp only [map_sub, map_pow, map_mul, map_ofNat, hE4, hE6, hD]
    have hq := TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq
    have hmul := congrArg (fun f ↦ (1728 : ℂ) • f) hq
    simp only [smul_smul, show (1728 : ℂ) * (1728 : ℂ)⁻¹ = 1 by norm_num, one_smul] at hmul
    simpa [Algebra.smul_def, map_ofNat] using hmul.symm
  ext n
  have hn := congrArg (PowerSeries.coeff n) hC
  simpa using Int.cast_injective (α := ℂ) hn

/-- Negative-index coefficients of `HahnSeries.ofPowerSeries ℤ R f` vanish identically. -/
theorem ofPowerSeries_coeff_negSucc {R : Type*} [Semiring R] (f : PowerSeries R) (k : ℕ) :
    (HahnSeries.ofPowerSeries ℤ R f).coeff (Int.negSucc k) = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  exact Int.noConfusion hn

/-- Canonical $q$-expansion ring homomorphism $\mathbb{Z}[1/6][c_4, c_6] \to
\mathbb{Z}[1/6]((q))$. -/
def modularQExpansion : AwaySixModularRing →+* LaurentSeries ZInvertSix :=
  MvPolynomial.eval₂Hom
    ((HahnSeries.ofPowerSeries ℤ ZInvertSix).comp PowerSeries.C)
    ![HahnSeries.ofPowerSeries ℤ ZInvertSix
        (eisensteinE4Series.map (Int.castRingHom ZInvertSix)),
      HahnSeries.ofPowerSeries ℤ ZInvertSix
        (eisensteinE6Series.map (Int.castRingHom ZInvertSix))]

@[simp]
theorem modularQExpansion_c4Gen :
    modularQExpansion c4Gen =
      HahnSeries.ofPowerSeries ℤ ZInvertSix
        (eisensteinE4Series.map (Int.castRingHom ZInvertSix)) := by
  simp [modularQExpansion, c4Gen]

@[simp]
theorem modularQExpansion_c6Gen :
    modularQExpansion c6Gen =
      HahnSeries.ofPowerSeries ℤ ZInvertSix
        (eisensteinE6Series.map (Int.castRingHom ZInvertSix)) := by
  simp [modularQExpansion, c6Gen]

@[simp]
theorem modularQExpansion_discriminantGen :
    modularQExpansion discriminantGen =
      HahnSeries.ofPowerSeries ℤ ZInvertSix
        (discriminantQSeries.map (Int.castRingHom ZInvertSix)) := by
  have hrel := congrArg modularQExpansion mul_1728_discriminantGen
  simp only [map_mul, map_ofNat, map_sub, map_pow, modularQExpansion_c4Gen,
    modularQExpansion_c6Gen] at hrel
  have h1728 : HahnSeries.ofPowerSeries ℤ ZInvertSix
      ((eisensteinE4Series ^ 3 - eisensteinE6Series ^ 2).map (Int.castRingHom ZInvertSix)) =
      1728 * HahnSeries.ofPowerSeries ℤ ZInvertSix
        (discriminantQSeries.map (Int.castRingHom ZInvertSix)) := by
    rw [eisensteinE4Series_cube_sub_eisensteinE6Series_sq]
    simp [map_mul, map_ofNat]
  have h1728' : (1728 : LaurentSeries ZInvertSix) * modularQExpansion discriminantGen =
      (1728 : LaurentSeries ZInvertSix) *
        HahnSeries.ofPowerSeries ℤ ZInvertSix
          (discriminantQSeries.map (Int.castRingHom ZInvertSix)) := by
    calc
      (1728 : LaurentSeries ZInvertSix) * modularQExpansion discriminantGen
          = (HahnSeries.ofPowerSeries ℤ ZInvertSix
              (eisensteinE4Series.map (Int.castRingHom ZInvertSix))) ^ 3 -
            (HahnSeries.ofPowerSeries ℤ ZInvertSix
              (eisensteinE6Series.map (Int.castRingHom ZInvertSix))) ^ 2 := hrel
      _ = HahnSeries.ofPowerSeries ℤ ZInvertSix
            ((eisensteinE4Series ^ 3 - eisensteinE6Series ^ 2).map (Int.castRingHom ZInvertSix)) :=
          by simp [map_sub, map_pow]
      _ = (1728 : LaurentSeries ZInvertSix) *
            HahnSeries.ofPowerSeries ℤ ZInvertSix
              (discriminantQSeries.map (Int.castRingHom ZInvertSix)) := h1728
  have h1728Unit : IsUnit (1728 : LaurentSeries ZInvertSix) := by
    have hmap := isUnit_1728_zInvertSix.map
      ((HahnSeries.ofPowerSeries ℤ ZInvertSix).comp PowerSeries.C)
    simpa only [map_ofNat] using hmap
  exact h1728Unit.mul_left_cancel h1728'

/-- The formal $q$-expansion homomorphism $\mathbb{Z}[1/6][c_4, c_6] \to \mathbb{Z}[1/6]((q))$
is injective, reflecting the algebraic independence of $E_4(q)$ and $E_6(q)$. -/
theorem modularQExpansion_injective : Function.Injective modularQExpansion := by
  let qExpPS : AwaySixModularRing →+* PowerSeries ZInvertSix :=
    MvPolynomial.eval₂Hom PowerSeries.C
      ![eisensteinE4Series.map (Int.castRingHom ZInvertSix),
        eisensteinE6Series.map (Int.castRingHom ZInvertSix)]
  have hfac : modularQExpansion = (HahnSeries.ofPowerSeries ℤ ZInvertSix).comp qExpPS := by
    refine MvPolynomial.ringHom_ext' ?_ fun i ↦ ?_
    · ext x
      simp [modularQExpansion, qExpPS]
    · fin_cases i <;> simp [modularQExpansion, qExpPS]
  let toC : ZInvertSix →+* ℂ := (algebraMap ℚ ℂ).comp zInvertSixToRat
  have htoC_inj : Function.Injective toC :=
    (RingHom.injective (algebraMap ℚ ℂ)).comp zInvertSixToRat_injective
  have htoC_int : toC.comp (Int.castRingHom ZInvertSix) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have hE4 : eisensteinE4Series.map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 1 ModularForm.E₄ := by
    simpa [eisensteinE4Series] using TauCeti.ModularForm.qExpansion_E₄_eq.symm
  have hE6 : eisensteinE6Series.map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 1 ModularForm.E₆ := by
    simpa [eisensteinE6Series] using TauCeti.ModularForm.qExpansion_E₆_eq.symm
  have hcomm : (PowerSeries.map toC).comp qExpPS =
      (MvPolynomial.aeval
        ![UpperHalfPlane.qExpansion 1 ModularForm.E₄,
          UpperHalfPlane.qExpansion 1 ModularForm.E₆]).toRingHom.comp
        (MvPolynomial.map toC) := by
    refine MvPolynomial.ringHom_ext' ?_ fun i ↦ ?_
    · ext x
      simp [qExpPS, PowerSeries.map_C]
    · fin_cases i
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, MvPolynomial.aeval_X, qExpPS, MvPolynomial.eval₂Hom_X']
        change (PowerSeries.map toC) ((PowerSeries.map (Int.castRingHom ZInvertSix))
          eisensteinE4Series) = UpperHalfPlane.qExpansion 1 ModularForm.E₄
        rw [← RingHom.comp_apply, ← PowerSeries.map_comp, htoC_int, hE4]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, MvPolynomial.aeval_X, qExpPS, MvPolynomial.eval₂Hom_X']
        change (PowerSeries.map toC) ((PowerSeries.map (Int.castRingHom ZInvertSix))
          eisensteinE6Series) = UpperHalfPlane.qExpansion 1 ModularForm.E₆
        rw [← RingHom.comp_apply, ← PowerSeries.map_comp, htoC_int, hE6]
  have hcomp_inj : Function.Injective ((PowerSeries.map toC).comp qExpPS) := by
    rw [hcomm]
    exact (algebraicIndependent_iff_injective_aeval.mp
      TauCeti.ModularForm.algebraicIndependent_qExpansion_E₄_E₆).comp
      (MvPolynomial.map_injective toC htoC_inj)
  intro p q hpq
  have hps : qExpPS p = qExpPS q :=
    HahnSeries.ofPowerSeries_injective (by simpa [hfac] using hpq)
  exact hcomp_inj (congrArg (PowerSeries.map toC) hps)

/-- Every element of `IntegralModularFormsRing` has integer $q$-expansion coefficients. -/
theorem modularQExpansion_coeff_mem_range_intCast_of_mem_integral
    {φ : AwaySixModularRing} (hφ : φ ∈ IntegralModularFormsRing) :
    ∃ f : PowerSeries ℤ,
      modularQExpansion φ =
        HahnSeries.ofPowerSeries ℤ ZInvertSix (f.map (Int.castRingHom ZInvertSix)) := by
  unfold IntegralModularFormsRing at hφ
  refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hφ
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨eisensteinE4Series, modularQExpansion_c4Gen⟩
    · exact ⟨eisensteinE6Series, modularQExpansion_c6Gen⟩
    · exact ⟨discriminantQSeries, modularQExpansion_discriminantGen⟩
  · refine ⟨0, ?_⟩
    simp
  · refine ⟨1, ?_⟩
    simp
  · rintro x y _ _ ⟨fx, hfx⟩ ⟨fy, hfy⟩
    refine ⟨fx + fy, ?_⟩
    simp [hfx, hfy]
  · rintro x _ ⟨fx, hfx⟩
    refine ⟨-fx, ?_⟩
    simp [hfx]
  · rintro x y _ _ ⟨fx, hfx⟩ ⟨fy, hfy⟩
    refine ⟨fx * fy, ?_⟩
    simp [hfx, hfy]

/-- The element $\frac{1}{2} c_6 \in \mathbb{Z}[1/6][c_4, c_6]$ does not lie in
`IntegralModularFormsRing`, so `IntegralModularFormsRing` is a proper subring. -/
theorem not_inv_two_smul_c6Gen_mem_integralModularFormsRing :
    ((864 : ZInvertSix) * inv1728ZInvertSix) • c6Gen ∉ IntegralModularFormsRing := by
  intro hmem
  obtain ⟨f, hf⟩ := modularQExpansion_coeff_mem_range_intCast_of_mem_integral hmem
  have h2half : (2 : ZInvertSix) * ((864 : ZInvertSix) * inv1728ZInvertSix) = 1 := by
    calc
      (2 : ZInvertSix) * ((864 : ZInvertSix) * inv1728ZInvertSix)
          = (1728 : ZInvertSix) * inv1728ZInvertSix := by ring
      _ = 1 := mul_inv1728ZInvertSix
  have hsmul : modularQExpansion (((864 : ZInvertSix) * inv1728ZInvertSix) • c6Gen) =
      ((HahnSeries.ofPowerSeries ℤ ZInvertSix).comp PowerSeries.C)
        ((864 : ZInvertSix) * inv1728ZInvertSix) * modularQExpansion c6Gen := by
    rw [Algebra.smul_def, map_mul]
    congr 1
    simp [modularQExpansion]
  have h0 := congrArg (fun s : LaurentSeries ZInvertSix ↦ s.coeff 0) (hsmul.symm.trans hf)
  have hlhs : (((HahnSeries.ofPowerSeries ℤ ZInvertSix).comp PowerSeries.C)
      ((864 : ZInvertSix) * inv1728ZInvertSix) * modularQExpansion c6Gen).coeff 0 =
      (864 : ZInvertSix) * inv1728ZInvertSix := by
    rw [modularQExpansion_c6Gen]
    have hmul : ((HahnSeries.ofPowerSeries ℤ ZInvertSix).comp PowerSeries.C)
        ((864 : ZInvertSix) * inv1728ZInvertSix) *
        HahnSeries.ofPowerSeries ℤ ZInvertSix
          (eisensteinE6Series.map (Int.castRingHom ZInvertSix)) =
        HahnSeries.ofPowerSeries ℤ ZInvertSix
          (PowerSeries.C ((864 : ZInvertSix) * inv1728ZInvertSix) *
            eisensteinE6Series.map (Int.castRingHom ZInvertSix)) := by
      simp [map_mul]
    rw [hmul, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
      eisensteinE6Series_constantCoeff, map_one, mul_one]
  have hrhs : (HahnSeries.ofPowerSeries ℤ ZInvertSix
      (f.map (Int.castRingHom ZInvertSix))).coeff 0 =
      ((PowerSeries.coeff 0 f : ℤ) : ZInvertSix) := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
    simp
  rw [hlhs, hrhs] at h0
  have h2eq : (1 : ZInvertSix) = ((2 * PowerSeries.coeff 0 f : ℤ) : ZInvertSix) := by
    calc
      (1 : ZInvertSix) = (2 : ZInvertSix) * ((864 : ZInvertSix) * inv1728ZInvertSix) := h2half.symm
      _ = (2 : ZInvertSix) * ((PowerSeries.coeff 0 f : ℤ) : ZInvertSix) := by rw [h0]
      _ = ((2 * PowerSeries.coeff 0 f : ℤ) : ZInvertSix) := by push_cast; rfl
  have hint : (1 : ℤ) = 2 * PowerSeries.coeff 0 f :=
    intCast_zInvertSix_injective (by simpa using h2eq)
  omega

/-- `IntegralModularFormsRing` is a proper subring of `AwaySixModularRing`. -/
theorem integralModularFormsRing_ne_top : IntegralModularFormsRing ≠ ⊤ := by
  intro htop
  exact not_inv_two_smul_c6Gen_mem_integralModularFormsRing (htop ▸ Subring.mem_top _)

/-! ### 3. $\mathrm{KO}((q))$ Tate-Cusp Target and Bott Parity Obstruction -/

/-- Graded algebraic Bott coefficient Laurent series group $\mathrm{KO}_k((q))$. -/
abbrev KOGroupLaurent (k : ℤ) : Type :=
  LaurentSeries (PaperLib.AlgebraicTopology.BottCoeffGroup k)

/-- Arithmetic complexification scaling map $\mathrm{KO}_{4m}((q)) \to \mathbb{Z}((q))$ induced
termwise by `PaperLib.AlgebraicTopology.bottModelComplexifyHom m`. -/
def koLaurentComplexification (m : ℕ) : KOGroupLaurent (4 * (m : ℤ)) →+ LaurentSeries ℤ where
  toFun f :=
    { coeff := fun n ↦ PaperLib.AlgebraicTopology.bottModelComplexifyHom m (f.coeff n)
      isPWO_support' := f.isPWO_support'.mono fun n hn ↦ by
        simpa [Function.mem_support] using mt (fun h ↦ by simp [h]) hn }
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [map_add]

@[simp]
theorem koLaurentComplexification_coeff (m : ℕ) (f : KOGroupLaurent (4 * (m : ℤ))) (n : ℤ) :
    (koLaurentComplexification m f).coeff n =
      PaperLib.AlgebraicTopology.bottModelComplexifyHom m (f.coeff n) := by
  rfl

/-- Canonical embedding $\mathbb{Z}((q)) \to \mathbb{Z}[1/6]((q))$ on coefficients. -/
def laurentIntToInvertSix : LaurentSeries ℤ →+ LaurentSeries ZInvertSix where
  toFun f :=
    { coeff := fun n ↦ (f.coeff n : ZInvertSix)
      isPWO_support' := f.isPWO_support'.mono fun n hn ↦ by
        simpa [Function.mem_support] using mt (fun h ↦ by simp [h]) hn }
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

@[simp]
theorem laurentIntToInvertSix_coeff (f : LaurentSeries ℤ) (n : ℤ) :
    (laurentIntToInvertSix f).coeff n = (f.coeff n : ZInvertSix) := by
  rfl

theorem laurentIntToInvertSix_ofPowerSeries (f : PowerSeries ℤ) :
    laurentIntToInvertSix (HahnSeries.ofPowerSeries ℤ ℤ f) =
      HahnSeries.ofPowerSeries ℤ ZInvertSix (f.map (Int.castRingHom ZInvertSix)) := by
  ext n
  cases n with
  | ofNat k =>
    simp [laurentIntToInvertSix_coeff, HahnSeries.ofPowerSeries_apply_coeff]
  | negSucc k =>
    simp [laurentIntToInvertSix_coeff, ofPowerSeries_coeff_negSucc]

theorem laurentIntToInvertSix_algebraMap_powerSeries (f : PowerSeries ℤ) :
    laurentIntToInvertSix (algebraMap (PowerSeries ℤ) (LaurentSeries ℤ) f) =
      algebraMap (PowerSeries ZInvertSix) (LaurentSeries ZInvertSix)
        (f.map (Int.castRingHom ZInvertSix)) :=
  laurentIntToInvertSix_ofPowerSeries f

/-- **Bott parity obstruction in $\mathrm{KO}_{12}((q))$**: because `bottSpinorIndex 3 = 2`,
no series in $\mathrm{KO}_{12}((q))$ complexifies to $E_6(q)$, whereas $2 E_6(q)$ lifts. -/
theorem not_exists_koPowerSeries_complexify_eq_E6 :
    (¬ ∃ f : KOGroupLaurent 12,
        koLaurentComplexification 3 f =
          HahnSeries.ofPowerSeries ℤ ℤ eisensteinE6Series) ∧
      (∃ f : KOGroupLaurent 12,
        koLaurentComplexification 3 f =
          HahnSeries.ofPowerSeries ℤ ℤ (2 * eisensteinE6Series)) := by
  have hfree12 : PaperLib.AlgebraicTopology.IsBottFreeDegree (4 * ((3 : ℕ) : ℤ)) :=
    PaperLib.AlgebraicTopology.isBottFreeDegree_four_mul 3
  constructor
  · rintro ⟨f, hf⟩
    have h0 := congrArg (fun s : LaurentSeries ℤ ↦ s.coeff 0) hf
    rw [koLaurentComplexification_coeff,
      PaperLib.AlgebraicTopology.bottModelComplexifyHom_apply,
      PaperLib.AlgebraicTopology.bottSpinorIndex_two_mul_add_one 1] at h0
    have hE6 : (HahnSeries.ofPowerSeries ℤ ℤ eisensteinE6Series).coeff 0 = 1 := by
      simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) eisensteinE6Series 0
    rw [hE6] at h0
    omega
  · let e12 := @PaperLib.AlgebraicTopology.BottCoeffGroup.freeAddEquiv (4 * ((3 : ℕ) : ℤ)) hfree12
    let fLift : KOGroupLaurent (4 * ((3 : ℕ) : ℤ)) :=
      { coeff := fun n ↦ e12.symm ((HahnSeries.ofPowerSeries ℤ ℤ eisensteinE6Series).coeff n)
        isPWO_support' :=
          (HahnSeries.ofPowerSeries ℤ ℤ eisensteinE6Series).isPWO_support'.mono fun n hn ↦ by
            simpa [Function.mem_support] using mt (fun h ↦ by simp [h]) hn }
    refine ⟨fLift, ?_⟩
    ext n
    cases n with
    | ofNat k =>
      change PaperLib.AlgebraicTopology.bottModelComplexifyHom 3
        (e12.symm ((HahnSeries.ofPowerSeries ℤ ℤ eisensteinE6Series).coeff (k : ℤ))) =
        (HahnSeries.ofPowerSeries ℤ ℤ (2 * eisensteinE6Series)).coeff (k : ℤ)
      rw [PaperLib.AlgebraicTopology.bottModelComplexifyHom_apply,
        PaperLib.AlgebraicTopology.bottSpinorIndex_two_mul_add_one 1,
        AddEquiv.apply_symm_apply, HahnSeries.ofPowerSeries_apply_coeff,
        HahnSeries.ofPowerSeries_apply_coeff]
      simp
    | negSucc k =>
      rw [koLaurentComplexification_coeff, ofPowerSeries_coeff_negSucc]
      change PaperLib.AlgebraicTopology.bottModelComplexifyHom 3
        (e12.symm ((HahnSeries.ofPowerSeries ℤ ℤ eisensteinE6Series).coeff (Int.negSucc k))) = 0
      rw [ofPowerSeries_coeff_negSucc, map_zero, map_zero]

/-! ### 4. Smooth Curve Witness and Injectivity of Universal Specialization -/

/-- CM $j = 1728$ lemniscate elliptic curve $y^2 = x^3 - x$ over $\mathbb{Z}[1/6]$, with
invariants $c_4 = 48$, $c_6 = 0$, and discriminant $\Delta = 64 =
  2^6 \in \mathbb{Z}[1/6]^\times$. -/
def lemniscateCurveInvSix : WeierstrassCurve ZInvertSix where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -1
  a₆ := 0

/-- The lemniscate curve $y^2 = x^3 - x$ over $\mathbb{Z}[1/6]$ has discriminant $\Delta = 64$. -/
@[simp]
theorem lemniscateCurveInvSix_Δ : lemniscateCurveInvSix.Δ = 64 := by
  simp [lemniscateCurveInvSix, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- The lemniscate curve $y^2 = x^3 - x$ is elliptic over $\mathbb{Z}[1/6]$. -/
theorem isElliptic_lemniscateCurveInvSix : lemniscateCurveInvSix.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, lemniscateCurveInvSix_Δ,
    show (64 : ZInvertSix) = (2 : ZInvertSix) ^ 6 by norm_num]
  exact isUnit_two_zInvertSix.pow 6

theorem discriminantGen_ne_zero : discriminantGen ≠ 0 := by
  intro h0
  have heval := congrArg (weierstrassModularEval lemniscateCurveInvSix) h0
  rw [weierstrassModularEval_discriminantGen, lemniscateCurveInvSix_Δ, map_zero] at heval
  have hrat := congrArg zInvertSixToRat heval
  simp only [map_ofNat, map_zero] at hrat
  norm_num at hrat

theorem nontrivial_awaySixPeriodicTMFRing : Nontrivial AwaySixPeriodicTMFRing := by
  have hUnit :
      IsUnit ((weierstrassModularEval lemniscateCurveInvSix).toRingHom discriminantGen) := by
    change IsUnit (weierstrassModularEval lemniscateCurveInvSix discriminantGen)
    rw [weierstrassModularEval_discriminantGen]
    exact isElliptic_lemniscateCurveInvSix.isUnit
  let liftHom : AwaySixPeriodicTMFRing →+* ℚ :=
    zInvertSixToRat.comp (IsLocalization.Away.lift discriminantGen hUnit)
  exact RingHom.domain_nontrivial liftHom

/-- The universal specialization homomorphism `universalAwaySixCurveEval` is injective: any
polynomial relation among the universal Weierstrass invariants $(c_4, c_6)$ with $6$ inverted
already holds identically in $\mathbb{Z}[1/6][c_4, c_6]$. -/
theorem universalAwaySixCurveEval_injective : Function.Injective universalAwaySixCurveEval := by
  let R := AwaySixPeriodicTMFRing
  let ι : AwaySixModularRing →+* R := algebraMap AwaySixModularRing R
  let c : ZInvertSix →+* R := ι.comp (algebraMap ZInvertSix AwaySixModularRing)
  let inv48 : ZInvertSix := 36 * inv1728ZInvertSix
  let inv864 : ZInvertSix := 2 * inv1728ZInvertSix
  have h48 : (48 : ZInvertSix) * inv48 = 1 := by
    calc
      (48 : ZInvertSix) * (36 * inv1728ZInvertSix)
          = (1728 : ZInvertSix) * inv1728ZInvertSix := by ring
      _ = 1 := mul_inv1728ZInvertSix
  have h864 : (864 : ZInvertSix) * inv864 = 1 := by
    calc
      (864 : ZInvertSix) * (2 * inv1728ZInvertSix)
          = (1728 : ZInvertSix) * inv1728ZInvertSix := by ring
      _ = 1 := mul_inv1728ZInvertSix
  let W : WeierstrassCurve R :=
    ⟨0, 0, 0, -(c inv48 * ι c4Gen), -(c inv864 * ι c6Gen)⟩
  have hW_c4 : W.c₄ = ι c4Gen := by
    have h48R : (48 : R) * c inv48 = 1 := by
      have := congrArg c h48
      simpa [map_mul, map_ofNat, map_one] using this
    simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    calc
      (0 ^ 2 + 4 * 0) ^ 2 - 24 * (2 * -(c inv48 * ι c4Gen) + 0 * 0)
          = ((48 : R) * c inv48) * ι c4Gen := by ring
      _ = ι c4Gen := by rw [h48R, one_mul]
  have hW_c6 : W.c₆ = ι c6Gen := by
    have h864R : (864 : R) * c inv864 = 1 := by
      have := congrArg c h864
      simpa [map_mul, map_ofNat, map_one] using this
    simp only [W, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    calc
      -((0 ^ 2 + 4 * 0) ^ 3) + 36 * (0 ^ 2 + 4 * 0) * (2 * -(c inv48 * ι c4Gen) + 0 * 0) -
          216 * (0 ^ 2 + 4 * -(c inv864 * ι c6Gen))
          = ((864 : R) * c inv864) * ι c6Gen := by ring
      _ = ι c6Gen := by rw [h864R, one_mul]
  have h1728R : IsUnit (1728 : R) := by
    simpa [map_ofNat] using isUnit_1728_zInvertSix.map c
  have hW_Δ : W.Δ = ι discriminantGen := by
    have hmul : (1728 : R) * W.Δ = (1728 : R) * ι discriminantGen := by
      rw [W.c_relation, hW_c4, hW_c6]
      have hmap := congrArg ι mul_1728_discriminantGen
      rw [map_mul, map_ofNat, map_sub, map_pow, map_pow] at hmap
      exact hmap.symm
    exact h1728R.mul_left_cancel hmul
  have : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, hW_Δ]
    exact IsLocalization.Away.algebraMap_isUnit discriminantGen
  have h6R : IsUnit (W.specializeElliptic (6 : WeierstrassCurve.Universal.EllipticRing)) := by
    simpa [map_ofNat] using isUnit_six_zInvertSix.map c
  let ψ : AwaySixEllipticRing →+* R :=
    IsLocalization.Away.lift (6 : WeierstrassCurve.Universal.EllipticRing) h6R
  have hcomp : ψ.comp universalAwaySixCurveEval = ι := by
    refine MvPolynomial.ringHom_ext' ?_ ?_
    · refine IsLocalization.ringHom_ext (Submonoid.powers (6 : ℤ)) (Subsingleton.elim _ _)
    · intro i
      fin_cases i
      · change ψ (universalAwaySixCurveEval c4Gen) = ι c4Gen
        rw [universalAwaySixCurveEval_c4Gen]
        change IsLocalization.Away.lift (6 : WeierstrassCurve.Universal.EllipticRing) h6R
          (algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing
            WeierstrassCurve.Universal.ellipticCurve.c₄) = ι c4Gen
        rw [IsLocalization.Away.lift_eq]
        have hmap := congrArg WeierstrassCurve.c₄ W.map_specializeElliptic
        rw [WeierstrassCurve.map_c₄] at hmap
        exact hmap.trans hW_c4
      · change ψ (universalAwaySixCurveEval c6Gen) = ι c6Gen
        rw [universalAwaySixCurveEval_c6Gen]
        change IsLocalization.Away.lift (6 : WeierstrassCurve.Universal.EllipticRing) h6R
          (algebraMap WeierstrassCurve.Universal.EllipticRing AwaySixEllipticRing
            WeierstrassCurve.Universal.ellipticCurve.c₆) = ι c6Gen
        rw [IsLocalization.Away.lift_eq]
        have hmap := congrArg WeierstrassCurve.c₆ W.map_specializeElliptic
        rw [WeierstrassCurve.map_c₆] at hmap
        exact hmap.trans hW_c6
  have hι_inj : Function.Injective ι := by
    refine IsLocalization.injective (M := Submonoid.powers discriminantGen) R ?_
    intro x hx
    rcases hx with ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n discriminantGen_ne_zero)
  intro x y hxy
  apply hι_inj
  have h1 := congrArg ψ hxy
  have hx : ψ (universalAwaySixCurveEval x) = ι x := RingHom.congr_fun hcomp x
  have hy : ψ (universalAwaySixCurveEval y) = ι y := RingHom.congr_fun hcomp y
  exact hx.symm.trans (h1.trans hy)

end PaperLib.AlgebraicTopology.ChromaticHomotopy
