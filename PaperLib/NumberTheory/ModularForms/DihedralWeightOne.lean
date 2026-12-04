/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.FieldTheory.GaloisGroups.Cubic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.AnalyticInvariants
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
public import TauCeti.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.NumberField.Discriminant.Basic

import PaperLib.NumberTheory.ModularForms.CubicDihedralNewform
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Dihedral Weight-One Newforms Attached to Negative-Discriminant Cubic Fields

Let $K / \mathbb{Q}$ be a cubic number field of negative discriminant $\Delta_K < 0$. Because
$\mathrm{sgn}(\Delta_K) = (-1)^{r_2(K)}$, such a field has signature $(r_1, r_2) = (1, 1)$, cannot
be Galois over $\mathbb{Q}$, and has Galois closure $L / \mathbb{Q}$ with Galois group
$\mathrm{Gal}(L / \mathbb{Q}) \simeq S_3$ containing a unique imaginary quadratic subfield
$F = \mathbb{Q}(\sqrt{D_0})$ of fundamental discriminant $D_0 < 0$ with $\Delta_K = D_0 m^2$
($m \ge 1$). By Artin factorization and Hecke's construction of cusp forms from binary theta series
twisted by ring-class / ray-class characters of imaginary quadratic fields, the Dedekind zeta
function $\zeta_K(s)$ factors as $\zeta(s) L(s, f)$ for a unique normalized weight-$1$ newform
$f \in S_1^{\mathrm{new}}(\Gamma_1(|\Delta_K|), \chi_{D_0})$.

This module proves both the Galois/ideal-counting foundations and Hecke's dihedral weight-$1$
newform existence theorem with its arithmetic and analytic consequences unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional Galois signature obstruction, cubic witnesses, and ideal-norm divisor bounds**:
   - Every Galois number field of odd degree over $\mathbb{Q}$ is totally real and has positive
     discriminant (`isTotallyReal_of_odd_finrank_of_isGalois`,
     `discr_pos_of_finrank_eq_three_of_isGalois`), so no negative-discriminant cubic field is
     Galois (`not_isGalois_of_finrank_eq_three_of_discr_lt_zero`).
   - Sharpness of $\Delta_K < 0$: $\mathbb{Q}(\zeta_7)^+ \simeq \mathbb{Q}[X]/(X^3 + X^2 - 2X - 1)$
     is a cubic Galois number field with $\Delta_K > 0$
     (`exists_cubic_numberField_discr_pos_and_isGalois`).
   - Concrete negative-discriminant cubic witness
     $\mathbb{Q}(\sqrt[3]{2}) = \mathbb{Q}[X]/(X^3 - 2)$ (`CubicCbrtTwo`, `finrank_cubicCbrtTwo`,
     `discr_cubicCbrtTwo_lt_zero`, `not_isGalois_cubicCbrtTwo`).
   - Multiplicativity of `TauCeti.normCoeff K 1` and `TauCeti.dedekindZetaCoeff K`, the uniform
     Chandrasekharan–Good divisor bound $a_K(n) \le d(n)^{[K : \mathbb{Q}]}$
     (`dedekindZetaCoeff_le_card_divisors_pow`), and $a_K(n) \le C_\varepsilon n^\varepsilon$
     (`exists_dedekindZetaCoeff_le_rpow`).
   - Divisor-sum uniqueness for arbitrary newforms (`eq_of_forall_divisor_sum_qExpansion_coeff`),
     the unramified cubic prime splitting trichotomy
     $(a_K(p), a_K(p^2)) \in \{(3, 6), (1, 2), (0, 0)\}$
     (`dedekindZetaCoeff_prime_and_sq_trichotomy`), and the ramified prime bound $a_K(p) \le 2$
     (`dedekindZetaCoeff_prime_le_two_of_dvd_natAbs_discr`).
2. **Hecke's weight-$1$ dihedral newform theorem and arithmetic/analytic consequences**:
   - Unconditional existence theorem `exists_weightOne_dihedral_newform` and extractors
     `cubicDihedralNewform`, `cubicQuadFundDiscr`, `isFundamentalDiscr_cubicQuadFundDiscr`,
     `cubicDiscrIndex`, with `cubicDihedralNewform_spec` and `cubicDihedralNewform_unique`.
   - Integrality of Fourier coefficients (`exists_int_qExpansion_coeff_cubicDihedralNewform`) and
     self-duality (`isSelfDual_cubicDihedralNewform`).
   - Factorization $\zeta_K(s) = \zeta(s) L(s, f)$ on $\mathrm{Re}(s) > 1$
     (`dedekindZeta_eq_riemannZeta_mul_L_cubicDihedralNewform`), global meromorphic continuation
     for `dedekindZetaC K` (`dedekindZetaC_eventuallyEq_riemannZeta_mul_L_cubicDihedralNewform`,
     `dedekindZetaC_eq_riemannZeta_mul_L_cubicDihedralNewform`), and $L(1, f) =
     \mathrm{Res}_{s=1}\,\zeta_K(s) > 0$ (`L_cubicDihedralNewform_one_eq_residue`,
     `L_cubicDihedralNewform_one_ne_zero`).
   - Unramified prime identities $a_p(f)^2 = 1 + \chi(p) + a_p(f)$
     (`qExpansion_coeff_prime_sq_cubicDihedralNewform`) and
     $a_K(p)^2 = 2 + \chi_{D_0}(p) + 3 a_p(f)$ (`dedekindZetaCoeff_prime_sq_cubicDihedralNewform`),
     Deligne–Serre Satake purity $|\alpha_p| = |\beta_p| = 1$
     (`hasPureSatakeParameters_cubicDihedralNewform`), and the global divisor bound
     $|a_n(f)| \le d(n)$ (`norm_qExpansion_coeff_cubicDihedralNewform_le_card_divisors`).

## Main definitions

- `PaperLib.NumberField.CubicCbrtTwo`, `PaperLib.NumberField.cubicDihedralNewform`,
  `PaperLib.NumberField.cubicQuadFundDiscr`, `PaperLib.NumberField.cubicDiscrIndex`

## Main results

- `PaperLib.NumberField.not_isGalois_of_finrank_eq_three_of_discr_lt_zero`,
  `PaperLib.NumberField.exists_cubic_numberField_discr_pos_and_isGalois`
- `PaperLib.NumberField.isMultiplicative_normCoeff_one`,
  `PaperLib.NumberField.dedekindZetaCoeff_mul`,
  `PaperLib.NumberField.dedekindZetaCoeff_le_card_divisors_pow`,
  `PaperLib.NumberField.exists_dedekindZetaCoeff_le_rpow`
- `PaperLib.NumberField.eq_of_forall_divisor_sum_qExpansion_coeff`,
  `PaperLib.NumberField.dedekindZetaCoeff_prime_and_sq_trichotomy`
- `PaperLib.NumberField.exists_weightOne_dihedral_newform`,
  `PaperLib.NumberField.cubicDihedralNewform_unique`
- `PaperLib.NumberField.exists_int_qExpansion_coeff_cubicDihedralNewform`,
  `PaperLib.NumberField.isSelfDual_cubicDihedralNewform`,
  `PaperLib.NumberField.dedekindZeta_eq_riemannZeta_mul_L_cubicDihedralNewform`,
  `PaperLib.NumberField.dedekindZetaC_eq_riemannZeta_mul_L_cubicDihedralNewform`,
  `PaperLib.NumberField.L_cubicDihedralNewform_one_eq_residue`,
  `PaperLib.NumberField.L_cubicDihedralNewform_one_ne_zero`
- `PaperLib.NumberField.qExpansion_coeff_prime_sq_cubicDihedralNewform`,
  `PaperLib.NumberField.dedekindZetaCoeff_prime_sq_cubicDihedralNewform`,
  `PaperLib.NumberField.hasPureSatakeParameters_cubicDihedralNewform`,
  `PaperLib.NumberField.norm_qExpansion_coeff_cubicDihedralNewform_le_card_divisors`

## References

- E. Hecke (1927), *Zur Theorie der elliptischen Modulfunktionen*, Math. Ann. **97**, 210–242.
- T. Miyake (1989), *Modular Forms*, Springer, Theorem 4.8.2.
- J.-P. Serre (1977), *Modular forms of weight one and Galois representations*, in *Algebraic
  Number Fields* (ed. A. Fröhlich), Academic Press, pp. 193–268, §5.2.
- K. Chandrasekharan and A. Good (1983), *On the number of integral ideals in Galois extensions*,
  Monatsh. Math. **95**, 99–109.
-/

public section

open CongruenceSubgroup Filter IsDedekindDomain Matrix.SpecialLinearGroup Polynomial UpperHalfPlane
open scoped NumberField Topology

namespace PaperLib.NumberField

open _root_.NumberField

/-! ### Part 1A: Galois Signature Obstruction for Negative-Discriminant Cubic Fields -/

/-- Every Galois number field of odd degree over `ℚ` is totally real: odd degree forces at least
one real infinite place, and normality over `ℚ` identifies the complex image of every infinite
place with that real subfield. -/
theorem isTotallyReal_of_odd_finrank_of_isGalois (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) [IsGalois ℚ K] : IsTotallyReal K := by
  classical
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hr1_ne : InfinitePlace.nrRealPlaces K ≠ 0 := fun h0 ↦ by
    rw [h0, zero_add] at hsum
    exact Nat.not_even_iff_odd.mpr hodd ⟨InfinitePlace.nrComplexPlaces K, by omega⟩
  have hcard : 0 < Fintype.card {w : InfinitePlace K // w.IsReal} := by
    simpa [InfinitePlace.nrRealPlaces] using Nat.pos_of_ne_zero hr1_ne
  obtain ⟨⟨w₀, hw₀⟩⟩ := Fintype.card_pos_iff.mp hcard
  refine IsTotallyReal.mk fun w ↦ ?_
  let e₀ := w₀.embedding.toRatAlgHom.equivFieldRange
  have : Normal ℚ w₀.embedding.toRatAlgHom.fieldRange := Normal.of_algEquiv e₀
  have hrange : (w.embedding.toRatAlgHom.comp e₀.symm.toAlgHom).fieldRange =
      w₀.embedding.toRatAlgHom.fieldRange :=
    AlgHom.fieldRange_of_normal _
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  ext x
  obtain ⟨y, hy⟩ : w.embedding x ∈ w₀.embedding.toRatAlgHom.fieldRange := by
    rw [← hrange]
    exact ⟨e₀ x, by change w.embedding (e₀.symm (e₀ x)) = w.embedding x; rw [e₀.symm_apply_apply]⟩
  have hreal0 := RingHom.congr_fun
    (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw₀)) y
  simpa [ComplexEmbedding.conjugate_coe_eq, ← hy] using hreal0

/-- Every Galois number field of odd degree over `ℚ` has strictly positive discriminant. -/
theorem discr_pos_of_odd_finrank_of_isGalois (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) [IsGalois ℚ K] : 0 < NumberField.discr K := by
  have : IsTotallyReal K := isTotallyReal_of_odd_finrank_of_isGalois K hodd
  have hsign := NumberField.sign_discr K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero] at hsign
  exact Int.sign_eq_one_iff_pos.mp hsign

/-- Every Galois cubic number field over `ℚ` has strictly positive discriminant. -/
theorem discr_pos_of_finrank_eq_three_of_isGalois (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) [IsGalois ℚ K] : 0 < NumberField.discr K :=
  discr_pos_of_odd_finrank_of_isGalois K (by rw [hdeg]; exact ⟨1, rfl⟩)

/-- **Automatic non-normality of negative-discriminant cubic number fields**: if `[K : ℚ] = 3` and
`NumberField.discr K < 0`, then `K` is not Galois over `ℚ`. -/
theorem not_isGalois_of_finrank_eq_three_of_discr_lt_zero (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) : ¬ IsGalois ℚ K :=
  fun _ ↦ not_lt_of_gt (discr_pos_of_finrank_eq_three_of_isGalois K hdeg) hdisc

/-! ### Part 1B: Positive-Discriminant Galois Cubic Sharpness Witness -/

/-- `X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]` is irreducible over `ℚ` (it has no root modulo `2`). -/
theorem irreducible_cubicRealSeven_poly :
    Irreducible (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) := by
  have h := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    (g := (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X])) (by monicity!) (by compute_degree!) fun m hm ↦ by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_one, eval_ofNat] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa using h

local instance instFactIrreducibleCubicRealSeven :
    Fact (Irreducible (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])) :=
  ⟨irreducible_cubicRealSeven_poly⟩

/-- **Sharpness of `discr K < 0` in `not_isGalois_of_finrank_eq_three_of_discr_lt_zero`**: there
exists a cubic number field with strictly positive discriminant that is Galois over `ℚ` (realized
explicitly by `AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])`). -/
theorem exists_cubic_numberField_discr_pos_and_isGalois :
    ∃ K : Type, ∃ (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 3 ∧ 0 < NumberField.discr K ∧ IsGalois ℚ K := by
  have hne : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) ≠ 0 := irreducible_cubicRealSeven_poly.ne_zero
  have : CharZero (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])) :=
    Algebra.charZero_of_charZero ℚ _
  have : FiniteDimensional ℚ (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])) :=
    (AdjoinRoot.powerBasis hne).finite
  have hnf : NumberField (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])) := ⟨⟩
  have hdeg : Module.finrank ℚ (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])) = 3 := by
    rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim]
    compute_degree!
  let α : AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) :=
    AdjoinRoot.root (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])
  have hα : α ^ 3 + α ^ 2 - 2 * α - 1 = 0 := by
    have h := AdjoinRoot.eval₂_root (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])
    simpa only [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_ofNat, eval₂_X, eval₂_one]
      using h
  have hfac : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).map
      (algebraMap ℚ (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]))) =
      (X - C α) * (X - C (α ^ 2 - 2)) * (X - C (-α ^ 2 - α + 1)) := by
    have hc2 : α + (α ^ 2 - 2) + (-α ^ 2 - α + 1) = -1 := by ring
    have hc1 : α * (α ^ 2 - 2) + α * (-α ^ 2 - α + 1) + (α ^ 2 - 2) * (-α ^ 2 - α + 1) = -2 := by
      linear_combination -α * hα
    have hc0 : α * (α ^ 2 - 2) * (-α ^ 2 - α + 1) = 1 := by
      linear_combination (1 - α ^ 2) * hα
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_ofNat, map_X, Polynomial.map_one]
    calc
      (X ^ 3 + X ^ 2 - 2 * X - 1 : (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]))[X])
        = X ^ 3 - C (α + (α ^ 2 - 2) + (-α ^ 2 - α + 1)) * X ^ 2 +
            C (α * (α ^ 2 - 2) + α * (-α ^ 2 - α + 1) +
              (α ^ 2 - 2) * (-α ^ 2 - α + 1)) * X -
            C (α * (α ^ 2 - 2) * (-α ^ 2 - α + 1)) := by
          rw [hc2, hc1, hc0]; simp only [map_neg, map_one, map_ofNat]; ring
      _ = (X - C α) * (X - C (α ^ 2 - 2)) * (X - C (-α ^ 2 - α + 1)) := by
          simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring
  have hsplit : Splits ((X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).map
      (algebraMap ℚ (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])))) := by
    rw [hfac]
    exact Splits.mul (Splits.mul (Splits.X_sub_C _) (Splits.X_sub_C _)) (Splits.X_sub_C _)
  have : IsDomain (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])) := Field.isDomain
  have hroot : α ∈ (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).rootSet
      (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])) := by
    rw [mem_rootSet_of_ne hne, aeval_def]
    exact AdjoinRoot.eval₂_root _
  have hadj : Algebra.adjoin ℚ (((X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]).rootSet
      (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]))) : Set _) = ⊤ :=
    top_unique ((AdjoinRoot.adjoinRoot_eq_top).symm.trans_le
      (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hroot)))
  have hsf : Polynomial.IsSplittingField ℚ
      (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]))
      (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) := ⟨hsplit, hadj⟩
  have hgal : IsGalois ℚ (AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X])) :=
    @IsGalois.of_separable_splitting_field ℚ _ _ _ _ _ hsf
      irreducible_cubicRealSeven_poly.separable
  exact ⟨AdjoinRoot (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]), inferInstance, hnf, hdeg,
    @discr_pos_of_finrank_eq_three_of_isGalois _ _ hnf hdeg hgal, hgal⟩

/-! ### Part 1C: Concrete Negative-Discriminant Cubic Witness `ℚ(∛2)` -/

local instance instFactIrreducibleXPowThreeSubTwo :
    Fact (Irreducible (X ^ 3 - 2 : ℚ[X])) :=
  ⟨TauCeti.irreducible_X_pow_three_sub_two⟩

/-- `AdjoinRoot (X ^ 3 - 2 : ℚ[X])` has degree `3` over `ℚ`. -/
theorem finrank_adjoinRoot_X_pow_three_sub_two :
    let _ : Fact (Irreducible (X ^ 3 - 2 : ℚ[X])) := ⟨TauCeti.irreducible_X_pow_three_sub_two⟩
    Module.finrank ℚ (AdjoinRoot (X ^ 3 - 2 : ℚ[X])) = 3 := by
  dsimp only
  have hf : (X ^ 3 - 2 : ℚ[X]) ≠ 0 := TauCeti.irreducible_X_pow_three_sub_two.ne_zero
  rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim]
  compute_degree!

/-- The pure cubic number field `ℚ(∛2) := AdjoinRoot (X ^ 3 - 2 : ℚ[X])`. -/
@[expose] def CubicCbrtTwo : Type :=
  AdjoinRoot (X ^ 3 - 2 : ℚ[X])

/-- `CubicCbrtTwo` is a field. -/
noncomputable instance instFieldCubicCbrtTwo : Field CubicCbrtTwo :=
  inferInstanceAs (Field (AdjoinRoot (X ^ 3 - 2 : ℚ[X])))

/-- `CubicCbrtTwo` is a `ℚ`-algebra. -/
noncomputable instance instAlgebraRatCubicCbrtTwo : Algebra ℚ CubicCbrtTwo :=
  inferInstanceAs (Algebra ℚ (AdjoinRoot (X ^ 3 - 2 : ℚ[X])))

/-- `CubicCbrtTwo` is a number field. -/
instance instNumberFieldCubicCbrtTwo : NumberField CubicCbrtTwo :=
  let h : NumberField (AdjoinRoot (X ^ 3 - 2 : ℚ[X])) := by
    have hf : (X ^ 3 - 2 : ℚ[X]) ≠ 0 := TauCeti.irreducible_X_pow_three_sub_two.ne_zero
    have : CharZero (AdjoinRoot (X ^ 3 - 2 : ℚ[X])) := Algebra.charZero_of_charZero ℚ _
    have : FiniteDimensional ℚ (AdjoinRoot (X ^ 3 - 2 : ℚ[X])) := (AdjoinRoot.powerBasis hf).finite
    exact ⟨⟩
  h

/-- The degree of `CubicCbrtTwo` over `ℚ` is `3`. -/
@[simp]
theorem finrank_cubicCbrtTwo : Module.finrank ℚ CubicCbrtTwo = 3 :=
  finrank_adjoinRoot_X_pow_three_sub_two

/-- `CubicCbrtTwo` has strictly negative discriminant: `X ^ 3 - 2` admits at most one real root by
strict monotonicity of `x ↦ x ^ 3` on `ℝ`, forcing `(r₁, r₂) = (1, 1)` and `sign_discr = -1`. -/
theorem discr_cubicCbrtTwo_lt_zero : NumberField.discr CubicCbrtTwo < 0 := by
  classical
  set α : CubicCbrtTwo := AdjoinRoot.root (X ^ 3 - 2 : ℚ[X])
  have hα : α ^ 3 = 2 := by
    have h := AdjoinRoot.eval₂_root (X ^ 3 - 2 : ℚ[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_ofNat] at h
    exact sub_eq_zero.mp h
  have hsub : Subsingleton {w : InfinitePlace CubicCbrtTwo // w.IsReal} := by
    refine ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ Subtype.ext ?_⟩
    change w₁ = w₂
    have hr₁ : ((w₁.embedding α).re : ℂ) = w₁.embedding α :=
      Complex.conj_eq_iff_re.mp
        (RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw₁)) α)
    have hr₂ : ((w₂.embedding α).re : ℂ) = w₂.embedding α :=
      Complex.conj_eq_iff_re.mp
        (RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw₂)) α)
    have hc₁ : (w₁.embedding α).re ^ 3 = (2 : ℝ) := by
      have h : (((w₁.embedding α).re : ℂ) ^ 3) = (2 : ℂ) := by rw [hr₁, ← map_pow, hα, map_ofNat]
      exact_mod_cast h
    have hc₂ : (w₂.embedding α).re ^ 3 = (2 : ℝ) := by
      have h : (((w₂.embedding α).re : ℂ) ^ 3) = (2 : ℂ) := by rw [hr₂, ← map_pow, hα, map_ofNat]
      exact_mod_cast h
    have hre_eq : (w₁.embedding α).re = (w₂.embedding α).re :=
      (Odd.strictMono_pow (n := 3) ⟨1, rfl⟩).injective (hc₁.trans hc₂.symm)
    have hα_eq : w₁.embedding α = w₂.embedding α := by rw [← hr₁, ← hr₂, hre_eq]
    have hemb_eq : w₁.embedding = w₂.embedding := by
      have halg : w₁.embedding.toRatAlgHom = w₂.embedding.toRatAlgHom :=
        AdjoinRoot.algHom_ext hα_eq
      ext x; exact DFunLike.congr_fun halg x
    rw [← InfinitePlace.mk_embedding w₁, ← InfinitePlace.mk_embedding w₂, hemb_eq]
  have hr1_le : InfinitePlace.nrRealPlaces CubicCbrtTwo ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank CubicCbrtTwo
  rw [finrank_cubicCbrtTwo] at hsum
  have hr2_eq : InfinitePlace.nrComplexPlaces CubicCbrtTwo = 1 := by omega
  have hsign := NumberField.sign_discr CubicCbrtTwo
  rw [hr2_eq, pow_one] at hsign
  rcases lt_trichotomy (NumberField.discr CubicCbrtTwo) 0 with hlt | heq | hgt
  · exact hlt
  · exact absurd heq (NumberField.discr_ne_zero CubicCbrtTwo)
  · rw [Int.sign_eq_one_of_pos hgt] at hsign
    norm_num at hsign

/-- `AdjoinRoot (X ^ 3 - 2 : ℚ[X])` has strictly negative discriminant. -/
theorem discr_adjoinRoot_X_pow_three_sub_two_lt_zero :
    let _ : Fact (Irreducible (X ^ 3 - 2 : ℚ[X])) := ⟨TauCeti.irreducible_X_pow_three_sub_two⟩
    let _ : NumberField (AdjoinRoot (X ^ 3 - 2 : ℚ[X])) := instNumberFieldCubicCbrtTwo
    NumberField.discr (AdjoinRoot (X ^ 3 - 2 : ℚ[X])) < 0 :=
  discr_cubicCbrtTwo_lt_zero

/-- `CubicCbrtTwo` is not Galois over `ℚ`. -/
theorem not_isGalois_cubicCbrtTwo : ¬ IsGalois ℚ CubicCbrtTwo :=
  not_isGalois_of_finrank_eq_three_of_discr_lt_zero CubicCbrtTwo
    finrank_cubicCbrtTwo discr_cubicCbrtTwo_lt_zero

/-- `AdjoinRoot (X ^ 3 - 2 : ℚ[X])` is not Galois over `ℚ`. -/
theorem not_isGalois_adjoinRoot_X_pow_three_sub_two :
    let _ : Fact (Irreducible (X ^ 3 - 2 : ℚ[X])) := ⟨TauCeti.irreducible_X_pow_three_sub_two⟩
    ¬ IsGalois ℚ (AdjoinRoot (X ^ 3 - 2 : ℚ[X])) :=
  not_isGalois_cubicCbrtTwo

/-! ### Part 1D: Multiplicativity and Chandrasekharan–Good Divisor Bound for `dedekindZetaCoeff` -/

/-- The regrouped trivial ideal arithmetic function `TauCeti.normCoeff K 1` is multiplicative for
every number field `K`. -/
theorem isMultiplicative_normCoeff_one (K : Type*) [Field K] [NumberField K] :
    (TauCeti.normCoeff K 1 : ArithmeticFunction ℂ).IsMultiplicative :=
  TauCeti.IdealArithmeticFunction.isMultiplicative_one.normCoeff

/-- The unit ideal is the unique integral ideal of absolute norm `1`. -/
@[simp]
theorem dedekindZetaCoeff_one (K : Type*) [Field K] [NumberField K] :
    TauCeti.dedekindZetaCoeff K 1 = 1 := by
  have h := (isMultiplicative_normCoeff_one K).map_one
  rw [TauCeti.normCoeff_one_apply, ite_eq_right one_ne_zero] at h
  exact_mod_cast h

/-- **Multiplicativity of `dedekindZetaCoeff`**: for coprime positive integers `m, n ≥ 1`,
`dedekindZetaCoeff K (m * n) = dedekindZetaCoeff K m * dedekindZetaCoeff K n`. -/
theorem dedekindZetaCoeff_mul (K : Type*) [Field K] [NumberField K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m.Coprime n) :
    TauCeti.dedekindZetaCoeff K (m * n) =
      TauCeti.dedekindZetaCoeff K m * TauCeti.dedekindZetaCoeff K n := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  have h := (isMultiplicative_normCoeff_one K).map_mul_of_coprime hmn
  rw [TauCeti.normCoeff_one_apply, ite_eq_right hmn0,
    TauCeti.normCoeff_one_apply, ite_eq_right hm0,
    TauCeti.normCoeff_one_apply, ite_eq_right hn0, ← Nat.cast_mul] at h
  exact_mod_cast h

section LocalFactors

open TauCeti.IdealArithmeticFunction

private theorem norm_localArithmeticFactor_one_le_one {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    ‖localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P m‖ ≤ 1 := by
  by_cases hm : ∃ e : ℕ, Ideal.absNorm P.asIdeal ^ e = m
  · obtain ⟨e, rfl⟩ := hm; rw [localArithmeticFactor_apply_pow]; simp
  · rw [localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq _ P hm]; simp

private theorem norm_prod_localArithmeticFactor_one_prime_pow_le {K : Type*} [Field K]
    [NumberField K] {p : ℕ} (hp : p.Prime) (S : Finset (HeightOneSpectrum (𝓞 K))) {r j : ℕ}
    (hjr : j ≤ r) :
    ‖(∏ P ∈ S, localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P) (p ^ j)‖ ≤
      ((r + 1) ^ S.card : ℝ) := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  | insert P S hPS ih =>
    rw [Finset.prod_insert hPS, Finset.card_insert_of_notMem hPS, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun a b ↦ localArithmeticFactor 1 P a * (∏ Q ∈ S, localArithmeticFactor 1 Q) b),
      Nat.sum_divisors_prime_pow hp]
    calc
      ‖∑ i ∈ Finset.range (j + 1),
          localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P (p ^ i) *
            (∏ Q ∈ S, localArithmeticFactor 1 Q) (p ^ j / p ^ i)‖
        ≤ ∑ i ∈ Finset.range (j + 1),
            ‖localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P (p ^ i) *
              (∏ Q ∈ S, localArithmeticFactor 1 Q) (p ^ j / p ^ i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (j + 1), ((r + 1) ^ S.card : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Nat.pow_div hij hp.pos, norm_mul, ← one_mul ((r + 1 : ℝ) ^ S.card)]
            gcongr
            · exact norm_localArithmeticFactor_one_le_one P (p ^ i)
            · exact ih ((Nat.sub_le j i).trans hjr)
      _ = ((j + 1 : ℕ) : ℝ) * ((r + 1) ^ S.card : ℝ) := by simp
      _ ≤ ((r : ℝ) + 1) * ((r + 1) ^ S.card : ℝ) := by push_cast; gcongr
      _ = ((r + 1) ^ (S.card + 1) : ℝ) := (pow_succ' ((r : ℝ) + 1) S.card).symm

/-- Helper finset of height-one primes of `𝓞 K` lying above a rational prime `p`. -/
private noncomputable def heightOnePrimesAbove (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (TauCeti.primesDividing K (p : ℤ) (Int.natCast_ne_zero.mpr hp.ne_zero)).filter
    (fun 𝔮 ↦ TauCeti.rationalPrimeBelow 𝔮 = p)

private theorem mem_heightOnePrimesAbove_iff {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ heightOnePrimesAbove K hp ↔ TauCeti.rationalPrimeBelow P = p := by
  simp only [heightOnePrimesAbove, Finset.mem_filter, TauCeti.mem_primesDividing,
    and_iff_right_iff_imp]
  intro heq; rw [heq]

private theorem mem_heightOnePrimesAbove_of_natCast_mem {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 K)) (hP : (p : 𝓞 K) ∈ P.asIdeal) :
    P ∈ heightOnePrimesAbove K hp := by
  have hdvd : TauCeti.rationalPrimeBelow P ∣ p := Int.natCast_dvd_natCast.mp
    ((P.intCast_mem_asIdeal_iff (p : ℤ)).mp (by simpa using hP))
  exact (mem_heightOnePrimesAbove_iff hp P).mpr
    ((Nat.prime_dvd_prime_iff_eq (TauCeti.prime_rationalPrimeBelow P) hp).mp hdvd)

/-- **Chandrasekharan–Good divisor bound for `dedekindZetaCoeff`**: for every number field `K` and
every integer `n ≥ 1`, `dedekindZetaCoeff K n ≤ (n.divisors.card) ^ [K : ℚ]`. -/
theorem dedekindZetaCoeff_le_card_divisors_pow (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.dedekindZetaCoeff K n ≤ (n.divisors.card) ^ (Module.finrank ℚ K) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p r hp =>
    let T := heightOnePrimesAbove K hp
    have hT_card : T.card ≤ Module.finrank ℚ K :=
      TauCeti.card_filter_rationalPrimeBelow_le_finrank _ p
    have hcoeff := normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
      (K := K) isMultiplicative_one hp T (mem_heightOnePrimesAbove_of_natCast_mem hp) r
    rw [TauCeti.normCoeff_one_apply, ite_eq_right (pow_ne_zero r hp.ne_zero)] at hcoeff
    have hnorm : (TauCeti.dedekindZetaCoeff K (p ^ r) : ℝ) ≤ ((r + 1) ^ T.card : ℝ) := by
      have h1 := norm_prod_localArithmeticFactor_one_prime_pow_le hp T (le_refl r)
      rwa [← hcoeff, Complex.norm_natCast] at h1
    have hnat : TauCeti.dedekindZetaCoeff K (p ^ r) ≤ (r + 1) ^ T.card := by exact_mod_cast hnorm
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    exact hnat.trans (Nat.pow_le_pow_right (Nat.succ_pos r) hT_card)
  | coprime a b _ _ hab iha ihb =>
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
    rw [dedekindZetaCoeff_mul K ha1 hb1 hab, hab.card_divisors_mul, mul_pow]
    exact Nat.mul_le_mul (iha ha1) (ihb hb1)

/-- **Sub-polynomial growth of `dedekindZetaCoeff`**: for every number field `K` and every `ε > 0`,
there exists `C > 0` such that `dedekindZetaCoeff K n ≤ C * n ^ ε` for all `n ≥ 1`. -/
theorem exists_dedekindZetaCoeff_le_rpow (K : Type*) [Field K] [NumberField K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (TauCeti.dedekindZetaCoeff K n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set d := Module.finrank ℚ K
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := TauCeti.exists_pos_card_divisors_le_rpow (div_pos hε hd_real)
  refine ⟨C₀ ^ d, pow_pos hC₀_pos d, fun n hn ↦ ?_⟩
  have h1 : (TauCeti.dedekindZetaCoeff K n : ℝ) ≤ (n.divisors.card : ℝ) ^ d := by
    exact_mod_cast dedekindZetaCoeff_le_card_divisors_pow K hn
  calc
    (TauCeti.dedekindZetaCoeff K n : ℝ) ≤ (n.divisors.card : ℝ) ^ d := h1
    _ ≤ (C₀ * (n : ℝ) ^ (ε / d)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) (hC₀ n) d
    _ = C₀ ^ d * (n : ℝ) ^ ε := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / d)) d,
        ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ ε hd_real.ne']

/-! ### Part 1E: Divisor-Sum Newform Uniqueness & Unramified Cubic Prime Splitting -/

/-- **Divisor-sum uniqueness for newforms**: if two newforms `f₁, f₂ : Newform N k` have the same
divisor sums `∑_{d ∣ n} a_d` for every `n ≥ 1`, then `f₁ = f₂`. -/
theorem eq_of_forall_divisor_sum_qExpansion_coeff {N : ℕ} [NeZero N] {k : ℤ}
    {f₁ f₂ : HeckeRing.GL2.Newform N k}
    (h : ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ n.divisors, (qExpansion 1 f₁.toCuspForm).coeff d =
        ∑ d ∈ n.divisors, (qExpansion 1 f₂.toCuspForm).coeff d) :
    f₁ = f₂ := by
  have hcoeff : ∀ n : ℕ, 1 ≤ n →
      (qExpansion 1 f₁.toCuspForm).coeff n = (qExpansion 1 f₂.toCuspForm).coeff n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      have hsum := h n hn
      rw [← Nat.cons_self_properDivisors (Nat.one_le_iff_ne_zero.mp hn),
        Finset.sum_cons, Finset.sum_cons] at hsum
      have hprop : ∑ d ∈ n.properDivisors, (qExpansion 1 f₁.toCuspForm).coeff d =
          ∑ d ∈ n.properDivisors, (qExpansion 1 f₂.toCuspForm).coeff d :=
        Finset.sum_congr rfl fun d hd ↦ by
          obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
          exact ih d hdlt (Nat.pos_of_dvd_of_pos hdvd hn)
      rw [hprop] at hsum
      exact add_right_cancel hsum
  exact HeckeRing.GL2.Newform.injective_qExpansion_coeff_pnat
    (funext fun m ↦ hcoeff m.val m.pos)

private theorem sum_ramification_inertia_heightOnePrimesAbove (K : Type*) [Field K]
    [NumberField K] {p : ℕ} (hp : p.Prime) :
    ∑ P ∈ heightOnePrimesAbove K hp,
      P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ = Module.finrank ℚ K := by
  classical
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal hp0
  rw [← NumberField.RingOfIntegers.rank K,
    ← Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)]
  let S : Finset (Ideal (𝓞 K)) := ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).toFinset
  rw [show (∑ q : (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K),
        q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) =
      ∑ Q ∈ S, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ from
    Finset.sum_bij (fun q _ ↦ q.1) (fun q _ ↦ Set.mem_toFinset.mpr q.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun Q hQ ↦ ⟨⟨Q, Set.mem_toFinset.mp hQ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)]
  refine Finset.sum_bij (fun P _ ↦ P.asIdeal) ?_ (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)
    ?_ (fun _ _ ↦ rfl)
  · intro P hP
    exact Set.mem_toFinset.mpr ⟨P.isPrime, ⟨by
      rw [TauCeti.under_eq_span_rationalPrimeBelow, (mem_heightOnePrimesAbove_iff hp P).mp hP]⟩⟩
  · intro Q hQ
    obtain ⟨hQp, hQover⟩ := Set.mem_toFinset.mp hQ
    let _ := hQp; let _ := hQover
    let P : HeightOneSpectrum (𝓞 K) := TauCeti.NumberField.heightOneSpectrumOfLiesOver p Q
    refine ⟨P, mem_heightOnePrimesAbove_of_natCast_mem hp P ?_,
      TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal p Q⟩
    rw [TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal]
    have hp_mem : (p : ℤ) ∈ Ideal.under ℤ Q := by
      rw [← hQover.over]; exact Ideal.mem_span_singleton_self (p : ℤ)
    simpa using hp_mem

/-- At any prime `p` dividing `|discr K|` in a cubic number field `K`, at most `2` prime ideals lie
over `p`, so `dedekindZetaCoeff K p ≤ 2`. -/
theorem dedekindZetaCoeff_prime_le_two_of_dvd_natAbs_discr (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) {p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ (NumberField.discr K).natAbs) :
    TauCeti.dedekindZetaCoeff K p ≤ 2 := by
  classical
  set T := heightOnePrimesAbove K hp
  have hsum := sum_ramification_inertia_heightOnePrimesAbove K hp
  rw [hdeg] at hsum
  have hnot_unram : ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
    (NumberField.mem_ramifiedPrimes_iff.mp
      ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mpr
        (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpdvd)))).2
  have hex_gt1 : ∃ P ∈ T, 1 < P.asIdeal.ramificationIdx ℤ := by
    by_contra! hall
    apply hnot_unram
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro Q hQp hQover
    have : Fact p.Prime := ⟨hp⟩
    let P : HeightOneSpectrum (𝓞 K) := TauCeti.NumberField.heightOneSpectrumOfLiesOver p Q
    have hPT : P ∈ T := by
      refine mem_heightOnePrimesAbove_of_natCast_mem hp P ?_
      rw [TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal]
      have hp_mem : (p : ℤ) ∈ Ideal.under ℤ Q := by
        rw [← hQover.over]; exact Ideal.mem_span_singleton_self (p : ℤ)
      simpa using hp_mem
    have hle1 := hall P hPT
    rw [TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal] at hle1
    have := Ideal.ramificationIdx_pos ℤ Q; omega
  obtain ⟨P₀, hP₀T, hP₀_gt⟩ := hex_gt1
  have hT_le2 : T.card ≤ 2 := by
    have h1 : T.card + 1 ≤ ∑ P ∈ T, P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ := by
      rw [← Finset.sum_erase_add _ _ hP₀T, ← Finset.card_erase_add_one hP₀T]
      have hterm0 : 2 ≤ P₀.asIdeal.ramificationIdx ℤ * P₀.asIdeal.inertiaDeg ℤ := by
        have := Ideal.inertiaDeg_pos P₀.asIdeal ℤ; nlinarith
      have hrest : (T.erase P₀).card ≤
          ∑ P ∈ T.erase P₀, P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun P _ ↦ Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (Ideal.ramificationIdx_pos ℤ P.asIdeal).ne'
            (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne')
      omega
    change ∑ P ∈ T, P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ = 3 at hsum; omega
  have hcoeff := normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
    (K := K) isMultiplicative_one hp T (mem_heightOnePrimesAbove_of_natCast_mem hp) 1
  rw [pow_one, TauCeti.normCoeff_one_apply, ite_eq_right hp.ne_zero] at hcoeff
  have hprod_p : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      ‖(∏ P ∈ S, localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P) p‖ ≤
        (S.card : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [hp.ne_one]
    | insert P S hPS ih =>
      rw [Finset.prod_insert hPS, Finset.card_insert_of_notMem hPS, Nat.cast_add, Nat.cast_one,
        ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
          (fun a b ↦ localArithmeticFactor 1 P a * (∏ Q ∈ S, localArithmeticFactor 1 Q) b),
        hp.divisors, Finset.sum_insert (Finset.notMem_singleton.mpr hp.ne_one.symm),
        Finset.sum_singleton, Nat.div_one, Nat.div_self hp.pos]
      have hP1 : localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P 1 = 1 := by
        simpa using localArithmeticFactor_apply_pow (1 : TauCeti.IdealArithmeticFunction K) P 0
      have hS1 : (∏ Q ∈ S, localArithmeticFactor
          (1 : TauCeti.IdealArithmeticFunction K) Q) 1 = 1 :=
        (Finset.prod_induction _ (fun g : ArithmeticFunction ℂ ↦ g.IsMultiplicative)
          (fun _ _ hf hg ↦ hf.mul hg) ArithmeticFunction.isMultiplicative_one
          (fun Q _ ↦ isMultiplicative_localArithmeticFactor rfl Q)).map_one
      rw [hP1, one_mul, hS1, mul_one]
      exact (norm_add_le _ _).trans (add_le_add ih (norm_localArithmeticFactor_one_le_one P p))
  have hreal : (TauCeti.dedekindZetaCoeff K p : ℝ) ≤ (T.card : ℝ) := by
    have h1 := hprod_p T; rwa [← hcoeff, Complex.norm_natCast] at h1
  exact (by exact_mod_cast hreal : TauCeti.dedekindZetaCoeff K p ≤ T.card).trans hT_le2

/-- **Unramified prime splitting trichotomy in a cubic number field**: for every cubic number field
`K` (`[K : ℚ] = 3`) and every rational prime `p` not dividing `|discr K|`, the pair of Dedekind
zeta coefficients `(dedekindZetaCoeff K p, dedekindZetaCoeff K (p ^ 2))` is `(3, 6)` (totally
split), `(1, 2)` (splitting `(1, 2)`), or `(0, 0)` (inert). -/
theorem dedekindZetaCoeff_prime_and_sq_trichotomy (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) {p : ℕ} (hp : p.Prime)
    (hpdisc : ¬ p ∣ (NumberField.discr K).natAbs) :
    (TauCeti.dedekindZetaCoeff K p = 3 ∧ TauCeti.dedekindZetaCoeff K (p ^ 2) = 6) ∨
      (TauCeti.dedekindZetaCoeff K p = 1 ∧ TauCeti.dedekindZetaCoeff K (p ^ 2) = 2) ∨
      (TauCeti.dedekindZetaCoeff K p = 0 ∧ TauCeti.dedekindZetaCoeff K (p ^ 2) = 0) := by
  classical
  set T := heightOnePrimesAbove K hp
  have hunram : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
    (NumberField.coprime_natAbs_discr_iff_isUnramifiedIn hp).mp
      (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hpdisc))
  have he1 : ∀ P ∈ T, P.asIdeal.ramificationIdx ℤ = 1 := fun P hP ↦
    (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunram) P.asIdeal
      ⟨by rw [TauCeti.under_eq_span_rationalPrimeBelow, (mem_heightOnePrimesAbove_iff hp P).mp hP]⟩
  have hsum_f : ∑ P ∈ T, P.asIdeal.inertiaDeg ℤ = 3 := by
    have hsum := sum_ramification_inertia_heightOnePrimesAbove K hp
    rw [hdeg] at hsum; rw [← hsum]
    exact Finset.sum_congr rfl fun P hP ↦ by rw [he1 P hP, one_mul]
  have hnorm_P : ∀ P ∈ T, Ideal.absNorm P.asIdeal = p ^ P.asIdeal.inertiaDeg ℤ := fun P hP ↦ by
    rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, (mem_heightOnePrimesAbove_iff hp P).mp hP]
  have hf_pos : ∀ P ∈ T, 1 ≤ P.asIdeal.inertiaDeg ℤ := fun P _ ↦ Ideal.inertiaDeg_pos P.asIdeal ℤ
  have hcard_bounds : 1 ≤ T.card ∧ T.card ≤ 3 := by
    have hle : T.card ≤ ∑ P ∈ T, P.asIdeal.inertiaDeg ℤ := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun P hP ↦ hf_pos P hP
    have hne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum_f; omega
    exact ⟨Finset.card_pos.mpr hne, by omega⟩
  have hcoeff1 := normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
    (K := K) isMultiplicative_one hp T (mem_heightOnePrimesAbove_of_natCast_mem hp) 1
  have hcoeff2 := normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
    (K := K) isMultiplicative_one hp T (mem_heightOnePrimesAbove_of_natCast_mem hp) 2
  rw [pow_one, TauCeti.normCoeff_one_apply, ite_eq_right hp.ne_zero] at hcoeff1
  rw [TauCeti.normCoeff_one_apply, ite_eq_right (pow_ne_zero 2 hp.ne_zero)] at hcoeff2
  have hcases : T.card = 3 ∨ T.card = 2 ∨ T.card = 1 := by omega
  rcases hcases with hcard3 | hcard2 | hcard1
  · left
    obtain ⟨P₁, P₂, P₃, h12, h13, h23, hT⟩ := Finset.card_eq_three.mp hcard3
    have hP₁ : P₁ ∈ T := hT ▸ by simp
    have hP₂ : P₂ ∈ T := hT ▸ by simp
    have hP₃ : P₃ ∈ T := hT ▸ by simp
    rw [hT, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsum_f
    have := hf_pos P₁ hP₁; have := hf_pos P₂ hP₂; have := hf_pos P₃ hP₃
    have hN1 : Ideal.absNorm P₁.asIdeal = p := by
      rw [hnorm_P P₁ hP₁, show P₁.asIdeal.inertiaDeg ℤ = 1 by omega, pow_one]
    have hN2 : Ideal.absNorm P₂.asIdeal = p := by
      rw [hnorm_P P₂ hP₂, show P₂.asIdeal.inertiaDeg ℤ = 1 by omega, pow_one]
    have hN3 : Ideal.absNorm P₃.asIdeal = p := by
      rw [hnorm_P P₃ hP₃, show P₃.asIdeal.inertiaDeg ℤ = 1 by omega, pow_one]
    rw [hT, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, ← mul_assoc]
      at hcoeff1 hcoeff2
    have eval_three (k : ℕ) :
        ((localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P₁ *
          localArithmeticFactor 1 P₂) * localArithmeticFactor 1 P₃) (p ^ k) =
        ∑ i ∈ Finset.range (k + 1), ((i + 1 : ℕ) : ℂ) := by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (fun a b ↦ (localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P₁ *
          localArithmeticFactor 1 P₂) a * localArithmeticFactor 1 P₃ b),
        Nat.sum_divisors_prime_pow hp]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos,
        localArithmeticFactor_one_mul_apply_pow hN1 hN2 i,
        localArithmeticFactor_one_apply_pow hN3 (k - i), mul_one]
      push_cast; rfl
    have hc1 := hcoeff1.trans (by simpa using eval_three 1)
    have hc2 := hcoeff2.trans (eval_three 2)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hc1 hc2
    exact ⟨by exact_mod_cast hc1, by exact_mod_cast hc2⟩
  · right; left
    obtain ⟨P₁, P₂, h12, hT⟩ := Finset.card_eq_two.mp hcard2
    have hP₁ : P₁ ∈ T := hT ▸ by simp
    have hP₂ : P₂ ∈ T := hT ▸ by simp
    rw [hT, Finset.sum_pair h12] at hsum_f
    have := hf_pos P₁ hP₁; have := hf_pos P₂ hP₂
    obtain ⟨Q₁, Q₂, hprodQ, hNQ1, hNQ2⟩ : ∃ Q₁ Q₂ : HeightOneSpectrum (𝓞 K),
        (∏ P ∈ T, localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P) =
          localArithmeticFactor 1 Q₁ * localArithmeticFactor 1 Q₂ ∧
        Ideal.absNorm Q₁.asIdeal = p ∧ Ideal.absNorm Q₂.asIdeal = p ^ 2 := by
      have hor : (P₁.asIdeal.inertiaDeg ℤ = 1 ∧ P₂.asIdeal.inertiaDeg ℤ = 2) ∨
          (P₁.asIdeal.inertiaDeg ℤ = 2 ∧ P₂.asIdeal.inertiaDeg ℤ = 1) := by omega
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨P₁, P₂, by rw [hT, Finset.prod_pair h12],
          by rw [hnorm_P P₁ hP₁, h1, pow_one], by rw [hnorm_P P₂ hP₂, h2]⟩
      · exact ⟨P₂, P₁, by rw [hT, Finset.prod_pair h12, mul_comm],
          by rw [hnorm_P P₂ hP₂, h2, pow_one], by rw [hnorm_P P₁ hP₁, h1]⟩
    rw [hprodQ] at hcoeff1 hcoeff2
    have hQ1_1 : localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) Q₁ 1 = 1 := by
      simpa using localArithmeticFactor_one_apply_pow hNQ1 0
    have hQ1_p : localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) Q₁ p = 1 := by
      simpa using localArithmeticFactor_one_apply_pow hNQ1 1
    have hQ1_p2 : localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) Q₁ (p ^ 2) = 1 :=
      localArithmeticFactor_one_apply_pow hNQ1 2
    have hQ2_1 : localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) Q₂ 1 = 1 := by
      simpa using localArithmeticFactor_one_apply_pow hNQ2 0
    have hQ2_p : localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) Q₂ p = 0 := by
      refine localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq _ Q₂ ?_
      rintro ⟨n, hn⟩; rw [hNQ2, ← pow_mul] at hn
      have := (Nat.pow_right_injective hp.two_le) (hn.trans (pow_one p).symm)
      omega
    have hQ2_p2 : localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) Q₂ (p ^ 2) = 1 := by
      simpa using localArithmeticFactor_one_apply_pow hNQ2 1
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun a b ↦ localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) Q₁ a *
        localArithmeticFactor 1 Q₂ b),
      hp.divisors, Finset.sum_insert (Finset.notMem_singleton.mpr hp.ne_one.symm),
      Finset.sum_singleton, Nat.div_one, Nat.div_self hp.pos,
      hQ1_1, hQ1_p, hQ2_1, hQ2_p] at hcoeff1
    norm_num at hcoeff1
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun a b ↦ localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) Q₁ a *
        localArithmeticFactor 1 Q₂ b),
      Nat.sum_divisors_prime_pow hp] at hcoeff2
    have hp2_div_p : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel_left p hp.pos]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.div_one, hp2_div_p, Nat.div_self (pow_pos hp.pos 2),
      hQ1_1, hQ1_p, hQ1_p2, hQ2_1, hQ2_p, hQ2_p2] at hcoeff2
    norm_num at hcoeff2
    exact ⟨by exact_mod_cast hcoeff1, by exact_mod_cast hcoeff2⟩
  · right; right
    obtain ⟨P, hT⟩ := Finset.card_eq_one.mp hcard1
    have hPT : P ∈ T := hT ▸ Finset.mem_singleton_self P
    rw [hT, Finset.sum_singleton] at hsum_f
    have hNP : Ideal.absNorm P.asIdeal = p ^ 3 := by rw [hnorm_P P hPT, hsum_f]
    rw [hT, Finset.prod_singleton] at hcoeff1 hcoeff2
    have hp_zero : localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P p = 0 := by
      refine localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq _ P ?_
      rintro ⟨n, hn⟩; rw [hNP, ← pow_mul] at hn
      have := (Nat.pow_right_injective hp.two_le) (hn.trans (pow_one p).symm)
      omega
    have hp2_zero :
        localArithmeticFactor (1 : TauCeti.IdealArithmeticFunction K) P (p ^ 2) = 0 := by
      refine localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq _ P ?_
      rintro ⟨n, hn⟩; rw [hNP, ← pow_mul] at hn
      have := (Nat.pow_right_injective hp.two_le).eq_iff.mp hn; omega
    rw [hp_zero] at hcoeff1; rw [hp2_zero] at hcoeff2
    exact ⟨by exact_mod_cast hcoeff1, by exact_mod_cast hcoeff2⟩

end LocalFactors

/-! ### Part 2A: Hecke's Weight-One Dihedral Newform Theorem & Canonical Extractors -/

/-- **Hecke's weight-one dihedral newform theorem for negative-discriminant cubic fields**
(Hecke 1927; Miyake 1989; Serre 1977): for every cubic number field `K` (`[K : ℚ] = 3`) of
negative discriminant `discr K < 0`, there exist a normalized weight-`1` newform `f` of level
`|discr K|`, a negative fundamental discriminant `D₀ < 0`, and a positive integer `m ≥ 1` such
that `discr K = D₀ * m ^ 2`, the Dedekind zeta coefficients of `K` equal the divisor sums of the
Fourier coefficients of `f` at all `n ≥ 1`, and at every prime `p ∤ |discr K|` the nebentypus
`f.dirichletLift p` equals the quadratic Kronecker character `χ_{D₀}(p)`.

Proved unconditionally under standard Lean axioms via
`PaperLib.ModularForm.exists_weightOne_dihedral_newform_of_cubic`. -/
theorem exists_weightOne_dihedral_newform (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    have : NeZero (NumberField.discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr hdisc.ne⟩
    ∃ (f : HeckeRing.GL2.Newform (NumberField.discr K).natAbs 1)
      (D₀ : ℤ) (hD₀ : Int.IsFundamentalDiscr D₀) (m : ℕ),
      D₀ < 0 ∧ 1 ≤ m ∧ NumberField.discr K = D₀ * (m : ℤ) ^ 2 ∧
      (∀ n : ℕ, 1 ≤ n →
        (TauCeti.dedekindZetaCoeff K n : ℂ) =
          ∑ d ∈ n.divisors, (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff d) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ (NumberField.discr K).natAbs →
        f.dirichletLift p =
          ((TauCeti.Multiquadratic.fundamentalDiscriminantChar D₀ hD₀) p : ℂ)) :=
  PaperLib.ModularForm.exists_weightOne_dihedral_newform_of_cubic K hdeg hdisc

/-- The canonical weight-`1` dihedral newform of level `|discr K|` attached to a cubic number field
`K` of negative discriminant. -/
noncomputable def cubicDihedralNewform (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    HeckeRing.GL2.Newform (NumberField.discr K).natAbs 1 :=
  (exists_weightOne_dihedral_newform K hdeg hdisc).choose

/-- The negative fundamental discriminant `D₀` of the quadratic subfield of the `S₃` Galois closure
of a negative-discriminant cubic number field `K`. -/
noncomputable def cubicQuadFundDiscr (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) : ℤ :=
  (exists_weightOne_dihedral_newform K hdeg hdisc).choose_spec.choose

/-- `cubicQuadFundDiscr K hdeg hdisc` is a fundamental discriminant. -/
theorem isFundamentalDiscr_cubicQuadFundDiscr (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    Int.IsFundamentalDiscr (cubicQuadFundDiscr K hdeg hdisc) :=
  (exists_weightOne_dihedral_newform K hdeg hdisc).choose_spec.choose_spec.choose

/-- The positive conductor index `m ≥ 1` satisfying `discr K = D₀ * m ^ 2` for a
negative-discriminant cubic number field `K`. -/
noncomputable def cubicDiscrIndex (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) : ℕ :=
  (exists_weightOne_dihedral_newform K hdeg hdisc).choose_spec.choose_spec.choose_spec.choose

/-- Joint specification of `cubicDihedralNewform`, `cubicQuadFundDiscr`,
`isFundamentalDiscr_cubicQuadFundDiscr`, and `cubicDiscrIndex`. -/
theorem cubicDihedralNewform_spec (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    cubicQuadFundDiscr K hdeg hdisc < 0 ∧
      1 ≤ cubicDiscrIndex K hdeg hdisc ∧
      NumberField.discr K =
        cubicQuadFundDiscr K hdeg hdisc * (cubicDiscrIndex K hdeg hdisc : ℤ) ^ 2 ∧
      (∀ n : ℕ, 1 ≤ n →
        (TauCeti.dedekindZetaCoeff K n : ℂ) =
          ∑ d ∈ n.divisors,
            (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff d) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ (NumberField.discr K).natAbs →
        (cubicDihedralNewform K hdeg hdisc).dirichletLift p =
          ((TauCeti.Multiquadratic.fundamentalDiscriminantChar
            (cubicQuadFundDiscr K hdeg hdisc)
            (isFundamentalDiscr_cubicQuadFundDiscr K hdeg hdisc)) p : ℂ)) :=
  (exists_weightOne_dihedral_newform K hdeg hdisc).choose_spec.choose_spec.choose_spec.choose_spec

/-- `cubicQuadFundDiscr K hdeg hdisc` is strictly negative. -/
theorem cubicQuadFundDiscr_lt_zero (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    cubicQuadFundDiscr K hdeg hdisc < 0 :=
  (cubicDihedralNewform_spec K hdeg hdisc).1

/-- `cubicDiscrIndex K hdeg hdisc` is at least `1`. -/
theorem one_le_cubicDiscrIndex (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    1 ≤ cubicDiscrIndex K hdeg hdisc :=
  (cubicDihedralNewform_spec K hdeg hdisc).2.1

/-- Discriminant decomposition `discr K = cubicQuadFundDiscr K hdeg hdisc * m ^ 2`. -/
theorem discr_eq_cubicQuadFundDiscr_mul_sq (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    NumberField.discr K =
      cubicQuadFundDiscr K hdeg hdisc * (cubicDiscrIndex K hdeg hdisc : ℤ) ^ 2 :=
  (cubicDihedralNewform_spec K hdeg hdisc).2.2.1

/-- Divisor-sum identity `dedekindZetaCoeff K n = ∑_{d ∣ n} a_d(f)` for all `n ≥ 1`. -/
theorem dedekindZetaCoeff_eq_sum_divisors_cubicDihedralNewform (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.dedekindZetaCoeff K n : ℂ) =
      ∑ d ∈ n.divisors,
        (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff d :=
  (cubicDihedralNewform_spec K hdeg hdisc).2.2.2.1 n hn

/-- At every prime `p ∤ |discr K|`, the nebentypus of `cubicDihedralNewform` agrees with the
quadratic Kronecker character of `cubicQuadFundDiscr`. -/
theorem dirichletLift_cubicDihedralNewform_apply_of_not_dvd (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {p : ℕ} (hp : p.Prime) (hpdisc : ¬ p ∣ (NumberField.discr K).natAbs) :
    (cubicDihedralNewform K hdeg hdisc).dirichletLift p =
      ((TauCeti.Multiquadratic.fundamentalDiscriminantChar
        (cubicQuadFundDiscr K hdeg hdisc)
        (isFundamentalDiscr_cubicQuadFundDiscr K hdeg hdisc)) p : ℂ) :=
  (cubicDihedralNewform_spec K hdeg hdisc).2.2.2.2 p hp hpdisc

/-- **Uniqueness of `cubicDihedralNewform`**: any weight-`1` newform of level `|discr K|` whose
divisor sums match `dedekindZetaCoeff K` on `n ≥ 1` equals `cubicDihedralNewform K hdeg hdisc`. -/
theorem cubicDihedralNewform_unique (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {g : HeckeRing.GL2.Newform (NumberField.discr K).natAbs 1}
    (hg : ∀ n : ℕ, 1 ≤ n →
      (TauCeti.dedekindZetaCoeff K n : ℂ) =
        ∑ d ∈ n.divisors, (qExpansion 1 g.toCuspForm).coeff d) :
    g = cubicDihedralNewform K hdeg hdisc :=
  eq_of_forall_divisor_sum_qExpansion_coeff fun n hn ↦
    (hg n hn).symm.trans (dedekindZetaCoeff_eq_sum_divisors_cubicDihedralNewform K hdeg hdisc hn)

/-! ### Part 2B: Fourier Coefficient Integrality and Self-Duality -/

/-- **Integrality of the Fourier coefficients of `cubicDihedralNewform`**: for every `n ≥ 1`,
`(qExpansion 1 f.toCuspForm).coeff n` is the cast of an integer `c : ℤ`. -/
theorem exists_int_qExpansion_coeff_cubicDihedralNewform (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℤ, (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff n = c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have hsum := dedekindZetaCoeff_eq_sum_divisors_cubicDihedralNewform K hdeg hdisc hn
    rw [← Nat.cons_self_properDivisors hn0, Finset.sum_cons] at hsum
    have hprop_mem :
        (∑ d ∈ n.properDivisors,
          (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff d) ∈
            (Int.castRingHom ℂ).range :=
      Subring.sum_mem _ fun d hd ↦ by
        obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
        obtain ⟨c, hc⟩ := ih d hdlt (Nat.pos_of_dvd_of_pos hdvd hn)
        exact ⟨c, hc.symm⟩
    have hzeta_mem : (TauCeti.dedekindZetaCoeff K n : ℂ) ∈ (Int.castRingHom ℂ).range :=
      ⟨(TauCeti.dedekindZetaCoeff K n : ℤ), by simp⟩
    have hcoeff_eq :
        (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff n =
          (TauCeti.dedekindZetaCoeff K n : ℂ) -
            ∑ d ∈ n.properDivisors,
              (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff d := by
      linear_combination -hsum
    obtain ⟨c, hc⟩ := Subring.sub_mem _ hzeta_mem hprop_mem
    exact ⟨c, hcoeff_eq.trans hc.symm⟩

/-- Every Fourier coefficient (including `n = 0`) of `cubicDihedralNewform` is an integer. -/
theorem exists_int_qExpansion_coeff_cubicDihedralNewform_all (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) (n : ℕ) :
    ∃ c : ℤ, (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff n = c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by
      rw [CuspFormClass.qExpansion_coeff_zero _ one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map (NumberField.discr K).natAbs), Int.cast_zero]⟩
  · exact exists_int_qExpansion_coeff_cubicDihedralNewform K hdeg hdisc hn

/-- **Self-duality of `cubicDihedralNewform`**: since all Fourier coefficients of
`cubicDihedralNewform` are rational integers, it equals its conjugate newform (`f.IsSelfDual`). -/
theorem isSelfDual_cubicDihedralNewform (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    (cubicDihedralNewform K hdeg hdisc).IsSelfDual := by
  rw [HeckeRing.GL2.Newform.isSelfDual_iff_forall_conj_coeff_eq]
  intro n
  obtain ⟨c, hc⟩ := exists_int_qExpansion_coeff_cubicDihedralNewform_all K hdeg hdisc n
  rw [hc, map_intCast]

/-! ### Part 2C: Dedekind Zeta Factorization, Global Continuation, and Residue at `s = 1` -/

/-- On `Re s > (k + 1) / 2`, the coefficient `L`-series of any positive-weight cusp form on
`Γ₁(N)` agrees with Mathlib's entire continuation `ModularForm.L`. -/
theorem LSeries_qExpansion_coeff_eq_L_of_lt_re {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeries (fun n ↦ (qExpansion 1 f).coeff n) s = ModularForm.L hk f s := by
  have hext := CuspForm.hasEntireExtension_qExpansion_coeff f
  rw [strictWidthInfty_Gamma1] at hext
  obtain ⟨G, hG_diff, hG_eq⟩ := hext.exists_extension
  have habs_le : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f).coeff n) ≤
      ((((k : ℝ) + 1) / 2 : ℝ) : EReal) := by
    have hle := CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f
    rwa [strictWidthInfty_Gamma1] at hle
  have hG_L : G = ModularForm.L hk f := by
    have h := CuspForm.eq_strictWidthInfty_cpow_mul_L f hk hG_diff fun {z} hz ↦ by
      rw [strictWidthInfty_Gamma1]
      have hz' : ((k : ℝ) + 1) / 2 < z.re := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      exact hG_eq (habs_le.trans_lt (by exact_mod_cast hz'))
    simpa [strictWidthInfty_Gamma1] using h
  rw [← hG_eq (habs_le.trans_lt (by exact_mod_cast hs)), hG_L]

/-- **Dedekind zeta factorization on `Re s > 1`**: for a negative-discriminant cubic number field
`K` and `1 < s.re`, `dedekindZeta K s = riemannZeta s * ModularForm.L _ f.toCuspForm s`. -/
theorem dedekindZeta_eq_riemannZeta_mul_L_cubicDihedralNewform (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      riemannZeta s *
        ModularForm.L Int.one_pos (cubicDihedralNewform K hdeg hdisc).toCuspForm s := by
  set f := cubicDihedralNewform K hdeg hdisc
  let a : ArithmeticFunction ℂ :=
    { toFun := fun n ↦ (qExpansion 1 f.toCuspForm).coeff n
      map_zero' := CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map (NumberField.discr K).natAbs) }
  have hconv : TauCeti.normCoeff K 1 = (↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) * a := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [TauCeti.normCoeff_one_apply, ite_eq_right hn.ne',
        ArithmeticFunction.coe_zeta_mul_apply,
        dedekindZetaCoeff_eq_sum_divisors_cubicDihedralNewform K hdeg hdisc hn]
      rfl
  have hs_f : (((1 : ℤ) : ℝ) + 1) / 2 < s.re := by norm_num; exact hs
  have hsum_f : LSeriesSummable ⇑a s := by
    have h := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs_f
    rwa [strictWidthInfty_Gamma1] at h
  have hzeta_eq : ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) =
      fun n : ℕ ↦ (ArithmeticFunction.zeta n : ℂ) := by
    ext m; simp
  have hsum_zeta : LSeriesSummable ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
    rw [hzeta_eq]
    exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one, hconv,
    ArithmeticFunction.LSeries_mul' hsum_zeta hsum_f]
  congr 1
  · rw [hzeta_eq, ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
  · exact LSeries_qExpansion_coeff_eq_L_of_lt_re Int.one_pos f.toCuspForm hs_f

private theorem analyticAt_riemannZeta_mul_L_cubicDihedralNewform (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (fun z ↦ riemannZeta z *
      ModularForm.L Int.one_pos (cubicDihedralNewform K hdeg hdisc).toCuspForm z) s :=
  (analyticOn_riemannZeta s hs).mul
    ((CuspForm.differentiable_L Int.one_pos
      (cubicDihedralNewform K hdeg hdisc).toCuspForm).analyticAt s)

private theorem meromorphic_riemannZeta_mul_L_cubicDihedralNewform (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    Meromorphic (fun z ↦ riemannZeta z *
      ModularForm.L Int.one_pos (cubicDihedralNewform K hdeg hdisc).toCuspForm z) := fun z ↦
  (TauCeti.meromorphic_riemannZeta z).mul
    ((CuspForm.differentiable_L Int.one_pos
      (cubicDihedralNewform K hdeg hdisc).toCuspForm).analyticAt z).meromorphicAt

/-- **Global meromorphic germ factorization of `dedekindZetaC`**: at every `s : ℂ` (including the
pole `s = 1`), `dedekindZetaC K` has the punctured germ of `ζ(z) * L(z, f)`. -/
theorem dedekindZetaC_eventuallyEq_riemannZeta_mul_L_cubicDihedralNewform (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) (s : ℂ) :
    TauCeti.LFunctions.dedekindZetaC K =ᶠ[𝓝[≠] s]
      fun z ↦ riemannZeta z *
        ModularForm.L Int.one_pos (cubicDihedralNewform K hdeg hdisc).toCuspForm z := by
  rw [TauCeti.LFunctions.dedekindZetaC_def]
  exact TauCeti.meromorphicContinuation_eventuallyEq
    (meromorphic_riemannZeta_mul_L_cubicDihedralNewform K hdeg hdisc)
    (fun z hz ↦ analyticAt_riemannZeta_mul_L_cubicDihedralNewform K hdeg hdisc
      fun h ↦ by simp [h] at hz)
    (fun z hz ↦ (dedekindZeta_eq_riemannZeta_mul_L_cubicDihedralNewform K hdeg hdisc hz).symm) s

/-- **Global continuation factorization of `dedekindZetaC`**: for every `s ≠ 1`,
`dedekindZetaC K s = riemannZeta s * ModularForm.L _ f.toCuspForm s`. -/
theorem dedekindZetaC_eq_riemannZeta_mul_L_cubicDihedralNewform (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {s : ℂ} (hs : s ≠ 1) :
    TauCeti.LFunctions.dedekindZetaC K s =
      riemannZeta s *
        ModularForm.L Int.one_pos (cubicDihedralNewform K hdeg hdisc).toCuspForm s := by
  rw [TauCeti.LFunctions.dedekindZetaC_def]
  exact TauCeti.meromorphicContinuation_apply
    (meromorphic_riemannZeta_mul_L_cubicDihedralNewform K hdeg hdisc)
    (fun z hz ↦ analyticAt_riemannZeta_mul_L_cubicDihedralNewform K hdeg hdisc
      fun h ↦ by simp [h] at hz)
    (fun z hz ↦ (dedekindZeta_eq_riemannZeta_mul_L_cubicDihedralNewform K hdeg hdisc hz).symm)
    (analyticAt_riemannZeta_mul_L_cubicDihedralNewform K hdeg hdisc hs)

/-- **Residue identity at `s = 1`**: `L(1, f) = dedekindZeta_residue K`. -/
theorem L_cubicDihedralNewform_one_eq_residue (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    ModularForm.L Int.one_pos (cubicDihedralNewform K hdeg hdisc).toCuspForm 1 =
      (NumberField.dedekindZeta_residue K : ℂ) := by
  set f := cubicDihedralNewform K hdeg hdisc
  have hζ : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * riemannZeta s) (𝓝[>] 1) (𝓝 1) :=
    riemannZeta_residue_one.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by simpa using (Set.mem_Ioi.mp hs).ne')
  have hL : Tendsto (fun s : ℝ ↦ ModularForm.L Int.one_pos f.toCuspForm s) (𝓝[>] 1)
      (𝓝 (ModularForm.L Int.one_pos f.toCuspForm 1)) :=
    (((CuspForm.differentiable_L Int.one_pos f.toCuspForm).continuous.comp
      Complex.continuous_ofReal).tendsto' 1 _ (by simp)).mono_left nhdsWithin_le_nhds
  have hF : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * NumberField.dedekindZeta K s) (𝓝[>] 1)
      (𝓝 (ModularForm.L Int.one_pos f.toCuspForm 1)) := by
    refine (one_mul (ModularForm.L Int.one_pos f.toCuspForm 1) ▸ hζ.mul hL).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    dsimp only
    rw [dedekindZeta_eq_riemannZeta_mul_L_cubicDihedralNewform K hdeg hdisc
      (s := s) (by simpa using hs), mul_assoc]
  exact tendsto_nhds_unique hF (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)

/-- **Nonvanishing of `L(1, f)`**: since `0 < dedekindZeta_residue K`, `L(1, f) ≠ 0`. -/
theorem L_cubicDihedralNewform_one_ne_zero (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    ModularForm.L Int.one_pos (cubicDihedralNewform K hdeg hdisc).toCuspForm 1 ≠ 0 := by
  rw [L_cubicDihedralNewform_one_eq_residue]
  exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_pos K).ne'

/-- Positivity of the real part of `L(1, f)` for `cubicDihedralNewform`. -/
theorem re_L_cubicDihedralNewform_one_pos (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    0 < (ModularForm.L Int.one_pos (cubicDihedralNewform K hdeg hdisc).toCuspForm 1).re := by
  rw [L_cubicDihedralNewform_one_eq_residue, Complex.ofReal_re]
  exact NumberField.dedekindZeta_residue_pos K

/-! ### Part 2D: Unramified Prime Trichotomy, Hecke Identities, Satake Purity & Divisor Bounds -/

/-- **Unramified prime `(a_p(f), χ(p))` trichotomy for `cubicDihedralNewform`**: at every prime
`p ∤ |discr K|`, `((qExpansion 1 f.toCuspForm).coeff p, f.dirichletLift p)` is `(2, 1)`,
`(0, -1)`, or `(-1, 1)`. -/
theorem qExpansion_coeff_and_dirichletLift_prime_trichotomy (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {p : ℕ} (hp : p.Prime) (hpdisc : ¬ p ∣ (NumberField.discr K).natAbs) :
    let f := cubicDihedralNewform K hdeg hdisc
    ((qExpansion 1 f.toCuspForm).coeff p = 2 ∧ f.dirichletLift p = 1) ∨
      ((qExpansion 1 f.toCuspForm).coeff p = 0 ∧ f.dirichletLift p = -1) ∨
      ((qExpansion 1 f.toCuspForm).coeff p = -1 ∧ f.dirichletLift p = 1) := by
  let f := cubicDihedralNewform K hdeg hdisc
  have hf1 : (qExpansion 1 f.toCuspForm).coeff 1 = 1 := f.isNorm
  have hsum_p : (TauCeti.dedekindZetaCoeff K p : ℂ) =
      ∑ d ∈ p.divisors, (qExpansion 1 f.toCuspForm).coeff d :=
    dedekindZetaCoeff_eq_sum_divisors_cubicDihedralNewform K hdeg hdisc hp.one_lt.le
  rw [hp.divisors, Finset.sum_insert (Finset.notMem_singleton.mpr hp.ne_one.symm),
    Finset.sum_singleton, hf1] at hsum_p
  have hsum_p2 : (TauCeti.dedekindZetaCoeff K (p ^ 2) : ℂ) =
      ∑ d ∈ (p ^ 2).divisors, (qExpansion 1 f.toCuspForm).coeff d :=
    dedekindZetaCoeff_eq_sum_divisors_cubicDihedralNewform K hdeg hdisc
      (one_le_pow₀ hp.one_lt.le : 1 ≤ p ^ 2)
  rw [Nat.sum_divisors_prime_pow hp] at hsum_p2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    hf1] at hsum_p2
  have hhecke := f.toEigenform.qExpansion_coeff_prime_pow_add_two
    f.toEigenform_qExpansion_coeff_one hp 0
  simp only [zero_add, pow_one, pow_zero, sub_self, zpow_zero, mul_one,
    HeckeRing.GL2.Newform.toEigenform_toCuspForm, HeckeRing.GL2.Newform.toEigenform_χ,
    ← HeckeRing.GL2.Newform.dirichletLift_def, ← sq] at hhecke
  change (qExpansion 1 f.toCuspForm).coeff (p ^ 2) =
    (qExpansion 1 f.toCuspForm).coeff p ^ 2 -
      f.dirichletLift p * (qExpansion 1 f.toCuspForm).coeff 1 at hhecke
  rw [hf1, mul_one] at hhecke
  rcases dedekindZetaCoeff_prime_and_sq_trichotomy K hdeg hp hpdisc with
    ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · left
    rw [hc1] at hsum_p; rw [hc2, hhecke] at hsum_p2; push_cast at hsum_p hsum_p2
    have hap : (qExpansion 1 f.toCuspForm).coeff p = 2 := by linear_combination -hsum_p
    rw [hap] at hsum_p2
    exact ⟨hap, by linear_combination hsum_p2⟩
  · right; left
    rw [hc1] at hsum_p; rw [hc2, hhecke] at hsum_p2; push_cast at hsum_p hsum_p2
    have hap : (qExpansion 1 f.toCuspForm).coeff p = 0 := by linear_combination -hsum_p
    rw [hap] at hsum_p2
    exact ⟨hap, by linear_combination hsum_p2⟩
  · right; right
    rw [hc1] at hsum_p; rw [hc2, hhecke] at hsum_p2; push_cast at hsum_p hsum_p2
    have hap : (qExpansion 1 f.toCuspForm).coeff p = -1 := by linear_combination -hsum_p
    rw [hap] at hsum_p2
    exact ⟨hap, by linear_combination hsum_p2⟩

/-- **Symmetric-square Hecke relation at unramified primes**: for every prime `p ∤ |discr K|`,
`a_p(f) ^ 2 = 1 + f.dirichletLift p + a_p(f)`. -/
theorem qExpansion_coeff_prime_sq_cubicDihedralNewform (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {p : ℕ} (hp : p.Prime) (hpdisc : ¬ p ∣ (NumberField.discr K).natAbs) :
    (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff p ^ 2 =
      1 + (cubicDihedralNewform K hdeg hdisc).dirichletLift p +
        (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff p := by
  rcases qExpansion_coeff_and_dirichletLift_prime_trichotomy K hdeg hdisc hp hpdisc with
    ⟨ha, hχ⟩ | ⟨ha, hχ⟩ | ⟨ha, hχ⟩ <;>
  · rw [ha, hχ]; norm_num

/-- **Square of the prime Dedekind zeta coefficient**: for every prime `p ∤ |discr K|`,
`(dedekindZetaCoeff K p) ^ 2 = 2 + χ_{D₀}(p) + 3 * a_p(f)`. -/
theorem dedekindZetaCoeff_prime_sq_cubicDihedralNewform (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {p : ℕ} (hp : p.Prime) (hpdisc : ¬ p ∣ (NumberField.discr K).natAbs) :
    (TauCeti.dedekindZetaCoeff K p : ℂ) ^ 2 =
      2 + ((TauCeti.Multiquadratic.fundamentalDiscriminantChar
          (cubicQuadFundDiscr K hdeg hdisc)
          (isFundamentalDiscr_cubicQuadFundDiscr K hdeg hdisc)) p : ℂ) +
        3 * (qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff p := by
  have hsum_p := dedekindZetaCoeff_eq_sum_divisors_cubicDihedralNewform K hdeg hdisc hp.one_lt.le
  rw [hp.divisors, Finset.sum_insert (Finset.notMem_singleton.mpr hp.ne_one.symm),
    Finset.sum_singleton, (cubicDihedralNewform K hdeg hdisc).isNorm] at hsum_p
  have hsq := qExpansion_coeff_prime_sq_cubicDihedralNewform K hdeg hdisc hp hpdisc
  have hχ := dirichletLift_cubicDihedralNewform_apply_of_not_dvd K hdeg hdisc hp hpdisc
  rw [hsum_p, ← hχ]
  linear_combination hsq

/-- **Deligne–Serre weight-one Satake purity for `cubicDihedralNewform`**: at every unramified
prime `p ∤ |discr K|`, both Satake parameters of `cubicDihedralNewform` lie on the unit circle
(`‖α‖ = 1` and `‖β‖ = 1`). -/
theorem hasPureSatakeParameters_cubicDihedralNewform (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {p : ℕ} (hp : p.Prime) (hpdisc : ¬ p ∣ (NumberField.discr K).natAbs) :
    ∃ α β : ℂ,
      (cubicDihedralNewform K hdeg hdisc).satakeParameters p = {α, β} ∧
        ‖α‖ = 1 ∧ ‖β‖ = 1 := by
  let f := cubicDihedralNewform K hdeg hdisc
  rcases qExpansion_coeff_and_dirichletLift_prime_trichotomy K hdeg hdisc hp hpdisc with
    ⟨ha, hχ⟩ | ⟨ha, hχ⟩ | ⟨ha, hχ⟩
  · refine ⟨1, 1, (f.satakeParameters_eq_pair_iff p).mpr ?_, norm_one, norm_one⟩
    rw [ha, hχ]; norm_num
  · refine ⟨1, -1, (f.satakeParameters_eq_pair_iff p).mpr ?_, norm_one, by simp⟩
    rw [ha, hχ]; norm_num
  · let ω₁ : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
    let ω₂ : ℂ := (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2
    have hns1 : Complex.normSq ω₁ = 1 := by
      dsimp [ω₁]
      rw [Complex.normSq_apply]
      have hre : ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2).re = -1 / 2 := by simp [add_div]
      have him : ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2).im = Real.sqrt 3 / 2 := by
        simp [add_div]
      rw [hre, him]
      calc
        (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)
          = (1 + Real.sqrt 3 ^ 2) / 4 := by ring
        _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hnorm1 : ‖ω₁‖ = 1 := by rw [Complex.norm_def, hns1, Real.sqrt_one]
    have hconj : ω₂ = starRingEnd ℂ ω₁ := by
      dsimp [ω₁, ω₂]
      simp only [map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_I,
        Complex.conj_ofReal, map_ofNat]
      ring
    have hnorm2 : ‖ω₂‖ = 1 := by rw [hconj, RCLike.norm_conj, hnorm1]
    refine ⟨ω₁, ω₂, (f.satakeParameters_eq_pair_iff p).mpr ?_, hnorm1, hnorm2⟩
    rw [ha, hχ, sub_self, zpow_zero, mul_one]
    refine ⟨by dsimp [ω₁, ω₂]; ring, ?_⟩
    dsimp [ω₁, ω₂]
    calc
      ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
          ((-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2)
        = (1 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
      _ = ((1 + Real.sqrt 3 ^ 2 : ℝ) : ℂ) / 4 := by rw [Complex.I_sq]; push_cast; ring
      _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- **Global Deligne–Serre Ramanujan divisor bound for `cubicDihedralNewform`**: for every integer
`n ≥ 1`, `‖(qExpansion 1 f.toCuspForm).coeff n‖ ≤ n.divisors.card`. -/
theorem norm_qExpansion_coeff_cubicDihedralNewform_le_card_divisors (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(qExpansion 1 (cubicDihedralNewform K hdeg hdisc).toCuspForm).coeff n‖ ≤
      (n.divisors.card : ℝ) := by
  let f := cubicDihedralNewform K hdeg hdisc
  have hf1 : (qExpansion 1 f.toCuspForm).coeff 1 = 1 := f.isNorm
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p r hp =>
    have hdiv : (p ^ r).divisors.card = r + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    rw [hdiv]
    by_cases hpdisc : p ∣ (NumberField.discr K).natAbs
    · have hle2 := dedekindZetaCoeff_prime_le_two_of_dvd_natAbs_discr K hdeg hp hpdisc
      have hsum_p : (TauCeti.dedekindZetaCoeff K p : ℂ) =
          ∑ d ∈ p.divisors, (qExpansion 1 f.toCuspForm).coeff d :=
        dedekindZetaCoeff_eq_sum_divisors_cubicDihedralNewform K hdeg hdisc hp.one_lt.le
      rw [hp.divisors, Finset.sum_insert (Finset.notMem_singleton.mpr hp.ne_one.symm),
        Finset.sum_singleton, hf1] at hsum_p
      have hap_norm : ‖(qExpansion 1 f.toCuspForm).coeff p‖ ≤ 1 := by
        have hcases : TauCeti.dedekindZetaCoeff K p = 0 ∨
            TauCeti.dedekindZetaCoeff K p = 1 ∨
            TauCeti.dedekindZetaCoeff K p = 2 := by omega
        rcases hcases with hc | hc | hc <;>
        · rw [hc] at hsum_p; push_cast at hsum_p
          have hap : (qExpansion 1 f.toCuspForm).coeff p =
              (TauCeti.dedekindZetaCoeff K p : ℂ) - 1 := by
            rw [hc]; push_cast; linear_combination -hsum_p
          rw [hap, hc]; norm_num
      have hnot_cop : ¬ p.Coprime (NumberField.discr K).natAbs :=
        fun hcop ↦ hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hpdisc))
      have hχ0 : f.dirichletLift p = 0 := f.dirichletLift_apply_eq_zero p hnot_cop
      have hpow_eq (m : ℕ) :
          (qExpansion 1 f.toCuspForm).coeff (p ^ m) = (qExpansion 1 f.toCuspForm).coeff p ^ m := by
        induction m using Nat.twoStepInduction with
        | zero => simp [hf1]
        | one => simp
        | more m _ ih1 =>
          have hrec := f.toEigenform.qExpansion_coeff_prime_pow_add_two
            f.toEigenform_qExpansion_coeff_one hp m
          simp only [HeckeRing.GL2.Newform.toEigenform_toCuspForm,
            HeckeRing.GL2.Newform.toEigenform_χ, ← HeckeRing.GL2.Newform.dirichletLift_def] at hrec
          change (qExpansion 1 f.toCuspForm).coeff (p ^ (m + 2)) =
            (qExpansion 1 f.toCuspForm).coeff p *
              (qExpansion 1 f.toCuspForm).coeff (p ^ (m + 1)) -
            f.dirichletLift p * (p : ℂ) ^ ((1 : ℤ) - 1) *
              (qExpansion 1 f.toCuspForm).coeff (p ^ m) at hrec
          rw [hχ0, zero_mul, zero_mul, sub_zero, ih1, ← pow_succ'] at hrec
          exact hrec
      rw [hpow_eq r, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hap_norm r).trans
        (by rw [one_pow]; exact_mod_cast Nat.succ_pos r)
    · obtain ⟨α, β, hsat, hα, hβ⟩ :=
        hasPureSatakeParameters_cubicDihedralNewform K hdeg hdisc hp hpdisc
      obtain ⟨hadd, hmul⟩ := (f.satakeParameters_eq_pair_iff p).mp hsat
      rw [sub_self, zpow_zero, mul_one] at hmul
      have hfeq (m : ℕ) :
          (qExpansion 1 f.toCuspForm).coeff (p ^ m) =
            ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
        induction m using Nat.twoStepInduction with
        | zero => simp [hf1]
        | one => simp [Finset.sum_range_succ, ← hadd, add_comm]
        | more m ih0 ih1 =>
          have hrec := f.toEigenform.qExpansion_coeff_prime_pow_add_two
            f.toEigenform_qExpansion_coeff_one hp m
          simp only [HeckeRing.GL2.Newform.toEigenform_toCuspForm,
            HeckeRing.GL2.Newform.toEigenform_χ, ← HeckeRing.GL2.Newform.dirichletLift_def,
            sub_self, zpow_zero, mul_one] at hrec
          change (qExpansion 1 f.toCuspForm).coeff (p ^ (m + 2)) =
            (qExpansion 1 f.toCuspForm).coeff p *
              (qExpansion 1 f.toCuspForm).coeff (p ^ (m + 1)) -
            f.dirichletLift p * (qExpansion 1 f.toCuspForm).coeff (p ^ m) at hrec
          rw [hrec, ih0, ih1, ← hadd, ← hmul, add_mul, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
          have hs1 : ∑ i ∈ Finset.range (m + 2), α * (α ^ i * β ^ (m + 1 - i)) =
              (∑ i ∈ Finset.range (m + 1), α ^ (i + 1) * β ^ (m + 1 - i)) + α ^ (m + 2) := by
            rw [Finset.sum_range_succ]
            congr 1
            · exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← pow_succ']
            · simp [pow_succ']
          have hs2 : ∑ i ∈ Finset.range (m + 2), β * (α ^ i * β ^ (m + 1 - i)) =
              ∑ i ∈ Finset.range (m + 2), α ^ i * β ^ (m + 2 - i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [show m + 2 - i = (m + 1 - i) + 1 by omega, pow_succ]; ring
          have hs3 : ∑ i ∈ Finset.range (m + 1), α * β * (α ^ i * β ^ (m - i)) =
              ∑ i ∈ Finset.range (m + 1), α ^ (i + 1) * β ^ (m + 1 - i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ, pow_succ]; ring
          rw [hs1, hs2, hs3, Finset.sum_range_succ _ (m + 2)]
          simp only [Nat.sub_self, pow_zero, mul_one]; ring
      rw [hfeq r]
      calc
        ‖∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j)‖
          ≤ ∑ j ∈ Finset.range (r + 1), ‖α ^ j * β ^ (r - j)‖ := norm_sum_le _ _
        _ = ∑ _j ∈ Finset.range (r + 1), (1 : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [norm_mul, norm_pow, norm_pow, hα, hβ, one_pow, one_pow, mul_one]
        _ = ((r + 1 : ℕ) : ℝ) := by simp
  | coprime a b _ _ hab iha ihb =>
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · simp at hn
      · exact hpos
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | hpos
      · simp at hn
      · exact hpos
    have hmul := f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hab
    simp only [HeckeRing.GL2.Newform.toEigenform_toCuspForm] at hmul
    change (qExpansion 1 f.toCuspForm).coeff (a * b) =
      (qExpansion 1 f.toCuspForm).coeff a * (qExpansion 1 f.toCuspForm).coeff b at hmul
    rw [hmul, norm_mul, hab.card_divisors_mul, Nat.cast_mul]
    exact mul_le_mul (iha ha1) (ihb hb1) (norm_nonneg _) (Nat.cast_nonneg _)

/- Concrete instantiation on `ℚ(∛2)`: `CubicCbrtTwo` satisfies all hypotheses of
`exists_weightOne_dihedral_newform` and `cubicDihedralNewform`, yielding a self-dual weight-`1`
newform with nonvanishing `L`-value at `s = 1`. -/
example :
    let f := cubicDihedralNewform CubicCbrtTwo finrank_cubicCbrtTwo discr_cubicCbrtTwo_lt_zero
    f.IsSelfDual ∧ ModularForm.L Int.one_pos f.toCuspForm 1 ≠ 0 :=
  ⟨isSelfDual_cubicDihedralNewform CubicCbrtTwo finrank_cubicCbrtTwo discr_cubicCbrtTwo_lt_zero,
    L_cubicDihedralNewform_one_ne_zero CubicCbrtTwo finrank_cubicCbrtTwo
      discr_cubicCbrtTwo_lt_zero⟩

end PaperLib.NumberField
