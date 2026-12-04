module

public import PaperLib.AlgebraicTopology.Equivariant.Bordism.NormalDataRing
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Localization.Basic
public import TauCeti.RingTheory.FormalGroup.ZSMul

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FormalGroup.ExponentTwo.Basic

/-!
# Formal-Group Borel Euler Classes, Localization Injectivity, and Pole Cancellation

Unified Borel Euler-class localization theory for equivariant bordism of compact tori
$G = (S^1)^r$ and finite elementary abelian $2$-groups $G = (\mathbb{Z}/2\mathbb{Z})^k$ over a
commutative one-dimensional formal group law $F$:

1. Formal-group coordinate points (`PaperLib.AlgebraicTopology.borelCoordPoint`), torus Borel
   Euler power series $e_F(\mu) = [\mu_1]_F(C_1) +_F \dots +_F [\mu_r]_F(C_r)$
   (`PaperLib.AlgebraicTopology.torusBorelEuler`), formal-group additivity and inversion,
   degree-$1$ coefficient formula $[C_i] e_F(\mu) = \mu_i$, nonvanishing for $\mu \neq 0$ over
   characteristic-zero rings, and injectivity of the torus Borel Euler localization
   (`PaperLib.AlgebraicTopology.injective_torusBorelLocalization`).
2. Elementary-abelian $2$-group Borel Euler power series $e_F^{(2)}(\alpha)$
   (`PaperLib.AlgebraicTopology.elemTwoBorelEuler`) for formal group laws of exponent two
   ($[2]_F = 0$), $\mathbb{Z}/2\mathbb{Z}$-additivity under $+_F$, degree-$1$ coefficient formula,
   nonvanishing for $\alpha \neq 0$, and injectivity of the elementary-abelian Borel Euler
   localization (`PaperLib.AlgebraicTopology.injective_elemTwoBorelLocalization`).
3. Formal-group inverse pole cancellation (`PaperLib.AlgebraicTopology.poleCancelSeries`,
   `PaperLib.AlgebraicTopology.poleCancelSubst`,
   `PaperLib.AlgebraicTopology.mk_one_add_mk_one_subst_addInvX_eq_algebraMap`): for any
   substitutable $u$ with $u, i_F(u) \in S$, $u^{-1} + i_F(u)^{-1}$ lies in the image of
   $R\llbracket C \rrbracket$ with constant term $-[X^2] i_F(X)$, together with the universal
   localized normal-data homomorphism (`PaperLib.AlgebraicTopology.localizedNormalDataAlgHom`).

## Main definitions

- `PaperLib.AlgebraicTopology.borelCoordPoint`,
  `PaperLib.AlgebraicTopology.torusBorelEulerPoint`,
  `PaperLib.AlgebraicTopology.torusBorelEuler`,
  `PaperLib.AlgebraicTopology.torusBorelEulerSubmonoid`.
- `PaperLib.AlgebraicTopology.elemTwoBorelEulerPoint`,
  `PaperLib.AlgebraicTopology.elemTwoBorelEuler`,
  `PaperLib.AlgebraicTopology.elemTwoBorelEulerSubmonoid`.
- `PaperLib.AlgebraicTopology.poleCancelSeries`,
  `PaperLib.AlgebraicTopology.poleCancelSubst`,
  `PaperLib.AlgebraicTopology.localizedNormalDataAlgHom`.

## Main results

- `PaperLib.AlgebraicTopology.torusBorelEuler_add`,
  `PaperLib.AlgebraicTopology.torusBorelEuler_neg`,
  `PaperLib.AlgebraicTopology.coeff_single_one_torusBorelEuler`,
  `PaperLib.AlgebraicTopology.torusBorelEulerSubmonoid_le_nonZeroDivisors`,
  `PaperLib.AlgebraicTopology.injective_torusBorelLocalization`: formal-group additivity,
  linear-term formula, regularity, and localization injectivity for torus Borel Euler classes.
- `PaperLib.AlgebraicTopology.elemTwoBorelEuler_add`,
  `PaperLib.AlgebraicTopology.coeff_single_one_elemTwoBorelEuler`,
  `PaperLib.AlgebraicTopology.elemTwoBorelEulerSubmonoid_le_nonZeroDivisors`,
  `PaperLib.AlgebraicTopology.injective_elemTwoBorelLocalization`: $\mathbb{Z}/2\mathbb{Z}$-
  additivity, linear-term formula, regularity, and localization injectivity for elementary-abelian
  $2$-group Borel Euler classes.
- `PaperLib.AlgebraicTopology.X_add_addInvX_eq_mul_poleCancelSeries`,
  `PaperLib.AlgebraicTopology.add_subst_addInvX_eq_mul_poleCancelSubst`,
  `PaperLib.AlgebraicTopology.mk_one_add_mk_one_subst_addInvX_eq_algebraMap`: conjugate Euler
  pole cancellation in arbitrary localizations.

## References

- P. E. Conner and E. E. Floyd, *Differentiable Periodic Maps*, Springer-Verlag, 1964,
  DOI `10.1007/978-3-662-41633-4`.
- D. Quillen, *On the formal group laws of unoriented and complex cobordism theory*,
  Bull. Amer. Math. Soc. 75 (1969), 1293–1298, DOI `10.1090/s0002-9904-1969-12401-8`.
- R. E. Stong, *Equivariant bordism and $(\mathbb{Z}_2)^k$ actions*,
  Duke Math. J. 37 (1970), 779–785, DOI `10.1215/s0012-7094-70-03793-2`.
- T. tom Dieck, *Bordism of $G$-manifolds and integrality theorems*,
  Topology 9 (1970), 345–358, DOI `10.1016/0040-9383(70)90058-3`.
- D. Quillen, *Elementary proofs of some results of cobordism theory using Steenrod operations*,
  Adv. Math. 7 (1971), 29–56, DOI `10.1016/0001-8708(71)90041-7`.
- T. tom Dieck, *Transformation Groups and Representation Theory*, Springer-Verlag, 1979,
  DOI `10.1007/bfb0085965`.
- J. P. May et al., *Equivariant Homotopy and Cohomology Theory*, CBMS Regional Conference
  Series in Mathematics 91, American Mathematical Society, 1996, DOI `10.1090/cbms/091`.
- D. Sinha, *Computations of complex equivariant bordism rings*,
  Amer. J. Math. 123 (2001), 577–605, DOI `10.1353/ajm.2001.0028`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

/-! ### 1. Formal-Group Points with Zero Constant Term and Linear Coefficients -/

section LinearPart

/-- Coordinate point $C_i \in F(\mathfrak{m}_\sigma)$ of a formal group law $F$. -/
def borelCoordPoint {R σ : Type*} [CommRing R] (F : FormalGroup R) (i : σ) : F.Point σ :=
  ⟨MvPowerSeries.X i, PowerSeries.HasSubst.X i⟩

@[simp, grind =]
theorem val_borelCoordPoint {R σ : Type*} [CommRing R] (F : FormalGroup R) (i : σ) :
    (borelCoordPoint F i).val = MvPowerSeries.X i := by rfl

theorem constantCoeff_borelCoordPoint {R σ : Type*} [CommRing R] (F : FormalGroup R) (i : σ) :
    MvPowerSeries.constantCoeff (borelCoordPoint F i).val = 0 :=
  MvPowerSeries.constantCoeff_X i

/-- Formal-group sum of two zero-constant-term points has zero constant term. -/
theorem constantCoeff_add_point {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {x y : F.Point σ} (hx : MvPowerSeries.constantCoeff x.val = 0)
    (hy : MvPowerSeries.constantCoeff y.val = 0) :
    MvPowerSeries.constantCoeff (x + y).val = 0 := by
  rw [FormalGroup.add_apply]
  have hxy : MvPowerSeries.HasSubst ![x.val, y.val] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by fin_cases j <;> simp [hx, hy]
  exact MvPowerSeries.constantCoeff_subst_eq_zero hxy
    (fun j ↦ by fin_cases j <;> simp [hx, hy]) F.zero_constantCoeff

/-- Formal-group inverse of a zero-constant-term point has zero constant term. -/
theorem constantCoeff_neg_point {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {x : F.Point σ} (hx : MvPowerSeries.constantCoeff x.val = 0) :
    MvPowerSeries.constantCoeff (-x).val = 0 := by
  rw [FormalGroup.neg_apply, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hx,
    F.constantCoeff_addInvX, map_zero]

/-- Degree-$1$ linear coefficient additivity: $[C_i](x +_F y) = [C_i] x + [C_i] y$ for points with
zero constant term. -/
theorem coeff_single_one_add_point {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {x y : F.Point σ} (hx : MvPowerSeries.constantCoeff x.val = 0)
    (hy : MvPowerSeries.constantCoeff y.val = 0) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (x + y).val =
      MvPowerSeries.coeff (Finsupp.single i 1) x.val +
        MvPowerSeries.coeff (Finsupp.single i 1) y.val := by
  have h0y : F.toPowerSeries.subst ![(0 : MvPowerSeries σ R), y.val] = y.val := by
    change ((0 : F.Point σ) + y).val = y.val
    rw [zero_add]
  rw [FormalGroup.add_apply]
  rcases x with ⟨fx, _⟩; rcases y with ⟨fy, _⟩
  dsimp only at hx hy h0y ⊢
  have hx_ord : (1 : ℕ∞) ≤ fx.order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hx
  have hpert := F.le_order_subst_add_left_sub (x := (0 : MvPowerSeries σ R)) (y := fy)
    (e := fx) (map_zero _) hy one_ne_zero hx_ord
  have h0add : ![(0 : MvPowerSeries σ R) + fx, fy] = ![fx, fy] := by
    funext j; fin_cases j <;> simp
  rw [h0add, h0y] at hpert
  have hc0 : MvPowerSeries.coeff (Finsupp.single i 1)
      (F.toPowerSeries.subst ![fx, fy] - fy - fx) = 0 :=
    MvPowerSeries.coeff_of_lt_order <| lt_of_lt_of_le
      (by rw [Finsupp.degree_single]; norm_cast) hpert
  simp only [map_sub] at hc0
  linear_combination hc0

/-- Degree-$1$ coefficient negation: $[C_i](-x) = -[C_i] x$ for zero-constant-term points. -/
theorem coeff_single_one_neg_point {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {x : F.Point σ} (hx : MvPowerSeries.constantCoeff x.val = 0) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (-x).val =
      -MvPowerSeries.coeff (Finsupp.single i 1) x.val := by
  have hsum : MvPowerSeries.coeff (Finsupp.single i 1) (x + -x).val = 0 := by
    rw [add_neg_cancel, FormalGroup.zero_apply, map_zero]
  rw [coeff_single_one_add_point F hx (constantCoeff_neg_point F hx) i] at hsum
  linear_combination hsum

/-- Integer formal-group multiples preserve zero constant term. -/
theorem constantCoeff_zsmul_point {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {x : F.Point σ} (hx : MvPowerSeries.constantCoeff x.val = 0) (n : ℤ) :
    MvPowerSeries.constantCoeff (n • x).val = 0 := by
  have hnat : ∀ k : ℕ, MvPowerSeries.constantCoeff ((k : ℤ) • x).val = 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
      exact constantCoeff_add_point F ih hx
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact hnat k
  · rw [neg_zsmul]
    exact constantCoeff_neg_point F (hnat k)

/-- Degree-$1$ coefficient of an integer formal-group multiple:
$[C_i]([n]_F x) = n \cdot [C_i] x$. -/
theorem coeff_single_one_zsmul_point {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {x : F.Point σ} (hx : MvPowerSeries.constantCoeff x.val = 0) (n : ℤ) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (n • x).val =
      n • MvPowerSeries.coeff (Finsupp.single i 1) x.val := by
  have hnat : ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single i 1) ((k : ℤ) • x).val =
      (k : ℤ) • MvPowerSeries.coeff (Finsupp.single i 1) x.val := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_zsmul, one_zsmul,
        coeff_single_one_add_point F (constantCoeff_zsmul_point F hx k) hx i, ih,
        add_zsmul, one_zsmul]
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact hnat k
  · rw [neg_zsmul, coeff_single_one_neg_point F (constantCoeff_zsmul_point F hx k) i,
      hnat k, neg_zsmul]

/-- Finite formal-group sums preserve zero constant term. -/
theorem constantCoeff_sum_point {R σ ι : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (s : Finset ι) (f : ι → F.Point σ)
    (hf : ∀ j ∈ s, MvPowerSeries.constantCoeff (f j).val = 0) :
    MvPowerSeries.constantCoeff (∑ j ∈ s, f j).val = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact constantCoeff_add_point F (hf a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Degree-$1$ coefficient of a finite formal-group sum equals the ordinary sum of degree-$1$
coefficients. -/
theorem coeff_single_one_sum_point {R σ ι : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (s : Finset ι) (f : ι → F.Point σ)
    (hf : ∀ j ∈ s, MvPowerSeries.constantCoeff (f j).val = 0) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (∑ j ∈ s, f j).val =
      ∑ j ∈ s, MvPowerSeries.coeff (Finsupp.single i 1) (f j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      coeff_single_one_add_point F (hf a (Finset.mem_insert_self a s))
        (constantCoeff_sum_point F s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) i,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert ha]

end LinearPart

/-! ### 2. Torus Borel Euler Classes and Localization Injectivity -/

section TorusBorel

/-- Torus Borel Euler point $\sum_{j = 1}^r \mu_j \cdot_F C_j \in F(\mathfrak{m}_r)$ of a character
$\mu : \mathrm{Fin}\, r \to \mathbb{Z}$. -/
def torusBorelEulerPoint {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {r : ℕ} (μ : Fin r → ℤ) : F.Point (Fin r) :=
  ∑ j : Fin r, μ j • borelCoordPoint F j

/-- Torus Borel Euler power series $e_F(\mu) \in R\llbracket C_1, \dots, C_r \rrbracket$. -/
def torusBorelEuler {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {r : ℕ} (μ : Fin r → ℤ) : MvPowerSeries (Fin r) R :=
  (torusBorelEulerPoint F μ).val

@[simp, grind =]
theorem torusBorelEuler_zero {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm] (r : ℕ) :
    torusBorelEuler F (0 : Fin r → ℤ) = 0 := by
  simp [torusBorelEuler, torusBorelEulerPoint]

/-- The $i$-th standard coordinate character $\mathrm{Pi.single}\, i\, 1$ has Borel Euler class
$C_i = X_i$. -/
@[simp, grind =]
theorem torusBorelEuler_single {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {r : ℕ} (i : Fin r) :
    torusBorelEuler F (Pi.single i (1 : ℤ)) = MvPowerSeries.X i := by
  have hpt : torusBorelEulerPoint F (Pi.single i (1 : ℤ)) = borelCoordPoint F i := by
    rw [torusBorelEulerPoint, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  exact (congrArg Subtype.val hpt).trans (val_borelCoordPoint F i)

/-- Formal-group additivity $e_F(\mu + \nu) = e_F(\mu) +_F e_F(\nu)$. -/
theorem torusBorelEuler_add {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {r : ℕ} (μ ν : Fin r → ℤ) :
    torusBorelEuler F (μ + ν) =
      F.toPowerSeries.subst ![torusBorelEuler F μ, torusBorelEuler F ν] := by
  have hpt : torusBorelEulerPoint F (μ + ν) =
      torusBorelEulerPoint F μ + torusBorelEulerPoint F ν := by
    simp only [torusBorelEulerPoint, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
  exact congrArg Subtype.val hpt

/-- Conjugate character rule $e_F(-\mu) = i_F(e_F(\mu))$. -/
theorem torusBorelEuler_neg {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {r : ℕ} (μ : Fin r → ℤ) :
    torusBorelEuler F (-μ) = PowerSeries.subst (torusBorelEuler F μ) F.addInvX := by
  have hpt : torusBorelEulerPoint F (-μ) = -torusBorelEulerPoint F μ := by
    simp only [torusBorelEulerPoint, Pi.neg_apply, neg_zsmul, Finset.sum_neg_distrib]
  exact congrArg Subtype.val hpt

/-- Every torus Borel Euler class has zero constant coefficient. -/
@[simp]
theorem constantCoeff_torusBorelEuler {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {r : ℕ} (μ : Fin r → ℤ) :
    MvPowerSeries.constantCoeff (torusBorelEuler F μ) = 0 :=
  constantCoeff_sum_point F Finset.univ (fun j ↦ μ j • borelCoordPoint F j) fun j _ ↦
    constantCoeff_zsmul_point F (constantCoeff_borelCoordPoint F j) (μ j)

/-- Every torus Borel Euler class admits formal substitution (`PowerSeries.HasSubst`). -/
theorem hasSubst_torusBorelEuler {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {r : ℕ} (μ : Fin r → ℤ) :
    PowerSeries.HasSubst (torusBorelEuler F μ) :=
  (torusBorelEulerPoint F μ).prop

/-- Linear coefficient formula $[C_i] e_F(\mu) = \mu_i \cdot 1_R$. -/
@[simp, grind =]
theorem coeff_single_one_torusBorelEuler {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {r : ℕ} (μ : Fin r → ℤ) (i : Fin r) :
    MvPowerSeries.coeff (Finsupp.single i 1) (torusBorelEuler F μ) = (μ i : R) := by
  rw [torusBorelEuler, torusBorelEulerPoint,
    coeff_single_one_sum_point F Finset.univ _ (fun j _ ↦
      constantCoeff_zsmul_point F (constantCoeff_borelCoordPoint F j) (μ j)) i]
  rw [Finset.sum_eq_single i]
  · rw [coeff_single_one_zsmul_point F (constantCoeff_borelCoordPoint F i) (μ i) i,
      val_borelCoordPoint, MvPowerSeries.coeff_X, ite_eq_left rfl, zsmul_one]
  · intro j _ hji
    rw [coeff_single_one_zsmul_point F (constantCoeff_borelCoordPoint F j) (μ j) i,
      val_borelCoordPoint, MvPowerSeries.coeff_X,
      ite_eq_right (fun h ↦ hji (Finsupp.single_left_injective one_ne_zero h).symm), smul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Over any characteristic-zero nontrivial ring (in particular any characteristic-zero domain),
$e_F(\mu) \neq 0$ for every $\mu \neq 0$. -/
theorem torusBorelEuler_ne_zero_of_ne_zero {R : Type*} [CommRing R] [CharZero R]
    (F : FormalGroup R) [F.IsComm] {r : ℕ} {μ : Fin r → ℤ} (hμ : μ ≠ 0) :
    torusBorelEuler F μ ≠ 0 := by
  have hex : ∃ i : Fin r, μ i ≠ 0 := by
    by_contra hall; push Not at hall; exact hμ (funext hall)
  rcases hex with ⟨i, hi⟩
  intro he0
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) he0
  rw [coeff_single_one_torusBorelEuler, map_zero, Int.cast_eq_zero] at hc
  exact hi hc

/-- Submonoid $S_F^{\mathrm{tor}}(r) \subseteq R\llbracket C_1, \dots, C_r \rrbracket$
generated by $\{e_F(\mu) \mid \mu \neq 0\}$. -/
@[expose] def torusBorelEulerSubmonoid {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (r : ℕ) : Submonoid (MvPowerSeries (Fin r) R) :=
  Submonoid.closure {torusBorelEuler F μ | (μ : Fin r → ℤ) (_ : μ ≠ 0)}

theorem torusBorelEuler_mem_submonoid {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {r : ℕ} {μ : Fin r → ℤ} (hμ : μ ≠ 0) :
    torusBorelEuler F μ ∈ torusBorelEulerSubmonoid F r :=
  Submonoid.subset_closure ⟨μ, hμ, rfl⟩

/-- Over an integral domain of characteristic zero, $S_F^{\mathrm{tor}}(r)$ consists strictly of
non-zero-divisors. -/
theorem torusBorelEulerSubmonoid_le_nonZeroDivisors {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] (F : FormalGroup R) [F.IsComm] (r : ℕ) :
    torusBorelEulerSubmonoid F r ≤ nonZeroDivisors (MvPowerSeries (Fin r) R) := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (torusBorelEuler_ne_zero_of_ne_zero F hμ)

/-- **Injectivity of torus Borel Euler localization**: over an integral domain of characteristic
zero, $\lambda_r : R\llbracket C_1, \dots, C_r \rrbracket \to S_F^{\mathrm{tor}}(r)^{-1}
R\llbracket C_1, \dots, C_r \rrbracket$ is injective. -/
theorem injective_torusBorelLocalization {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (F : FormalGroup R) [F.IsComm] (r : ℕ) (L : Type*) [CommRing L]
    [Algebra (MvPowerSeries (Fin r) R) L] [IsLocalization (torusBorelEulerSubmonoid F r) L] :
    Function.Injective (algebraMap (MvPowerSeries (Fin r) R) L) :=
  IsLocalization.injective L (torusBorelEulerSubmonoid_le_nonZeroDivisors F r)

end TorusBorel

/-! ### 3. Elementary-Abelian $2$-Group Borel Euler Classes and Localization Injectivity -/

section ElemTwoBorel

/-- When $[2]_F(X) = 0$, every formal-group point has order dividing $2$ ($2 \cdot_F x = 0$). -/
theorem two_nsmul_point_eq_zero {R σ : Type*} [CommRing R] (F : FormalGroup R)
    (h2 : F.nsmulSeries 2 = 0) (x : F.Point σ) :
    (2 : ℕ) • x = 0 := by
  apply Subtype.ext
  rw [← F.subst_nsmulSeries x 2, h2, PowerSeries.subst_zero, FormalGroup.zero_apply]

private lemma add_self_point_eq_zero {R σ : Type*} [CommRing R] (F : FormalGroup R)
    (h2 : F.nsmulSeries 2 = 0) (x : F.Point σ) :
    x + x = 0 := by
  rw [← two_nsmul, two_nsmul_point_eq_zero F h2]

/-- Elementary-abelian $2$-group Borel Euler point
$\sum_{j : \alpha_j \neq 0}^F C_j \in F(\mathfrak{m}_k)$ of a character
$\alpha : \mathrm{Fin}\, k \to \mathbb{Z}/2\mathbb{Z}$. -/
def elemTwoBorelEulerPoint {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {k : ℕ} (α : Fin k → ZMod 2) : F.Point (Fin k) :=
  ∑ j : Fin k, if α j = 0 then 0 else borelCoordPoint F j

/-- Elementary-abelian $2$-group Borel Euler power series
$e_F^{(2)}(\alpha) \in R\llbracket C_1, \dots, C_k \rrbracket$. -/
def elemTwoBorelEuler {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {k : ℕ} (α : Fin k → ZMod 2) : MvPowerSeries (Fin k) R :=
  (elemTwoBorelEulerPoint F α).val

@[simp, grind =]
theorem elemTwoBorelEuler_zero {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm] (k : ℕ) :
    elemTwoBorelEuler F (0 : Fin k → ZMod 2) = 0 := by
  simp [elemTwoBorelEuler, elemTwoBorelEulerPoint]

/-- $\mathbb{Z}/2\mathbb{Z}$-additivity $e_F^{(2)}(\alpha + \beta) = e_F^{(2)}(\alpha) +_F
e_F^{(2)}(\beta)$ when $[2]_F(X) = 0$. -/
theorem elemTwoBorelEuler_add {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (h2 : F.nsmulSeries 2 = 0) {k : ℕ} (α β : Fin k → ZMod 2) :
    elemTwoBorelEuler F (α + β) =
      F.toPowerSeries.subst ![elemTwoBorelEuler F α, elemTwoBorelEuler F β] := by
  have hpt : elemTwoBorelEulerPoint F (α + β) =
      elemTwoBorelEulerPoint F α + elemTwoBorelEulerPoint F β := by
    simp only [elemTwoBorelEulerPoint, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if α j + β j = 0 then (0 : F.Point (Fin k)) else borelCoordPoint F j) = _
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hz2 (α j) with hα0 | hα1 <;> rcases hz2 (β j) with hβ0 | hβ1
    · rw [hα0, hβ0]; simp
    · rw [hα0, hβ1]; simp [h1]
    · rw [hα1, hβ0]; simp [h1]
    · rw [hα1, hβ1, h11]; simp [h1, add_self_point_eq_zero F h2]
  exact congrArg Subtype.val hpt

/-- Every elementary-abelian Borel Euler class has zero constant term. -/
@[simp]
theorem constantCoeff_elemTwoBorelEuler {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {k : ℕ} (α : Fin k → ZMod 2) :
    MvPowerSeries.constantCoeff (elemTwoBorelEuler F α) = 0 :=
  constantCoeff_sum_point F Finset.univ _ fun j _ ↦ by
    by_cases hα : α j = 0 <;> simp [hα]

/-- Linear coefficient formula $[C_i] e_F^{(2)}(\alpha) = 1$ if $\alpha_i \neq 0$ and $0$ if
$\alpha_i = 0$. -/
@[simp, grind =]
theorem coeff_single_one_elemTwoBorelEuler {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {k : ℕ} (α : Fin k → ZMod 2) (i : Fin k) :
    MvPowerSeries.coeff (Finsupp.single i 1) (elemTwoBorelEuler F α) =
      if α i = 0 then 0 else 1 := by
  rw [elemTwoBorelEuler, elemTwoBorelEulerPoint,
    coeff_single_one_sum_point F Finset.univ _ (fun j _ ↦ by
      by_cases hα : α j = 0 <;> simp [hα]) i]
  rw [Finset.sum_eq_single i]
  · by_cases hα : α i = 0
    · simp [hα]
    · simp [hα, MvPowerSeries.coeff_X]
  · intro j _ hji
    by_cases hα : α j = 0
    · simp [hα]
    · simp [hα, MvPowerSeries.coeff_X,
        ite_eq_right (fun h ↦ hji (Finsupp.single_left_injective one_ne_zero h).symm)]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Over any nontrivial ring $R$, $e_F^{(2)}(\alpha) \neq 0$ for every $\alpha \neq 0$. -/
theorem elemTwoBorelEuler_ne_zero_of_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (F : FormalGroup R) [F.IsComm] {k : ℕ} {α : Fin k → ZMod 2} (hα : α ≠ 0) :
    elemTwoBorelEuler F α ≠ 0 := by
  have hex : ∃ i : Fin k, α i ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  rcases hex with ⟨i, hi⟩
  intro he0
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) he0
  rw [coeff_single_one_elemTwoBorelEuler, ite_eq_right hi, map_zero] at hc
  exact one_ne_zero hc

/-- Multiplicative submonoid $S_F^{(2)}(k) \subseteq R\llbracket C_1, \dots, C_k \rrbracket$
generated by $\{e_F^{(2)}(\alpha) \mid \alpha \neq 0\}$. -/
@[expose] def elemTwoBorelEulerSubmonoid {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (k : ℕ) : Submonoid (MvPowerSeries (Fin k) R) :=
  Submonoid.closure {elemTwoBorelEuler F α | (α : Fin k → ZMod 2) (_ : α ≠ 0)}

theorem elemTwoBorelEuler_mem_submonoid {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    {k : ℕ} {α : Fin k → ZMod 2} (hα : α ≠ 0) :
    elemTwoBorelEuler F α ∈ elemTwoBorelEulerSubmonoid F k :=
  Submonoid.subset_closure ⟨α, hα, rfl⟩

/-- Over an integral domain $R$, $S_F^{(2)}(k)$ consists strictly of non-zero-divisors. -/
theorem elemTwoBorelEulerSubmonoid_le_nonZeroDivisors {R : Type*} [CommRing R] [IsDomain R]
    (F : FormalGroup R) [F.IsComm] (k : ℕ) :
    elemTwoBorelEulerSubmonoid F k ≤ nonZeroDivisors (MvPowerSeries (Fin k) R) := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨α, hα, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (elemTwoBorelEuler_ne_zero_of_ne_zero F hα)

/-- **Injectivity of elementary-abelian $2$-group Borel localization**: over any integral domain
$R$, $\lambda_k : R\llbracket C_1, \dots, C_k \rrbracket \to S_F^{(2)}(k)^{-1}
R\llbracket C_1, \dots, C_k \rrbracket$ is injective. -/
theorem injective_elemTwoBorelLocalization {R : Type*} [CommRing R] [IsDomain R]
    (F : FormalGroup R) [F.IsComm] (k : ℕ) (L : Type*) [CommRing L]
    [Algebra (MvPowerSeries (Fin k) R) L] [IsLocalization (elemTwoBorelEulerSubmonoid F k) L] :
    Function.Injective (algebraMap (MvPowerSeries (Fin k) R) L) :=
  IsLocalization.injective L (elemTwoBorelEulerSubmonoid_le_nonZeroDivisors F k)

end ElemTwoBorel

/-! ### 4. Conjugate Euler Pole Cancellation and Universal Localized Bundling -/

section PoleCancellation

/-- Univariate pole-cancellation series $P_F(T) \in R\llbracket T \rrbracket$ satisfying
$T + i_F(T) = T \cdot i_F(T) \cdot P_F(T)$ and $P_F(0) = -[T^2] i_F(T)$. -/
def poleCancelSeries {R : Type*} [CommRing R] (F : FormalGroup R) : PowerSeries R :=
  let g : PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) F.addInvX
  let k : PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 2) F.addInvX
  let uNegOne : Rˣ := ⟨-1, -1, by ring, by ring⟩
  PowerSeries.invOfUnit g uNegOne * k

/-- Constant term $P_F(0) = -[T^2] i_F(T)$. -/
@[simp, grind =]
theorem constantCoeff_poleCancelSeries {R : Type*} [CommRing R] (F : FormalGroup R) :
    PowerSeries.constantCoeff (poleCancelSeries F) = -PowerSeries.coeff 2 F.addInvX := by
  let g : PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) F.addInvX
  let k : PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 2) F.addInvX
  let uNegOne : Rˣ := ⟨-1, -1, by ring, by ring⟩
  have huinv : (↑uNegOne⁻¹ : R) = -1 := rfl
  change PowerSeries.constantCoeff (PowerSeries.invOfUnit g uNegOne * k) = _
  rw [map_mul, PowerSeries.constantCoeff_invOfUnit, huinv]
  have hk0 : PowerSeries.constantCoeff k = PowerSeries.coeff 2 F.addInvX := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  rw [hk0]; ring

/-- Univariate identity $X + i_F(X) = X \cdot i_F(X) \cdot P_F(X)$ in $R\llbracket X \rrbracket$. -/
theorem X_add_addInvX_eq_mul_poleCancelSeries {R : Type*} [CommRing R] (F : FormalGroup R) :
    PowerSeries.X + F.addInvX = PowerSeries.X * F.addInvX * poleCancelSeries F := by
  let g : PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) F.addInvX
  let k : PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 2) F.addInvX
  let uNegOne : Rˣ := ⟨-1, -1, by ring, by ring⟩
  have hxg : PowerSeries.X * g = F.addInvX := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
        F.constantCoeff_addInvX]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hg0 : PowerSeries.constantCoeff g = uNegOne := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add,
      F.coeff_one_addInvX]
  have hginv : g * PowerSeries.invOfUnit g uNegOne = 1 :=
    PowerSeries.mul_invOfUnit g uNegOne hg0
  have h1g : 1 + g = PowerSeries.X * k := by
    ext n
    cases n with
    | zero =>
      rw [map_add, PowerSeries.coeff_zero_eq_constantCoeff, map_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add,
        F.coeff_one_addInvX, add_neg_cancel, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    | succ m =>
      rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
        PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  change PowerSeries.X + F.addInvX =
    PowerSeries.X * F.addInvX * (PowerSeries.invOfUnit g uNegOne * k)
  calc PowerSeries.X + F.addInvX = PowerSeries.X * (1 + g) := by rw [mul_add, mul_one, hxg]
    _ = PowerSeries.X * (PowerSeries.X * k) * (g * PowerSeries.invOfUnit g uNegOne) := by
        rw [h1g, hginv, mul_one]
    _ = PowerSeries.X * (PowerSeries.X * g) * (PowerSeries.invOfUnit g uNegOne * k) := by ring
    _ = PowerSeries.X * F.addInvX * (PowerSeries.invOfUnit g uNegOne * k) := by rw [hxg]

/-- Substituted pole-cancellation power series $q_F(u) = P_F(u) \in R\llbracket \sigma \rrbracket$
for any substitutable $u$. -/
def poleCancelSubst {R σ : Type*} [CommRing R] (F : FormalGroup R) {u : MvPowerSeries σ R}
    (_hu : PowerSeries.HasSubst u) : MvPowerSeries σ R :=
  PowerSeries.subst u (poleCancelSeries F)

/-- Multivariate identity $u + i_F(u) = u \cdot i_F(u) \cdot q_F(u)$. -/
theorem add_subst_addInvX_eq_mul_poleCancelSubst {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {u : MvPowerSeries σ R} (hu : PowerSeries.HasSubst u) :
    u + PowerSeries.subst u F.addInvX =
      u * PowerSeries.subst u F.addInvX * poleCancelSubst F hu := by
  have h := congrArg (PowerSeries.substAlgHom hu) (X_add_addInvX_eq_mul_poleCancelSeries F)
  simpa only [map_add, map_mul, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom,
    poleCancelSubst] using h

/-- Constant term $q_F(u)(0) = -[T^2] i_F(T)$ whenever $u$ has zero constant term. -/
@[simp, grind =]
theorem constantCoeff_poleCancelSubst {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {u : MvPowerSeries σ R} (hu : PowerSeries.HasSubst u)
    (hu0 : MvPowerSeries.constantCoeff u = 0) :
    MvPowerSeries.constantCoeff (poleCancelSubst F hu) = -PowerSeries.coeff 2 F.addInvX := by
  rw [poleCancelSubst, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hu0,
    constantCoeff_poleCancelSeries]
  simp

/-- **Conjugate Borel Euler pole cancellation**: in any localization $S^{-1} R\llbracket \sigma
\rrbracket$, if $u$ is substitutable and both $u$ and $i_F(u)$ belong to $S$, then
$1/u + 1/i_F(u) = \lambda(q_F(u)) \in \mathrm{im}(\lambda)$. -/
theorem mk_one_add_mk_one_subst_addInvX_eq_algebraMap {R σ : Type*} [CommRing R]
    (F : FormalGroup R) {S : Submonoid (MvPowerSeries σ R)} (L : Type*) [CommRing L]
    [Algebra (MvPowerSeries σ R) L] [IsLocalization S L]
    {u : MvPowerSeries σ R} (hu : PowerSeries.HasSubst u)
    (huS : u ∈ S) (hiuS : PowerSeries.subst u F.addInvX ∈ S) :
    IsLocalization.mk' L 1 ⟨u, huS⟩ +
      IsLocalization.mk' L 1 ⟨PowerSeries.subst u F.addInvX, hiuS⟩ =
      algebraMap (MvPowerSeries σ R) L (poleCancelSubst F hu) := by
  let su : S := ⟨u, huS⟩
  let siu : S := ⟨PowerSeries.subst u F.addInvX, hiuS⟩
  have hunit_u : IsUnit (algebraMap (MvPowerSeries σ R) L su) := IsLocalization.map_units L su
  have hunit_iu : IsUnit (algebraMap (MvPowerSeries σ R) L siu) := IsLocalization.map_units L siu
  apply hunit_u.mul_right_injective
  apply hunit_iu.mul_right_injective
  dsimp only
  rw [mul_add, mul_add]
  have h1 : algebraMap (MvPowerSeries σ R) L siu.1 *
      (algebraMap (MvPowerSeries σ R) L su.1 * IsLocalization.mk' L 1 su) =
      algebraMap (MvPowerSeries σ R) L siu.1 := by
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self, mul_one]
  have h2 : algebraMap (MvPowerSeries σ R) L siu.1 *
      (algebraMap (MvPowerSeries σ R) L su.1 * IsLocalization.mk' L 1 siu) =
      algebraMap (MvPowerSeries σ R) L su.1 := by
    rw [← mul_assoc,
      mul_comm (algebraMap (MvPowerSeries σ R) L siu.1) (algebraMap (MvPowerSeries σ R) L su.1),
      mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self, mul_one]
  rw [h1, h2]
  change algebraMap (MvPowerSeries σ R) L (PowerSeries.subst u F.addInvX) +
      algebraMap (MvPowerSeries σ R) L u =
    algebraMap (MvPowerSeries σ R) L (PowerSeries.subst u F.addInvX) *
      (algebraMap (MvPowerSeries σ R) L u *
        algebraMap (MvPowerSeries σ R) L (poleCancelSubst F hu))
  rw [← map_add, add_comm, add_subst_addInvX_eq_mul_poleCancelSubst F hu, map_mul, map_mul]
  ring

/-- Universal localized normal-data $R$-algebra homomorphism $\Lambda_R(\rho) \to_R L$ into any
commutative $R$-algebra $L$ equipped with invertible Euler targets `eUnit : J → Lˣ` and polynomial
targets `yVal : NormalDataVar rankV → L`. -/
def localizedNormalDataAlgHom (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ)
    {L : Type*} [CommRing L] [Algebra R L] (eUnit : J → Lˣ) (yVal : NormalDataVar rankV → L) :
    NormalDataRing R rankV →ₐ[R] L :=
  let monHom : Multiplicative (J →₀ ℤ) →* L :=
    { toFun := fun m ↦ ↑((Multiplicative.toAdd m).prod fun V n ↦ (eUnit V)⁻¹ ^ n)
      map_one' := by
        change ↑((0 : J →₀ ℤ).prod fun V n ↦ (eUnit V)⁻¹ ^ n) = (1 : L)
        rw [Finsupp.prod_zero_index, Units.val_one]
      map_mul' := fun m₁ m₂ ↦ by
        have hm : Multiplicative.toAdd (m₁ * m₂) =
            Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂ := rfl
        rw [hm, Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _),
          Units.val_mul] }
  AddMonoidAlgebra.liftNCAlgHom (MvPolynomial.aeval yVal) monHom fun _ _ ↦ Commute.all _ _

@[simp, grind =]
theorem localizedNormalDataAlgHom_normalEuler (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) {L : Type*} [CommRing L] [Algebra R L]
    (eUnit : J → Lˣ) (yVal : NormalDataVar rankV → L) (V : J) :
    localizedNormalDataAlgHom R rankV eUnit yVal (normalEuler R rankV V) = (eUnit V : L) := by
  have h : (MvPolynomial.aeval (R := R) yVal) 1 = 1 := map_one _
  rw [localizedNormalDataAlgHom, normalEuler_def, AddMonoidAlgebra.coe_liftNCAlgHom,
    AddMonoidAlgebra.liftNC_single]
  change (MvPolynomial.aeval (R := R) yVal) 1 *
      ↑((Finsupp.single V (-1 : ℤ)).prod fun W n ↦ (eUnit W)⁻¹ ^ n) = (eUnit V : L)
  rw [h, one_mul, Finsupp.prod_single_index (zpow_zero _), zpow_neg_one, inv_inv]

@[simp, grind =]
theorem localizedNormalDataAlgHom_normalEulerInv (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) {L : Type*} [CommRing L] [Algebra R L]
    (eUnit : J → Lˣ) (yVal : NormalDataVar rankV → L) (V : J) :
    localizedNormalDataAlgHom R rankV eUnit yVal (normalEulerInv R rankV V) =
      (↑(eUnit V)⁻¹ : L) := by
  have h : (MvPolynomial.aeval (R := R) yVal) 1 = 1 := map_one _
  rw [localizedNormalDataAlgHom, normalEulerInv_def, AddMonoidAlgebra.coe_liftNCAlgHom,
    AddMonoidAlgebra.liftNC_single]
  change (MvPolynomial.aeval (R := R) yVal) 1 *
      ↑((Finsupp.single V (1 : ℤ)).prod fun W n ↦ (eUnit W)⁻¹ ^ n) = (↑(eUnit V)⁻¹ : L)
  rw [h, one_mul, Finsupp.prod_single_index (zpow_zero _), zpow_one]

@[simp, grind =]
theorem localizedNormalDataAlgHom_normalVar (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) {L : Type*} [CommRing L] [Algebra R L]
    (eUnit : J → Lˣ) (yVal : NormalDataVar rankV → L) (V : J) (d : ℕ) (hd : rankV V + 1 ≤ d) :
    localizedNormalDataAlgHom R rankV eUnit yVal (normalVar R rankV V d hd) =
      yVal ⟨V, d, hd⟩ := by
  simp [localizedNormalDataAlgHom, normalVar_def]

end PoleCancellation

end PaperLib.AlgebraicTopology

end
