module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.RingTheory.FormalGroup.Rescale.Basic
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import TauCeti.Topology.CWComplex.Classical.ComplexProjective

import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.ComplexProjective
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.FormalGroup.Logarithm.Rescale
import TauCeti.RingTheory.FormalGroup.Rescale.Hom
import TauCeti.RingTheory.PowerSeries.SubstInv

/-!
# Hirzebruch Characteristic Series, Mischenko's Logarithm Theorem, and Projective Genera

This module formalizes the Hirzebruch characteristic-series correspondence between
one-dimensional formal group laws over commutative $\mathbb{Q}$-algebras and normalized power
series $Q \in 1 + T A\llbracket T \rrbracket$, Mischenko's logarithm theorem expressing the
formal logarithm coefficients of a formal group law in terms of the Hirzebruch projective genus
$\Phi_Q(\mathbb{CP}^n) = \mathrm{coeff}_n\bigl(Q(T)^{n+1}\bigr)$, the multiplicative-sequence
specialization on $\mathbb{CP}^n$, and the exact projective-space evaluations for the additive,
topological Euler, Bott-normalized Todd, and Hirzebruch $L$-signature genera.

## Main declarations

- `PaperLib.PowerSeries.IsNormalizedGenusSeries`, `PaperLib.PowerSeries.hirzebruchCoordinate`,
  `PaperLib.PowerSeries.hirzebruchFormalGroup`: normalized Hirzebruch characteristic series
  $Q(0) = 1$, the strict formal coordinate $P_Q(T) = T \cdot Q(T)^{-1}$, and the associated
  commutative formal group law $F_Q(X, Y) = P_Q\bigl(L_Q(X) + L_Q(Y)\bigr)$ over arbitrary
  commutative rings.
- `PaperLib.FormalGroup.expDivX`, `PaperLib.FormalGroup.hirzebruchSeries`,
  `PaperLib.FormalGroup.eq_hirzebruchSeries_iff`, `PaperLib.FormalGroup.hirzebruchEquiv`:
  divided formal exponential $\widetilde{\exp}_F$, Hirzebruch characteristic series
  $Q_F(T) = \widetilde{\exp}_F(T)^{-1}$, unique characterization $Q_F(T) \cdot \exp_F(T) = T$,
  and the exact bijection
  `FormalGroup A ≃ {Q : A⟦X⟧ // PaperLib.PowerSeries.IsNormalizedGenusSeries Q}` over
  commutative $\mathbb{Q}$-algebras.
- `PaperLib.PowerSeries.projectiveGenus`,
  `PaperLib.PowerSeries.aeval_choose_multiplicativeSequence_eq_projectiveGenus`,
  `PaperLib.FormalGroup.todd`: the Hirzebruch projective genus $\Phi_Q(\mathbb{CP}^n)$, its
  agreement with Hirzebruch's multiplicative sequence evaluated at $c_j = \binom{n+1}{j}$, and
  the Bott-normalized Todd formal group law $F_{\mathrm{Td}}(X, Y) = X + Y - X Y$.
- `PaperLib.FormalGroup.nsmul_coeff_succ_log_eq_projectiveGenus`,
  `PaperLib.FormalGroup.coeff_succ_log_eq_projectiveGenus`,
  `PaperLib.FormalGroup.log_eq_mk_projectiveGenus`: Mischenko's theorem identifying
  $\mathrm{coeff}_{n+1}(\log_F)$ with $\frac{1}{n+1} \Phi_{Q_F}(\mathbb{CP}^n)$.
- `PaperLib.PowerSeries.artanhSeries`, `PaperLib.PowerSeries.projectiveGenus_one_add_X`,
  `PaperLib.PowerSeries.projectiveGenus_bernoulli'PowerSeries`,
  `PaperLib.PowerSeries.projectiveGenus_hirzebruchLSeries`: formal inverse hyperbolic tangent
  series $\mathrm{artanh}(X)$ and classical projective-space genus evaluations for ordinary
  cohomology, Euler characteristic, Todd genus, and Hirzebruch $L$-genus.

## References

- F. Hirzebruch, *Topological Methods in Algebraic Geometry*, Springer, 1966,
  doi:10.1007/978-3-662-30697-0.
- S. P. Novikov, *The methods of algebraic topology from the viewpoint of cobordism theory*
  (Appendix 1 by A. S. Miščenko), Math. USSR-Izv. **1** (1967),
  doi:10.1070/im1967v001n04abeh000591.
- D. Quillen, *On the formal group laws of unoriented and complex cobordism theory*,
  Bull. Amer. Math. Soc. **75** (1969), doi:10.1090/s0002-9904-1969-12401-8.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974.
- M. Hazewinkel, *Formal Groups and Applications*, Academic Press, 1978, ISBN 0-12-335150-2.
- F. Hirzebruch, *Manifolds and Modular Forms*, Vieweg, 1992, doi:10.1007/978-3-663-14045-0.
-/

public section

open scoped PowerSeries

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-! ### Normalized Hirzebruch series and projective genera -/

section Semiring

variable {A : Type*} [Semiring A]

/-- A formal power series $Q \in A\llbracket X \rrbracket$ is a **normalized Hirzebruch genus
series** if its constant term equals $1$, i.e., $Q(0) = 1$. -/
class IsNormalizedGenusSeries (Q : A⟦X⟧) : Prop where
  /-- The constant coefficient of a normalized Hirzebruch series equals $1$. -/
  constantCoeff_eq_one : constantCoeff Q = 1

/-- Explicit characterization of `PaperLib.PowerSeries.IsNormalizedGenusSeries` as equality of
the constant coefficient with $1$. -/
@[grind =] theorem isNormalizedGenusSeries_iff {Q : A⟦X⟧} :
    IsNormalizedGenusSeries Q ↔ constantCoeff Q = 1 :=
  ⟨fun h ↦ h.constantCoeff_eq_one, fun h ↦ ⟨h⟩⟩

/-- The constant coefficient of a normalized Hirzebruch series $Q$ equals $1$. -/
theorem constantCoeff_of_isNormalizedGenusSeries (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    constantCoeff Q = 1 :=
  IsNormalizedGenusSeries.constantCoeff_eq_one

/-- The identity power series $1$ is a normalized Hirzebruch series. -/
instance instIsNormalizedGenusSeriesOne : IsNormalizedGenusSeries (1 : A⟦X⟧) where
  constantCoeff_eq_one := map_one _

/-- Any linear series $1 + c X$ is a normalized Hirzebruch series. -/
instance instIsNormalizedGenusSeriesOneAddCMulX (c : A) :
    IsNormalizedGenusSeries (1 + C c * X : A⟦X⟧) where
  constantCoeff_eq_one := by simp

/-- The Euler characteristic series $1 + X$ is a normalized Hirzebruch series. -/
instance instIsNormalizedGenusSeriesOneAddX : IsNormalizedGenusSeries (1 + X : A⟦X⟧) where
  constantCoeff_eq_one := by simp

/-- Normalized Hirzebruch series are closed under multiplication. -/
instance instIsNormalizedGenusSeriesMul (P Q : A⟦X⟧)
    [IsNormalizedGenusSeries P] [IsNormalizedGenusSeries Q] :
    IsNormalizedGenusSeries (P * Q) where
  constantCoeff_eq_one := by
    rw [map_mul, constantCoeff_of_isNormalizedGenusSeries P,
      constantCoeff_of_isNormalizedGenusSeries Q, mul_one]

/-- Normalized Hirzebruch series are closed under natural-number powers. -/
instance instIsNormalizedGenusSeriesPow (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] (n : ℕ) :
    IsNormalizedGenusSeries (Q ^ n) where
  constantCoeff_eq_one := by
    rw [map_pow, constantCoeff_of_isNormalizedGenusSeries Q, one_pow]

/-- Base change along a semiring homomorphism preserves normalized Hirzebruch series. -/
theorem IsNormalizedGenusSeries.map {B : Type*} [Semiring B] (f : A →+* B) (Q : A⟦X⟧)
    [IsNormalizedGenusSeries Q] : IsNormalizedGenusSeries (Q.map f) where
  constantCoeff_eq_one := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_of_isNormalizedGenusSeries Q, map_one]

/-- Base change along a semiring homomorphism preserves normalized Hirzebruch series. -/
instance instIsNormalizedGenusSeriesMap {B : Type*} [Semiring B] (f : A →+* B) (Q : A⟦X⟧)
    [hQ : IsNormalizedGenusSeries Q] : IsNormalizedGenusSeries (Q.map f) :=
  hQ.map f

/-- Coercing from the subtype `{Q : A⟦X⟧ // IsNormalizedGenusSeries Q}` carries the normalized
Hirzebruch series instance. -/
instance instIsNormalizedGenusSeriesSubtypeVal
    (Q : {Q : A⟦X⟧ // IsNormalizedGenusSeries Q}) : IsNormalizedGenusSeries Q.1 :=
  Q.2

/-- The **Hirzebruch projective genus** $\Phi_Q(\mathbb{CP}^n) := \mathrm{coeff}_n(Q^{n+1}) \in A$
associated to a formal power series $Q \in A\llbracket X \rrbracket$ at complex dimension $n$. -/
noncomputable def projectiveGenus (Q : A⟦X⟧) (n : ℕ) : A :=
  coeff n (Q ^ (n + 1))

/-- Explicit unfolding formula for `PaperLib.PowerSeries.projectiveGenus`. -/
theorem projectiveGenus_def (Q : A⟦X⟧) (n : ℕ) :
    projectiveGenus Q n = coeff n (Q ^ (n + 1)) := by rfl

/-- The degree-$0$ projective Hirzebruch genus `projectiveGenus Q 0` equals `constantCoeff Q`. -/
@[simp, grind =] theorem projectiveGenus_zero (Q : A⟦X⟧) :
    projectiveGenus Q 0 = constantCoeff Q := by
  rw [projectiveGenus_def, zero_add, pow_one, coeff_zero_eq_constantCoeff]

/-- On $\mathbb{CP}^0 = \mathrm{pt}$, any normalized Hirzebruch genus evaluates to $1$. -/
theorem projectiveGenus_zero_of_isNormalizedGenusSeries (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    projectiveGenus Q 0 = 1 := by
  rw [projectiveGenus_zero, constantCoeff_of_isNormalizedGenusSeries Q]

/-- Base change along a semiring homomorphism commutes with
`PaperLib.PowerSeries.projectiveGenus`. -/
@[simp] theorem map_projectiveGenus {B : Type*} [Semiring B] (f : A →+* B) (Q : A⟦X⟧) (n : ℕ) :
    projectiveGenus (Q.map f) n = f (projectiveGenus Q n) := by
  rw [projectiveGenus_def, projectiveGenus_def, ← map_pow, coeff_map]

/-- Over any nontrivial semiring, there exists a nonconstant normalized Hirzebruch series
distinct from $1$. -/
theorem exists_isNormalizedGenusSeries [Nontrivial A] :
    ∃ Q : A⟦X⟧, Q ≠ 1 ∧ IsNormalizedGenusSeries Q := by
  refine ⟨1 + X, fun h ↦ ?_, inferInstance⟩
  have h1 := congrArg (coeff 1) h
  simp at h1

/-- Over any nontrivial semiring, there exists a power series that is not a normalized Hirzebruch
series. -/
theorem exists_not_isNormalizedGenusSeries [Nontrivial A] :
    ∃ Q : A⟦X⟧, ¬ IsNormalizedGenusSeries Q :=
  ⟨0, by simp [isNormalizedGenusSeries_iff]⟩

end Semiring

/-! ### Classical normalized characteristic series instances -/

section ClassicalInstances

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- Mathlib's Todd series `bernoulli'PowerSeries A` is a normalized Hirzebruch series. -/
instance instIsNormalizedGenusSeriesBernoulli'PowerSeries :
    IsNormalizedGenusSeries (bernoulli'PowerSeries A) where
  constantCoeff_eq_one := TauCeti.constantCoeff_bernoulli'PowerSeries A

/-- Hirzebruch's $L$-series `TauCeti.hirzebruchLSeries A` is a normalized Hirzebruch series. -/
instance instIsNormalizedGenusSeriesHirzebruchLSeries :
    IsNormalizedGenusSeries (TauCeti.hirzebruchLSeries A) where
  constantCoeff_eq_one := TauCeti.constantCoeff_hirzebruchLSeries A

/-- The $\hat{A}$-series `TauCeti.aHatSeries A` is a normalized Hirzebruch series. -/
instance instIsNormalizedGenusSeriesAHatSeries :
    IsNormalizedGenusSeries (TauCeti.aHatSeries A) where
  constantCoeff_eq_one := TauCeti.constantCoeff_aHatSeries A

end ClassicalInstances

/-! ### Hirzebruch formal coordinates and formal group laws over arbitrary commutative rings -/

section CommRing

variable {A : Type*} [CommRing A]

/-- Every normalized Hirzebruch series over a commutative ring is a unit in $A\llbracket X
\rrbracket$. -/
theorem isUnit_of_isNormalizedGenusSeries (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    IsUnit Q :=
  isUnit_iff_constantCoeff.mpr
    ((constantCoeff_of_isNormalizedGenusSeries Q).symm ▸ isUnit_one)

/-- Every normalized Hirzebruch series has unit constant coefficient. -/
theorem isUnit_constantCoeff_of_isNormalizedGenusSeries (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    IsUnit (constantCoeff Q) :=
  (constantCoeff_of_isNormalizedGenusSeries Q).symm ▸ isUnit_one

/-- The strict formal coordinate $P_Q(T) = T \cdot Q(T)^{-1}$ associated to a normalized
Hirzebruch series $Q \in A\llbracket T \rrbracket$ over any commutative ring $A$. -/
noncomputable def hirzebruchCoordinate (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    TauCeti.FormalCoordinate A where
  toPowerSeries := lagrangeParam Q (isUnit_constantCoeff_of_isNormalizedGenusSeries Q)
  constantCoeff_toPowerSeries :=
    constantCoeff_lagrangeParam Q (isUnit_constantCoeff_of_isNormalizedGenusSeries Q)
  isUnit_coeff_one :=
    isUnit_coeff_one_lagrangeParam Q (isUnit_constantCoeff_of_isNormalizedGenusSeries Q)

/-- Explicit unfolding formula for the underlying series of `PowerSeries.hirzebruchCoordinate`. -/
theorem hirzebruchCoordinate_def (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    (hirzebruchCoordinate Q).toPowerSeries =
      lagrangeParam Q (isUnit_constantCoeff_of_isNormalizedGenusSeries Q) := by rfl

/-- The inverse of `hirzebruchCoordinate Q` in `TauCeti.FormalCoordinate A` has underlying series
`lagrangeSeries Q _`, the compositional inverse $L_Q = P_Q^{\langle -1 \rangle}$. -/
theorem toPowerSeries_inv_hirzebruchCoordinate (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    (hirzebruchCoordinate Q)⁻¹.toPowerSeries =
      lagrangeSeries Q (isUnit_constantCoeff_of_isNormalizedGenusSeries Q) := by
  rw [TauCeti.FormalCoordinate.toPowerSeries_inv, lagrangeSeries_def]
  rfl

/-- Multiplying the underlying series $P_Q(T) = T \cdot Q(T)^{-1}$ of `hirzebruchCoordinate Q` by
$Q(T)$ yields $T$. -/
theorem toPowerSeries_hirzebruchCoordinate_mul (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    (hirzebruchCoordinate Q).toPowerSeries * Q = X :=
  lagrangeParam_mul_self Q (isUnit_constantCoeff_of_isNormalizedGenusSeries Q)

/-- `hirzebruchCoordinate Q` is a strict formal coordinate: its linear coefficient equals $1$. -/
@[simp] theorem coeff_one_hirzebruchCoordinate (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    coeff 1 (hirzebruchCoordinate Q).toPowerSeries = 1 := by
  have h := congrArg (coeff 1) (toPowerSeries_hirzebruchCoordinate_mul Q)
  rw [coeff_one_X, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply,
    (hirzebruchCoordinate Q).constantCoeff_toPowerSeries, zero_mul, zero_add,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_of_isNormalizedGenusSeries Q, mul_one] at h
  exact h

/-- The linear coefficient unit of `hirzebruchCoordinate Q` is $1$. -/
@[simp] theorem linearCoeff_hirzebruchCoordinate (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    TauCeti.FormalCoordinate.linearCoeff (hirzebruchCoordinate Q) = 1 := by
  ext
  rw [TauCeti.FormalCoordinate.val_linearCoeff, Units.val_one, coeff_one_hirzebruchCoordinate]

/-- Base change along a ring homomorphism commutes with `PowerSeries.hirzebruchCoordinate`. -/
@[simp] theorem map_hirzebruchCoordinate {B : Type*} [CommRing B] (f : A →+* B) (Q : A⟦X⟧)
    [IsNormalizedGenusSeries Q] :
    TauCeti.FormalCoordinate.map f (hirzebruchCoordinate Q) = hirzebruchCoordinate (Q.map f) := by
  ext1
  rw [TauCeti.FormalCoordinate.toPowerSeries_map, hirzebruchCoordinate_def,
    hirzebruchCoordinate_def, map_lagrangeParam]

/-- The **Hirzebruch formal group law** $F_Q(X, Y) = P_Q\bigl(L_Q(X) + L_Q(Y)\bigr)$ associated
to a normalized Hirzebruch series $Q \in A\llbracket T \rrbracket$, constructed over *any*
commutative ring $A$ by transporting the additive formal group law $\mathbb{G}_a$ along the
strict formal coordinate `hirzebruchCoordinate Q`. -/
noncomputable def hirzebruchFormalGroup (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    FormalGroup A :=
  hirzebruchCoordinate Q • FormalGroup.𝔾ₐ

/-- Explicit unfolding formula for `PowerSeries.hirzebruchFormalGroup`. -/
theorem hirzebruchFormalGroup_def (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    hirzebruchFormalGroup Q = hirzebruchCoordinate Q • FormalGroup.𝔾ₐ := by rfl

/-- Over any commutative ring $A$, the Hirzebruch formal group law $F_Q$ is commutative. -/
instance instIsCommHirzebruchFormalGroup (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    (hirzebruchFormalGroup Q).IsComm := by
  rw [hirzebruchFormalGroup_def]
  infer_instance

/-- Base change along a ring homomorphism commutes with `PowerSeries.hirzebruchFormalGroup`. -/
@[simp] theorem map_hirzebruchFormalGroup {B : Type*} [CommRing B] (f : A →+* B) (Q : A⟦X⟧)
    [IsNormalizedGenusSeries Q] :
    (hirzebruchFormalGroup Q).map f = hirzebruchFormalGroup (Q.map f) := by
  rw [hirzebruchFormalGroup_def, FormalGroup.map_smul, FormalGroup.map_𝔾ₐ,
    map_hirzebruchCoordinate f Q, hirzebruchFormalGroup_def]

/-- The Hirzebruch coordinate of the constant series $1$ is the identity formal coordinate. -/
@[simp] theorem hirzebruchCoordinate_one :
    hirzebruchCoordinate (1 : A⟦X⟧) = 1 := by
  ext1
  have h := toPowerSeries_hirzebruchCoordinate_mul (1 : A⟦X⟧)
  rwa [mul_one, ← TauCeti.FormalCoordinate.toPowerSeries_one] at h

/-- The Hirzebruch formal group law of the constant series $1$ is the additive formal group law
$\mathbb{G}_a$. -/
@[simp] theorem hirzebruchFormalGroup_one :
    hirzebruchFormalGroup (1 : A⟦X⟧) = FormalGroup.𝔾ₐ := by
  rw [hirzebruchFormalGroup_def, hirzebruchCoordinate_one, one_smul]

end CommRing

/-! ### Multiplicative-sequence bridge on complex projective spaces -/

section MultiplicativeSequenceBridge

private theorem esymm_replicate_one {R : Type*} [CommSemiring R] (n : ℕ) :
    ∀ j : ℕ, (Multiset.replicate n (1 : R)).esymm j = (n.choose j : R) := by
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      simpa using Multiset.esymm_of_card_lt (s := (0 : Multiset R)) (n := j + 1) (by simp)
  | succ n ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      rw [Multiset.replicate_succ, Multiset.esymm_cons, ih (j + 1), ih j, one_mul,
        Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- **Multiplicative-sequence bridge for projective spaces.** Over *any* commutative ring $R$,
evaluating Hirzebruch's multiplicative sequence $(K_k)$ of $Q \in R\llbracket X \rrbracket$ in
$n + 1$ variables at the binomial Chern classes $c_j = \binom{n+1}{j}$ of $\mathcal{O}(1)^{\oplus
(n+1)}$ over $\mathbb{CP}^n$ recovers the projective genus $\Phi_Q(\mathbb{CP}^n)$. -/
theorem aeval_choose_multiplicativeSequence_eq_projectiveGenus {R : Type*} [CommRing R]
    (Q : R⟦X⟧) (n : ℕ) :
    MvPolynomial.aeval (fun j : Fin (n + 1) ↦ ((n + 1).choose (j + 1) : R))
        (Q.multiplicativeSequence (n + 1) n) =
      projectiveGenus Q n := by
  have hesymm : (fun j : Fin (n + 1) ↦ ((n + 1).choose (j + 1) : R)) =
      fun j : Fin (n + 1) ↦ (Multiset.replicate (n + 1) (1 : R)).esymm (j + 1) := by
    funext j
    exact (esymm_replicate_one (n + 1) (j + 1)).symm
  rw [hesymm, aeval_multiset_esymm_multiplicativeSequence Q (n + 1) n _
    (Multiset.card_replicate (n + 1) (1 : R)), projectiveGenus_def]
  simp [Algebra.algebraMap_self, pow_succ']

end MultiplicativeSequenceBridge

end PaperLib.PowerSeries

namespace PaperLib.FormalGroup

open _root_.FormalGroup

/-! ### The Todd formal group law and divided formal exponentials -/

section ToddLaw

variable {R : Type*} [CommRing R]

/-- **The Todd formal group law** $F_{\mathrm{Td}}(X, Y) = X + Y - X Y$ over any commutative ring
$R$: the Bott-normalized complex $K$-theory formal group law obtained by rescaling $\mathbb{G}_m$
by $-1$. -/
noncomputable def todd : FormalGroup R :=
  (FormalGroup.𝔾ₘ (R := R)).rescale (-1)

/-- Explicit unfolding formula for `FormalGroup.todd`. -/
theorem todd_def : (todd : FormalGroup R) = (FormalGroup.𝔾ₘ (R := R)).rescale (-1) := by rfl

/-- The underlying bivariate power series of the Todd formal group law is $X + Y - X Y$. -/
@[simp, grind =] theorem todd_toPowerSeries :
    (todd : FormalGroup R).toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  rw [todd_def, rescale_𝔾ₘ_toPowerSeries, neg_one_smul, sub_eq_add_neg]

/-- The Todd formal group law is commutative over any commutative ring. -/
instance instIsCommTodd : (todd : FormalGroup R).IsComm := by
  rw [todd_def]
  infer_instance

/-- Base change along a ring homomorphism preserves `FormalGroup.todd`. -/
@[simp] theorem map_todd {S : Type*} [CommRing S] (f : R →+* S) :
    (todd : FormalGroup R).map f = (todd : FormalGroup S) := by
  rw [todd_def, map_rescale, map_𝔾ₘ, map_neg, map_one, todd_def]

end ToddLaw

/-! ### Divided exponential, Hirzebruch characteristic series, and Mischenko's theorem -/

section RatAlgebra

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **Automatic commutativity over $\mathbb{Q}$-algebras.** Every one-dimensional formal group law
over a commutative $\mathbb{Q}$-algebra $A$ is commutative, as it is transported from
$\mathbb{G}_a$ along its formal exponential coordinate. -/
theorem isComm_of_ratAlgebra (F : FormalGroup A) : F.IsComm := by
  let φ : TauCeti.FormalCoordinate A :=
    { toPowerSeries := F.exp
      constantCoeff_toPowerSeries := F.constantCoeff_exp
      isUnit_coeff_one := by simp }
  have hφ : φ • (FormalGroup.𝔾ₐ : FormalGroup A) = F :=
    F.expHom.smul_eq F.expHom_toPowerSeries
  rw [← hφ]
  infer_instance

/-- The **divided formal exponential** $\widetilde{\exp}_F(T) = \sum_{k=0}^\infty e_{k+1} T^k \in
A\llbracket T \rrbracket$ of a formal group law $F$ over a commutative $\mathbb{Q}$-algebra $A$,
satisfying $T \cdot \widetilde{\exp}_F(T) = \exp_F(T)$. -/
noncomputable def expDivX (F : FormalGroup A) : A⟦X⟧ :=
  PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) F.exp

/-- Explicit unfolding formula for `PaperLib.FormalGroup.expDivX`. -/
theorem expDivX_def (F : FormalGroup A) :
    expDivX F = PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) F.exp := by rfl

/-- The $k$-th coefficient of `expDivX F` is the $(k + 1)$-st coefficient of `F.exp`. -/
@[simp, grind =] theorem coeff_expDivX (F : FormalGroup A) (k : ℕ) :
    PowerSeries.coeff k (expDivX F) = PowerSeries.coeff (k + 1) F.exp :=
  PowerSeries.coeff_mk k _

/-- Multiplying the divided exponential $\widetilde{\exp}_F(T)$ by $T$ recovers $\exp_F(T)$. -/
@[simp] theorem X_mul_expDivX (F : FormalGroup A) :
    PowerSeries.X * expDivX F = F.exp := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k => rw [PowerSeries.coeff_succ_X_mul, coeff_expDivX]

/-- Multiplying `expDivX F` on the right by `PowerSeries.X` recovers `F.exp`. -/
theorem expDivX_mul_X (F : FormalGroup A) :
    expDivX F * PowerSeries.X = F.exp := by
  rw [mul_comm, X_mul_expDivX]

/-- The divided formal exponential has constant coefficient $1$. -/
@[simp, grind =] theorem constantCoeff_expDivX (F : FormalGroup A) :
    PowerSeries.constantCoeff (expDivX F) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expDivX, Nat.zero_add,
    coeff_one_exp]

/-- Base change along a homomorphism of $\mathbb{Q}$-algebras commutes with `expDivX`. -/
@[simp]
theorem map_expDivX {B : Type*} [CommRing B] [Algebra ℚ B] (F : FormalGroup A) (ψ : A →+* B) :
    (expDivX F).map ψ = expDivX (F.map ψ) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_expDivX, coeff_expDivX, ← F.map_exp ψ, PowerSeries.coeff_map]

/-- The **Hirzebruch characteristic series** $Q_F(T) = \widetilde{\exp}_F(T)^{-1} \in A\llbracket
T \rrbracket$ of a one-dimensional formal group law $F$ over a commutative $\mathbb{Q}$-algebra
$A$, characterized by $Q_F(T) \cdot \exp_F(T) = T$. -/
noncomputable def hirzebruchSeries (F : FormalGroup A) : A⟦X⟧ :=
  PowerSeries.invOfUnit (expDivX F) 1

/-- Explicit unfolding formula for `PaperLib.FormalGroup.hirzebruchSeries`. -/
theorem hirzebruchSeries_def (F : FormalGroup A) :
    hirzebruchSeries F = PowerSeries.invOfUnit (expDivX F) 1 := by rfl

/-- The constant coefficient of `hirzebruchSeries F` is $1$. -/
@[simp, grind =] theorem constantCoeff_hirzebruchSeries (F : FormalGroup A) :
    PowerSeries.constantCoeff (hirzebruchSeries F) = 1 := by
  rw [hirzebruchSeries_def, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]

/-- The Hirzebruch characteristic series $Q_F$ is a normalized Hirzebruch series ($Q_F(0) = 1$). -/
instance instIsNormalizedGenusSeriesHirzebruchSeries (F : FormalGroup A) :
    PowerSeries.IsNormalizedGenusSeries (hirzebruchSeries F) where
  constantCoeff_eq_one := constantCoeff_hirzebruchSeries F

/-- Right inverse relation $Q_F(T) \cdot \widetilde{\exp}_F(T) = 1$. -/
@[simp] theorem hirzebruchSeries_mul_expDivX (F : FormalGroup A) :
    hirzebruchSeries F * expDivX F = 1 :=
  PowerSeries.invOfUnit_mul (expDivX F) 1 (by simp)

/-- Left inverse relation $\widetilde{\exp}_F(T) \cdot Q_F(T) = 1$. -/
@[simp] theorem expDivX_mul_hirzebruchSeries (F : FormalGroup A) :
    expDivX F * hirzebruchSeries F = 1 :=
  PowerSeries.mul_invOfUnit (expDivX F) 1 (by simp)

/-- Defining quotient identity $Q_F(T) \cdot \exp_F(T) = T$. -/
@[simp] theorem hirzebruchSeries_mul_exp (F : FormalGroup A) :
    hirzebruchSeries F * F.exp = PowerSeries.X := by
  rw [← X_mul_expDivX, mul_left_comm, hirzebruchSeries_mul_expDivX, mul_one]

/-- Commuted defining relation $\exp_F(T) \cdot Q_F(T) = T$ of the Hirzebruch characteristic
series. -/
theorem exp_mul_hirzebruchSeries (F : FormalGroup A) :
    F.exp * hirzebruchSeries F = PowerSeries.X := by
  rw [mul_comm, hirzebruchSeries_mul_exp]

/-- **Unique characterization of the Hirzebruch characteristic series.** Over a commutative
$\mathbb{Q}$-algebra $A$, a power series $Q \in A\llbracket X \rrbracket$ equals
`hirzebruchSeries F` if and only if $Q \cdot \exp_F = X$. -/
theorem eq_hirzebruchSeries_iff {F : FormalGroup A} {Q : A⟦X⟧} :
    Q = hirzebruchSeries F ↔ Q * F.exp = PowerSeries.X := by
  refine ⟨fun h ↦ h ▸ hirzebruchSeries_mul_exp F, fun h ↦ ?_⟩
  have hX : (Q * expDivX F) * PowerSeries.X = 1 * PowerSeries.X := by
    rw [mul_assoc, expDivX_mul_X, h, one_mul]
  have h1 : Q * expDivX F = 1 := PowerSeries.mul_X_cancel hX
  exact left_inv_eq_right_inv h1 (expDivX_mul_hirzebruchSeries F)

/-- Base-change naturality: `hirzebruchSeries (F.map ψ) = (hirzebruchSeries F).map ψ` along any
ring homomorphism $\psi \colon A \to B$ of commutative $\mathbb{Q}$-algebras. -/
@[simp] theorem map_hirzebruchSeries {B : Type*} [CommRing B] [Algebra ℚ B] (F : FormalGroup A)
    (ψ : A →+* B) :
    hirzebruchSeries (F.map ψ) = (hirzebruchSeries F).map ψ := by
  symm
  rw [eq_hirzebruchSeries_iff, ← F.map_exp ψ, ← map_mul, hirzebruchSeries_mul_exp,
    PowerSeries.map_X]

/-- For a formal group law $F$ over a commutative $\mathbb{Q}$-algebra $A$, the strict formal
coordinate associated to $Q_F$ has underlying power series $\exp_F$. -/
theorem toPowerSeries_hirzebruchCoordinate_hirzebruchSeries (F : FormalGroup A) :
    (PowerSeries.hirzebruchCoordinate (hirzebruchSeries F)).toPowerSeries = F.exp := by
  have hu : IsUnit (hirzebruchSeries F) :=
    PowerSeries.isUnit_of_isNormalizedGenusSeries (hirzebruchSeries F)
  refine hu.mul_right_cancel ?_
  rw [PowerSeries.toPowerSeries_hirzebruchCoordinate_mul, exp_mul_hirzebruchSeries]

end RatAlgebra

end PaperLib.FormalGroup

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section Bijection

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the formal logarithm of `hirzebruchFormalGroup Q`
is the inverse coordinate series $L_Q(X) = (T \cdot Q(T)^{-1})^{\langle -1 \rangle}(X)$. -/
@[simp] theorem log_hirzebruchFormalGroup (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    (hirzebruchFormalGroup Q).log = (hirzebruchCoordinate Q)⁻¹.toPowerSeries := by
  rw [hirzebruchFormalGroup_def, _root_.FormalGroup.log_smul, linearCoeff_hirzebruchCoordinate,
    Units.val_one, one_smul, _root_.FormalGroup.log_𝔾ₐ,
    subst_X (hirzebruchCoordinate Q)⁻¹.hasSubst]

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the formal exponential of
`hirzebruchFormalGroup Q` is the coordinate series $P_Q(T) = T \cdot Q(T)^{-1}$. -/
@[simp] theorem exp_hirzebruchFormalGroup (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    (hirzebruchFormalGroup Q).exp = (hirzebruchCoordinate Q).toPowerSeries := by
  rw [hirzebruchFormalGroup_def, _root_.FormalGroup.exp_smul, linearCoeff_hirzebruchCoordinate,
    inv_one, Units.val_one, _root_.FormalGroup.exp_𝔾ₐ, rescale_one, RingHom.id_apply, X_subst]

/-- Over a commutative $\mathbb{Q}$-algebra $A$, taking the Hirzebruch characteristic series of
`hirzebruchFormalGroup Q` recovers $Q$. -/
@[simp] theorem hirzebruchSeries_hirzebruchFormalGroup (Q : A⟦X⟧) [IsNormalizedGenusSeries Q] :
    FormalGroup.hirzebruchSeries (hirzebruchFormalGroup Q) = Q := by
  symm
  rw [FormalGroup.eq_hirzebruchSeries_iff, exp_hirzebruchFormalGroup, mul_comm,
    toPowerSeries_hirzebruchCoordinate_mul]

end Bijection

end PaperLib.PowerSeries

namespace PaperLib.FormalGroup

open _root_.FormalGroup

section Mischenko

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the Hirzebruch formal group law associated to
`hirzebruchSeries F` recovers $F$. -/
@[simp] theorem hirzebruchFormalGroup_hirzebruchSeries (F : FormalGroup A) :
    PowerSeries.hirzebruchFormalGroup (hirzebruchSeries F) = F := by
  rw [PowerSeries.hirzebruchFormalGroup_def]
  exact F.expHom.smul_eq
    (F.expHom_toPowerSeries.trans (toPowerSeries_hirzebruchCoordinate_hirzebruchSeries F).symm)

variable (A) in
/-- **Exact Hirzebruch–Formal-Group Bijection.** Over any commutative $\mathbb{Q}$-algebra $A$,
`F ↦ hirzebruchSeries F` and `Q ↦ PowerSeries.hirzebruchFormalGroup Q` form mutually inverse
bijections between one-dimensional formal group laws over $A$ and normalized Hirzebruch series
$\{Q \in A\llbracket X \rrbracket \mid Q(0) = 1\}$. -/
noncomputable def hirzebruchEquiv :
    FormalGroup A ≃ {Q : A⟦X⟧ // PowerSeries.IsNormalizedGenusSeries Q} where
  toFun F := ⟨hirzebruchSeries F, inferInstance⟩
  invFun Q := PowerSeries.hirzebruchFormalGroup Q.1
  left_inv F := hirzebruchFormalGroup_hirzebruchSeries F
  right_inv Q := Subtype.ext (PowerSeries.hirzebruchSeries_hirzebruchFormalGroup Q.1)

/-- The forward map of `PaperLib.FormalGroup.hirzebruchEquiv` sends a formal group law $F$ to its
Hirzebruch characteristic series `hirzebruchSeries F`. -/
@[simp] theorem coe_hirzebruchEquiv_apply (F : FormalGroup A) :
    (hirzebruchEquiv A F : A⟦X⟧) = hirzebruchSeries F := by rfl

/-- The inverse map of `PaperLib.FormalGroup.hirzebruchEquiv` sends a normalized Hirzebruch series
$Q$ to its Hirzebruch formal group law `PaperLib.PowerSeries.hirzebruchFormalGroup Q`. -/
@[simp]
theorem hirzebruchEquiv_symm_apply (Q : {Q : A⟦X⟧ // PowerSeries.IsNormalizedGenusSeries Q}) :
    (hirzebruchEquiv A).symm Q = PowerSeries.hirzebruchFormalGroup Q.1 := by rfl

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the formal logarithm $\log_F$ equals the
Lagrange solution series `PowerSeries.lagrangeSeries` of `hirzebruchSeries F`. -/
theorem log_eq_lagrangeSeries_hirzebruchSeries (F : FormalGroup A) :
    F.log = PowerSeries.lagrangeSeries (hirzebruchSeries F)
      (PowerSeries.isUnit_constantCoeff_of_isNormalizedGenusSeries (hirzebruchSeries F)) := by
  conv_lhs => rw [← hirzebruchFormalGroup_hirzebruchSeries F]
  rw [PowerSeries.log_hirzebruchFormalGroup, PowerSeries.toPowerSeries_inv_hirzebruchCoordinate]

/-- **Mischenko's Logarithm Theorem (division-free scalar form).** For every one-dimensional
formal group law $F$ over a commutative $\mathbb{Q}$-algebra $A$ and every $n \in \mathbb{N}$,
$(n + 1) \cdot \mathrm{coeff}_{n+1}(\log_F) = \Phi_{Q_F}(\mathbb{CP}^n)$. -/
theorem nsmul_coeff_succ_log_eq_projectiveGenus (F : FormalGroup A) (n : ℕ) :
    (n + 1) • PowerSeries.coeff (n + 1) F.log =
      PowerSeries.projectiveGenus (hirzebruchSeries F) n := by
  rw [log_eq_lagrangeSeries_hirzebruchSeries, PowerSeries.nsmul_coeff_succ_lagrangeSeries,
    PowerSeries.projectiveGenus_def]

/-- **Mischenko's Logarithm Theorem (coefficient form).** For every one-dimensional formal group
law $F$ over a commutative $\mathbb{Q}$-algebra $A$ and every $n \in \mathbb{N}$,
$\mathrm{coeff}_{n+1}(\log_F) = \frac{1}{n + 1} \Phi_{Q_F}(\mathbb{CP}^n)$. -/
theorem coeff_succ_log_eq_projectiveGenus (F : FormalGroup A) (n : ℕ) :
    PowerSeries.coeff (n + 1) F.log =
      algebraMap ℚ A (1 / (n + 1 : ℚ)) * PowerSeries.projectiveGenus (hirzebruchSeries F) n := by
  rw [log_eq_lagrangeSeries_hirzebruchSeries, PowerSeries.coeff_succ_lagrangeSeries,
    PowerSeries.projectiveGenus_def]

/-- **Mischenko's Logarithm Theorem (power-series form).** Over a commutative
$\mathbb{Q}$-algebra $A$, the formal logarithm of $F$ expands as
$\log_F(X) = \sum_{n=0}^\infty \frac{\Phi_{Q_F}(\mathbb{CP}^n)}{n + 1} X^{n+1}$. -/
theorem log_eq_mk_projectiveGenus (F : FormalGroup A) :
    F.log = PowerSeries.mk fun k ↦
      if k = 0 then 0
      else algebraMap ℚ A (1 / (k : ℚ)) *
        PowerSeries.projectiveGenus (hirzebruchSeries F) (k - 1) := by
  ext k
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel,
      coeff_succ_log_eq_projectiveGenus, Nat.cast_add, Nat.cast_one]

end Mischenko

/-! ### Classical genus evaluations on complex projective spaces -/

section ClassicalAdditiveAndTodd

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The Hirzebruch characteristic series of the additive formal group law $\mathbb{G}_a$ is $1$. -/
@[simp] theorem hirzebruchSeries_𝔾ₐ : hirzebruchSeries (FormalGroup.𝔾ₐ (R := A)) = 1 := by
  symm
  rw [eq_hirzebruchSeries_iff, exp_𝔾ₐ, one_mul]

/-- The $(k + 1)$-st logarithm coefficient of `PaperLib.FormalGroup.todd` equals
$\frac{1}{k + 1}$. -/
@[simp] theorem coeff_log_todd (k : ℕ) :
    PowerSeries.coeff (k + 1) (todd (R := A)).log = algebraMap ℚ A (1 / (k + 1 : ℚ)) := by
  rw [coeff_log, todd_def, invariantDifferential_rescale, invariantDifferential_𝔾ₘ,
    Nat.add_sub_cancel, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, ← mul_pow, neg_mul_neg,
    mul_one, one_pow, Algebra.smul_def, mul_one, one_div, Nat.cast_add, Nat.cast_one]

/-- The formal logarithm of `PaperLib.FormalGroup.todd` is
$-\log(1 - X) = \sum_{k=1}^\infty X^k / k$. -/
theorem log_todd :
    (todd (R := A)).log = -PowerSeries.rescale (-1) (PowerSeries.log A) := by
  have h := smul_log_rescale (FormalGroup.𝔾ₘ (R := A)) (-1 : A)
  rw [← todd_def, log_𝔾ₘ, neg_one_smul] at h
  exact neg_eq_iff_eq_neg.mp h

/-- The formal exponential of `PaperLib.FormalGroup.todd` is $1 - e^{-T}$. -/
@[simp] theorem exp_todd :
    (todd (R := A)).exp = 1 - PowerSeries.rescale (-1) (PowerSeries.exp A) := by
  have h := ((FormalGroup.𝔾ₘ (R := A)).rescaleHom (-1)).subst_exp_toPowerSeries
  rw [rescaleHom_toPowerSeries, ← todd_def, PowerSeries.coeff_smul, PowerSeries.coeff_one_X,
    smul_eq_mul, mul_one,
    PowerSeries.subst_smul (.of_constantCoeff_zero' (todd (R := A)).constantCoeff_exp),
    PowerSeries.subst_X (.of_constantCoeff_zero' (todd (R := A)).constantCoeff_exp),
    neg_one_smul, ← PowerSeries.rescale_eq_subst, exp_𝔾ₘ, map_sub, map_one] at h
  exact neg_eq_iff_eq_neg.mp h |>.trans (neg_sub _ _)

/-- The Hirzebruch characteristic series of `PaperLib.FormalGroup.todd` is Mathlib's Todd series
`bernoulli'PowerSeries A`. -/
@[simp] theorem hirzebruchSeries_todd :
    hirzebruchSeries (todd (R := A)) = bernoulli'PowerSeries A := by
  symm
  rw [eq_hirzebruchSeries_iff, exp_todd]
  exact TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg A

end ClassicalAdditiveAndTodd

end PaperLib.FormalGroup

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-! ### Additive, Euler, and inverse hyperbolic tangent genus evaluations -/

/-- For the ordinary cohomology characteristic series $Q = 1$, the projective genus
$\Phi_1(\mathbb{CP}^n)$ equals $1$ at $n = 0$ and $0$ for $n \ge 1$. -/
@[simp] theorem projectiveGenus_one {A : Type*} [Semiring A] (n : ℕ) :
    projectiveGenus (1 : A⟦X⟧) n = if n = 0 then 1 else 0 := by
  rw [projectiveGenus_def, one_pow, coeff_one]

/-- **Topological Euler genus of $\mathbb{CP}^n$.** Over any commutative semiring $R$, the
projective genus of the Euler series $Q_{\mathrm{Eu}}(T) = 1 + T$ on $\mathbb{CP}^n$ equals
$n + 1$. -/
@[simp] theorem projectiveGenus_one_add_X {R : Type*} [CommSemiring R] (n : ℕ) :
    projectiveGenus (1 + X : R⟦X⟧) n = (n + 1 : R) := by
  have hpoly : (((1 + Polynomial.X : Polynomial R) ^ (n + 1) : Polynomial R) : R⟦X⟧) =
      (1 + X : R⟦X⟧) ^ (n + 1) := by simp
  rw [projectiveGenus_def, ← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial R),
    Polynomial.coeff_X_add_one_pow, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the formal logarithm of the Euler formal group
law `hirzebruchFormalGroup (1 + X)` is $\sum_{k=1}^\infty X^k = X / (1 - X)$. -/
theorem log_hirzebruchFormalGroup_one_add_X {A : Type*} [CommRing A] [Algebra ℚ A] :
    (hirzebruchFormalGroup (1 + X : A⟦X⟧)).log =
      PowerSeries.mk fun k ↦ if k = 0 then 0 else 1 := by
  rw [FormalGroup.log_eq_mk_projectiveGenus (hirzebruchFormalGroup (1 + X : A⟦X⟧)),
    hirzebruchSeries_hirzebruchFormalGroup]
  ext k
  cases k with
  | zero => simp
  | succ n =>
    have hcast : ((n : A) + 1) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) := by simp
    rw [coeff_mk, coeff_mk, ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero n),
      Nat.add_sub_cancel, projectiveGenus_one_add_X, hcast, ← map_mul, Nat.cast_add,
      Nat.cast_one, one_div_mul_cancel (by positivity), map_one]

/-- **Formal inverse hyperbolic tangent series** $\mathrm{artanh}(X) = \sum_{m=0}^\infty
\frac{X^{2m+1}}{2m + 1} \in A\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra
$A$. -/
noncomputable def artanhSeries (A : Type*) [CommRing A] [Algebra ℚ A] : A⟦X⟧ :=
  PowerSeries.mk fun k ↦ if Odd k then algebraMap ℚ A (1 / (k : ℚ)) else 0

/-- Explicit unfolding formula for `PowerSeries.artanhSeries`. -/
theorem artanhSeries_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    artanhSeries A = PowerSeries.mk fun k ↦ if Odd k then algebraMap ℚ A (1 / (k : ℚ)) else 0 :=
  by rfl

/-- The $k$-th coefficient of `artanhSeries A` is $1/k$ for odd $k$ and $0$ for even $k$. -/
@[simp, grind =] theorem coeff_artanhSeries {A : Type*} [CommRing A] [Algebra ℚ A] (k : ℕ) :
    coeff k (artanhSeries A) = if Odd k then algebraMap ℚ A (1 / (k : ℚ)) else 0 :=
  coeff_mk k _

/-- The constant coefficient of `artanhSeries A` is $0$. -/
@[simp, grind =] theorem constantCoeff_artanhSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    constantCoeff (artanhSeries A) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_artanhSeries]
  simp

/-- The linear coefficient of `artanhSeries A` is $1$. -/
theorem coeff_one_artanhSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    coeff 1 (artanhSeries A) = 1 := by
  rw [coeff_artanhSeries, ite_eq_left odd_one]
  simp

/-- Base change along a ring homomorphism preserves `artanhSeries`. -/
@[simp] theorem map_artanhSeries {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →+* B) : (artanhSeries A).map f = artanhSeries B := by
  ext k
  rw [coeff_map, coeff_artanhSeries, coeff_artanhSeries]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

private theorem coeff_derivative_artanhSeries {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) :
    coeff n (d⁄dX (artanhSeries A)) = if Even n then 1 else 0 := by
  rw [coeff_derivative, coeff_artanhSeries]
  by_cases hn : Even n
  · have ho : Odd (n + 1) := hn.add_one
    have hcast : ((n : A) + 1) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) := by simp
    rw [ite_eq_left hn, ite_eq_left ho, hcast, ← map_mul,
      one_div_mul_cancel (by positivity), map_one]
  · have ho : ¬ Odd (n + 1) := by simpa [Nat.odd_add_one] using hn
    rw [ite_eq_right hn, ite_eq_right ho, zero_mul]

/-- The formal derivative of $\mathrm{artanh}(X)$ satisfies $(1 - X^2) \cdot \mathrm{artanh}'(X) =
1$. -/
theorem one_sub_X_sq_mul_derivative_artanhSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    (1 - X ^ 2 : A⟦X⟧) * d⁄dX (artanhSeries A) = 1 := by
  ext n
  have hsq : (1 - X ^ 2 : A⟦X⟧) * d⁄dX (artanhSeries A) =
      d⁄dX (artanhSeries A) - X ^ 2 * d⁄dX (artanhSeries A) := by ring
  rw [hsq, map_sub, coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp [coeff_derivative_artanhSeries]
  · simp [coeff_derivative_artanhSeries]
  · have hle : 2 ≤ n + 1 + 1 := by omega
    have hsub : n + 1 + 1 - 2 = n := by omega
    have hne0 : n + 1 + 1 ≠ 0 := by omega
    rw [ite_eq_left hle, hsub, coeff_derivative_artanhSeries, coeff_derivative_artanhSeries,
      coeff_one, ite_eq_right hne0]
    have hpar : Even (n + 1 + 1) ↔ Even n := by
      rw [show n + 1 + 1 = n + 2 by omega]
      simp [parity_simps]
    by_cases he : Even n
    · rw [ite_eq_left (hpar.mpr he), ite_eq_left he, sub_self]
    · rw [ite_eq_right (mt hpar.mp he), ite_eq_right he, sub_zero]

/-- **Formal exponential of the Hirzebruch $L$-genus formal group law.** The formal exponential
$\exp_{F_L}(T) = \tanh(T)$ satisfies $\exp_{F_L}(T) \cdot (e^T + e^{-T}) = e^T - e^{-T}$. -/
theorem exp_hirzebruchFormalGroup_hirzebruchLSeries_mul_add (A : Type*) [CommRing A]
    [Algebra ℚ A] :
    (hirzebruchFormalGroup (TauCeti.hirzebruchLSeries A)).exp *
        (exp A + rescale (-1) (exp A)) =
      exp A - rescale (-1) (exp A) := by
  rw [exp_hirzebruchFormalGroup]
  have hPL := toPowerSeries_hirzebruchCoordinate_mul (TauCeti.hirzebruchLSeries A)
  have hLsub := TauCeti.hirzebruchLSeries_mul_sub A
  have hLunit : IsUnit (TauCeti.hirzebruchLSeries A) :=
    isUnit_of_isNormalizedGenusSeries (TauCeti.hirzebruchLSeries A)
  apply hLunit.mul_left_cancel
  calc
    TauCeti.hirzebruchLSeries A *
        ((hirzebruchCoordinate (TauCeti.hirzebruchLSeries A)).toPowerSeries *
          (exp A + rescale (-1) (exp A)))
      = ((hirzebruchCoordinate (TauCeti.hirzebruchLSeries A)).toPowerSeries *
          TauCeti.hirzebruchLSeries A) * (exp A + rescale (-1) (exp A)) := by ring
    _ = X * (exp A + rescale (-1) (exp A)) := by rw [hPL]
    _ = TauCeti.hirzebruchLSeries A * (exp A - rescale (-1) (exp A)) := hLsub.symm

/-- **Formal logarithm of the Hirzebruch $L$-genus formal group law.** Over any commutative
$\mathbb{Q}$-algebra $A$, `(hirzebruchFormalGroup (TauCeti.hirzebruchLSeries A)).log =
artanhSeries A`. -/
theorem log_hirzebruchFormalGroup_hirzebruchLSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    (hirzebruchFormalGroup (TauCeti.hirzebruchLSeries A)).log = artanhSeries A := by
  have : HasUniqueDiv A := .of_isTorsionFree ℚ A
  set P := (hirzebruchFormalGroup (TauCeti.hirzebruchLSeries A)).exp
  have hP0 : constantCoeff P = 0 :=
    (hirzebruchFormalGroup (TauCeti.hirzebruchLSeries A)).constantCoeff_exp
  have hPs : HasSubst P := .of_constantCoeff_zero' hP0
  set e := exp A
  set k := rescale (-1) e
  have hk : e * k = 1 := by
    simpa [e, k] using rescale_exp_mul_rescale_neg_exp (1 : A)
  have hu : IsUnit (e + k) := by
    rw [isUnit_iff_constantCoeff, map_add, constantCoeff_rescale, constantCoeff_exp,
      one_add_one_eq_two, ← map_ofNat (algebraMap ℚ A) 2]
    exact (isUnit_iff_ne_zero.mpr (two_ne_zero' ℚ)).map _
  have hPtanh : P * (e + k) = e - k := exp_hirzebruchFormalGroup_hirzebruchLSeries_mul_add A
  have hde : d⁄dX e = e := derivative_exp A
  have hdk : d⁄dX k = -k := by
    ext n
    simp only [k, coeff_derivative, coeff_rescale, map_neg]
    have h := congrArg (coeff n) hde
    rw [coeff_derivative] at h
    calc
      (-1 : A) ^ (n + 1) * coeff (n + 1) e * (n + 1)
        = -((-1 : A) ^ n * (coeff (n + 1) e * (n + 1))) := by rw [pow_succ]; ring
      _ = -((-1 : A) ^ n * coeff n e) := by rw [h]
  have hdiff : d⁄dX P * (e + k) + P * (e - k) = e + k := by
    have h := congrArg (d⁄dX) hPtanh
    rw [Derivation.leibniz, map_add, map_sub, hde, hdk, smul_eq_mul, smul_eq_mul] at h
    linear_combination h
  have hPderiv : (1 - P ^ 2) * (e + k) ^ 2 = 4 := by
    linear_combination -(P * (e + k) + (e - k)) * hPtanh + 4 * hk
  have hPderiv2 : d⁄dX P * (e + k) ^ 2 = 4 := by
    linear_combination (e + k) * hdiff - (e - k) * hPtanh + 4 * hk
  have h1subP2_deriv : 1 - P ^ 2 = d⁄dX P :=
    (hu.pow 2).mul_right_cancel (hPderiv.trans hPderiv2.symm)
  have hsub_art : (artanhSeries A).subst P = X := by
    have hd := congrArg (subst P) (one_sub_X_sq_mul_derivative_artanhSeries A)
    rw [← coe_substAlgHom hPs, map_mul, map_sub, map_one, map_pow] at hd
    simp only [coe_substAlgHom, subst_X hPs] at hd
    rw [h1subP2_deriv, mul_comm, ← derivative_subst hPs] at hd
    refine derivative.ext ?_ ?_
    · rw [hd, derivative_X]
    · rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hP0,
        constantCoeff_artanhSeries, map_zero, constantCoeff_X]
  have hP1 : IsUnit (coeff 1 P) := by
    rw [(hirzebruchFormalGroup (TauCeti.hirzebruchLSeries A)).coeff_one_exp]
    exact isUnit_one
  have hlog := (subst_eq_iff_eq_subst_substInvOfIsUnit hP0 hP1).mp
    (hirzebruchFormalGroup (TauCeti.hirzebruchLSeries A)).subst_exp_log
  have hart := (subst_eq_iff_eq_subst_substInvOfIsUnit hP0 hP1).mp hsub_art
  exact hlog.trans hart.symm

/-! ### Topological Euler comparison, Todd genus of $\mathbb{CP}^n$, and Hirzebruch $L$-genus -/

section ClassicalProjectiveEvaluations

open TauCeti

/-- **Topological Euler genus agrees with cellular Euler characteristic.** For every $n \in
\mathbb{N}$, the Hirzebruch projective genus of $1 + X \in \mathbb{Z}\llbracket X \rrbracket$ at
$n$ equals `TauCeti.eulerChar (TauCeti.ComplexProjectiveSpace n)`. -/
theorem projectiveGenus_one_add_X_int_eq_eulerChar_complexProjectiveSpace (n : ℕ) :
    projectiveGenus (1 + X : ℤ⟦X⟧) n = eulerChar (ComplexProjectiveSpace n) := by
  rw [projectiveGenus_one_add_X, eulerChar_complexProjectiveSpace]

/-- **Arithmetic Todd genus of $\mathbb{CP}^n$.** Over any commutative $\mathbb{Q}$-algebra $A$
and for *every* $n \in \mathbb{N}$, the Todd genus $\Phi_{\mathrm{Td}}(\mathbb{CP}^n)$ associated
to `bernoulli'PowerSeries A` equals $1$. -/
@[simp]
theorem projectiveGenus_bernoulli'PowerSeries (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    projectiveGenus (bernoulli'PowerSeries A) n = 1 := by
  rw [← FormalGroup.hirzebruchSeries_todd (A := A),
    ← FormalGroup.nsmul_coeff_succ_log_eq_projectiveGenus, FormalGroup.coeff_log_todd,
    nsmul_eq_mul]
  have hcast : ((n + 1 : ℕ) : A) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) := by simp
  rw [hcast, ← map_mul, Nat.cast_add, Nat.cast_one, mul_one_div_cancel (by positivity), map_one]

/-- **Hirzebruch $L$-genus (signature) of $\mathbb{CP}^n$.** Over any commutative
$\mathbb{Q}$-algebra $A$ and for *every* $n \in \mathbb{N}$, the Hirzebruch $L$-genus
$\Phi_L(\mathbb{CP}^n)$ equals $1$ when $n$ is even and $0$ when $n$ is odd. -/
@[simp] theorem projectiveGenus_hirzebruchLSeries (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    projectiveGenus (hirzebruchLSeries A) n = if Even n then 1 else 0 := by
  let F := hirzebruchFormalGroup (hirzebruchLSeries A)
  have hQ : FormalGroup.hirzebruchSeries F = hirzebruchLSeries A :=
    hirzebruchSeries_hirzebruchFormalGroup (hirzebruchLSeries A)
  rw [← hQ, ← FormalGroup.nsmul_coeff_succ_log_eq_projectiveGenus F n]
  change (n + 1) • coeff (n + 1)
    (hirzebruchFormalGroup (hirzebruchLSeries A)).log = if Even n then 1 else 0
  rw [log_hirzebruchFormalGroup_hirzebruchLSeries, coeff_artanhSeries]
  by_cases hn : Even n
  · have ho : Odd (n + 1) := hn.add_one
    have hcast : ((n + 1 : ℕ) : A) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) := by simp
    rw [ite_eq_left hn, ite_eq_left ho, nsmul_eq_mul, hcast, ← map_mul, Nat.cast_add,
      Nat.cast_one, mul_one_div_cancel (by positivity), map_one]
  · have ho : ¬ Odd (n + 1) := by simpa [Nat.odd_add_one] using hn
    rw [ite_eq_right hn, ite_eq_right ho, smul_zero]

/-- **Classical genus separation witness over $\mathbb{Q}$.** The four classical normalized
Hirzebruch characteristic series $1$ (ordinary cohomology), $1 + X$ (Euler characteristic),
`bernoulli'PowerSeries ℚ` (Todd genus), and `hirzebruchLSeries ℚ` ($L$-signature genus) induce
pairwise distinct projective-space genus functions $\mathbb{N} \to \mathbb{Q}$. -/
theorem classical_projectiveGenus_separation_rat :
    projectiveGenus (1 : ℚ⟦X⟧) ≠ projectiveGenus (1 + X : ℚ⟦X⟧) ∧
    projectiveGenus (1 : ℚ⟦X⟧) ≠ projectiveGenus (bernoulli'PowerSeries ℚ) ∧
    projectiveGenus (1 : ℚ⟦X⟧) ≠ projectiveGenus (hirzebruchLSeries ℚ) ∧
    projectiveGenus (1 + X : ℚ⟦X⟧) ≠ projectiveGenus (bernoulli'PowerSeries ℚ) ∧
    projectiveGenus (1 + X : ℚ⟦X⟧) ≠ projectiveGenus (hirzebruchLSeries ℚ) ∧
    projectiveGenus (bernoulli'PowerSeries ℚ) ≠ projectiveGenus (hirzebruchLSeries ℚ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun h 1
    norm_num [projectiveGenus_one, projectiveGenus_one_add_X] at h1
  · have h1 := congrFun h 1
    norm_num [projectiveGenus_one, projectiveGenus_bernoulli'PowerSeries] at h1
  · have h2 := congrFun h 2
    have hev : Even (2 : ℕ) := ⟨1, rfl⟩
    simp [projectiveGenus_one, projectiveGenus_hirzebruchLSeries, hev] at h2
  · have h1 := congrFun h 1
    norm_num [projectiveGenus_one_add_X, projectiveGenus_bernoulli'PowerSeries] at h1
  · have h1 := congrFun h 1
    have hnev : ¬ Even (1 : ℕ) := by decide
    simp [projectiveGenus_one_add_X, projectiveGenus_hirzebruchLSeries, hnev] at h1
  · have h1 := congrFun h 1
    have hnev : ¬ Even (1 : ℕ) := by decide
    simp [projectiveGenus_bernoulli'PowerSeries, projectiveGenus_hirzebruchLSeries, hnev] at h1

end ClassicalProjectiveEvaluations

end PaperLib.PowerSeries
