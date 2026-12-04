module

public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Wronskian
public import TauCeti.RingTheory.PowerSeries.Entire.Basic
public import TauCeti.RingTheory.PowerSeries.Entire.Eval

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.PowerSeries.Entire.Division
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Entire Power Series, Generalized Hasse Wronskians, and Maximal Ideal Bridge

This module bridges the subalgebra and maximal-ideal theory of entire univariate power series
over normed rings (`PowerSeries.IsEntire.subring`) with multivariate generalized Hasse Wronskians
(`MvPolynomial.genWronskian`) and univariate Hasse Wronskians (`Polynomial.hasseWronskian`) under
quotients by maximal ideals and evaluation homomorphisms.

## Main definitions

- `Topology.EntireWronskianDoubleBundleInterop.entireSubalgebra`: the `S`-subalgebra of
  `R⟦X⟧` consisting of entire power series over a normed `S`-algebra `R`.
- `Topology.EntireWronskianDoubleBundleInterop.entireConstantCoeff`: the surjective constant
  coefficient ring homomorphism `PowerSeries.IsEntire.subring R →+* R` whose kernel is `(X)`.
- `Topology.EntireWronskianDoubleBundleInterop.constantMaximalIdeal`: the pullback ideal
  `m.comap (entireConstantCoeff R)` on `PowerSeries.IsEntire.subring R` for any `m : Ideal R`.
- `Topology.EntireWronskianDoubleBundleInterop.constantMaximalIdealQuotientRingEquiv`: the
  residue-ring isomorphism `(PowerSeries.IsEntire.subring R ⧸ constantMaximalIdeal m) ≃+* R ⧸ m`.

## Main results

- `Topology.EntireWronskianDoubleBundleInterop.isEntire_iff_forall_pos_restricted`,
  `Topology.EntireWronskianDoubleBundleInterop.entireSubring_eq_iInf_isRestricted`,
  `Topology.EntireWronskianDoubleBundleInterop.entireSubring_hasseDeriv_mem`: intersection
  characterization of entire series via positive-radius restricted subrings and Hasse-derivative
  stability.
- `Topology.EntireWronskianDoubleBundleInterop.isEntire_subring_constantMaximal_mem` and
  `Topology.EntireWronskianDoubleBundleInterop.not_X_mem_jacobson_entireSubring`: maximal-ideal
  correspondence at the origin and failure of `X` to lie in the Jacobson radical of entire series
  over an ultrametric normed field.
- `Topology.EntireWronskianDoubleBundleInterop.genWronskian_linearDep_vanish_simp`,
  `Topology.EntireWronskianDoubleBundleInterop.genWronskian_map_linearDep_vanish`,
  `Topology.EntireWronskianDoubleBundleInterop.genWronskian_quotient_linearDep_vanish`:
  vanishing of generalized Hasse Wronskians under linear dependence over domains and quotients.
- `Topology.EntireWronskianDoubleBundleInterop.genWronskian_eval_maximalIdeal_crit`,
  `Topology.EntireWronskianDoubleBundleInterop.genWronskian_eval_entireConstantMaximal_crit`,
  `Topology.EntireWronskianDoubleBundleInterop.genWronskian_evalAt_entire_eq`, and
  `Topology.EntireWronskianDoubleBundleInterop.hasseWronskian_eval_maximalIdeal_crit`: sharp
  evaluation criteria modulo maximal ideals of characteristic-zero residue field and commutation
  with `PowerSeries.IsEntire.evalAtHom`.
-/

public section

namespace Topology.EntireWronskianDoubleBundleInterop

open scoped PowerSeries

/-! ### Entire subalgebra, positive-radius restrictedness, and Hasse derivatives -/

section EntireSubalgebra

/-- The `S`-subalgebra of `R⟦X⟧` formed by the entire power series over a normed `S`-algebra
`R`. -/
noncomputable def entireSubalgebra (S R : Type*) [CommSemiring S] [NormedRing R] [Algebra S R] :
    Subalgebra S R⟦X⟧ where
  carrier := PowerSeries.IsEntire.subring R
  mul_mem' hf hg := (PowerSeries.IsEntire.subring R).mul_mem hf hg
  one_mem' := (PowerSeries.IsEntire.subring R).one_mem
  add_mem' hf hg := (PowerSeries.IsEntire.subring R).add_mem hf hg
  zero_mem' := (PowerSeries.IsEntire.subring R).zero_mem
  algebraMap_mem' s := by
    rw [PowerSeries.algebraMap_apply]
    exact PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C (algebraMap S R s))

/-- Unfolding of the carrier set of `entireSubalgebra S R`. -/
theorem entireSubalgebra_def (S R : Type*) [CommSemiring S] [NormedRing R] [Algebra S R] :
    (entireSubalgebra S R : Set R⟦X⟧) = {f : R⟦X⟧ | f.IsEntire} := by
  rw [entireSubalgebra]
  ext f
  exact PowerSeries.IsEntire.mem_subring

/-- Membership in `entireSubalgebra S R` is equivalent to `PowerSeries.IsEntire`. -/
@[simp, grind =]
theorem mem_entireSubalgebra {S R : Type*} [CommSemiring S] [NormedRing R] [Algebra S R]
    {f : R⟦X⟧} : f ∈ entireSubalgebra S R ↔ f.IsEntire := by
  rw [← SetLike.mem_coe, entireSubalgebra_def]
  rfl

/-- The underlying subring of `entireSubalgebra S R` is `PowerSeries.IsEntire.subring R`. -/
@[simp]
theorem entireSubalgebra_toSubring (S R : Type*) [CommRing S] [NormedRing R] [Algebra S R] :
    (entireSubalgebra S R).toSubring = PowerSeries.IsEntire.subring R := by
  ext f
  simp [PowerSeries.IsEntire.mem_subring]

/-- Scalar images in `entireSubalgebra S R` agree with constant power series. -/
theorem coe_algebraMap_entireSubalgebra {S R : Type*} [CommSemiring S] [NormedRing R]
    [Algebra S R] (s : S) :
    ((algebraMap S (entireSubalgebra S R) s : entireSubalgebra S R) : R⟦X⟧) =
      PowerSeries.C (algebraMap S R s) := by
  rw [Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply]

/-- Scalar multiplication in `entireSubalgebra S R` is inherited from `R⟦X⟧`. -/
theorem coe_smul_entireSubalgebra {S R : Type*} [CommSemiring S] [NormedRing R]
    [Algebra S R] (s : S) (F : entireSubalgebra S R) :
    ((s • F : entireSubalgebra S R) : R⟦X⟧) = s • (F : R⟦X⟧) :=
  rfl

/-- A power series belongs to `PowerSeries.IsEntire.subring R` if and only if it is restricted
at every positive real radius. -/
theorem isEntire_iff_forall_pos_restricted {R : Type*} [NormedRing R] {f : R⟦X⟧} :
    f ∈ PowerSeries.IsEntire.subring R ↔ ∀ r : ℝ, 0 < r → f.IsRestricted r :=
  PowerSeries.IsEntire.mem_subring.trans PowerSeries.isEntire_iff_forall_pos

/-- Over an ultrametric normed ring, `PowerSeries.IsEntire.subring R` is contained in the
restricted subring at every real radius `r`. -/
theorem entireSubring_le_isRestricted (R : Type*) [NormedRing R] [IsUltrametricDist R]
    (r : ℝ) : PowerSeries.IsEntire.subring R ≤ PowerSeries.IsRestricted.subring (R := R) r :=
  PowerSeries.IsEntire.subring_le_isRestrictedSubring r

/-- Over an ultrametric normed ring, `PowerSeries.IsEntire.subring R` equals the infimum of the
restricted subrings over all positive real radii. -/
theorem entireSubring_eq_iInf_isRestricted (R : Type*) [NormedRing R] [IsUltrametricDist R] :
    PowerSeries.IsEntire.subring R =
      ⨅ r : Set.Ioi (0 : ℝ), PowerSeries.IsRestricted.subring (R := R) (r : ℝ) := by
  ext f
  rw [Subring.mem_iInf, isEntire_iff_forall_pos_restricted]
  exact ⟨fun h r ↦ PowerSeries.IsRestricted.mem_subring.mpr (h r r.2),
    fun h r hr ↦ PowerSeries.IsRestricted.mem_subring.mp (h ⟨r, hr⟩)⟩

/-- Over an ultrametric normed ring, `PowerSeries.IsEntire.subring R` equals the infimum of the
restricted subrings over all real radii `r : ℝ`. -/
theorem entireSubring_eq_iInf_isRestricted_real (R : Type*) [NormedRing R]
    [IsUltrametricDist R] :
    PowerSeries.IsEntire.subring R =
      ⨅ r : ℝ, PowerSeries.IsRestricted.subring (R := R) r := by
  ext f
  rw [Subring.mem_iInf, PowerSeries.IsEntire.mem_subring, PowerSeries.isEntire_iff]
  simp only [PowerSeries.IsRestricted.mem_subring]

/-- The subring of entire power series is closed under every Hasse derivative `hasseDeriv k`. -/
theorem entireSubring_hasseDeriv_mem {R : Type*} [NormedRing R] {f : R⟦X⟧}
    (hf : f ∈ PowerSeries.IsEntire.subring R) (k : ℕ) :
    PowerSeries.hasseDeriv k f ∈ PowerSeries.IsEntire.subring R :=
  PowerSeries.IsEntire.mem_subring.mpr
    ((PowerSeries.IsEntire.mem_subring.mp hf).hasseDeriv k)

/-- The subring of entire power series is closed under variable rescaling `rescale a`. -/
theorem entireSubring_rescale_mem {R : Type*} [NormedCommRing R] {f : R⟦X⟧}
    (hf : f ∈ PowerSeries.IsEntire.subring R) (a : R) :
    PowerSeries.rescale a f ∈ PowerSeries.IsEntire.subring R :=
  PowerSeries.IsEntire.mem_subring.mpr
    ((PowerSeries.IsEntire.mem_subring.mp hf).rescale a)

end EntireSubalgebra

/-! ### Constant-coefficient homomorphism, maximal ideals, and Jacobson radical -/

section ConstantMaximal

/-- The constant-coefficient ring homomorphism restricted to the subring of entire power
series. -/
noncomputable def entireConstantCoeff (R : Type*) [NormedRing R] :
    PowerSeries.IsEntire.subring R →+* R :=
  (PowerSeries.constantCoeff (R := R)).comp (PowerSeries.IsEntire.subring R).subtype

/-- Unfolding of `entireConstantCoeff R`. -/
theorem entireConstantCoeff_def (R : Type*) [NormedRing R] :
    entireConstantCoeff R =
      (PowerSeries.constantCoeff (R := R)).comp (PowerSeries.IsEntire.subring R).subtype := by
  rw [entireConstantCoeff]

/-- Evaluation formula for `entireConstantCoeff`. -/
@[simp, grind =]
theorem entireConstantCoeff_apply {R : Type*} [NormedRing R]
    (F : PowerSeries.IsEntire.subring R) :
    entireConstantCoeff R F = PowerSeries.constantCoeff (F : R⟦X⟧) := by
  rw [entireConstantCoeff_def]
  rfl

/-- `entireConstantCoeff R` is surjective, witnessed by constant power series `C r`. -/
theorem entireConstantCoeff_surjective (R : Type*) [NormedRing R] :
    Function.Surjective (entireConstantCoeff R) := fun r ↦
  ⟨⟨PowerSeries.C r, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C r)⟩, by
    simp [PowerSeries.constantCoeff_C]⟩

/-- The kernel of `entireConstantCoeff R` is generated by `X` inside
`PowerSeries.IsEntire.subring R`. -/
theorem ker_entireConstantCoeff_eq_span_X (R : Type*) [NormedRing R] :
    RingHom.ker (entireConstantCoeff R) =
      Ideal.span {(⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr
        PowerSeries.isEntire_X⟩ : PowerSeries.IsEntire.subring R)} := by
  ext F
  rw [RingHom.mem_ker, entireConstantCoeff_apply]
  change PowerSeries.constantCoeff (F : R⟦X⟧) = 0 ↔
    F ∈ (PowerSeries.IsEntire.subring R) ∙
      (⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩ :
        PowerSeries.IsEntire.subring R)
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hF0
    let g : R⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (F : R⟦X⟧)
    have hg : g.IsEntire := (PowerSeries.IsEntire.mem_subring.mp F.2).mk_coeff_succ
    let gEnt : PowerSeries.IsEntire.subring R := ⟨g, PowerSeries.IsEntire.mem_subring.mpr hg⟩
    refine ⟨gEnt, Subtype.ext ?_⟩
    rw [smul_eq_mul, Subring.coe_mul]
    change g * PowerSeries.X = (F : R⟦X⟧)
    conv_rhs =>
      rw [PowerSeries.eq_X_mul_shift_add_const (F : R⟦X⟧), hF0, map_zero, add_zero,
        PowerSeries.X_mul]
  · rintro ⟨G, hG⟩
    rw [← hG]
    simp [smul_eq_mul, PowerSeries.constantCoeff_X]

/-- Pushing forward `ker (entireConstantCoeff R)` along the subring inclusion recovers the
kernel `(X)` of `PowerSeries.constantCoeff` in `R⟦X⟧`. -/
theorem ker_entireConstantCoeff_map_subtype (R : Type*) [NormedCommRing R] :
    (RingHom.ker (entireConstantCoeff R)).map (PowerSeries.IsEntire.subring R).subtype =
      RingHom.ker (PowerSeries.constantCoeff (R := R)) := by
  rw [ker_entireConstantCoeff_eq_span_X, Ideal.map_span, Set.image_singleton,
    PowerSeries.ker_constantCoeff]
  rfl

/-- Every `k`-th power of `ker (entireConstantCoeff R)` is generated by `X ^ k`. -/
theorem ker_entireConstantCoeff_pow_eq_span_X_pow (R : Type*) [NormedCommRing R] (k : ℕ) :
    (RingHom.ker (entireConstantCoeff R)) ^ k =
      Ideal.span {(⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr
        PowerSeries.isEntire_X⟩ : PowerSeries.IsEntire.subring R) ^ k} := by
  rw [ker_entireConstantCoeff_eq_span_X, Ideal.span_singleton_pow]

/-- Pullback of an ideal `m : Ideal R` along `entireConstantCoeff R`. -/
noncomputable def constantMaximalIdeal {R : Type*} [NormedRing R] (m : Ideal R) :
    Ideal (PowerSeries.IsEntire.subring R) :=
  m.comap (entireConstantCoeff R)

/-- Unfolding of `constantMaximalIdeal m`. -/
theorem constantMaximalIdeal_def {R : Type*} [NormedRing R] (m : Ideal R) :
    constantMaximalIdeal m = m.comap (entireConstantCoeff R) := by
  rw [constantMaximalIdeal]

/-- Membership in `constantMaximalIdeal m` is equivalent to the constant coefficient lying in
`m`. -/
@[simp, grind =]
theorem mem_constantMaximalIdeal_iff {R : Type*} [NormedRing R] (m : Ideal R)
    (F : PowerSeries.IsEntire.subring R) :
    F ∈ constantMaximalIdeal m ↔ PowerSeries.constantCoeff (F : R⟦X⟧) ∈ m := by
  rw [constantMaximalIdeal_def, Ideal.mem_comap, entireConstantCoeff_apply]

/-- If `m : Ideal R` is maximal, then `constantMaximalIdeal m` is a maximal ideal of
`PowerSeries.IsEntire.subring R`. -/
theorem isMaximal_constantMaximalIdeal {R : Type*} [NormedCommRing R] (m : Ideal R)
    [m.IsMaximal] : (constantMaximalIdeal m).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective (entireConstantCoeff R) (entireConstantCoeff_surjective R)

/-- Monotonicity of `constantMaximalIdeal` with respect to ideal inclusion. -/
theorem constantMaximalIdeal_mono {R : Type*} [NormedRing R] {m₁ m₂ : Ideal R}
    (h : m₁ ≤ m₂) : constantMaximalIdeal m₁ ≤ constantMaximalIdeal m₂ := by
  rw [constantMaximalIdeal_def, constantMaximalIdeal_def]
  exact Ideal.comap_mono h

/-- Every positive power `(constantMaximalIdeal m) ^ k` (`1 ≤ k`) lies inside
`constantMaximalIdeal m`. -/
theorem constantMaximalIdeal_pow_le {R : Type*} [NormedCommRing R] (m : Ideal R) {k : ℕ}
    (hk : 1 ≤ k) : (constantMaximalIdeal m) ^ k ≤ constantMaximalIdeal m :=
  Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp hk)

/-- `PowerSeries.X` belongs to `constantMaximalIdeal m` for every ideal `m : Ideal R`. -/
theorem X_mem_constantMaximalIdeal {R : Type*} [NormedRing R] (m : Ideal R) :
    (⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩ :
      PowerSeries.IsEntire.subring R) ∈ constantMaximalIdeal m := by
  rw [mem_constantMaximalIdeal_iff]
  simp [PowerSeries.constantCoeff_X]

private noncomputable def constantQuotientRingHom {R : Type*} [NormedCommRing R]
    (m : Ideal R) : PowerSeries.IsEntire.subring R →+* (R ⧸ m) :=
  (Ideal.Quotient.mk m).comp (entireConstantCoeff R)

private theorem constantQuotientRingHom_surjective {R : Type*} [NormedCommRing R]
    (m : Ideal R) : Function.Surjective (constantQuotientRingHom m) :=
  Ideal.Quotient.mk_surjective.comp (entireConstantCoeff_surjective R)

private theorem ker_constantQuotientRingHom {R : Type*} [NormedCommRing R]
    (m : Ideal R) : RingHom.ker (constantQuotientRingHom m) = constantMaximalIdeal m := by
  ext F
  rw [RingHom.mem_ker, constantQuotientRingHom, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem, mem_constantMaximalIdeal_iff, entireConstantCoeff_apply]

/-- Residue-ring isomorphism identifying `(PowerSeries.IsEntire.subring R ⧸ constantMaximalIdeal m)`
with `R ⧸ m`. -/
noncomputable def constantMaximalIdealQuotientRingEquiv {R : Type*} [NormedCommRing R]
    (m : Ideal R) : (PowerSeries.IsEntire.subring R ⧸ constantMaximalIdeal m) ≃+* (R ⧸ m) :=
  (Ideal.quotEquivOfEq (ker_constantQuotientRingHom m).symm).trans
    ((constantQuotientRingHom m).quotientKerEquivOfSurjective
      (constantQuotientRingHom_surjective m))

/-- Forward evaluation of `constantMaximalIdealQuotientRingEquiv` on quotient classes. -/
@[simp]
theorem constantMaximalIdealQuotientRingEquiv_apply_mk {R : Type*} [NormedCommRing R]
    (m : Ideal R) (F : PowerSeries.IsEntire.subring R) :
    constantMaximalIdealQuotientRingEquiv m
        (Ideal.Quotient.mk (constantMaximalIdeal m) F) =
      Ideal.Quotient.mk m (PowerSeries.constantCoeff (F : R⟦X⟧)) := by
  rw [constantMaximalIdealQuotientRingEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- Inverse evaluation of `constantMaximalIdealQuotientRingEquiv` on quotient classes. -/
@[simp]
theorem constantMaximalIdealQuotientRingEquiv_symm_apply_mk {R : Type*} [NormedCommRing R]
    (m : Ideal R) (r : R) :
    (constantMaximalIdealQuotientRingEquiv m).symm (Ideal.Quotient.mk m r) =
      Ideal.Quotient.mk (constantMaximalIdeal m)
        ⟨PowerSeries.C r, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C r)⟩ := by
  apply (constantMaximalIdealQuotientRingEquiv m).injective
  simp

/-- If `R ⧸ m` has characteristic zero, then so does
`PowerSeries.IsEntire.subring R ⧸ constantMaximalIdeal m`. -/
theorem constantMaximalIdealQuotientRingEquiv_charZero {R : Type*} [NormedCommRing R]
    (m : Ideal R) [CharZero (R ⧸ m)] :
    CharZero (PowerSeries.IsEntire.subring R ⧸ constantMaximalIdeal m) := by
  refine charZero_of_inj_zero fun n hn ↦ ?_
  have h0 : ((n : ℕ) : R ⧸ m) = 0 := by
    have hmap := congrArg (constantMaximalIdealQuotientRingEquiv m) hn
    simpa only [map_natCast, map_zero] using hmap
  exact Nat.cast_eq_zero.mp h0

/-- **Entire subring and constant maximal-ideal correspondence**: for a maximal ideal
`m : Ideal R` and an entire series `F : PowerSeries.IsEntire.subring R`, the pullback
`constantMaximalIdeal m` is maximal, membership in `constantMaximalIdeal m` is controlled by
`PowerSeries.constantCoeff`, `F` is restricted at every positive radius, and `PowerSeries.X`
belongs to `constantMaximalIdeal m`. -/
theorem isEntire_subring_constantMaximal_mem {R : Type*} [NormedCommRing R] (m : Ideal R)
    [m.IsMaximal] (F : PowerSeries.IsEntire.subring R) :
    (constantMaximalIdeal m).IsMaximal ∧
      (F ∈ constantMaximalIdeal m ↔ PowerSeries.constantCoeff (F : R⟦X⟧) ∈ m) ∧
      (∀ r : ℝ, 0 < r → (F : R⟦X⟧).IsRestricted r) ∧
      (⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩ :
        PowerSeries.IsEntire.subring R) ∈ constantMaximalIdeal m := by
  refine ⟨isMaximal_constantMaximalIdeal m, mem_constantMaximalIdeal_iff m F, ?_,
    X_mem_constantMaximalIdeal m⟩
  exact PowerSeries.isEntire_iff_forall_pos.mp (PowerSeries.IsEntire.mem_subring.mp F.2)

/-- Over an ultrametric normed field `K`, the indeterminate `X` does not lie in the Jacobson
radical of `PowerSeries.IsEntire.subring K` (unlike in the formal series ring `K⟦X⟧`). -/
theorem not_X_mem_jacobson_entireSubring (K : Type*) [NormedField K] [IsUltrametricDist K] :
    (⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩ :
      PowerSeries.IsEntire.subring K) ∉ Ring.jacobson (PowerSeries.IsEntire.subring K) := by
  intro hx
  rw [Ring.mem_jacobson_iff] at hx
  obtain ⟨c, -, hc⟩ := PowerSeries.IsEntire.isUnit_iff.mp (hx 1)
  have hcoeff := congrArg (PowerSeries.coeff 1) hc
  simp [PowerSeries.coeff_X] at hcoeff

/-- In contrast with `PowerSeries.IsEntire.subring K`, in the full formal power series ring
`R⟦X⟧` over any ring `R`, the indeterminate `X` always lies in `Ring.jacobson R⟦X⟧`. -/
theorem X_mem_jacobson_formalPowerSeries (R : Type*) [Ring R] :
    (PowerSeries.X : R⟦X⟧) ∈ Ring.jacobson R⟦X⟧ := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro g
  exact PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [PowerSeries.constantCoeff_X])

/-- Over a complete normed field `K`, the kernel of evaluation at `b : K` is a maximal ideal of
`PowerSeries.IsEntire.subring K`. -/
theorem ker_evalAtHom_isMaximal (K : Type*) [NormedField K] [CompleteSpace K] (b : K) :
    (RingHom.ker (PowerSeries.IsEntire.evalAtHom K b)).IsMaximal := by
  refine RingHom.ker_isMaximal_of_surjective _ fun c ↦ ?_
  refine ⟨⟨PowerSeries.C c, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩, ?_⟩
  simp [PowerSeries.IsEntire.evalAtHom_apply, PowerSeries.evalAt_C]

/-- Over a complete normed field `K`, the indeterminate `X` does not belong to the evaluation
kernel at `1`, which therefore differs from `constantMaximalIdeal (⊥ : Ideal K)`. -/
theorem X_notMem_ker_evalAtHom_one (K : Type*) [NormedField K] [CompleteSpace K] :
    (⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩ :
      PowerSeries.IsEntire.subring K) ∉
      RingHom.ker (PowerSeries.IsEntire.evalAtHom K (1 : K)) := by
  rw [RingHom.mem_ker, PowerSeries.IsEntire.evalAtHom_apply, PowerSeries.evalAt_X]
  exact one_ne_zero

/-- Over a complete normed commutative ring `R`, the kernel of evaluation at `a : R` on
`PowerSeries.IsEntire.subring R` is the principal ideal generated by `X - C a`. -/
theorem ker_evalAtHom_eq_span_X_sub_C {R : Type*} [NormedCommRing R] [CompleteSpace R] (a : R) :
    RingHom.ker (PowerSeries.IsEntire.evalAtHom R a) =
      Ideal.span {(⟨PowerSeries.X - PowerSeries.C a,
        PowerSeries.IsEntire.mem_subring.mpr
          (PowerSeries.isEntire_X.sub (PowerSeries.isEntire_C a))⟩ :
        PowerSeries.IsEntire.subring R)} := by
  let xSub : PowerSeries.IsEntire.subring R :=
    ⟨PowerSeries.X - PowerSeries.C a,
      PowerSeries.IsEntire.mem_subring.mpr
        (PowerSeries.isEntire_X.sub (PowerSeries.isEntire_C a))⟩
  ext F
  rw [RingHom.mem_ker, PowerSeries.IsEntire.evalAtHom_apply, Ideal.mem_span_singleton]
  have hzero := (PowerSeries.IsEntire.mem_subring.mp F.2).evalAt_eq_zero_iff (a := a)
  rw [hzero]
  constructor
  · rintro ⟨q, hq, hFq⟩
    refine ⟨⟨q, PowerSeries.IsEntire.mem_subring.mpr hq⟩, Subtype.ext ?_⟩
    simpa [xSub] using hFq
  · rintro ⟨G, rfl⟩
    refine ⟨(G : R⟦X⟧), PowerSeries.IsEntire.mem_subring.mp G.2, ?_⟩
    rfl

end ConstantMaximal

/-! ### Generalized Hasse Wronskians, quotient reductions, and evaluation criteria -/

section WronskianIdealBridge

private theorem linearIndependent_mvPolynomial_map_ringEquiv {A B σ : Type*} [CommRing A]
    [CommRing B] (e : A ≃+* B) {m : ℕ} (g : Fin m → MvPolynomial σ A) :
    LinearIndependent A g ↔
      LinearIndependent B (fun l ↦ MvPolynomial.map e.toRingHom (g l)) := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hg c hc l
    have hc' : ∑ j, e.symm (c j) • g j = 0 := by
      have hmap := congrArg (MvPolynomial.map e.symm.toRingHom) hc
      rw [map_sum, map_zero] at hmap
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmap
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
        MvPolynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, MvPolynomial.map_id]
      rfl
    exact e.symm.map_eq_zero_iff.mp (hg (fun j ↦ e.symm (c j)) hc' l)
  · intro hg c hc l
    have hc' : ∑ j, e (c j) • MvPolynomial.map e.toRingHom (g j) = 0 := by
      have hmap := congrArg (MvPolynomial.map e.toRingHom) hc
      rw [map_sum, map_zero] at hmap
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmap
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
      rfl
    exact e.map_eq_zero_iff.mp (hg (fun j ↦ e (c j)) hc' l)

/-- Over an integral domain, every generalized Hasse Wronskian of a linearly dependent family
vanishes. -/
theorem genWronskian_linearDep_vanish_simp {R σ : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (D : Fin m → σ →₀ ℕ) {f : Fin m → MvPolynomial σ R} (hf : ¬LinearIndependent R f) :
    MvPolynomial.genWronskian D f = 0 :=
  MvPolynomial.genWronskian_eq_zero_of_not_linearIndependent D hf

/-- Under a ring homomorphism into an integral domain `S`, if the mapped family is linearly
dependent over `S`, then the mapped generalized Hasse Wronskian vanishes. -/
theorem genWronskian_map_linearDep_vanish {R S σ : Type*} [CommRing R] [CommRing S] [IsDomain S]
    {m : ℕ} (φ : R →+* S) (D : Fin m → σ →₀ ℕ) {f : Fin m → MvPolynomial σ R}
    (hf : ¬LinearIndependent S (fun l ↦ MvPolynomial.map φ (f l))) :
    MvPolynomial.map φ (MvPolynomial.genWronskian D f) = 0 := by
  rw [MvPolynomial.map_genWronskian]
  exact genWronskian_linearDep_vanish_simp D hf

/-- Quotient reduction commutes with evaluating a generalized Hasse Wronskian. -/
theorem quotientMk_eval_genWronskian {R σ : Type*} [CommRing R] (M : Ideal R) {m : ℕ}
    (D : Fin m → σ →₀ ℕ) (f : Fin m → MvPolynomial σ R) (x : σ → R) :
    Ideal.Quotient.mk M (MvPolynomial.eval x (MvPolynomial.genWronskian D f)) =
      MvPolynomial.eval (fun s ↦ Ideal.Quotient.mk M (x s))
        (MvPolynomial.genWronskian D (fun l ↦ MvPolynomial.map (Ideal.Quotient.mk M) (f l))) := by
  rw [MvPolynomial.map_eval, MvPolynomial.map_genWronskian]
  rfl

/-- Over a prime ideal `M : Ideal R`, if the reduced family is linearly dependent over `R ⧸ M`,
then every generalized Hasse Wronskian maps to `0` modulo `M` and evaluates into `M` at every
point `x : σ → R`. -/
theorem genWronskian_quotient_linearDep_vanish {R σ : Type*} [CommRing R] (M : Ideal R)
    [M.IsPrime] {m : ℕ} (D : Fin m → σ →₀ ℕ) {f : Fin m → MvPolynomial σ R}
    (hf : ¬LinearIndependent (R ⧸ M)
      (fun l ↦ MvPolynomial.map (Ideal.Quotient.mk M) (f l))) :
    MvPolynomial.map (Ideal.Quotient.mk M) (MvPolynomial.genWronskian D f) = 0 ∧
      ∀ x : σ → R, MvPolynomial.eval x (MvPolynomial.genWronskian D f) ∈ M := by
  have hmap : MvPolynomial.map (Ideal.Quotient.mk M) (MvPolynomial.genWronskian D f) = 0 :=
    genWronskian_map_linearDep_vanish (Ideal.Quotient.mk M) D hf
  refine ⟨hmap, fun x ↦ ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.map_eval, hmap, map_zero]

/-- **Maximal-ideal generalized Wronskian criterion**: over a commutative ring `R` and maximal
ideal `M` with `CharZero (R ⧸ M)`, a family `f : Fin m → MvPolynomial σ R` is linearly
independent modulo `M` if and only if some admissible generalized Hasse Wronskian
(`∀ k, (D k).degree ≤ k`) evaluates outside `M` at some point `x : σ → R`. -/
theorem genWronskian_eval_maximalIdeal_crit {R σ : Type*} [CommRing R] (M : Ideal R)
    [M.IsMaximal] [CharZero (R ⧸ M)] {m : ℕ} (f : Fin m → MvPolynomial σ R) :
    LinearIndependent (R ⧸ M) (fun l ↦ MvPolynomial.map (Ideal.Quotient.mk M) (f l)) ↔
      ∃ D : Fin m → σ →₀ ℕ, (∀ k, (D k).degree ≤ k) ∧
        ∃ x : σ → R, MvPolynomial.eval x (MvPolynomial.genWronskian D f) ∉ M := by
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  constructor
  · intro hf
    obtain ⟨D, hD, hW⟩ := MvPolynomial.exists_genWronskian_ne_zero hf
    rw [← MvPolynomial.map_genWronskian] at hW
    obtain ⟨y, hy⟩ := MvPolynomial.exists_eval_ne_zero hW
    choose x hx using fun s ↦ Ideal.Quotient.mk_surjective (I := M) (y s)
    refine ⟨D, hD, x, fun hxM ↦ hy ?_⟩
    have hx' : Ideal.Quotient.mk M ∘ x = y := funext hx
    rw [← hx', ← MvPolynomial.map_eval, Ideal.Quotient.eq_zero_iff_mem.mpr hxM]
  · rintro ⟨D, _, x, hx⟩
    by_contra hdep
    exact hx ((genWronskian_quotient_linearDep_vanish M D hdep).2 x)

/-- Linear independence of reduced families over `PowerSeries.IsEntire.subring R ⧸
constantMaximalIdeal m` is equivalent to linear independence over `R ⧸ m` via constant-coefficient
reduction. -/
theorem linearIndependent_entireConstantMaximal_iff_residue {R σ : Type*} [NormedCommRing R]
    (m : Ideal R) {k : ℕ} (f : Fin k → MvPolynomial σ (PowerSeries.IsEntire.subring R)) :
    LinearIndependent (PowerSeries.IsEntire.subring R ⧸ constantMaximalIdeal m)
        (fun l ↦ MvPolynomial.map (Ideal.Quotient.mk (constantMaximalIdeal m)) (f l)) ↔
      LinearIndependent (R ⧸ m)
        (fun l ↦ MvPolynomial.map
          ((Ideal.Quotient.mk m).comp (entireConstantCoeff R)) (f l)) := by
  have hcomp :
      (Ideal.Quotient.mk m).comp (entireConstantCoeff R) =
        (constantMaximalIdealQuotientRingEquiv m).toRingHom.comp
          (Ideal.Quotient.mk (constantMaximalIdeal m)) := by
    ext F
    rfl
  rw [linearIndependent_mvPolynomial_map_ringEquiv
    (constantMaximalIdealQuotientRingEquiv m)]
  have hfun :
      (fun l ↦ MvPolynomial.map (constantMaximalIdealQuotientRingEquiv m).toRingHom
          (MvPolynomial.map (Ideal.Quotient.mk (constantMaximalIdeal m)) (f l))) =
        fun l ↦ MvPolynomial.map ((Ideal.Quotient.mk m).comp (entireConstantCoeff R)) (f l) :=
    funext fun l ↦ by rw [MvPolynomial.map_map, ← hcomp]
  rw [hfun]

/-- **Entire constant maximal-ideal Wronskian criterion**: specialization of
`genWronskian_eval_maximalIdeal_crit` to `PowerSeries.IsEntire.subring R` and
`constantMaximalIdeal m`. -/
theorem genWronskian_eval_entireConstantMaximal_crit {R σ : Type*} [NormedCommRing R]
    (m : Ideal R) [m.IsMaximal] [CharZero (R ⧸ m)] {k : ℕ}
    (f : Fin k → MvPolynomial σ (PowerSeries.IsEntire.subring R)) :
    LinearIndependent (PowerSeries.IsEntire.subring R ⧸ constantMaximalIdeal m)
        (fun l ↦ MvPolynomial.map (Ideal.Quotient.mk (constantMaximalIdeal m)) (f l)) ↔
      ∃ D : Fin k → σ →₀ ℕ, (∀ j, (D j).degree ≤ j) ∧
        ∃ x : σ → PowerSeries.IsEntire.subring R,
          MvPolynomial.eval x (MvPolynomial.genWronskian D f) ∉ constantMaximalIdeal m := by
  have _ := isMaximal_constantMaximalIdeal m
  have _ := constantMaximalIdealQuotientRingEquiv_charZero m
  exact genWronskian_eval_maximalIdeal_crit (constantMaximalIdeal m) f

/-- **Entire constant-coefficient residue Wronskian criterion**: a family of multivariate
polynomials with entire power-series coefficients is linearly independent after reducing constant
terms modulo `m` if and only if some admissible generalized Hasse Wronskian evaluates to an entire
series whose constant coefficient lies outside `m`. -/
theorem genWronskian_eval_entireConstantResidue_crit {R σ : Type*} [NormedCommRing R]
    (m : Ideal R) [m.IsMaximal] [CharZero (R ⧸ m)] {k : ℕ}
    (f : Fin k → MvPolynomial σ (PowerSeries.IsEntire.subring R)) :
    LinearIndependent (R ⧸ m)
        (fun l ↦ MvPolynomial.map
          ((Ideal.Quotient.mk m).comp (entireConstantCoeff R)) (f l)) ↔
      ∃ D : Fin k → σ →₀ ℕ, (∀ j, (D j).degree ≤ j) ∧
        ∃ x : σ → PowerSeries.IsEntire.subring R,
          PowerSeries.constantCoeff
            ((MvPolynomial.eval x (MvPolynomial.genWronskian D f) :
              PowerSeries.IsEntire.subring R) : R⟦X⟧) ∉ m := by
  rw [← linearIndependent_entireConstantMaximal_iff_residue]
  simpa only [mem_constantMaximalIdeal_iff] using
    genWronskian_eval_entireConstantMaximal_crit m f

/-- Commutation of `PowerSeries.IsEntire.evalAtHom` with `MvPolynomial.genWronskian`. -/
theorem genWronskian_evalAt_entire_eq {R A σ : Type*} [NormedCommRing R] [NormedCommRing A]
    [Algebra R A] [IsBoundedSMul R A] [CompleteSpace A] (b : A) {k : ℕ}
    (D : Fin k → σ →₀ ℕ) (f : Fin k → MvPolynomial σ (PowerSeries.IsEntire.subring R)) :
    MvPolynomial.map (PowerSeries.IsEntire.evalAtHom R b) (MvPolynomial.genWronskian D f) =
      MvPolynomial.genWronskian D
        (fun l ↦ MvPolynomial.map (PowerSeries.IsEntire.evalAtHom R b) (f l)) :=
  MvPolynomial.map_genWronskian (PowerSeries.IsEntire.evalAtHom R b) D f

/-- Applying `PowerSeries.IsEntire.evalAtHom R b` to an evaluated generalized Hasse Wronskian
evaluates the mapped Wronskian at the pointwise evaluated coordinates. -/
theorem evalAtHom_eval_genWronskian {R A σ : Type*} [NormedCommRing R] [NormedCommRing A]
    [Algebra R A] [IsBoundedSMul R A] [CompleteSpace A] (b : A) {k : ℕ}
    (D : Fin k → σ →₀ ℕ) (f : Fin k → MvPolynomial σ (PowerSeries.IsEntire.subring R))
    (x : σ → PowerSeries.IsEntire.subring R) :
    PowerSeries.IsEntire.evalAtHom R b (MvPolynomial.eval x (MvPolynomial.genWronskian D f)) =
      MvPolynomial.eval (fun s ↦ (x s : R⟦X⟧).evalAt b)
        (MvPolynomial.genWronskian D
          (fun l ↦ MvPolynomial.map (PowerSeries.IsEntire.evalAtHom R b) (f l))) := by
  rw [MvPolynomial.map_eval, genWronskian_evalAt_entire_eq]
  refine congrArg (fun u ↦ MvPolynomial.eval u _) (funext fun s ↦ ?_)
  exact PowerSeries.IsEntire.evalAtHom_apply b (x s)

private theorem map_toMvPolynomial {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (i : σ) (p : Polynomial R) :
    MvPolynomial.map φ (p.toMvPolynomial i) = (p.map φ).toMvPolynomial i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

/-- Evaluating the single-variable generalized Wronskian along `k ↦ Finsupp.single i k` recovers
the evaluation of the univariate Hasse Wronskian. -/
theorem eval_genWronskian_single_toMvPolynomial {R σ : Type*} [CommRing R] (i : σ) {m : ℕ}
    (g : Fin m → Polynomial R) (x : σ → R) :
    MvPolynomial.eval x
        (MvPolynomial.genWronskian (fun k ↦ Finsupp.single i (k : ℕ))
          (fun l ↦ (g l).toMvPolynomial i)) =
      (Polynomial.hasseWronskian g).eval (x i) := by
  rw [MvPolynomial.genWronskian_single_toMvPolynomial, MvPolynomial.eval_toMvPolynomial]

/-- **Univariate maximal-ideal Hasse Wronskian criterion**: over a commutative ring `R` and
maximal ideal `M` with `CharZero (R ⧸ M)`, a family `g : Fin m → Polynomial R` is linearly
independent modulo `M` if and only if `Polynomial.hasseWronskian g` evaluates outside `M` at some
point `a : R`. -/
theorem hasseWronskian_eval_maximalIdeal_crit {R : Type*} [CommRing R] (M : Ideal R)
    [M.IsMaximal] [CharZero (R ⧸ M)] {m : ℕ} (g : Fin m → Polynomial R) :
    LinearIndependent (R ⧸ M) (fun l ↦ (g l).map (Ideal.Quotient.mk M)) ↔
      ∃ a : R, (Polynomial.hasseWronskian g).eval a ∉ M := by
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  constructor
  · intro hg
    have hW : (Polynomial.hasseWronskian g).map (Ideal.Quotient.mk M) ≠ 0 := by
      rw [← Polynomial.hasseWronskian_map]
      exact Polynomial.hasseWronskian_ne_zero_of_linearIndependent hg
    obtain ⟨y, hy⟩ : ∃ y : R ⧸ M,
        ((Polynomial.hasseWronskian g).map (Ideal.Quotient.mk M)).eval y ≠ 0 := by
      by_contra! h
      exact hW (Polynomial.funext fun y ↦ by simp [h y])
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨a, fun haM ↦ hy ?_⟩
    rw [Polynomial.eval_map_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr haM
  · rintro ⟨a, ha⟩
    let f : Fin m → MvPolynomial Unit R := fun l ↦ (g l).toMvPolynomial ()
    let D : Fin m → Unit →₀ ℕ := fun k ↦ Finsupp.single () (k : ℕ)
    have hcrit : LinearIndependent (R ⧸ M)
        (fun l ↦ MvPolynomial.map (Ideal.Quotient.mk M) (f l)) := by
      refine (genWronskian_eval_maximalIdeal_crit M f).mpr ⟨D, fun k ↦ ?_, fun _ ↦ a, ?_⟩
      · simp [D]
      · simpa [D, f, eval_genWronskian_single_toMvPolynomial] using ha
    have hcomp :
        (fun l ↦ MvPolynomial.map (Ideal.Quotient.mk M) (f l)) =
          (Polynomial.toMvPolynomial () :
              Polynomial (R ⧸ M) →ₐ[R ⧸ M] MvPolynomial Unit (R ⧸ M)).toLinearMap ∘
            fun l ↦ (g l).map (Ideal.Quotient.mk M) := by
      ext1 l
      exact map_toMvPolynomial (Ideal.Quotient.mk M) () (g l)
    rw [hcomp] at hcrit
    exact hcrit.of_comp

/-- **Univariate entire constant maximal-ideal Hasse Wronskian criterion**: specialization of
`hasseWronskian_eval_maximalIdeal_crit` to `PowerSeries.IsEntire.subring R` and
`constantMaximalIdeal m`. -/
theorem hasseWronskian_eval_entireConstantMaximal_crit {R : Type*} [NormedCommRing R]
    (m : Ideal R) [m.IsMaximal] [CharZero (R ⧸ m)] {k : ℕ}
    (g : Fin k → Polynomial (PowerSeries.IsEntire.subring R)) :
    LinearIndependent (PowerSeries.IsEntire.subring R ⧸ constantMaximalIdeal m)
        (fun l ↦ (g l).map (Ideal.Quotient.mk (constantMaximalIdeal m))) ↔
      ∃ a : PowerSeries.IsEntire.subring R,
        (Polynomial.hasseWronskian g).eval a ∉ constantMaximalIdeal m := by
  have _ := isMaximal_constantMaximalIdeal m
  have _ := constantMaximalIdealQuotientRingEquiv_charZero m
  exact hasseWronskian_eval_maximalIdeal_crit (constantMaximalIdeal m) g

end WronskianIdealBridge

end Topology.EntireWronskianDoubleBundleInterop
