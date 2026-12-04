module

public import PaperLib.FieldTheory.FunctionField.PureGap
public import TauCeti.FieldTheory.FunctionField.Differential.Equiv

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Differential.LocalComponent
import TauCeti.FieldTheory.FunctionField.Differential.LocalOrder
import TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Weil Differential Filtrations, Canonical Divisors, and Multi-Point Pure Gaps

This module bridges the multi-point Weierstrass semigroup and pure-gap theory
(`PureGap.multiPointDivisor`, `PureGap.IsWeierstrassTuple`, `PureGap.IsMultiPointGap`,
`PureGap.IsPureGap`) with the Weil differential filtration `TauCeti.weilDifferentialFiltration`,
canonical divisors `TauCeti.canonicalClass`, and duality isomorphisms
`TauCeti.riemannRochSpaceEquivWeilDifferentialFiltration`.

## Main declarations

- **Filtration monotonicity and duality** (`weilDifferentialFiltration_antitone_divisor`,
  `weilDifferentialFiltration_multiPointDivisor_antitone`,
  `weilDifferentialFiltration_le_sub_ofPoint`, `multiPointDivisor_sup`,
  `weilDifferentialFiltration_multiPointDivisor_sup`,
  `repartitionDualMul_multiPointDivisor_mem_iff`,
  `dim_sub_multiPointDivisor_eq_finrank_weilDifferentialFiltration`,
  `map_multiPointDivisor_repartitionDualMulRight`,
  `riemannRochSpaceEquivWeilDifferentialFiltration_multiPointDivisor_apply`,
  `multiPointWeilDifferentialFiltrationEquivOfRingEquiv`,
  `coe_multiPointWeilDifferentialFiltrationEquivOfRingEquiv_apply`,
  `coe_multiPointWeilDifferentialFiltrationEquivOfRingEquiv_symm_apply`): order-reversal, lattice
  identities, principal-divisor transport, Riemann–Roch duality, and ring-equivalence transport on
  multi-point Weil differential filtrations.
- **Single-place jump duality** (`intCast_dim_sub_ofPoint_add_finrank_weilDifferentialFiltration`,
  `dim_eq_dim_sub_ofPoint_iff_finrank_weilDifferentialFiltration_eq_add_degree`,
  `dim_eq_dim_sub_ofPoint_iff_weilDifferentialFiltration_ne`,
  `weilDifferentialFiltration_ne_iff_exists_weilDifferentialOrder_eq`,
  `weilDifferentialFiltration_ne_iff_exists_repartitionDualComponent_uniformizer_ne_zero`): exact
  conservation of `ℓ(D) - ℓ(D - P)` and `dim_k Ω_F(D - P) - dim_k Ω_F(D) = deg P`, plus order
  and uniformizer-component criteria at rational places.
- **Homma–Kim multi-point jump equivalence**
  (`isWeierstrassTuple_iff_exists_notMem_riemannRochSpace_sub_ofPoint`,
  `isMultiPointGap_of_exists_weilDifferential_jump`,
  `isMultiPointGap_iff_weilDifferential_jump`,
  `isMultiPointGap_iff_weilDifferential_jump_of_card_le_two`,
  `isMultiPointGap_iff_weilDifferential_jump_of_card_le_card`): equivalence between multi-point
  Weierstrass gaps and non-trivial jumps of `Ω_F(D - Q_j)` over infinite fields or small
  point counts (`|ι| ≤ 2` unconditionally; `|ι| ≤ |k|` over finite fields).
- **Pure gaps, canonical criterion, and Goppa distance improvement**
  (`isPureGap_iff_forall_weilDifferentialFiltration_ne`,
  `isPureGap_iff_forall_finrank_weilDifferentialFiltration_succ`,
  `isPureGap_iff_forall_exists_weilDifferentialOrder_eq`,
  `isPureGap_canonicalDivisor_criterion`,
  `finrank_weilDifferentialFiltration_box_sub_eq`,
  `pureGap_goppaDistance_improvement`, `pureGap_goppaDistance_improvement_of_lt`):
  characterizations of pure gaps via Weil differentials and arbitrary canonical divisors,
  box filtration dimension drop, and the Carvalho–Torres minimum Hamming distance improvement.
- **Genus-zero gaplessness and contrasting witnesses** (`not_isPureGap_of_genus_eq_zero`,
  `isWeierstrassTuple_of_genus_eq_zero`, `rationalFunctionField_noPureGap_witness`,
  `ellipticWeierstrassCurve_pureGap_weilDifferential_witness`,
  `ellipticCurveY2EqX3Add1_pureGap_weilDifferential_witness`): vanishing of `Ω_F(D_Q(a))` in
  genus zero, concrete `RatFunc ℚ` gaplessness witness, and positive genus-one witnesses on
  elliptic Weierstrass curves (verified under standard Lean axioms).
-/

public section

namespace FieldTheory.WeilGapFrobeniusInterop

open PaperLib
open TauCeti TauCeti.Place TauCeti.AlgebraicGeometry
open scoped WithZero

/-! ### Weil differential filtration monotonicity, multi-point divisors, and duality -/

section FiltrationAndDuality

section Monotonicity

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Enlarging the bounding divisor shrinks the Weil differential filtration. -/
theorem weilDifferentialFiltration_antitone_divisor {D E : Divisor k F} (hDE : D ≤ E) :
    weilDifferentialFiltration E ≤ weilDifferentialFiltration D :=
  weilDifferentialFiltration_antitone hDE

/-- Subtracting a point enlarges (or preserves) the Weil differential filtration:
`Ω_F(D) ≤ Ω_F(D - P)`. -/
theorem weilDifferentialFiltration_le_sub_ofPoint (D : Divisor k F) (P : Place k F) :
    weilDifferentialFiltration D ≤
      weilDifferentialFiltration (D - AlgebraicGeometry.WeilDivisor.ofPoint P) :=
  weilDifferentialFiltration_antitone (sub_le_self D (WeilDivisor.ofPoint_nonneg P))

end Monotonicity

section MultiPointFiltration

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- Monotonicity of `weilDifferentialFiltration` along multi-point multiplicity tuples:
if `a i ≤ b i` for all `i`, then `Ω_F(D_Q(b)) ≤ Ω_F(D_Q(a))`. -/
theorem weilDifferentialFiltration_multiPointDivisor_antitone (Q : ι → Place k F)
    {a b : ι → ℤ} (hab : ∀ i, a i ≤ b i) :
    weilDifferentialFiltration (PureGap.multiPointDivisor Q b) ≤
      weilDifferentialFiltration (PureGap.multiPointDivisor Q a) :=
  weilDifferentialFiltration_antitone (PureGap.multiPointDivisor_mono hab)

/-- For an injective family of places `Q : ι → Place k F`, `multiPointDivisor Q` preserves
binary suprema: `D_Q(a ⊔ b) = D_Q(a) ⊔ D_Q(b)`. -/
theorem multiPointDivisor_sup {Q : ι → Place k F} (hQ : Function.Injective Q) (a b : ι → ℤ) :
    PureGap.multiPointDivisor Q (a ⊔ b) =
      PureGap.multiPointDivisor Q a ⊔ PureGap.multiPointDivisor Q b := by
  classical
  refine WeilDivisor.ext fun P ↦ ?_
  by_cases hP : ∃ i : ι, Q i = P
  · obtain ⟨i, rfl⟩ := hP
    rw [WeilDivisor.coeff_sup, PureGap.coeff_multiPointDivisor_apply hQ,
      PureGap.coeff_multiPointDivisor_apply hQ, PureGap.coeff_multiPointDivisor_apply hQ]
    rfl
  · push Not at hP
    rw [WeilDivisor.coeff_sup,
      PureGap.coeff_multiPointDivisor_of_forall_ne _ fun i ↦ (hP i).symm,
      PureGap.coeff_multiPointDivisor_of_forall_ne _ fun i ↦ (hP i).symm,
      PureGap.coeff_multiPointDivisor_of_forall_ne _ fun i ↦ (hP i).symm, sup_idem]

/-- For an injective family `Q : ι → Place k F`, the Weil differential filtration turns
pointwise maxima of multiplicity tuples into intersections:
`Ω_F(D_Q(a ⊔ b)) = Ω_F(D_Q(a)) ∩ Ω_F(D_Q(b))`. -/
theorem weilDifferentialFiltration_multiPointDivisor_sup {Q : ι → Place k F}
    (hQ : Function.Injective Q) (a b : ι → ℤ) :
    weilDifferentialFiltration (PureGap.multiPointDivisor Q (a ⊔ b)) =
      weilDifferentialFiltration (PureGap.multiPointDivisor Q a) ⊓
        weilDifferentialFiltration (PureGap.multiPointDivisor Q b) := by
  rw [multiPointDivisor_sup hQ, weilDifferentialFiltration_sup]

/-- Transport of multi-point Weil differential filtration membership under `repartitionDualMul`:
`z · ω ∈ Ω_F(D_Q(a))` if and only if `ω ∈ Ω_F(D_Q(a) - div z)`. -/
theorem repartitionDualMul_multiPointDivisor_mem_iff (hF : IsFunctionField k F) (z : Fˣ)
    (Q : ι → Place k F) (a : ι → ℤ) (ω : Module.Dual k ↥(repartitionSpace k F)) :
    repartitionDualMul hF (z : F) ω ∈
        weilDifferentialFiltration (PureGap.multiPointDivisor Q a) ↔
      ω ∈ weilDifferentialFiltration
        (PureGap.multiPointDivisor Q a - Divisor.principal hF z) := by
  have h := repartitionDualMul_mem_weilDifferentialFiltration_iff hF z
    (D := PureGap.multiPointDivisor Q a - Divisor.principal hF z) (ω := ω)
  rwa [sub_add_cancel] at h

/-- Adding `div z` to a multi-point divisor translates filtration membership under `z · ω`. -/
theorem repartitionDualMul_multiPointDivisor_add_principal_mem_iff (hF : IsFunctionField k F)
    (z : Fˣ) (Q : ι → Place k F) (a : ι → ℤ) (ω : Module.Dual k ↥(repartitionSpace k F)) :
    repartitionDualMul hF (z : F) ω ∈
        weilDifferentialFiltration (PureGap.multiPointDivisor Q a + Divisor.principal hF z) ↔
      ω ∈ weilDifferentialFiltration (PureGap.multiPointDivisor Q a) :=
  repartitionDualMul_mem_weilDifferentialFiltration_iff hF z

/-- When `z ∈ Fˣ` has principal divisor supported on `Q` as `D_Q(c)`, multiplying a Weil
differential by `z` shifts the multi-point filtration index by `-c`. -/
theorem repartitionDualMul_multiPointDivisor_mem_iff_of_principal_eq (hF : IsFunctionField k F)
    {z : Fˣ} {Q : ι → Place k F} {c : ι → ℤ}
    (hz : Divisor.principal hF z = PureGap.multiPointDivisor Q c)
    (a : ι → ℤ) (ω : Module.Dual k ↥(repartitionSpace k F)) :
    repartitionDualMul hF (z : F) ω ∈
        weilDifferentialFiltration (PureGap.multiPointDivisor Q a) ↔
      ω ∈ weilDifferentialFiltration (PureGap.multiPointDivisor Q (a - c)) := by
  rw [repartitionDualMul_multiPointDivisor_mem_iff, hz, PureGap.multiPointDivisor_sub]

/-- Duality dimension identity for multi-point divisors:
`ℓ(W - D_Q(a)) = dim_k Ω_F(D_Q(a))` when `W = (ω)`. -/
theorem dim_sub_multiPointDivisor_eq_finrank_weilDifferentialFiltration
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W)
    (Q : ι → Place k F) (a : ι → ℤ) :
    Divisor.dim (W - PureGap.multiPointDivisor Q a) =
      Module.finrank k ↥(weilDifferentialFiltration (PureGap.multiPointDivisor Q a)) :=
  dim_sub_eq_finrank_weilDifferentialFiltration hF hex hW (PureGap.multiPointDivisor Q a)

/-- Under `repartitionDualMulRight hF ω`, the image of `L(W - D_Q(a))` is `Ω_F(D_Q(a))`. -/
theorem map_multiPointDivisor_repartitionDualMulRight (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    {W : Divisor k F} (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W)
    (Q : ι → Place k F) (a : ι → ℤ) :
    Submodule.map (repartitionDualMulRight hF ω)
        (riemannRochSpace (W - PureGap.multiPointDivisor Q a)) =
      weilDifferentialFiltration (PureGap.multiPointDivisor Q a) :=
  map_riemannRochSpace_repartitionDualMulRight hF hex hW (PureGap.multiPointDivisor Q a)

/-- Explicit action of the duality isomorphism
`riemannRochSpaceEquivWeilDifferentialFiltration` on `L(W - D_Q(a))`: it maps `x` to `x · ω`. -/
theorem riemannRochSpaceEquivWeilDifferentialFiltration_multiPointDivisor_apply
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W)
    (Q : ι → Place k F) (a : ι → ℤ)
    (x : ↥(riemannRochSpace (W - PureGap.multiPointDivisor Q a))) :
    (riemannRochSpaceEquivWeilDifferentialFiltration hF hex hW
        (PureGap.multiPointDivisor Q a) x :
      Module.Dual k ↥(repartitionSpace k F)) =
      repartitionDualMul hF (x : F) ω :=
  riemannRochSpaceEquivWeilDifferentialFiltration_apply hF hex hW
    (PureGap.multiPointDivisor Q a) x

section RingEquivTransport

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Transport of multi-point Weil differential filtrations across a ring equivalence
`τ : F ≃+* F'` compatible with `σ : k ≃+* k'`. -/
noncomputable def multiPointWeilDifferentialFiltrationEquivOfRingEquiv
    {k' F' : Type*} [Field k'] [Field F'] [Algebra k' F']
    (σ : k ≃+* k') (τ : F ≃+* F') (h : ∀ c : k, τ (algebraMap k F c) = algebraMap k' F' (σ c))
    (Q : ι → Place k F) (a : ι → ℤ) :
    ↥(weilDifferentialFiltration (PureGap.multiPointDivisor Q a)) ≃ₛₗ[(σ : k →+* k')]
      ↥(weilDifferentialFiltration
        (PureGap.multiPointDivisor (Place.equivOfRingEquiv σ τ h ∘ Q) a)) := by
  have hpt (i : ι) :
      Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) (WeilDivisor.ofPoint (Q i)) =
        WeilDivisor.ofPoint (Place.equivOfRingEquiv σ τ h (Q i)) := by
    refine WeilDivisor.ext fun P ↦ ?_
    change (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) (WeilDivisor.ofPoint (Q i))) P =
      (WeilDivisor.ofPoint (Place.equivOfRingEquiv σ τ h (Q i))).coeff P
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    by_cases hP : P = Place.equivOfRingEquiv σ τ h (Q i)
    · subst hP
      rw [Equiv.symm_apply_apply]
      exact (WeilDivisor.coeff_ofPoint_self _).trans (WeilDivisor.coeff_ofPoint_self _).symm
    · have hne : (Place.equivOfRingEquiv σ τ h).symm P ≠ Q i :=
        fun heq ↦ hP (by rw [← heq, Equiv.apply_symm_apply])
      change (WeilDivisor.ofPoint (Q i)).coeff ((Place.equivOfRingEquiv σ τ h).symm P) = _
      rw [WeilDivisor.coeff_ofPoint_of_ne hne, WeilDivisor.coeff_ofPoint_of_ne hP]
  have hdom : Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) (PureGap.multiPointDivisor Q a) =
      PureGap.multiPointDivisor (Place.equivOfRingEquiv σ τ h ∘ Q) a := by
    simp only [PureGap.multiPointDivisor_def, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpt i]
    rfl
  exact (weilDifferentialFiltrationEquivOfRingEquiv σ τ h
    (PureGap.multiPointDivisor Q a)).trans (LinearEquiv.ofEq _ _ (by rw [hdom]))

/-- `multiPointWeilDifferentialFiltrationEquivOfRingEquiv` restricts
`TauCeti.repartitionDualEquivOfRingEquiv` to the multi-point Weil differential filtration. -/
@[simp]
theorem coe_multiPointWeilDifferentialFiltrationEquivOfRingEquiv_apply
    {k' F' : Type*} [Field k'] [Field F'] [Algebra k' F']
    (σ : k ≃+* k') (τ : F ≃+* F') (h : ∀ c : k, τ (algebraMap k F c) = algebraMap k' F' (σ c))
    (Q : ι → Place k F) (a : ι → ℤ)
    (ω : ↥(weilDifferentialFiltration (PureGap.multiPointDivisor Q a))) :
    (multiPointWeilDifferentialFiltrationEquivOfRingEquiv σ τ h Q a ω :
        Module.Dual k' ↥(repartitionSpace k' F')) =
      repartitionDualEquivOfRingEquiv σ τ h ω := by
  rw [multiPointWeilDifferentialFiltrationEquivOfRingEquiv, LinearEquiv.trans_apply]
  exact coe_weilDifferentialFiltrationEquivOfRingEquiv_apply σ τ h
    (PureGap.multiPointDivisor Q a) ω

/-- The inverse of `multiPointWeilDifferentialFiltrationEquivOfRingEquiv` restricts the inverse
of `TauCeti.repartitionDualEquivOfRingEquiv`. -/
@[simp]
theorem coe_multiPointWeilDifferentialFiltrationEquivOfRingEquiv_symm_apply
    {k' F' : Type*} [Field k'] [Field F'] [Algebra k' F']
    (σ : k ≃+* k') (τ : F ≃+* F') (h : ∀ c : k, τ (algebraMap k F c) = algebraMap k' F' (σ c))
    (Q : ι → Place k F) (a : ι → ℤ)
    (η : ↥(weilDifferentialFiltration
      (PureGap.multiPointDivisor (Place.equivOfRingEquiv σ τ h ∘ Q) a))) :
    ((multiPointWeilDifferentialFiltrationEquivOfRingEquiv σ τ h Q a).symm η :
        Module.Dual k ↥(repartitionSpace k F)) =
      (repartitionDualEquivOfRingEquiv σ τ h).symm η := by
  rw [multiPointWeilDifferentialFiltrationEquivOfRingEquiv, LinearEquiv.symm_trans_apply,
    coe_weilDifferentialFiltrationEquivOfRingEquiv_symm_apply]
  rfl

/-- Dimension invariance of multi-point Weil differential filtrations across a `k`-algebra
equivalence `e : F ≃ₐ[k] F'`. -/
theorem finrank_weilDifferentialFiltration_multiPointDivisor_of_algEquiv
    {F' : Type*} [Field F'] [Algebra k F'] (e : F ≃ₐ[k] F')
    (Q : ι → Place k F) (a : ι → ℤ) :
    Module.finrank k ↥(weilDifferentialFiltration
        (PureGap.multiPointDivisor
          (Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes ∘ Q) a)) =
      Module.finrank k ↥(weilDifferentialFiltration (PureGap.multiPointDivisor Q a)) :=
  (multiPointWeilDifferentialFiltrationEquivOfRingEquiv
    (RingEquiv.refl k) e.toRingEquiv e.commutes Q a).finrank_eq.symm

end RingEquivTransport

end MultiPointFiltration

end FiltrationAndDuality

/-! ### Single-place Riemann–Roch and Weil-differential jump duality -/

section SinglePlaceJump

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Single-place jump conservation identity**:
`(ℓ(D) - ℓ(D - P)) + (dim_k Ω_F(D - P) - dim_k Ω_F(D)) = deg P`. -/
theorem intCast_dim_sub_ofPoint_add_finrank_weilDifferentialFiltration
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (D : Divisor k F) (P : Place k F) :
    (Divisor.dim D : ℤ) - Divisor.dim (D - AlgebraicGeometry.WeilDivisor.ofPoint P) +
      ((Module.finrank k
          ↥(weilDifferentialFiltration (D - AlgebraicGeometry.WeilDivisor.ofPoint P)) : ℤ) -
        Module.finrank k ↥(weilDifferentialFiltration D)) = P.degree := by
  have h1 := finrank_weilDifferentialFiltration hF hex D
  have h2 := finrank_weilDifferentialFiltration hF hex (D - WeilDivisor.ofPoint P)
  rw [Divisor.indexOfSpecialty_def] at h1 h2
  rw [Divisor.degree_sub, Divisor.degree_ofPoint] at h2
  omega

/-- For any place `P` (not necessarily rational), `ℓ(D) = ℓ(D - P)` holds if and only if
`dim_k Ω_F(D - P) = dim_k Ω_F(D) + deg P`. -/
theorem dim_eq_dim_sub_ofPoint_iff_finrank_weilDifferentialFiltration_eq_add_degree
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (D : Divisor k F) (P : Place k F) :
    Divisor.dim D = Divisor.dim (D - AlgebraicGeometry.WeilDivisor.ofPoint P) ↔
      Module.finrank k
          ↥(weilDifferentialFiltration (D - AlgebraicGeometry.WeilDivisor.ofPoint P)) =
        Module.finrank k ↥(weilDifferentialFiltration D) + P.degree := by
  have h := intCast_dim_sub_ofPoint_add_finrank_weilDifferentialFiltration hF hex D P
  omega

/-- At a rational place `P` (`P.degree = 1`), `ℓ(D) = ℓ(D - P)` holds if and only if the
Weil differential filtration strictly jumps: `Ω_F(D - P) ≠ Ω_F(D)`. -/
theorem dim_eq_dim_sub_ofPoint_iff_weilDifferentialFiltration_ne
    (hF : IsFunctionField k F) (D : Divisor k F) {P : Place k F} (hP : P.degree = 1) :
    Divisor.dim D = Divisor.dim (D - AlgebraicGeometry.WeilDivisor.ofPoint P) ↔
      weilDifferentialFiltration (D - AlgebraicGeometry.WeilDivisor.ofPoint P) ≠
        weilDifferentialFiltration D := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have hle : weilDifferentialFiltration D ≤
      weilDifferentialFiltration (D - WeilDivisor.ofPoint P) :=
    weilDifferentialFiltration_le_sub_ofPoint D P
  have hfin : FiniteDimensional k ↥(weilDifferentialFiltration (D - WeilDivisor.ofPoint P)) :=
    finiteDimensional_weilDifferentialFiltration hF _
  have hdim_le : Divisor.dim (D - WeilDivisor.ofPoint P) ≤ Divisor.dim D :=
    Divisor.dim_mono hF (sub_le_self D (WeilDivisor.ofPoint_nonneg P))
  have hsum := intCast_dim_sub_ofPoint_add_finrank_weilDifferentialFiltration hF hex D P
  rw [hP, Nat.cast_one] at hsum
  constructor
  · intro hdim heq
    have hfr : Module.finrank k ↥(weilDifferentialFiltration (D - WeilDivisor.ofPoint P)) =
        Module.finrank k ↥(weilDifferentialFiltration D) := by rw [heq]
    omega
  · intro hne
    have hlt : Module.finrank k ↥(weilDifferentialFiltration D) <
        Module.finrank k ↥(weilDifferentialFiltration (D - WeilDivisor.ofPoint P)) := by
      have hfr_le : Module.finrank k ↥(weilDifferentialFiltration D) ≤
          Module.finrank k ↥(weilDifferentialFiltration (D - WeilDivisor.ofPoint P)) :=
        Submodule.finrank_mono hle
      refine lt_of_le_of_ne hfr_le fun heq ↦ hne ?_
      exact (Submodule.eq_of_le_of_finrank_eq hle heq).symm
    omega

/-- The Weil differential filtration jumps at `P` (`Ω_F(D - P) ≠ Ω_F(D)`) if and only if
there exists a nonzero Weil differential `η` bounded by `D - P` with exact order
`v_P(η) = D(P) - 1` at `P`. -/
theorem weilDifferentialFiltration_ne_iff_exists_weilDifferentialOrder_eq
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (D : Divisor k F) (P : Place k F) :
    weilDifferentialFiltration (D - AlgebraicGeometry.WeilDivisor.ofPoint P) ≠
        weilDifferentialFiltration D ↔
      ∃ (η : Module.Dual k ↥(repartitionSpace k F))
        (hmem : η ∈ weilDifferentialSpace k F) (hη : η ≠ 0),
        D - AlgebraicGeometry.WeilDivisor.ofPoint P ≤
            weilDifferentialDivisor hF hex hmem hη ∧
          weilDifferentialOrder hF hex hmem hη P = D.coeff P - 1 := by
  constructor
  · intro hne
    have hle := weilDifferentialFiltration_le_sub_ofPoint D P
    have hnot : ¬ weilDifferentialFiltration (D - WeilDivisor.ofPoint P) ≤
        weilDifferentialFiltration D := fun h ↦ hne (le_antisymm h hle)
    obtain ⟨η, hηsub, hηnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hη0 : η ≠ 0 := fun h0 ↦ hηnot (h0 ▸ Submodule.zero_mem _)
    have hmem : η ∈ weilDifferentialSpace k F :=
      weilDifferentialFiltration_le_weilDifferentialSpace _ hηsub
    refine ⟨η, hmem, hη0, ?_, ?_⟩
    · exact (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hmem hη0 _).mp
        hηsub
    · have hge : D.coeff P - 1 ≤ weilDifferentialOrder hF hex hmem hη0 P := by
        have hc := WeilDivisor.coeff_le_coeff
          ((mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hmem hη0 _).mp
            hηsub) P
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self,
          coeff_weilDifferentialDivisor] at hc
        exact hc
      have hlt : weilDifferentialOrder hF hex hmem hη0 P < D.coeff P := by
        by_contra hnotle
        push Not at hnotle
        refine hηnot ((mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor
          hF hex hmem hη0 _).mpr (WeilDivisor.le_iff.mpr fun Q ↦ ?_))
        rcases eq_or_ne Q P with rfl | hQP
        · rwa [coeff_weilDifferentialDivisor]
        · have hc := WeilDivisor.coeff_le_coeff
            ((mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor
              hF hex hmem hη0 _).mp hηsub) Q
          rwa [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQP, sub_zero] at hc
      omega
  · rintro ⟨η, hmem, hη, hle, hord⟩
    intro heqfilt
    have hηsub : η ∈ weilDifferentialFiltration (D - WeilDivisor.ofPoint P) :=
      (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hmem hη _).mpr hle
    rw [heqfilt, mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hmem hη]
      at hηsub
    have hc := WeilDivisor.coeff_le_coeff hηsub P
    rw [coeff_weilDifferentialDivisor, hord] at hc
    omega

/-- Uniformizer local-component criterion at a rational place `P` with uniformizer `t`:
`Ω_F(D - P) ≠ Ω_F(D)` if and only if some `η ∈ Ω_F(D - P)` does not kill `t ^ (-D(P))`. -/
theorem weilDifferentialFiltration_ne_iff_exists_repartitionDualComponent_uniformizer_ne_zero
    (hF : IsFunctionField k F) (D : Divisor k F) {P : Place k F} (hP : P.degree = 1)
    {t : F} (ht : P.valuation.IsUniformizer t) :
    weilDifferentialFiltration (D - AlgebraicGeometry.WeilDivisor.ofPoint P) ≠
        weilDifferentialFiltration D ↔
      ∃ η ∈ weilDifferentialFiltration (D - AlgebraicGeometry.WeilDivisor.ofPoint P),
        repartitionDualComponent η P (t ^ (-D.coeff P)) ≠ 0 := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have hordt : P.ord t = 1 := (P.isUniformizer_iff_ord_eq_one).mp ht
  have ht0 : t ≠ 0 := fun h ↦ by
    rw [h, Place.ord_zero] at hordt
    exact one_ne_zero hordt.symm
  constructor
  · intro hne
    obtain ⟨η, hmem, hη0, hle, hord⟩ :=
      (weilDifferentialFiltration_ne_iff_exists_weilDifferentialOrder_eq hF hex D P).mp hne
    refine ⟨η, (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor
      hF hex hmem hη0 _).mpr hle, ?_⟩
    have hnz := repartitionDualComponent_uniformizer_zpow_ne_zero hF hex hmem hη0 hP ht
    have hexp : -weilDifferentialOrder hF hex hmem hη0 P - 1 = -D.coeff P := by omega
    rwa [hexp] at hnz
  · rintro ⟨η, hηsub, hnz⟩
    have hη0 : η ≠ 0 := fun h0 ↦ hnz (by rw [h0, repartitionDualComponent_apply]; simp)
    have hmem : η ∈ weilDifferentialSpace k F :=
      weilDifferentialFiltration_le_weilDifferentialSpace _ hηsub
    intro heq
    rw [heq] at hηsub
    have hval : P.valuation (t ^ (-D.coeff P)) ≤ WithZero.exp (D.coeff P) := by
      rw [P.valuation_eq_exp_neg_ord (zpow_ne_zero _ ht0), Place.ord_zpow, hordt, mul_one,
        neg_neg]
    exact hnz (repartitionDualComponent_apply_eq_zero_of_le hηsub P hval)

end SinglePlaceJump

/-! ### Multi-point Weierstrass semigroups and Homma–Kim jump equivalence -/

section HommaKimJump

/-- Avoidance of a finite collection of proper `k`-subspaces when either `k` is infinite,
`s.card ≤ 2`, or `s.card ≤ Nat.card k`. -/
private theorem exists_notMem_finset_submodule {k V ι : Type*} [Field k] [AddCommGroup V]
    [Module k V] (s : Finset ι) (H : ι → Submodule k V) (hH : ∀ i ∈ s, H i < ⊤)
    (hk : Infinite k ∨ s.card ≤ 2 ∨ s.card ≤ Nat.card k) :
    ∃ v : V, ∀ i ∈ s, v ∉ H i := by
  classical
  rcases hk with hinf | htwo | hcard
  · have : Finite s := inferInstance
    let p : s → Submodule k V := fun i ↦ H i.1
    have hp : ∀ i : s, p i ≠ ⊤ := fun i ↦ ne_of_lt (hH i.1 i.2)
    obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
    exact ⟨v, fun i hi ↦ hv ⟨i, hi⟩⟩
  · by_cases hs0 : s.card = 0
    · rw [Finset.card_eq_zero.mp hs0]
      exact ⟨0, by simp⟩
    · by_cases hs1 : s.card = 1
      · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hs1
        obtain ⟨v, hv⟩ : ∃ v : V, v ∉ H i₀ := by
          by_contra hall
          push Not at hall
          exact (hH i₀ (Finset.mem_singleton_self i₀)).ne (Submodule.eq_top_iff'.mpr hall)
        exact ⟨v, fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hv⟩
      · have hs2 : s.card = 2 := by omega
        obtain ⟨i₀, i₁, hne, rfl⟩ := Finset.card_eq_two.mp hs2
        obtain ⟨v₀, hv₀⟩ : ∃ v : V, v ∉ H i₀ := by
          by_contra hall
          push Not at hall
          exact (hH i₀ (Finset.mem_insert_self _ _)).ne (Submodule.eq_top_iff'.mpr hall)
        obtain ⟨v₁, hv₁⟩ : ∃ v : V, v ∉ H i₁ := by
          by_contra hall
          push Not at hall
          exact (hH i₁ (by simp)).ne (Submodule.eq_top_iff'.mpr hall)
        by_cases hv01 : v₀ ∈ H i₁
        · by_cases hv10 : v₁ ∈ H i₀
          · refine ⟨v₀ + v₁, fun i hi ↦ ?_⟩
            rcases Finset.mem_insert.mp hi with rfl | hi1
            · intro hmem
              exact hv₀ (by simpa [add_sub_cancel_right] using (H i).sub_mem hmem hv10)
            · rw [Finset.mem_singleton.mp hi1]
              intro hmem
              exact hv₁ (by simpa [add_sub_cancel_left] using (H i₁).sub_mem hmem hv01)
          · exact ⟨v₁, fun i hi ↦ by
              rcases Finset.mem_insert.mp hi with rfl | hi1
              · exact hv10
              · rw [Finset.mem_singleton.mp hi1]; exact hv₁⟩
        · exact ⟨v₀, fun i hi ↦ by
            rcases Finset.mem_insert.mp hi with rfl | hi1
            · exact hv₀
            · rw [Finset.mem_singleton.mp hi1]; exact hv01⟩
  · by_cases hinf : Infinite k
    · have : Finite s := inferInstance
      let p : s → Submodule k V := fun i ↦ H i.1
      have hp : ∀ i : s, p i ≠ ⊤ := fun i ↦ ne_of_lt (hH i.1 i.2)
      obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
      exact ⟨v, fun i hi ↦ hv ⟨i, hi⟩⟩
    · have : Finite k := not_infinite_iff_finite.mp hinf
      let _ := Fintype.ofFinite k
      rw [Nat.card_eq_fintype_card] at hcard
      induction s using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | @insert i₀ t hi₀ ih =>
        have htcard : t.card ≤ Fintype.card k := by
          have := Finset.card_insert_of_notMem hi₀ (s := t) (a := i₀)
          omega
        obtain ⟨y, hy⟩ := ih
          (fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)) htcard
        by_cases hy0 : y ∈ H i₀
        · obtain ⟨x, hx0⟩ : ∃ x : V, x ∉ H i₀ := by
            by_contra hall
            push Not at hall
            exact (hH i₀ (Finset.mem_insert_self _ _)).ne (Submodule.eq_top_iff'.mpr hall)
          by_cases hxall : ∀ i ∈ t, x ∉ H i
          · refine ⟨x, fun i hi ↦ ?_⟩
            rcases Finset.mem_insert.mp hi with rfl | hit
            · exact hx0
            · exact hxall i hit
          · push Not at hxall
            obtain ⟨i₁, hi₁t, hx1⟩ := hxall
            let badFor : ι → Finset k := fun i ↦
              Finset.univ.filter fun c : k ↦ y + c • x ∈ H i
            have hbad_card : ∀ i ∈ t.erase i₁, (badFor i).card ≤ 1 := fun i hi ↦ by
              refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ ?_
              have hc₁' : y + c₁ • x ∈ H i := (Finset.mem_filter.mp hc₁).2
              have hc₂' : y + c₂ • x ∈ H i := (Finset.mem_filter.mp hc₂).2
              by_contra hne
              have hdiff : (c₁ - c₂) • x ∈ H i := by
                have hsub := (H i).sub_mem hc₁' hc₂'
                rwa [add_sub_add_left_eq_sub, ← sub_smul] at hsub
              have hx_i : x ∈ H i := by
                have hsm := (H i).smul_mem (c₁ - c₂)⁻¹ hdiff
                rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsm
              have hy_i : y ∈ H i := by
                have hsub := (H i).sub_mem hc₁' ((H i).smul_mem c₁ hx_i)
                rwa [add_sub_cancel_right] at hsub
              exact hy i (Finset.mem_of_mem_erase hi) hy_i
            let bad : Finset k := insert 0 ((t.erase i₁).biUnion badFor)
            have hbad_lt : bad.card < Fintype.card k := by
              have h1 : bad.card ≤ 1 + ((t.erase i₁).biUnion badFor).card :=
                (Finset.card_insert_le _ _).trans (by omega)
              have h2 : ((t.erase i₁).biUnion badFor).card ≤ ∑ i ∈ t.erase i₁, (badFor i).card :=
                Finset.card_biUnion_le
              have h3 : ∑ i ∈ t.erase i₁, (badFor i).card ≤ ∑ _i ∈ t.erase i₁, (1 : ℕ) :=
                Finset.sum_le_sum hbad_card
              have h4 : ∑ _i ∈ t.erase i₁, (1 : ℕ) = (t.erase i₁).card := by simp
              have h5 : (t.erase i₁).card = t.card - 1 := Finset.card_erase_of_mem hi₁t
              have h6 : 1 ≤ t.card := Finset.card_pos.mpr ⟨i₁, hi₁t⟩
              have h7 : (insert i₀ t).card = t.card + 1 := Finset.card_insert_of_notMem hi₀
              omega
            have hnonempty : (Finset.univ \ bad).Nonempty := by
              rw [← Finset.card_pos, Finset.card_sdiff]
              have hsub : bad ∩ Finset.univ = bad := Finset.inter_univ bad
              rw [hsub, Finset.card_univ]
              omega
            obtain ⟨c, hc⟩ := hnonempty
            have hc' : c ∉ bad := (Finset.mem_sdiff.mp hc).2
            have hc0 : c ≠ 0 := fun h0 ↦ hc' (h0 ▸ Finset.mem_insert_self 0 _)
            refine ⟨y + c • x, fun i hi ↦ ?_⟩
            rcases Finset.mem_insert.mp hi with rfl | hit
            · intro hmem
              have hcw : c • x ∈ H i := by
                have hsub := (H i).sub_mem hmem hy0
                rwa [add_sub_cancel_left] at hsub
              have hx' : x ∈ H i := by
                have hsm := (H i).smul_mem c⁻¹ hcw
                rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
              exact hx0 hx'
            · by_cases hii₁ : i = i₁
              · subst hii₁
                intro hmem
                have hy' : y ∈ H i := by
                  have hsub := (H i).sub_mem hmem ((H i).smul_mem c hx1)
                  rwa [add_sub_cancel_right] at hsub
                exact hy i hi₁t hy'
              · intro hmem
                refine hc' (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_))
                exact ⟨i, Finset.mem_erase.mpr ⟨hii₁, hit⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ c, hmem⟩⟩
        · refine ⟨y, fun i hi ↦ ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hit
          · exact hy0
          · exact hy i hit

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- **Unconditional characterization of the multi-point Weierstrass semigroup** over ANY field `k`
for an injective family of places `Q : ι → Place k F`: `a : ι → ℕ` is a Weierstrass pole tuple
if and only if `L(D_Q(a))` contains an element lying outside `L(D_Q(a) - Q_j)` for every
positive coordinate `1 ≤ a j`. -/
theorem isWeierstrassTuple_iff_exists_notMem_riemannRochSpace_sub_ofPoint
    (hF : IsFunctionField k F) {Q : ι → Place k F} (hQ : Function.Injective Q) (a : ι → ℕ) :
    PureGap.IsWeierstrassTuple hF Q a ↔
      ∃ z ∈ riemannRochSpace (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))),
        ∀ j : ι, 1 ≤ a j →
          z ∉ riemannRochSpace
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
              AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) := by
  let D := PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))
  rw [PureGap.isWeierstrassTuple_iff]
  change (∃ z : Fˣ, Divisor.poles hF z = D) ↔
    ∃ z ∈ riemannRochSpace D, ∀ j : ι, 1 ≤ a j →
      z ∉ riemannRochSpace (D - WeilDivisor.ofPoint (Q j))
  constructor
  · rintro ⟨u, hu⟩
    have huD : (u : F) ∈ riemannRochSpace D := by
      rw [mem_riemannRochSpace_iff]
      intro P
      rw [← hu, Divisor.coeff_poles, P.valuation_eq_exp_neg_ord u.ne_zero]
      exact WithZero.exp_le_exp.mpr (le_max_left _ _)
    refine ⟨(u : F), huD, fun j hj hsub ↦ ?_⟩
    have hval := (mem_riemannRochSpace_iff_neg_le_ord u.ne_zero).mp hsub (Q j)
    have hcoeff : (Divisor.poles hF u).coeff (Q j) = D.coeff (Q j) := by rw [hu]
    rw [Divisor.coeff_poles, PureGap.coeff_multiPointDivisor_apply hQ] at hcoeff
    have hord : (Q j).ord (u : F) = -(a j : ℤ) := by omega
    rw [WeilDivisor.coeff_sub, PureGap.coeff_multiPointDivisor_apply hQ,
      WeilDivisor.coeff_ofPoint_self] at hval
    omega
  · rintro ⟨z, hzD, hznot⟩
    by_cases hpos : ∃ j : ι, 1 ≤ a j
    · obtain ⟨j₀, hj₀⟩ := hpos
      have hz0 : z ≠ 0 := fun h0 ↦ hznot j₀ hj₀ (h0 ▸ Submodule.zero_mem _)
      refine ⟨Units.mk0 z hz0, WeilDivisor.ext fun P ↦ ?_⟩
      rw [Divisor.coeff_poles]
      simp only [Units.val_mk0]
      by_cases hP : ∃ j : ι, Q j = P
      · obtain ⟨j, rfl⟩ := hP
        by_cases haj : 1 ≤ a j
        · have hord := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hzD (hznot j haj)
          rw [hord, PureGap.coeff_multiPointDivisor_apply hQ, neg_neg]
          exact max_eq_left (Nat.cast_nonneg _)
        · have haj0 : a j = 0 := by omega
          have hle := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hzD (Q j)
          rw [PureGap.coeff_multiPointDivisor_apply hQ, haj0, Nat.cast_zero, neg_zero] at hle
          rw [PureGap.coeff_multiPointDivisor_apply hQ, haj0, Nat.cast_zero]
          exact max_eq_right (by omega)
      · push Not at hP
        have hD0 : D.coeff P = 0 :=
          PureGap.coeff_multiPointDivisor_of_forall_ne _ fun j ↦ (hP j).symm
        have hle := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hzD P
        rw [hD0, neg_zero] at hle
        rw [hD0]
        exact max_eq_right (by omega)
    · push Not at hpos
      have ha0 : a = 0 := funext fun j ↦ by
        have hj := hpos j
        change a j = 0
        omega
      subst ha0
      rw [← PureGap.isWeierstrassTuple_iff]
      exact PureGap.isWeierstrassTuple_zero hF Q

/-- **Unconditional backward Homma–Kim implication** over ANY field `k`: if
`Ω_F(D_Q(a) - Q_j) ≠ Ω_F(D_Q(a))` for some rational place `Q_j` of an injective family `Q`,
then `a` is a multi-point Weierstrass gap at `Q`. -/
theorem isMultiPointGap_of_exists_weilDifferential_jump
    (hF : IsFunctionField k F) {Q : ι → Place k F} (hQ : Function.Injective Q)
    (hQdeg : ∀ j, (Q j).degree = 1) {a : ι → ℕ}
    (h : ∃ j : ι,
      weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
        AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) ≠
      weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)))) :
    PureGap.IsMultiPointGap hF Q a := by
  obtain ⟨j, hj⟩ := h
  refine PureGap.isMultiPointGap_of_exists_dim_eq hQ ⟨j, ?_⟩
  exact (dim_eq_dim_sub_ofPoint_iff_weilDifferentialFiltration_ne hF _ (hQdeg j)).mpr hj

private theorem isWeierstrassTuple_of_forall_weilDifferentialFiltration_eq
    (hF : IsFunctionField k F) {Q : ι → Place k F} (hQ : Function.Injective Q)
    (hQdeg : ∀ j, (Q j).degree = 1) (a : ι → ℕ)
    (havoid : Infinite k ∨ Fintype.card ι ≤ 2 ∨ Fintype.card ι ≤ Nat.card k)
    (heq : ∀ j : ι,
      weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
        WeilDivisor.ofPoint (Q j)) =
      weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)))) :
    PureGap.IsWeierstrassTuple hF Q a := by
  classical
  let D := PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))
  let s : Finset ι := Finset.univ.filter fun j ↦ 1 ≤ a j
  let H : ι → Submodule k ↥(riemannRochSpace D) := fun j ↦
    (riemannRochSpace (D - WeilDivisor.ofPoint (Q j))).submoduleOf (riemannRochSpace D)
  have hH : ∀ j ∈ s, H j < ⊤ := fun j _ ↦ by
    have hdim_ne : Divisor.dim D ≠ Divisor.dim (D - WeilDivisor.ofPoint (Q j)) := fun hdim ↦
      ((dim_eq_dim_sub_ofPoint_iff_weilDifferentialFiltration_ne hF D (hQdeg j)).mp hdim) (heq j)
    have hle : riemannRochSpace (D - WeilDivisor.ofPoint (Q j)) ≤ riemannRochSpace D :=
      riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg (Q j)))
    have hfin : FiniteDimensional k (riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
    refine lt_top_iff_ne_top.mpr fun htop ↦ hdim_ne ?_
    have hsp : riemannRochSpace D = riemannRochSpace (D - WeilDivisor.ofPoint (Q j)) :=
      le_antisymm (by
        intro z hz
        have hmem : (⟨z, hz⟩ : ↥(riemannRochSpace D)) ∈ H j := htop.symm ▸ Submodule.mem_top
        exact hmem) hle
    rw [Divisor.dim_def, Divisor.dim_def, hsp]
  have hs_avoid : Infinite k ∨ s.card ≤ 2 ∨ s.card ≤ Nat.card k := by
    rcases havoid with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl ((Finset.card_filter_le _ _).trans h2))
    · exact Or.inr (Or.inr ((Finset.card_filter_le _ _).trans h3))
  obtain ⟨⟨z, hzD⟩, hznot⟩ := exists_notMem_finset_submodule s H hH hs_avoid
  refine (isWeierstrassTuple_iff_exists_notMem_riemannRochSpace_sub_ofPoint hF hQ a).mpr
    ⟨z, hzD, fun j hj hmem ↦ ?_⟩
  exact hznot j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hmem

/-- **Homma–Kim Weil-differential jump equivalence** over an infinite field `k`: for an
injective family of rational places `Q : ι → Place k F`, `a : ι → ℕ` is a multi-point
Weierstrass gap if and only if `Ω_F(D_Q(a) - Q_j) ≠ Ω_F(D_Q(a))` for some `j : ι`. -/
theorem isMultiPointGap_iff_weilDifferential_jump [Infinite k] (hF : IsFunctionField k F)
    {Q : ι → Place k F} (hQ : Function.Injective Q) (hQdeg : ∀ j, (Q j).degree = 1)
    (a : ι → ℕ) :
    PureGap.IsMultiPointGap hF Q a ↔
      ∃ j : ι,
        TauCeti.weilDifferentialFiltration
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
              AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) ≠
          TauCeti.weilDifferentialFiltration
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))) := by
  refine ⟨fun hgap ↦ ?_, isMultiPointGap_of_exists_weilDifferential_jump hF hQ hQdeg⟩
  rw [PureGap.isMultiPointGap_iff] at hgap
  by_contra hnone
  push Not at hnone
  exact hgap (isWeierstrassTuple_of_forall_weilDifferentialFiltration_eq hF hQ hQdeg a
    (Or.inl inferInstance) hnone)

/-- **Two-point Homma–Kim jump equivalence over an arbitrary field `k`** (including finite fields
such as `𝔽₂`): when `Fintype.card ι ≤ 2`, `a` is a multi-point gap if and only if some
`Ω_F(D_Q(a) - Q_j) ≠ Ω_F(D_Q(a))`. -/
theorem isMultiPointGap_iff_weilDifferential_jump_of_card_le_two (hF : IsFunctionField k F)
    {Q : ι → Place k F} (hQ : Function.Injective Q) (hQdeg : ∀ j, (Q j).degree = 1)
    (hcard : Fintype.card ι ≤ 2) (a : ι → ℕ) :
    PureGap.IsMultiPointGap hF Q a ↔
      ∃ j : ι,
        TauCeti.weilDifferentialFiltration
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
              AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) ≠
          TauCeti.weilDifferentialFiltration
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))) := by
  refine ⟨fun hgap ↦ ?_, isMultiPointGap_of_exists_weilDifferential_jump hF hQ hQdeg⟩
  rw [PureGap.isMultiPointGap_iff] at hgap
  by_contra hnone
  push Not at hnone
  exact hgap (isWeierstrassTuple_of_forall_weilDifferentialFiltration_eq hF hQ hQdeg a
    (Or.inr (Or.inl hcard)) hnone)

/-- **Finite-field Homma–Kim jump equivalence** when `|ι| ≤ |k|`: over a finite field `k`,
if at most `|k|` rational places are considered, `a` is a multi-point gap if and only if
some `Ω_F(D_Q(a) - Q_j) ≠ Ω_F(D_Q(a))`. -/
theorem isMultiPointGap_iff_weilDifferential_jump_of_card_le_card [Fintype k]
    (hF : IsFunctionField k F) {Q : ι → Place k F} (hQ : Function.Injective Q)
    (hQdeg : ∀ j, (Q j).degree = 1) (hcard : Fintype.card ι ≤ Fintype.card k) (a : ι → ℕ) :
    PureGap.IsMultiPointGap hF Q a ↔
      ∃ j : ι,
        TauCeti.weilDifferentialFiltration
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
              AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) ≠
          TauCeti.weilDifferentialFiltration
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))) := by
  refine ⟨fun hgap ↦ ?_, isMultiPointGap_of_exists_weilDifferential_jump hF hQ hQdeg⟩
  rw [PureGap.isMultiPointGap_iff] at hgap
  by_contra hnone
  push Not at hnone
  rw [← Nat.card_eq_fintype_card (α := k)] at hcard
  exact hgap (isWeierstrassTuple_of_forall_weilDifferentialFiltration_eq hF hQ hQdeg a
    (Or.inr (Or.inr hcard)) hnone)

end HommaKimJump

/-! ### Pure gaps, canonical divisor criterion, box drop, and Goppa distance improvement -/

section PureGapAndCanonical

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- **Weil-differential jump characterization of pure gaps** over ANY field `k` and ANY finite
index type `ι`: for rational places `Q : ι → Place k F`, `a` is a pure gap if and only if
`Ω_F(D_Q(a) - Q_j) ≠ Ω_F(D_Q(a))` for every `j : ι`. -/
theorem isPureGap_iff_forall_weilDifferentialFiltration_ne (hF : IsFunctionField k F)
    {Q : ι → Place k F} (hQdeg : ∀ j, (Q j).degree = 1) (a : ι → ℕ) :
    PureGap.IsPureGap Q a ↔
      ∀ j : ι,
        weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
          AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) ≠
        weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))) := by
  rw [PureGap.isPureGap_iff]
  exact forall_congr' fun j ↦
    dim_eq_dim_sub_ofPoint_iff_weilDifferentialFiltration_ne hF _ (hQdeg j)

/-- **Filtration dimension-jump characterization of pure gaps**: for rational places `Q`, `a` is
a pure gap if and only if `dim_k Ω_F(D_Q(a) - Q_j) = dim_k Ω_F(D_Q(a)) + 1` for every `j`. -/
theorem isPureGap_iff_forall_finrank_weilDifferentialFiltration_succ (hF : IsFunctionField k F)
    {Q : ι → Place k F} (hQdeg : ∀ j, (Q j).degree = 1) (a : ι → ℕ) :
    PureGap.IsPureGap Q a ↔
      ∀ j : ι,
        Module.finrank k ↥(weilDifferentialFiltration
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
              AlgebraicGeometry.WeilDivisor.ofPoint (Q j))) =
          Module.finrank k
              ↥(weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)))) +
                1 := by
  rw [PureGap.isPureGap_iff]
  refine forall_congr' fun j ↦ ?_
  have hex := (Q j).isIntegrallyClosedIn_of_degree_eq_one (hQdeg j)
  simpa [hQdeg j] using
    dim_eq_dim_sub_ofPoint_iff_finrank_weilDifferentialFiltration_eq_add_degree hF hex
      (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))) (Q j)

/-- **Weil-differential order characterization of pure gaps**: for an injective family of
rational places `Q`, `a` is a pure gap if and only if for every `j : ι` there exists a nonzero
Weil differential `η` bounded by `D_Q(a) - Q_j` with order `a j - 1` at `Q_j`. -/
theorem isPureGap_iff_forall_exists_weilDifferentialOrder_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {Q : ι → Place k F} (hQ : Function.Injective Q)
    (hQdeg : ∀ j, (Q j).degree = 1) (a : ι → ℕ) :
    PureGap.IsPureGap Q a ↔
      ∀ j : ι, ∃ (η : Module.Dual k ↥(repartitionSpace k F))
        (hmem : η ∈ weilDifferentialSpace k F) (hη : η ≠ 0),
        PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
            AlgebraicGeometry.WeilDivisor.ofPoint (Q j) ≤
            weilDifferentialDivisor hF hex hmem hη ∧
          weilDifferentialOrder hF hex hmem hη (Q j) = (a j : ℤ) - 1 := by
  rw [isPureGap_iff_forall_weilDifferentialFiltration_ne hF hQdeg]
  refine forall_congr' fun j ↦ ?_
  rw [weilDifferentialFiltration_ne_iff_exists_weilDifferentialOrder_eq hF hex _ (Q j),
    PureGap.coeff_multiPointDivisor_apply hQ]

/-- **Canonical-divisor characterization of pure gaps**: for any divisor `W` in the canonical
class `TauCeti.canonicalClass hF hex`, a tuple `a : ι → ℕ` is a pure gap at an injective family
of rational places `Q` if and only if for every `j : ι` there exists a nonzero function
`f ∈ L(W - (D_Q(a) - Q_j))` with `ord_{Q_j}(f) = a_j - 1 - W(Q_j)`. -/
theorem isPureGap_canonicalDivisor_criterion (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {Q : ι → Place k F} (hQ : Function.Injective Q)
    (hQdeg : ∀ j, (Q j).degree = 1) {W : Divisor k F}
    (hW : (Place.orderSystem hF).divisorClass W = canonicalClass hF hex) (a : ι → ℕ) :
    PureGap.IsPureGap Q a ↔
      ∀ j : ι, ∃ f ∈ riemannRochSpace
          (W - (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
            AlgebraicGeometry.WeilDivisor.ofPoint (Q j))),
        f ≠ 0 ∧ (Q j).ord f = (a j : ℤ) - 1 - W.coeff (Q j) := by
  obtain ⟨ω, hωmem, hω0, hgreat⟩ :=
    exists_isGreatest_of_divisorClass_eq_canonicalClass hF hex hW
  let D := PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))
  change PureGap.IsPureGap Q a ↔
    ∀ j : ι, ∃ f ∈ riemannRochSpace (W - (D - WeilDivisor.ofPoint (Q j))),
      f ≠ 0 ∧ (Q j).ord f = (a j : ℤ) - 1 - W.coeff (Q j)
  rw [isPureGap_iff_forall_weilDifferentialFiltration_ne hF hQdeg]
  refine forall_congr' fun j ↦ ?_
  constructor
  · intro hne
    have hle := weilDifferentialFiltration_le_sub_ofPoint D (Q j)
    have hnot : ¬ weilDifferentialFiltration (D - WeilDivisor.ofPoint (Q j)) ≤
        weilDifferentialFiltration D := fun h ↦ hne (le_antisymm h hle)
    obtain ⟨η, hηsub, hηnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hηmem := weilDifferentialFiltration_le_weilDifferentialSpace _ hηsub
    obtain ⟨f, hf⟩ := exists_repartitionDualMul_eq hF hex hωmem hω0 hηmem
    have hf0 : f ≠ 0 := by
      rintro rfl
      refine hηnot ?_
      rw [← hf, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    have hfsub : f ∈ riemannRochSpace (W - (D - WeilDivisor.ofPoint (Q j))) :=
      (repartitionDualMul_mem_weilDifferentialFiltration_iff_mem_riemannRochSpace
        hF hgreat _ f).mp (hf ▸ hηsub)
    have hfnot : f ∉ riemannRochSpace (W - D) := fun hmem ↦ hηnot <| hf ▸
      (repartitionDualMul_mem_weilDifferentialFiltration_iff_mem_riemannRochSpace
        hF hgreat D f).mpr hmem
    have hdiv_eq : W - D = (W - (D - WeilDivisor.ofPoint (Q j))) - WeilDivisor.ofPoint (Q j) := by
      abel
    rw [hdiv_eq] at hfnot
    have hord := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfsub hfnot
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
      PureGap.coeff_multiPointDivisor_apply hQ, WeilDivisor.coeff_ofPoint_self] at hord
    exact ⟨f, hfsub, hf0, by omega⟩
  · rintro ⟨f, hfsub, _, hord⟩
    intro heq
    have hηsub : repartitionDualMul hF f ω ∈
        weilDifferentialFiltration (D - WeilDivisor.ofPoint (Q j)) :=
      (repartitionDualMul_mem_weilDifferentialFiltration_iff_mem_riemannRochSpace
        hF hgreat _ f).mpr hfsub
    rw [heq, repartitionDualMul_mem_weilDifferentialFiltration_iff_mem_riemannRochSpace
      hF hgreat D f, mem_riemannRochSpace_iff] at hηsub
    have hval := (mem_riemannRochSpace_iff_neg_le_ord ‹f ≠ 0›).mp
      (mem_riemannRochSpace_iff.mpr hηsub) (Q j)
    rw [WeilDivisor.coeff_sub, PureGap.coeff_multiPointDivisor_apply hQ] at hval
    omega

/-- **Consecutive pure-gap box filtration drop**: when every tuple `c` in `[a, b]` is a pure
gap at an injective family of rational places `Q`, the Weil differential filtration drops in
dimension across `[D_Q(a - 1), D_Q(b)]` by exactly `|ι| + ∑ i, (b i - a i)`. -/
theorem finrank_weilDifferentialFiltration_box_sub_eq (hF : IsFunctionField k F)
    {Q : ι → Place k F} (hQ : Function.Injective Q) (hQdeg : ∀ i, (Q i).degree = 1)
    {a b : ι → ℕ} (hab : ∀ i, a i ≤ b i)
    (hbox : ∀ c : ι → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → PureGap.IsPureGap Q c) :
    Module.finrank k ↥(weilDifferentialFiltration
        (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1))) -
      Module.finrank k ↥(weilDifferentialFiltration
        (PureGap.multiPointDivisor Q (fun i ↦ (b i : ℤ)))) =
      Fintype.card ι + ∑ i : ι, (b i - a i) := by
  by_cases hι : IsEmpty ι
  · have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero
    have hsum : ∑ i : ι, (b i - a i) = 0 := by simp
    have hdivA : PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1) = 0 := by
      simp [PureGap.multiPointDivisor_def]
    have hdivB : PureGap.multiPointDivisor Q (fun i ↦ (b i : ℤ)) = 0 := by
      simp [PureGap.multiPointDivisor_def]
    rw [hdivA, hdivB, hcard, hsum]
    simp
  · rw [not_isEmpty_iff] at hι
    obtain ⟨i₀⟩ := hι
    have hex := (Q i₀).isIntegrallyClosedIn_of_degree_eq_one (hQdeg i₀)
    let A := PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1)
    let B := PureGap.multiPointDivisor Q (fun i ↦ (b i : ℤ))
    have hsp := PureGap.riemannRochSpace_eq_of_forall_Icc_isPureGap hF hQ hab hbox
    have hdim : Divisor.dim B = Divisor.dim A := by rw [Divisor.dim_def, Divisor.dim_def, hsp]
    have hA := finrank_weilDifferentialFiltration hF hex A
    have hB := finrank_weilDifferentialFiltration hF hex B
    rw [Divisor.indexOfSpecialty_def] at hA hB
    have hdegB : Divisor.degree B = ∑ i : ι, (b i : ℤ) :=
      PureGap.degree_multiPointDivisor_of_degree_eq_one hQdeg _
    have hdegA : Divisor.degree A = ∑ i : ι, ((a i : ℤ) - 1) :=
      PureGap.degree_multiPointDivisor_of_degree_eq_one hQdeg _
    have hdiff : Divisor.degree B - Divisor.degree A =
        (Fintype.card ι : ℤ) + ∑ i : ι, ((b i : ℤ) - a i) := by
      rw [hdegB, hdegA, ← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ (Finset.univ : Finset ι),
          (b i : ℤ) - ((a i : ℤ) - 1) = 1 + ((b i : ℤ) - a i) := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcast_sum : (∑ i : ι, ((b i : ℤ) - a i)) = ↑(∑ i : ι, (b i - a i)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := hab i
      omega
    rw [hcast_sum] at hdiff
    have := finiteDimensional_weilDifferentialFiltration hF A
    have := finiteDimensional_weilDifferentialFiltration hF B
    have hle : Module.finrank k ↥(weilDifferentialFiltration B) ≤
        Module.finrank k ↥(weilDifferentialFiltration A) :=
      Submodule.finrank_mono (weilDifferentialFiltration_multiPointDivisor_antitone Q
        fun i ↦ by have := hab i; omega)
    have hsubZ : (Module.finrank k ↥(weilDifferentialFiltration A) : ℤ) -
        Module.finrank k ↥(weilDifferentialFiltration B) =
        (Fintype.card ι : ℤ) + ↑(∑ i : ι, (b i - a i)) := by
      linarith
    change Module.finrank k ↥(weilDifferentialFiltration A) -
      Module.finrank k ↥(weilDifferentialFiltration B) =
      Fintype.card ι + ∑ i : ι, (b i - a i)
    omega

/-- Additive form of the consecutive pure-gap box filtration dimension drop:
`dim_k Ω_F(D_Q(a - 1)) = dim_k Ω_F(D_Q(b)) + |ι| + ∑ i, (b i - a i)`. -/
theorem finrank_weilDifferentialFiltration_box_eq_add (hF : IsFunctionField k F)
    {Q : ι → Place k F} (hQ : Function.Injective Q) (hQdeg : ∀ i, (Q i).degree = 1)
    {a b : ι → ℕ} (hab : ∀ i, a i ≤ b i)
    (hbox : ∀ c : ι → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → PureGap.IsPureGap Q c) :
    Module.finrank k ↥(weilDifferentialFiltration
        (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1))) =
      Module.finrank k ↥(weilDifferentialFiltration
          (PureGap.multiPointDivisor Q (fun i ↦ (b i : ℤ)))) +
        Fintype.card ι + ∑ i : ι, (b i - a i) := by
  have hsub := finrank_weilDifferentialFiltration_box_sub_eq hF hQ hQdeg hab hbox
  have := finiteDimensional_weilDifferentialFiltration hF
    (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1))
  have := finiteDimensional_weilDifferentialFiltration hF
    (PureGap.multiPointDivisor Q (fun i ↦ (b i : ℤ)))
  have hle : Module.finrank k
      ↥(weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (b i : ℤ)))) ≤
      Module.finrank k
        ↥(weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1))) :=
    Submodule.finrank_mono (weilDifferentialFiltration_multiPointDivisor_antitone Q
      fun i ↦ by have := hab i; omega)
  omega

/-- Over a nonempty rational box `[a, b]` of pure gaps, the Weil differential filtration strictly
drops: `Ω_F(D_Q(b)) ≠ Ω_F(D_Q(a - 1))`. -/
theorem weilDifferentialFiltration_box_ne [Nonempty ι] (hF : IsFunctionField k F)
    {Q : ι → Place k F} (hQ : Function.Injective Q) (hQdeg : ∀ i, (Q i).degree = 1)
    {a b : ι → ℕ} (hab : ∀ i, a i ≤ b i)
    (hbox : ∀ c : ι → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → PureGap.IsPureGap Q c) :
    weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (b i : ℤ))) ≠
      weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1)) := by
  intro h
  have heq := finrank_weilDifferentialFiltration_box_eq_add hF hQ hQdeg hab hbox
  rw [h] at heq
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  omega

end PureGapAndCanonical

section GoppaDistanceImprovement

variable {k F ι κ : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι] [Fintype κ]

/-- **Carvalho–Torres distance improvement driven by Weil-differential pure-gap jumps**:
if every tuple `c` in `[a, b]` exhibits a jump `Ω_F(D_Q(c) - Q_j) ≠ Ω_F(D_Q(c))` at all
places `Q_j`, then for `G = ∑ i, (a_i + b_i - 1) Q_i` with `C_Ω(P, G) ≠ ⊥`,
`d(C_Ω(P, G)) ≥ deg G - (2g - 2) + |κ| + ∑ i, (b_i - a_i) > deg G - (2g - 2)`. -/
theorem pureGap_goppaDistance_improvement [DecidableEq k] [Nonempty κ]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hPdeg : ∀ p, (P p).degree = 1)
    {Q : κ → Place k F} (hQinj : Function.Injective Q) (hQdeg : ∀ i, (Q i).degree = 1)
    (hdisj : ∀ p i, P p ≠ Q i) {a b : κ → ℕ} (hab : ∀ i, a i ≤ b i)
    (hboxΩ : ∀ c : κ → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) →
      ∀ j : κ,
        weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (c i : ℤ)) -
          AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) ≠
        weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (c i : ℤ))))
    (hne : Divisor.goppaDiffCode P
        (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) ≠ ⊥) :
    Divisor.degree (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) -
          (2 * (genus k F : ℤ) - 2) + Fintype.card κ + ∑ i : κ, ((b i : ℤ) - a i) ≤
        (Set.hammingMinDist
          (Divisor.goppaDiffCode P
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) :
            Set (ι → k)) : ℤ) ∧
      Divisor.degree (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) -
          (2 * (genus k F : ℤ) - 2) <
        (Set.hammingMinDist
          (Divisor.goppaDiffCode P
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) :
            Set (ι → k)) : ℤ) := by
  have hbox : ∀ c : κ → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → PureGap.IsPureGap Q c :=
    fun c hc ↦ (isPureGap_iff_forall_weilDifferentialFiltration_ne hF hQdeg c).mpr (hboxΩ c hc)
  have hbound := PureGap.degree_sub_two_mul_genus_sub_two_add_le_hammingMinDist_goppaDiffCode
    hF hex hPinj hPdeg hQinj hQdeg hdisj hab hbox hne
  have hcard_pos : (1 : ℤ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
  have hsum_nonneg : (0 : ℤ) ≤ ∑ i : κ, ((b i : ℤ) - a i) :=
    Finset.sum_nonneg fun i _ ↦ by have := hab i; omega
  exact ⟨hbound, by linarith⟩

/-- **Nonspecial-range Carvalho–Torres distance improvement driven by Weil-differential jumps**:
when `κ` is nonempty and `2g - 2 < deg G < |ι|`, `C_Ω(P, G) ≠ ⊥` holds automatically and
`d(C_Ω(P, G)) ≥ deg G - (2g - 2) + |κ| + ∑ i, (b_i - a_i) > deg G - (2g - 2)`. -/
theorem pureGap_goppaDistance_improvement_of_lt [DecidableEq k] [Nonempty κ]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hPdeg : ∀ p, (P p).degree = 1)
    {Q : κ → Place k F} (hQinj : Function.Injective Q) (hQdeg : ∀ i, (Q i).degree = 1)
    (hdisj : ∀ p i, P p ≠ Q i) {a b : κ → ℕ} (hab : ∀ i, a i ≤ b i)
    (hboxΩ : ∀ c : κ → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) →
      ∀ j : κ,
        weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (c i : ℤ)) -
          AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) ≠
        weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (c i : ℤ))))
    (hlow : 2 * (genus k F : ℤ) - 2 <
      Divisor.degree (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)))
    (hhigh : Divisor.degree (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) <
      Fintype.card ι) :
    Divisor.degree (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) -
          (2 * (genus k F : ℤ) - 2) + Fintype.card κ + ∑ i : κ, ((b i : ℤ) - a i) ≤
        (Set.hammingMinDist
          (Divisor.goppaDiffCode P
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) :
            Set (ι → k)) : ℤ) ∧
      Divisor.degree (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) -
          (2 * (genus k F : ℤ) - 2) <
        (Set.hammingMinDist
          (Divisor.goppaDiffCode P
            (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) :
            Set (ι → k)) : ℤ) := by
  have hbox : ∀ c : κ → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → PureGap.IsPureGap Q c :=
    fun c hc ↦ (isPureGap_iff_forall_weilDifferentialFiltration_ne hF hQdeg c).mpr (hboxΩ c hc)
  have hne := PureGap.goppaDiffCode_ne_bot_of_isPureGap hF hex hPinj hPdeg hQinj
    (hbox a fun i ↦ ⟨le_rfl, hab i⟩) (PureGap.coeff_multiPointDivisor_eq_zero_of_ne hdisj _)
    hlow hhigh
  exact pureGap_goppaDistance_improvement hF hex hPinj hPdeg hQinj hQdeg hdisj hab hboxΩ hne

end GoppaDistanceImprovement

/-! ### Genus-zero gaplessness and concrete rational / elliptic witnesses -/

section GenusZeroAndWitnesses

section GenusZero

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- On an algebraic function field of genus zero with exact constant field, no tuple on a
nonempty injective family of places is a pure gap. -/
theorem not_isPureGap_of_genus_eq_zero [Nonempty ι] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0) {Q : ι → Place k F}
    (hQ : Function.Injective Q) (a : ι → ℕ) :
    ¬ PureGap.IsPureGap Q a := by
  intro ha
  have hpos := PureGap.one_le_genus_of_isPureGap hF hex hQ ha
  omega

/-- On an algebraic function field of genus zero admitting a divisor of degree one (hence
rational by `TauCeti.exists_place_degree_eq_one_of_genus_eq_zero_of_divisor_degree_eq_one`),
no tuple on a nonempty injective family of places is a pure gap. -/
theorem not_isPureGap_of_genus_eq_zero_of_divisor_degree_eq_one [Nonempty ι]
    (hF : IsFunctionField k F) (hg : genus k F = 0)
    (hdeg : ∃ D : Divisor k F, Divisor.degree D = 1) {Q : ι → Place k F}
    (hQ : Function.Injective Q) (a : ι → ℕ) :
    ¬ PureGap.IsPureGap Q a := by
  obtain ⟨P, hP⟩ :=
    exists_place_degree_eq_one_of_genus_eq_zero_of_divisor_degree_eq_one hF hg hdeg
  exact not_isPureGap_of_genus_eq_zero hF (P.isIntegrallyClosedIn_of_degree_eq_one hP) hg hQ a

/-- In genus zero over an exact constant field, every effective multi-point divisor `D_Q(a)` and
every single-point decrement `D_Q(a) - Q_j` (at a rational place `Q_j`) annihilates all Weil
differentials: `Ω_F(D_Q(a) - Q_j) = Ω_F(D_Q(a)) = ⊥`. -/
theorem weilDifferentialFiltration_multiPointDivisor_sub_ofPoint_eq_bot_of_genus_eq_zero
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    (Q : ι → Place k F) (a : ι → ℕ) {j : ι} (hQj : (Q j).degree = 1) :
    weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
        AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) = ⊥ ∧
      weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))) = ⊥ := by
  have hD_nonneg : 0 ≤ PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) :=
    PureGap.multiPointDivisor_nonneg fun i ↦ Nat.cast_nonneg _
  have hD_deg : 0 ≤ Divisor.degree (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))) :=
    Divisor.degree_nonneg hD_nonneg
  have hsub_deg :
      2 * (genus k F : ℤ) - 1 ≤
        Divisor.degree (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
          WeilDivisor.ofPoint (Q j)) := by
    rw [Divisor.degree_sub, Divisor.degree_ofPoint, hQj, hg]
    omega
  have hbot_sub :
      weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
        WeilDivisor.ofPoint (Q j)) = ⊥ :=
    (weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex _).mpr
      (Divisor.indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree hF hex hsub_deg)
  have hbot :
      weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))) = ⊥ :=
    le_bot_iff.mp (hbot_sub ▸ weilDifferentialFiltration_le_sub_ofPoint _ (Q j))
  exact ⟨hbot_sub, hbot⟩

/-- **Genus-zero Weierstrass semigroup saturation** over an infinite field `k`: when
`genus k F = 0`, every tuple `a : ι → ℕ` at any finite injective family of rational places
`Q : ι → Place k F` belongs to the multi-point Weierstrass semigroup. -/
theorem isWeierstrassTuple_of_genus_eq_zero [Infinite k] (hF : IsFunctionField k F)
    (hg : genus k F = 0) {Q : ι → Place k F} (hQ : Function.Injective Q)
    (hQdeg : ∀ j, (Q j).degree = 1) (a : ι → ℕ) :
    PureGap.IsWeierstrassTuple hF Q a := by
  by_cases hι : IsEmpty ι
  · have ha0 : a = 0 := funext fun j ↦ (IsEmpty.false j).elim
    subst ha0
    exact PureGap.isWeierstrassTuple_zero hF Q
  · rw [not_isEmpty_iff] at hι
    obtain ⟨j₀⟩ := hι
    have hex := (Q j₀).isIntegrallyClosedIn_of_degree_eq_one (hQdeg j₀)
    by_contra hnot
    have hgap : PureGap.IsMultiPointGap hF Q a := (PureGap.isMultiPointGap_iff hF Q a).mpr hnot
    obtain ⟨j, hj⟩ := (isMultiPointGap_iff_weilDifferential_jump hF hQ hQdeg a).mp hgap
    obtain ⟨h1, h2⟩ :=
      weilDifferentialFiltration_multiPointDivisor_sub_ofPoint_eq_bot_of_genus_eq_zero
        hF hex hg Q a (hQdeg j)
    exact hj (h1.trans h2.symm)

/-- **Two-point genus-zero Weierstrass semigroup saturation** over an arbitrary field `k`:
when `genus k F = 0` and `Fintype.card ι ≤ 2`, every tuple `a : ι → ℕ` at an injective family
of rational places belongs to the multi-point Weierstrass semigroup. -/
theorem isWeierstrassTuple_of_genus_eq_zero_of_card_le_two (hF : IsFunctionField k F)
    (hg : genus k F = 0) {Q : ι → Place k F} (hQ : Function.Injective Q)
    (hQdeg : ∀ j, (Q j).degree = 1) (hcard : Fintype.card ι ≤ 2) (a : ι → ℕ) :
    PureGap.IsWeierstrassTuple hF Q a := by
  by_cases hι : IsEmpty ι
  · have ha0 : a = 0 := funext fun j ↦ (IsEmpty.false j).elim
    subst ha0
    exact PureGap.isWeierstrassTuple_zero hF Q
  · rw [not_isEmpty_iff] at hι
    obtain ⟨j₀⟩ := hι
    have hex := (Q j₀).isIntegrallyClosedIn_of_degree_eq_one (hQdeg j₀)
    by_contra hnot
    have hgap : PureGap.IsMultiPointGap hF Q a := (PureGap.isMultiPointGap_iff hF Q a).mpr hnot
    obtain ⟨j, hj⟩ :=
      (isMultiPointGap_iff_weilDifferential_jump_of_card_le_two hF hQ hQdeg hcard a).mp hgap
    obtain ⟨h1, h2⟩ :=
      weilDifferentialFiltration_multiPointDivisor_sub_ofPoint_eq_bot_of_genus_eq_zero
        hF hex hg Q a (hQdeg j)
    exact hj (h1.trans h2.symm)

end GenusZero

section ConcreteWitnesses

-- Resolve `RatFunc.instAlgebraOfPolynomial` vs. `DivisionRing.toRatAlgebra` diamond on `RatFunc ℚ`.
attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

/-- **Concrete `[Nontrivial]` rational function-field witness** on `RatFunc ℚ`: at the pair of
rational places `(P_X, P_∞)` and tuple `(1, 1)`, the genus vanishes, `(1, 1)` is not a pure
gap, `(1, 1)` lies in the two-point Weierstrass semigroup (so `¬ IsMultiPointGap`), the Weil
differential filtrations `Ω(D - Q_j)` and `Ω(D)` both collapse to `⊥`, and the canonical
differential `dx = ratFuncWeilDifferential ℚ` has divisor `-2 • P_∞`. -/
theorem rationalFunctionField_noPureGap_witness :
    let Q : Fin 2 → Place ℚ (RatFunc ℚ) :=
      ![Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (0 : ℚ)), Place.infty ℚ]
    let a : Fin 2 → ℕ := ![1, 1]
    Nontrivial (RatFunc ℚ) ∧
      genus ℚ (RatFunc ℚ) = 0 ∧
      Function.Injective Q ∧
      ¬ PureGap.IsPureGap Q a ∧
      PureGap.IsWeierstrassTuple (IsFunctionField.ratFunc ℚ) Q a ∧
      (∀ j : Fin 2,
        weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
          AlgebraicGeometry.WeilDivisor.ofPoint (Q j)) = ⊥ ∧
        weilDifferentialFiltration (PureGap.multiPointDivisor Q (fun i ↦ (a i : ℤ))) = ⊥) ∧
      weilDifferentialDivisor (IsFunctionField.ratFunc ℚ) isIntegrallyClosedIn_ratFunc
        (ratFuncWeilDifferential_mem ℚ) (ratFuncWeilDifferential_ne_zero ℚ) =
        (-2 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty ℚ) := by
  let Q : Fin 2 → Place ℚ (RatFunc ℚ) :=
    ![Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (0 : ℚ)), Place.infty ℚ]
  let a : Fin 2 → ℕ := ![1, 1]
  have hne : Q 0 ≠ Q 1 := Place.adicOfIrreducible_ne_infty _
  have hQinj : Function.Injective Q := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  have hQdeg : ∀ j : Fin 2, (Q j).degree = 1 := fun j ↦ by
    fin_cases j
    · exact Place.degree_adicOfIrreducible_X_sub_C (0 : ℚ)
    · exact Place.degree_infty ℚ
  refine ⟨inferInstance, genus_ratFunc ℚ, hQinj,
    not_isPureGap_of_genus_eq_zero (IsFunctionField.ratFunc ℚ) isIntegrallyClosedIn_ratFunc
      (genus_ratFunc ℚ) hQinj a,
    PureGap.isWeierstrassTuple_one_one_ratFunc ℚ, fun j ↦
      weilDifferentialFiltration_multiPointDivisor_sub_ofPoint_eq_bot_of_genus_eq_zero
        (IsFunctionField.ratFunc ℚ) isIntegrallyClosedIn_ratFunc (genus_ratFunc ℚ) Q a
        (hQdeg j),
    weilDifferentialDivisor_ratFuncWeilDifferential ℚ⟩

/-- **Contrasting positive witness on an elliptic Weierstrass curve**: for any elliptic curve
`W : WeierstrassCurve.Affine k`, `genus k W.FunctionField = 1`, `(1)` is a pure gap at the
place at infinity `Place.infinity W`, the space `Ω(0)` of regular Weil differentials is a
nontrivial `1`-dimensional `k`-vector space, `Ω(0) ≠ Ω(1 • P_∞)`, and `Ω(1 • P_∞) = ⊥`. -/
theorem ellipticWeierstrassCurve_pureGap_weilDifferential_witness {k : Type*} [Field k]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] :
    genus k W.FunctionField = 1 ∧
      PureGap.IsPureGap (fun _ : Fin 1 ↦ Place.infinity W) (fun _ ↦ 1) ∧
      Module.finrank k ↥(weilDifferentialFiltration (0 : Divisor k W.FunctionField)) = 1 ∧
      Nontrivial ↥(weilDifferentialFiltration (0 : Divisor k W.FunctionField)) ∧
      weilDifferentialFiltration (0 : Divisor k W.FunctionField) ≠
        weilDifferentialFiltration
          ((1 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (Place.infinity W)) ∧
      weilDifferentialFiltration
          ((1 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (Place.infinity W)) = ⊥ := by
  have hF := W.isFunctionField
  have hex := W.isIntegrallyClosedIn_functionField
  have hg := W.genus_functionField
  have hgap := PureGap.isPureGap_weierstrassCurveInfinity W
  have hfin0 :
      Module.finrank k ↥(weilDifferentialFiltration (0 : Divisor k W.FunctionField)) = 1 := by
    rw [finrank_weilDifferentialFiltration_zero hF hex, hg]
  have hnt : Nontrivial ↥(weilDifferentialFiltration (0 : Divisor k W.FunctionField)) :=
    Module.nontrivial_of_finrank_pos (R := k) (by positivity)
  have hbot1 :
      weilDifferentialFiltration
        ((1 : ℤ) • WeilDivisor.ofPoint (Place.infinity W)) = ⊥ := by
    refine (weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex _).mpr ?_
    refine Divisor.indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree hF hex ?_
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infinity, hg]
    norm_num
  have hne :
      weilDifferentialFiltration (0 : Divisor k W.FunctionField) ≠
        weilDifferentialFiltration
          ((1 : ℤ) • WeilDivisor.ofPoint (Place.infinity W)) := by
    intro h
    rw [h, hbot1, finrank_bot] at hfin0
    omega
  exact ⟨hg, hgap, hfin0, hnt, hne, hbot1⟩

/-- Concrete elliptic witness on `y² = x³ + 1` over `ℚ`: `Δ = -432 ≠ 0`, so the curve is
elliptic and satisfies all pure-gap and Weil-differential jump conclusions of
`ellipticWeierstrassCurve_pureGap_weilDifferential_witness`. -/
theorem ellipticCurveY2EqX3Add1_pureGap_weilDifferential_witness :
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, 1⟩
    W.IsElliptic ∧
      genus ℚ W.FunctionField = 1 ∧
      PureGap.IsPureGap (fun _ : Fin 1 ↦ Place.infinity W) (fun _ ↦ 1) ∧
      Module.finrank ℚ ↥(weilDifferentialFiltration (0 : Divisor ℚ W.FunctionField)) = 1 ∧
      Nontrivial ↥(weilDifferentialFiltration (0 : Divisor ℚ W.FunctionField)) ∧
      weilDifferentialFiltration (0 : Divisor ℚ W.FunctionField) ≠
        weilDifferentialFiltration
          ((1 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (Place.infinity W)) := by
  let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, 1⟩
  have hΔ : W.Δ = -432 := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hE : W.IsElliptic :=
    (WeierstrassCurve.isElliptic_iff W).mpr (isUnit_iff_ne_zero.mpr (by rw [hΔ]; norm_num))
  have hw := ellipticWeierstrassCurve_pureGap_weilDifferential_witness W
  exact ⟨hE, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩

end ConcreteWitnesses

end GenusZeroAndWitnesses

end FieldTheory.WeilGapFrobeniusInterop
