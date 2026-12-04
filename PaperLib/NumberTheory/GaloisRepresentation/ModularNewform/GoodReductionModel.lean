/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HolomorphyQuotientCharpoly
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.LaurentGaussValuation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Good-Reduction Curve Models and Gauss Basis Structure

This module packages two-chart good-reduction models of algebraic function fields over valued
algebraically closed fields and proves their Gauss basis and unramifiedness properties, under
standard Lean axioms:

1. **Two-chart good-reduction models (`GoodReductionAtlas`)**: a transcendental valuation subring
   `W_E ⊆ E` extending `V ⊆ K` with residue field `e_E : ResidueField W_E ≃+* E_bar`, a coordinate
   `x ∈ W_E` reducing to a transcendental `x_bar ∈ E_bar`, and finite free integral bases `b`
   (over `K[x]` and `κ[x_bar]`) and `c` (over `K[x⁻¹]` and `κ[x_bar⁻¹]`), together with chart
   symmetry `GoodReductionAtlas.swap`.
2. **Gauss basis structure and unramifiedness**: proves `M.x_transc`, `M.comap_ratFuncEmb`,
   `M.redMap_ratFuncEmb`, `M.existsUnique_ratFunc_coords`, `M.mem_W_E_iff_coords`,
   `M.mem_maximalIdeal_W_E_iff_coords`, and value-group equality
   `M.exists_const_mul_unit_W_E` (`e(W_E / V) = 1`).

## References

* M. Deuring, *Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers*,
  Math. Z. **47** (1942), 643–654.
* P. Roquette, *Zur Theorie der Konstantenreduktion algebraischer Mannigfaltigkeiten*,
  J. Reine Angew. Math. **200** (1958), 1–44.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 3.
-/

public section

open IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

section GoodReductionAtlass

/-- **Good-Reduction Two-Chart Integral-Closure Model**: a transcendental valuation subring
`W_E ⊆ E` extending `V ⊆ K` with residue field `e_E : ResidueField W_E ≃+* E_bar`, a coordinate
`x ∈ W_E` reducing to a transcendental `x_bar ∈ E_bar`, and finite free integral bases `b` (over
`K[x]` and `κ[x_bar]`) and `c` (over `K[x⁻¹]` and `κ[x_bar⁻¹]`) on the two affine charts covering
the curve. -/
structure GoodReductionAtlas {K E E_bar : Type*} [Field K] [IsAlgClosed K]
    [Field E] [Algebra K E] (V : ValuationSubring K)
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    (hFE : IsFunctionField K E) (hFE_bar : IsFunctionField (ResidueField V) E_bar) where
  /-- Transcendental valuation subring of `E` extending `V`. -/
  valRing : ValuationSubring E
  comap_base : valRing.comap (algebraMap K E) = V
  /-- Residue field identification `ResidueField valRing ≃+* E_bar`. -/
  resEquiv : ResidueField valRing ≃+* E_bar
  e_E_compat : ∀ c : V,
    resEquiv (IsLocalRing.residue valRing ⟨algebraMap K E c.1, mem_of_comap_eq comap_base c.2⟩) =
      algebraMap (ResidueField V) E_bar (IsLocalRing.residue V c)
  /-- Generic separating coordinate `x ∈ valRing`. -/
  x : E
  /-- Reduced coordinate `xBar ∈ E_bar` transcendental over `ResidueField V`. -/
  xBar : E_bar
  x_mem : x ∈ valRing
  hx_bar : resEquiv (IsLocalRing.residue valRing ⟨x, x_mem⟩) = xBar
  x_bar_transc : Transcendental (ResidueField V) xBar
  /-- Common rank of the finite free integral bases over `K[x]` and `K[x⁻¹]`. -/
  n : ℕ
  hn : 0 < n
  /-- Chart-0 (`x`-finite) integral basis. -/
  b : Fin n → E
  b_mem : ∀ i, b i ∈ valRing
  b_int : ∀ i,
    IsIntegral ((Polynomial.aeval x).toRingHom.comp (Polynomial.mapRingHom V.subtype)).range (b i)
  b_basis_K0 : ∀ z ∈ holomorphyRing ({Q : Place K E | x ∈ Q.integers}),
    ∃! coeff : Fin n → K[X], z = ∑ i, Polynomial.aeval x (coeff i) * b i
  b_basis_bar0 : ∀ y ∈ holomorphyRing ({P : Place (ResidueField V) E_bar | xBar ∈ P.integers}),
    ∃! coeff : Fin n → (ResidueField V)[X],
      y = ∑ i, Polynomial.aeval xBar (coeff i) *
        resEquiv (IsLocalRing.residue valRing ⟨b i, b_mem i⟩)
  /-- Chart-∞ (`x⁻¹`-finite) integral basis. -/
  c : Fin n → E
  c_mem : ∀ i, c i ∈ valRing
  c_int : ∀ i,
    IsIntegral ((Polynomial.aeval x⁻¹).toRingHom.comp (Polynomial.mapRingHom V.subtype)).range
      (c i)
  c_basis_KInf : ∀ z ∈ holomorphyRing ({Q : Place K E | x⁻¹ ∈ Q.integers}),
    ∃! coeff : Fin n → K[X], z = ∑ i, Polynomial.aeval x⁻¹ (coeff i) * c i
  c_basis_barInf : ∀ y ∈ holomorphyRing ({P : Place (ResidueField V) E_bar | xBar⁻¹ ∈ P.integers}),
    ∃! coeff : Fin n → (ResidueField V)[X],
      y = ∑ i, Polynomial.aeval xBar⁻¹ (coeff i) *
        resEquiv (IsLocalRing.residue valRing ⟨c i, c_mem i⟩)

namespace GoodReductionAtlas

variable {K E E_bar : Type*} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
  {V : ValuationSubring K} [Field E_bar] [Algebra (ResidueField V) E_bar]
  {hFE : IsFunctionField K E} {hFE_bar : IsFunctionField (ResidueField V) E_bar}
  (M : GoodReductionAtlas V hFE hFE_bar)

/-- The canonical surjective reduction homomorphism `M.valRing →+* E_bar`. -/
@[expose]
noncomputable def redMap : M.valRing →+* E_bar :=
  M.resEquiv.toRingHom.comp (IsLocalRing.residue M.valRing)

theorem redMap_surjective : Function.Surjective M.redMap :=
  M.resEquiv.surjective.comp IsLocalRing.residue_surjective

theorem redMap_eq_zero_iff (z : M.valRing) :
    M.redMap z = 0 ↔ z ∈ IsLocalRing.maximalIdeal M.valRing := by
  rw [redMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    map_eq_zero_iff _ M.resEquiv.injective, ← RingHom.mem_ker, IsLocalRing.ker_residue]

@[simp]
theorem redMap_algebraMap (c : V) :
    M.redMap ⟨algebraMap K E c.1, mem_of_comap_eq M.comap_base c.2⟩ =
      algebraMap (ResidueField V) E_bar (IsLocalRing.residue V c) :=
  M.e_E_compat c

@[simp]
theorem redMap_x : M.redMap ⟨M.x, M.x_mem⟩ = M.xBar :=
  M.hx_bar

/-- Chart-0 basis elements reduced modulo `𝔪_{W_E}`. -/
@[expose]
noncomputable def bBar (i : Fin M.n) : E_bar :=
  M.redMap ⟨M.b i, M.b_mem i⟩

theorem x_bar_ne_zero : M.xBar ≠ 0 := fun h0 ↦
  M.x_bar_transc (h0.symm ▸ isAlgebraic_zero)

theorem x_ne_zero : M.x ≠ 0 := fun h0 ↦
  M.x_bar_ne_zero (by
    rw [← M.redMap_x]
    have : (⟨M.x, M.x_mem⟩ : M.valRing) = 0 := Subtype.ext h0
    rw [this, map_zero])

theorem x_inv_mem : M.x⁻¹ ∈ M.valRing := by
  have hnu : IsUnit (⟨M.x, M.x_mem⟩ : M.valRing) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp fun h0 ↦
      M.x_bar_ne_zero (by rw [← M.hx_bar, h0, map_zero])
  obtain ⟨u, hu⟩ := hnu
  have hinv_eq : ((u⁻¹ : M.valRingˣ) : E) = M.x⁻¹ := by
    apply mul_left_cancel₀ M.x_ne_zero
    rw [mul_inv_cancel₀ M.x_ne_zero]
    have hmul : (⟨M.x, M.x_mem⟩ : M.valRing) * (u⁻¹ : M.valRingˣ).1 = 1 := by
      rw [← hu]; exact u.mul_inv
    exact congrArg Subtype.val hmul
  rw [← hinv_eq]
  exact (u⁻¹ : M.valRingˣ).1.2

@[simp]
theorem redMap_x_inv : M.redMap ⟨M.x⁻¹, M.x_inv_mem⟩ = M.xBar⁻¹ := by
  apply mul_left_cancel₀ M.x_bar_ne_zero
  rw [mul_inv_cancel₀ M.x_bar_ne_zero, ← M.redMap_x, ← map_mul]
  have h1 : (⟨M.x, M.x_mem⟩ : M.valRing) * ⟨M.x⁻¹, M.x_inv_mem⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ M.x_ne_zero)
  rw [h1, map_one]

theorem x_bar_inv_transc : Transcendental (ResidueField V) M.xBar⁻¹ := by
  intro ⟨p, hp0, hp_eval⟩
  apply M.x_bar_transc
  let d : ℕ := p.natDegree
  let q : (ResidueField V)[X] := ∑ i ∈ p.support, Polynomial.monomial (d - i) (p.coeff i)
  have hq0 : q ≠ 0 := by
    intro h0
    have hc := congrArg (Polynomial.lcoeff (ResidueField V) 0) h0
    rw [map_zero] at hc
    dsimp only [q] at hc
    rw [map_sum] at hc
    change ∑ i ∈ p.support, (Polynomial.monomial (d - i) (p.coeff i)).coeff 0 = 0 at hc
    have hd_mem : d ∈ p.support := Polynomial.mem_support_iff.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hp0)
    rw [Finset.sum_eq_single d] at hc
    · rw [Nat.sub_self, Polynomial.coeff_monomial_same] at hc
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hc
    · intro i hi hid
      have hle : i ≤ d := Polynomial.le_natDegree_of_mem_supp i hi
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
    · intro h; exact absurd hd_mem h
  refine ⟨q, hq0, ?_⟩
  change Polynomial.aeval M.xBar q = 0
  have hq_eval : Polynomial.aeval M.xBar q = M.xBar ^ d * Polynomial.aeval M.xBar⁻¹ p := by
    dsimp only [q]
    rw [map_sum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Polynomial.aeval_monomial]
    have hle : i ≤ d := Polynomial.le_natDegree_of_mem_supp i hi
    have hpow : M.xBar ^ (d - i) = M.xBar ^ d * (M.xBar⁻¹) ^ i := by
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero i M.x_bar_ne_zero), ← pow_add,
        Nat.sub_add_cancel hle]
    rw [hpow]; ring
  rw [hq_eval, show Polynomial.aeval M.xBar⁻¹ p = 0 from hp_eval, mul_zero]

/-- Swapping the affine charts `(x, b)` and `(x⁻¹, c)` produces a dual `GoodReductionAtlas`. -/
@[expose] noncomputable def swap : GoodReductionAtlas V hFE hFE_bar where
  valRing := M.valRing
  comap_base := M.comap_base
  resEquiv := M.resEquiv
  e_E_compat := M.e_E_compat
  x := M.x⁻¹
  xBar := M.xBar⁻¹
  x_mem := M.x_inv_mem
  hx_bar := M.redMap_x_inv
  x_bar_transc := M.x_bar_inv_transc
  n := M.n
  hn := M.hn
  b := M.c
  b_mem := M.c_mem
  b_int := M.c_int
  b_basis_K0 := M.c_basis_KInf
  b_basis_bar0 := M.c_basis_barInf
  c := M.b
  c_mem := M.b_mem
  c_int := by rw [inv_inv]; exact M.b_int
  c_basis_KInf := by rw [inv_inv]; exact M.b_basis_K0
  c_basis_barInf := by rw [inv_inv]; exact M.b_basis_bar0

/-- Evaluating a `V`-polynomial at `M.x` lands in `M.valRing` and reduces to evaluating its
reduction at `M.xBar`. -/
theorem aeval_V_mem (p : V[X]) :
    Polynomial.aeval M.x (p.map V.subtype) ∈ M.valRing := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add]; exact add_mem hp hq
  | monomial k a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial]
    exact mul_mem (mem_of_comap_eq M.comap_base a.2) (pow_mem M.x_mem k)

theorem redMap_aeval_V (p : V[X]) :
    M.redMap ⟨Polynomial.aeval M.x (p.map V.subtype), M.aeval_V_mem p⟩ =
      Polynomial.aeval M.xBar (p.map (IsLocalRing.residue V)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 : (⟨Polynomial.aeval M.x ((p + q).map V.subtype), M.aeval_V_mem (p + q)⟩ : M.valRing) =
        ⟨Polynomial.aeval M.x (p.map V.subtype), M.aeval_V_mem p⟩ +
        ⟨Polynomial.aeval M.x (q.map V.subtype), M.aeval_V_mem q⟩ := by
      ext; simp [Polynomial.map_add, map_add]
    rw [h1, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial k a =>
    have h1 : (⟨Polynomial.aeval M.x ((Polynomial.monomial k a).map V.subtype),
          M.aeval_V_mem (Polynomial.monomial k a)⟩ : M.valRing) =
        ⟨algebraMap K E a.1, mem_of_comap_eq M.comap_base a.2⟩ *
        ⟨M.x, M.x_mem⟩ ^ k := by
      ext; simp [Polynomial.map_monomial, Polynomial.aeval_monomial]
    rw [h1, map_mul, map_pow, M.redMap_algebraMap, M.redMap_x,
      Polynomial.map_monomial, Polynomial.aeval_monomial]

/-- `M.x` is transcendental over `K`. -/
theorem x_transc : Transcendental K M.x := by
  intro ⟨p, hp0, hp_eval⟩
  obtain ⟨c, hval_eq⟩ := V.valuation_surjective (polyGaussValuation V p)
  have _hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval_eq
    exact ((polyGaussValuation_eq_zero_iff V p).not.mpr hp0) hval_eq.symm
  let qK : K[X] := Polynomial.C c⁻¹ * p
  have hqK_le : polyGaussValuation V qK = 1 := by
    rw [map_mul, polyGaussValuation_C, map_inv₀, hval_eq,
      inv_mul_cancel₀ ((polyGaussValuation_eq_zero_iff V p).not.mpr hp0)]
  have hqK_coeff : ∀ i, qK.coeff i ∈ V :=
    (polyGaussValuation_le_one_iff V qK).mp hqK_le.le
  let qV : V[X] := ∑ i ∈ qK.support, Polynomial.monomial i ⟨qK.coeff i, hqK_coeff i⟩
  have hqV_map : qV.map V.subtype = qK := by
    ext i
    rw [Polynomial.coeff_map]
    change V.subtype ((Polynomial.lcoeff V i)
      (∑ b ∈ qK.support, Polynomial.monomial b ⟨qK.coeff b, hqK_coeff b⟩)) = qK.coeff i
    rw [map_sum]
    change V.subtype (∑ b ∈ qK.support,
      (Polynomial.monomial b ⟨qK.coeff b, hqK_coeff b⟩).coeff i) = _
    simp only [Polynomial.coeff_monomial]
    by_cases hi : i ∈ qK.support
    · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi]) (fun h ↦ absurd hi h),
        Finsupp.single_eq_same]; rfl
    · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ i from fun h ↦ hi (h ▸ hb)],
        map_zero, Polynomial.notMem_support_iff.mp hi]
  have hqV_bar_ne : qV.map (IsLocalRing.residue V) ≠ 0 := by
    intro hbar0
    have hlt : polyGaussValuation V qK < 1 := by
      have hsupp_lt : ∀ i ∈ qK.support, V.valuation (qK.coeff i) < 1 := fun i _hi ↦ by
        have hci : IsLocalRing.residue V (qV.coeff i) = 0 := by
          have := congrArg (fun r : (ResidueField V)[X] ↦ r.coeff i) hbar0
          rwa [Polynomial.coeff_map, Polynomial.coeff_zero] at this
        have hval_eq' : (qV.coeff i : K) = qK.coeff i := by
          have := congrArg (fun r : K[X] ↦ r.coeff i) hqV_map
          rwa [Polynomial.coeff_map] at this
        have hnu : ¬ IsUnit (qV.coeff i) := fun hu ↦
          (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu hci
        rw [← hval_eq']
        exact lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr (qV.coeff i).2)
          fun h1 ↦ hnu ((V.valuation_eq_one_iff _).mpr h1)
      by_cases hqK0 : qK = 0
      · rw [hqK0, map_zero]; exact zero_lt_one
      obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image qK.support
        (fun i ↦ V.valuation (qK.coeff i)) (Polynomial.support_nonempty.mpr hqK0)
      have hc0_ne : qK.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
      have hscaled : polyGaussValuation V (Polynomial.C (qK.coeff i₀)⁻¹ * qK) ≤ 1 := by
        refine (polyGaussValuation_le_one_iff V _).mpr fun i ↦ ?_
        rw [Polynomial.coeff_C_mul, ← V.valuation_le_one_iff, map_mul, map_inv₀]
        by_cases hi : i ∈ qK.support
        · rw [← div_eq_inv_mul]
          exact div_le_one_of_le₀ (hmax i hi) zero_le
        · rw [Polynomial.notMem_support_iff.mp hi, map_zero, mul_zero]; exact zero_le
      rw [map_mul, polyGaussValuation_C, map_inv₀] at hscaled
      have hle_c0 : polyGaussValuation V qK ≤ V.valuation (qK.coeff i₀) := by
        have hpos : (0 : V.ValueGroup) < V.valuation (qK.coeff i₀) :=
          zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0_ne)
        have hmul := mul_le_mul_of_nonneg_left hscaled hpos.le
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
        exact hmul
      exact lt_of_le_of_lt hle_c0 (hsupp_lt i₀ hi₀)
    exact lt_irrefl 1 (hqK_le ▸ hlt)
  have hev0 : Polynomial.aeval M.x (qV.map V.subtype) = 0 := by
    rw [hqV_map]; dsimp only [qK]; rw [map_mul, hp_eval, mul_zero]
  have hred0 : Polynomial.aeval M.xBar (qV.map (IsLocalRing.residue V)) = 0 := by
    rw [← M.redMap_aeval_V qV]
    have : (⟨Polynomial.aeval M.x (qV.map V.subtype), M.aeval_V_mem qV⟩ : M.valRing) = 0 :=
      Subtype.ext hev0
    rw [this, map_zero]
  exact M.x_bar_transc ⟨qV.map (IsLocalRing.residue V), hqV_bar_ne, hred0⟩

theorem aeval_x_injective : Function.Injective (Polynomial.aeval M.x : K[X] →ₐ[K] E) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra h0
  exact M.x_transc ⟨p, h0, hp⟩

theorem aeval_x_bar_injective :
    Function.Injective
      (Polynomial.aeval M.xBar : (ResidueField V)[X] →ₐ[ResidueField V] E_bar) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra h0
  exact M.x_bar_transc ⟨p, h0, hp⟩

/-- Field embedding `RatFunc K →+* E` sending `X ↦ M.x`. -/
@[expose]
noncomputable def ratFuncEmb : RatFunc K →+* E :=
  IsFractionRing.lift (g := (Polynomial.aeval M.x : K[X] →ₐ[K] E).toRingHom) M.aeval_x_injective

@[simp]
theorem ratFuncEmb_algebraMap_poly (p : K[X]) :
    M.ratFuncEmb (algebraMap K[X] (RatFunc K) p) = Polynomial.aeval M.x p :=
  IsFractionRing.lift_algebraMap M.aeval_x_injective p

/-- Field embedding `RatFunc (ResidueField V) →+* E_bar` sending `X ↦ M.xBar`. -/
@[expose]
noncomputable def ratFuncBarEmb : RatFunc (ResidueField V) →+* E_bar :=
  IsFractionRing.lift
    (g := (Polynomial.aeval M.xBar : (ResidueField V)[X] →ₐ[ResidueField V] E_bar).toRingHom)
    M.aeval_x_bar_injective

@[simp]
theorem ratFuncBarEmb_algebraMap_poly (p : (ResidueField V)[X]) :
    M.ratFuncBarEmb (algebraMap (ResidueField V)[X] (RatFunc (ResidueField V)) p) =
      Polynomial.aeval M.xBar p :=
  IsFractionRing.lift_algebraMap M.aeval_x_bar_injective p

/-- `M.valRing` pulls back along `M.ratFuncEmb` to `ratFuncGaussValSubring V`. -/
theorem comap_ratFuncEmb :
    M.valRing.comap M.ratFuncEmb = ratFuncGaussValSubring V := by
  have hle : ratFuncGaussValSubring V ≤ M.valRing.comap M.ratFuncEmb := by
    intro z hz
    change M.ratFuncEmb z ∈ M.valRing
    obtain ⟨p, q, hqbar, hz_eq⟩ := exists_poly_rep_ratFuncGaussValSubring V ⟨z, hz⟩
    change z = _ at hz_eq
    rw [hz_eq, map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly]
    have hq_unit :
        IsUnit (⟨Polynomial.aeval M.x (q.map V.subtype), M.aeval_V_mem q⟩ : M.valRing) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      intro h0
      have h1 : M.redMap ⟨Polynomial.aeval M.x (q.map V.subtype), M.aeval_V_mem q⟩ = 0 := by
        dsimp only [redMap]; rw [RingHom.comp_apply, h0, map_zero]
      rw [M.redMap_aeval_V] at h1
      exact hqbar (M.aeval_x_bar_injective (h1.trans (map_zero _).symm))
    obtain ⟨u, hu⟩ := hq_unit
    have hdiv_eq : Polynomial.aeval M.x (p.map V.subtype) / Polynomial.aeval M.x (q.map V.subtype) =
        ((⟨Polynomial.aeval M.x (p.map V.subtype), M.aeval_V_mem p⟩ * (u⁻¹ : M.valRingˣ).1 :
          M.valRing) : E) := by
      have hq0 : Polynomial.aeval M.x (q.map V.subtype) ≠ 0 := by
        intro h0
        have hu0 : (u : M.valRing) = 0 := Subtype.ext (hu.symm ▸ h0)
        exact u.ne_zero hu0
      rw [div_eq_iff hq0]
      have hmul :
          (⟨Polynomial.aeval M.x (p.map V.subtype), M.aeval_V_mem p⟩ * (u⁻¹ : M.valRingˣ).1) *
          ⟨Polynomial.aeval M.x (q.map V.subtype), M.aeval_V_mem q⟩ =
          ⟨Polynomial.aeval M.x (p.map V.subtype), M.aeval_V_mem p⟩ := by
        rw [mul_assoc, ← hu, Units.inv_mul, mul_one]
      exact (congrArg Subtype.val hmul).symm
    rw [hdiv_eq]
    exact Subtype.prop _
  refine le_antisymm ?_ hle
  intro z hz
  by_contra hnot
  have hinv_mem : z⁻¹ ∈ ratFuncGaussValSubring V :=
    ((ratFuncGaussValSubring V).mem_or_inv_mem z).resolve_left hnot
  obtain ⟨p, q, hqbar, hinv_eq⟩ := exists_poly_rep_ratFuncGaussValSubring V ⟨z⁻¹, hinv_mem⟩
  change z⁻¹ = _ at hinv_eq
  have hpbar0 : p.map (IsLocalRing.residue V) = 0 := by
    by_contra hpbar
    have hval1 : ratFuncGaussValuation V z⁻¹ = 1 := by
      rw [hinv_eq, map_div₀, ratFuncGaussValuation_algebraMap_poly,
        ratFuncGaussValuation_algebraMap_poly]
      have hv1 : ∀ r : V[X], r.map (IsLocalRing.residue V) ≠ 0 →
          polyGaussValuation V (r.map V.subtype) = 1 := fun r hr ↦ by
        refine le_antisymm ((polyGaussValuation_le_one_iff V _).mpr fun i ↦ by
          rw [Polynomial.coeff_map]; exact (r.coeff i).2) ?_
        have hex : ∃ i, IsLocalRing.residue V (r.coeff i) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hr (by ext i; rw [Polynomial.coeff_map, Polynomial.coeff_zero]; exact hall i)
        obtain ⟨i, hi⟩ := hex
        have hv : V.valuation ((r.map V.subtype).coeff i) = 1 := by
          rw [Polynomial.coeff_map]
          exact (V.valuation_eq_one_iff (r.coeff i)).mp
            ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi)
        rw [← hv]
        exact le_polyGaussValuation_coeff V (r.map V.subtype) i
      rw [hv1 p hpbar, hv1 q hqbar, div_one]
    apply hnot
    rw [mem_ratFuncGaussValSubring_iff]
    have h1 := congrArg Inv.inv hval1
    rw [← map_inv₀, inv_inv, inv_one] at h1
    exact h1.le
  have hzinv_ker : M.redMap ⟨M.ratFuncEmb z⁻¹, hle hinv_mem⟩ = 0 := by
    have hq_mem : Polynomial.aeval M.x (q.map V.subtype) ∈ M.valRing := M.aeval_V_mem q
    have hmul : (⟨M.ratFuncEmb z⁻¹, hle hinv_mem⟩ : M.valRing) *
        ⟨Polynomial.aeval M.x (q.map V.subtype), hq_mem⟩ =
        ⟨Polynomial.aeval M.x (p.map V.subtype), M.aeval_V_mem p⟩ := by
      ext
      change M.ratFuncEmb z⁻¹ * Polynomial.aeval M.x (q.map V.subtype) = _
      have hq0 : Polynomial.aeval M.x (q.map V.subtype) ≠ 0 := fun h0 ↦ by
        have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (q.map V.subtype), hq_mem⟩ :
          M.valRing) = 0 from Subtype.ext h0)
        rw [M.redMap_aeval_V, map_zero] at h1
        exact hqbar (M.aeval_x_bar_injective (h1.trans (map_zero _).symm))
      rw [hinv_eq, map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly,
        div_mul_cancel₀ _ hq0]
    have hred := congrArg M.redMap hmul
    rw [map_mul, M.redMap_aeval_V, M.redMap_aeval_V, hpbar0, map_zero] at hred
    have hq_ne : Polynomial.aeval M.xBar (q.map (IsLocalRing.residue V)) ≠ 0 := fun h0 ↦
      hqbar (M.aeval_x_bar_injective (h0.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hred).resolve_right hq_ne
  have hz0 : z ≠ 0 := fun h0 ↦ hnot (h0.symm ▸ (ratFuncGaussValSubring V).zero_mem)
  have hprod : (⟨M.ratFuncEmb z, ValuationSubring.mem_comap.mp hz⟩ : M.valRing) *
      ⟨M.ratFuncEmb z⁻¹, hle hinv_mem⟩ = 1 :=
    Subtype.ext (by
      change M.ratFuncEmb z * M.ratFuncEmb z⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hz0, map_one])
  have h1 := congrArg M.redMap hprod
  rw [map_mul, map_one, hzinv_ker, mul_zero] at h1
  exact zero_ne_one h1

/-- On `ratFuncGaussValSubring V`, `M.redMap ∘ M.ratFuncEmb` coincides with
`M.ratFuncBarEmb ∘ ratFuncGaussValSubringResidueEquiv V`. -/
theorem redMap_ratFuncEmb (z : ratFuncGaussValSubring V) :
    M.redMap ⟨M.ratFuncEmb z.1, mem_of_comap_eq M.comap_ratFuncEmb z.2⟩ =
      M.ratFuncBarEmb (ratFuncGaussValSubringResidueEquiv V (IsLocalRing.residue _ z)) := by
  obtain ⟨p, q, hqbar, hz_eq⟩ := exists_poly_rep_ratFuncGaussValSubring V z
  have _hq0_bar : M.ratFuncBarEmb (algebraMap _ (RatFunc (ResidueField V))
      (q.map (IsLocalRing.residue V))) ≠ 0 := by
    rw [M.ratFuncBarEmb_algebraMap_poly]
    intro h0; exact hqbar (M.aeval_x_bar_injective (h0.trans (map_zero _).symm))
  have hq0_E : Polynomial.aeval M.x (q.map V.subtype) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (q.map V.subtype), M.aeval_V_mem q⟩ :
      M.valRing) = 0 from Subtype.ext h0)
    rw [M.redMap_aeval_V, map_zero] at h1
    exact hqbar (M.aeval_x_bar_injective (h1.trans (map_zero _).symm))
  have hmul_W : (⟨M.ratFuncEmb z.1, mem_of_comap_eq M.comap_ratFuncEmb z.2⟩ : M.valRing) *
      ⟨Polynomial.aeval M.x (q.map V.subtype), M.aeval_V_mem q⟩ =
      ⟨Polynomial.aeval M.x (p.map V.subtype), M.aeval_V_mem p⟩ := by
    ext
    change M.ratFuncEmb z.1 * Polynomial.aeval M.x (q.map V.subtype) = _
    rw [hz_eq, map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly,
      div_mul_cancel₀ _ hq0_E]
  have hred_W := congrArg M.redMap hmul_W
  rw [map_mul, M.redMap_aeval_V, M.redMap_aeval_V] at hred_W
  -- Similarly compute `ratFuncGaussValSubringResidueEquiv V (residue z)` by clearing `q`.
  have hq_mem_W : algebraMap K[X] (RatFunc K) (q.map V.subtype) ∈ ratFuncGaussValSubring V := by
    rw [mem_ratFuncGaussValSubring_iff, ratFuncGaussValuation_algebraMap_poly]
    exact (polyGaussValuation_le_one_iff V _).mpr fun i ↦ by
      rw [Polynomial.coeff_map]; exact (q.coeff i).2
  have hp_mem_W : algebraMap K[X] (RatFunc K) (p.map V.subtype) ∈ ratFuncGaussValSubring V := by
    rw [mem_ratFuncGaussValSubring_iff, ratFuncGaussValuation_algebraMap_poly]
    exact (polyGaussValuation_le_one_iff V _).mpr fun i ↦ by
      rw [Polynomial.coeff_map]; exact (p.coeff i).2
  have hmul_G : z * ⟨algebraMap K[X] (RatFunc K) (q.map V.subtype), hq_mem_W⟩ =
      ⟨algebraMap K[X] (RatFunc K) (p.map V.subtype), hp_mem_W⟩ := by
    ext
    change z.1 * algebraMap K[X] (RatFunc K) (q.map V.subtype) = _
    have hqK : algebraMap K[X] (RatFunc K) (q.map V.subtype) ≠ 0 := by
      intro h0
      have h1 := congrArg M.ratFuncEmb h0
      rw [M.ratFuncEmb_algebraMap_poly, map_zero] at h1
      exact hq0_E h1
    rw [hz_eq, div_mul_cancel₀ _ hqK]
  have hred_G := congrArg (fun t ↦ M.ratFuncBarEmb
    (ratFuncGaussValSubringResidueEquiv V (IsLocalRing.residue _ t))) hmul_G
  rw [map_mul, map_mul, map_mul, ratFuncGaussValSubring_residueEquiv_poly V q hq_mem_W,
    ratFuncGaussValSubring_residueEquiv_poly V p hp_mem_W,
    M.ratFuncBarEmb_algebraMap_poly, M.ratFuncBarEmb_algebraMap_poly] at hred_G
  have hq_ne : Polynomial.aeval M.xBar (q.map (IsLocalRing.residue V)) ≠ 0 := fun h0 ↦
    hqbar (M.aeval_x_bar_injective (h0.trans (map_zero _).symm))
  exact mul_right_cancel₀ hq_ne (hred_W.trans hred_G.symm)

/-- The reduced basis `M.bBar` is `RatFunc (ResidueField V)`-linearly independent in `E_bar`. -/
theorem bBar_ratFunc_linearIndependent (f : Fin M.n → RatFunc (ResidueField V))
    (hf : ∑ i, M.ratFuncBarEmb (f i) * M.bBar i = 0) : ∀ i, f i = 0 := by
  classical
  have hden : ∀ i : Fin M.n, ∃ p q : (ResidueField V)[X], q ≠ 0 ∧
      f i = algebraMap _ (RatFunc (ResidueField V)) p /
        algebraMap _ (RatFunc (ResidueField V)) q := fun i ↦ by
    obtain ⟨⟨p, q⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors (ResidueField V)[X]) (f i)
    refine ⟨p, q.1, nonZeroDivisors.ne_zero q.2, ?_⟩
    exact eq_div_of_mul_eq
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero q.2)) hq
  choose p q hq0 hfq using hden
  let Q : (ResidueField V)[X] := ∏ j : Fin M.n, q j
  have _hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq0 j
  let r : Fin M.n → (ResidueField V)[X] := fun i ↦ p i * ∏ j ∈ Finset.univ.erase i, q j
  have hQf : ∀ i, algebraMap (ResidueField V)[X] (RatFunc (ResidueField V)) Q * f i =
      algebraMap (ResidueField V)[X] (RatFunc (ResidueField V)) (r i) := fun i ↦ by
    have hsplit : Q = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    have hqi : algebraMap (ResidueField V)[X] (RatFunc (ResidueField V)) (q i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hq0 i)
    rw [hfq i, hsplit, map_mul, mul_comm (algebraMap _ _ (q i)), mul_assoc,
      mul_div_cancel₀ _ hqi, ← map_mul, mul_comm]
  have hsum0 : ∑ i, Polynomial.aeval M.xBar (r i) * M.bBar i = 0 := by
    have h1 := congrArg (M.ratFuncBarEmb (algebraMap _ _ Q) * ·) hf
    rw [mul_zero, Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← map_mul, hQf i, M.ratFuncBarEmb_algebraMap_poly]
  have huniq := (M.b_basis_bar0 0 (zero_mem _)).unique
    (y₁ := r) (y₂ := 0) hsum0.symm (by simp)
  intro i
  have hri : r i = 0 := congrFun huniq i
  have hprod0 : ∏ j ∈ Finset.univ.erase i, q j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq0 j
  have hpi0 : p i = 0 := (mul_eq_zero.mp hri).resolve_right hprod0
  rw [hfq i, hpi0, map_zero, zero_div]

/-- Every element `z : E` admits unique `RatFunc K`-coordinates with respect to `M.b`, and
`z ∈ M.valRing` iff every coordinate lies in `ratFuncGaussValSubring V`. -/
theorem existsUnique_ratFunc_coords (z : E) :
    ∃! f : Fin M.n → RatFunc K, z = ∑ i, M.ratFuncEmb (f i) * M.b i := by
  classical
  have hex : ∃ f : Fin M.n → RatFunc K, z = ∑ i, M.ratFuncEmb (f i) * M.b i := by
    by_cases hz0 : z = 0
    · exact ⟨0, by simp [hz0]⟩
    -- Clear poles of `z` at finite places of `M.x` by multiplying by `∏ (x - ev_Q x)^{-Q.ord z}`.
    let S_poles : Finset (Place K E) :=
      ((Divisor.principal hFE (Units.mk0 z hz0)).support).filter fun Q ↦
        M.x ∈ Q.integers ∧ Q.ord z < 0
    let d : K[X] := ∏ Q ∈ S_poles,
      if hQ : M.x ∈ Q.integers then
        (Polynomial.X - Polynomial.C (placeEval
          (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQ⟩)) ^ (-Q.ord z).toNat
      else 1
    have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ ↦ by
      split_ifs
      · exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
      · exact one_ne_zero
    have hdz_mem : Polynomial.aeval M.x d * z ∈
        holomorphyRing ({Q : Place K E | M.x ∈ Q.integers}) := by
      rw [mem_holomorphyRing_iff_forall_ord_nonneg]
      intro Q hQx
      have hdx0 : Polynomial.aeval M.x d ≠ 0 := fun h0 ↦
        hd0 (M.aeval_x_injective (h0.trans (map_zero _).symm))
      rw [Q.ord_mul hdx0 hz0]
      have hd_ord : ∀ Q' ∈ S_poles, 0 ≤ Q.ord (Polynomial.aeval M.x
          (if hQ' : M.x ∈ Q'.integers then
            (Polynomial.X - Polynomial.C (placeEval
              (Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQ'⟩)) ^
              (-Q'.ord z).toNat
          else 1)) := fun Q' _ ↦ by
        split_ifs with hQ'
        · rw [map_pow, Q.ord_pow]
          have hsub_int : Polynomial.aeval M.x (Polynomial.X - Polynomial.C (placeEval
              (Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQ'⟩)) ∈
              Q.integers := by
            rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
            exact sub_mem hQx (Q.algebraMap_mem_integers _)
          have := Q.mem_integers_iff_ord_nonneg.mp hsub_int
          positivity
        · simp
      by_cases hneg : Q.ord z < 0
      · have hQ_in : Q ∈ S_poles := Finset.mem_filter.mpr ⟨by
          rw [Finsupp.mem_support_iff]
          change (Divisor.principal hFE (Units.mk0 z hz0)).coeff Q ≠ 0
          rw [Divisor.coeff_principal]; exact hneg.ne, hQx, hneg⟩
        have hfactor : Polynomial.aeval M.x d =
            Polynomial.aeval M.x ((Polynomial.X - Polynomial.C (placeEval
              (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQx⟩)) ^
              (-Q.ord z).toNat) *
            Polynomial.aeval M.x (∏ Q' ∈ S_poles.erase Q,
              if hQ' : M.x ∈ Q'.integers then
                (Polynomial.X - Polynomial.C (placeEval
                  (Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQ'⟩)) ^
                  (-Q'.ord z).toNat
              else 1) := by
          dsimp only [d]
          rw [← Finset.mul_prod_erase S_poles _ hQ_in, map_mul]
          congr 1; apply congrArg (Polynomial.aeval M.x); split_ifs with h; · rfl
          exact absurd hQx h
        have h1ne : Polynomial.aeval M.x ((Polynomial.X - Polynomial.C (placeEval
            (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQx⟩)) ^
            (-Q.ord z).toNat) ≠ 0 := by
          rw [map_pow]; exact pow_ne_zero _ fun h0 ↦
            (Polynomial.X_sub_C_ne_zero _) (M.aeval_x_injective (h0.trans (map_zero _).symm))
        have h2ne : Polynomial.aeval M.x (∏ Q' ∈ S_poles.erase Q,
            if hQ' : M.x ∈ Q'.integers then
              (Polynomial.X - Polynomial.C (placeEval
                (Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQ'⟩)) ^
                (-Q'.ord z).toNat
            else 1) ≠ 0 := fun h0 ↦ hdx0 (by rw [hfactor, h0, mul_zero])
        rw [hfactor, Q.ord_mul h1ne h2ne, map_pow, Q.ord_pow]
        have hlin_pos : 1 ≤ Q.ord (Polynomial.aeval M.x (Polynomial.X - Polynomial.C (placeEval
            (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQx⟩))) := by
          have hlin_ne : M.x - algebraMap K E (placeEval
              (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQx⟩) ≠ 0 := by
            intro h0
            have h1 : Polynomial.aeval M.x (Polynomial.X - Polynomial.C (placeEval
                (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQx⟩)) = 0 := by
              simpa [map_sub] using h0
            exact (Polynomial.X_sub_C_ne_zero _) (M.aeval_x_injective (h1.trans (map_zero _).symm))
          have hlt := placeEval_sub_valuation_lt_one
            (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQx⟩
          have hpos := (Q.valuation_lt_one_iff_ord_pos hlin_ne).mp hlt
          rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
          omega
        have hrest_nn : 0 ≤ Q.ord (Polynomial.aeval M.x (∏ Q' ∈ S_poles.erase Q,
            if hQ' : M.x ∈ Q'.integers then
              (Polynomial.X - Polynomial.C (placeEval
                (Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQ'⟩)) ^
                (-Q'.ord z).toNat
            else 1)) := by
          rw [map_prod, Q.ord_prod]
          · exact Finset.sum_nonneg fun Q' hQ' ↦ hd_ord Q' (Finset.mem_of_mem_erase hQ')
          · intro Q' _; split_ifs
            · rw [map_pow]; exact pow_ne_zero _ fun h0 ↦
                (Polynomial.X_sub_C_ne_zero _) (M.aeval_x_injective (h0.trans (map_zero _).symm))
            · simp
        have hcast : ((-Q.ord z).toNat : ℤ) = -Q.ord z := Int.toNat_of_nonneg (by omega)
        nlinarith
      · have hd_nn : 0 ≤ Q.ord (Polynomial.aeval M.x d) := by
          dsimp only [d]; rw [map_prod, Q.ord_prod]
          · exact Finset.sum_nonneg fun Q' hQ' ↦ hd_ord Q' hQ'
          · intro Q' _; split_ifs
            · rw [map_pow]; exact pow_ne_zero _ fun h0 ↦
                (Polynomial.X_sub_C_ne_zero _) (M.aeval_x_injective (h0.trans (map_zero _).symm))
            · simp
        omega
    obtain ⟨coeff, hcoeff, -⟩ := M.b_basis_K0 _ hdz_mem
    refine ⟨fun i ↦ algebraMap K[X] (RatFunc K) (coeff i) / algebraMap K[X] (RatFunc K) d, ?_⟩
    have hdx0 : Polynomial.aeval M.x d ≠ 0 := fun h0 ↦
      hd0 (M.aeval_x_injective (h0.trans (map_zero _).symm))
    apply mul_left_cancel₀ hdx0
    rw [hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly, ← mul_assoc,
      mul_div_cancel₀ _ hdx0]
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  -- Uniqueness: if `∑ (f i - g i) * b i = 0`, rescale by max-valuation coordinate and reduce.
  let h : Fin M.n → RatFunc K := fun i ↦ f i - g i
  have hh0 : ∑ i, M.ratFuncEmb (h i) * M.b i = 0 := by
    have : ∑ i, M.ratFuncEmb (h i) * M.b i =
        (∑ i, M.ratFuncEmb (f i) * M.b i) - (∑ i, M.ratFuncEmb (g i) * M.b i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [h]; rw [map_sub, sub_mul]
    rw [this, ← hf, ← hg, sub_self]
  ext i
  by_contra hne
  have hex_nz : (Finset.univ : Finset (Fin M.n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ ratFuncGaussValuation V (h j)) hex_nz
  have hi₀_ne : h i₀ ≠ 0 := by
    intro h0
    have hle : ratFuncGaussValuation V (h i) ≤ 0 := by
      have := hmax i (Finset.mem_univ i); rwa [h0, map_zero] at this
    have hv0 : ratFuncGaussValuation V (h i) = 0 := le_antisymm hle zero_le
    exact hne (sub_eq_zero.mp ((Valuation.zero_iff (ratFuncGaussValuation V)).mp hv0)).symm
  let q : Fin M.n → ratFuncGaussValSubring V := fun j ↦
    ⟨h j / h i₀, by
      rw [mem_ratFuncGaussValSubring_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax j (Finset.mem_univ j)) zero_le⟩
  have hsumW : (∑ j : Fin M.n,
      (⟨M.ratFuncEmb (q j).1, mem_of_comap_eq M.comap_ratFuncEmb (q j).2⟩ : M.valRing) *
        ⟨M.b j, M.b_mem j⟩) = 0 := by
    apply Subtype.ext
    change M.valRing.subtype (∑ j : Fin M.n, _) = M.valRing.subtype 0
    rw [map_sum, map_zero]
    have h1 := congrArg ((M.ratFuncEmb (h i₀))⁻¹ * ·) hh0
    rw [mul_zero, Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change M.ratFuncEmb (h j / h i₀) * M.b j = _
    rw [map_div₀, div_eq_inv_mul, mul_assoc]
  have hred0 := congrArg M.redMap hsumW
  rw [map_sum, map_zero] at hred0
  have hbar0 : ∑ j : Fin M.n, M.ratFuncBarEmb
      (ratFuncGaussValSubringResidueEquiv V (IsLocalRing.residue _ (q j))) * M.bBar j = 0 := by
    rw [← hred0]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, M.redMap_ratFuncEmb]; rfl
  have hq0 := M.bBar_ratFunc_linearIndependent _ hbar0 i₀
  have hqi₀ : q i₀ = 1 := Subtype.ext (div_self hi₀_ne)
  rw [hqi₀, map_one, map_one] at hq0
  exact one_ne_zero hq0

/-- `z = ∑ f i * b i` lies in `M.valRing` iff every `f i` lies in `ratFuncGaussValSubring V`, and
in `maximalIdeal M.valRing` iff every `f i` lies in `maximalIdeal (ratFuncGaussValSubring V)`. -/
theorem mem_W_E_iff_coords {z : E} {f : Fin M.n → RatFunc K}
    (hf : z = ∑ i, M.ratFuncEmb (f i) * M.b i) :
    z ∈ M.valRing ↔ ∀ i, f i ∈ ratFuncGaussValSubring V := by
  classical
  refine ⟨fun hz ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    obtain ⟨j₁, hj₁⟩ := hnot
    obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun j ↦ ratFuncGaussValuation V (f j)) ⟨j₁, Finset.mem_univ j₁⟩
    have hgt1 : 1 < ratFuncGaussValuation V (f i₀) :=
      lt_of_lt_of_le (lt_of_not_ge ((mem_ratFuncGaussValSubring_iff V _).not.mp hj₁))
        (hmax j₁ (Finset.mem_univ j₁))
    have hi₀_ne : f i₀ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hgt1; exact not_lt_of_ge zero_le hgt1
    let q : Fin M.n → ratFuncGaussValSubring V := fun j ↦
      ⟨f j / f i₀, by
        rw [mem_ratFuncGaussValSubring_iff, map_div₀]
        exact div_le_one_of_le₀ (hmax j (Finset.mem_univ j)) zero_le⟩
    have hinv_max : (⟨(f i₀)⁻¹, by
        rw [mem_ratFuncGaussValSubring_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hgt1.le⟩ : ratFuncGaussValSubring V) ∈
        IsLocalRing.maximalIdeal (ratFuncGaussValSubring V) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨u, hu'⟩ := hu
      have hv : ratFuncGaussValuation V (u⁻¹ : (ratFuncGaussValSubring V)ˣ).1.1 ≤ 1 :=
        (mem_ratFuncGaussValSubring_iff V _).mp (u⁻¹ : (ratFuncGaussValSubring V)ˣ).1.2
      have hu_eq : (u⁻¹ : (ratFuncGaussValSubring V)ˣ).1.1 = f i₀ := by
        apply mul_left_cancel₀ (inv_ne_zero hi₀_ne)
        rw [inv_mul_cancel₀ hi₀_ne]
        have h1 : ((u : ratFuncGaussValSubring V) : RatFunc K) *
            ((u⁻¹ : (ratFuncGaussValSubring V)ˣ).1 : RatFunc K) = 1 :=
          congrArg Subtype.val u.mul_inv
        rwa [hu'] at h1
      rw [hu_eq] at hv
      exact not_lt_of_ge hv hgt1
    have hprod_eq : (⟨M.ratFuncEmb (f i₀)⁻¹, mem_of_comap_eq M.comap_ratFuncEmb
          (by
            rw [mem_ratFuncGaussValSubring_iff, map_inv₀]
            exact inv_le_one_of_one_le₀ hgt1.le)⟩ : M.valRing) * ⟨z, hz⟩ =
        ∑ j : Fin M.n,
          ⟨M.ratFuncEmb (q j).1, mem_of_comap_eq M.comap_ratFuncEmb (q j).2⟩ *
            ⟨M.b j, M.b_mem j⟩ := by
      apply Subtype.ext
      change M.ratFuncEmb (f i₀)⁻¹ * z = M.valRing.subtype (∑ j : Fin M.n, _)
      rw [map_sum, hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change M.ratFuncEmb (f i₀)⁻¹ * (M.ratFuncEmb (f j) * M.b j) =
        M.ratFuncEmb (f j / f i₀) * M.b j
      rw [map_div₀, div_eq_inv_mul, map_inv₀, mul_assoc]
    have hred_eq := congrArg M.redMap hprod_eq
    have hleft0 : M.redMap ⟨M.ratFuncEmb (f i₀)⁻¹, mem_of_comap_eq M.comap_ratFuncEmb
          (by
            rw [mem_ratFuncGaussValSubring_iff, map_inv₀]
            exact inv_le_one_of_one_le₀ hgt1.le)⟩ = 0 := by
      rw [M.redMap_ratFuncEmb ⟨(f i₀)⁻¹, by
        rw [mem_ratFuncGaussValSubring_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hgt1.le⟩]
      have hres0 : IsLocalRing.residue (ratFuncGaussValSubring V) ⟨(f i₀)⁻¹, _⟩ = 0 :=
        RingHom.mem_ker.mp ((IsLocalRing.ker_residue (R := ratFuncGaussValSubring V)).symm ▸
          hinv_max)
      rw [hres0, map_zero, map_zero]
    rw [map_mul, hleft0, zero_mul, map_sum] at hred_eq
    have hbar0 : ∑ j : Fin M.n, M.ratFuncBarEmb
        (ratFuncGaussValSubringResidueEquiv V (IsLocalRing.residue _ (q j))) * M.bBar j = 0 := by
      rw [hred_eq]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, M.redMap_ratFuncEmb]; rfl
    have hq0 := M.bBar_ratFunc_linearIndependent _ hbar0 i₀
    have hqi₀ : q i₀ = 1 := Subtype.ext (div_self hi₀_ne)
    rw [hqi₀, map_one, map_one] at hq0
    exact one_ne_zero hq0
  · rw [hf]
    exact sum_mem fun i _ ↦ mul_mem (mem_of_comap_eq M.comap_ratFuncEmb (hall i)) (M.b_mem i)

theorem mem_maximalIdeal_W_E_iff_coords {z : M.valRing} {f : Fin M.n → RatFunc K}
    (hf : (z : E) = ∑ i, M.ratFuncEmb (f i) * M.b i) :
    z ∈ IsLocalRing.maximalIdeal M.valRing ↔
      ∀ i, ∃ hi : f i ∈ ratFuncGaussValSubring V,
        (⟨f i, hi⟩ : ratFuncGaussValSubring V) ∈
          IsLocalRing.maximalIdeal (ratFuncGaussValSubring V) := by
  have hall : ∀ i, f i ∈ ratFuncGaussValSubring V := (M.mem_W_E_iff_coords hf).mp z.2
  have hz_eq : z = ∑ i : Fin M.n,
      ⟨M.ratFuncEmb (f i), mem_of_comap_eq M.comap_ratFuncEmb (hall i)⟩ *
        ⟨M.b i, M.b_mem i⟩ := Subtype.ext (by
          change (z : E) = M.valRing.subtype (∑ i, _)
          rw [map_sum]; exact hf)
  rw [← M.redMap_eq_zero_iff, hz_eq, map_sum]
  have hsum : (∑ i : Fin M.n,
        M.redMap (⟨M.ratFuncEmb (f i), mem_of_comap_eq M.comap_ratFuncEmb (hall i)⟩ *
          ⟨M.b i, M.b_mem i⟩)) =
      ∑ i : Fin M.n, M.ratFuncBarEmb (ratFuncGaussValSubringResidueEquiv V
        (IsLocalRing.residue _ ⟨f i, hall i⟩)) * M.bBar i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, M.redMap_ratFuncEmb ⟨f i, hall i⟩]; rfl
  rw [hsum]
  refine ⟨fun h0 i ↦ ⟨hall i, ?_⟩, fun h ↦ ?_⟩
  · have hi0 := M.bBar_ratFunc_linearIndependent _ h0 i
    rw [map_eq_zero_iff _ (ratFuncGaussValSubringResidueEquiv V).injective] at hi0
    exact (IsLocalRing.ker_residue (R := ratFuncGaussValSubring V)) ▸ RingHom.mem_ker.mpr hi0
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨_hi, hmax⟩ := h i
    have hres0 : IsLocalRing.residue (ratFuncGaussValSubring V) ⟨f i, hall i⟩ = 0 :=
      RingHom.mem_ker.mp ((IsLocalRing.ker_residue (R := ratFuncGaussValSubring V)).symm ▸ hmax)
    rw [hres0, map_zero, map_zero, zero_mul]

/-- **Unramifiedness (`e(W_E / V) = 1`)**: every nonzero `u ∈ E` can be rescaled by a nonzero
constant `c ∈ Kˣ` into a unit of `M.valRing`. -/
theorem exists_const_mul_unit_W_E {u : E} (hu : u ≠ 0) :
    ∃ c : Kˣ, algebraMap K E c.1 * u ∈ M.valRing ∧ (algebraMap K E c.1 * u)⁻¹ ∈ M.valRing := by
  classical
  obtain ⟨f, hf, -⟩ := M.existsUnique_ratFunc_coords u
  have hne_fin : (Finset.univ : Finset (Fin M.n)).Nonempty := ⟨⟨0, M.hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ ratFuncGaussValuation V (f j)) hne_fin
  have hi₀_ne : f i₀ ≠ 0 := by
    intro h0
    apply hu; rw [hf]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hle := hmax j (Finset.mem_univ j)
    rw [h0, map_zero] at hle
    have hj0 : f j = 0 := (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
    rw [hj0, map_zero, zero_mul]
  obtain ⟨d, hd⟩ := V.valuation_surjective (ratFuncGaussValuation V (f i₀))
  have hd0 : d ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hd
    exact hi₀_ne ((Valuation.zero_iff _).mp hd.symm)
  let c : Kˣ := Units.mk0 d⁻¹ (inv_ne_zero hd0)
  have hc_coords : algebraMap K E c.1 * u =
      ∑ j : Fin M.n, M.ratFuncEmb (algebraMap K (RatFunc K) c.1 * f j) * M.b j := by
    rw [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, mul_assoc]
    congr 1
    have hC : M.ratFuncEmb (algebraMap K (RatFunc K) c.1) = algebraMap K E c.1 := by
      rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), M.ratFuncEmb_algebraMap_poly]
      exact (Polynomial.aeval M.x).commutes c.1
    rw [hC]
  have hmem : algebraMap K E c.1 * u ∈ M.valRing := by
    rw [M.mem_W_E_iff_coords hc_coords]
    intro j
    rw [mem_ratFuncGaussValSubring_iff, map_mul, ratFuncGaussValuation_algebraMap_const]
    change V.valuation d⁻¹ * ratFuncGaussValuation V (f j) ≤ 1
    rw [map_inv₀, hd]
    have hv_pos : ratFuncGaussValuation V (f i₀) ≠ 0 := (Valuation.ne_zero_iff _).mpr hi₀_ne
    calc (ratFuncGaussValuation V (f i₀))⁻¹ * ratFuncGaussValuation V (f j)
        ≤ (ratFuncGaussValuation V (f i₀))⁻¹ * ratFuncGaussValuation V (f i₀) :=
          mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) zero_le
      _ = 1 := inv_mul_cancel₀ hv_pos
  have hnot_max :
      (⟨algebraMap K E c.1 * u, hmem⟩ : M.valRing) ∉ IsLocalRing.maximalIdeal M.valRing := by
    intro hmax_mem
    obtain ⟨hi₀, hmax_i₀⟩ := (M.mem_maximalIdeal_W_E_iff_coords hc_coords).mp hmax_mem i₀
    have hval1 : ratFuncGaussValuation V (algebraMap K (RatFunc K) c.1 * f i₀) = 1 := by
      rw [map_mul, ratFuncGaussValuation_algebraMap_const]
      change V.valuation d⁻¹ * ratFuncGaussValuation V (f i₀) = 1
      rw [map_inv₀, hd, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hi₀_ne)]
    have hunit : IsUnit (⟨algebraMap K (RatFunc K) c.1 * f i₀, hi₀⟩ :
        ratFuncGaussValSubring V) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(algebraMap K (RatFunc K) c.1 * f i₀)⁻¹, by
        rw [mem_ratFuncGaussValSubring_iff, map_inv₀, hval1, inv_one]⟩,
        Subtype.ext (mul_inv_cancel₀ (mul_ne_zero ((_root_.map_ne_zero _).mpr c.ne_zero) hi₀_ne))⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hmax_i₀ hunit
  have hunitW : IsUnit (⟨algebraMap K E c.1 * u, hmem⟩ : M.valRing) :=
    not_not.mp ((IsLocalRing.mem_maximalIdeal _).not.mp hnot_max)
  obtain ⟨w, hw⟩ := hunitW
  have hinv_eq : ((w⁻¹ : M.valRingˣ) : E) = (algebraMap K E c.1 * u)⁻¹ := by
    have hcu0 : algebraMap K E c.1 * u ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr c.ne_zero) hu
    apply mul_left_cancel₀ hcu0
    rw [mul_inv_cancel₀ hcu0]
    have h1 : (⟨algebraMap K E c.1 * u, hmem⟩ : M.valRing) * (w⁻¹ : M.valRingˣ).1 = 1 := by
      rw [← hw]; exact w.mul_inv
    exact congrArg Subtype.val h1
  exact ⟨c, hmem, hinv_eq ▸ (w⁻¹ : M.valRingˣ).1.2⟩

end GoodReductionAtlas

end GoodReductionAtlass

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
