module

public import PaperLib.AlgebraicGeometry.Curves.ArithmeticCurve.MinimalModels
public import PaperLib.AlgebraicGeometry.Curves.Hyperelliptic.WeierstrassMultiplicity
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Weierstrass Models, Minimal Weierstrass Models, and Pointed Chains of Hyperelliptic Curves

This module develops the scheme-theoretic and valuation-theoretic framework for Weierstrass models
and minimal Weierstrass models of hyperelliptic curves of genus $g \ge 1$ over discrete valuation
rings:

1. **Unit coordinate scalings, affine ring isomorphisms, and integral equivalence (`scaleXUnit`,
   `scaleYUnit`, `IntegralEquiv`, `IntegralEquiv.of_affineRingAlgEquiv`,
   `IntegralEquiv.addVal_discr_eq`)**: invariance of the DVR discriminant valuation
   $\nu(\Delta_g(E))$ under all integral Weierstrass coordinate changes ($y$-shifts,
   $x$-translations, unit scalings, and reciprocal inversion), together with reconstruction of
   integral equivalence from $R[X]$-algebra isomorphisms of affine Weierstrass rings.
2. **Affine Weierstrass schemes and scheme-theoretic Weierstrass models (`affineScheme`,
   `HyperellipticQuotientCurve`, `IsSmoothP1Model`, `HasWeierstrassChart`,
   `HasCoherentWeierstrassCharts`, `HasWeierstrassAtlas`, `IsWeierstrassModel`,
   `weierstrassDiscrVal`)**: couples `HyperellipticWeierstrass R g` directly to `TauCeti.Model` via
   an explicit `IsPullback` square over an affine coordinate chart
   $\mathrm{Spec} R[X] \hookrightarrow Z$ of a smooth $\mathbb{P}^1_R$-model $Z$, with
   generic-fiber compatibility for both `proj` and the hyperelliptic involution `σW`, proved
   same-chart and chart-isomorphism uniqueness up to `IntegralEquiv`, and choice-free `sInf`
   discriminant valuation $\nu(\Delta_W) \in \mathbb{N}$.
3. **Minimal Weierstrass models, pointed transitions $W(p_0)$, and Weierstrass chains
   (`IsMinimalWeierstrassModel`, `minimalWeierstrassDiscrVal`, `IsPointedWeierstrassStep`,
   `IsWeierstrassChain`, `IsMinimalityChain`, `IsExtremalMinimalWeierstrassModel`,
   `IsInnerMinimalWeierstrassModel`, `minimalWeierstrassIsoCount`)**: proves unconditional existence
   of minimal Weierstrass models from well-ordering of $\mathbb{N}$, Liu's special-fiber reducedness
   parity theorem and exact pointed transition laws for $\nu(\Delta_{W(p_0)})$ and
   $\varepsilon(W(p_0))$, and the multiplicity criterion for non-minimality and discriminant
   preservation.

## Main definitions

* `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.scaleXUnit`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.scaleYUnit`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.IntegralEquiv`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.quadraticPoly`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.affineRing`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.affineScheme`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.affineToLine`.
* `PaperLib.AlgebraicGeometry.HyperellipticQuotientCurve`,
  `PaperLib.AlgebraicGeometry.IsSmoothP1Model`,
  `PaperLib.AlgebraicGeometry.IsCoordinateChart`,
  `PaperLib.AlgebraicGeometry.HasWeierstrassChart`,
  `PaperLib.AlgebraicGeometry.HasWeierstrassAtlas`,
  `PaperLib.AlgebraicGeometry.HasCoherentWeierstrassCharts`,
  `PaperLib.AlgebraicGeometry.IsWeierstrassModel`,
  `PaperLib.AlgebraicGeometry.weierstrassDiscrVal`.
* `PaperLib.AlgebraicGeometry.IsMinimalWeierstrassModel`,
  `PaperLib.AlgebraicGeometry.minimalWeierstrassDiscrVal`,
  `PaperLib.AlgebraicGeometry.IsPointedWeierstrassStep`,
  `PaperLib.AlgebraicGeometry.IsWeierstrassChain`,
  `PaperLib.AlgebraicGeometry.IsMinimalityChain`,
  `PaperLib.AlgebraicGeometry.IsUniqueMinimalWeierstrassModel`,
  `PaperLib.AlgebraicGeometry.IsExtremalMinimalWeierstrassModel`,
  `PaperLib.AlgebraicGeometry.IsInnerMinimalWeierstrassModel`,
  `PaperLib.AlgebraicGeometry.minimalWeierstrassSetoid`,
  `PaperLib.AlgebraicGeometry.minimalWeierstrassIsoCount`.

## Main results

* `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.IntegralEquiv.addVal_discr_eq`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.IntegralEquiv.discr_ne_zero_iff`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.IntegralEquiv.of_affineRingAlgEquiv`.
* `PaperLib.AlgebraicGeometry.isSmoothP1Model_projectiveLine`,
  `PaperLib.AlgebraicGeometry.HasWeierstrassChart.integralEquiv_of_same_chart`,
  `PaperLib.AlgebraicGeometry.HasWeierstrassChart.integralEquiv_of_chartIso`,
  `PaperLib.AlgebraicGeometry.HasWeierstrassAtlas.coe_weierstrassDiscrVal`,
  `PaperLib.AlgebraicGeometry.exists_isMinimalWeierstrassModel`.
* `PaperLib.AlgebraicGeometry.IsPointedWeierstrassStep.isReducedSpecial_iff`,
  `PaperLib.AlgebraicGeometry.IsPointedWeierstrassStep.intCast_weierstrassDiscrVal`,
  `PaperLib.AlgebraicGeometry.IsPointedWeierstrassStep.epsilon_eq`,
  `PaperLib.AlgebraicGeometry.IsPointedWeierstrassStep.not_isMinimal_of_gt`,
  `PaperLib.AlgebraicGeometry.IsPointedWeierstrassStep.weierstrassDiscrVal_eq_of_eq`,
  `PaperLib.AlgebraicGeometry.minimalWeierstrassIsoCount_eq_one_of_isUnique`.

## References

* Q. Liu, *Modèles entiers de courbes hyperelliptiques sur un anneau de valuation discrète*,
  Trans. Amer. Math. Soc. 348 (1996), 4577--4610, Section 4.
* Q. Liu, *Computing minimal Weierstrass equations of hyperelliptic curves*, Res. Number Theory 9
  (2023), Art. 76, Section 4.
-/

public section

namespace PaperLib.AlgebraicGeometry

open CategoryTheory _root_.Polynomial PaperLib.Polynomial _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry

universe u

namespace HyperellipticWeierstrass

section IntegralEquivAndAffine

variable {R : Type u} [CommRing R] {g : ℕ}

/-- Unit $x$-coordinate scaling $x \mapsto a x$ (`a : Rˣ`) on `HyperellipticWeierstrass R g`. -/
noncomputable def scaleXUnit (E : HyperellipticWeierstrass R g) (a : Rˣ) :
    HyperellipticWeierstrass R g where
  Q := E.Q.comp (C (a : R) * X)
  P := E.P.comp (C (a : R) * X)
  natDegree_Q_le := by
    have hd1 : (C (a : R) * X : R[X]).natDegree ≤ 1 := by compute_degree!
    exact natDegree_comp_le.trans ((Nat.mul_le_mul E.natDegree_Q_le hd1).trans (Nat.mul_one _).le)
  natDegree_P_le := by
    have hd1 : (C (a : R) * X : R[X]).natDegree ≤ 1 := by compute_degree!
    exact natDegree_comp_le.trans ((Nat.mul_le_mul E.natDegree_P_le hd1).trans (Nat.mul_one _).le)

@[simp]
theorem scaleXUnit_Q (E : HyperellipticWeierstrass R g) (a : Rˣ) :
    (E.scaleXUnit a).Q = E.Q.comp (C (a : R) * X) := by
  rfl

@[simp]
theorem scaleXUnit_P (E : HyperellipticWeierstrass R g) (a : Rˣ) :
    (E.scaleXUnit a).P = E.P.comp (C (a : R) * X) := by
  rfl

theorem discr_scaleXUnit (E : HyperellipticWeierstrass R g) (a : Rˣ) :
    (E.scaleXUnit a).discr = (a : R) ^ (2 * (g + 1) * (2 * g + 1)) * E.discr := by
  have h := hyperellipticDiscr_scaleXY (a : R) 1 E.natDegree_Q_le E.natDegree_P_le
    (E.scaleXUnit a).natDegree_Q_le (E.scaleXUnit a).natDegree_P_le
    (by simp) (by simp)
  rwa [one_pow, one_mul, ← discr_def, ← discr_def] at h

/-- Unit $y$-coordinate scaling $y = u y_1$ (`u : Rˣ`, sending $(Q, P)$ to
$(u^{-1} Q, u^{-2} P)$) on `HyperellipticWeierstrass R g`. -/
noncomputable def scaleYUnit (E : HyperellipticWeierstrass R g) (u : Rˣ) :
    HyperellipticWeierstrass R g where
  Q := C (↑u⁻¹ : R) * E.Q
  P := C ((↑u⁻¹ : R) ^ 2) * E.P
  natDegree_Q_le := (natDegree_C_mul_le _ _).trans E.natDegree_Q_le
  natDegree_P_le := (natDegree_C_mul_le _ _).trans E.natDegree_P_le

@[simp]
theorem scaleYUnit_Q (E : HyperellipticWeierstrass R g) (u : Rˣ) :
    (E.scaleYUnit u).Q = C (↑u⁻¹ : R) * E.Q := by
  rfl

@[simp]
theorem scaleYUnit_P (E : HyperellipticWeierstrass R g) (u : Rˣ) :
    (E.scaleYUnit u).P = C ((↑u⁻¹ : R) ^ 2) * E.P := by
  rfl

theorem unit_pow_mul_discr_scaleYUnit (E : HyperellipticWeierstrass R g) (u : Rˣ) :
    (u : R) ^ (4 * (2 * g + 1)) * (E.scaleYUnit u).discr = E.discr := by
  have hQ_rel : E.Q.comp (C 1 * X) = C (u : R) * (E.scaleYUnit u).Q := by
    dsimp [scaleYUnit]
    rw [map_one, one_mul, comp_X, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  have hP_rel : E.P.comp (C 1 * X) = C ((u : R) ^ 2) * (E.scaleYUnit u).P := by
    dsimp [scaleYUnit]
    rw [map_one, one_mul, comp_X, ← mul_assoc, ← map_mul, ← mul_pow, Units.mul_inv, one_pow,
      map_one, one_mul]
  have h := hyperellipticDiscr_scaleXY 1 (u : R) E.natDegree_Q_le E.natDegree_P_le
    (E.scaleYUnit u).natDegree_Q_le (E.scaleYUnit u).natDegree_P_le hQ_rel hP_rel
  rwa [one_pow, one_mul, ← discr_def, ← discr_def] at h

/-- **Integral Weierstrass coordinate equivalence** on `HyperellipticWeierstrass R g`, generated by
$y$-shifts $y \mapsto y + H(x)$ ($\deg H \le g + 1$), $x$-translations $x \mapsto x + c$, unit
scalings $x \mapsto a x$ and $y = u y_1$, and reciprocal chart inversion $(1/x, y / x^{g+1})$. Over
any local ring `R`, this generates all $\mathrm{GL}_2(R)$ Möbius coordinate changes coupled with
integral quadratic generator changes. -/
inductive IntegralEquiv : HyperellipticWeierstrass R g → HyperellipticWeierstrass R g → Prop
  | refl (E : HyperellipticWeierstrass R g) : IntegralEquiv E E
  | symm {E₁ E₂ : HyperellipticWeierstrass R g} : IntegralEquiv E₁ E₂ → IntegralEquiv E₂ E₁
  | trans {E₁ E₂ E₃ : HyperellipticWeierstrass R g} :
      IntegralEquiv E₁ E₂ → IntegralEquiv E₂ E₃ → IntegralEquiv E₁ E₃
  | changeY (E : HyperellipticWeierstrass R g) (H : R[X]) (hH : H.natDegree ≤ g + 1) :
      IntegralEquiv E (E.changeY H hH)
  | translateX (E : HyperellipticWeierstrass R g) (c : R) :
      IntegralEquiv E (E.translateX c)
  | scaleXUnit (E : HyperellipticWeierstrass R g) (a : Rˣ) :
      IntegralEquiv E (E.scaleXUnit a)
  | scaleYUnit (E : HyperellipticWeierstrass R g) (u : Rˣ) :
      IntegralEquiv E (E.scaleYUnit u)
  | atInfinity (E : HyperellipticWeierstrass R g) :
      IntegralEquiv E E.atInfinity

/-- **Chart-invariance of the DVR discriminant valuation**: any two integral-equivalent Weierstrass
equations over a discrete valuation ring `R` have equal additive discriminant valuation
`addVal R E₁.discr = addVal R E₂.discr`. -/
theorem IntegralEquiv.addVal_discr_eq [IsDomain R] [IsDiscreteValuationRing R]
    {E₁ E₂ : HyperellipticWeierstrass R g} (h : E₁.IntegralEquiv E₂) :
    IsDiscreteValuationRing.addVal R E₁.discr = IsDiscreteValuationRing.addVal R E₂.discr := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | changeY E H hH => rw [discr_changeY]
  | translateX E c => rw [discr_translateX]
  | scaleXUnit E a =>
      rw [discr_scaleXUnit, IsDiscreteValuationRing.addVal_mul, ← Units.val_pow_eq_pow_val,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit, zero_add]
  | scaleYUnit E u =>
      have hu := congrArg (IsDiscreteValuationRing.addVal R) (E.unit_pow_mul_discr_scaleYUnit u)
      rw [IsDiscreteValuationRing.addVal_mul, ← Units.val_pow_eq_pow_val,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit, zero_add] at hu
      exact hu.symm
  | atInfinity E => rw [discr_atInfinity]

/-- Integral equivalence preserves nonvanishing of the discriminant over any domain `R`. -/
theorem IntegralEquiv.discr_ne_zero_iff [IsDomain R] {E₁ E₂ : HyperellipticWeierstrass R g}
    (h : E₁.IntegralEquiv E₂) : E₁.discr ≠ 0 ↔ E₂.discr ≠ 0 := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | changeY E H hH => rw [discr_changeY]
  | translateX E c => rw [discr_translateX]
  | scaleXUnit E a =>
      rw [discr_scaleXUnit]
      exact ⟨fun h0 ↦ mul_ne_zero (pow_ne_zero _ a.ne_zero) h0,
        fun h0 hE ↦ h0 (by rw [hE, mul_zero])⟩
  | scaleYUnit E u =>
      have hu := E.unit_pow_mul_discr_scaleYUnit u
      refine ⟨fun h0 hE2 ↦ h0 ?_, fun h0 hE1 ↦ h0 ?_⟩
      · rw [← hu, hE2, mul_zero]
      · rw [hE1] at hu
        exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ u.ne_zero)
  | atInfinity E => rw [discr_atInfinity]

/-- Defining monic quadratic polynomial $Y^2 + Q(X) Y - P(X) \in R[X][Y]$ of `E`. -/
@[expose] noncomputable def quadraticPoly (E : HyperellipticWeierstrass R g) : R[X][X] :=
  X ^ 2 + C E.Q * X - C E.P

theorem quadraticPoly_def (E : HyperellipticWeierstrass R g) :
    E.quadraticPoly = X ^ 2 + C E.Q * X - C E.P :=
  rfl

theorem monic_quadraticPoly [Nontrivial R] (E : HyperellipticWeierstrass R g) :
    E.quadraticPoly.Monic := by
  have hlt1 : (C E.Q * X : R[X][X]).degree < (X ^ 2 : R[X][X]).degree := by
    rw [degree_X_pow]
    calc
      (C E.Q * X : R[X][X]).degree ≤ (C E.Q : R[X][X]).degree + (X : R[X][X]).degree :=
        degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
      _ < (2 : ℕ) := by decide
  have hm1 : (X ^ 2 + C E.Q * X : R[X][X]).Monic := (monic_X_pow 2).add_of_left hlt1
  have hdeg1 : (X ^ 2 + C E.Q * X : R[X][X]).degree = (2 : ℕ) := by
    rw [degree_eq_natDegree hm1.ne_zero, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_X_pow]
    · calc
        (C E.Q * X : R[X][X]).natDegree ≤
            (C E.Q : R[X][X]).natDegree + (X : R[X][X]).natDegree :=
          natDegree_mul_le
        _ ≤ 0 + 1 := by simp [natDegree_C]
        _ < (X ^ 2 : R[X][X]).natDegree := by rw [natDegree_X_pow]; omega
  have hlt2 : (C E.P : R[X][X]).degree < (X ^ 2 + C E.Q * X : R[X][X]).degree := by
    rw [hdeg1]
    exact degree_C_le.trans_lt (by decide)
  exact hm1.sub_of_left hlt2

theorem natDegree_quadraticPoly [Nontrivial R] (E : HyperellipticWeierstrass R g) :
    E.quadraticPoly.natDegree = 2 := by
  have h1 : (C E.Q * X : R[X][X]).natDegree < (X ^ 2 : R[X][X]).natDegree := by
    calc
      (C E.Q * X : R[X][X]).natDegree ≤
          (C E.Q : R[X][X]).natDegree + (X : R[X][X]).natDegree :=
        natDegree_mul_le
      _ ≤ 0 + 1 := by simp [natDegree_C]
      _ < (X ^ 2 : R[X][X]).natDegree := by rw [natDegree_X_pow]; omega
  have hdeg1 : (X ^ 2 + C E.Q * X : R[X][X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have h2 : (C E.P : R[X][X]).natDegree < (X ^ 2 + C E.Q * X : R[X][X]).natDegree := by
    rw [hdeg1, natDegree_C]
    omega
  rw [quadraticPoly_def, natDegree_sub_eq_left_of_natDegree_lt h2, hdeg1]

/-- Coordinate ring $R[X][Y] / (Y^2 + Q(X) Y - P(X))$ of the affine Weierstrass chart of `E`. -/
abbrev affineRing (E : HyperellipticWeierstrass R g) : Type u :=
  AdjoinRoot E.quadraticPoly

/-- Affine Weierstrass scheme $\mathrm{Spec}(R[X][Y] / (Y^2 + Q(X) Y - P(X)))$. -/
@[expose] noncomputable def affineScheme (E : HyperellipticWeierstrass R g) : Scheme.{u} :=
  Spec (.of E.affineRing)

/-- Canonical finite projection $\mathrm{Spec}(R[X][Y]/(Y^2 + Q Y - P)) \to
\mathrm{Spec}(R[X])$ to the affine line over `R`. -/
@[expose] noncomputable def affineToLine (E : HyperellipticWeierstrass R g) :
    E.affineScheme ⟶ Spec (.of R[X]) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of E.quadraticPoly))

private theorem affineRing_basis_decomp [Nontrivial R]
    (E : HyperellipticWeierstrass R g) (z : E.affineRing) :
    let pb := AdjoinRoot.powerBasis' E.monic_quadraticPoly
    let i0 : Fin pb.dim := ⟨0, by rw [AdjoinRoot.powerBasis'_dim, E.natDegree_quadraticPoly]; omega⟩
    let i1 : Fin pb.dim := ⟨1, by rw [AdjoinRoot.powerBasis'_dim, E.natDegree_quadraticPoly]; omega⟩
    z = AdjoinRoot.of E.quadraticPoly (pb.basis.repr z i0) +
      AdjoinRoot.of E.quadraticPoly (pb.basis.repr z i1) * AdjoinRoot.root E.quadraticPoly := by
  intro pb i0 i1
  have hdim : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis'_dim, E.natDegree_quadraticPoly]
  have hsum : z = ∑ i : Fin pb.dim, pb.basis.repr z i • pb.basis i :=
    (pb.basis.sum_repr z).symm
  let e : Fin 2 ≃ Fin pb.dim := finCongr hdim.symm
  rw [← Equiv.sum_comp e] at hsum
  simp only [Fin.sum_univ_two, e, finCongr_apply] at hsum
  have hb0 : pb.basis (Fin.cast hdim.symm 0) = 1 := by
    rw [pb.basis_eq_pow]
    simp
  have hb1 : pb.basis (Fin.cast hdim.symm 1) = AdjoinRoot.root E.quadraticPoly := by
    rw [pb.basis_eq_pow]
    have hgen : pb.gen = AdjoinRoot.root E.quadraticPoly := AdjoinRoot.powerBasis'_gen _
    rw [hgen]
    simp
  have hc0 : (Fin.cast hdim.symm 0 : Fin pb.dim) = i0 := rfl
  have hc1 : (Fin.cast hdim.symm 1 : Fin pb.dim) = i1 := rfl
  rw [hc0] at hb0
  rw [hc1] at hb1
  rw [hc0, hc1, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one,
    AdjoinRoot.algebraMap_eq] at hsum
  exact hsum

private theorem affineRing_linear_eq_zero [Nontrivial R]
    (E : HyperellipticWeierstrass R g) {a b : R[X]}
    (h : AdjoinRoot.of E.quadraticPoly b +
      AdjoinRoot.of E.quadraticPoly a * AdjoinRoot.root E.quadraticPoly = 0) :
    b = 0 ∧ a = 0 := by
  let pb := AdjoinRoot.powerBasis' E.monic_quadraticPoly
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis'_dim, E.natDegree_quadraticPoly]
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  have hb0 : pb.basis i0 = 1 := by rw [pb.basis_eq_pow]; simp [i0]
  have hb1 : pb.basis i1 = AdjoinRoot.root E.quadraticPoly := by
    rw [pb.basis_eq_pow]
    have hgen : pb.gen = AdjoinRoot.root E.quadraticPoly := AdjoinRoot.powerBasis'_gen _
    rw [hgen]
    simp [i1]
  have hvec : (b • pb.basis i0 + a • pb.basis i1 : E.affineRing) = 0 := by
    rwa [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]
  have h0 := congrArg (fun x ↦ pb.basis.repr x i0) hvec
  have h1 := congrArg (fun x ↦ pb.basis.repr x i1) hvec
  simp only [map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show i1 ≠ i0 by simp [i0, i1, Fin.ext_iff]),
    Finsupp.single_eq_of_ne (show i0 ≠ i1 by simp [i0, i1, Fin.ext_iff]),
    mul_one, mul_zero, add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

private theorem root_sq_affineRing (E : HyperellipticWeierstrass R g) :
    AdjoinRoot.root E.quadraticPoly ^ 2 =
      AdjoinRoot.of E.quadraticPoly E.P -
        AdjoinRoot.of E.quadraticPoly E.Q * AdjoinRoot.root E.quadraticPoly := by
  have hev := AdjoinRoot.eval₂_root E.quadraticPoly
  rw [quadraticPoly_def, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C,
    eval₂_X, eval₂_C] at hev
  exact eq_sub_of_add_eq (eq_of_sub_eq_zero hev)

/-- Over an integral domain `R`, any `R[X]`-algebra equivalence between the affine Weierstrass
coordinate rings of `E₁` and `E₂` witnesses `E₁.IntegralEquiv E₂`. -/
theorem IntegralEquiv.of_affineRingAlgEquiv [IsDomain R]
    {E₁ E₂ : HyperellipticWeierstrass R g} (φ : E₁.affineRing ≃ₐ[R[X]] E₂.affineRing) :
    E₁.IntegralEquiv E₂ := by
  let pb₁ := AdjoinRoot.powerBasis' E₁.monic_quadraticPoly
  let pb₂ := AdjoinRoot.powerBasis' E₂.monic_quadraticPoly
  have hdim₁ : pb₁.dim = 2 := by rw [AdjoinRoot.powerBasis'_dim, E₁.natDegree_quadraticPoly]
  have hdim₂ : pb₂.dim = 2 := by rw [AdjoinRoot.powerBasis'_dim, E₂.natDegree_quadraticPoly]
  let A : R[X] := pb₂.basis.repr (φ (AdjoinRoot.root E₁.quadraticPoly)) ⟨1, by omega⟩
  let B : R[X] := pb₂.basis.repr (φ (AdjoinRoot.root E₁.quadraticPoly)) ⟨0, by omega⟩
  have hφ_root : φ (AdjoinRoot.root E₁.quadraticPoly) =
      AdjoinRoot.of E₂.quadraticPoly B +
        AdjoinRoot.of E₂.quadraticPoly A * AdjoinRoot.root E₂.quadraticPoly :=
    affineRing_basis_decomp E₂ (φ (AdjoinRoot.root E₁.quadraticPoly))
  let A' : R[X] := pb₁.basis.repr (φ.symm (AdjoinRoot.root E₂.quadraticPoly)) ⟨1, by omega⟩
  let B' : R[X] := pb₁.basis.repr (φ.symm (AdjoinRoot.root E₂.quadraticPoly)) ⟨0, by omega⟩
  have hφs_root : φ.symm (AdjoinRoot.root E₂.quadraticPoly) =
      AdjoinRoot.of E₁.quadraticPoly B' +
        AdjoinRoot.of E₁.quadraticPoly A' * AdjoinRoot.root E₁.quadraticPoly :=
    affineRing_basis_decomp E₁ (φ.symm (AdjoinRoot.root E₂.quadraticPoly))
  have hcomp : AdjoinRoot.of E₂.quadraticPoly (B' + A' * B - 0) +
      AdjoinRoot.of E₂.quadraticPoly (A' * A - 1) * AdjoinRoot.root E₂.quadraticPoly = 0 := by
    have h0 := congrArg φ hφs_root
    rw [AlgEquiv.apply_symm_apply, map_add, map_mul] at h0
    have hcomm (r : R[X]) : φ (AdjoinRoot.of E₁.quadraticPoly r) =
        AdjoinRoot.of E₂.quadraticPoly r := by
      rw [← AdjoinRoot.algebraMap_eq E₁.quadraticPoly, ← AdjoinRoot.algebraMap_eq E₂.quadraticPoly]
      exact φ.commutes r
    rw [hcomm B', hcomm A', hφ_root] at h0
    rw [sub_zero, map_add, map_mul, map_sub, map_mul, map_one]
    linear_combination -h0
  obtain ⟨_, hAA'⟩ := affineRing_linear_eq_zero E₂ hcomp
  have hA_unit : IsUnit A :=
    isUnit_iff_exists.mpr ⟨A', mul_comm A A' ▸ sub_eq_zero.mp hAA', sub_eq_zero.mp hAA'⟩
  obtain ⟨u₀, hu₀, hCu₀⟩ := Polynomial.isUnit_iff.mp hA_unit
  let u : Rˣ := hu₀.unit
  have hA_eq : A = C (u : R) := hCu₀.symm
  have hsq₁ : AdjoinRoot.root E₁.quadraticPoly ^ 2 +
      AdjoinRoot.of E₁.quadraticPoly E₁.Q * AdjoinRoot.root E₁.quadraticPoly -
        AdjoinRoot.of E₁.quadraticPoly E₁.P = 0 := by
    rw [root_sq_affineRing]; ring
  have hsq₂ := congrArg φ hsq₁
  have hcomm (r : R[X]) : φ (AdjoinRoot.of E₁.quadraticPoly r) =
      AdjoinRoot.of E₂.quadraticPoly r := by
    rw [← AdjoinRoot.algebraMap_eq E₁.quadraticPoly, ← AdjoinRoot.algebraMap_eq E₂.quadraticPoly]
    exact φ.commutes r
  rw [map_sub, map_add, map_pow, map_mul, hcomm E₁.Q, hcomm E₁.P, map_zero,
    hφ_root, hA_eq] at hsq₂
  have hlin : AdjoinRoot.of E₂.quadraticPoly
        (B ^ 2 + E₁.Q * B - E₁.P + C ((u : R) ^ 2) * E₂.P) +
      AdjoinRoot.of E₂.quadraticPoly
        (C (u : R) * (2 * B + E₁.Q - C (u : R) * E₂.Q)) *
          AdjoinRoot.root E₂.quadraticPoly = 0 := by
    have hr2 := root_sq_affineRing E₂
    have h1 := hsq₂
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at h1 ⊢
    linear_combination h1 - AdjoinRoot.of E₂.quadraticPoly (C (u : R)) ^ 2 * hr2
  obtain ⟨hP_rel, hQ_rel⟩ := affineRing_linear_eq_zero E₂ hlin
  have hu_ne : (C (u : R) : R[X]) ≠ 0 := C_ne_zero.mpr u.ne_zero
  have hQ_eq0 : 2 * B + E₁.Q - C (u : R) * E₂.Q = 0 :=
    (mul_eq_zero.mp hQ_rel).resolve_left hu_ne
  have hQ_eq : E₂.Q = C (↑u⁻¹ : R) * (E₁.Q - 2 * (-B)) := by
    have h1 : C (u : R) * E₂.Q = E₁.Q - 2 * (-B) := by linear_combination -hQ_eq0
    calc
      E₂.Q = C (↑u⁻¹ : R) * (C (u : R) * E₂.Q) := by
        rw [← mul_assoc, ← C_mul, Units.inv_mul, map_one, one_mul]
      _ = C (↑u⁻¹ : R) * (E₁.Q - 2 * (-B)) := by rw [h1]
  have hP_eq : E₂.P = C ((↑u⁻¹ : R) ^ 2) * (E₁.P + E₁.Q * (-B) - (-B) ^ 2) := by
    have h1 : C ((u : R) ^ 2) * E₂.P = E₁.P + E₁.Q * (-B) - (-B) ^ 2 := by
      linear_combination hP_rel
    calc
      E₂.P = C ((↑u⁻¹ : R) ^ 2) * (C ((u : R) ^ 2) * E₂.P) := by
        rw [← mul_assoc, ← C_mul, ← mul_pow, Units.inv_mul, one_pow, map_one, one_mul]
      _ = C ((↑u⁻¹ : R) ^ 2) * (E₁.P + E₁.Q * (-B) - (-B) ^ 2) := by rw [h1]
  have hB_deg : (-B).natDegree ≤ g + 1 := by
    rw [natDegree_neg]
    by_contra hgt
    push Not at hgt
    have hB_ne : B ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have hB2_deg : (B ^ 2).natDegree = 2 * B.natDegree := by
      rw [sq, natDegree_mul hB_ne hB_ne]; omega
    have hB2_eq : B ^ 2 = E₁.P - E₁.Q * B - C ((u : R) ^ 2) * E₂.P := by
      linear_combination hP_rel
    have hQB_deg : (E₁.Q * B).natDegree < 2 * B.natDegree := by
      refine natDegree_mul_le.trans_lt ?_
      have := E₁.natDegree_Q_le
      omega
    have hP1_deg : E₁.P.natDegree < 2 * B.natDegree := by
      have := E₁.natDegree_P_le
      omega
    have hP2_deg : (C ((u : R) ^ 2) * E₂.P).natDegree < 2 * B.natDegree := by
      refine (natDegree_C_mul_le _ _).trans_lt ?_
      have := E₂.natDegree_P_le
      omega
    have hRHS_deg : (E₁.P - E₁.Q * B - C ((u : R) ^ 2) * E₂.P).natDegree < 2 * B.natDegree :=
      (natDegree_sub_le _ _).trans_lt
        (max_lt ((natDegree_sub_le _ _).trans_lt (max_lt hP1_deg hQB_deg)) hP2_deg)
    rw [← hB2_eq, hB2_deg] at hRHS_deg
    exact lt_irrefl _ hRHS_deg
  have hE₂ : E₂ = (E₁.changeY (-B) hB_deg).scaleYUnit u := by
    ext1
    · simp [scaleYUnit_Q, changeY_Q, hQ_eq]
    · simp [scaleYUnit_P, changeY_P, hP_eq]
  rw [hE₂]
  exact (IntegralEquiv.changeY E₁ (-B) hB_deg).trans
    (IntegralEquiv.scaleYUnit (E₁.changeY (-B) hB_deg) u)

end IntegralEquivAndAffine

end HyperellipticWeierstrass

/-- A **hyperelliptic curve of genus $g \ge 1$ equipped with its degree-$2$ quotient** over a field
`K` (encompassing both elliptic curves $g = 1$ with a fixed Weierstrass involution and curves of
genus $g \ge 2$ with their canonical hyperelliptic involution): a smooth proper geometrically
connected curve $C \to \mathrm{Spec} K$ of genus `g`, a nontrivial involution
$\sigma : C \xrightarrow{\sim} C$ over $K$, and a $\sigma$-invariant finite dominant degree-$2$
morphism $\pi_C : C \to \mathbb{P}^1_K$ over $K$. -/
structure HyperellipticQuotientCurve (K : Type u) [Field K] (g : ℕ) where
  /-- The underlying scheme $C$. -/
  curve : Scheme.{u}
  /-- Structure morphism $C \to \mathrm{Spec} K$. -/
  toSpecK : curve ⟶ Spec (.of K)
  /-- Positive genus $g \ge 1$. -/
  genus_pos : 1 ≤ g
  /-- $C \to \mathrm{Spec} K$ is a smooth proper geometrically connected curve family. -/
  smoothProper : SmoothProperCurveFamily toSpecK
  /-- $C$ has cohomological genus `g` over `K`. -/
  genus_eq :
    let _ : curve.Over (Spec (.of K)) := ⟨toSpecK⟩
    have : IsProper (curve ↘ Spec (.of K)) :=
      SmoothProperCurveFamily.toIsProper (f := toSpecK)
    have : SmoothOfRelativeDimension 1 (curve ↘ Spec (.of K)) :=
      SmoothProperCurveFamily.toSmoothOfRelativeDimension (f := toSpecK)
    have : IsIntegral curve := SmoothProperCurveFamily.isIntegral toSpecK
    let _ : ConnectedSpace curve := inferInstance
    let _ : FiniteDimensional K
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial curve).obj 1) :=
      TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_trivial_of_smooth K curve
    curve.genus K = g
  /-- Hyperelliptic involution $\sigma : C \xrightarrow{\sim} C$. -/
  involution : curve ≅ curve
  /-- $\sigma$ is a $K$-morphism. -/
  involution_over : involution.hom ≫ toSpecK = toSpecK
  /-- $\sigma^2 = \mathrm{id}_C$. -/
  involution_sq : involution.hom ≫ involution.hom = 𝟙 curve
  /-- $\sigma$ is nontrivial ($\sigma \neq \mathrm{id}_C$). -/
  involution_ne_refl : involution ≠ Iso.refl curve
  /-- Quotient projection $\pi_C : C \to \mathbb{P}^1_K$. -/
  quotientProj : curve ⟶ projectiveLine K
  /-- $\pi_C$ is a $K$-morphism. -/
  quotientProj_over : quotientProj ≫ (projectiveLine K ↘ Spec (.of K)) = toSpecK
  /-- $\pi_C \circ \sigma = \pi_C$. -/
  involution_quotientProj : involution.hom ≫ quotientProj = quotientProj
  /-- $\pi_C$ is a finite morphism. -/
  isFinite_quotientProj : IsFinite quotientProj
  /-- $\pi_C$ is a dominant morphism. -/
  isDominant_quotientProj : IsDominant quotientProj
  /-- $\pi_C$ has function-field degree $2$ ($[K(C) : \pi_C^* K(\mathbb{P}^1_K)] = 2$). -/
  quotientProj_degree_eq_two :
    let _ : curve.Over (Spec (.of K)) := ⟨toSpecK⟩
    let _ : IsIntegral curve := SmoothProperCurveFamily.isIntegral toSpecK
    let _ : IsIntegral (projectiveLine K) := inferInstance
    let _ : Scheme.Hom.IsOver quotientProj (Spec (.of K)) := ⟨quotientProj_over⟩
    let _ := isDominant_quotientProj
    Module.finrank (quotientProj.functionFieldAlgHom K).fieldRange curve.functionField = 2

section ModelsOverDVR

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {g : ℕ}

/-- A model `Z` of $\mathbb{P}^1_K$ over `R` is a **smooth $\mathbb{P}^1_R$-model** if it is proper
and smooth of relative dimension `1` over $\mathrm{Spec} R$. -/
@[expose] def IsSmoothP1Model
    (Z : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K))) : Prop :=
  Z.IsProper ∧ SmoothOfRelativeDimension 1 Z.toBase

theorem isSmoothP1Model_def
    (Z : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K))) :
    IsSmoothP1Model Z = (Z.IsProper ∧ SmoothOfRelativeDimension 1 Z.toBase) :=
  rfl

/-- `TauCeti.Model.projectiveLine R K` is a smooth $\mathbb{P}^1_R$-model. -/
theorem isSmoothP1Model_projectiveLine :
    IsSmoothP1Model (TauCeti.Model.projectiveLine R K) :=
  ⟨TauCeti.Model.isProper_projectiveLine R K,
    TauCeti.Model.smoothOfRelativeDimension_projectiveLine R K⟩

/-- Every smooth $\mathbb{P}^1_R$-model is a regular proper model. -/
theorem IsSmoothP1Model.isRegularProperModel
    {Z : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K))}
    (hZ : IsSmoothP1Model Z) : IsRegularProperModel Z := by
  have : Smooth Z.toBase := hZ.2.smooth
  exact isRegularProperModel_of_smooth Z hZ.1

/-- An **affine coordinate chart** on a smooth $\mathbb{P}^1_R$-model `Z` is an open immersion
$\iota_Z : \mathrm{Spec} R[X] \hookrightarrow Z$ over $\mathrm{Spec} R$. -/
@[expose] def IsCoordinateChart
    (Z : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K)))
    (ιZ : Spec (.of R[X]) ⟶ Z.total) : Prop :=
  IsSmoothP1Model Z ∧ IsOpenImmersion ιZ ∧
    ιZ ≫ Z.toBase = Spec.map (CommRingCat.ofHom _root_.Polynomial.C)

/-- Scheme-theoretic **Weierstrass chart presentation** of a model `W` of `H` over `R`: `W` is a
flat proper integral model admitting a finite surjective projection `proj` onto a smooth
$\mathbb{P}^1_R$-model `Z` extending `H.quotientProj` on the generic fiber, invariant under an
involution `σW` of `W` extending `H.involution` on the generic fiber, and over the affine
coordinate chart `ιZ` of `Z`, `proj` pulls back to the affine Weierstrass scheme of
`E : HyperellipticWeierstrass R g` with `E.discr ≠ 0`. -/
@[expose] def HasWeierstrassChart (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK)
    (Z : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K)))
    (proj : W.total ⟶ Z.total) (ιZ : Spec (.of R[X]) ⟶ Z.total)
    (E : HyperellipticWeierstrass R g) : Prop :=
  W.IsProper ∧
    IsIntegral W.total ∧
    IsCoordinateChart Z ιZ ∧
    IsFinite proj ∧
    Function.Surjective proj.base ∧
    proj ≫ Z.toBase = W.toBase ∧
    W.genericι ≫ proj = H.quotientProj ≫ Z.genericι ∧
    (∃ σW : W.total ≅ W.total,
      σW.hom ≫ W.toBase = W.toBase ∧
      σW.hom ≫ σW.hom = 𝟙 W.total ∧
      σW.hom ≫ proj = proj ∧
      W.genericι ≫ σW.hom = H.involution.hom ≫ W.genericι) ∧
    E.discr ≠ 0 ∧
    ∃ chartOpen : E.affineScheme ⟶ W.total,
      IsOpenImmersion chartOpen ∧ IsPullback chartOpen E.affineToLine proj ιZ

/-- Any Weierstrass-chart involution `σW` of `W` extending `H.involution` is nontrivial. -/
theorem HasWeierstrassChart.involution_ne_refl {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} {σW : W.total ≅ W.total}
    (hgen : W.genericι ≫ σW.hom = H.involution.hom ≫ W.genericι) :
    σW ≠ Iso.refl W.total := by
  intro hrefl
  have hid : σW.hom = 𝟙 W.total := congrArg Iso.hom hrefl
  rw [hid, Category.comp_id] at hgen
  have : IsOpenImmersion W.genericι := TauCeti.Model.isOpenImmersion_genericι W
  have hhom : 𝟙 H.curve = H.involution.hom :=
    (cancel_mono W.genericι).mp ((Category.id_comp W.genericι).trans hgen)
  exact H.involution_ne_refl (Iso.ext hhom.symm)

/-- On a proper model `W` of `H`, any two model projections `proj₁ : W → Z₁` and `proj₂ : W → Z₂`
extending `H.quotientProj` commute with any model isomorphism `eZ : Z₁ ≅ Z₂`. -/
theorem HasWeierstrassChart.proj_comp_eq {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK}
    {Z₁ Z₂ : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K))}
    (hZ₂ : Z₂.IsProper)
    {proj₁ : W.total ⟶ Z₁.total} {proj₂ : W.total ⟶ Z₂.total}
    (hbase₁ : proj₁ ≫ Z₁.toBase = W.toBase) (hbase₂ : proj₂ ≫ Z₂.toBase = W.toBase)
    (hgen₁ : W.genericι ≫ proj₁ = H.quotientProj ≫ Z₁.genericι)
    (hgen₂ : W.genericι ≫ proj₂ = H.quotientProj ≫ Z₂.genericι)
    (eZ : Z₁ ≅ Z₂) :
    proj₁ ≫ eZ.hom.hom = proj₂ := by
  have : Flat W.toBase := W.flat
  have : IsSeparated Z₂.toBase := hZ₂.toIsSeparated
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hbase : (proj₁ ≫ eZ.hom.hom) ≫ Z₂.toBase = proj₂ ≫ Z₂.toBase := by
    rw [Category.assoc, eZ.hom.overBase, hbase₁, hbase₂]
  have hgenW : W.genericι ≫ (proj₁ ≫ eZ.hom.hom) = W.genericι ≫ proj₂ := by
    rw [← Category.assoc, hgen₁, Category.assoc, TauCeti.Model.genericι_hom, hgen₂]
  have hgenι : TauCeti.genericFiberι R K W.toBase ≫ (proj₁ ≫ eZ.hom.hom) =
      TauCeti.genericFiberι R K W.toBase ≫ proj₂ := by
    rw [← TauCeti.Model.genericFiberIso_hom_left_genericι, Category.assoc, Category.assoc, hgenW]
  exact TauCeti.ext_of_genericFiberι_eq R K hRK W.toBase Z₂.toBase hbase hgenι

private theorem spec_preimage_comp_specMap {A B C : CommRingCat.{u}}
    (f : Spec A ⟶ Spec B) (g : C ⟶ B) (h : C ⟶ A) (heq : f ≫ Spec.map g = Spec.map h) :
    g ≫ (Scheme.Spec.preimage (X := Opposite.op A) (Y := Opposite.op B) f).unop = h := by
  have h0 := congrArg
    (fun k : Spec A ⟶ Spec C ↦ (Scheme.Spec.preimage (X := Opposite.op A)
      (Y := Opposite.op C) k).unop) heq
  rw [Scheme.Spec.preimage_comp (X := Opposite.op A) (Y := Opposite.op B) (Z := Opposite.op C),
    unop_comp] at h0
  have hg : (Scheme.Spec.preimage (Spec.map g)).unop = g :=
    congrArg Quiver.Hom.unop
      (Scheme.Spec.preimage_map (X := Opposite.op B) (Y := Opposite.op C) g.op)
  have hh : (Scheme.Spec.preimage (Spec.map h)).unop = h :=
    congrArg Quiver.Hom.unop
      (Scheme.Spec.preimage_map (X := Opposite.op A) (Y := Opposite.op C) h.op)
  simpa [hg, hh] using h0

/-- **Same-chart uniqueness**: any two Weierstrass equations `E₁, E₂` presenting the same
coordinate chart `(Z, proj, ιZ)` of `W` are `IntegralEquiv`-equivalent. -/
theorem HasWeierstrassChart.integralEquiv_of_same_chart {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK}
    {Z : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K))}
    {proj : W.total ⟶ Z.total} {ιZ : Spec (.of R[X]) ⟶ Z.total}
    {E₁ E₂ : HyperellipticWeierstrass R g}
    (h₁ : HasWeierstrassChart H W Z proj ιZ E₁)
    (h₂ : HasWeierstrassChart H W Z proj ιZ E₂) :
    E₁.IntegralEquiv E₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, chart₁, _, hpb₁⟩ := h₁
  obtain ⟨_, _, _, _, _, _, _, _, _, chart₂, _, hpb₂⟩ := h₂
  let iso : E₁.affineScheme ≅ E₂.affineScheme :=
    hpb₁.isoPullback.trans hpb₂.isoPullback.symm
  have hiso_comm : iso.hom ≫ E₂.affineToLine = E₁.affineToLine := by
    simp [iso]
  let ringIso : CommRingCat.of E₂.affineRing ≅ CommRingCat.of E₁.affineRing :=
    (Scheme.Spec.preimageIso iso).unop
  let equivRing : E₂.affineRing ≃+* E₁.affineRing := ringIso.commRingCatIsoToRingEquiv
  have hcomm_of :
      (AdjoinRoot.of E₁.quadraticPoly) =
        equivRing.toRingHom.comp (AdjoinRoot.of E₂.quadraticPoly) := by
    have hhom := spec_preimage_comp_specMap (A := .of E₁.affineRing) (B := .of E₂.affineRing)
      (C := .of R[X]) iso.hom (CommRingCat.ofHom (AdjoinRoot.of E₂.quadraticPoly))
      (CommRingCat.ofHom (AdjoinRoot.of E₁.quadraticPoly)) hiso_comm
    exact (congrArg CommRingCat.Hom.hom hhom).symm
  let ψ : E₁.affineRing ≃ₐ[R[X]] E₂.affineRing :=
    { equivRing.symm with
      commutes' := fun r ↦ by
        change equivRing.symm (AdjoinRoot.of E₁.quadraticPoly r) = AdjoinRoot.of E₂.quadraticPoly r
        rw [hcomm_of, RingHom.comp_apply]
        exact equivRing.symm_apply_apply _ }
  exact HyperellipticWeierstrass.IntegralEquiv.of_affineRingAlgEquiv ψ

/-- **Chart-isomorphism uniqueness**: if two charts `(Z₁, proj₁, ιZ₁, E₁)` and
`(Z₂, proj₂, ιZ₂, E₂)` of `W` are related by a model isomorphism `eZ : Z₁ ≅ Z₂` and an
`R`-automorphism `τ` of `Spec R[X]`, then `E₁.IntegralEquiv E₂`. -/
theorem HasWeierstrassChart.integralEquiv_of_chartIso {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK}
    {Z₁ Z₂ : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K))}
    {proj₁ : W.total ⟶ Z₁.total} {proj₂ : W.total ⟶ Z₂.total}
    {ιZ₁ : Spec (.of R[X]) ⟶ Z₁.total} {ιZ₂ : Spec (.of R[X]) ⟶ Z₂.total}
    {E₁ E₂ : HyperellipticWeierstrass R g}
    (h₁ : HasWeierstrassChart H W Z₁ proj₁ ιZ₁ E₁)
    (h₂ : HasWeierstrassChart H W Z₂ proj₂ ιZ₂ E₂)
    (eZ : Z₁ ≅ Z₂) (τ : Spec (.of R[X]) ≅ Spec (.of R[X]))
    (hτ_over : τ.hom ≫ Spec.map (CommRingCat.ofHom _root_.Polynomial.C) =
      Spec.map (CommRingCat.ofHom _root_.Polynomial.C))
    (hchart : τ.hom ≫ ιZ₁ ≫ eZ.hom.hom = ιZ₂) :
    E₁.IntegralEquiv E₂ := by
  obtain ⟨_, _, hι₁, _, _, hbase₁, hgen₁, _, _, chart₁, _, hpb₁⟩ := h₁
  obtain ⟨_, _, hι₂, _, _, hbase₂, hgen₂, _, _, chart₂, _, hpb₂⟩ := h₂
  have hproj : proj₁ ≫ eZ.hom.hom = proj₂ :=
    HasWeierstrassChart.proj_comp_eq hι₂.1.1 hbase₁ hbase₂ hgen₁ hgen₂ eZ
  let ringIso : CommRingCat.of R[X] ≅ CommRingCat.of R[X] :=
    (Scheme.Spec.preimageIso τ).unop
  let ψRing : R[X] ≃+* R[X] := ringIso.commRingCatIsoToRingEquiv
  have hψ_C : ∀ r : R, ψRing (C r) = C r := by
    have hhom := spec_preimage_comp_specMap (A := .of R[X]) (B := .of R[X]) (C := .of R)
      τ.hom (CommRingCat.ofHom C) (CommRingCat.ofHom C) hτ_over
    intro r
    exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of R[X] ↦ f.hom r) hhom
  let ψ : R[X] ≃ₐ[R] R[X] :=
    { ψRing with commutes' := hψ_C }
  let p : R[X] := ψ X
  let q : R[X] := ψ.symm X
  have hψ_comp (f : R[X]) : ψ f = f.comp p := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂, add_comp]
    | monomial n r =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, ← Polynomial.algebraMap_eq, AlgEquiv.commutes,
          Polynomial.algebraMap_eq, map_pow, mul_comp, C_comp, pow_comp, X_comp]
  have hψs_comp (f : R[X]) : ψ.symm f = f.comp q := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂, add_comp]
    | monomial n r =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, ← Polynomial.algebraMap_eq, AlgEquiv.commutes,
          Polynomial.algebraMap_eq, map_pow, mul_comp, C_comp, pow_comp, X_comp]
  have hpq : p.comp q = X := by
    rw [← hψs_comp p]
    exact ψ.symm_apply_apply X
  have hp_deg : p.natDegree = 1 := by
    have hdeg := congrArg natDegree hpq
    rw [natDegree_comp, natDegree_X] at hdeg
    exact Nat.eq_one_of_mul_eq_one_right hdeg
  have hq_deg : q.natDegree = 1 := by
    have hdeg := congrArg natDegree hpq
    rw [natDegree_comp, natDegree_X, mul_comm] at hdeg
    exact Nat.eq_one_of_mul_eq_one_right hdeg
  have hlead : p.leadingCoeff * q.leadingCoeff = 1 := by
    have hl := congrArg leadingCoeff hpq
    rw [leadingCoeff_comp (by rw [hq_deg]; omega), hp_deg, pow_one, leadingCoeff_X] at hl
    exact hl
  have ha_unit : IsUnit p.leadingCoeff :=
    isUnit_iff_exists.mpr ⟨q.leadingCoeff, hlead, (mul_comm _ _).trans hlead⟩
  let a : Rˣ := ha_unit.unit
  let c : R := p.coeff 0
  have hp_eq : p = C (a : R) * X + C c := by
    have h := eq_X_add_C_of_natDegree_le_one (le_of_eq hp_deg)
    simpa [a, c, leadingCoeff, hp_deg] using h
  let E₁' : HyperellipticWeierstrass R g := (E₁.translateX c).scaleXUnit a
  have hQ_tr : (E₁.translateX c).Q = taylor c E₁.Q := rfl
  have hP_tr : (E₁.translateX c).P = taylor c E₁.P := rfl
  have hE₁'_Q : E₁'.Q = ψ E₁.Q := by
    rw [hψ_comp, hp_eq, HyperellipticWeierstrass.scaleXUnit_Q, hQ_tr, taylor_apply, comp_assoc]
    simp
  have hE₁'_P : E₁'.P = ψ E₁.P := by
    rw [hψ_comp, hp_eq, HyperellipticWeierstrass.scaleXUnit_P, hP_tr, taylor_apply, comp_assoc]
    simp
  have hquad_map : E₁.quadraticPoly.map ψ.toRingHom = E₁'.quadraticPoly := by
    rw [HyperellipticWeierstrass.quadraticPoly_def, HyperellipticWeierstrass.quadraticPoly_def]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C]
    rw [hE₁'_Q, hE₁'_P]
    rfl
  let Φ : E₁.affineRing →+* E₁'.affineRing :=
    AdjoinRoot.lift ((AdjoinRoot.of E₁'.quadraticPoly).comp ψ.toRingHom)
      (AdjoinRoot.root E₁'.quadraticPoly)
      (by
        rw [← eval₂_map, hquad_map, AdjoinRoot.eval₂_root])
  let Φinv : E₁'.affineRing →+* E₁.affineRing :=
    AdjoinRoot.lift ((AdjoinRoot.of E₁.quadraticPoly).comp ψ.symm.toRingHom)
      (AdjoinRoot.root E₁.quadraticPoly)
      (by
        have hquad_map_inv : E₁'.quadraticPoly.map ψ.symm.toRingHom = E₁.quadraticPoly := by
          rw [← hquad_map, map_map]
          have hid : ψ.symm.toRingHom.comp ψ.toRingHom = RingHom.id _ :=
            RingHom.ext fun x ↦ ψ.symm_apply_apply x
          rw [hid, Polynomial.map_id]
        rw [← eval₂_map, hquad_map_inv, AdjoinRoot.eval₂_root])
  have hΦ_inv : Φinv.comp Φ = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext fun x ↦ by simp [Φ, Φinv, AdjoinRoot.lift_of]
    · simp [Φ, Φinv, AdjoinRoot.lift_root]
  have hΦinv_Φ : Φ.comp Φinv = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext fun x ↦ by simp [Φ, Φinv, AdjoinRoot.lift_of]
    · simp [Φ, Φinv, AdjoinRoot.lift_root]
  let ringEquiv : E₁.affineRing ≃+* E₁'.affineRing :=
    RingEquiv.ofRingHom Φ Φinv hΦinv_Φ hΦ_inv
  let σIso : E₁'.affineScheme ≅ E₁.affineScheme :=
    Scheme.Spec.mapIso ringEquiv.toCommRingCatIso.op
  have hcomm_τ : E₁'.affineToLine ≫ τ.hom = σIso.hom ≫ E₁.affineToLine := by
    have hτ_hom : τ.hom = Spec.map (CommRingCat.ofHom ψ.toRingHom) :=
      (Scheme.Spec.map_preimage τ.hom).symm
    have hring :
        CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom (AdjoinRoot.of E₁'.quadraticPoly) =
          CommRingCat.ofHom (AdjoinRoot.of E₁.quadraticPoly) ≫ CommRingCat.ofHom Φ := by
      refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
      change AdjoinRoot.of E₁'.quadraticPoly (ψ x) = Φ (AdjoinRoot.of E₁.quadraticPoly x)
      simp [Φ, AdjoinRoot.lift_of]
    have hspec := congrArg (fun f ↦ Spec.map f) hring
    rw [Spec.map_comp, Spec.map_comp, ← hτ_hom] at hspec
    exact hspec
  have hpb_top : IsPullback σIso.hom E₁'.affineToLine E₁.affineToLine τ.hom := by
    refine (IsPullback.of_id_fst (f := E₁.affineToLine)).of_iso
      σIso.symm (Iso.refl _) τ.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · calc
        E₁.affineToLine ≫ τ.symm.hom = σIso.symm.hom ≫ σIso.hom ≫ E₁.affineToLine ≫ τ.inv := by
          simp
        _ = σIso.symm.hom ≫ (σIso.hom ≫ E₁.affineToLine) ≫ τ.inv := by
          simp only [Category.assoc]
        _ = σIso.symm.hom ≫ (E₁'.affineToLine ≫ τ.hom) ≫ τ.inv := by
          rw [hcomm_τ]
        _ = σIso.symm.hom ≫ E₁'.affineToLine := by
          simp
    · simp
    · simp
  have hpb_paste : IsPullback (σIso.hom ≫ chart₁) E₁'.affineToLine proj₁ (τ.hom ≫ ιZ₁) :=
    hpb_top.paste_horiz hpb₁
  let eZTotal : Z₁.total ≅ Z₂.total :=
    { hom := eZ.hom.hom
      inv := eZ.inv.hom
      hom_inv_id := by rw [← TauCeti.Model.comp_hom, eZ.hom_inv_id, TauCeti.Model.id_hom]
      inv_hom_id := by rw [← TauCeti.Model.comp_hom, eZ.inv_hom_id, TauCeti.Model.id_hom] }
  have hpb_E₁' : IsPullback ((σIso.hom ≫ chart₁) ≫ 𝟙 W.total) E₁'.affineToLine proj₂ ιZ₂ := by
    refine hpb_paste.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eZTotal ?_ ?_ ?_ ?_
    · simp
    · simp
    · simpa [eZTotal] using hproj
    · simpa [eZTotal] using hchart
  let iso : E₁'.affineScheme ≅ E₂.affineScheme :=
    hpb_E₁'.isoPullback.trans hpb₂.isoPullback.symm
  have hiso_comm : iso.hom ≫ E₂.affineToLine = E₁'.affineToLine := by
    simp [iso]
  let ringIso₂ : CommRingCat.of E₂.affineRing ≅ CommRingCat.of E₁'.affineRing :=
    (Scheme.Spec.preimageIso iso).unop
  let equivRing₂ : E₂.affineRing ≃+* E₁'.affineRing := ringIso₂.commRingCatIsoToRingEquiv
  have hcomm_of₂ :
      (AdjoinRoot.of E₁'.quadraticPoly) =
        equivRing₂.toRingHom.comp (AdjoinRoot.of E₂.quadraticPoly) := by
    have hhom := spec_preimage_comp_specMap (A := .of E₁'.affineRing) (B := .of E₂.affineRing)
      (C := .of R[X]) iso.hom (CommRingCat.ofHom (AdjoinRoot.of E₂.quadraticPoly))
      (CommRingCat.ofHom (AdjoinRoot.of E₁'.quadraticPoly)) hiso_comm
    exact (congrArg CommRingCat.Hom.hom hhom).symm
  let ψ₂ : E₁'.affineRing ≃ₐ[R[X]] E₂.affineRing :=
    { equivRing₂.symm with
      commutes' := fun r ↦ by
        change equivRing₂.symm (AdjoinRoot.of E₁'.quadraticPoly r) =
          AdjoinRoot.of E₂.quadraticPoly r
        rw [hcomm_of₂, RingHom.comp_apply]
        exact equivRing₂.symm_apply_apply _ }
  have heq₁ : E₁.IntegralEquiv E₁' :=
    (HyperellipticWeierstrass.IntegralEquiv.translateX E₁ c).trans
      (HyperellipticWeierstrass.IntegralEquiv.scaleXUnit (E₁.translateX c) a)
  exact heq₁.trans (HyperellipticWeierstrass.IntegralEquiv.of_affineRingAlgEquiv ψ₂)

/-- `HasWeierstrassAtlas H W E` asserts that `E` belongs to the `IntegralEquiv` class of chart
equations of a Weierstrass model `W` of `H` over `R`. -/
@[expose] def HasWeierstrassAtlas (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK)
    (E : HyperellipticWeierstrass R g) : Prop :=
  ∃ Z proj ιZ E₀, HasWeierstrassChart H W Z proj ιZ E₀ ∧ E₀.IntegralEquiv E

/-- **Chart-coherence predicate** for a Weierstrass model `W`: any two chart presentations of `W`
over smooth $\mathbb{P}^1_R$-models yield `IntegralEquiv`-equivalent Weierstrass equations. -/
@[expose] def HasCoherentWeierstrassCharts (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK) : Prop :=
  ∀ Z₁ proj₁ ιZ₁ E₁ Z₂ proj₂ ιZ₂ E₂,
    HasWeierstrassChart H W Z₁ proj₁ ιZ₁ E₁ →
    HasWeierstrassChart H W Z₂ proj₂ ιZ₂ E₂ → E₁.IntegralEquiv E₂

theorem HasWeierstrassAtlas.isProper {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} {E : HyperellipticWeierstrass R g}
    (hW : HasWeierstrassAtlas H W E) : W.IsProper := by
  obtain ⟨_, _, _, _, hch, _⟩ := hW
  exact hch.1

theorem HasWeierstrassAtlas.isIntegral {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} {E : HyperellipticWeierstrass R g}
    (hW : HasWeierstrassAtlas H W E) : IsIntegral W.total := by
  obtain ⟨_, _, _, _, hch, _⟩ := hW
  exact hch.2.1

theorem HasWeierstrassAtlas.discr_ne_zero {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} {E : HyperellipticWeierstrass R g}
    (hW : HasWeierstrassAtlas H W E) : E.discr ≠ 0 := by
  obtain ⟨_, _, _, E₀, hch, heq⟩ := hW
  exact (heq.discr_ne_zero_iff).mp hch.2.2.2.2.2.2.2.2.1

theorem HasWeierstrassAtlas.of_integralEquiv {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} {E₁ E₂ : HyperellipticWeierstrass R g}
    (hW : HasWeierstrassAtlas H W E₁) (heq : E₁.IntegralEquiv E₂) :
    HasWeierstrassAtlas H W E₂ := by
  obtain ⟨Z, proj, ιZ, E₀, hch, heq₀⟩ := hW
  exact ⟨Z, proj, ιZ, E₀, hch, heq₀.trans heq⟩

theorem HasWeierstrassAtlas.integralEquiv {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} {E₁ E₂ : HyperellipticWeierstrass R g}
    (hcoh : HasCoherentWeierstrassCharts H W)
    (h₁ : HasWeierstrassAtlas H W E₁) (h₂ : HasWeierstrassAtlas H W E₂) :
    E₁.IntegralEquiv E₂ := by
  obtain ⟨Z₁, proj₁, ιZ₁, E₁₀, hch₁, heq₁⟩ := h₁
  obtain ⟨Z₂, proj₂, ιZ₂, E₂₀, hch₂, heq₂⟩ := h₂
  exact heq₁.symm.trans ((hcoh Z₁ proj₁ ιZ₁ E₁₀ Z₂ proj₂ ιZ₂ E₂₀ hch₁ hch₂).trans heq₂)

/-- A model `W` of `H` over `R` is a **Weierstrass model** if it admits a Weierstrass chart atlas
over some smooth $\mathbb{P}^1_R$-model (Liu (1996), Section 2; Liu (2023), Section 1.1). -/
@[expose] def IsWeierstrassModel (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK) : Prop :=
  ∃ E : HyperellipticWeierstrass R g, HasWeierstrassAtlas H W E

theorem IsWeierstrassModel.isProper {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} (hW : IsWeierstrassModel H W) :
    W.IsProper := by
  obtain ⟨_, hE⟩ := hW
  exact hE.isProper

theorem IsWeierstrassModel.isIntegral {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} (hW : IsWeierstrassModel H W) :
    IsIntegral W.total := by
  obtain ⟨_, hE⟩ := hW
  exact hE.isIntegral

/-- **Intrinsic discriminant valuation** $\nu(\Delta_W) \in \mathbb{N}$ of a Weierstrass model `W`
of `H` over `R`, defined choice-freely via `sInf` over the chart discriminant valuations (zero
`Classical.choose`). -/
noncomputable def weierstrassDiscrVal (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK) : ℕ :=
  sInf {v : ℕ | ∃ E : HyperellipticWeierstrass R g,
    HasWeierstrassAtlas H W E ∧ IsDiscreteValuationRing.addVal R E.discr = (v : ℕ∞)}

theorem weierstrassDiscrVal_def (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK) :
    weierstrassDiscrVal H W =
      sInf {v : ℕ | ∃ E : HyperellipticWeierstrass R g,
        HasWeierstrassAtlas H W E ∧ IsDiscreteValuationRing.addVal R E.discr = (v : ℕ∞)} := by
  rfl

/-- Unconditional upper bound `(weierstrassDiscrVal H W : ℕ∞) ≤ addVal R E.discr` for any
equation `E` in the Weierstrass atlas of `W`. -/
theorem HasWeierstrassAtlas.coe_weierstrassDiscrVal_le {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} {E : HyperellipticWeierstrass R g}
    (hW : HasWeierstrassAtlas H W E) :
    (weierstrassDiscrVal H W : ℕ∞) ≤ IsDiscreteValuationRing.addVal R E.discr := by
  have hne_top : IsDiscreteValuationRing.addVal R E.discr ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hW.discr_ne_zero
  obtain ⟨v₀, hv₀⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hv₀]
  exact ENat.natCast_le_natCast.mpr (Nat.sInf_le ⟨E, hW, hv₀.symm⟩)

/-- **Chart-independence of $\nu(\Delta_W)$**: under chart coherence on `W`, for *every* equation
`E` in the Weierstrass atlas of `W`, `(weierstrassDiscrVal H W : ℕ∞) = addVal R E.discr`. -/
theorem HasWeierstrassAtlas.coe_weierstrassDiscrVal {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} {E : HyperellipticWeierstrass R g}
    (hcoh : HasCoherentWeierstrassCharts H W) (hW : HasWeierstrassAtlas H W E) :
    (weierstrassDiscrVal H W : ℕ∞) = IsDiscreteValuationRing.addVal R E.discr := by
  have hne_top : IsDiscreteValuationRing.addVal R E.discr ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hW.discr_ne_zero
  obtain ⟨v₀, hv₀⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hS_eq : {v : ℕ | ∃ E' : HyperellipticWeierstrass R g,
      HasWeierstrassAtlas H W E' ∧ IsDiscreteValuationRing.addVal R E'.discr = (v : ℕ∞)} =
        {v₀} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨E', hW', hv⟩ ↦ ?_, fun hvv ↦ ⟨E, hW, hvv ▸ hv₀.symm⟩⟩
    have heq_val : IsDiscreteValuationRing.addVal R E.discr =
        IsDiscreteValuationRing.addVal R E'.discr :=
      (hW.integralEquiv hcoh hW').addVal_discr_eq
    exact ENat.natCast_inj.mp (hv.symm.trans (heq_val.symm.trans hv₀.symm))
  rw [weierstrassDiscrVal_def, hS_eq, csInf_singleton, hv₀]

end ModelsOverDVR

section MinimalDiscrExplicit

variable {K : Type u} [Field K] {g : ℕ}

/-- **Minimal Weierstrass discriminant valuation** $\nu(\Delta_C) \in \mathbb{N}$ over `R`. -/
noncomputable def minimalWeierstrassDiscrVal (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
    (H : HyperellipticQuotientCurve K g) : ℕ :=
  sInf {v : ℕ | ∃ W : TauCeti.Model R K H.curve H.toSpecK,
    IsWeierstrassModel H W ∧ weierstrassDiscrVal H W = v}

theorem minimalWeierstrassDiscrVal_def (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
    (H : HyperellipticQuotientCurve K g) :
    minimalWeierstrassDiscrVal R H =
      sInf {v : ℕ | ∃ W : TauCeti.Model R K H.curve H.toSpecK,
        IsWeierstrassModel H W ∧ weierstrassDiscrVal H W = v} := by
  rfl

end MinimalDiscrExplicit

section ChainsAndPointedSteps

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {g : ℕ}

/-- A Weierstrass model `W` of `H` over `R` is **minimal** if $\nu(\Delta_W) \le \nu(\Delta_{W'})$
for every Weierstrass model `W'` of `H` over `R` (Liu (2023), Section 1.1). -/
@[expose] def IsMinimalWeierstrassModel (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK) : Prop :=
  IsWeierstrassModel H W ∧
    ∀ W' : TauCeti.Model R K H.curve H.toSpecK,
      IsWeierstrassModel H W' → weierstrassDiscrVal H W ≤ weierstrassDiscrVal H W'

theorem isMinimalWeierstrassModel_def (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK) :
    IsMinimalWeierstrassModel H W =
      (IsWeierstrassModel H W ∧
        ∀ W' : TauCeti.Model R K H.curve H.toSpecK,
          IsWeierstrassModel H W' → weierstrassDiscrVal H W ≤ weierstrassDiscrVal H W') :=
  rfl

/-- **Existence of minimal Weierstrass models**: whenever `H` admits at least one Weierstrass model
over `R`, `H` admits a minimal Weierstrass model `W` achieving `minimalWeierstrassDiscrVal R H`. -/
theorem exists_isMinimalWeierstrassModel {H : HyperellipticQuotientCurve K g}
    (hex : ∃ W₀ : TauCeti.Model R K H.curve H.toSpecK, IsWeierstrassModel H W₀) :
    ∃ W : TauCeti.Model R K H.curve H.toSpecK,
      IsMinimalWeierstrassModel H W ∧ weierstrassDiscrVal H W = minimalWeierstrassDiscrVal R H := by
  obtain ⟨W₀, hW₀⟩ := hex
  let S : Set ℕ := {v : ℕ | ∃ W : TauCeti.Model R K H.curve H.toSpecK,
    IsWeierstrassModel H W ∧ weierstrassDiscrVal H W = v}
  have hS_ne : S.Nonempty := ⟨weierstrassDiscrVal H W₀, W₀, hW₀, rfl⟩
  obtain ⟨W, hW, hval⟩ := Nat.sInf_mem hS_ne
  refine ⟨W, ⟨hW, fun W' hW' ↦ ?_⟩, hval⟩
  rw [hval]
  exact Nat.sInf_le ⟨W', hW', rfl⟩

/-- Every minimal Weierstrass model has discriminant valuation equal to $\nu(\Delta_C)$. -/
theorem IsMinimalWeierstrassModel.weierstrassDiscrVal_eq {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} (hW : IsMinimalWeierstrassModel H W) :
    weierstrassDiscrVal H W = minimalWeierstrassDiscrVal R H := by
  obtain ⟨W_min, hmin, hval⟩ := exists_isMinimalWeierstrassModel ⟨W, hW.1⟩
  exact (le_antisymm (hW.2 W_min hmin.1) (hmin.2 W hW.1)).trans hval

/-- **Pointed Weierstrass transition** $W_1 = W(p_0)$ (Liu (2023), Equation (2) and
Definition 1.6(4)): `E` is a chart of `W` centered at the rational point $p_0 \in W_k(k)$ ($x = 0$),
and `E₁` is a chart of `W₁` obtained via $x = \pi x_1$ and
$y = \pi^{\lfloor \lambda(p_0)/2 \rfloor} y_1 + H_y(x)$ for a uniformizer $\pi$ of `R` and
maximizing shift $H_y(x)$. -/
@[expose] def IsPointedWeierstrassStep (H : HyperellipticQuotientCurve K g)
    (W W₁ : TauCeti.Model R K H.curve H.toSpecK)
    (E E₁ : HyperellipticWeierstrass R g) : Prop :=
  HasWeierstrassAtlas H W E ∧
    HasWeierstrassAtlas H W₁ E₁ ∧
    ∃ (π : R) (_ : Irreducible π) (Hy : R[X]) (hHy : Hy.natDegree ≤ g + 1),
      (E.changeY Hy hHy).lambda0 = (E.lambdaAtZero : ℕ∞) ∧
      (E.changeY Hy hHy).Q.comp (C π * X) = C (π ^ (E.lambdaAtZero / 2)) * E₁.Q ∧
      (E.changeY Hy hHy).P.comp (C π * X) = C ((π ^ (E.lambdaAtZero / 2)) ^ 2) * E₁.P

/-- **Special-fiber reducedness parity theorem** for a pointed transition $W_1 = W(p_0)$:
`E₁` has reduced special fiber if and only if $\lambda(p_0)$ is even. -/
theorem IsPointedWeierstrassStep.isReducedSpecial_iff {H : HyperellipticQuotientCurve K g}
    {W W₁ : TauCeti.Model R K H.curve H.toSpecK} {E E₁ : HyperellipticWeierstrass R g}
    (hstep : IsPointedWeierstrassStep H W W₁ E E₁) :
    E₁.IsReducedSpecial ↔ Even E.lambdaAtZero := by
  obtain ⟨hW, _, π, hπ, Hy, hHy, hlam, hQ_rel, hP_rel⟩ := hstep
  exact HyperellipticWeierstrass.isReducedSpecial_pointedStep_iff H.genus_pos hW.discr_ne_zero
    hπ Hy hHy hlam hQ_rel hP_rel

/-- Natural-number discriminant valuation identity for a pointed transition $W_1 = W(p_0)$. -/
theorem IsPointedWeierstrassStep.weierstrassDiscrVal_add_eq {H : HyperellipticQuotientCurve K g}
    {W W₁ : TauCeti.Model R K H.curve H.toSpecK} {E E₁ : HyperellipticWeierstrass R g}
    (hcoh : HasCoherentWeierstrassCharts H W) (hcoh₁ : HasCoherentWeierstrassCharts H W₁)
    (hstep : IsPointedWeierstrassStep H W W₁ E E₁) :
    weierstrassDiscrVal H W₁ + 2 * (2 * g + 1) * (2 * (E.lambdaAtZero / 2)) =
      weierstrassDiscrVal H W + 2 * (2 * g + 1) * (g + 1) := by
  obtain ⟨hW, hW₁, π, hπ, Hy, hHy, _, hQ_rel, hP_rel⟩ := hstep
  have hval := HyperellipticWeierstrass.addVal_discr_pointedStep hπ (E.lambdaAtZero / 2) E E₁
    Hy hHy hQ_rel hP_rel
  rw [← hW.coe_weierstrassDiscrVal hcoh, ← hW₁.coe_weierstrassDiscrVal hcoh₁,
    ← ENat.natCast_add, ← ENat.natCast_add] at hval
  exact ENat.natCast_inj.mp hval

/-- **Liu's pointed discriminant valuation formula** (Liu (2023), Equation (2a)):
$\nu(\Delta_{W(p_0)}) = \nu(\Delta_W) + 2(2g + 1)(g + 1 - 2\lfloor \lambda(p_0) / 2 \rfloor)$. -/
theorem IsPointedWeierstrassStep.intCast_weierstrassDiscrVal {H : HyperellipticQuotientCurve K g}
    {W W₁ : TauCeti.Model R K H.curve H.toSpecK} {E E₁ : HyperellipticWeierstrass R g}
    (hcoh : HasCoherentWeierstrassCharts H W) (hcoh₁ : HasCoherentWeierstrassCharts H W₁)
    (hstep : IsPointedWeierstrassStep H W W₁ E E₁) :
    (weierstrassDiscrVal H W₁ : ℤ) =
      (weierstrassDiscrVal H W : ℤ) +
        2 * (2 * (g : ℤ) + 1) * ((g : ℤ) + 1 - 2 * ↑(E.lambdaAtZero / 2)) := by
  have hnat := hstep.weierstrassDiscrVal_add_eq hcoh hcoh₁
  set r : ℕ := E.lambdaAtZero / 2
  have h : (weierstrassDiscrVal H W₁ : ℤ) + 2 * (2 * (g : ℤ) + 1) * (2 * (r : ℤ)) =
      (weierstrassDiscrVal H W : ℤ) + 2 * (2 * (g : ℤ) + 1) * ((g : ℤ) + 1) := by
    exact_mod_cast hnat
  linear_combination h

/-- **Liu's pointed reducedness parity formula** (Liu (2023), Equation (2b)):
$\varepsilon(W(p_0)) = \lambda(p_0) - 2\lfloor \lambda(p_0) / 2 \rfloor$. -/
theorem IsPointedWeierstrassStep.epsilon_eq {H : HyperellipticQuotientCurve K g}
    {W W₁ : TauCeti.Model R K H.curve H.toSpecK} {E E₁ : HyperellipticWeierstrass R g}
    (hstep : IsPointedWeierstrassStep H W W₁ E E₁) :
    E₁.epsilon = E.lambdaAtZero - 2 * (E.lambdaAtZero / 2) := by
  have hred := hstep.isReducedSpecial_iff
  classical
  rw [HyperellipticWeierstrass.epsilon_def]
  split_ifs with h
  · obtain ⟨k, hk⟩ := hred.mp h
    omega
  · have hodd : ¬ Even E.lambdaAtZero := fun hev ↦ h (hred.mpr hev)
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
    omega

/-- **Multiplicity obstruction to minimality**: if $2\lfloor \lambda(p_0)/2 \rfloor > g + 1$ at a
rational point $p_0 \in W_k(k)$, then $\nu(\Delta_{W(p_0)}) < \nu(\Delta_W)$ and `W` is not a
minimal Weierstrass model. -/
theorem IsPointedWeierstrassStep.not_isMinimal_of_gt {H : HyperellipticQuotientCurve K g}
    {W W₁ : TauCeti.Model R K H.curve H.toSpecK} {E E₁ : HyperellipticWeierstrass R g}
    (hcoh : HasCoherentWeierstrassCharts H W) (hcoh₁ : HasCoherentWeierstrassCharts H W₁)
    (hstep : IsPointedWeierstrassStep H W W₁ E E₁)
    (hgt : g + 1 < 2 * (E.lambdaAtZero / 2)) :
    weierstrassDiscrVal H W₁ < weierstrassDiscrVal H W ∧ ¬ IsMinimalWeierstrassModel H W := by
  have h := hstep.weierstrassDiscrVal_add_eq hcoh hcoh₁
  have hpos : 0 < 2 * (2 * g + 1) := by omega
  have hmul : 2 * (2 * g + 1) * (g + 1) < 2 * (2 * g + 1) * (2 * (E.lambdaAtZero / 2)) :=
    Nat.mul_lt_mul_of_pos_left hgt hpos
  have hlt : weierstrassDiscrVal H W₁ < weierstrassDiscrVal H W := by omega
  refine ⟨hlt, fun hmin ↦ ?_⟩
  exact not_lt_of_ge (hmin.2 W₁ ⟨E₁, hstep.2.1⟩) hlt

/-- **Discriminant preservation at critical multiplicity**: if
$2\lfloor \lambda(p_0)/2 \rfloor = g + 1$, then $\nu(\Delta_{W(p_0)}) = \nu(\Delta_W)$, so `W₁` is
minimal iff `W` is minimal. -/
theorem IsPointedWeierstrassStep.weierstrassDiscrVal_eq_of_eq {H : HyperellipticQuotientCurve K g}
    {W W₁ : TauCeti.Model R K H.curve H.toSpecK} {E E₁ : HyperellipticWeierstrass R g}
    (hcoh : HasCoherentWeierstrassCharts H W) (hcoh₁ : HasCoherentWeierstrassCharts H W₁)
    (hstep : IsPointedWeierstrassStep H W W₁ E E₁)
    (heq : 2 * (E.lambdaAtZero / 2) = g + 1) :
    weierstrassDiscrVal H W₁ = weierstrassDiscrVal H W ∧
      (IsMinimalWeierstrassModel H W₁ ↔ IsMinimalWeierstrassModel H W) := by
  have h := hstep.weierstrassDiscrVal_add_eq hcoh hcoh₁
  rw [heq] at h
  have hval : weierstrassDiscrVal H W₁ = weierstrassDiscrVal H W := Nat.add_right_cancel h
  refine ⟨hval, ?_⟩
  simp only [isMinimalWeierstrassModel_def, hval]
  exact ⟨fun ⟨_, hle⟩ ↦ ⟨⟨E, hstep.1⟩, hle⟩, fun ⟨_, hle⟩ ↦ ⟨⟨E₁, hstep.2.1⟩, hle⟩⟩

/-- A **chain of Weierstrass models** $(W_0, \dots, W_n)$ of length `n` (Liu (2023), Section 1.2):
pairwise non-isomorphic Weierstrass models linked at each step $0 \le i < n$ by a pointed
Weierstrass transition $W_{i+1} = W_i(p_i)$. -/
@[expose] def IsWeierstrassChain (H : HyperellipticQuotientCurve K g) (n : ℕ)
    (W_seq : Fin (n + 1) → TauCeti.Model R K H.curve H.toSpecK) : Prop :=
  (∀ i : Fin (n + 1), IsWeierstrassModel H (W_seq i)) ∧
    (∀ i j : Fin (n + 1), i ≠ j → IsEmpty (W_seq i ≅ W_seq j)) ∧
    ∀ (i : ℕ) (hi : i < n),
      ∃ E E₁ : HyperellipticWeierstrass R g,
        IsPointedWeierstrassStep H (W_seq ⟨i, by omega⟩) (W_seq ⟨i + 1, by omega⟩) E E₁

/-- A **minimality chain** $(W_0, \dots, W_n)$ (Liu (2023), Definition 1.6): a Weierstrass
chain whose endpoints $W_0$ and $W_n$ are minimal Weierstrass models. -/
@[expose] def IsMinimalityChain (H : HyperellipticQuotientCurve K g) (n : ℕ)
    (W_seq : Fin (n + 1) → TauCeti.Model R K H.curve H.toSpecK) : Prop :=
  IsWeierstrassChain H n W_seq ∧
    IsMinimalWeierstrassModel H (W_seq ⟨0, Nat.zero_lt_succ n⟩) ∧
    IsMinimalWeierstrassModel H (W_seq ⟨n, Nat.lt_succ_self n⟩)

/-- `W` is the **unique minimal Weierstrass model** of `H` over `R` up to isomorphism (`m_C = 1`).
-/
@[expose] def IsUniqueMinimalWeierstrassModel (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK) : Prop :=
  IsMinimalWeierstrassModel H W ∧
    ∀ W' : TauCeti.Model R K H.curve H.toSpecK,
      IsMinimalWeierstrassModel H W' → Nonempty (W ≅ W')

/-- A minimal Weierstrass model `W` is **inner** if it occurs strictly inside some minimality chain
$(W_0, \dots, W_n)$ (`0 < k < n`, Liu (2023), Section 1.4). -/
@[expose] def IsInnerMinimalWeierstrassModel (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK) : Prop :=
  IsMinimalWeierstrassModel H W ∧
    ∃ (n : ℕ) (W_seq : Fin (n + 1) → TauCeti.Model R K H.curve H.toSpecK) (k : Fin (n + 1)),
      0 < (k : ℕ) ∧ (k : ℕ) < n ∧ IsMinimalityChain H n W_seq ∧ Nonempty (W ≅ W_seq k)

/-- A minimal Weierstrass model `W` is **extremal** if it is minimal and not inner (Liu (2023),
Section 1.4). -/
@[expose] def IsExtremalMinimalWeierstrassModel (H : HyperellipticQuotientCurve K g)
    (W : TauCeti.Model R K H.curve H.toSpecK) : Prop :=
  IsMinimalWeierstrassModel H W ∧ ¬ IsInnerMinimalWeierstrassModel H W

end ChainsAndPointedSteps

section IsoCountExplicit

variable {K : Type u} [Field K] {g : ℕ}

/-- Setoid of model isomorphism on the subtype of minimal Weierstrass models of `H` over `R`. -/
@[expose] def minimalWeierstrassSetoid (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
    (H : HyperellipticQuotientCurve K g) :
    Setoid {W : TauCeti.Model R K H.curve H.toSpecK // IsMinimalWeierstrassModel H W} where
  r W₁ W₂ := Nonempty (W₁.1 ≅ W₂.1)
  iseqv :=
    { refl := fun W ↦ ⟨Iso.refl W.1⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- **Number of minimal Weierstrass models** $m_C \in \mathbb{N}$ of `H` over `R` up to isomorphism
of models (Liu (2023), Section 1.1 & Section 1.5). -/
@[expose] noncomputable def minimalWeierstrassIsoCount (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
    (H : HyperellipticQuotientCurve K g) : ℕ :=
  Nat.card (Quotient (minimalWeierstrassSetoid R H))

theorem minimalWeierstrassIsoCount_eq_one_of_isUnique {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
    {H : HyperellipticQuotientCurve K g}
    {W : TauCeti.Model R K H.curve H.toSpecK} (hW : IsUniqueMinimalWeierstrassModel H W) :
    minimalWeierstrassIsoCount R H = 1 := by
  let q₀ : Quotient (minimalWeierstrassSetoid R H) := Quotient.mk _ ⟨W, hW.1⟩
  have huniq : ∀ q : Quotient (minimalWeierstrassSetoid R H), q = q₀ := by
    intro q
    refine Quotient.inductionOn q fun W' ↦ ?_
    exact Quotient.sound (by
      obtain ⟨e⟩ := hW.2 W'.1 W'.2
      exact ⟨e.symm⟩)
  have : Unique (Quotient (minimalWeierstrassSetoid R H)) :=
    { default := q₀, uniq := huniq }
  exact Nat.card_unique

end IsoCountExplicit

end PaperLib.AlgebraicGeometry
