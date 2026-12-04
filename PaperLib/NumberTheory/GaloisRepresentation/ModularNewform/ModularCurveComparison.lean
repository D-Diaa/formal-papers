/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveLevel

import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveVelu
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveQuotient
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Algebraic-Analytic Comparison of `Y₁(L)` and the Hecke Correspondence `Y₁(L; ℓ)`

For an integer $L \ge 5$ and a prime $\ell \nmid L$, this module compares the algebraic fine moduli
schemes $Y_1(L)_{\mathbb{C}}$ and $Y_1(L; \ell)_{\mathbb{C}}$ with the compactified complex
modular curves $X_1(L)$ and $X_1(L; \ell)$ at the level of function fields, diamond automorphisms,
and the Hecke correspondence $(E, P, C) \mapsto (E / C, P + C)$.

## Main definitions

* `Y1CoordRing`, `y1CoordRingToMeromorphicX1`, `y1FunctionFieldEquivMeromorphicX1`,
  `algDiamondAut`: re-exported from `ModularCurveAffine` for `Y₁(L)`.
* `Y1EllCoordRing`: the $(\mathbb{Z}/\ell\mathbb{Z})^\times$-invariant coordinate ring of
  $Y_1(L; \ell)_{\mathbb{C}}$.
* `y1EllFunctionFieldEquivMeromorphicX1Upper0`: the $\mathbb{C}$-algebra isomorphism
  `FractionRing (Y1EllCoordRing hL hℓ) ≃ₐ[ℂ] ℳ(X1Upper0 L ℓ)`.
* `algHeckeComap₁`, `algHeckeComap₂`: the algebraic Hecke degeneracy embeddings
  `FractionRing (Y1CoordRing L) →ₐ[ℂ] FractionRing (Y1EllCoordRing hL hℓ)` classifying
  $(E, P, C) \mapsto (E, P)$ and $(E, P, C) \mapsto (E / C, P + C)$.

## Main results

* `y1CoordRingToMeromorphicX1_injective`, `y1FunctionFieldEquivMeromorphicX1_algDiamondAut`:
  algebraic-analytic function field isomorphism and diamond equivariance on `Y₁(L)`.
* `y1EllFunctionFieldEquivMeromorphicX1Upper0_algHeckeComap₁` and
  `y1EllFunctionFieldEquivMeromorphicX1Upper0_algHeckeComap₂`: the algebraic-analytic comparison
  intertwines both algebraic Hecke degeneracy maps with `ModularCurveHecke.heckeComap₁` and
  `ModularCurveHecke.heckeComap₂`.

All results are proved under standard Lean axioms.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapters 3–4.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer GTM 228, 2005, §§5.2, 7.7.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory MonObj WeierstrassCurve
  CongruenceSubgroup TauCeti TauCeti.AlgebraicGeometry UpperHalfPlane ModularGroup
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveQuotient
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveLevel

open scoped Manifold ModularForm UpperHalfPlane WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveComparison

/-! ### Section 1: Re-exports for `Y₁(L)` -/

section Reexports

/-- The coordinate ring $\Gamma(Y_1(L)_{\mathbb{C}}, \mathcal{O})$ of $Y_1(L)$ over
$\mathrm{Spec}\,\mathbb{C}$. -/
noncomputable abbrev Y1CoordRing (L : ℕ) [NeZero L] : Type :=
  ModularCurveAffine.Y1CoordRing L

/-- The universal Tate normal form parameter $A$ on $Y_1(L)$. -/
noncomputable abbrev y1UniversalA (L : ℕ) [NeZero L] : Y1CoordRing L :=
  ModularCurveAffine.y1UniversalA L

/-- The universal Tate normal form parameter $B$ on $Y_1(L)$. -/
noncomputable abbrev y1UniversalB (L : ℕ) [NeZero L] : Y1CoordRing L :=
  ModularCurveAffine.y1UniversalB L

/-- The canonical $\mathbb{C}$-algebra homomorphism `Y1CoordRing L →ₐ[ℂ] ℳ(X₁(L))`. -/
noncomputable abbrev y1CoordRingToMeromorphicX1 {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    Y1CoordRing L →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) :=
  ModularCurveAffine.y1CoordRingToMeromorphicX1 hL

/-- Injectivity of `y1CoordRingToMeromorphicX1`. -/
theorem y1CoordRingToMeromorphicX1_injective {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    Function.Injective (y1CoordRingToMeromorphicX1 hL) :=
  ModularCurveAffine.y1CoordRingToMeromorphicX1_injective hL

/-- `Y1CoordRing L` is an integral domain for $L \ge 5$. -/
theorem isDomain_y1CoordRing {L : ℕ} (hL : 5 ≤ L) [NeZero L] : IsDomain (Y1CoordRing L) :=
  ModularCurveAffine.isDomain_y1CoordRing hL

/-- The algebraic-analytic function field isomorphism
`FractionRing (Y1CoordRing L) ≃ₐ[ℂ] ℳ(X₁(L))`. -/
noncomputable abbrev y1FunctionFieldEquivMeromorphicX1 {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    FractionRing (Y1CoordRing L) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) :=
  ModularCurveAffine.y1FunctionFieldEquivMeromorphicX1 hL

/-- The algebraic diamond automorphism of `FractionRing (Y1CoordRing L)`. -/
noncomputable abbrev algDiamondAut {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    FractionRing (Y1CoordRing L) ≃ₐ[ℂ] FractionRing (Y1CoordRing L) :=
  ModularCurveAffine.algDiamondAut hL u

/-- Algebraic-analytic diamond equivariance on `Y₁(L)`. -/
theorem y1FunctionFieldEquivMeromorphicX1_algDiamondAut {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    ∀ x : FractionRing (Y1CoordRing L),
      y1FunctionFieldEquivMeromorphicX1 hL (algDiamondAut hL u x) =
        analyticDiamondAut hL u (y1FunctionFieldEquivMeromorphicX1 hL x) :=
  ModularCurveAffine.y1FunctionFieldEquivMeromorphicX1_algDiamondAut hL u

end Reexports

/-! ### Section 4: Algebraic Hecke Curve `Y₁(L; ℓ)`, Vélu Quotient, and Hecke Intertwining -/

section HeckeComparison

/-- The $(\mathbb{Z}/\ell\mathbb{Z})^\times$-invariant coordinate ring of $Y_1(L; \ell)$: the
fixed subalgebra of `Y1SimCoordRing L ℓ` under `yOneSimDeckAut hL hℓ`. -/
noncomputable def Y1EllCoordRing {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    Subalgebra ℂ (Y1SimCoordRing L ℓ) where
  carrier := {x | ∀ c : (ZMod ℓ)ˣ, yOneSimDeckAut hL hℓ c x = x}
  mul_mem' hx hy c := by rw [map_mul, hx c, hy c]
  one_mem' c := map_one _
  add_mem' hx hy c := by rw [map_add, hx c, hy c]
  zero_mem' c := map_zero _
  algebraMap_mem' a c := AlgEquiv.commutes _ a

@[simp]
theorem mem_Y1EllCoordRing {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (x : Y1SimCoordRing L ℓ) :
    x ∈ Y1EllCoordRing hL hℓ ↔ ∀ c : (ZMod ℓ)ˣ, yOneSimDeckAut hL hℓ c x = x := by
  exact Iff.rfl

theorem exists_comapUpper1ToUpper0_eq_yOneSim {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (x : Y1EllCoordRing hL hℓ) :
    ∃ G : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ),
      comapUpper1ToUpper0 L ℓ G = yOneSimCoordToMeromorphicX1Upper1 hL hℓ x.1 := by
  have hreg : ∀ z : ℍ, yOneSimCoordToMeromorphicX1Upper1 hL hℓ x.1
      (.ofQuotient (Quotient.mk'' z)) ≠ OnePoint.infty := fun z ↦ by
    obtain ⟨φr, -, -, hval, -, -, -⟩ := exists_yOneSimCoord_factor_regAt hL hℓ z
    have h := congrArg (fun ρ : Y1SimCoordRing L ℓ →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) ↦ ρ x.1) hval
    rw [← h]; exact mem_RegAt.mp (φr x.1).2
  have hfix : ∀ c : (ZMod ℓ)ˣ,
      upper1DeckAut hcop c (yOneSimCoordToMeromorphicX1Upper1 hL hℓ x.1) =
        yOneSimCoordToMeromorphicX1Upper1 hL hℓ x.1 := fun c ↦ by
    rw [← yOneSimCoordToMeromorphicX1Upper1_deckAut hL hℓ hcop c x.1, x.2 c]
  obtain ⟨p, hp, hpeval⟩ := isIntegral_yOneSimForgetCoord L ℓ x.1
  let ψ : Y1CoordRing L →+* RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
    ((heckeComap₁ L ℓ).comp (y1CoordRingToMeromorphicX1 hL)).toRingHom
  refine exists_comapUpper1ToUpper0_eq_of_fixed_of_integral hcop hreg hfix (p.map ψ)
    (hp.map ψ) ?_
  rw [Polynomial.map_map]
  have hcomp : (comapUpper1ToUpper0 L ℓ).toRingHom.comp ψ =
      (yOneSimCoordToMeromorphicX1Upper1 hL hℓ).toRingHom.comp
        (yOneSimForgetCoord L ℓ).toRingHom := by
    refine RingHom.ext fun y ↦ ?_
    change comapUpper1ToUpper0 L ℓ (heckeComap₁ L ℓ (y1CoordRingToMeromorphicX1 hL y)) =
      yOneSimCoordToMeromorphicX1Upper1 hL hℓ (yOneSimForgetCoord L ℓ y)
    rw [yOneSimCoordToMeromorphicX1Upper1_forgetCoord]
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
    rw [comapUpper1ToUpper0_apply_ofQuotient_mk, heckeComap₁_apply_ofQuotient_mk,
      comapUpper1ToX1_apply_ofQuotient_mk]
  rw [hcomp, Polynomial.eval_map]
  change Polynomial.eval₂ ((yOneSimCoordToMeromorphicX1Upper1 hL hℓ).toRingHom.comp
      (yOneSimForgetCoord L ℓ).toRingHom)
    ((yOneSimCoordToMeromorphicX1Upper1 hL hℓ).toRingHom x.1) p = 0
  rw [← Polynomial.hom_eval₂, hpeval, map_zero]

/-- The canonical $\mathbb{C}$-algebra homomorphism
`Y1EllCoordRing hL hℓ →ₐ[ℂ] ℳ(X1Upper0 L ℓ)` descending `yOneSimCoordToMeromorphicX1Upper1`. -/
noncomputable def y1EllCoordRingToMeromorphicX1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    Y1EllCoordRing hL hℓ →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) where
  toFun x := (exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop x).choose
  map_one' := comapUpper1ToUpper0_injective L ℓ (by
    rw [(exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop 1).choose_spec,
      Subalgebra.coe_one, map_one, map_one])
  map_mul' x y := comapUpper1ToUpper0_injective L ℓ (by
    rw [map_mul, (exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop (x * y)).choose_spec,
      (exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop x).choose_spec,
      (exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop y).choose_spec,
      Subalgebra.coe_mul, map_mul])
  map_zero' := comapUpper1ToUpper0_injective L ℓ (by
    rw [(exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop 0).choose_spec,
      Subalgebra.coe_zero, map_zero, map_zero])
  map_add' x y := comapUpper1ToUpper0_injective L ℓ (by
    rw [map_add, (exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop (x + y)).choose_spec,
      (exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop x).choose_spec,
      (exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop y).choose_spec,
      Subalgebra.coe_add, map_add])
  commutes' c := comapUpper1ToUpper0_injective L ℓ (by
    rw [(exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop _).choose_spec,
      Subalgebra.coe_algebraMap, AlgHom.commutes, AlgHom.commutes])

theorem comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (x : Y1EllCoordRing hL hℓ) :
    comapUpper1ToUpper0 L ℓ (y1EllCoordRingToMeromorphicX1Upper0 hL hℓ hcop x) =
      yOneSimCoordToMeromorphicX1Upper1 hL hℓ x.1 := by
  exact (exists_comapUpper1ToUpper0_eq_yOneSim hL hℓ hcop x).choose_spec

theorem y1EllCoordRingToMeromorphicX1Upper0_injective {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    Function.Injective (y1EllCoordRingToMeromorphicX1Upper0 hL hℓ.two_le hcop) := by
  intro x y hxy
  apply Subtype.ext
  apply yOneSimCoordToMeromorphicX1Upper1_injective hL hℓ hcop
  rw [← comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0 hL hℓ.two_le hcop,
    ← comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0 hL hℓ.two_le hcop, hxy]

/-- `Y1EllCoordRing hL hℓ` is an integral domain for $L \ge 5$ and prime $\ell \nmid L$. -/
theorem isDomain_y1EllCoordRing {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) : IsDomain (Y1EllCoordRing hL hℓ.two_le) :=
  (y1EllCoordRingToMeromorphicX1Upper0_injective hL hℓ hcop).isDomain

/-- The injective function-field embedding
`FractionRing (Y1EllCoordRing hL hℓ) →ₐ[ℂ] ℳ(X1Upper0 L ℓ)`. -/
noncomputable def y1EllFunctionFieldToMeromorphicX1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    FractionRing (Y1EllCoordRing hL hℓ.two_le) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  IsFractionRing.liftAlgHom (g := y1EllCoordRingToMeromorphicX1Upper0 hL hℓ.two_le hcop)
    (y1EllCoordRingToMeromorphicX1Upper0_injective hL hℓ hcop)

@[simp]
theorem y1EllFunctionFieldToMeromorphicX1Upper0_algebraMap {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L)
    (x : Y1EllCoordRing hL hℓ.two_le) :
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop
      (algebraMap (Y1EllCoordRing hL hℓ.two_le) _ x) =
      y1EllCoordRingToMeromorphicX1Upper0 hL hℓ.two_le hcop x := by
  intro _
  rw [y1EllFunctionFieldToMeromorphicX1Upper0, IsFractionRing.liftAlgHom_apply,
    IsFractionRing.lift_algebraMap]; rfl

/-- The first algebraic Hecke degeneracy embedding
`FractionRing (Y1CoordRing L) →ₐ[ℂ] FractionRing (Y1EllCoordRing hL hℓ)` classifying
`(E, P, C) ↦ (E, P)`. -/
noncomputable def algHeckeComap₁ {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    FractionRing (Y1CoordRing L) →ₐ[ℂ] FractionRing (Y1EllCoordRing hL hℓ.two_le) := by
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  let g₁ : Y1CoordRing L →ₐ[ℂ] Y1EllCoordRing hL hℓ.two_le :=
    (yOneSimForgetCoord L ℓ).codRestrict (Y1EllCoordRing hL hℓ.two_le)
      (fun x c ↦ yOneSimDeckAut_forgetCoord hL hℓ.two_le c x)
  have hg₁_inj : Function.Injective g₁ := by
    intro a b hab
    apply y1CoordRingToMeromorphicX1_injective hL
    have h1 := congrArg (fun z : Y1EllCoordRing hL hℓ.two_le ↦
      yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le z.1) hab
    change yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le (yOneSimForgetCoord L ℓ a) =
      yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le (yOneSimForgetCoord L ℓ b) at h1
    rw [yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
      yOneSimCoordToMeromorphicX1Upper1_forgetCoord] at h1
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1 L).map sl2zToPSL2R) fun z ↦ ?_
    have hz := congrArg (fun k : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) ↦
      k (.ofQuotient (Quotient.mk'' z))) h1
    simpa [comapUpper1ToX1_apply_ofQuotient_mk] using hz
  exact IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom ℂ (Y1EllCoordRing hL hℓ.two_le)
      (FractionRing (Y1EllCoordRing hL hℓ.two_le))).comp g₁)
    (fun a b hab ↦ hg₁_inj (IsFractionRing.injective _ _ hab))

theorem y1EllFunctionFieldToMeromorphicX1Upper0_algHeckeComap₁ {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    ∀ x : FractionRing (Y1CoordRing L),
      y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop (algHeckeComap₁ hL hℓ hcop x) =
        heckeComap₁ L ℓ (y1FunctionFieldEquivMeromorphicX1 hL x) := by
  intro _ _
  have heq : (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).comp
        (algHeckeComap₁ hL hℓ hcop) =
      (heckeComap₁ L ℓ).comp (y1FunctionFieldEquivMeromorphicX1 hL).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (Y1CoordRing L))
    refine AlgHom.ext fun x ↦ ?_
    change y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop
        (algHeckeComap₁ hL hℓ hcop (algebraMap (Y1CoordRing L) _ x)) =
      heckeComap₁ L ℓ (y1FunctionFieldEquivMeromorphicX1 hL (algebraMap (Y1CoordRing L) _ x))
    have halg : algHeckeComap₁ hL hℓ hcop (algebraMap (Y1CoordRing L) _ x) =
        algebraMap (Y1EllCoordRing hL hℓ.two_le) _
          ⟨yOneSimForgetCoord L ℓ x, fun c ↦ yOneSimDeckAut_forgetCoord hL hℓ.two_le c x⟩ := by
      exact IsFractionRing.lift_algebraMap (K := FractionRing (Y1CoordRing L))
        (g := ((IsScalarTower.toAlgHom ℂ (Y1EllCoordRing hL hℓ.two_le)
          (FractionRing (Y1EllCoordRing hL hℓ.two_le))).comp
          ((yOneSimForgetCoord L ℓ).codRestrict (Y1EllCoordRing hL hℓ.two_le)
            (fun y c ↦ yOneSimDeckAut_forgetCoord hL hℓ.two_le c y))).toRingHom)
        (fun a b hab ↦ by
          apply y1CoordRingToMeromorphicX1_injective hL
          have h1 := congrArg (fun z : Y1EllCoordRing hL hℓ.two_le ↦
            yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le z.1)
            (IsFractionRing.injective _ _ hab)
          change yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le (yOneSimForgetCoord L ℓ a) =
            yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le (yOneSimForgetCoord L ℓ b) at h1
          rw [yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
            yOneSimCoordToMeromorphicX1Upper1_forgetCoord] at h1
          refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
            (Γ := (Gamma1 L).map sl2zToPSL2R) fun z ↦ ?_
          have hz := congrArg (fun k : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) ↦
            k (.ofQuotient (Quotient.mk'' z))) h1
          simpa [comapUpper1ToX1_apply_ofQuotient_mk] using hz) x
    rw [halg, y1EllFunctionFieldToMeromorphicX1Upper0_algebraMap,
      y1FunctionFieldEquivMeromorphicX1_algebraMap]
    apply comapUpper1ToUpper0_injective L ℓ
    rw [comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0,
      yOneSimCoordToMeromorphicX1Upper1_forgetCoord]
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
    rw [comapUpper1ToX1_apply_ofQuotient_mk, comapUpper1ToUpper0_apply_ofQuotient_mk,
      heckeComap₁_apply_ofQuotient_mk]
  exact fun x ↦ congrArg (fun ρ : FractionRing (Y1CoordRing L) →ₐ[ℂ]
    RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) ↦ ρ x) heq

/-! #### Generic Field-Embedding Compatibility of Vélu's Quotient -/

private theorem finite_zmultiples_of_addOrderOf {G : Type*} [AddCommGroup G] {g : G} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hord : addOrderOf g = ℓ) : Finite (AddSubgroup.zmultiples g) := by
  have _ : NeZero ℓ := ⟨by omega⟩
  refine Finite.of_surjective (fun k : ZMod ℓ ↦
    (⟨k.val • g, ⟨k.val, natCast_zsmul _ _⟩⟩ : AddSubgroup.zmultiples g)) ?_
  rintro ⟨_, ⟨m, rfl⟩⟩
  refine ⟨(m : ZMod ℓ), Subtype.ext ?_⟩
  dsimp only
  have hℓ0 : (ℓ : ℤ) • g = 0 := by rw [natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((m : ZMod ℓ).val : ℤ) m ℓ).mp (by simp)
  have hm : m = ((m : ZMod ℓ).val : ℤ) + q * (ℓ : ℤ) := by linarith
  conv_rhs => rw [hm, add_zsmul, mul_zsmul, hℓ0, zsmul_zero, add_zero]
  exact (natCast_zsmul _ _).symm

private noncomputable def mapAlongHom {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (φ : F →+* E) (W : WeierstrassCurve F) :
    W.toAffine.Point →+ (W.map φ).toAffine.Point :=
  AddMonoidHom.mk' (Affine.Point.mapAlong φ φ.injective) (Affine.Point.mapAlong_add φ φ.injective)

private lemma yCoord_mapAlong {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    (W : WeierstrassCurve F) (R : W.toAffine.Point) :
    (R.mapAlong φ φ.injective).yCoord = φ R.yCoord := by
  cases R with
  | zero => simp [← Affine.Point.zero_def, Affine.Point.yCoord_zero]
  | some x y h => simp [Affine.Point.mapAlong_some, Affine.Point.yCoord_some]

private lemma xCoord_equivBaseChangeSelf_symm {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (T : (W.toAffine⁄F).toAffine.Point) :
    ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T).xCoord = T.xCoord := by
  rcases (Affine.Point.equivBaseChangeSelf W.toAffine).surjective T with ⟨R, rfl⟩
  rw [AddEquiv.symm_apply_apply]
  cases R with
  | zero => simp [← Affine.Point.zero_def, Affine.Point.xCoord_zero]
  | some x y h => simp [Affine.Point.equivBaseChangeSelf_some, Affine.Point.xCoord_some]

private lemma yCoord_equivBaseChangeSelf_symm {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (T : (W.toAffine⁄F).toAffine.Point) :
    ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T).yCoord = T.yCoord := by
  rcases (Affine.Point.equivBaseChangeSelf W.toAffine).surjective T with ⟨R, rfl⟩
  rw [AddEquiv.symm_apply_apply]
  cases R with
  | zero => simp [← Affine.Point.zero_def, Affine.Point.yCoord_zero]
  | some x y h => simp [Affine.Point.equivBaseChangeSelf_some, Affine.Point.yCoord_some]

private theorem veluImage_mapAlong {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (φ : F →+* E) (W : WeierstrassCurve F)
    (Q : W.toAffine.Point) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hordQ : addOrderOf Q = ℓ) (R : W.toAffine.Point) :
    let W_E := W.map φ
    let Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)
    have hfinΦ : Finite Φ :=
      finite_zmultiples_of_addOrderOf hℓ (by rw [AddEquiv.addOrderOf_eq]; exact hordQ)
    let _ : Fintype Φ := Fintype.ofFinite Φ
    let Q_E : W_E.toAffine.Point := mapAlongHom φ W Q
    let Φ_E : AddSubgroup (W_E.toAffine⁄E).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_E.toAffine Q_E)
    have hfinΦ_E : Finite Φ_E :=
      finite_zmultiples_of_addOrderOf hℓ (by
        rw [AddEquiv.addOrderOf_eq]
        exact (addOrderOf_injective (mapAlongHom φ W)
          (Affine.Point.mapAlong_injective φ φ.injective) Q).trans hordQ)
    let _ : Fintype Φ_E := Fintype.ofFinite Φ_E
    φ (veluImageX W.toAffine Φ R) = veluImageX W_E.toAffine Φ_E (mapAlongHom φ W R) ∧
    φ (veluImageY W.toAffine Φ R) = veluImageY W_E.toAffine Φ_E (mapAlongHom φ W R) := by
  intro W_E Φ hfinΦ _ Q_E Φ_E hfinΦ_E _
  let eΦ : Φ ≃ Φ_E := Equiv.ofBijective
    (fun T : Φ ↦ (⟨Affine.Point.equivBaseChangeSelf W_E.toAffine
        (mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)), by
      rcases T.2 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      change m • Affine.Point.equivBaseChangeSelf W_E.toAffine (mapAlongHom φ W Q) = _
      rw [← hm, map_zsmul, AddEquiv.symm_apply_apply, map_zsmul, map_zsmul]⟩ : Φ_E))
    ⟨fun a b hab ↦ Subtype.ext ((Affine.Point.equivBaseChangeSelf W.toAffine).symm.injective
        (Affine.Point.mapAlong_injective φ φ.injective
          ((Affine.Point.equivBaseChangeSelf W_E.toAffine).injective
            (congrArg Subtype.val hab)))), by
      rintro ⟨_, ⟨m, rfl⟩⟩
      refine ⟨⟨m • Affine.Point.equivBaseChangeSelf W.toAffine Q, ⟨m, rfl⟩⟩, Subtype.ext ?_⟩
      change Affine.Point.equivBaseChangeSelf W_E.toAffine
        (mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm
          (m • Affine.Point.equivBaseChangeSelf W.toAffine Q))) =
        m • Affine.Point.equivBaseChangeSelf W_E.toAffine (mapAlongHom φ W Q)
      rw [map_zsmul, AddEquiv.symm_apply_apply, map_zsmul, map_zsmul]⟩
  have hT1 (T : Φ) : (Affine.Point.equivBaseChangeSelf W_E.toAffine).symm (eΦ T).1 =
      mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1) :=
    AddEquiv.symm_apply_apply _ _
  constructor
  · rw [veluImageX_eq_sum, veluImageX_eq_sum, map_sum]
    refine Fintype.sum_equiv eΦ _ _ fun T ↦ ?_
    rw [map_sub, ← Affine.Point.xCoord_mapAlong φ φ.injective,
      ← xCoord_equivBaseChangeSelf_symm W T.1, ← Affine.Point.xCoord_mapAlong φ φ.injective,
      ← xCoord_equivBaseChangeSelf_symm W_E (eΦ T).1]
    change (mapAlongHom φ W (R + (Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)).xCoord -
        (mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)).xCoord = _
    rw [map_add, hT1 T]
  · rw [veluImageY_eq_sum, veluImageY_eq_sum, map_sum]
    refine Fintype.sum_equiv eΦ _ _ fun T ↦ ?_
    rw [map_sub, ← yCoord_mapAlong φ W, ← yCoord_equivBaseChangeSelf_symm W T.1,
      ← yCoord_mapAlong φ W, ← yCoord_equivBaseChangeSelf_symm W_E (eΦ T).1]
    change (mapAlongHom φ W (R + (Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)).yCoord -
        (mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)).yCoord = _
    rw [map_add, hT1 T]

private theorem veluImage_nondeg_of_isSepClosed {K : Type*} [Field K] [DecidableEq K]
    [IsSepClosed K] (Wk : WeierstrassCurve K) [Wk.IsElliptic]
    (Φk : AddSubgroup (Wk.toAffine⁄K).toAffine.Point) [Fintype Φk] {xk yk : K}
    (hnsk : Wk.toAffine.Nonsingular xk yk)
    (hn1 : Affine.Point.equivBaseChangeSelf Wk.toAffine (.some xk yk hnsk) ∉ Φk)
    (hn2 : Affine.Point.equivBaseChangeSelf Wk.toAffine
      ((2 : ℕ) • (Affine.Point.some xk yk hnsk : Wk.toAffine.Point)) ∉ Φk)
    (hn3 : Affine.Point.equivBaseChangeSelf Wk.toAffine
      ((3 : ℕ) • (Affine.Point.some xk yk hnsk : Wk.toAffine.Point)) ∉ Φk) :
    veluImageY Wk.toAffine Φk (-(Affine.Point.some xk yk hnsk)) ≠
      veluImageY Wk.toAffine Φk (.some xk yk hnsk) ∧
    veluImageX Wk.toAffine Φk (.some xk yk hnsk) ≠
      veluImageX Wk.toAffine Φk ((2 : ℕ) • (.some xk yk hnsk)) := by
  let Pk : Wk.toAffine.Point := .some xk yk hnsk
  let φk := Affine.veluIsogeny Wk.toAffine Φk
  have hφ1 : φk.toPointHom Pk = .some (veluImageX Wk.toAffine Φk Pk)
      (veluImageY Wk.toAffine Φk Pk) (nonsingular_veluImage Wk.toAffine Φk hnsk hn1) :=
    veluIsogeny_toPointHom_some Wk.toAffine Φk hnsk hn1
  have h2ne0 : (2 : ℕ) • Pk ≠ 0 := fun h0 ↦ hn2 (by rw [h0, map_zero]; exact Φk.zero_mem)
  obtain ⟨x2, y2, hns2, h2eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h2ne0
  have hφ2 : (2 : ℕ) • φk.toPointHom Pk = .some (veluImageX Wk.toAffine Φk ((2 : ℕ) • Pk))
      (veluImageY Wk.toAffine Φk ((2 : ℕ) • Pk))
      (h2eq ▸ nonsingular_veluImage Wk.toAffine Φk hns2 (h2eq ▸ hn2)) := by
    have htr : ∀ {R : Wk.toAffine.Point} (hR : R = .some x2 y2 hns2)
        (hnot : Affine.Point.equivBaseChangeSelf Wk.toAffine R ∉ Φk),
        φk.toPointHom R = .some (veluImageX Wk.toAffine Φk R) (veluImageY Wk.toAffine Φk R)
          (hR ▸ nonsingular_veluImage Wk.toAffine Φk hns2 (hR ▸ hnot)) := by
      rintro _ rfl hnot; exact veluIsogeny_toPointHom_some Wk.toAffine Φk hns2 hnot
    rw [← map_nsmul]; exact htr h2eq hn2
  have h3ne0 : (3 : ℕ) • Pk ≠ 0 := fun h0 ↦ hn3 (by rw [h0, map_zero]; exact Φk.zero_mem)
  obtain ⟨x3, y3, hns3, h3eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h3ne0
  have hφ3_ne : (3 : ℕ) • φk.toPointHom Pk ≠ 0 := by
    rw [← map_nsmul, h3eq, veluIsogeny_toPointHom_some Wk.toAffine Φk hns3 (h3eq ▸ hn3)]
    exact Affine.Point.some_ne_zero _
  have hφ1_ne : φk.toPointHom Pk ≠ 0 := by rw [hφ1]; exact Affine.Point.some_ne_zero _
  have hφ2_ne : (2 : ℕ) • φk.toPointHom Pk ≠ 0 := by
    rw [hφ2]; exact Affine.Point.some_ne_zero _
  have hneg_ns : Wk.toAffine.Nonsingular xk (Wk.toAffine.negY xk yk) :=
    (Wk.toAffine.nonsingular_neg xk yk).mpr hnsk
  have hneg_eq : -Pk = .some xk (Wk.toAffine.negY xk yk) hneg_ns := Affine.Point.neg_some hnsk
  have hnot_neg : Affine.Point.equivBaseChangeSelf Wk.toAffine
      (.some xk (Wk.toAffine.negY xk yk) hneg_ns) ∉ Φk := by
    rw [← hneg_eq, map_neg]
    exact fun hm ↦ hn1 (neg_neg (Affine.Point.equivBaseChangeSelf Wk.toAffine Pk) ▸ Φk.neg_mem hm)
  have hφneg : -(φk.toPointHom Pk) = .some (veluImageX Wk.toAffine Φk (-Pk))
      (veluImageY Wk.toAffine Φk (-Pk))
      (hneg_eq ▸ nonsingular_veluImage Wk.toAffine Φk hneg_ns hnot_neg) := by
    rw [← map_neg]
    have htr : ∀ {R : Wk.toAffine.Point} (hR : R = .some xk (Wk.toAffine.negY xk yk) hneg_ns)
        (hnot : Affine.Point.equivBaseChangeSelf Wk.toAffine R ∉ Φk),
        φk.toPointHom R = .some (veluImageX Wk.toAffine Φk R) (veluImageY Wk.toAffine Φk R)
          (hR ▸ nonsingular_veluImage Wk.toAffine Φk hneg_ns (hR ▸ hnot)) := by
      rintro _ rfl hnot; exact veluIsogeny_toPointHom_some Wk.toAffine Φk hneg_ns hnot
    exact htr hneg_eq (hneg_eq.symm ▸ hnot_neg)
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hne : -(φk.toPointHom Pk) = φk.toPointHom Pk := by
      rw [hφneg, hφ1, Affine.Point.some.injEq]
      exact ⟨veluImageX_neg Wk.toAffine Φk Pk, heq⟩
    exact hφ2_ne (by
      rw [two_nsmul]
      calc φk.toPointHom Pk + φk.toPointHom Pk
          = -(φk.toPointHom Pk) + φk.toPointHom Pk := by rw [hne]
        _ = 0 := neg_add_cancel _)
  · rcases (Affine.Point.X_eq_iff (h₁ := nonsingular_veluImage Wk.toAffine Φk hnsk hn1)
      (h₂ := h2eq ▸ nonsingular_veluImage Wk.toAffine Φk hns2 (h2eq ▸ hn2))).mp heq
      with hEq | hNeg
    · rw [← hφ1, ← hφ2] at hEq
      exact hφ1_ne (add_right_cancel (b := φk.toPointHom Pk)
        (by rw [zero_add, ← two_nsmul]; exact hEq.symm))
    · rw [← hφ1, ← hφ2] at hNeg
      exact hφ3_ne (by
        conv_lhs => rw [show (3 : ℕ) = 1 + 2 by norm_num, add_nsmul, one_nsmul]; lhs; rw [hNeg]
        exact neg_add_cancel _)

private theorem notMem_zmultiples_mapAlong {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (φ : F →+* E) (W : WeierstrassCurve F)
    (Q : W.toAffine.Point) {xP yP : F} (hnsP : W.toAffine.Nonsingular xP yP) (r : ℕ)
    (hr : Affine.Point.equivBaseChangeSelf W.toAffine
      (r • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)) :
    Affine.Point.equivBaseChangeSelf (W.map φ).toAffine
      (r • (Affine.Point.some (φ xP) (φ yP)
        ((W.toAffine.map_nonsingular φ.injective xP yP).mpr hnsP) :
          (W.map φ).toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf (W.map φ).toAffine
        (mapAlongHom φ W Q)) := by
  rintro ⟨m, hm⟩
  apply hr; refine ⟨m, ?_⟩
  change m • Affine.Point.equivBaseChangeSelf (W.map φ).toAffine (mapAlongHom φ W Q) = _ at hm
  rw [← map_zsmul] at hm
  have h1 := (Affine.Point.equivBaseChangeSelf (W.map φ).toAffine).injective hm
  rw [← map_zsmul, ← Affine.Point.mapAlong_some φ φ.injective hnsP] at h1
  change mapAlongHom φ W (m • Q) = r • mapAlongHom φ W (.some xP yP hnsP) at h1
  rw [← map_nsmul] at h1
  have h2 := Affine.Point.mapAlong_injective φ φ.injective h1
  change m • Affine.Point.equivBaseChangeSelf W.toAffine Q = _
  rw [← map_zsmul, h2]

private theorem veluImage_nondeg {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] {xP yP : K} (hnsP : W.toAffine.Nonsingular xP yP)
    (Q : W.toAffine.Point) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hordQ : addOrderOf Q = ℓ)
    (hn1 : Affine.Point.equivBaseChangeSelf W.toAffine (.some xP yP hnsP) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q))
    (hn2 : Affine.Point.equivBaseChangeSelf W.toAffine
      ((2 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q))
    (hn3 : Affine.Point.equivBaseChangeSelf W.toAffine
      ((3 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)) :
    let Φ : AddSubgroup (W.toAffine⁄K).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)
    have hfinΦ : Finite Φ :=
      finite_zmultiples_of_addOrderOf hℓ (by rw [AddEquiv.addOrderOf_eq]; exact hordQ)
    let _ : Fintype Φ := Fintype.ofFinite Φ
    veluImageY W.toAffine Φ (-(Affine.Point.some xP yP hnsP)) ≠
      veluImageY W.toAffine Φ (.some xP yP hnsP) ∧
    veluImageX W.toAffine Φ (.some xP yP hnsP) ≠
      veluImageX W.toAffine Φ ((2 : ℕ) • (.some xP yP hnsP)) := by
  classical
  intro Φ hfinΦ _
  let Kbar := AlgebraicClosure K
  let j := algebraMap K Kbar
  have hnsP_bar : (W.map j).toAffine.Nonsingular (j xP) (j yP) :=
    (W.toAffine.map_nonsingular j.injective xP yP).mpr hnsP
  have hmap_neg := (veluImage_mapAlong j W Q hℓ hordQ (-(.some xP yP hnsP))).2
  have hmap_pos := veluImage_mapAlong j W Q hℓ hordQ (.some xP yP hnsP)
  have hmap_two := (veluImage_mapAlong j W Q hℓ hordQ ((2 : ℕ) • (.some xP yP hnsP))).1
  have hQbar_ord : addOrderOf (mapAlongHom j W Q) = ℓ :=
    (addOrderOf_injective (mapAlongHom j W) (Affine.Point.mapAlong_injective j j.injective) Q).trans
      hordQ
  let Φbar : AddSubgroup ((W.map j).toAffine⁄Kbar).toAffine.Point :=
    AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf (W.map j).toAffine (mapAlongHom j W Q))
  have hfinΦbar : Finite Φbar :=
    finite_zmultiples_of_addOrderOf hℓ (by rw [AddEquiv.addOrderOf_eq]; exact hQbar_ord)
  let _ : Fintype Φbar := Fintype.ofFinite Φbar
  have hn1_bar := by
    have h := notMem_zmultiples_mapAlong j W Q hnsP 1 (by simpa using hn1)
    simpa only [one_nsmul] using h
  have hn2_bar := notMem_zmultiples_mapAlong j W Q hnsP 2 hn2
  have hn3_bar := notMem_zmultiples_mapAlong j W Q hnsP 3 hn3
  have hbar := veluImage_nondeg_of_isSepClosed (W.map j) Φbar hnsP_bar hn1_bar hn2_bar hn3_bar
  have hPbar : mapAlongHom j W (.some xP yP hnsP) = .some (j xP) (j yP) hnsP_bar :=
    Affine.Point.mapAlong_some j j.injective hnsP
  refine ⟨fun heq ↦ hbar.1 ?_, fun heq ↦ hbar.2 ?_⟩
  · have h := congrArg j heq
    rw [hmap_neg, hmap_pos.2, map_neg, hPbar] at h
    exact h
  · have h := congrArg j heq
    rw [hmap_pos.1, hmap_two, map_nsmul, hPbar] at h
    exact h

private theorem veluCurve_tateNormalFormCoeffs_map {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (φ : F →+* E) (W : WeierstrassCurve F) [W.IsElliptic]
    {xP yP : F} (hnsP : W.toAffine.Nonsingular xP yP) (Q : W.toAffine.Point)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hordQ : addOrderOf Q = ℓ)
    (hnot1 : Affine.Point.equivBaseChangeSelf W.toAffine (.some xP yP hnsP) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q))
    (hnot2 : Affine.Point.equivBaseChangeSelf W.toAffine
        ((2 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q))
    (hnot3 : Affine.Point.equivBaseChangeSelf W.toAffine
        ((3 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)) :
    let W_E := W.map φ
    have hW_E : W_E.IsElliptic := inferInstance
    let Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)
    have hfinΦ : Finite Φ :=
      finite_zmultiples_of_addOrderOf hℓ (by rw [AddEquiv.addOrderOf_eq]; exact hordQ)
    let _ : Fintype Φ := Fintype.ofFinite Φ
    let Q_E : W_E.toAffine.Point := mapAlongHom φ W Q
    let Φ_E : AddSubgroup (W_E.toAffine⁄E).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_E.toAffine Q_E)
    have hfinΦ_E : Finite Φ_E :=
      finite_zmultiples_of_addOrderOf hℓ (by
        rw [AddEquiv.addOrderOf_eq]
        exact (addOrderOf_injective (mapAlongHom φ W)
          (Affine.Point.mapAlong_injective φ φ.injective) Q).trans hordQ)
    let _ : Fintype Φ_E := Fintype.ofFinite Φ_E
    have hnsP_E : W_E.toAffine.Nonsingular (φ xP) (φ yP) :=
      (W.toAffine.map_nonsingular φ.injective xP yP).mpr hnsP
    have hnot1_E : Affine.Point.equivBaseChangeSelf W_E.toAffine (.some (φ xP) (φ yP) hnsP_E) ∉
        Φ_E := by
      have h := notMem_zmultiples_mapAlong φ W Q hnsP 1 (by simpa using hnot1)
      simpa only [one_nsmul] using h
    φ (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W.toAffine Φ,
          .some (veluImageX W.toAffine Φ (.some xP yP hnsP))
            (veluImageY W.toAffine Φ (.some xP yP hnsP))
            (nonsingular_veluImage W.toAffine Φ hnsP hnot1)⟩).1 =
      (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W_E.toAffine Φ_E,
          .some (veluImageX W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
            (veluImageY W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
            (nonsingular_veluImage W_E.toAffine Φ_E hnsP_E hnot1_E)⟩).1 ∧
    φ (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W.toAffine Φ,
          .some (veluImageX W.toAffine Φ (.some xP yP hnsP))
            (veluImageY W.toAffine Φ (.some xP yP hnsP))
            (nonsingular_veluImage W.toAffine Φ hnsP hnot1)⟩).2 =
      (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W_E.toAffine Φ_E,
          .some (veluImageX W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
            (veluImageY W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
            (nonsingular_veluImage W_E.toAffine Φ_E hnsP_E hnot1_E)⟩).2 := by
  intro W_E hW_E Φ hfinΦ _ Q_E Φ_E hfinΦ_E _ hnsP_E hnot1_E
  have hmp_P : mapAlongHom φ W (.some xP yP hnsP) = .some (φ xP) (φ yP) hnsP_E :=
    Affine.Point.mapAlong_some φ φ.injective hnsP
  have hveluX (R : W.toAffine.Point) :
      φ (veluImageX W.toAffine Φ R) = veluImageX W_E.toAffine Φ_E (mapAlongHom φ W R) :=
    (veluImage_mapAlong φ W Q hℓ hordQ R).1
  have hveluY (R : W.toAffine.Point) :
      φ (veluImageY W.toAffine Φ R) = veluImageY W_E.toAffine Φ_E (mapAlongHom φ W R) :=
    (veluImage_mapAlong φ W Q hℓ hordQ R).2
  have hordQ_E : addOrderOf Q_E = ℓ :=
    (addOrderOf_injective (mapAlongHom φ W) (Affine.Point.mapAlong_injective φ φ.injective) Q).trans
      hordQ
  have hnot2_E := notMem_zmultiples_mapAlong φ W Q hnsP 2 hnot2
  have hnot3_E := notMem_zmultiples_mapAlong φ W Q hnsP 3 hnot3
  have hnondegF := veluImage_nondeg W hnsP Q hℓ hordQ hnot1 hnot2 hnot3
  have hnondegE := veluImage_nondeg W_E hnsP_E Q_E hℓ hordQ_E hnot1_E hnot2_E hnot3_E
  have h2ne0 : (2 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point) ≠ 0 :=
    fun h0 ↦ hnot2 (by rw [h0, map_zero]; exact Φ.zero_mem)
  obtain ⟨x2, y2, hns2, h2eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h2ne0
  have hns2_E : W_E.toAffine.Nonsingular (φ x2) (φ y2) :=
    (W.toAffine.map_nonsingular φ.injective x2 y2).mpr hns2
  have hmp2 : mapAlongHom φ W (.some x2 y2 hns2) = .some (φ x2) (φ y2) hns2_E :=
    Affine.Point.mapAlong_some φ φ.injective hns2
  have h2eq_E : (2 : ℕ) • (Affine.Point.some (φ xP) (φ yP) hnsP_E : W_E.toAffine.Point) =
      .some (φ x2) (φ y2) hns2_E := by
    have := congrArg (mapAlongHom φ W) h2eq
    rw [map_nsmul, hmp_P, hmp2] at this; exact this
  -- Identify all 5 Weierstrass coefficients of `(Affine.veluCurve W Φ).map φ`
  have ha1 : φ (Affine.veluCurve W.toAffine Φ).a₁ = (Affine.veluCurve W_E.toAffine Φ_E).a₁ := by
    rw [veluCurve_a₁, veluCurve_a₁]; rfl
  have ha2 : φ (Affine.veluCurve W.toAffine Φ).a₂ = (Affine.veluCurve W_E.toAffine Φ_E).a₂ := by
    rw [veluCurve_a₂, veluCurve_a₂]; rfl
  have ha3_F : (Affine.veluCurve W.toAffine Φ).a₃ = W.a₃ :=
    veluCurve_a₃ W.toAffine Φ hnsP hnot1 hnondegF.1
  have ha3_E : (Affine.veluCurve W_E.toAffine Φ_E).a₃ = W_E.a₃ :=
    veluCurve_a₃ W_E.toAffine Φ_E hnsP_E hnot1_E hnondegE.1
  have ha3 : φ (Affine.veluCurve W.toAffine Φ).a₃ = (Affine.veluCurve W_E.toAffine Φ_E).a₃ := by
    rw [ha3_F, ha3_E]; rfl
  have ha4 : φ (Affine.veluCurve W.toAffine Φ).a₄ = (Affine.veluCurve W_E.toAffine Φ_E).a₄ := by
    rw [veluCurve_a₄_eq W.toAffine Φ hnsP hns2 hnot1 (h2eq ▸ hnot2) ha3_F (h2eq ▸ hnondegF.2),
      veluCurve_a₄_eq W_E.toAffine Φ_E hnsP_E hns2_E hnot1_E (h2eq_E ▸ hnot2_E) ha3_E
        (h2eq_E ▸ hnondegE.2)]
    simp only [map_div₀, map_sub, map_add, map_mul, map_pow, hveluX, hveluY, hmp_P, hmp2]; rfl
  have ha6 : φ (Affine.veluCurve W.toAffine Φ).a₆ = (Affine.veluCurve W_E.toAffine Φ_E).a₆ := by
    rw [veluCurve_a₆_eq W.toAffine Φ hnsP hnot1 ha3_F,
      veluCurve_a₆_eq W_E.toAffine Φ_E hnsP_E hnot1_E ha3_E]
    simp only [map_sub, map_add, map_mul, map_pow, hveluX, hveluY, hmp_P, ha4]; rfl
  have hVmap : (Affine.veluCurve W.toAffine Φ).map φ = Affine.veluCurve W_E.toAffine Φ_E := by
    ext <;> assumption
  have hψ2_map : φ ((Affine.veluCurve W.toAffine Φ).ψ₂.evalEval
      (veluImageX W.toAffine Φ (.some xP yP hnsP))
      (veluImageY W.toAffine Φ (.some xP yP hnsP))) =
      (Affine.veluCurve W_E.toAffine Φ_E).ψ₂.evalEval
        (veluImageX W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
        (veluImageY W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E)) := by
    have h := Polynomial.map_mapRingHom_evalEval φ (Affine.veluCurve W.toAffine Φ).ψ₂
      (veluImageX W.toAffine Φ (.some xP yP hnsP)) (veluImageY W.toAffine Φ (.some xP yP hnsP))
    rw [← WeierstrassCurve.map_ψ₂, hVmap, hveluX, hveluY, hmp_P] at h
    exact h.symm
  have hΨ3_map : φ ((Affine.veluCurve W.toAffine Φ).Ψ₃.eval
      (veluImageX W.toAffine Φ (.some xP yP hnsP))) =
      (Affine.veluCurve W_E.toAffine Φ_E).Ψ₃.eval
        (veluImageX W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E)) := by
    have h := Polynomial.eval_map_apply (f := φ)
      (x := veluImageX W.toAffine Φ (.some xP yP hnsP)) (p := (Affine.veluCurve W.toAffine Φ).Ψ₃)
    rw [← WeierstrassCurve.map_Ψ₃, hVmap, hveluX, hmp_P] at h
    exact h.symm
  constructor
  · rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    simp only [map_mul, map_add, map_sub, map_pow, map_inv₀, map_ofNat, ha1, ha2, ha4,
      hveluX, hveluY, hmp_P, hψ2_map, hΨ3_map]
  · rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    simp only [map_mul, map_pow, map_inv₀, hψ2_map, hΨ3_map]

/-! #### Algebraic Vélu Quotient over `FractionRing (Y1EllCoordRing hL hℓ)` and `algHeckeComap₂` -/

private theorem exists_sim_Q_point {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1SimCoordRing L ℓ) := isDomain_y1SimCoordRing hL hℓ hcop
    let K_sim := FractionRing (Y1SimCoordRing L ℓ)
    ∀ [DecidableEq K_sim],
    let φ₁F : K_sim →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
      IsFractionRing.liftAlgHom (g := yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le)
        (yOneSimCoordToMeromorphicX1Upper1_injective hL hℓ hcop)
    let W_sim : WeierstrassCurve K_sim := tateNormalForm
      (algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalA L)))
      (algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalB L)))
    ∃ (xQs yQs : K_sim) (hnsQs : W_sim.toAffine.Nonsingular xQs yQs),
      addOrderOf (Affine.Point.some xQs yQs hnsQs : W_sim.toAffine.Point) = ℓ ∧
      φ₁F xQs = xQFunc (L := L) (ℓ := ℓ) (by omega) hℓ.two_le ∧
      φ₁F yQs = yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ.two_le := by
  intro _ K_sim _ φ₁F W_sim
  have hφ₁F_alg (x : Y1SimCoordRing L ℓ) :
      φ₁F (algebraMap (Y1SimCoordRing L ℓ) K_sim x) =
        yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le x := by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  let a_sim : K_sim :=
    algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalA L))
  let b_sim : K_sim :=
    algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalB L))
  have hW_map : W_sim.map φ₁F.toRingHom = tateCurveUpper1 L ℓ := by
    have hA : φ₁F a_sim = comapUpper1ToX1 L ℓ (tateA L) := by
      rw [hφ₁F_alg, yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
        y1CoordRingToMeromorphicX1_universalA]
    have hB : φ₁F b_sim = comapUpper1ToX1 L ℓ (tateB L) := by
      rw [hφ₁F_alg, yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
        y1CoordRingToMeromorphicX1_universalB]
    dsimp only [W_sim]
    rw [map_tateNormalForm]
    change tateNormalForm (φ₁F a_sim) (φ₁F b_sim) = tateCurveUpper1 L ℓ
    rw [hA, hB, tateCurveUpper1_eq]
  have hW_sim_ell : W_sim.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro h0
    have h1 : (tateCurveUpper1 L ℓ).Δ = 0 := by rw [← hW_map, map_Δ, h0, map_zero]
    exact (isElliptic_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)).isUnit.ne_zero h1
  -- Construct the classifying arrow `k_sim : ellObjOfWeierstrass W_sim ⟶ yOneSim L ℓ`
  let ι_sim : Y1SimCoordRing L ℓ →ₐ[ℂ] K_sim := IsScalarTower.toAlgHom ℂ (Y1SimCoordRing L ℓ) K_sim
  let g_sim : Spec (.of K_sim) ⟶ (yOneSim L ℓ).base := specOfAlgHom ι_sim
  let ι₁ : Y1CoordRing L →ₐ[ℂ] K_sim := ι_sim.comp (yOneSimForgetCoord L ℓ)
  have hg₁ : g_sim ≫ (yOneSimForget L ℓ).base = specOfAlgHom ι₁ :=
    specOfAlgHom_comp_yOneSimForget ι_sim
  let φ_sim : ULift.{0} UniversalTate.Ring →+* K_sim :=
    ι₁.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
      ((EllObj.yOneι specC L).base ≫ prod.snd).appTop).hom)
  have hsim_tate : specOfAlgHom ι₁ ≫ (EllObj.yOneι specC L).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom φ_sim) :=
    specOfAlgHom_comp_yOneι_snd ι₁
  have hWsim_map : UniversalTate.curveULift.{0}.map φ_sim = W_sim :=
    map_universalTate_curveULift_yOne ι₁
  let k_sim_yOne : ellObjOfWeierstrass W_sim ⟶ EllObj.yOne specC L := by
    have htot : (toUniversalTateOfTate hW_sim_ell).base =
        specOfAlgHom ι₁ ≫ (EllObj.yOneι specC L).base := by
      apply prod.hom_ext
      · rw [Category.assoc, ← EllObj.yOne_structureMap,
          specOfAlgHom_comp (y1CoordRing_algebraMap_eq L) ι₁]
        exact (toUniversalTateOfTate hW_sim_ell).base_structureMap
      · rw [toUniversalTateOfTate_base_snd, Category.assoc, hsim_tate]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
        have hlift := UniversalTate.eq_lift hW_sim_ell.isUnit (f := φ_sim.comp
          (ULift.ringEquiv.symm : UniversalTate.Ring ≃+* ULift.{0} UniversalTate.Ring).toRingHom)
          (by rw [← map_map, ← UniversalTate.curveULift_eq, hWsim_map])
        exact congrArg (fun ρ : UniversalTate.Ring →+* K_sim ↦ ρ x.down) hlift.symm
    exact EllObj.Hom.lift (EllObj.yOneι specC L) (toUniversalTateOfTate hW_sim_ell)
      (specOfAlgHom ι₁) htot.symm
  let k_sim : ellObjOfWeierstrass W_sim ⟶ yOneSim L ℓ :=
    EllObj.Hom.lift (yOneSimForget L ℓ) k_sim_yOne g_sim (by
      rw [EllObj.Hom.lift_base]; exact hg₁)
  let Q_sim : W_sim.toAffine.Point :=
    (W_sim.toEllipticCurveGeomPointsMulEquiv
      (EllipticCurveGeom.pointsPullback k_sim.isPullback k_sim.zero_total
        (yOneSimUniversalQ L ℓ))).toAdd
  have hordQ_sim : addOrderOf Q_sim = ℓ := by
    have hnaive := (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ).pointsPullback
      k_sim.isPullback k_sim.zero_total
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective W_sim.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        W_sim.toEllipticCurveGeomPointsMulEquiv.injective] at hnaive
    rw [show W_sim.toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd Q_sim from rfl,
      orderOf_ofAdd_eq_addOrderOf] at hnaive
    exact hnaive
  -- Show `Q_sim` maps to `meromorphicPointQ` under `φ₁F`
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  have hcomp_sim : ellObjOfWeierstrassEq hW_map ≫ ellObjMapOfAlgHom W_sim φ₁F ≫ k_sim =
      tateCurveUpper1ToYOneSim hL hℓ.two_le := by
    have hbase_eq : (ellObjOfWeierstrassEq hW_map ≫ ellObjMapOfAlgHom W_sim φ₁F ≫ k_sim).base =
        (tateCurveUpper1ToYOneSim hL hℓ.two_le).base := by
      have h1 : (ellObjOfWeierstrassEq hW_map ≫ ellObjMapOfAlgHom W_sim φ₁F ≫ k_sim).base =
          Spec.map (CommRingCat.ofHom φ₁F.toRingHom) ≫ g_sim := by
        rw [EllObj.comp_base, EllObj.comp_base, ellObjOfWeierstrassEq_base, Category.id_comp,
          ellObjMapOfAlgHom_base]
        dsimp only [k_sim]
        rw [EllObj.Hom.lift_base]
      rw [h1, ← specOfAlgHom_algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ)
        (tateCurveUpper1ToYOneSim hL hℓ.two_le).base
        (tateCurveUpper1ToYOneSim hL hℓ.two_le).base_structureMap]
      have halg : algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ)
          (Spec.map (CommRingCat.ofHom φ₁F.toRingHom) ≫ g_sim)
          (by dsimp only [g_sim]
              rw [Category.assoc, specOfAlgHom_comp (y1SimCoordRing_algebraMap_eq L ℓ) ι_sim,
                ← Spec.map_comp]
              congr 1; exact CommRingCat.hom_ext (RingHom.ext fun c ↦ φ₁F.commutes c)) =
          yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le := by
        rw [algHomOfSpec_comp_specMap (y1SimCoordRing_algebraMap_eq L ℓ) g_sim
          (specOfAlgHom_comp (y1SimCoordRing_algebraMap_eq L ℓ) ι_sim) φ₁F,
          algHomOfSpec_specOfAlgHom]
        exact AlgHom.ext fun y ↦ hφ₁F_alg y
      rw [← yOneSimCoordToMeromorphicX1Upper1_eq hL hℓ.two_le, ← halg, specOfAlgHom_algHomOfSpec]
    refine EllObj.hom_ext_of_comp (yOneSimForget L ℓ) ?_ hbase_eq
    refine (EllObj.existsUnique_hom_yOne (B := specC) (N := L)
      (X := ellObjOfWeierstrass (tateCurveUpper1 L ℓ)) (by omega)
      (tateCurveUpper1_isOfNaiveExactOrder_P (by omega))).unique ?_
      (by simpa [Category.assoc] using (tateCurveUpper1ToYOneSim_spec hL hℓ.two_le).2)
    have hpb_k_sim : EllipticCurveGeom.pointsPullback
          (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
          (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
          (EllObj.universalTatePoint specC) =
        affineSection W_sim (equation_tateNormalForm_zero a_sim b_sim) := by
      rw [pointsPullback_congr_hom (show k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L =
          toUniversalTateOfTate hW_sim_ell by
          rw [← Category.assoc, EllObj.Hom.lift_comp, EllObj.Hom.lift_comp]),
        pointsPullback_toUniversalTateOfTate]
    rw [pointsPullback_congr_hom (show ((ellObjOfWeierstrassEq hW_map ≫
            ellObjMapOfAlgHom W_sim φ₁F ≫ k_sim) ≫ yOneSimForget L ℓ) ≫ EllObj.yOneι specC L =
          ellObjOfWeierstrassEq hW_map ≫ ellObjMapOfAlgHom W_sim φ₁F ≫
            (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) by
          rw [Category.assoc, Category.assoc, Category.assoc])]
    exact pointsPullback_comp_map_eq_affineSection W_sim φ₁F hW_map
      (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) (EllObj.universalTatePoint specC)
      (map_zero _) (map_zero _) (equation_tateNormalForm_zero a_sim b_sim) _ hpb_k_sim
  have hQ_sim_ne0 : Q_sim ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hordQ_sim; have := hℓ.two_le; omega
  obtain ⟨xQs, yQs, hnsQs, hQs_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ_sim_ne0
  have hQ_sim_map : φ₁F xQs = xQFunc (L := L) (ℓ := ℓ) (by omega) hℓ.two_le ∧
      φ₁F yQs = yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ.two_le := by
    have hsec_sim : EllipticCurveGeom.pointsPullback k_sim.isPullback k_sim.zero_total
        (yOneSimUniversalQ L ℓ) = affineSection W_sim hnsQs.1 :=
      W_sim.toEllipticCurveGeomPointsMulEquiv.injective (Multiplicative.toAdd.injective (by
        rw [toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection]; exact hQs_eq))
    have hpb := congrArg (fun k : ellObjOfWeierstrass (tateCurveUpper1 L ℓ) ⟶ yOneSim L ℓ ↦
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimUniversalQ L ℓ)) hcomp_sim
    have hEq_mapped : (tateCurveUpper1 L ℓ).toAffine.Equation (φ₁F xQs) (φ₁F yQs) :=
      hW_map ▸ (W_sim.toAffine.map_equation φ₁F.toRingHom.injective xQs yQs).mpr hnsQs.1
    rw [pointsPullback_comp_map_eq_affineSection W_sim φ₁F hW_map k_sim (yOneSimUniversalQ L ℓ)
        rfl rfl hnsQs.1 hEq_mapped hsec_sim,
      (tateCurveUpper1ToYOneSim_spec hL hℓ.two_le).1] at hpb
    have hleft := congrArg Over.Hom.left hpb
    rw [affineSection_left, affineSection_left, cancel_mono] at hleft
    exact (projModelAffinePoint_inj _).mp hleft
  exact ⟨xQs, yQs, hnsQs, hQs_eq ▸ hordQ_sim, hQ_sim_map.1, hQ_sim_map.2⟩

private theorem exists_veluQuotient_in_Y1EllFractionField {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    ∃ a₀ b₀ : FractionRing (Y1EllCoordRing hL hℓ.two_le),
      y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop a₀ = heckeComap₂ hcop (tateA L) ∧
      y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop b₀ = heckeComap₂ hcop (tateB L) := by
  classical
  intro _
  let _ : IsDomain (Y1SimCoordRing L ℓ) := isDomain_y1SimCoordRing hL hℓ hcop
  let K_sim := FractionRing (Y1SimCoordRing L ℓ)
  let φ₁F : K_sim →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
    IsFractionRing.liftAlgHom (g := yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le)
      (yOneSimCoordToMeromorphicX1Upper1_injective hL hℓ hcop)
  have hφ₁F_alg (x : Y1SimCoordRing L ℓ) :
      φ₁F (algebraMap (Y1SimCoordRing L ℓ) K_sim x) =
        yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le x := by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  let a_sim : K_sim :=
    algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalA L))
  let b_sim : K_sim :=
    algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalB L))
  let W_sim : WeierstrassCurve K_sim := tateNormalForm a_sim b_sim
  have hW_map : W_sim.map φ₁F.toRingHom = tateCurveUpper1 L ℓ := by
    have hA : φ₁F a_sim = comapUpper1ToX1 L ℓ (tateA L) := by
      rw [hφ₁F_alg, yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
        y1CoordRingToMeromorphicX1_universalA]
    have hB : φ₁F b_sim = comapUpper1ToX1 L ℓ (tateB L) := by
      rw [hφ₁F_alg, yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
        y1CoordRingToMeromorphicX1_universalB]
    dsimp only [W_sim]
    rw [map_tateNormalForm]
    change tateNormalForm (φ₁F a_sim) (φ₁F b_sim) = tateCurveUpper1 L ℓ
    rw [hA, hB, tateCurveUpper1_eq]
  have hW_sim_ell : W_sim.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro h0
    have h1 : (tateCurveUpper1 L ℓ).Δ = 0 := by rw [← hW_map, map_Δ, h0, map_zero]
    exact (isElliptic_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)).isUnit.ne_zero h1
  have hb_sim : b_sim ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ hW_sim_ell.isUnit).ne_zero
  obtain ⟨xQs, yQs, hnsQs, hordQ_sim, hxQs_map, hyQs_map⟩ := exists_sim_Q_point hL hℓ hcop
  let Q_sim : W_sim.toAffine.Point := .some xQs yQs hnsQs
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  -- Apply `veluCurve_tateNormalFormCoeffs_map` along `φ₁F.toRingHom`
  have hnot_sim (r : ℕ) (hr0 : 0 < r) (hrL : r < L) :
      Affine.Point.equivBaseChangeSelf W_sim.toAffine
        (r • (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim) :
          W_sim.toAffine.Point)) ∉
        AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_sim.toAffine Q_sim) := by
    rintro ⟨m, hm⟩
    dsimp only at hm
    apply nsmul_meromorphicPointP_notMem_upper1Kernel hL hℓ.two_le hcop hr0 hrL
    rw [upper1KernelSubgroup_eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m, ?_⟩
    have h1 : m • Q_sim = r • (Affine.Point.some 0 0
        (nonsingular_tateNormalForm_zero a_sim hb_sim) : W_sim.toAffine.Point) :=
      (Affine.Point.equivBaseChangeSelf W_sim.toAffine).injective (by
        rw [map_zsmul]; exact hm)
    have h2 := congrArg (mapAlongHom φ₁F.toRingHom W_sim) h1
    rw [map_zsmul, map_nsmul] at h2
    have htr : ∀ {W₁ W₂ : WeierstrassCurve (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))}
        [W₁.IsElliptic] [W₂.IsElliptic] (_h : W₁ = W₂)
        {x₁ y₁ x₂ y₂ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)}
        (h1 : W₁.toAffine.Nonsingular x₁ y₁) (h2 : W₂.toAffine.Nonsingular x₂ y₂)
        (_hx : x₁ = x₂) (_hy : y₁ = y₂)
        {p1 : W₁.toAffine.Nonsingular 0 0} {p2 : W₂.toAffine.Nonsingular 0 0},
        m • (Affine.Point.some x₁ y₁ h1 : W₁.toAffine.Point) =
          r • (Affine.Point.some 0 0 p1 : W₁.toAffine.Point) →
        m • Affine.Point.equivBaseChangeSelf W₂.toAffine (.some x₂ y₂ h2) =
          Affine.Point.equivBaseChangeSelf W₂.toAffine (r • .some 0 0 p2) := by
      rintro _ _ _ _ rfl _ _ _ _ _ _ rfl rfl _ _ heq
      rw [← map_zsmul, heq]
    have hns0_map : (W_sim.map φ₁F.toRingHom).toAffine.Nonsingular 0 0 := by
      have h := (W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective 0 0).mpr
        (nonsingular_tateNormalForm_zero a_sim hb_sim)
      rwa [map_zero] at h
    have hbase' : m • (Affine.Point.some (φ₁F xQs) (φ₁F yQs)
          ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective xQs yQs).mpr hnsQs) :
            (W_sim.map φ₁F.toRingHom).toAffine.Point) =
        r • (Affine.Point.some 0 0 hns0_map : (W_sim.map φ₁F.toRingHom).toAffine.Point) := by
      have hq : mapAlongHom φ₁F.toRingHom W_sim Q_sim =
          .some (φ₁F xQs) (φ₁F yQs)
            ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective xQs yQs).mpr hnsQs) :=
        Affine.Point.mapAlong_some φ₁F.toRingHom φ₁F.toRingHom.injective hnsQs
      have hp : mapAlongHom φ₁F.toRingHom W_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)) = .some 0 0 hns0_map := by
        rw [show mapAlongHom φ₁F.toRingHom W_sim
            (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)) =
          .some (φ₁F.toRingHom 0) (φ₁F.toRingHom 0) _ from
            Affine.Point.mapAlong_some φ₁F.toRingHom φ₁F.toRingHom.injective _]
        simp [map_zero]
      rw [hq, hp] at h2; exact h2
    rw [meromorphicPointP_eq, meromorphicPointQ_eq]
    exact htr hW_map _ (nonsingular_xQFunc_yQFunc (by omega) hℓ.two_le) hxQs_map hyQs_map
      (p2 := nonsingular_zero_tateCurveUpper1 (by omega)) hbase'
  have hvelu_map := veluCurve_tateNormalFormCoeffs_map φ₁F.toRingHom W_sim
    (nonsingular_tateNormalForm_zero a_sim hb_sim) Q_sim hℓ.two_le hordQ_sim
    (by simpa using hnot_sim 1 (by omega) (by omega))
    (hnot_sim 2 (by omega) (by omega)) (hnot_sim 3 (by omega) (by omega))
  -- Extract `(a_Q, b_Q)` in `K_sim` and compare with `tateNormalFormCoeffs_veluQuotient_upper1`
  let Φ_sim : AddSubgroup (W_sim.toAffine⁄K_sim).toAffine.Point :=
    AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_sim.toAffine Q_sim)
  have hfinΦ_sim : Finite Φ_sim :=
    finite_zmultiples_of_addOrderOf hℓ.two_le (by rw [AddEquiv.addOrderOf_eq]; exact hordQ_sim)
  let _ : Fintype Φ_sim := Fintype.ofFinite Φ_sim
  let a_Q : K_sim := (PointedWeierstrassCurve.tateNormalFormCoeffs
    ⟨Affine.veluCurve W_sim.toAffine Φ_sim,
      .some (veluImageX W_sim.toAffine Φ_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
        (veluImageY W_sim.toAffine Φ_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
        (nonsingular_veluImage W_sim.toAffine Φ_sim
          (nonsingular_tateNormalForm_zero a_sim hb_sim)
          (by simpa using hnot_sim 1 (by omega) (by omega)))⟩).1
  let b_Q : K_sim := (PointedWeierstrassCurve.tateNormalFormCoeffs
    ⟨Affine.veluCurve W_sim.toAffine Φ_sim,
      .some (veluImageX W_sim.toAffine Φ_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
        (veluImageY W_sim.toAffine Φ_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
        (nonsingular_veluImage W_sim.toAffine Φ_sim
          (nonsingular_tateNormalForm_zero a_sim hb_sim)
          (by simpa using hnot_sim 1 (by omega) (by omega)))⟩).2
  have hAB_upper1 : φ₁F a_Q = comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateA L)) ∧
      φ₁F b_Q = comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateB L)) := by
    have hcoeff1 := tateNormalFormCoeffs_veluQuotient_upper1 hL hℓ hcop
    have htr_velu : ∀ {W₁ W₂ : WeierstrassCurve (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))}
        [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂)
        {Q₁ : W₁.toAffine.Point} {Q₂ : W₂.toAffine.Point}
        (_hQ : Equiv.cast (congrArg (fun E : WeierstrassCurve _ ↦ E.toAffine.Point) h) Q₁ = Q₂)
        {x₁ y₁ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)} (_hx : x₁ = 0) (_hy : y₁ = 0)
        (hns1 : W₁.toAffine.Nonsingular x₁ y₁) (hns2 : W₂.toAffine.Nonsingular 0 0)
        (Φ₁ : AddSubgroup (W₁.toAffine⁄_).toAffine.Point) [inst₁ : Fintype Φ₁]
        (Φ₂ : AddSubgroup (W₂.toAffine⁄_).toAffine.Point) [inst₂ : Fintype Φ₂]
        (_hΦ : Φ₁ = AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W₁.toAffine Q₁))
        (_hΦ2 : Φ₂ = AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W₂.toAffine Q₂))
        (hn1 : Affine.Point.equivBaseChangeSelf W₁.toAffine (.some x₁ y₁ hns1) ∉ Φ₁)
        (hn2 : Affine.Point.equivBaseChangeSelf W₂.toAffine (.some 0 0 hns2) ∉ Φ₂),
        PointedWeierstrassCurve.tateNormalFormCoeffs
          ⟨Affine.veluCurve W₁.toAffine Φ₁,
            .some (veluImageX W₁.toAffine Φ₁ (.some x₁ y₁ hns1))
              (veluImageY W₁.toAffine Φ₁ (.some x₁ y₁ hns1))
              (nonsingular_veluImage W₁.toAffine Φ₁ hns1 hn1)⟩ =
        PointedWeierstrassCurve.tateNormalFormCoeffs
          ⟨Affine.veluCurve W₂.toAffine Φ₂,
            .some (veluImageX W₂.toAffine Φ₂ (.some 0 0 hns2))
              (veluImageY W₂.toAffine Φ₂ (.some 0 0 hns2))
              (nonsingular_veluImage W₂.toAffine Φ₂ hns2 hn2)⟩ := by
      rintro _ _ _ _ rfl _ _ rfl _ _ rfl rfl _ _ Φ₁ inst₁ Φ₂ inst₂ rfl rfl _ _
      have : inst₁ = inst₂ := Subsingleton.elim _ _
      subst this; rfl
    let Q_E : (W_sim.map φ₁F.toRingHom).toAffine.Point := mapAlongHom φ₁F.toRingHom W_sim Q_sim
    have hQeq_cast : Equiv.cast (congrArg (fun E : WeierstrassCurve _ ↦ E.toAffine.Point) hW_map)
        Q_E = meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ.two_le := by
      have htrQ : ∀ {W₁ W₂ : WeierstrassCurve (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))}
          (h : W₁ = W₂) {x₁ y₁ x₂ y₂ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)}
          (h1 : W₁.toAffine.Nonsingular x₁ y₁) (h2 : W₂.toAffine.Nonsingular x₂ y₂),
          x₁ = x₂ → y₁ = y₂ →
          Equiv.cast (congrArg (fun E : WeierstrassCurve _ ↦ E.toAffine.Point) h)
            (.some x₁ y₁ h1) = .some x₂ y₂ h2 := by rintro _ _ rfl _ _ _ _ _ _ rfl rfl; rfl
      have hq : Q_E = .some (φ₁F xQs) (φ₁F yQs)
          ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective xQs yQs).mpr hnsQs) :=
        Affine.Point.mapAlong_some φ₁F.toRingHom φ₁F.toRingHom.injective hnsQs
      rw [hq, meromorphicPointQ_eq]
      exact htrQ hW_map _ (nonsingular_xQFunc_yQFunc (by omega) hℓ.two_le) hxQs_map hyQs_map
    have hfinΦ_E : Finite (AddSubgroup.zmultiples
        (Affine.Point.equivBaseChangeSelf (W_sim.map φ₁F.toRingHom).toAffine Q_E)) :=
      finite_zmultiples_of_addOrderOf hℓ.two_le (by
        rw [AddEquiv.addOrderOf_eq]
        exact (addOrderOf_injective (mapAlongHom φ₁F.toRingHom W_sim)
          (Affine.Point.mapAlong_injective _ _) Q_sim).trans hordQ_sim)
    let _ : Fintype (AddSubgroup.zmultiples
        (Affine.Point.equivBaseChangeSelf (W_sim.map φ₁F.toRingHom).toAffine Q_E)) :=
      Fintype.ofFinite _
    have hn1_E : Affine.Point.equivBaseChangeSelf (W_sim.map φ₁F.toRingHom).toAffine
        (.some (φ₁F.toRingHom 0) (φ₁F.toRingHom 0)
          ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective 0 0).mpr
            (nonsingular_tateNormalForm_zero a_sim hb_sim))) ∉
        AddSubgroup.zmultiples
          (Affine.Point.equivBaseChangeSelf (W_sim.map φ₁F.toRingHom).toAffine Q_E) := by
      rintro ⟨m, hm⟩
      dsimp only at hm
      have hm' : m • mapAlongHom φ₁F.toRingHom W_sim Q_sim =
          .some (φ₁F.toRingHom 0) (φ₁F.toRingHom 0)
            ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective 0 0).mpr
              (nonsingular_tateNormalForm_zero a_sim hb_sim)) :=
        (Affine.Point.equivBaseChangeSelf (W_sim.map φ₁F.toRingHom).toAffine).injective
          (by rw [map_zsmul]; exact hm)
      rw [← map_zsmul, ← Affine.Point.mapAlong_some φ₁F.toRingHom φ₁F.toRingHom.injective
        (nonsingular_tateNormalForm_zero a_sim hb_sim)] at hm'
      have hsim := Affine.Point.mapAlong_injective φ₁F.toRingHom φ₁F.toRingHom.injective hm'
      exact hnot_sim 1 (by omega) (by omega) ⟨m, by dsimp only; rw [← map_zsmul, hsim, one_nsmul]⟩
    have hn2_E : Affine.Point.equivBaseChangeSelf (tateCurveUpper1 L ℓ).toAffine
        (.some 0 0 (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))) ∉
        upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ.two_le := by
      simpa [meromorphicPointP_eq] using
        nsmul_meromorphicPointP_notMem_upper1Kernel hL hℓ.two_le hcop (r := 1) (by omega) (by omega)
    have hEq := htr_velu hW_map hQeq_cast (map_zero φ₁F.toRingHom) (map_zero φ₁F.toRingHom)
      ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective 0 0).mpr
        (nonsingular_tateNormalForm_zero a_sim hb_sim))
      (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))
      (AddSubgroup.zmultiples
        (Affine.Point.equivBaseChangeSelf (W_sim.map φ₁F.toRingHom).toAffine Q_E))
      (upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ.two_le)
      rfl (upper1KernelSubgroup_eq (L := L) (ℓ := ℓ) (by omega) hℓ.two_le) hn1_E hn2_E
    refine ⟨?_, ?_⟩
    · change φ₁F.toRingHom a_Q = _
      rw [hvelu_map.1, congrArg Prod.fst hEq, congrArg Prod.fst hcoeff1]
    · change φ₁F.toRingHom b_Q = _
      rw [hvelu_map.2, congrArg Prod.snd hEq, congrArg Prod.snd hcoeff1]
  -- Descend `a_Q` and `b_Q` from `K_sim` to `FractionRing (Y1EllCoordRing hL hℓ.two_le)`
  have hmaps_incl : nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le) ≤
      Submonoid.comap (Y1EllCoordRing hL hℓ.two_le).val.toRingHom
        (nonZeroDivisors (Y1SimCoordRing L ℓ)) :=
    fun x hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hx (Subtype.ext (by simpa using h0))
  have hfix_frac (z₀ : K_sim) (hz₀ : ∀ c : (ZMod ℓ)ˣ, upper1DeckAut hcop c (φ₁F z₀) = φ₁F z₀) :
      ∃ b : FractionRing (Y1EllCoordRing hL hℓ.two_le),
        IsLocalization.map (M := nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le))
          (T := nonZeroDivisors (Y1SimCoordRing L ℓ)) K_sim
          (Y1EllCoordRing hL hℓ.two_le).val.toRingHom hmaps_incl b = z₀ := by
    apply exists_eq_fractionRing_fixedPoints (yOneSimDeckAction hL hℓ.two_le)
      (Y1EllCoordRing hL hℓ.two_le) (fun x ↦ by simp [mem_Y1EllCoordRing])
    intro c
    apply φ₁F.toRingHom.injective
    have hmaps_c : nonZeroDivisors (Y1SimCoordRing L ℓ) ≤
        Submonoid.comap (yOneSimDeckAction hL hℓ.two_le c).toRingHom
          (nonZeroDivisors (Y1SimCoordRing L ℓ)) :=
      fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
        ((map_ne_zero_iff _ (yOneSimDeckAction hL hℓ.two_le c).injective).mpr
          (nonZeroDivisors.ne_zero hr))
    have heq_map : ∀ w : K_sim,
        φ₁F (IsLocalization.map (M := nonZeroDivisors (Y1SimCoordRing L ℓ))
          (T := nonZeroDivisors (Y1SimCoordRing L ℓ)) K_sim
          (yOneSimDeckAction hL hℓ.two_le c).toRingHom hmaps_c w) =
          upper1DeckAut hcop c (φ₁F w) := by
      have hring : φ₁F.toRingHom.comp
            (IsLocalization.map (M := nonZeroDivisors (Y1SimCoordRing L ℓ))
            (T := nonZeroDivisors (Y1SimCoordRing L ℓ)) K_sim
            (yOneSimDeckAction hL hℓ.two_le c).toRingHom hmaps_c) =
          (upper1DeckAut hcop c).toAlgHom.toRingHom.comp φ₁F.toRingHom := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors (Y1SimCoordRing L ℓ))
        refine RingHom.ext fun r ↦ ?_
        change φ₁F (IsLocalization.map _ _ hmaps_c (algebraMap _ _ r)) =
          upper1DeckAut hcop c (φ₁F (algebraMap _ _ r))
        rw [IsLocalization.map_eq, hφ₁F_alg, hφ₁F_alg]
        change yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le (yOneSimDeckAction hL hℓ.two_le c r) =
          upper1DeckAut hcop c (yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le r)
        rw [yOneSimDeckAction_apply]
        exact yOneSimCoordToMeromorphicX1Upper1_deckAut hL hℓ.two_le hcop c r
      exact fun w ↦ congrArg (fun ρ : K_sim →+* _ ↦ ρ w) hring
    change φ₁F _ = φ₁F _
    rw [heq_map, hz₀ c]
  obtain ⟨a₀, ha₀⟩ := hfix_frac a_Q (fun c ↦ by
    rw [hAB_upper1.1]; exact upper1DeckAut_comapUpper1ToUpper0 hcop c _)
  obtain ⟨b₀, hb₀⟩ := hfix_frac b_Q (fun c ↦ by
    rw [hAB_upper1.2]; exact upper1DeckAut_comapUpper1ToUpper0 hcop c _)
  have hcomp_incl (w : FractionRing (Y1EllCoordRing hL hℓ.two_le)) :
      comapUpper1ToUpper0 L ℓ (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop w) =
        φ₁F (IsLocalization.map (M := nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le))
          (T := nonZeroDivisors (Y1SimCoordRing L ℓ)) K_sim
          (Y1EllCoordRing hL hℓ.two_le).val.toRingHom hmaps_incl w) := by
    have hring : (comapUpper1ToUpper0 L ℓ).toRingHom.comp
          (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).toRingHom =
        φ₁F.toRingHom.comp (IsLocalization.map (M := nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le))
          (T := nonZeroDivisors (Y1SimCoordRing L ℓ)) K_sim
          (Y1EllCoordRing hL hℓ.two_le).val.toRingHom hmaps_incl) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le))
      refine RingHom.ext fun r ↦ ?_
      change comapUpper1ToUpper0 L ℓ (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop
          (algebraMap _ _ r)) = φ₁F (IsLocalization.map _ _ hmaps_incl (algebraMap _ _ r))
      rw [y1EllFunctionFieldToMeromorphicX1Upper0_algebraMap,
        comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0,
        IsLocalization.map_eq, hφ₁F_alg]; rfl
    exact congrArg (fun ρ : FractionRing (Y1EllCoordRing hL hℓ.two_le) →+* _ ↦ ρ w) hring
  refine ⟨a₀, b₀, comapUpper1ToUpper0_injective L ℓ ?_, comapUpper1ToUpper0_injective L ℓ ?_⟩
  · rw [hcomp_incl, ha₀, hAB_upper1.1]
  · rw [hcomp_incl, hb₀, hAB_upper1.2]

theorem exists_algHeckeComap₂_coord {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    ∃ g₂ : Y1CoordRing L →ₐ[ℂ] FractionRing (Y1EllCoordRing hL hℓ.two_le),
      Function.Injective g₂ ∧
      (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).comp g₂ =
        (heckeComap₂ hcop).comp (y1CoordRingToMeromorphicX1 hL) := by
  classical
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  let F₀ := FractionRing (Y1EllCoordRing hL hℓ.two_le)
  obtain ⟨a₀, b₀, hAB₀⟩ := exists_veluQuotient_in_Y1EllFractionField hL hℓ hcop
  let W₀ : WeierstrassCurve F₀ := tateNormalForm a₀ b₀
  have hW₀_map : W₀.map (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).toRingHom =
      (tateCurveX1 L).map (heckeComap₂ hcop).toRingHom := by
    rw [tateCurveX1_eq]; simp [W₀, hAB₀.1, hAB₀.2]
  have hW₀_ell : W₀.IsElliptic := by
    let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro h0
    have h1 : ((tateCurveX1 L).map (heckeComap₂ hcop).toRingHom).Δ = 0 := by
      rw [← hW₀_map, map_Δ, h0, map_zero]
    have hEll : ((tateCurveX1 L).map (heckeComap₂ hcop).toRingHom).IsElliptic := inferInstance
    exact hEll.isUnit.ne_zero h1
  have hb₀ : b₀ ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ hW₀_ell.isUnit).ne_zero
  have hord₀ : W₀.toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection W₀ (equation_tateNormalForm_zero a₀ b₀)) L := by
    let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
    have hb1 : tateB L ≠ 0 :=
      (isUnit_of_isUnit_tateNormalForm_Δ (isElliptic_tateCurveX1 (by omega)).isUnit).ne_zero
    have hord_P0 : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a₀ hb₀) :
        W₀.toAffine.Point) = L := by
      refine (addOrderOf_eq_iff (by omega)).mpr ⟨?_, fun m hmL hm0 h0 ↦ ?_⟩
      · rw [← natCast_zsmul, ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
          ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero W₀
            (nonsingular_tateNormalForm_zero a₀ hb₀)]
        apply (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).toRingHom.injective
        have h := Polynomial.eval_map_apply
          (f := (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).toRingHom)
          (x := (0 : F₀)) (p := W₀.ΨSq (L : ℤ))
        rw [← WeierstrassCurve.map_ΨSq, hW₀_map, map_zero] at h
        rw [map_zero, ← h, WeierstrassCurve.map_ΨSq, ← map_zero (heckeComap₂ hcop).toRingHom,
          Polynomial.eval_map_apply]
        have hL0 : ((tateCurveX1 L).ΨSq (L : ℤ)).eval 0 = 0 := by
          rw [WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveX1 L)
            (nonsingular_tateNormalForm_zero (tateA L) hb1),
            WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul]
          have hord := addOrderOf_zero_tateCurveX1 (L := L) (by omega)
          simpa [hord] using addOrderOf_nsmul_eq_zero
            (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero (tateA L) hb1) :
              (tateCurveX1 L).toAffine.Point)
        rw [hL0, map_zero]
      · rw [← natCast_zsmul, ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
          ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero W₀
            (nonsingular_tateNormalForm_zero a₀ hb₀)] at h0
        have hm1 : ((tateCurveX1 L).ΨSq (m : ℤ)).eval 0 = 0 := by
          apply (heckeComap₂ hcop).toRingHom.injective
          have h := Polynomial.eval_map_apply (f := (heckeComap₂ hcop).toRingHom)
            (x := (0 : RiemannSurface.MeromorphicFunction (X1 L)))
            (p := (tateCurveX1 L).ΨSq (m : ℤ))
          rw [map_zero, ← h, ← WeierstrassCurve.map_ΨSq, ← hW₀_map, WeierstrassCurve.map_ΨSq,
            map_zero, ← map_zero (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).toRingHom,
            Polynomial.eval_map_apply, h0, map_zero]
        rw [WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveX1 L)
          (nonsingular_tateNormalForm_zero (tateA L) hb1),
          WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul] at hm1
        exact nsmul_ne_zero_of_lt_addOrderOf hm0.ne'
          (by rw [addOrderOf_zero_tateCurveX1 (L := L) (by omega)]; exact hmL) hm1
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective W₀.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        W₀.toEllipticCurveGeomPointsMulEquiv.injective]
    have he := toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection W₀
      (nonsingular_tateNormalForm_zero a₀ hb₀)
    rw [show W₀.toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd _ from
      Multiplicative.toAdd.injective he, orderOf_ofAdd_eq_addOrderOf]
    exact hord_P0
  obtain ⟨k₀, hk₀, -⟩ := EllObj.existsUnique_hom_yOne (B := specC) (N := L)
    (X := ellObjOfWeierstrass W₀) (by omega) hord₀
  let g₂ : Y1CoordRing L →ₐ[ℂ] F₀ :=
    algHomOfSpec (y1CoordRing_algebraMap_eq L) k₀.base k₀.base_structureMap
  have hg₂_AB := algHomOfSpec_yOne_tate_universalA_B (by omega) hW₀_ell hord₀ k₀ hk₀
  have hg₂_comp : (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).comp g₂ =
      (heckeComap₂ hcop).comp (y1CoordRingToMeromorphicX1 hL) := by
    apply y1CoordRing_algHom_ext
    · simp only [AlgHom.comp_apply, g₂, hg₂_AB.1, hAB₀.1, y1CoordRingToMeromorphicX1_universalA]
    · simp only [AlgHom.comp_apply, g₂, hg₂_AB.2, hAB₀.2, y1CoordRingToMeromorphicX1_universalB]
  have hg₂_inj : Function.Injective g₂ := by
    intro x y hxy
    apply y1CoordRingToMeromorphicX1_injective hL
    apply (heckeComap₂ hcop).toRingHom.injective
    have hx := congrArg (fun ρ : Y1CoordRing L →ₐ[ℂ] _ ↦ ρ x) hg₂_comp
    have hy := congrArg (fun ρ : Y1CoordRing L →ₐ[ℂ] _ ↦ ρ y) hg₂_comp
    simp only [AlgHom.comp_apply] at hx hy
    change (heckeComap₂ hcop) (y1CoordRingToMeromorphicX1 hL x) =
      (heckeComap₂ hcop) (y1CoordRingToMeromorphicX1 hL y)
    rw [← hx, ← hy, hxy]
  exact ⟨g₂, hg₂_inj, hg₂_comp⟩

/-- The second algebraic Hecke degeneracy embedding
`FractionRing (Y1CoordRing L) →ₐ[ℂ] FractionRing (Y1EllCoordRing hL hℓ)` classifying
`(E, P, C) ↦ (E / C, P + C)`. -/
noncomputable def algHeckeComap₂ {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    FractionRing (Y1CoordRing L) →ₐ[ℂ] FractionRing (Y1EllCoordRing hL hℓ.two_le) :=
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  IsFractionRing.liftAlgHom (g := (exists_algHeckeComap₂_coord hL hℓ hcop).choose)
    (exists_algHeckeComap₂_coord hL hℓ hcop).choose_spec.1

theorem y1EllFunctionFieldToMeromorphicX1Upper0_algHeckeComap₂ {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    ∀ x : FractionRing (Y1CoordRing L),
      y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop (algHeckeComap₂ hL hℓ hcop x) =
        heckeComap₂ hcop (y1FunctionFieldEquivMeromorphicX1 hL x) := by
  intro _ _
  have heq : (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).comp
        (algHeckeComap₂ hL hℓ hcop) =
      (heckeComap₂ hcop).comp (y1FunctionFieldEquivMeromorphicX1 hL).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (Y1CoordRing L))
    refine AlgHom.ext fun x ↦ ?_
    change y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop
        (algHeckeComap₂ hL hℓ hcop (algebraMap (Y1CoordRing L) _ x)) =
      heckeComap₂ hcop (y1FunctionFieldEquivMeromorphicX1 hL (algebraMap (Y1CoordRing L) _ x))
    rw [y1FunctionFieldEquivMeromorphicX1_algebraMap]
    have hlift : algHeckeComap₂ hL hℓ hcop (algebraMap (Y1CoordRing L) _ x) =
        (exists_algHeckeComap₂_coord hL hℓ hcop).choose x :=
      IsFractionRing.lift_algebraMap (K := FractionRing (Y1CoordRing L))
        (g := (exists_algHeckeComap₂_coord hL hℓ hcop).choose.toRingHom)
        (exists_algHeckeComap₂_coord hL hℓ hcop).choose_spec.1 x
    rw [hlift]
    exact congrArg (fun ρ : Y1CoordRing L →ₐ[ℂ] _ ↦ ρ x)
      (exists_algHeckeComap₂_coord hL hℓ hcop).choose_spec.2
  exact fun x ↦ congrArg (fun ρ : FractionRing (Y1CoordRing L) →ₐ[ℂ]
    RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) ↦ ρ x) heq

/-- **Algebraic-analytic function field isomorphism for `Y₁(L; ℓ)`**: for $L \ge 5$ and prime
$\ell \nmid L$, the classifying map induces a $\mathbb{C}$-algebra isomorphism
`FractionRing (Y1EllCoordRing hL hℓ.two_le) ≃ₐ[ℂ] ℳ(X1Upper0 L ℓ)`. -/
noncomputable def y1EllFunctionFieldEquivMeromorphicX1Upper0 {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    FractionRing (Y1EllCoordRing hL hℓ.two_le) ≃ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) := by
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
  refine AlgEquiv.ofBijective (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop)
    ⟨(y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).toRingHom.injective, ?_⟩
  have hmem₁ (f : RiemannSurface.MeromorphicFunction (X1 L)) :
      heckeComap₁ L ℓ f ∈ (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).fieldRange :=
    ⟨algHeckeComap₁ hL hℓ hcop ((y1FunctionFieldEquivMeromorphicX1 hL).symm f), by
      change y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop _ = _
      rw [y1EllFunctionFieldToMeromorphicX1Upper0_algHeckeComap₁, AlgEquiv.apply_symm_apply]⟩
  have hmem₂ (f : RiemannSurface.MeromorphicFunction (X1 L)) :
      heckeComap₂ hcop f ∈ (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).fieldRange :=
    ⟨algHeckeComap₂ hL hℓ hcop ((y1FunctionFieldEquivMeromorphicX1 hL).symm f), by
      change y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop _ = _
      rw [y1EllFunctionFieldToMeromorphicX1Upper0_algHeckeComap₂, AlgEquiv.apply_symm_apply]⟩
  have htop : (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).fieldRange = ⊤ := by
    rw [eq_top_iff, ← adjoin_heckeComap_eq_top hL hcop, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    exacts [hmem₁ (jFuncX1 L), hmem₁ (tateA L), hmem₁ (tateB L), hmem₂ (tateA L), hmem₂ (tateB L)]
  exact fun f ↦
    (by rw [htop]; trivial : f ∈ (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).fieldRange)

/-- **Algebraic-analytic intertwining of the first Hecke degeneracy map `π₁^*`**. -/
theorem y1EllFunctionFieldEquivMeromorphicX1Upper0_algHeckeComap₁ {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    ∀ x : FractionRing (Y1CoordRing L),
      y1EllFunctionFieldEquivMeromorphicX1Upper0 hL hℓ hcop (algHeckeComap₁ hL hℓ hcop x) =
        heckeComap₁ L ℓ (y1FunctionFieldEquivMeromorphicX1 hL x) := by
  exact y1EllFunctionFieldToMeromorphicX1Upper0_algHeckeComap₁ hL hℓ hcop

/-- **Algebraic-analytic intertwining of the second Hecke degeneracy map `π₂^*`**. -/
theorem y1EllFunctionFieldEquivMeromorphicX1Upper0_algHeckeComap₂ {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    ∀ x : FractionRing (Y1CoordRing L),
      y1EllFunctionFieldEquivMeromorphicX1Upper0 hL hℓ hcop (algHeckeComap₂ hL hℓ hcop x) =
        heckeComap₂ hcop (y1FunctionFieldEquivMeromorphicX1 hL x) := by
  exact y1EllFunctionFieldToMeromorphicX1Upper0_algHeckeComap₂ hL hℓ hcop

end HeckeComparison

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveComparison
