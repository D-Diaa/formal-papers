module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Burgos Green Pairs and Star-Product Calculus
In Gillet–Soulé arithmetic intersection theory (1990, *Publ. Math. Inst. Hautes Études Sci.* 72,
93–174) and its pre-log-log cohomological extension by Burgos Gil, Kramer, and Kühn (2007, *J.
Inst. Math. Jussieu* 6, 1–172, §§2.2, 4.3, 5.4), an arithmetic cycle is a triple $(Z, \omega,
\tilde{g})$ satisfying $dd^c \tilde{g} = [\omega] - \delta_Z$. While the Gillet–Soulé star product
$\tilde{g}_1 *_{\mathrm{GS}} \tilde{g}_2 = \omega_2 \bullet \tilde{g}_1 + Z_1 \bullet \tilde{g}_2$
always preserves the Green equation and yields an associative $\mathbb{R}$-algebra, commutativity
and agreement with the symmetrized Burgos star product depend on the vanishing of the Stokes defect
$\mathcal{R}(\tilde{g}_1, \tilde{g}_2) = dd^c \tilde{g}_2 \bullet \tilde{g}_1 -
dd^c \tilde{g}_1 \bullet \tilde{g}_2$. This module formalizes `BurgosGreenComplex`,
`BurgosGreenTriple`, `Ring` / `Algebra ℝ` / `CommRing` laws, the purely archimedean and
representative-shift ideals, the `DualNumber` quotient equivalence, projective and bivariate
divisor realizations, and a boundary-residue counterexample to star commutativity.
## Main declarations
- `AlgebraicGeometry.Arakelov.BurgosGreen.GreenPairCalculus.BurgosGreenComplex`, `stokesDefect`,
  `IsStokesBalanced`: Green complex, $dd^c$-closed Stokes defect, and Stokes reciprocity.
- `AlgebraicGeometry.Arakelov.BurgosGreen.GreenPairCalculus.BurgosGreenTriple`, `gilletSouleStar`,
  `burgosSymmStar`, `ddbar_starProduct`, `greenTriple_mul_comm`: Green triples and star products.
- `AlgebraicGeometry.Arakelov.BurgosGreen.GreenPairCalculus.pureArch`, `PreLogLogPotentials`,
  `BurgosCohomologicalChow`, `canonicalCohomChowEquivDualNumber`: ideals, Chow quotient, DualNumber.
- `AlgebraicGeometry.Arakelov.BurgosGreen.GreenPairCalculus.TruncatedPolyAlg`,
  `BivariateDivisorAlg`, `boundaryResidueComplex`: concrete models and sharpness counterexample.
## Source correspondence
Labels in `\label{sec:burgos-green-pair-calculus}`: `\label{burgos-gpc:def-context}`,
`\label{burgos-gpc:prop-stokes-defect}`, `\label{burgos-gpc:def-stokes-balanced}`,
`\label{burgos-gpc:def-triple-star}`, `\label{burgos-gpc:thm-green-eq-star}`,
`\label{burgos-gpc:thm-star-symm-coincide}`, `\label{burgos-gpc:thm-ring-algebra}`,
`\label{burgos-gpc:thm-comm-ring}`, `\label{burgos-gpc:thm-pure-arch}`,
`\label{burgos-gpc:def-potentials}`, `\label{burgos-gpc:thm-rep-shift-quotient}`,
`\label{burgos-gpc:def-canonical-model}`, `\label{burgos-gpc:thm-canonical-dual-iso}`,
`\label{burgos-gpc:def-truncated-model}`, `\label{burgos-gpc:thm-truncated-heights}`,
`\label{burgos-gpc:def-bivariate-model}`, `\label{burgos-gpc:thm-bivariate-segre}`,
`\label{burgos-gpc:def-boundary-counterexample}`, `\label{burgos-gpc:thm-boundary-noncomm}`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.BurgosGreen.GreenPairCalculus

universe u₁ u₂ u₃ u₄ u₅ u₆
/-! ### Part 1: Cohomological Green Complex, Derived Actions, and Stokes Defect -/

/-- A cohomological Burgos–Gillet–Soulé Green current complex over commutative `ℝ`-algebras `C`
(algebraic cycles), `A` (closed pre-log-log forms), `𝒞` (closed currents), and `H` (cohomology
classes), acting on an `ℝ`-module `E` of Bott–Chern Green classes equipped with `dd^c` operator
`ddbar : E →ₗ[ℝ] 𝒞`. -/
structure BurgosGreenComplex (C : Type u₁) (A : Type u₂) (𝒞 : Type u₃) (H : Type u₄) (E : Type u₅)
    [CommRing C] [Algebra ℝ C] [CommRing A] [Algebra ℝ A]
    [CommRing 𝒞] [Algebra ℝ 𝒞] [CommRing H] [Algebra ℝ H] [AddCommGroup E] [Module ℝ E] where
  /-- Inclusion of algebraic cycles as Dirac currents `Z ↦ δ_Z`. -/
  cycToCur : C →ₐ[ℝ] 𝒞
  /-- Inclusion of closed pre-log-log differential forms as currents `ω ↦ [ω]`. -/
  formToCur : A →ₐ[ℝ] 𝒞
  /-- Cohomology class homomorphism on closed currents. -/
  curToCohom : 𝒞 →ₐ[ℝ] H
  /-- Bilinear action of closed currents on Bott–Chern Green classes. -/
  curAct : 𝒞 →ₗ[ℝ] E →ₗ[ℝ] E
  /-- Differential operator `dd^c` mapping Bott–Chern Green classes to closed currents. -/
  ddbar : E →ₗ[ℝ] 𝒞
  /-- Unit current acts as the identity on Bott–Chern Green classes. -/
  one_curAct : ∀ g : E, curAct 1 g = g
  /-- Associativity of the closed-current action on Bott–Chern Green classes. -/
  mul_curAct : ∀ (c₁ c₂ : 𝒞) (g : E), curAct (c₁ * c₂) g = curAct c₁ (curAct c₂ g)
  /-- Leibniz compatibility `dd^c (c • g) = c * dd^c g` for closed currents `c`. -/
  ddbar_curAct : ∀ (c : 𝒞) (g : E), ddbar (curAct c g) = c * ddbar g
  /-- Exact `dd^c` currents vanish in cohomology `H`. -/
  curToCohom_ddbar : ∀ g : E, curToCohom (ddbar g) = 0
variable {C : Type u₁} {A : Type u₂} {𝒞 : Type u₃} {H : Type u₄} {E : Type u₅}
variable [CommRing C] [Algebra ℝ C] [CommRing A] [Algebra ℝ A]
variable [CommRing 𝒞] [Algebra ℝ 𝒞] [CommRing H] [Algebra ℝ H] [AddCommGroup E] [Module ℝ E]
/-- Cycle cohomology class homomorphism `C →ₐ[ℝ] H` induced by `ctx`. -/
def BurgosGreenComplex.cycCohom (ctx : BurgosGreenComplex C A 𝒞 H E) : C →ₐ[ℝ] H :=
    ctx.curToCohom.comp ctx.cycToCur
/-- Closed-form cohomology class homomorphism `A →ₐ[ℝ] H` induced by `ctx`. -/
def BurgosGreenComplex.formCohom (ctx : BurgosGreenComplex C A 𝒞 H E) : A →ₐ[ℝ] H :=
    ctx.curToCohom.comp ctx.formToCur
/-- Bilinear module action of closed pre-log-log forms `A` on Bott–Chern Green classes `E`. -/
def BurgosGreenComplex.formAct (ctx : BurgosGreenComplex C A 𝒞 H E) : A →ₗ[ℝ] E →ₗ[ℝ] E :=
    ctx.curAct.comp ctx.formToCur.toLinearMap
/-- Bilinear module action of algebraic cycles `C` on Bott–Chern Green classes `E`. -/
def BurgosGreenComplex.cycAct (ctx : BurgosGreenComplex C A 𝒞 H E) : C →ₗ[ℝ] E →ₗ[ℝ] E :=
    ctx.curAct.comp ctx.cycToCur.toLinearMap
@[scoped simp] theorem BurgosGreenComplex.cycCohom_apply (ctx : BurgosGreenComplex C A 𝒞 H E) (z :
    C) :
    ctx.cycCohom z = ctx.curToCohom (ctx.cycToCur z) := rfl
@[scoped simp] theorem BurgosGreenComplex.formCohom_apply (ctx : BurgosGreenComplex C A 𝒞 H E) (ω :
    A) :
    ctx.formCohom ω = ctx.curToCohom (ctx.formToCur ω) := rfl
@[scoped simp] theorem BurgosGreenComplex.formAct_apply (ctx : BurgosGreenComplex C A 𝒞 H E) (ω :
    A) (g : E) :
    ctx.formAct ω g = ctx.curAct (ctx.formToCur ω) g := rfl
@[scoped simp] theorem BurgosGreenComplex.cycAct_apply (ctx : BurgosGreenComplex C A 𝒞 H E) (z :
    C) (g : E) :
    ctx.cycAct z g = ctx.curAct (ctx.cycToCur z) g := rfl
@[scoped simp] theorem BurgosGreenComplex.one_curAct_eq (ctx : BurgosGreenComplex C A 𝒞 H E) (g :
    E) : ctx.curAct 1 g = g :=
  ctx.one_curAct g
@[scoped simp] theorem BurgosGreenComplex.curToCohom_ddbar_eq (ctx : BurgosGreenComplex C A 𝒞 H E)
    (g : E) :
    ctx.curToCohom (ctx.ddbar g) = 0 := ctx.curToCohom_ddbar g
@[scoped simp] theorem BurgosGreenComplex.one_formAct (ctx : BurgosGreenComplex C A 𝒞 H E) (g : E) :
    ctx.formAct 1 g = g := by
  rw [formAct_apply, map_one, ctx.one_curAct]
@[scoped simp] theorem BurgosGreenComplex.one_cycAct (ctx : BurgosGreenComplex C A 𝒞 H E) (g : E) :
    ctx.cycAct 1 g = g := by
  rw [cycAct_apply, map_one, ctx.one_curAct]
@[scoped simp] theorem BurgosGreenComplex.ddbar_formAct (ctx : BurgosGreenComplex C A 𝒞 H E) (ω :
    A) (g : E) :
    ctx.ddbar (ctx.formAct ω g) = ctx.formToCur ω * ctx.ddbar g := ctx.ddbar_curAct _ g
@[scoped simp] theorem BurgosGreenComplex.ddbar_cycAct (ctx : BurgosGreenComplex C A 𝒞 H E) (z :
    C) (g : E) :
    ctx.ddbar (ctx.cycAct z g) = ctx.cycToCur z * ctx.ddbar g := ctx.ddbar_curAct _ g
/-- Multiplicativity of the closed-form action on Bott–Chern Green classes. -/
theorem BurgosGreenComplex.mul_formAct (ctx : BurgosGreenComplex C A 𝒞 H E) (ω₁ ω₂ : A) (g : E) :
    ctx.formAct (ω₁ * ω₂) g = ctx.formAct ω₁ (ctx.formAct ω₂ g) := by
  rw [formAct_apply, map_mul, ctx.mul_curAct, ← formAct_apply, ← formAct_apply]
/-- Multiplicativity of the algebraic-cycle action on Bott–Chern Green classes. -/
theorem BurgosGreenComplex.mul_cycAct (ctx : BurgosGreenComplex C A 𝒞 H E) (z₁ z₂ : C) (g : E) :
    ctx.cycAct (z₁ * z₂) g = ctx.cycAct z₁ (ctx.cycAct z₂ g) := by
  rw [cycAct_apply, map_mul, ctx.mul_curAct, ← cycAct_apply, ← cycAct_apply]
/-- The closed-form action and the algebraic-cycle action commute on Bott–Chern Green classes. -/
theorem BurgosGreenComplex.formAct_cycAct_comm (ctx : BurgosGreenComplex C A 𝒞 H E) (ω : A) (z :
    C) (g : E) :
    ctx.formAct ω (ctx.cycAct z g) = ctx.cycAct z (ctx.formAct ω g) := by
  rw [formAct_apply, cycAct_apply, ← ctx.mul_curAct, mul_comm, ctx.mul_curAct,
    ← formAct_apply, ← cycAct_apply]
/-- The bilinear boundary Stokes residue defect `ℛ(g₁, g₂) = dd^c g₂ • g₁ - dd^c g₁ • g₂`. -/
def stokesDefect (ctx : BurgosGreenComplex C A 𝒞 H E) : E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun g₁ :=
    { toFun := fun g₂ ↦ ctx.curAct (ctx.ddbar g₂) g₁ - ctx.curAct (ctx.ddbar g₁) g₂
      map_add' := fun _ _ ↦ by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply, smul_sub]
/-- Explicit unfolding of `stokesDefect`. -/
theorem stokesDefect_apply (ctx : BurgosGreenComplex C A 𝒞 H E) (g₁ g₂ : E) :
    stokesDefect ctx g₁ g₂ = ctx.curAct (ctx.ddbar g₂) g₁ - ctx.curAct (ctx.ddbar g₁) g₂ := rfl
@[scoped simp] theorem stokesDefect_self (ctx : BurgosGreenComplex C A 𝒞 H E) (g : E) :
    stokesDefect ctx g g = 0 := sub_self _
/-- Skew-symmetry of the Stokes residue defect: `ℛ(g₂, g₁) = -ℛ(g₁, g₂)`. -/
theorem stokesDefect_swap (ctx : BurgosGreenComplex C A 𝒞 H E) (g₁ g₂ : E) :
    stokesDefect ctx g₂ g₁ = -stokesDefect ctx g₁ g₂ := by
  rw [stokesDefect_apply, stokesDefect_apply, neg_sub]
/-- In every `BurgosGreenComplex`, the Stokes residue defect `ℛ(g₁, g₂)` is `dd^c`-closed. -/
@[scoped simp] theorem ddbar_stokesDefect (ctx : BurgosGreenComplex C A 𝒞 H E) (g₁ g₂ : E) :
    ctx.ddbar (stokesDefect ctx g₁ g₂) = 0 := by
  rw [stokesDefect_apply, map_sub, ctx.ddbar_curAct, ctx.ddbar_curAct, mul_comm, sub_self]
/-- Stokes reciprocity mixin asserting `dd^c g₁ • g₂ = dd^c g₂ • g₁` on Bott–Chern Green classes. -/
class IsStokesBalanced (ctx : BurgosGreenComplex C A 𝒞 H E) : Prop where
  /-- Symmetry of the `dd^c` pairing `dd^c g₁ • g₂ = dd^c g₂ • g₁` in `E`. -/
  ddbar_curAct_comm : ∀ g₁ g₂ : E, ctx.curAct (ctx.ddbar g₁) g₂ = ctx.curAct (ctx.ddbar g₂) g₁
/-- Characterization of `IsStokesBalanced` by identical vanishing of `stokesDefect`. -/
theorem isStokesBalanced_iff (ctx : BurgosGreenComplex C A 𝒞 H E) :
    IsStokesBalanced ctx ↔ ∀ g₁ g₂ : E, stokesDefect ctx g₁ g₂ = 0 :=
  ⟨fun h g₁ g₂ ↦ by rw [stokesDefect_apply, h.ddbar_curAct_comm g₂ g₁, sub_self],
   fun h ↦ ⟨fun g₁ g₂ ↦ (sub_eq_zero.mp (h g₁ g₂)).symm⟩⟩
@[scoped simp] theorem stokesDefect_eq_zero
    (ctx : BurgosGreenComplex C A 𝒞 H E) [IsStokesBalanced ctx] (g₁ g₂ : E) :
    stokesDefect ctx g₁ g₂ = 0 := (isStokesBalanced_iff ctx).mp inferInstance g₁ g₂
/-- Under `[IsStokesBalanced ctx]`, `dd^c`-exact currents annihilate `dd^c`-closed Green classes. -/
theorem ddbar_curAct_eq_zero_of_ddbar_eq_zero
    (ctx : BurgosGreenComplex C A 𝒞 H E) [IsStokesBalanced ctx]
    (g : E) {α : E} (hα : ctx.ddbar α = 0) : ctx.curAct (ctx.ddbar g) α = 0 := by
  rw [IsStokesBalanced.ddbar_curAct_comm (ctx := ctx) g α, hα, map_zero, LinearMap.zero_apply]

/-! ### Part 2: Burgos Green Triples and Gillet–Soulé vs. Burgos Star Products -/

/-- A Burgos–Gillet–Soulé Green triple `(cycle, form, green)` attached to `ctx`, satisfying the
fundamental Green current equation `dd^c g = [ω] - δ_Z`. -/
@[ext] structure BurgosGreenTriple (ctx : BurgosGreenComplex C A 𝒞 H E) where
  /-- Underlying algebraic cycle `Z`. -/
  cycle : C
  /-- Underlying closed pre-log-log differential form `ω`. -/
  form : A
  /-- Underlying Bott–Chern Green class `g̃`. -/
  green : E
  /-- Fundamental Green current equation `dd^c g̃ = [ω] - δ_Z`. -/
  green_eq : ctx.ddbar green = ctx.formToCur form - ctx.cycToCur cycle
/-- Every `BurgosGreenTriple` satisfies `formCohom ω = cycCohom Z` in `H`. -/
theorem BurgosGreenTriple.formCohom_eq_cycCohom
    {ctx : BurgosGreenComplex C A 𝒞 H E} (T : BurgosGreenTriple ctx) :
    ctx.formCohom T.form = ctx.cycCohom T.cycle := by
  apply sub_eq_zero.mp
  rw [BurgosGreenComplex.formCohom_apply, BurgosGreenComplex.cycCohom_apply, ← map_sub,
    ← T.green_eq, ctx.curToCohom_ddbar]
/-- Left-asymmetric Gillet–Soulé star product `g₁ *_{GS} g₂ = ω₂ • g₁ + Z₁ • g₂`. -/
def gilletSouleStar (ctx : BurgosGreenComplex C A 𝒞 H E) (ω₂ : A) (z₁ : C) (g₁ g₂ : E) : E :=
  ctx.formAct ω₂ g₁ + ctx.cycAct z₁ g₂
/-- Definitional unfolding of `gilletSouleStar`. -/
theorem gilletSouleStar_def (ctx : BurgosGreenComplex C A 𝒞 H E) (ω₂ : A) (z₁ : C) (g₁ g₂ : E) :
    gilletSouleStar ctx ω₂ z₁ g₁ g₂ = ctx.formAct ω₂ g₁ + ctx.cycAct z₁ g₂ := rfl
/-- Intrinsic cohomological presentation `g₁ *_{GS} g₂ = ω₂ • g₁ + ω₁ • g₂ - dd^c g₁ • g₂`. -/
theorem gilletSouleStar_eq_sub_ddbar
    {ctx : BurgosGreenComplex C A 𝒞 H E} (T₁ : BurgosGreenTriple ctx) (ω₂ : A) (g₂ : E) :
    gilletSouleStar ctx ω₂ T₁.cycle T₁.green g₂ = ctx.formAct ω₂ T₁.green + ctx.formAct T₁.form g₂ -
        ctx.curAct (ctx.ddbar T₁.green) g₂ := by
  have hz : ctx.cycToCur T₁.cycle = ctx.formToCur T₁.form - ctx.ddbar T₁.green := by
    rw [T₁.green_eq]
    abel
  rw [gilletSouleStar_def, BurgosGreenComplex.cycAct_apply, hz, map_sub, LinearMap.sub_apply,
    ← BurgosGreenComplex.formAct_apply, add_sub_assoc]
/-- Symmetrized Burgos–Kramer–Kühn star product on Green pairs `(ω₁, g₁)` and `(ω₂, g₂)`:
`g₁ *_{sym} g₂ = ω₂ • g₁ + ω₁ • g₂ - (1/2) • (dd^c g₁ • g₂ + dd^c g₂ • g₁)`. -/
noncomputable def burgosSymmStar (ctx : BurgosGreenComplex C A 𝒞 H E) (ω₁ ω₂ : A) (g₁ g₂ : E) : E :=
  ctx.formAct ω₂ g₁ + ctx.formAct ω₁ g₂ -
    (2⁻¹ : ℝ) • (ctx.curAct (ctx.ddbar g₁) g₂ + ctx.curAct (ctx.ddbar g₂) g₁)
/-- Definitional unfolding of `burgosSymmStar`. -/
theorem burgosSymmStar_def (ctx : BurgosGreenComplex C A 𝒞 H E) (ω₁ ω₂ : A) (g₁ g₂ : E) :
    burgosSymmStar ctx ω₁ ω₂ g₁ g₂ = ctx.formAct ω₂ g₁ + ctx.formAct ω₁ g₂ -
        (2⁻¹ : ℝ) • (ctx.curAct (ctx.ddbar g₁) g₂ + ctx.curAct (ctx.ddbar g₂) g₁) := rfl
/-- Manifest symmetry of the Burgos star product `burgosSymmStar`. -/
theorem burgosSymmStar_comm (ctx : BurgosGreenComplex C A 𝒞 H E) (ω₁ ω₂ : A) (g₁ g₂ : E) :
    burgosSymmStar ctx ω₁ ω₂ g₁ g₂ = burgosSymmStar ctx ω₂ ω₁ g₂ g₁ := by
  rw [burgosSymmStar_def, burgosSymmStar_def, add_comm (ctx.formAct ω₂ g₁),
    add_comm (ctx.curAct (ctx.ddbar g₁) g₂)]
/-- On any pair of `BurgosGreenTriple`s, `burgosSymmStar` equals the arithmetic mean of the two
opposite Gillet–Soulé star products. -/
theorem burgosSymmStar_eq_half_add
    {ctx : BurgosGreenComplex C A 𝒞 H E} (T₁ T₂ : BurgosGreenTriple ctx) :
    burgosSymmStar ctx T₁.form T₂.form T₁.green T₂.green =
      (2⁻¹ : ℝ) • (gilletSouleStar ctx T₂.form T₁.cycle T₁.green T₂.green +
        gilletSouleStar ctx T₁.form T₂.cycle T₂.green T₁.green) := by
  rw [gilletSouleStar_eq_sub_ddbar T₁ T₂.form T₂.green,
    gilletSouleStar_eq_sub_ddbar T₂ T₁.form T₁.green, burgosSymmStar_def]
  set a := ctx.formAct T₂.form T₁.green
  set b := ctx.formAct T₁.form T₂.green
  set u := ctx.curAct (ctx.ddbar T₁.green) T₂.green
  set v := ctx.curAct (ctx.ddbar T₂.green) T₁.green
  have hsum : (a + b - u) + (b + a - v) = (2 : ℝ) • (a + b) - (u + v) := by
    rw [two_smul]
    abel
  rw [hsum, smul_sub, smul_smul]
  norm_num
/-- Green equation preservation for the Gillet–Soulé star product:
`dd^c (g₁ *_{GS} g₂) = [ω₁ * ω₂] - δ_{Z₁ * Z₂}` unconditionally. -/
theorem ddbar_starProduct {ctx : BurgosGreenComplex C A 𝒞 H E} (T₁ T₂ : BurgosGreenTriple ctx) :
    ctx.ddbar (gilletSouleStar ctx T₂.form T₁.cycle T₁.green T₂.green) =
      ctx.formToCur (T₁.form * T₂.form) - ctx.cycToCur (T₁.cycle * T₂.cycle) := by
  rw [gilletSouleStar_def, map_add, ctx.ddbar_formAct, ctx.ddbar_cycAct,
    T₁.green_eq, T₂.green_eq, map_mul, map_mul]
  ring
/-- Green equation preservation for the symmetrized Burgos star product on any two Green triples. -/
theorem ddbar_burgosSymmStar {ctx : BurgosGreenComplex C A 𝒞 H E} (T₁ T₂ : BurgosGreenTriple ctx) :
    ctx.ddbar (burgosSymmStar ctx T₁.form T₂.form T₁.green T₂.green) =
      ctx.formToCur (T₁.form * T₂.form) - ctx.cycToCur (T₁.cycle * T₂.cycle) := by
  rw [burgosSymmStar_eq_half_add, map_smul, map_add, ddbar_starProduct, ddbar_starProduct,
    mul_comm T₂.form T₁.form, mul_comm T₂.cycle T₁.cycle, ← two_smul ℝ, smul_smul]
  norm_num
/-- Exact commutator identity `(g₁ *_{GS} g₂) - (g₂ *_{GS} g₁) = stokesDefect ctx g₁ g₂`. -/
theorem gilletSouleStar_sub_comm_eq_stokesDefect
    {ctx : BurgosGreenComplex C A 𝒞 H E} (T₁ T₂ : BurgosGreenTriple ctx) :
    gilletSouleStar ctx T₂.form T₁.cycle T₁.green T₂.green -
        gilletSouleStar ctx T₁.form T₂.cycle T₂.green T₁.green =
      stokesDefect ctx T₁.green T₂.green := by
  rw [gilletSouleStar_eq_sub_ddbar T₁ T₂.form T₂.green,
    gilletSouleStar_eq_sub_ddbar T₂ T₁.form T₁.green, stokesDefect_apply]
  abel
/-- Exact discrepancy `(g₁ *_{GS} g₂) - (g₁ *_{sym} g₂) = (1/2) • stokesDefect ctx g₁ g₂`. -/
theorem gilletSouleStar_sub_burgosSymmStar
    {ctx : BurgosGreenComplex C A 𝒞 H E} (T₁ T₂ : BurgosGreenTriple ctx) :
    gilletSouleStar ctx T₂.form T₁.cycle T₁.green T₂.green -
        burgosSymmStar ctx T₁.form T₂.form T₁.green T₂.green =
      (2⁻¹ : ℝ) • stokesDefect ctx T₁.green T₂.green := by
  have hmean := burgosSymmStar_eq_half_add T₁ T₂
  set x := gilletSouleStar ctx T₂.form T₁.cycle T₁.green T₂.green
  set y := gilletSouleStar ctx T₁.form T₂.cycle T₂.green T₁.green
  rw [hmean, ← gilletSouleStar_sub_comm_eq_stokesDefect T₁ T₂]
  have hx : x = (2⁻¹ : ℝ) • ((2 : ℝ) • x) := by
    rw [smul_smul]
    norm_num
  nth_rw 1 [hx]
  rw [← smul_sub, two_smul]
  congr 1
  abel
/-- Whenever `stokesDefect ctx T₁.green T₂.green = 0`, the Gillet–Soulé and Burgos star products
coincide. -/
theorem starProduct_eq_symmStarProduct_of_stokes
    {ctx : BurgosGreenComplex C A 𝒞 H E} (T₁ T₂ : BurgosGreenTriple ctx)
    (hStokes : stokesDefect ctx T₁.green T₂.green = 0) :
    gilletSouleStar ctx T₂.form T₁.cycle T₁.green T₂.green =
      burgosSymmStar ctx T₁.form T₂.form T₁.green T₂.green := by
  apply sub_eq_zero.mp
  rw [gilletSouleStar_sub_burgosSymmStar, hStokes, smul_zero]
/-- Under `[IsStokesBalanced ctx]`, the Gillet–Soulé and Burgos star products coincide on all
Green triples. -/
theorem starProduct_eq_symmStarProduct
    {ctx : BurgosGreenComplex C A 𝒞 H E} [IsStokesBalanced ctx] (T₁ T₂ : BurgosGreenTriple ctx) :
    gilletSouleStar ctx T₂.form T₁.cycle T₁.green T₂.green =
      burgosSymmStar ctx T₁.form T₂.form T₁.green T₂.green :=
  starProduct_eq_symmStarProduct_of_stokes T₁ T₂ (stokesDefect_eq_zero ctx T₁.green T₂.green)

/-! ### Part 3: Associative Ring, `ℝ`-Algebra, and Commutative Ring on `BurgosGreenTriple` -/

/-- Associative unital ring structure on `BurgosGreenTriple ctx` under componentwise addition and
the Gillet–Soulé star product (holding unconditionally even without `IsStokesBalanced`). -/
instance instRingBurgosGreenTriple (ctx : BurgosGreenComplex C A 𝒞 H E) :
    Ring (BurgosGreenTriple ctx) where
  zero := ⟨0, 0, 0, by simp⟩
  one := ⟨1, 1, 0, by simp⟩
  add x y := ⟨x.cycle + y.cycle, x.form + y.form, x.green + y.green, by
    rw [map_add, map_add, map_add, x.green_eq, y.green_eq]
    abel⟩
  neg x := ⟨-x.cycle, -x.form, -x.green, by
    rw [map_neg, map_neg, map_neg, x.green_eq]
    abel⟩
  sub x y := ⟨x.cycle - y.cycle, x.form - y.form, x.green - y.green, by
    rw [map_sub, map_sub, map_sub, x.green_eq, y.green_eq]
    abel⟩
  nsmul n x := ⟨n • x.cycle, n • x.form, n • x.green, by
    rw [map_nsmul, map_nsmul, map_nsmul, x.green_eq, nsmul_sub]⟩
  zsmul z x := ⟨z • x.cycle, z • x.form, z • x.green, by
    rw [map_zsmul, map_zsmul, map_zsmul, x.green_eq, zsmul_sub]⟩
  natCast n := ⟨n, n, 0, by simp⟩
  intCast z := ⟨z, z, 0, by simp⟩
  mul x y := ⟨x.cycle * y.cycle, x.form * y.form,
    gilletSouleStar ctx y.form x.cycle x.green y.green, ddbar_starProduct x y⟩
  add_assoc _ _ _ := BurgosGreenTriple.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := BurgosGreenTriple.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := BurgosGreenTriple.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := BurgosGreenTriple.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ :=
    BurgosGreenTriple.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := BurgosGreenTriple.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  nsmul_zero _ := BurgosGreenTriple.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := BurgosGreenTriple.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := BurgosGreenTriple.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := BurgosGreenTriple.ext
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := BurgosGreenTriple.ext
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  left_distrib x y z := BurgosGreenTriple.ext (mul_add _ _ _) (mul_add _ _ _) (by
    change gilletSouleStar ctx (y.form + z.form) x.cycle x.green (y.green + z.green) =
      gilletSouleStar ctx y.form x.cycle x.green y.green +
        gilletSouleStar ctx z.form x.cycle x.green z.green
    simp only [gilletSouleStar_def, map_add, LinearMap.add_apply]
    abel)
  right_distrib x y z := BurgosGreenTriple.ext (add_mul _ _ _) (add_mul _ _ _) (by
    change gilletSouleStar ctx z.form (x.cycle + y.cycle) (x.green + y.green) z.green =
      gilletSouleStar ctx z.form x.cycle x.green z.green +
        gilletSouleStar ctx z.form y.cycle y.green z.green
    simp only [gilletSouleStar_def, map_add, LinearMap.add_apply]
    abel)
  zero_mul x := BurgosGreenTriple.ext (zero_mul _) (zero_mul _) (by
    change gilletSouleStar ctx x.form 0 0 x.green = 0
    simp only [gilletSouleStar_def, map_zero, LinearMap.zero_apply, add_zero])
  mul_zero x := BurgosGreenTriple.ext (mul_zero _) (mul_zero _) (by
    change gilletSouleStar ctx 0 x.cycle x.green 0 = 0
    simp only [gilletSouleStar_def, map_zero, LinearMap.zero_apply, add_zero])
  mul_assoc x y z := BurgosGreenTriple.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (by
    change gilletSouleStar ctx z.form (x.cycle * y.cycle)
        (gilletSouleStar ctx y.form x.cycle x.green y.green) z.green =
      gilletSouleStar ctx (y.form * z.form) x.cycle x.green
        (gilletSouleStar ctx z.form y.cycle y.green z.green)
    simp only [gilletSouleStar_def, map_add, ← ctx.mul_formAct, ctx.mul_cycAct,
      ctx.formAct_cycAct_comm, mul_comm z.form y.form]
    abel)
  one_mul x := BurgosGreenTriple.ext (one_mul _) (one_mul _) (by
    change gilletSouleStar ctx x.form 1 0 x.green = x.green
    simp only [gilletSouleStar_def, map_zero, ctx.one_cycAct, zero_add])
  mul_one x := BurgosGreenTriple.ext (mul_one _) (mul_one _) (by
    change gilletSouleStar ctx 1 x.cycle x.green 0 = x.green
    simp only [gilletSouleStar_def, map_zero, ctx.one_formAct, add_zero])
  natCast_zero := BurgosGreenTriple.ext Nat.cast_zero Nat.cast_zero rfl
  natCast_succ n := BurgosGreenTriple.ext (Nat.cast_succ n) (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := BurgosGreenTriple.ext (Int.cast_natCast n) (Int.cast_natCast n) rfl
  intCast_negSucc n := BurgosGreenTriple.ext (Int.cast_negSucc n) (Int.cast_negSucc n) neg_zero.symm
@[scoped simp] theorem zero_cycle (ctx : BurgosGreenComplex C A 𝒞 H E) :
    (0 : BurgosGreenTriple ctx).cycle = 0 := rfl
@[scoped simp] theorem zero_form (ctx : BurgosGreenComplex C A 𝒞 H E) :
    (0 : BurgosGreenTriple ctx).form = 0 := rfl
@[scoped simp] theorem zero_green (ctx : BurgosGreenComplex C A 𝒞 H E) :
    (0 : BurgosGreenTriple ctx).green = 0 := rfl
@[scoped simp] theorem one_cycle (ctx : BurgosGreenComplex C A 𝒞 H E) :
    (1 : BurgosGreenTriple ctx).cycle = 1 := rfl
@[scoped simp] theorem one_form (ctx : BurgosGreenComplex C A 𝒞 H E) :
    (1 : BurgosGreenTriple ctx).form = 1 := rfl
@[scoped simp] theorem one_green (ctx : BurgosGreenComplex C A 𝒞 H E) :
    (1 : BurgosGreenTriple ctx).green = 0 := rfl
@[scoped simp] theorem add_cycle {ctx : BurgosGreenComplex C A 𝒞 H E} (x y : BurgosGreenTriple
    ctx) : (x + y).cycle = x.cycle + y.cycle := rfl
@[scoped simp] theorem add_form {ctx : BurgosGreenComplex C A 𝒞 H E} (x y : BurgosGreenTriple ctx) :
    (x + y).form = x.form + y.form := rfl
@[scoped simp] theorem add_green {ctx : BurgosGreenComplex C A 𝒞 H E} (x y : BurgosGreenTriple
    ctx) : (x + y).green = x.green + y.green := rfl
@[scoped simp] theorem neg_cycle {ctx : BurgosGreenComplex C A 𝒞 H E} (x : BurgosGreenTriple ctx) :
    (-x).cycle = -x.cycle := rfl
@[scoped simp] theorem neg_form {ctx : BurgosGreenComplex C A 𝒞 H E} (x : BurgosGreenTriple ctx) :
    (-x).form = -x.form := rfl
@[scoped simp] theorem neg_green {ctx : BurgosGreenComplex C A 𝒞 H E} (x : BurgosGreenTriple ctx) :
    (-x).green = -x.green := rfl
@[scoped simp] theorem sub_cycle {ctx : BurgosGreenComplex C A 𝒞 H E} (x y : BurgosGreenTriple
    ctx) : (x - y).cycle = x.cycle - y.cycle := rfl
@[scoped simp] theorem sub_form {ctx : BurgosGreenComplex C A 𝒞 H E} (x y : BurgosGreenTriple ctx) :
    (x - y).form = x.form - y.form := rfl
@[scoped simp] theorem sub_green {ctx : BurgosGreenComplex C A 𝒞 H E} (x y : BurgosGreenTriple
    ctx) : (x - y).green = x.green - y.green := rfl
@[scoped simp] theorem mul_cycle {ctx : BurgosGreenComplex C A 𝒞 H E} (x y : BurgosGreenTriple
    ctx) : (x * y).cycle = x.cycle * y.cycle := rfl
@[scoped simp] theorem mul_form {ctx : BurgosGreenComplex C A 𝒞 H E} (x y : BurgosGreenTriple ctx) :
    (x * y).form = x.form * y.form := rfl
@[scoped simp] theorem mul_green {ctx : BurgosGreenComplex C A 𝒞 H E}
    (x y : BurgosGreenTriple ctx) :
    (x * y).green = gilletSouleStar ctx y.form x.cycle x.green y.green := rfl
/-- Real scalar multiplication on `BurgosGreenTriple`. -/
instance instSMulRealBurgosGreenTriple (ctx : BurgosGreenComplex C A 𝒞 H E) :
    SMul ℝ (BurgosGreenTriple ctx) where
  smul r x := ⟨r • x.cycle, r • x.form, r • x.green, by
    rw [map_smul, map_smul, map_smul, x.green_eq, smul_sub]⟩
@[scoped simp] theorem smul_cycle {ctx : BurgosGreenComplex C A 𝒞 H E} (r : ℝ) (x :
    BurgosGreenTriple ctx) : (r • x).cycle = r • x.cycle := rfl
@[scoped simp] theorem smul_form {ctx : BurgosGreenComplex C A 𝒞 H E} (r : ℝ) (x :
    BurgosGreenTriple ctx) : (r • x).form = r • x.form := rfl
@[scoped simp] theorem smul_green {ctx : BurgosGreenComplex C A 𝒞 H E} (r : ℝ) (x :
    BurgosGreenTriple ctx) : (r • x).green = r • x.green := rfl
/-- Real vector space structure on `BurgosGreenTriple ctx`. -/
instance instModuleRealBurgosGreenTriple (ctx : BurgosGreenComplex C A 𝒞 H E) :
    Module ℝ (BurgosGreenTriple ctx) where
  one_smul _ := BurgosGreenTriple.ext (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _)
  mul_smul r s _ := BurgosGreenTriple.ext (mul_smul r s _) (mul_smul r s _) (mul_smul r s _)
  smul_zero r := BurgosGreenTriple.ext (smul_zero r) (smul_zero r) (smul_zero r)
  smul_add r _ _ := BurgosGreenTriple.ext (smul_add r _ _) (smul_add r _ _) (smul_add r _ _)
  add_smul r s _ := BurgosGreenTriple.ext (add_smul r s _) (add_smul r s _) (add_smul r s _)
  zero_smul _ := BurgosGreenTriple.ext (zero_smul ℝ _) (zero_smul ℝ _) (zero_smul ℝ _)
/-- Unital associative `ℝ`-algebra structure on `BurgosGreenTriple ctx`. -/
instance instAlgebraRealBurgosGreenTriple (ctx : BurgosGreenComplex C A 𝒞 H E) :
    Algebra ℝ (BurgosGreenTriple ctx) := Algebra.ofModule
    (fun r _ _ ↦ BurgosGreenTriple.ext (smul_mul_assoc r _ _) (smul_mul_assoc r _ _) (by
      simp only [mul_green, smul_cycle, smul_green, gilletSouleStar_def,
        map_smul, LinearMap.smul_apply, smul_add]))
    (fun r _ _ ↦ BurgosGreenTriple.ext (mul_smul_comm r _ _) (mul_smul_comm r _ _) (by
      simp only [mul_green, smul_form, smul_green, gilletSouleStar_def,
        map_smul, LinearMap.smul_apply, smul_add]))
/-- Commutativity of the star product on `BurgosGreenTriple ctx` under `[IsStokesBalanced ctx]`. -/
theorem greenTriple_mul_comm {ctx : BurgosGreenComplex C A 𝒞 H E} [IsStokesBalanced ctx]
    (x y : BurgosGreenTriple ctx) : x * y = y * x :=
  BurgosGreenTriple.ext (mul_comm _ _) (mul_comm _ _) (sub_eq_zero.mp (by
    rw [mul_green, mul_green, gilletSouleStar_sub_comm_eq_stokesDefect, stokesDefect_eq_zero]))
/-- Commutative ring structure on `BurgosGreenTriple ctx` under `[IsStokesBalanced ctx]`. -/
instance instCommRingBurgosGreenTriple (ctx : BurgosGreenComplex C A 𝒞 H E) [IsStokesBalanced ctx] :
    CommRing (BurgosGreenTriple ctx) :=
  { instRingBurgosGreenTriple ctx with mul_comm := greenTriple_mul_comm }
@[scoped simp] theorem algebraMap_apply (ctx : BurgosGreenComplex C A 𝒞 H E) (r : ℝ) :
    algebraMap ℝ (BurgosGreenTriple ctx) r = r • (1 : BurgosGreenTriple ctx) :=
  Algebra.algebraMap_eq_smul_one r
/-- Forgetful `ℝ`-algebra homomorphism `BurgosGreenTriple ctx →ₐ[ℝ] C` extracting the cycle. -/
def cycleAlgHom (ctx : BurgosGreenComplex C A 𝒞 H E) : BurgosGreenTriple ctx →ₐ[ℝ] C where
  toFun T := T.cycle
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by rw [algebraMap_apply, smul_cycle, one_cycle, Algebra.algebraMap_eq_smul_one]
/-- Forgetful `ℝ`-algebra homomorphism `BurgosGreenTriple ctx →ₐ[ℝ] A` extracting the form. -/
def formAlgHom (ctx : BurgosGreenComplex C A 𝒞 H E) : BurgosGreenTriple ctx →ₐ[ℝ] A where
  toFun T := T.form
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by rw [algebraMap_apply, smul_form, one_form, Algebra.algebraMap_eq_smul_one]
/-- Cohomology class `ℝ`-algebra homomorphism `BurgosGreenTriple ctx →ₐ[ℝ] H`. -/
def cohomAlgHom (ctx : BurgosGreenComplex C A 𝒞 H E) : BurgosGreenTriple ctx →ₐ[ℝ] H :=
  ctx.formCohom.comp (formAlgHom ctx)
/-- The cohomology class homomorphism `cohomAlgHom` agrees with `cycCohom ∘ cycleAlgHom`. -/
theorem cohomAlgHom_eq_comp_cycleAlgHom (ctx : BurgosGreenComplex C A 𝒞 H E) :
    cohomAlgHom ctx = ctx.cycCohom.comp (cycleAlgHom ctx) :=
  AlgHom.ext fun T ↦ T.formCohom_eq_cycCohom

/-! ### Part 4: Purely Archimedean Closed Ideal and Binomial Metric-Shift Calculus -/

/-- Submodule of `dd^c`-closed Bott–Chern Green classes `ker ddbar ≤ E`. -/
def closedGreenSubmodule (ctx : BurgosGreenComplex C A 𝒞 H E) : Submodule ℝ E :=
  LinearMap.ker ctx.ddbar
@[scoped simp] theorem mem_closedGreenSubmodule_iff (ctx : BurgosGreenComplex C A 𝒞 H E) (α : E) :
    α ∈ closedGreenSubmodule ctx ↔ ctx.ddbar α = 0 := Iff.rfl
/-- Purely archimedean closed Green triple `(0, 0, α)` attached to `ddbar α = 0`. -/
def pureArch (ctx : BurgosGreenComplex C A 𝒞 H E) (α : E) (hα : ctx.ddbar α = 0) :
    BurgosGreenTriple ctx := ⟨0, 0, α, by rw [hα, map_zero, map_zero, sub_self]⟩
@[scoped simp] theorem pureArch_cycle (ctx : BurgosGreenComplex C A 𝒞 H E) (α : E)
    (hα : ctx.ddbar α = 0) : (pureArch ctx α hα).cycle = 0 := rfl
@[scoped simp] theorem pureArch_form (ctx : BurgosGreenComplex C A 𝒞 H E) (α : E)
    (hα : ctx.ddbar α = 0) : (pureArch ctx α hα).form = 0 := rfl
@[scoped simp] theorem pureArch_green (ctx : BurgosGreenComplex C A 𝒞 H E) (α : E)
    (hα : ctx.ddbar α = 0) : (pureArch ctx α hα).green = α := rfl
/-- Bundled `ℝ`-linear embedding of `closedGreenSubmodule ctx` into `BurgosGreenTriple ctx`. -/
def pureArchLinear (ctx : BurgosGreenComplex C A 𝒞 H E) :
    closedGreenSubmodule ctx →ₗ[ℝ] BurgosGreenTriple ctx where
  toFun α := pureArch ctx α.1 α.2
  map_add' _ _ := BurgosGreenTriple.ext (add_zero 0).symm (add_zero 0).symm rfl
  map_smul' r _ := BurgosGreenTriple.ext (smul_zero r).symm (smul_zero r).symm rfl
/-- Closed forms preserve `dd^c`-closed Bott–Chern Green classes under `formAct`. -/
theorem ddbar_formAct_eq_zero_of_ddbar_eq_zero
    (ctx : BurgosGreenComplex C A 𝒞 H E) (ω : A) {α : E} (hα : ctx.ddbar α = 0) :
    ctx.ddbar (ctx.formAct ω α) = 0 := by
  rw [ctx.ddbar_formAct, hα, mul_zero]
/-- Two purely archimedean closed Green triples mutually annihilate: `(0, 0, α) * (0, 0, β) = 0`. -/
@[scoped simp] theorem pureArch_mul_pureArch_eq_zero (ctx : BurgosGreenComplex C A 𝒞 H E) {α β : E}
    (hα : ctx.ddbar α = 0) (hβ : ctx.ddbar β = 0) : pureArch ctx α hα * pureArch ctx β hβ = 0 :=
  BurgosGreenTriple.ext (zero_mul 0) (zero_mul 0) (by
    simp only [mul_green, pureArch_form, pureArch_cycle, pureArch_green, zero_green,
      gilletSouleStar_def, map_zero, LinearMap.zero_apply, add_zero])
/-- Left multiplication of any Green triple `T` by `(0, 0, α)` yields `(0, 0, T.form • α)`. -/
theorem pureArch_mul_greenTriple {ctx : BurgosGreenComplex C A 𝒞 H E} {α : E} (hα : ctx.ddbar α = 0)
    (T : BurgosGreenTriple ctx) : pureArch ctx α hα * T = pureArch ctx (ctx.formAct T.form α)
        (ddbar_formAct_eq_zero_of_ddbar_eq_zero ctx T.form hα) :=
  BurgosGreenTriple.ext (zero_mul T.cycle) (zero_mul T.form) (by
    simp only [mul_green, pureArch_cycle, pureArch_green, gilletSouleStar_def,
      map_zero, LinearMap.zero_apply, add_zero])
/-- Right archimedean projection law under `[IsStokesBalanced ctx]`:
`T * (0, 0, α) = (0, 0, T.form • α)`. -/
theorem greenTriple_mul_pureArch {ctx : BurgosGreenComplex C A 𝒞 H E} [IsStokesBalanced ctx]
    (T : BurgosGreenTriple ctx) {α : E} (hα : ctx.ddbar α = 0) : T * pureArch ctx α hα =
      pureArch ctx (ctx.formAct T.form α)
        (ddbar_formAct_eq_zero_of_ddbar_eq_zero ctx T.form hα) := by
  rw [greenTriple_mul_comm, pureArch_mul_greenTriple]
/-- Universal triple-level star commutator identity in any `BurgosGreenComplex`:
`T₁ * T₂ - T₂ * T₁ = (0, 0, stokesDefect ctx T₁.green T₂.green)`. -/
theorem greenTriple_mul_sub_comm_eq_pureArch_stokesDefect
    {ctx : BurgosGreenComplex C A 𝒞 H E} (T₁ T₂ : BurgosGreenTriple ctx) : T₁ * T₂ - T₂ * T₁ =
      pureArch ctx (stokesDefect ctx T₁.green T₂.green)
        (ddbar_stokesDefect ctx T₁.green T₂.green) :=
  BurgosGreenTriple.ext (by simp [mul_comm]) (by simp [mul_comm])
    (gilletSouleStar_sub_comm_eq_stokesDefect T₁ T₂)
/-- Binomial metric-shift expansion in `BurgosGreenTriple ctx` under `[IsStokesBalanced ctx]`:
for `k ≥ 1`, `(T + (0, 0, α)) ^ k = T ^ k + k • (0, 0, (T.form ^ (k - 1)) • α)`. -/
theorem add_pureArch_pow {ctx : BurgosGreenComplex C A 𝒞 H E} [IsStokesBalanced ctx]
    (T : BurgosGreenTriple ctx) {α : E} (hα : ctx.ddbar α = 0) {k : ℕ} (hk : 1 ≤ k) :
    (T + pureArch ctx α hα) ^ k = T ^ k + (k : ℝ) • pureArch ctx (ctx.formAct (T.form ^ (k - 1)) α)
        (ddbar_formAct_eq_zero_of_ddbar_eq_zero ctx (T.form ^ (k - 1)) hα) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp only [zero_add, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, one_smul]
    congr 1
    exact BurgosGreenTriple.ext rfl rfl (ctx.one_formAct α).symm
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hpow_form : (T ^ (m + 1)).form = T.form ^ (m + 1) := map_pow (formAlgHom ctx) T (m + 1)
    rw [pow_succ, ih, add_mul, mul_add, mul_add, ← pow_succ]
    set Pm := pureArch ctx (ctx.formAct (T.form ^ m) α)
      (ddbar_formAct_eq_zero_of_ddbar_eq_zero ctx (T.form ^ m) hα)
    set Pm1 := pureArch ctx (ctx.formAct (T.form ^ (m + 1)) α)
      (ddbar_formAct_eq_zero_of_ddbar_eq_zero ctx (T.form ^ (m + 1)) hα)
    have hsq : ((m + 1 : ℕ) : ℝ) • Pm * pureArch ctx α hα = 0 := by
      rw [smul_mul_assoc, pureArch_mul_pureArch_eq_zero, smul_zero]
    have hmid : ((m + 1 : ℕ) : ℝ) • Pm * T = ((m + 1 : ℕ) : ℝ) • Pm1 := by
      rw [smul_mul_assoc]
      congr 1
      rw [pureArch_mul_greenTriple]
      exact BurgosGreenTriple.ext rfl rfl (by
        simp only [Pm1, pureArch_green, ← ctx.mul_formAct, mul_comm T.form (T.form ^ m),
          ← pow_succ])
    have hlast : T ^ (m + 1) * pureArch ctx α hα = Pm1 := by
      rw [greenTriple_mul_pureArch]
      exact BurgosGreenTriple.ext rfl rfl (by simp only [Pm1, pureArch_green, hpow_form])
    rw [hsq, add_zero, hmid, hlast, add_assoc]
    congr 1
    push_cast
    module

/-! ### Part 5: Smooth / Pre-Log-Log Representative Shifts and Cohomological Quotient Ring -/

/-- A pre-log-log potential module `U` over `ctx`, modeling smooth / pre-log-log Bott–Chern forms
`u` mapping both to closed exact forms `dd^c u ∈ A` (`potToForm`) and to Bott–Chern Green classes
`[u] ∈ E` (`potToGreen`) compatibly with `ddbar` and multiplication by closed forms `ω ∈ A`. -/
structure PreLogLogPotentials (ctx : BurgosGreenComplex C A 𝒞 H E) (U : Type u₆)
    [AddCommGroup U] [Module ℝ U] where
  /-- Differential `u ↦ dd^c u` landing in closed pre-log-log forms `A`. -/
  potToForm : U →ₗ[ℝ] A
  /-- Inclusion `u ↦ [u]` of pre-log-log potentials into Bott–Chern Green classes `E`. -/
  potToGreen : U →ₗ[ℝ] E
  /-- Bilinear action of closed pre-log-log forms `A` on potentials `U`. -/
  formPotAct : A →ₗ[ℝ] U →ₗ[ℝ] U
  /-- Compatibility `[dd^c u] = dd^c [u]` in the current algebra `𝒞`. -/
  formToCur_potToForm : ∀ u : U, ctx.formToCur (potToForm u) = ctx.ddbar (potToGreen u)
  /-- Compatibility `dd^c (ω • u) = ω * dd^c u` in `A`. -/
  potToForm_formPotAct : ∀ (ω : A) (u : U), potToForm (formPotAct ω u) = ω * potToForm u
  /-- Compatibility `[ω • u] = ω • [u]` in `E`. -/
  potToGreen_formPotAct :
    ∀ (ω : A) (u : U), potToGreen (formPotAct ω u) = ctx.formAct ω (potToGreen u)
variable {U : Type u₆} [AddCommGroup U] [Module ℝ U]
/-- Exact representative-shift Green triple `(0, dd^c u, [u])` attached to `u : U`. -/
def PreLogLogPotentials.repShift {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U) :
    U →ₗ[ℝ] BurgosGreenTriple ctx where
  toFun u := ⟨0, P.potToForm u, P.potToGreen u, by
    rw [P.formToCur_potToForm u, map_zero, sub_zero]⟩
  map_add' u v :=
    BurgosGreenTriple.ext (add_zero 0).symm (map_add P.potToForm u v) (map_add P.potToGreen u v)
  map_smul' r u :=
    BurgosGreenTriple.ext (smul_zero r).symm (map_smul P.potToForm r u) (map_smul P.potToGreen r u)
@[scoped simp] theorem PreLogLogPotentials.repShift_cycle {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U) (u : U) :
    (P.repShift u).cycle = 0 := rfl
@[scoped simp] theorem PreLogLogPotentials.repShift_form {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U) (u : U) :
    (P.repShift u).form = P.potToForm u := rfl
@[scoped simp] theorem PreLogLogPotentials.repShift_green {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U) (u : U) :
    (P.repShift u).green = P.potToGreen u := rfl
/-- Change of smooth / pre-log-log Chern representative `(ω, g̃) ↦ (ω + dd^c u, g̃ + [u])`. -/
def PreLogLogPotentials.shiftRepresentative {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U)
    (T : BurgosGreenTriple ctx) (u : U) : BurgosGreenTriple ctx := T + P.repShift u
@[scoped simp] theorem PreLogLogPotentials.shiftRepresentative_cycle {ctx :
    BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U)
    (T : BurgosGreenTriple ctx) (u : U) : (P.shiftRepresentative T u).cycle = T.cycle := by
  simp [shiftRepresentative]
@[scoped simp] theorem PreLogLogPotentials.shiftRepresentative_form {ctx :
    BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U)
    (T : BurgosGreenTriple ctx) (u : U) :
    (P.shiftRepresentative T u).form = T.form + P.potToForm u := rfl
@[scoped simp] theorem PreLogLogPotentials.shiftRepresentative_green {ctx :
    BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U)
    (T : BurgosGreenTriple ctx) (u : U) :
    (P.shiftRepresentative T u).green = T.green + P.potToGreen u := rfl
/-- Shifting a representative preserves the cohomology class `cohomAlgHom ctx T` in `H`. -/
theorem PreLogLogPotentials.cohomAlgHom_shiftRepresentative {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U)
    (T : BurgosGreenTriple ctx) (u : U) :
    cohomAlgHom ctx (P.shiftRepresentative T u) = cohomAlgHom ctx T := by
  rw [cohomAlgHom_eq_comp_cycleAlgHom]
  simp [cycleAlgHom]
/-- Left multiplication of any Green triple `T` by `(0, dd^c u, [u])`. -/
theorem PreLogLogPotentials.repShift_mul_greenTriple {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U) (u : U)
    (T : BurgosGreenTriple ctx) : P.repShift u * T = P.repShift (P.formPotAct T.form u) :=
  BurgosGreenTriple.ext (zero_mul T.cycle)
    (by simp only [mul_form, repShift_form, P.potToForm_formPotAct, mul_comm])
    (by simp only [mul_green, repShift_cycle, repShift_green, gilletSouleStar_def,
      map_zero, LinearMap.zero_apply, add_zero, P.potToGreen_formPotAct])
/-- Right multiplication by a representative shift under `[IsStokesBalanced ctx]`. -/
theorem PreLogLogPotentials.greenTriple_mul_repShift {ctx : BurgosGreenComplex C A 𝒞 H E}
    [IsStokesBalanced ctx]
    (P : PreLogLogPotentials ctx U) (T : BurgosGreenTriple ctx) (u : U) :
    T * P.repShift u = P.repShift (P.formPotAct T.form u) := by
  rw [greenTriple_mul_comm, P.repShift_mul_greenTriple]
/-- Ideal of smooth / pre-log-log representative shifts under `[IsStokesBalanced ctx]`. -/
def PreLogLogPotentials.repShiftIdeal {ctx : BurgosGreenComplex C A 𝒞 H E}
    [IsStokesBalanced ctx] (P : PreLogLogPotentials ctx U) :
    Ideal (BurgosGreenTriple ctx) where
  carrier := Set.range P.repShift
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, map_add P.repShift u v⟩
  zero_mem' := ⟨0, map_zero P.repShift⟩
  smul_mem' T := by
    rintro _ ⟨u, rfl⟩
    exact ⟨P.formPotAct T.form u, (P.greenTriple_mul_repShift T u).symm⟩
/-- Equivalence of Green triples modulo smooth / pre-log-log representative shifts. -/
def IsGreenRepEquiv {ctx : BurgosGreenComplex C A 𝒞 H E} (P : PreLogLogPotentials ctx U) (T₁ T₂ :
    BurgosGreenTriple ctx) : Prop :=
  ∃ u : U, T₂ = P.shiftRepresentative T₁ u
/-- Explicit unfolding of `IsGreenRepEquiv`. -/
theorem isGreenRepEquiv_iff {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U) (T₁ T₂ : BurgosGreenTriple ctx) :
    IsGreenRepEquiv P T₁ T₂ ↔ ∃ u : U, T₂ = T₁ + P.repShift u := Iff.rfl
/-- Reflexivity of `IsGreenRepEquiv`. -/
theorem isGreenRepEquiv_refl {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U) (T : BurgosGreenTriple ctx) :
    IsGreenRepEquiv P T T := ⟨0, by simp [PreLogLogPotentials.shiftRepresentative]⟩
/-- Symmetry of `IsGreenRepEquiv`. -/
theorem isGreenRepEquiv_symm {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U) {T₁ T₂ : BurgosGreenTriple ctx}
    (h : IsGreenRepEquiv P T₁ T₂) : IsGreenRepEquiv P T₂ T₁ := by
  rcases h with ⟨u, rfl⟩
  exact ⟨-u, by simp [PreLogLogPotentials.shiftRepresentative]⟩
/-- Transitivity of `IsGreenRepEquiv`. -/
theorem isGreenRepEquiv_trans {ctx : BurgosGreenComplex C A 𝒞 H E}
    (P : PreLogLogPotentials ctx U) {T₁ T₂ T₃ : BurgosGreenTriple ctx}
    (h₁₂ : IsGreenRepEquiv P T₁ T₂) (h₂₃ : IsGreenRepEquiv P T₂ T₃) : IsGreenRepEquiv P T₁ T₃ := by
  rcases h₁₂ with ⟨u, rfl⟩
  rcases h₂₃ with ⟨v, rfl⟩
  exact ⟨u + v, by simp [PreLogLogPotentials.shiftRepresentative, add_assoc]⟩
/-- Star-product compatibility of `IsGreenRepEquiv` under `[IsStokesBalanced ctx]`. -/
theorem isGreenRepEquiv_mul {ctx : BurgosGreenComplex C A 𝒞 H E}
    [IsStokesBalanced ctx] (P : PreLogLogPotentials ctx U)
    {T₁ T₁' T₂ T₂' : BurgosGreenTriple ctx}
    (h₁ : IsGreenRepEquiv P T₁ T₁') (h₂ : IsGreenRepEquiv P T₂ T₂') :
    IsGreenRepEquiv P (T₁ * T₂) (T₁' * T₂') := by
  rcases h₁ with ⟨u₁, rfl⟩
  rcases h₂ with ⟨u₂, rfl⟩
  refine ⟨P.formPotAct T₂.form u₁ + P.formPotAct (T₁ + P.repShift u₁).form u₂, ?_⟩
  simp only [PreLogLogPotentials.shiftRepresentative, map_add, add_mul, mul_add,
    P.repShift_mul_greenTriple, P.greenTriple_mul_repShift, add_assoc]
/-- The Burgos–Kramer–Kühn cohomological Chow quotient `BurgosGreenTriple ctx ⧸ P.repShiftIdeal`. -/
abbrev BurgosCohomologicalChow {ctx : BurgosGreenComplex C A 𝒞 H E} [IsStokesBalanced ctx] (P :
    PreLogLogPotentials ctx U) : Type _ :=
  BurgosGreenTriple ctx ⧸ P.repShiftIdeal
/-- Quotient `ℝ`-algebra homomorphism onto `BurgosCohomologicalChow P`. -/
def toCohomologicalChow {ctx : BurgosGreenComplex C A 𝒞 H E}
    [IsStokesBalanced ctx] (P : PreLogLogPotentials ctx U) :
    BurgosGreenTriple ctx →ₐ[ℝ] BurgosCohomologicalChow P := Ideal.Quotient.mkₐ ℝ P.repShiftIdeal
/-- Representative shifts vanish in `BurgosCohomologicalChow P`. -/
@[scoped simp] theorem toCohomologicalChow_shiftRepresentative {ctx : BurgosGreenComplex C A 𝒞 H E}
    [IsStokesBalanced ctx]
    (P : PreLogLogPotentials ctx U) (T : BurgosGreenTriple ctx) (u : U) :
    toCohomologicalChow P (P.shiftRepresentative T u) = toCohomologicalChow P T := by
  apply sub_eq_zero.mp
  rw [← map_sub, PreLogLogPotentials.shiftRepresentative, add_sub_cancel_left]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨u, rfl⟩

/-! ### Part 6: Functorial Canonical Model & Model 1: Projective Ring `ℝ[X] / (X^(n+1))` -/

/-- Functorial canonical `BurgosGreenComplex` associated to any commutative `ℝ`-algebra `B`
(`C = B`, `A = B × B`, `𝒞 = B × B`, `H = B`, `E = B × B`). -/
def canonicalGreenComplex (B : Type u₁) [CommRing B] [Algebra ℝ B] :
    BurgosGreenComplex B (B × B) (B × B) B (B × B) where
  cycToCur := (AlgHom.id ℝ B).prod (AlgHom.id ℝ B)
  formToCur := AlgHom.id ℝ (B × B)
  curToCohom := AlgHom.fst ℝ B B
  curAct :=
    { toFun := fun c ↦
        { toFun := fun g ↦ (c.1 * g.1, c.2 * g.2)
          map_add' := fun _ _ ↦ Prod.ext (mul_add _ _ _) (mul_add _ _ _)
          map_smul' := fun r _ ↦ Prod.ext (mul_smul_comm r _ _) (mul_smul_comm r _ _) }
      map_add' := fun c₁ c₂ ↦
        LinearMap.ext fun g ↦ Prod.ext (add_mul c₁.1 c₂.1 g.1) (add_mul c₁.2 c₂.2 g.2)
      map_smul' := fun r c ↦
        LinearMap.ext fun g ↦ Prod.ext (smul_mul_assoc r c.1 g.1) (smul_mul_assoc r c.2 g.2) }
  ddbar :=
    { toFun := fun g ↦ (0, g.2)
      map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
      map_smul' := fun r _ ↦ Prod.ext (smul_zero r).symm rfl }
  one_curAct g := Prod.ext (one_mul g.1) (one_mul g.2)
  mul_curAct _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  ddbar_curAct c _ := Prod.ext (mul_zero c.1).symm rfl
  curToCohom_ddbar _ := rfl
/-- For every commutative `ℝ`-algebra `B`, `canonicalGreenComplex B` is Stokes-balanced. -/
instance instIsStokesBalancedCanonical (B : Type u₁) [CommRing B] [Algebra ℝ B] :
    IsStokesBalanced (canonicalGreenComplex B) where
  ddbar_curAct_comm g₁ g₂ := by
    change ((0 : B) * g₂.1, g₁.2 * g₂.2) = ((0 : B) * g₁.1, g₂.2 * g₁.2)
    refine Prod.ext ?_ (mul_comm g₁.2 g₂.2)
    rw [zero_mul, zero_mul]
/-- Canonical pre-log-log potential structure `U = B` on `canonicalGreenComplex B`. -/
def canonicalPotentials (B : Type u₁) [CommRing B] [Algebra ℝ B] :
    PreLogLogPotentials (canonicalGreenComplex B) B where
  potToForm := LinearMap.inr ℝ B B
  potToGreen := LinearMap.inr ℝ B B
  formPotAct :=
    { toFun := fun ω ↦ LinearMap.mulLeft ℝ ω.2
      map_add' := fun ω₁ ω₂ ↦ LinearMap.ext fun u ↦ add_mul ω₁.2 ω₂.2 u
      map_smul' := fun r ω ↦ LinearMap.ext fun u ↦ smul_mul_assoc r ω.2 u }
  formToCur_potToForm _ := rfl
  potToForm_formPotAct ω _ := Prod.ext (mul_zero ω.1).symm rfl
  potToGreen_formPotAct ω _ := Prod.ext (mul_zero ω.1).symm rfl
/-- Constructor for a canonical Green triple `(z, (z, z + u), (α, u))` over `B`. -/
def mkCanonicalTriple {B : Type u₁} [CommRing B] [Algebra ℝ B] (z α u : B) :
    BurgosGreenTriple (canonicalGreenComplex B) where
  cycle := z
  form := (z, z + u)
  green := (α, u)
  green_eq := Prod.ext (sub_self z).symm (add_sub_cancel_left z u).symm
/-- Explicit star-product formula for `mkCanonicalTriple`. -/
theorem mkCanonicalTriple_mul {B : Type u₁} [CommRing B] [Algebra ℝ B] (z₁ α₁ u₁ z₂ α₂ u₂ : B) :
    mkCanonicalTriple z₁ α₁ u₁ * mkCanonicalTriple z₂ α₂ u₂ =
      mkCanonicalTriple (z₁ * z₂) (z₂ * α₁ + z₁ * α₂)
        ((z₁ + u₁) * (z₂ + u₂) - z₁ * z₂) := BurgosGreenTriple.ext rfl
    (Prod.ext rfl (by
      change (z₁ + u₁) * (z₂ + u₂) = z₁ * z₂ + ((z₁ + u₁) * (z₂ + u₂) - z₁ * z₂)
      ring))
    (Prod.ext rfl (by
      change (z₂ + u₂) * u₁ + z₁ * u₂ = (z₁ + u₁) * (z₂ + u₂) - z₁ * z₂
      ring))
/-- Projection `ℝ`-algebra homomorphism from `BurgosGreenTriple (canonicalGreenComplex B)` to
`DualNumber B`, mapping `(Z, ω, (α, v)) ↦ Z + ε α`. -/
def canonicalTripleToDual {B : Type u₁} [CommRing B] [Algebra ℝ B] :
    BurgosGreenTriple (canonicalGreenComplex B) →ₐ[ℝ] DualNumber B where
  toFun T := ⟨T.cycle, T.green.1⟩
  map_one' := rfl
  map_mul' x y := TrivSqZeroExt.ext rfl (by
    change y.form.1 * x.green.1 + x.cycle * y.green.1 = x.cycle * y.green.1 + x.green.1 * y.cycle
    have hy : y.form.1 = y.cycle := by
      have h := congrArg Prod.fst y.green_eq
      change (0 : B) = y.form.1 - y.cycle at h
      exact sub_eq_zero.mp h.symm
    rw [hy]
    ring)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := TrivSqZeroExt.ext (by
      change r • (1 : B) = algebraMap ℝ B r
      exact (Algebra.algebraMap_eq_smul_one r).symm)
    (by
      change r • (0 : B) = 0
      exact smul_zero r)
/-- Canonical `ℝ`-algebra isomorphism identifying `BurgosCohomologicalChow (canonicalPotentials B)`
with `DualNumber B`. -/
noncomputable def canonicalCohomChowEquivDualNumber (B : Type u₁) [CommRing B] [Algebra ℝ B] :
    BurgosCohomologicalChow (canonicalPotentials B) ≃ₐ[ℝ] DualNumber B :=
  let hclosed10 : (canonicalGreenComplex B).ddbar (1, 0) = 0 := Prod.ext rfl rfl
  let baseHom : B →ₐ[ℝ] BurgosCohomologicalChow (canonicalPotentials B) :=
    (toCohomologicalChow (canonicalPotentials B)).comp
      { toFun := fun z ↦ mkCanonicalTriple z 0 0
        map_one' := BurgosGreenTriple.ext rfl (Prod.ext rfl (add_zero 1)) rfl
        map_mul' := fun z₁ z₂ ↦ by
          rw [mkCanonicalTriple_mul]
          exact BurgosGreenTriple.ext rfl
            (Prod.ext rfl (by simp [mkCanonicalTriple]))
            (Prod.ext (by simp) (by simp))
        map_zero' := BurgosGreenTriple.ext rfl (Prod.ext rfl (add_zero 0)) rfl
        map_add' := fun z₁ z₂ ↦ BurgosGreenTriple.ext rfl
          (Prod.ext rfl (by simp [mkCanonicalTriple]))
          (Prod.ext (add_zero 0).symm (add_zero 0).symm)
        commutes' := fun r ↦ BurgosGreenTriple.ext
          (Algebra.algebraMap_eq_smul_one r)
          (Prod.ext (Algebra.algebraMap_eq_smul_one r) (by
            simp [mkCanonicalTriple, Algebra.algebraMap_eq_smul_one]))
          (Prod.ext (smul_zero r).symm (smul_zero r).symm) }
  let epsClass : BurgosCohomologicalChow (canonicalPotentials B) :=
    toCohomologicalChow (canonicalPotentials B)
      (pureArch (canonicalGreenComplex B) (1, 0) hclosed10)
  have heps_sq : epsClass * epsClass = 0 := by
    change toCohomologicalChow (canonicalPotentials B) _ *
      toCohomologicalChow (canonicalPotentials B) _ = 0
    rw [← map_mul, pureArch_mul_pureArch_eq_zero, map_zero]
  let invHom : DualNumber B →ₐ[ℝ] BurgosCohomologicalChow (canonicalPotentials B) :=
    DualNumber.lift ⟨(baseHom, epsClass), heps_sq, fun _ ↦ mul_comm _ _⟩
  let fwdHom : BurgosCohomologicalChow (canonicalPotentials B) →ₐ[ℝ] DualNumber B :=
    Ideal.Quotient.liftₐ (canonicalPotentials B).repShiftIdeal canonicalTripleToDual (by
        rintro _ ⟨u, rfl⟩
        exact TrivSqZeroExt.ext rfl rfl)
  AlgEquiv.ofAlgHom fwdHom invHom (AlgHom.ext fun d ↦ by
      change fwdHom (invHom d) = d
      rw [show invHom d = baseHom d.fst + baseHom d.snd * epsClass from
        DualNumber.lift_apply_apply _ d]
      rw [map_add, map_mul]
      have hb : ∀ z : B, fwdHom (baseHom z) = ⟨z, 0⟩ := fun _ ↦ TrivSqZeroExt.ext rfl rfl
      have he : fwdHom epsClass = ⟨0, 1⟩ := TrivSqZeroExt.ext rfl rfl
      rw [hb, hb, he]
      exact TrivSqZeroExt.ext
        (by
          change d.fst + d.snd * 0 = d.fst
          ring)
        (by
          change (0 : B) + (d.snd * 1 + 0 * 0) = d.snd
          ring))
    (AlgHom.ext fun x ↦ by
      induction x using Quotient.inductionOn with | h T =>
      change invHom (canonicalTripleToDual T) = toCohomologicalChow (canonicalPotentials B) T
      rw [show invHom (canonicalTripleToDual T) =
          baseHom T.cycle + baseHom T.green.1 * epsClass from
        DualNumber.lift_apply_apply _ (canonicalTripleToDual T)]
      have hterm : baseHom T.cycle + baseHom T.green.1 * epsClass =
          toCohomologicalChow (canonicalPotentials B)
            (mkCanonicalTriple T.cycle T.green.1 0) := by
        change toCohomologicalChow (canonicalPotentials B) (mkCanonicalTriple T.cycle 0 0) +
          toCohomologicalChow (canonicalPotentials B) (mkCanonicalTriple T.green.1 0 0) *
            toCohomologicalChow (canonicalPotentials B)
              (pureArch (canonicalGreenComplex B) (1, 0) hclosed10) = _
        rw [← map_mul, ← map_add, greenTriple_mul_pureArch]
        congr 1
        exact BurgosGreenTriple.ext (add_zero _)
          (Prod.ext (add_zero _) (add_zero _))
          (Prod.ext
            (by
              change (0 : B) + T.green.1 * 1 = T.green.1
              ring)
            (by
              change (0 : B) + (T.green.1 + 0) * 0 = 0
              ring))
      rw [hterm]
      have hT : T = (canonicalPotentials B).shiftRepresentative
          (mkCanonicalTriple T.cycle T.green.1 0) T.green.2 := by
        have hfst : T.form.1 = T.cycle := by
          have h := congrArg Prod.fst T.green_eq
          change (0 : B) = T.form.1 - T.cycle at h
          exact sub_eq_zero.mp h.symm
        have hsnd : T.form.2 = T.cycle + T.green.2 := by
          have h := congrArg Prod.snd T.green_eq
          change T.green.2 = T.form.2 - T.cycle at h
          rw [eq_sub_iff_add_eq, add_comm] at h
          exact h.symm
        refine BurgosGreenTriple.ext (add_zero _).symm (Prod.ext ?_ ?_)
          (Prod.ext (add_zero _).symm (zero_add _).symm)
        · change T.form.1 = T.cycle + 0
          rw [hfst, add_zero]
        · change T.form.2 = T.cycle + 0 + T.green.2
          rw [hsnd, add_zero]
      conv_rhs => rw [hT]
      exact (toCohomologicalChow_shiftRepresentative (canonicalPotentials B) _ _).symm)
open Polynomial
/-- Concrete Model 1: the truncated polynomial algebra `ℝ[X] / (X ^ (n + 1))` on `ℙ^n(ℂ)`. -/
abbrev TruncatedPolyAlg (n : ℕ) : Type := AdjoinRoot ((X : ℝ[X]) ^ (n + 1))
/-- Canonical hyperplane generator `H_n = [X] ∈ ℝ[X] / (X ^ (n + 1))`. -/
noncomputable def hyperplaneClass (n : ℕ) : TruncatedPolyAlg n :=
  AdjoinRoot.root ((X : ℝ[X]) ^ (n + 1))
@[scoped simp] theorem hyperplaneClass_pow_succ (n : ℕ) : hyperplaneClass n ^ (n + 1) = 0 := by
  simpa [hyperplaneClass] using AdjoinRoot.eval₂_root ((X : ℝ[X]) ^ (n + 1))
/-- Extraction of the `k`-th polynomial coefficient on `TruncatedPolyAlg n`. -/
noncomputable def truncatedPolyCoeff (n k : ℕ) : TruncatedPolyAlg n →ₗ[ℝ] ℝ :=
  (Polynomial.lcoeff ℝ k).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)))
private theorem modByMonic_X_pow_succ_coeff (n k : ℕ) (p : ℝ[X]) (hk : k < n + 1) :
    (p %ₘ (X : ℝ[X]) ^ (n + 1)).coeff k = p.coeff k := by
  have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff k)
    (Polynomial.modByMonic_add_div p (q := (X : ℝ[X]) ^ (n + 1)))
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hcoeff
  rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hk)), add_zero] at hcoeff
  exact hcoeff
/-- Top-degree complex integration functional `∫_{ℙ^n} : ℝ[X] / (X ^ (n + 1)) →ₗ[ℝ] ℝ`. -/
noncomputable def topInt (n : ℕ) : TruncatedPolyAlg n →ₗ[ℝ] ℝ := truncatedPolyCoeff n n
@[scoped simp] theorem topInt_mk (n : ℕ) (p : ℝ[X]) :
    topInt n (AdjoinRoot.mk ((X : ℝ[X]) ^ (n + 1)) p) = p.coeff n :=
  modByMonic_X_pow_succ_coeff n n p (Nat.lt_succ_self n)
/-- Normalization `∫_{ℙ^n} H_n ^ n = 1` for every dimension `n : ℕ`. -/
@[scoped simp] theorem topInt_hyperplaneClass_pow (n : ℕ) :
    topInt n (hyperplaneClass n ^ n) = 1 := by
  have hmk : hyperplaneClass n ^ n = AdjoinRoot.mk ((X : ℝ[X]) ^ (n + 1)) ((X : ℝ[X]) ^ n) := by
    rw [hyperplaneClass, ← AdjoinRoot.mk_X, ← map_pow]
  rw [hmk, topInt_mk, Polynomial.coeff_X_pow_self]
/-- Poincaré-duality nondegeneracy of `topInt n` on `TruncatedPolyAlg n`. -/
theorem topInt_nondeg (n : ℕ) (ω : TruncatedPolyAlg n)
    (hω : ∀ g : TruncatedPolyAlg n, topInt n (ω * g) = 0) : ω = 0 := by
  induction ω using AdjoinRoot.induction_on with | ih p =>
  have hzero : ∀ k < n + 1, p.coeff k = 0 := fun k hk ↦ by
    have hmul := hω (AdjoinRoot.mk ((X : ℝ[X]) ^ (n + 1)) ((X : ℝ[X]) ^ (n - k)))
    rw [← map_mul, topInt_mk, mul_comm, Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le n k) h),
      show n - (n - k) = k by omega] at hmul
    exact hmul
  have hmod : p %ₘ (X : ℝ[X]) ^ (n + 1) = 0 :=
    (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h)) fun k ↦ by
    rw [Polynomial.coeff_zero]
    by_cases hk : k < n + 1
    · rw [modByMonic_X_pow_succ_coeff n k p hk, hzero k hk]
    · have hlt := Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow (n + 1) (R := ℝ))
      rw [Polynomial.degree_X_pow] at hlt
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hlt (by exact_mod_cast not_lt.mp hk))
  have hmk := AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow (n + 1) (R := ℝ))
    (AdjoinRoot.mk ((X : ℝ[X]) ^ (n + 1)) p)
  rw [AdjoinRoot.modByMonicHom_mk, hmod, map_zero] at hmk
  exact hmk.symm
/-- Concrete Model 1 Green complex on `TruncatedPolyAlg n = ℝ[X] / (X ^ (n + 1))`. -/
noncomputable abbrev truncatedGreenComplex (n : ℕ) :
    BurgosGreenComplex (TruncatedPolyAlg n) (TruncatedPolyAlg n × TruncatedPolyAlg n)
      (TruncatedPolyAlg n × TruncatedPolyAlg n) (TruncatedPolyAlg n)
      (TruncatedPolyAlg n × TruncatedPolyAlg n) := canonicalGreenComplex (TruncatedPolyAlg n)
/-- Unconditional producer 1 of `IsStokesBalanced`: `truncatedGreenComplex n` for all `n`. -/
theorem isStokesBalanced_truncatedGreenComplex (n : ℕ) :
    IsStokesBalanced (truncatedGreenComplex n) := inferInstance
/-- Non-vacuity check on `truncatedGreenComplex n` (`n ≥ 1`): `ddbar (0, 1) • (0, H_n) ≠ 0`. -/
theorem ddbar_curAct_truncated_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (truncatedGreenComplex n).curAct ((truncatedGreenComplex n).ddbar (0, 1))
      (0, hyperplaneClass n) ≠ 0 := by
  intro h0
  have h1 : hyperplaneClass n = 0 := by
    simpa [truncatedGreenComplex, canonicalGreenComplex] using congrArg Prod.snd h0
  have hint := topInt_hyperplaneClass_pow n
  rw [h1, zero_pow (by omega), map_zero] at hint
  exact zero_ne_one hint
/-- Arithmetic hyperplane Green triple `D̂_n(h, u)` in `truncatedGreenComplex n`. -/
noncomputable def hyperplaneGreenTriple (n : ℕ) (h : ℝ) (u : TruncatedPolyAlg n) :
    BurgosGreenTriple (truncatedGreenComplex n) :=
  mkCanonicalTriple (hyperplaneClass n) (algebraMap ℝ (TruncatedPolyAlg n) h) u
/-- Explicit 2-fold star product `D̂_n(h₁, u₁) * D̂_n(h₂, u₂)` in `truncatedGreenComplex n`. -/
theorem hyperplaneGreenTriple_mul (n : ℕ) (h₁ h₂ : ℝ) (u₁ u₂ : TruncatedPolyAlg n) :
    hyperplaneGreenTriple n h₁ u₁ * hyperplaneGreenTriple n h₂ u₂ =
      mkCanonicalTriple (hyperplaneClass n ^ 2) ((h₁ + h₂) • hyperplaneClass n)
        ((hyperplaneClass n + u₁) * (hyperplaneClass n + u₂) - hyperplaneClass n ^ 2) := by
  rw [hyperplaneGreenTriple, hyperplaneGreenTriple, mkCanonicalTriple_mul]
  congr 3
  · exact (sq _).symm
  · simp only [Algebra.smul_def, map_add]
    ring
  · rw [sq]
/-- Explicit 3-fold star product `D̂_n(h₁, u₁) * D̂_n(h₂, u₂) * D̂_n(h₃, u₃)`. -/
theorem hyperplaneGreenTriple_mul_three (n : ℕ) (h₁ h₂ h₃ : ℝ) (u₁ u₂ u₃ : TruncatedPolyAlg n) :
    hyperplaneGreenTriple n h₁ u₁ * hyperplaneGreenTriple n h₂ u₂ * hyperplaneGreenTriple n h₃ u₃ =
      mkCanonicalTriple (hyperplaneClass n ^ 3) ((h₁ + h₂ + h₃) • hyperplaneClass n ^ 2)
        ((hyperplaneClass n + u₁) * (hyperplaneClass n + u₂) * (hyperplaneClass n + u₃) -
          hyperplaneClass n ^ 3) := by
  rw [hyperplaneGreenTriple_mul, hyperplaneGreenTriple, mkCanonicalTriple_mul]
  have hz : hyperplaneClass n ^ 2 * hyperplaneClass n = hyperplaneClass n ^ 3 := by ring
  have hα : hyperplaneClass n * ((h₁ + h₂) • hyperplaneClass n) +
      hyperplaneClass n ^ 2 * algebraMap ℝ (TruncatedPolyAlg n) h₃ =
      (h₁ + h₂ + h₃) • hyperplaneClass n ^ 2 := by
    simp only [Algebra.smul_def, map_add]
    ring
  have hu : (hyperplaneClass n ^ 2 +
        ((hyperplaneClass n + u₁) * (hyperplaneClass n + u₂) - hyperplaneClass n ^ 2)) *
        (hyperplaneClass n + u₃) - hyperplaneClass n ^ 2 * hyperplaneClass n =
      (hyperplaneClass n + u₁) * (hyperplaneClass n + u₂) * (hyperplaneClass n + u₃) -
        hyperplaneClass n ^ 3 := by ring
  rw [hu, hz, hα]
/-- Arakelov height functional on `BurgosGreenTriple (truncatedGreenComplex n)`. -/
noncomputable def truncatedArithHeight (n : ℕ) (c₀ : ℝ) :
    BurgosGreenTriple (truncatedGreenComplex n) →ₗ[ℝ] ℝ where
  toFun T := c₀ * topInt n T.cycle + topInt n T.green.1
  map_add' _ _ := by
    simp only [add_cycle, add_green, Prod.fst_add, map_add]
    ring
  map_smul' _ _ := by
    simp only [smul_cycle, smul_green, Prod.smul_fst, map_smul, smul_eq_mul, RingHom.id_apply]
    ring
/-- Representative-shift invariance of `truncatedArithHeight`. -/
@[scoped simp] theorem truncatedArithHeight_shiftRepresentative
    (n : ℕ) (c₀ : ℝ) (T : BurgosGreenTriple (truncatedGreenComplex n)) (u : TruncatedPolyAlg n) :
    truncatedArithHeight n c₀ ((canonicalPotentials (TruncatedPolyAlg n)).shiftRepresentative T u) =
      truncatedArithHeight n c₀ T := by
  simp only [truncatedArithHeight, LinearMap.coe_mk, AddHom.coe_mk,
    PreLogLogPotentials.shiftRepresentative_cycle, PreLogLogPotentials.shiftRepresentative_green,
    Prod.fst_add]
  have h0 : ((canonicalPotentials (TruncatedPolyAlg n)).potToGreen u).1 = 0 := rfl
  rw [h0, add_zero]
/-- Concrete 2-fold star-product height evaluation on `ℙ^1` (`n = 1`): evaluates to `h₁ + h₂` and
concretely `8` at `(h₁, h₂) = (3, 5)`. -/
theorem truncatedArithHeight_dimOne_twofold (c₀ h₁ h₂ : ℝ) (u₁ u₂ : TruncatedPolyAlg 1) :
    truncatedArithHeight 1 c₀ (hyperplaneGreenTriple 1 h₁ u₁ * hyperplaneGreenTriple 1 h₂ u₂) =
      h₁ + h₂ ∧
    truncatedArithHeight 1 c₀ (hyperplaneGreenTriple 1 3 u₁ * hyperplaneGreenTriple 1 5 u₂) =
      8 := by
  have hmain : ∀ a b : ℝ,
      truncatedArithHeight 1 c₀ (hyperplaneGreenTriple 1 a u₁ * hyperplaneGreenTriple 1 b u₂) =
        a + b := fun a b ↦ by
    rw [hyperplaneGreenTriple_mul]
    have hsq : hyperplaneClass 1 ^ 2 = 0 := hyperplaneClass_pow_succ 1
    have hint : topInt 1 (hyperplaneClass 1) = 1 := by simpa using topInt_hyperplaneClass_pow 1
    simp [truncatedArithHeight, mkCanonicalTriple, hsq, hint]
  refine ⟨hmain h₁ h₂, ?_⟩
  rw [hmain 3 5]
  norm_num
/-- Concrete 3-fold star-product height evaluation on `ℙ^2` (`n = 2`): evaluates to `h₁ + h₂ + h₃`,
giving `13` at `(2, 4, 7)` and `9` on `D̂_2(3, u₁) ^ 3`. -/
theorem truncatedArithHeight_dimTwo_threefold (c₀ h₁ h₂ h₃ : ℝ) (u₁ u₂ u₃ : TruncatedPolyAlg 2) :
    truncatedArithHeight 2 c₀ (hyperplaneGreenTriple 2 h₁ u₁ * hyperplaneGreenTriple 2 h₂ u₂ *
          hyperplaneGreenTriple 2 h₃ u₃) = h₁ + h₂ + h₃ ∧ truncatedArithHeight 2 c₀
        (hyperplaneGreenTriple 2 2 u₁ * hyperplaneGreenTriple 2 4 u₂ *
          hyperplaneGreenTriple 2 7 u₃) = 13 ∧
    truncatedArithHeight 2 c₀ (hyperplaneGreenTriple 2 3 u₁ ^ 3) = 9 := by
  have hmain : ∀ (a b c : ℝ) (v₁ v₂ v₃ : TruncatedPolyAlg 2), truncatedArithHeight 2 c₀
        (hyperplaneGreenTriple 2 a v₁ * hyperplaneGreenTriple 2 b v₂ *
          hyperplaneGreenTriple 2 c v₃) = a + b + c := fun a b c v₁ v₂ v₃ ↦ by
    rw [hyperplaneGreenTriple_mul_three]
    have hcube : hyperplaneClass 2 ^ 3 = 0 := hyperplaneClass_pow_succ 2
    have hint : topInt 2 (hyperplaneClass 2 ^ 2) = 1 := topInt_hyperplaneClass_pow 2
    simp [truncatedArithHeight, mkCanonicalTriple, hcube, hint]
  refine ⟨hmain h₁ h₂ h₃ u₁ u₂ u₃, ?_, ?_⟩
  · rw [hmain 2 4 7 u₁ u₂ u₃]
    norm_num
  · rw [show hyperplaneGreenTriple 2 3 u₁ ^ 3 =
        hyperplaneGreenTriple 2 3 u₁ * hyperplaneGreenTriple 2 3 u₁ *
          hyperplaneGreenTriple 2 3 u₁ by ring, hmain 3 3 3 u₁ u₁ u₁]
    norm_num
/-- General `(n + 1)`-fold self-intersection height theorem on `ℙ^n` for every `n : ℕ`:
`truncatedArithHeight n c₀ (D̂_n(h, u) ^ (n + 1)) = (n + 1) * h` independently of `c₀` and `u`. -/
theorem truncatedArithHeight_self_pow (n : ℕ) (c₀ h : ℝ) (u : TruncatedPolyAlg n) :
    truncatedArithHeight n c₀ (hyperplaneGreenTriple n h u ^ (n + 1)) = (n + 1 : ℝ) * h := by
  have hclosed_h : (truncatedGreenComplex n).ddbar
      (algebraMap ℝ (TruncatedPolyAlg n) h, 0) = 0 := Prod.ext rfl rfl
  have hdecomp : hyperplaneGreenTriple n h u = mkCanonicalTriple (hyperplaneClass n) 0 u +
        pureArch (truncatedGreenComplex n) (algebraMap ℝ (TruncatedPolyAlg n) h, 0) hclosed_h :=
    BurgosGreenTriple.ext (add_zero _).symm (Prod.ext (add_zero _).symm (add_zero _).symm)
      (Prod.ext (zero_add _).symm (add_zero _).symm)
  rw [hdecomp, add_pureArch_pow _ hclosed_h (Nat.le_add_left 1 n)]
  have hbase_cycle : (mkCanonicalTriple (hyperplaneClass n) 0 u ^ (n + 1)).cycle =
      hyperplaneClass n ^ (n + 1) := map_pow (cycleAlgHom (truncatedGreenComplex n)) _ (n + 1)
  have hbase_green : (mkCanonicalTriple (hyperplaneClass n) 0 u ^ (n + 1)).green.1 = 0 := by
    have hdual := congrArg TrivSqZeroExt.snd
      (map_pow (canonicalTripleToDual (B := TruncatedPolyAlg n))
        (mkCanonicalTriple (hyperplaneClass n) 0 u) (n + 1))
    have hinl : canonicalTripleToDual (mkCanonicalTriple (hyperplaneClass n) 0 u) =
        TrivSqZeroExt.inlAlgHom ℝ (TruncatedPolyAlg n) (TruncatedPolyAlg n)
          (hyperplaneClass n) := rfl
    rw [hinl, ← map_pow, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_inl] at hdual
    exact hdual
  simp only [Nat.add_sub_cancel, truncatedArithHeight, LinearMap.coe_mk, AddHom.coe_mk,
    add_cycle, smul_cycle, pureArch_cycle, smul_zero, add_zero, hbase_cycle,
    hyperplaneClass_pow_succ, map_zero, mul_zero, zero_add, add_green, smul_green,
    pureArch_green, Prod.fst_add, hbase_green, Prod.smul_fst]
  change topInt n (((n + 1 : ℕ) : ℝ) • (((mkCanonicalTriple (hyperplaneClass n) 0 u).form ^ n).1 *
        algebraMap ℝ (TruncatedPolyAlg n) h)) = (n + 1 : ℝ) * h
  have hform_fst : ((mkCanonicalTriple (hyperplaneClass n) 0 u).form ^ n).1 =
      hyperplaneClass n ^ n := map_pow (AlgHom.fst ℝ (TruncatedPolyAlg n) (TruncatedPolyAlg n)) _ n
  rw [hform_fst, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
    map_smul, map_smul, topInt_hyperplaneClass_pow, smul_eq_mul, smul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one]

/-! ### Part 7: Model 2: Bivariate Multi-Divisor Model `ℝ[X₁, X₂] / (X₁², X₂²)` -/

/-- Defining ideal `(X₀², X₁²)` in `MvPolynomial (Fin 2) ℝ` for `(ℙ¹ × ℙ¹)(ℂ)`. -/
noncomputable def bivariateDivisorIdeal : Ideal (MvPolynomial (Fin 2) ℝ) :=
  Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X (1 : Fin 2) ^ 2}
/-- Concrete Model 2: the bivariate quotient algebra `ℝ[X₁, X₂] / (X₁², X₂²)`. -/
abbrev BivariateDivisorAlg : Type := MvPolynomial (Fin 2) ℝ ⧸ bivariateDivisorIdeal

/-- First horizontal divisor class `D₁ = [X₀] ∈ BivariateDivisorAlg`. -/
noncomputable def bivDiv₁ : BivariateDivisorAlg :=
  Ideal.Quotient.mk bivariateDivisorIdeal (MvPolynomial.X 0)
/-- Second vertical divisor class `D₂ = [X₁] ∈ BivariateDivisorAlg`. -/
noncomputable def bivDiv₂ : BivariateDivisorAlg :=
  Ideal.Quotient.mk bivariateDivisorIdeal (MvPolynomial.X 1)
@[scoped simp] theorem bivDiv₁_sq : bivDiv₁ ^ 2 = 0 := by
  rw [bivDiv₁, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)
@[scoped simp] theorem bivDiv₂_sq : bivDiv₂ ^ 2 = 0 := by
  rw [bivDiv₂, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
/-- Canonical `ℝ`-algebra homomorphism from `BivariateDivisorAlg` to `DualNumber (DualNumber ℝ)`
sending `D₁ ↦ inl ε` and `D₂ ↦ ε`. -/
noncomputable def bivariateToIteratedDual : BivariateDivisorAlg →ₐ[ℝ] DualNumber (DualNumber ℝ) :=
  let evalHom : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] DualNumber (DualNumber ℝ) := MvPolynomial.aeval
      (![TrivSqZeroExt.inlAlgHom ℝ (DualNumber ℝ) (DualNumber ℝ) DualNumber.eps,
        DualNumber.eps] : Fin 2 → DualNumber (DualNumber ℝ))
  Ideal.Quotient.liftₐ bivariateDivisorIdeal evalHom (by
      have hker : bivariateDivisorIdeal ≤ RingHom.ker evalHom.toRingHom := by
        rw [bivariateDivisorIdeal, Ideal.span_le]
        rintro q (rfl | hq)
        · change evalHom (MvPolynomial.X 0 ^ 2) = 0
          rw [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, ← map_pow,
            DualNumber.eps_pow_two, map_zero]
        · rw [Set.mem_singleton_iff] at hq
          rw [hq]
          change evalHom (MvPolynomial.X 1 ^ 2) = 0
          rw [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
            DualNumber.eps_pow_two]
      exact fun _ ha ↦ hker ha)
/-- Top-degree intersection functional `∫_{ℙ¹ × ℙ¹} : BivariateDivisorAlg →ₗ[ℝ] ℝ` extracting the
`[X₀ X₁]` coefficient via `bivariateToIteratedDual`. -/
noncomputable def bivariateTopInt : BivariateDivisorAlg →ₗ[ℝ] ℝ where
  toFun x := ((bivariateToIteratedDual x).snd).snd
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add]
  map_smul' r x := by
    rw [AlgHom.map_smul_of_tower, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_smul,
      RingHom.id_apply, smul_eq_mul]
/-- Transverse intersection normalization `∫_{ℙ¹ × ℙ¹} (D₁ * D₂) = 1`. -/
@[scoped simp] theorem bivariateTopInt_div₁_mul_div₂ : bivariateTopInt (bivDiv₁ * bivDiv₂) = 1 := by
  change ((bivariateToIteratedDual (bivDiv₁ * bivDiv₂)).snd).snd = 1
  rw [map_mul]
  have hd₁ : bivariateToIteratedDual bivDiv₁ = TrivSqZeroExt.inl DualNumber.eps := by
    change (MvPolynomial.aeval
      (![TrivSqZeroExt.inlAlgHom ℝ (DualNumber ℝ) (DualNumber ℝ) DualNumber.eps,
        DualNumber.eps] : Fin 2 → DualNumber (DualNumber ℝ))) (MvPolynomial.X 0) = _
    simp
  have hd₂ : bivariateToIteratedDual bivDiv₂ = DualNumber.eps := by
    change (MvPolynomial.aeval
      (![TrivSqZeroExt.inlAlgHom ℝ (DualNumber ℝ) (DualNumber ℝ) DualNumber.eps,
        DualNumber.eps] : Fin 2 → DualNumber (DualNumber ℝ))) (MvPolynomial.X 1) = _
    simp
  rw [hd₁, hd₂, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    smul_zero, add_zero]
  change (DualNumber.eps * (1 : DualNumber ℝ)).snd = 1
  rw [mul_one]
  rfl
/-- The transverse intersection cycle `D₁ * D₂` is non-zero in `BivariateDivisorAlg`, and
`D₁ ≠ D₂`. -/
theorem bivDiv₁_mul_bivDiv₂_ne_zero_and_ne : bivDiv₁ * bivDiv₂ ≠ 0 ∧ bivDiv₁ ≠ bivDiv₂ :=
  ⟨fun h0 ↦ zero_ne_one (by
      have h := bivariateTopInt_div₁_mul_div₂
      rw [h0, map_zero] at h
      exact h), fun heq ↦ zero_ne_one (by
      have h := bivariateTopInt_div₁_mul_div₂
      rw [← heq, ← sq, bivDiv₁_sq, map_zero] at h
      exact h)⟩
/-- Concrete Model 2 Green complex on `BivariateDivisorAlg`. -/
noncomputable abbrev bivariateGreenComplex :
    BurgosGreenComplex BivariateDivisorAlg (BivariateDivisorAlg × BivariateDivisorAlg)
      (BivariateDivisorAlg × BivariateDivisorAlg) BivariateDivisorAlg
      (BivariateDivisorAlg × BivariateDivisorAlg) := canonicalGreenComplex BivariateDivisorAlg
/-- Unconditional producer 2 of `IsStokesBalanced`: `bivariateGreenComplex`. -/
theorem isStokesBalanced_bivariateGreenComplex :
    IsStokesBalanced bivariateGreenComplex := inferInstance
/-- First divisor Green triple `𝒟̂₁(h₁, u₁)` in `bivariateGreenComplex`. -/
noncomputable def bivGreenTriple₁ (h₁ : ℝ) (u₁ : BivariateDivisorAlg) :
    BurgosGreenTriple bivariateGreenComplex :=
  mkCanonicalTriple bivDiv₁ (algebraMap ℝ BivariateDivisorAlg h₁) u₁
/-- Second divisor Green triple `𝒟̂₂(h₂, u₂)` in `bivariateGreenComplex`. -/
noncomputable def bivGreenTriple₂ (h₂ : ℝ) (u₂ : BivariateDivisorAlg) :
    BurgosGreenTriple bivariateGreenComplex :=
  mkCanonicalTriple bivDiv₂ (algebraMap ℝ BivariateDivisorAlg h₂) u₂
/-- Explicit transverse divisor star-product formula `𝒟̂₁(h₁, u₁) * 𝒟̂₂(h₂, u₂)`. -/
theorem bivGreenTriple₁_mul_bivGreenTriple₂ (h₁ h₂ : ℝ) (u₁ u₂ : BivariateDivisorAlg) :
    bivGreenTriple₁ h₁ u₁ * bivGreenTriple₂ h₂ u₂ =
      mkCanonicalTriple (bivDiv₁ * bivDiv₂) (h₁ • bivDiv₂ + h₂ • bivDiv₁)
        ((bivDiv₁ + u₁) * (bivDiv₂ + u₂) - bivDiv₁ * bivDiv₂) := by
  rw [bivGreenTriple₁, bivGreenTriple₂, mkCanonicalTriple_mul]
  have hα : bivDiv₂ * algebraMap ℝ BivariateDivisorAlg h₁ +
      bivDiv₁ * algebraMap ℝ BivariateDivisorAlg h₂ = h₁ • bivDiv₂ + h₂ • bivDiv₁ := by
    change Ideal.Quotient.mk bivariateDivisorIdeal
        (MvPolynomial.X 1 * algebraMap ℝ _ h₁ + MvPolynomial.X 0 * algebraMap ℝ _ h₂) =
      Ideal.Quotient.mk bivariateDivisorIdeal (h₁ • MvPolynomial.X 1 + h₂ • MvPolynomial.X 0)
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def]
    ring
  rw [hα]
/-- Arithmetic height functional on `BurgosGreenTriple bivariateGreenComplex`. -/
noncomputable def bivariateArithHeight : BurgosGreenTriple bivariateGreenComplex →ₗ[ℝ] ℝ where
  toFun T := bivariateTopInt T.green.1
  map_add' _ _ := by simp only [add_green, Prod.fst_add, map_add]
  map_smul' _ _ := by simp only [smul_green, Prod.smul_fst, map_smul, smul_eq_mul, RingHom.id_apply]
/-- Segre `(1, 1)`-divisor cubic height theorem on `ℙ¹ × ℙ¹`: evaluates to `6 * (h₁ + h₂)` and
concretely `42` at `(h₁, h₂) = (3, 4)`. -/
theorem bivariateArithHeight_segre_cube (h₁ h₂ : ℝ) (u₁ u₂ : BivariateDivisorAlg) :
    bivariateArithHeight ((bivGreenTriple₁ h₁ u₁ + bivGreenTriple₂ h₂ u₂) ^ 3) = 6 * (h₁ + h₂) ∧
    bivariateArithHeight ((bivGreenTriple₁ 3 u₁ + bivGreenTriple₂ 4 u₂) ^ 3) = 42 := by
  have hcube : ∀ a b : ℝ, bivariateArithHeight ((bivGreenTriple₁ a u₁ + bivGreenTriple₂ b u₂) ^ 3) =
        6 * (a + b) := fun a b ↦ by
    have hdual : bivariateArithHeight ((bivGreenTriple₁ a u₁ + bivGreenTriple₂ b u₂) ^ 3) =
          bivariateTopInt
            (((canonicalTripleToDual (bivGreenTriple₁ a u₁) +
              canonicalTripleToDual (bivGreenTriple₂ b u₂)) ^ 3).snd) := by
      rw [← map_add, ← map_pow]
      rfl
    rw [hdual]
    have hexp : ((canonicalTripleToDual (bivGreenTriple₁ a u₁) +
          canonicalTripleToDual (bivGreenTriple₂ b u₂)) ^ 3).snd =
          (6 * (a + b)) • (bivDiv₁ * bivDiv₂) := by
      set x : DualNumber BivariateDivisorAlg := canonicalTripleToDual (bivGreenTriple₁ a u₁)
      set y : DualNumber BivariateDivisorAlg := canonicalTripleToDual (bivGreenTriple₂ b u₂)
      rw [show (x + y) ^ 3 = (x + y) * ((x + y) * (x + y)) by ring]
      change (bivDiv₁ + bivDiv₂) * ((bivDiv₁ + bivDiv₂) *
                (algebraMap ℝ BivariateDivisorAlg a + algebraMap ℝ BivariateDivisorAlg b) +
              (algebraMap ℝ BivariateDivisorAlg a + algebraMap ℝ BivariateDivisorAlg b) *
                (bivDiv₁ + bivDiv₂)) +
          (algebraMap ℝ BivariateDivisorAlg a + algebraMap ℝ BivariateDivisorAlg b) *
            ((bivDiv₁ + bivDiv₂) * (bivDiv₁ + bivDiv₂)) = (6 * (a + b)) • (bivDiv₁ * bivDiv₂)
      have hd11 : bivDiv₁ * bivDiv₁ = 0 := by rw [← sq, bivDiv₁_sq]
      have hd22 : bivDiv₂ * bivDiv₂ = 0 := by rw [← sq, bivDiv₂_sq]
      have hsq : (bivDiv₁ + bivDiv₂) * (bivDiv₁ + bivDiv₂) = (2 : ℝ) • (bivDiv₁ * bivDiv₂) := by
        calc (bivDiv₁ + bivDiv₂) * (bivDiv₁ + bivDiv₂)
          _ = bivDiv₁ * bivDiv₁ + (bivDiv₁ * bivDiv₂ + bivDiv₁ * bivDiv₂) + bivDiv₂ * bivDiv₂ := by
              ring
          _ = (2 : ℝ) • (bivDiv₁ * bivDiv₂) := by rw [hd11, hd22, zero_add, add_zero, two_smul]
      have hmid :
          (bivDiv₁ + bivDiv₂) *
              (algebraMap ℝ BivariateDivisorAlg a + algebraMap ℝ BivariateDivisorAlg b) +
            (algebraMap ℝ BivariateDivisorAlg a + algebraMap ℝ BivariateDivisorAlg b) *
              (bivDiv₁ + bivDiv₂) = (2 * (a + b)) • (bivDiv₁ + bivDiv₂) := by
        rw [← map_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
          mul_one, one_mul, ← two_smul ℝ, smul_smul]
      rw [hmid, hsq, ← map_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, hsq,
        smul_mul_assoc, one_mul, smul_smul, smul_smul, ← add_smul]
      congr 1
      ring
    rw [hexp, map_smul, bivariateTopInt_div₁_mul_div₂, smul_eq_mul, mul_one]
  refine ⟨hcube h₁ h₂, ?_⟩
  rw [hcube 3 4]
  norm_num

/-- Ground projective-line Green complex (`n = 1`). -/
noncomputable def projectiveLineGreenComplex :
    BurgosGreenComplex (TruncatedPolyAlg 1) (TruncatedPolyAlg 1 × TruncatedPolyAlg 1)
      (TruncatedPolyAlg 1 × TruncatedPolyAlg 1) (TruncatedPolyAlg 1)
      (TruncatedPolyAlg 1 × TruncatedPolyAlg 1) := truncatedGreenComplex 1
/-- Ground Stokes-balance witness on `projectiveLineGreenComplex`. -/
theorem isStokesBalanced_projectiveLine : IsStokesBalanced projectiveLineGreenComplex :=
  isStokesBalanced_truncatedGreenComplex 1
/-- Ground potential module over `projectiveLineGreenComplex`. -/
noncomputable def projectiveLinePotentials :
    PreLogLogPotentials projectiveLineGreenComplex (TruncatedPolyAlg 1) :=
  canonicalPotentials (TruncatedPolyAlg 1)
/-- Ground potential module over `bivariateGreenComplex`. -/
noncomputable def bivariatePotentials :
    PreLogLogPotentials bivariateGreenComplex BivariateDivisorAlg :=
  canonicalPotentials BivariateDivisorAlg
/-- Ground hyperplane Green triple on `ℙ^1` at height `1`. -/
noncomputable def projectiveLineUnitTriple : BurgosGreenTriple projectiveLineGreenComplex :=
  hyperplaneGreenTriple 1 1 0
/-- Ground horizontal divisor Green triple on `ℙ^1 × ℙ^1` at height `1`. -/
noncomputable def bivariateUnitTriple : BurgosGreenTriple bivariateGreenComplex :=
  bivGreenTriple₁ 1 0
/-- Ground Green representative equivalence on `projectiveLineGreenComplex`. -/
theorem isGreenRepEquiv_projectiveLine_shift :
    IsGreenRepEquiv projectiveLinePotentials projectiveLineUnitTriple
      (projectiveLinePotentials.shiftRepresentative projectiveLineUnitTriple (hyperplaneClass 1)) :=
  ⟨hyperplaneClass 1, rfl⟩
/-- Ground Green representative equivalence on `bivariateGreenComplex`. -/
theorem isGreenRepEquiv_bivariate_shift :
    IsGreenRepEquiv bivariatePotentials bivariateUnitTriple
      (bivariatePotentials.shiftRepresentative bivariateUnitTriple bivDiv₁) :=
  ⟨bivDiv₁, rfl⟩

/-! ### Part 8: Sharpness Counterexample — Boundary Residue Obstruction to Star Commutativity -/

/-- Bott–Chern Green carrier `ℝ × ℝ × ℝ` with a third boundary-residue coordinate `g.2.2`. -/
abbrev BoundaryGreenSpace : Type := ℝ × ℝ × ℝ
/-- Explicit perturbed `BurgosGreenComplex` with non-zero boundary residue channel (`E = ℝ³`),
where every `BurgosGreenComplex` axiom holds unconditionally while Stokes reciprocity fails via the
boundary Wronskian `u₂ * r₁ - u₁ * r₂`. -/
def boundaryResidueComplex : BurgosGreenComplex ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ BoundaryGreenSpace where
  cycToCur := (AlgHom.id ℝ ℝ).prod (AlgHom.id ℝ ℝ)
  formToCur := AlgHom.id ℝ (ℝ × ℝ)
  curToCohom := AlgHom.fst ℝ ℝ ℝ
  curAct :=
    { toFun := fun c ↦
        { toFun := fun g ↦ (c.1 * g.1, c.2 * g.2.1, c.2 * g.2.2)
          map_add' := fun _ _ ↦ Prod.ext (mul_add _ _ _) (Prod.ext (mul_add _ _ _) (mul_add _ _ _))
          map_smul' := fun _ _ ↦
            Prod.ext (mul_left_comm _ _ _) (Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)) }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun g ↦ Prod.ext (add_mul c₁.1 c₂.1 g.1)
          (Prod.ext (add_mul c₁.2 c₂.2 g.2.1) (add_mul c₁.2 c₂.2 g.2.2))
      map_smul' := fun r c ↦ LinearMap.ext fun g ↦ Prod.ext (mul_assoc r c.1 g.1)
          (Prod.ext (mul_assoc r c.2 g.2.1) (mul_assoc r c.2 g.2.2)) }
  ddbar :=
    { toFun := fun g ↦ (0, g.2.1)
      map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
      map_smul' := fun r _ ↦ Prod.ext (mul_zero r).symm rfl }
  one_curAct g := Prod.ext (one_mul g.1) (Prod.ext (one_mul g.2.1) (one_mul g.2.2))
  mul_curAct _ _ _ := Prod.ext (mul_assoc _ _ _) (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
  ddbar_curAct c _ := Prod.ext (mul_zero c.1).symm rfl
  curToCohom_ddbar _ := rfl
/-- Exact boundary Wronskian formula for the Stokes residue defect in `boundaryResidueComplex`. -/
@[scoped simp] theorem stokesDefect_boundaryResidue (α₁ u₁ r₁ α₂ u₂ r₂ : ℝ) :
    stokesDefect boundaryResidueComplex (α₁, u₁, r₁) (α₂, u₂, r₂) = (0, 0, u₂ * r₁ - u₁ * r₂) := by
  change ((0 : ℝ) * α₁ - 0 * α₂, u₂ * u₁ - u₁ * u₂, u₂ * r₁ - u₁ * r₂) = (0, 0, u₂ * r₁ - u₁ * r₂)
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
/-- Log-singular Green triple `T(r)` in `boundaryResidueComplex` with boundary weight `r : ℝ`. -/
def logSingularTriple (r : ℝ) : BurgosGreenTriple boundaryResidueComplex where
  cycle := 1
  form := (1, 2)
  green := (0, 1, r)
  green_eq := by
    change ((0 : ℝ), (1 : ℝ)) = (1 - 1, 2 - 1)
    exact Prod.ext (by norm_num) (by norm_num)
/-- Exact star-product commutator of `logSingularTriple r₁` and `logSingularTriple r₂`. -/
theorem logSingularTriple_commutator_eq (r₁ r₂ : ℝ) : logSingularTriple r₁ * logSingularTriple r₂ -
        logSingularTriple r₂ * logSingularTriple r₁ = pureArch boundaryResidueComplex
        (stokesDefect boundaryResidueComplex (logSingularTriple r₁).green
          (logSingularTriple r₂).green)
        (ddbar_stokesDefect boundaryResidueComplex _ _) ∧
    (logSingularTriple r₁ * logSingularTriple r₂ -
        logSingularTriple r₂ * logSingularTriple r₁).green = (0, 0, r₁ - r₂) := by
  refine ⟨greenTriple_mul_sub_comm_eq_pureArch_stokesDefect _ _, ?_⟩
  rw [greenTriple_mul_sub_comm_eq_pureArch_stokesDefect, pureArch_green]
  simp [logSingularTriple]
/-- Sharpness theorem: `boundaryResidueComplex` fails `IsStokesBalanced`, and at `(r₁, r₂) = (1, 0)`
the Stokes defect is non-zero, `T(1) * T(0) ≠ T(0) * T(1)`, and `g₁ *_{GS} g₂ ≠ g₁ *_{sym} g₂`. -/
theorem boundaryResidue_noncomm_and_not_stokesBalanced : ¬ IsStokesBalanced boundaryResidueComplex ∧
    stokesDefect boundaryResidueComplex (logSingularTriple 1).green
        (logSingularTriple 0).green ≠ 0 ∧ logSingularTriple 1 * logSingularTriple 0 ≠
      logSingularTriple 0 * logSingularTriple 1 ∧
    (logSingularTriple 1 * logSingularTriple 0).green ≠
      burgosSymmStar boundaryResidueComplex
        (logSingularTriple 1).form (logSingularTriple 0).form
        (logSingularTriple 1).green (logSingularTriple 0).green := by
  have hdef : stokesDefect boundaryResidueComplex (logSingularTriple 1).green
      (logSingularTriple 0).green = (0, 0, 1) := by simp [logSingularTriple]
  have hdef_ne : stokesDefect boundaryResidueComplex (logSingularTriple 1).green
      (logSingularTriple 0).green ≠ 0 := by
    rw [hdef]
    intro h0
    exact one_ne_zero (congrArg (fun p : BoundaryGreenSpace ↦ p.2.2) h0)
  refine ⟨?_, hdef_ne, ?_, ?_⟩
  · intro hS
    exact hdef_ne ((isStokesBalanced_iff boundaryResidueComplex).mp hS _ _)
  · intro heq
    have hsub : logSingularTriple 1 * logSingularTriple 0 -
        logSingularTriple 0 * logSingularTriple 1 = 0 := sub_eq_zero.mpr heq
    have hgr := (logSingularTriple_commutator_eq 1 0).2
    rw [hsub, zero_green] at hgr
    have h1 : (0 : ℝ) = 1 - 0 := congrArg (fun p : BoundaryGreenSpace ↦ p.2.2) hgr
    norm_num at h1
  · intro hsymm
    have hdiff := gilletSouleStar_sub_burgosSymmStar (logSingularTriple 1) (logSingularTriple 0)
    change (logSingularTriple 1 * logSingularTriple 0).green - burgosSymmStar boundaryResidueComplex
        (logSingularTriple 1).form (logSingularTriple 0).form
        (logSingularTriple 1).green (logSingularTriple 0).green =
      (2⁻¹ : ℝ) • stokesDefect boundaryResidueComplex (logSingularTriple 1).green
        (logSingularTriple 0).green at hdiff
    rw [hsymm, sub_self, hdef] at hdiff
    have h1 : (0 : ℝ) = 2⁻¹ * 1 := congrArg (fun p : BoundaryGreenSpace ↦ p.2.2) hdiff
    norm_num at h1

end AlgebraicGeometry.Arakelov.BurgosGreen.GreenPairCalculus
