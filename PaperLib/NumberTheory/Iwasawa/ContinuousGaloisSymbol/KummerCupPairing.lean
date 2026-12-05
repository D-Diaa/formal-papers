/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Rational
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Real
public import TauCeti.FieldTheory.GaloisCohomology.Steinberg
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Continuous Galois Kummer Cup-Product Symbols and Steinberg Calculus

For a field $F$, an exponent $m \in \mathbb{N}$ invertible in $F$, and a discrete continuous
$G_F$-module $P$, any $G_F$-equivariant biadditive pairing $\mu : \mu_m(F^s) \times \mu_m(F^s)
\to P$ induces the continuous Galois Kummer cup-product symbol $(a, b)_{F, m}^\mu \in
H^2_{\mathrm{cont}}(G_F, P)$ by composing the Kummer map $\delta_m : F^\times \to
H^1_{\mathrm{cont}}(G_F, \mu_m)$ in both slots with the degree-$(1, 1)$ continuous cup product.

## Main declarations

- `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymbHom`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupCocycle`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupPowerClassHom`.
- `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_eq_zero_of_add_eq_one`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_neg_self`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_self`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_swap`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_self_eq_zero_of_odd`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_normUnits_eq_zero`.
- `EtaleCohomology.ContinuousGaloisSymbol.kummerCup_pairing_comm`,
  `EtaleCohomology.ContinuousGaloisSymbol.explicitCoeff2_kummerCupSymb`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_kummerCoeffPow`,
  `EtaleCohomology.ContinuousGaloisSymbol.explicitMap2_kummerCupSymb_baseChange`,
  `EtaleCohomology.ContinuousGaloisSymbol.mu2MulPairing`,
  `EtaleCohomology.ContinuousGaloisSymbol.mu2H2EquivCohomF2`.
- `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_two_eq_zero_iff_quaternionClass_eq_one`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_real_two_neg_one_neg_one_ne_zero`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_rat_two_neg_one_neg_one_ne_zero`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_sharpness_complex_vs_real_and_rat`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupSymb_sharpness_odd_vs_two_diagonal`.

- Following J. Tate, Invent. Math. 36 (1976), 257–274, and
  J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed. (2008).
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol

universe u v w

/-! ### 1. Continuous Kummer Cup-Product Bilinear Homomorphism and Cocycle Formula -/

/-- The continuous Galois Kummer cup-product symbol as a bundled biadditive homomorphism
`Additive Fˣ →+ Additive Fˣ →+ H²(G_F, P)` along a `G_F`-equivariant biadditive pairing `μ`. -/
@[expose]
noncomputable def kummerCupSymbHom (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
    (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y) :
    Additive Fˣ →+ Additive Fˣ →+ TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) P :=
  let kHom := AddMonoidHom.toMultiplicativeRight.symm (TauCeti.kummerMap F m hm)
  ((TauCeti.ContCohomology.explicitCup11 (TauCeti.AbsoluteGaloisGroup F)
    (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P μ
    continuous_of_discreteTopology hμ).comp kHom).compl₂ kHom

/-- The continuous Galois Kummer cup-product symbol `(a, b)_{F, m}^μ ∈ H²(G_F, P)` of two units
`a, b ∈ Fˣ` along an equivariant biadditive pairing `μ : μ_m × μ_m → P`. -/
@[expose]
noncomputable def kummerCupSymb (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
    (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y) (a b : Fˣ) :
    TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) P :=
  kummerCupSymbHom F m hm P μ hμ (Additive.ofMul a) (Additive.ofMul b)

section BasicEval

variable (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
  (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
  [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
  (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
  (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
    μ (g • x) (g • y) = g • μ x y)

/-- Evaluating `kummerCupSymbHom` computes the `(1,1)` cup product of Kummer classes. -/
theorem kummerCupSymbHom_apply (x y : Additive Fˣ) :
    kummerCupSymbHom F m hm P μ hμ x y =
      TauCeti.ContCohomology.explicitCup11 (TauCeti.AbsoluteGaloisGroup F)
        (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P μ continuous_of_discreteTopology hμ
        (TauCeti.kummerMap F m hm x.toMul).toAdd (TauCeti.kummerMap F m hm y.toMul).toAdd := rfl

@[simp] theorem kummerCupSymbHom_ofMul_ofMul (a b : Fˣ) :
    kummerCupSymbHom F m hm P μ hμ (Additive.ofMul a) (Additive.ofMul b) =
      kummerCupSymb F m hm P μ hμ a b := rfl

/-- Unfolding `kummerCupSymb` as the `(1,1)` cup product of the Kummer classes of `a` and `b`. -/
theorem kummerCupSymb_eq_explicitCup11 (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ a b =
      TauCeti.ContCohomology.explicitCup11 (TauCeti.AbsoluteGaloisGroup F)
        (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P μ continuous_of_discreteTopology hμ
        (TauCeti.kummerMap F m hm a).toAdd (TauCeti.kummerMap F m hm b).toAdd := rfl

end BasicEval

section CocycleRepresentative

variable {F : Type u} [Field F] {m : ℕ} {P : Type v} [AddCommGroup P]
  (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)

/-- Given `m`-th roots `α` of `a` and `β` of `b` in `(Fˢ)ˣ`, the inhomogeneous cochain
`(g, h) ↦ μ (g • α / α) (g • (h • β / β))` on `G_F × G_F` valued in `P`. -/
@[expose]
noncomputable def kummerCupCocycle {a b : Fˣ} {α β : (SeparableClosure F)ˣ}
    (hα : α ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a)
    (hβ : β ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom b) :
    TauCeti.AbsoluteGaloisGroup F × TauCeti.AbsoluteGaloisGroup F → P :=
  fun q ↦ μ (TauCeti.kummerCocycle hα q.1) (q.1 • TauCeti.kummerCocycle hβ q.2)

@[simp]
theorem kummerCupCocycle_apply {a b : Fˣ} {α β : (SeparableClosure F)ˣ}
    (hα : α ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a)
    (hβ : β ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom b)
    (g h : TauCeti.AbsoluteGaloisGroup F) :
    kummerCupCocycle μ hα hβ (g, h) =
      μ (TauCeti.kummerCocycle hα g) (g • TauCeti.kummerCocycle hβ h) := rfl

variable [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]

/-- The inhomogeneous Kummer cup cochain attached to `α` and `β` is a continuous `2`-cocycle. -/
theorem kummerCupCocycle_mem_Z2
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y) {a b : Fˣ} {α β : (SeparableClosure F)ˣ}
    (hα : α ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a)
    (hβ : β ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom b) :
    kummerCupCocycle μ hα hβ ∈
      TauCeti.ContCohomology.Z2 (TauCeti.AbsoluteGaloisGroup F) P :=
  TauCeti.ContCohomology.cup11_mem_Z2 (TauCeti.AbsoluteGaloisGroup F)
    (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P μ continuous_of_discreteTopology hμ
    (TauCeti.kummerCocycle_mem_Z1 hα) (TauCeti.kummerCocycle_mem_Z1 hβ)

variable [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]

/-- For `α^m = a` and `β^m = b` in `(Fˢ)ˣ`, `(a, b)_{F, m}^μ` is represented in `H²(G_F, P)` by
`kummerCupCocycle μ hα hβ`. -/
theorem kummerCupSymb_eq_H2pi_kummerCupCocycle
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y) (hm : IsUnit (m : F)) {a b : Fˣ}
    {α β : (SeparableClosure F)ˣ}
    (hα : α ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a)
    (hβ : β ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom b) :
    kummerCupSymb F m hm P μ hμ a b =
      TauCeti.ContCohomology.H2pi (TauCeti.AbsoluteGaloisGroup F) P
        ⟨kummerCupCocycle μ hα hβ, kummerCupCocycle_mem_Z2 μ hμ hα hβ⟩ := by
  rw [kummerCupSymb_eq_explicitCup11, TauCeti.kummerMap_eq_kummerCocycleClass hm hα,
    TauCeti.kummerMap_eq_kummerCocycleClass hm hβ,
    TauCeti.kummerCocycleClass_def, TauCeti.kummerCocycleClass_def]
  exact TauCeti.ContCohomology.explicitCup11_mk (TauCeti.AbsoluteGaloisGroup F)
    (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P μ continuous_of_discreteTopology hμ
    ⟨TauCeti.kummerCocycle hα, TauCeti.kummerCocycle_mem_Z1 hα⟩
    ⟨TauCeti.kummerCocycle hβ, TauCeti.kummerCocycle_mem_Z1 hβ⟩

end CocycleRepresentative

/-! ### 2. Bimultiplicativity, $m$-Power Annihilation, and Power-Class Factorization -/

section BimultiplicativityAndPowerClasses

variable (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
  (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
  [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
  (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
  (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
    μ (g • x) (g • y) = g • μ x y)

/-- Left multiplicativity: `(a₁ * a₂, b) = (a₁, b) + (a₂, b)` in `H²(G_F, P)`. -/
theorem kummerCupSymb_mul_left (a₁ a₂ b : Fˣ) :
    kummerCupSymb F m hm P μ hμ (a₁ * a₂) b =
      kummerCupSymb F m hm P μ hμ a₁ b + kummerCupSymb F m hm P μ hμ a₂ b := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_mul, map_add, AddMonoidHom.add_apply]

/-- Right multiplicativity: `(a, b₁ * b₂) = (a, b₁) + (a, b₂)` in `H²(G_F, P)`. -/
theorem kummerCupSymb_mul_right (a b₁ b₂ : Fˣ) :
    kummerCupSymb F m hm P μ hμ a (b₁ * b₂) =
      kummerCupSymb F m hm P μ hμ a b₁ + kummerCupSymb F m hm P μ hμ a b₂ := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_mul, map_add]

@[simp] theorem kummerCupSymb_one_left (b : Fˣ) : kummerCupSymb F m hm P μ hμ 1 b = 0 := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_one, map_zero, AddMonoidHom.zero_apply]

@[simp] theorem kummerCupSymb_one_right (a : Fˣ) : kummerCupSymb F m hm P μ hμ a 1 = 0 := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_one, map_zero]

@[simp] theorem kummerCupSymb_inv_left (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ a⁻¹ b = -kummerCupSymb F m hm P μ hμ a b := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_inv, map_neg, AddMonoidHom.neg_apply]

@[simp] theorem kummerCupSymb_inv_right (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ a b⁻¹ = -kummerCupSymb F m hm P μ hμ a b := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_inv, map_neg]

/-- Simultaneous inversion in both slots leaves the symbol unchanged: `(a⁻¹, b⁻¹) = (a, b)`. -/
theorem kummerCupSymb_inv_inv (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ a⁻¹ b⁻¹ = kummerCupSymb F m hm P μ hμ a b := by
  rw [kummerCupSymb_inv_left, kummerCupSymb_inv_right, neg_neg]

/-- Right division rule: `(a, b₁ / b₂) = (a, b₁) - (a, b₂)`. -/
theorem kummerCupSymb_div_right (a b₁ b₂ : Fˣ) :
    kummerCupSymb F m hm P μ hμ a (b₁ / b₂) =
      kummerCupSymb F m hm P μ hμ a b₁ - kummerCupSymb F m hm P μ hμ a b₂ := by
  rw [div_eq_mul_inv, kummerCupSymb_mul_right, kummerCupSymb_inv_right, sub_eq_add_neg]

/-- Natural-power linearity in the first argument: `(a ^ k, b) = k • (a, b)`. -/
theorem kummerCupSymb_pow_left (a b : Fˣ) (k : ℕ) :
    kummerCupSymb F m hm P μ hμ (a ^ k) b = k • kummerCupSymb F m hm P μ hμ a b := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_pow, map_nsmul, AddMonoidHom.nsmul_apply]

/-- Natural-power linearity in the second argument: `(a, b ^ k) = k • (a, b)`. -/
theorem kummerCupSymb_pow_right (a b : Fˣ) (k : ℕ) :
    kummerCupSymb F m hm P μ hμ a (b ^ k) = k • kummerCupSymb F m hm P μ hμ a b := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_pow, map_nsmul]

/-- Integer-power linearity in the first argument: `(a ^ n, b) = n • (a, b)`. -/
theorem kummerCupSymb_zpow_left (a b : Fˣ) (n : ℤ) :
    kummerCupSymb F m hm P μ hμ (a ^ n) b = n • kummerCupSymb F m hm P μ hμ a b := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_zpow, map_zsmul, AddMonoidHom.zsmul_apply]

/-- Integer-power linearity in the second argument: `(a, b ^ n) = n • (a, b)`. -/
theorem kummerCupSymb_zpow_right (a b : Fˣ) (n : ℤ) :
    kummerCupSymb F m hm P μ hμ a (b ^ n) = n • kummerCupSymb F m hm P μ hμ a b := by
  simp only [← kummerCupSymbHom_ofMul_ofMul, ofMul_zpow, map_zsmul]

/-- If `a` is an `m`-th power in `Fˣ`, then `(a, b)_{F, m}^μ = 0` for every `b ∈ Fˣ`. -/
theorem kummerCupSymb_eq_zero_of_exists_pow_left {a : Fˣ} (ha : ∃ u : Fˣ, u ^ m = a) (b : Fˣ) :
    kummerCupSymb F m hm P μ hμ a b = 0 := by
  rw [kummerCupSymb_eq_explicitCup11, (TauCeti.kummerMap_eq_one_iff hm a).mpr ha, toAdd_one,
    map_zero, AddMonoidHom.zero_apply]

/-- If `b` is an `m`-th power in `Fˣ`, then `(a, b)_{F, m}^μ = 0` for every `a ∈ Fˣ`. -/
theorem kummerCupSymb_eq_zero_of_exists_pow_right (a : Fˣ) {b : Fˣ} (hb : ∃ v : Fˣ, v ^ m = b) :
    kummerCupSymb F m hm P μ hμ a b = 0 := by
  rw [kummerCupSymb_eq_explicitCup11, (TauCeti.kummerMap_eq_one_iff hm b).mpr hb, toAdd_one,
    map_zero]

/-- Annihilation of `m`-th powers in the first argument: `(a ^ m, b)_{F, m}^μ = 0`. -/
@[simp] theorem kummerCupSymb_pow_self_left (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ (a ^ m) b = 0 :=
  kummerCupSymb_eq_zero_of_exists_pow_left F m hm P μ hμ ⟨a, rfl⟩ b

/-- Annihilation of `m`-th powers in the second argument: `(a, b ^ m)_{F, m}^μ = 0`. -/
@[simp] theorem kummerCupSymb_pow_self_right (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ a (b ^ m) = 0 :=
  kummerCupSymb_eq_zero_of_exists_pow_right F m hm P μ hμ a ⟨b, rfl⟩

/-- Every Kummer cup-product symbol `(a, b)_{F, m}^μ` is `m`-torsion in `H²(G_F, P)`. -/
@[simp] theorem nsmul_self_kummerCupSymb (a b : Fˣ) :
    m • kummerCupSymb F m hm P μ hμ a b = 0 := by
  rw [← kummerCupSymb_pow_left, kummerCupSymb_pow_self_left]

end BimultiplicativityAndPowerClasses

/-- The descended Kummer cup-product pairing on `m`-th power classes
`Additive (Fˣ ⧸ (Fˣ)^m) →+ Additive (Fˣ ⧸ (Fˣ)^m) →+ H²(G_F, P)`. -/
@[expose]
noncomputable def kummerCupPowerClassHom (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
    (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y) :
    Additive (TauCeti.powerClassQuotient Fˣ m) →+ Additive (TauCeti.powerClassQuotient Fˣ m) →+
      TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) P :=
  let kIso := ((MulEquiv.toAdditiveLeft (TauCeti.kummerIso F m hm)).trans
    (AddEquiv.additiveMultiplicative (G := TauCeti.ContCohomology.H1
      (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)))).toAddMonoidHom
  ((TauCeti.ContCohomology.explicitCup11 (TauCeti.AbsoluteGaloisGroup F)
    (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P μ
    continuous_of_discreteTopology hμ).comp kIso).compl₂ kIso

section PowerClassFactorization

variable (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
  (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
  [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
  (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
  (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
    μ (g • x) (g • y) = g • μ x y)

/-- On quotient representatives, `kummerCupPowerClassHom` recovers `kummerCupSymb`. -/
@[simp] theorem kummerCupPowerClassHom_mk (a b : Fˣ) :
    kummerCupPowerClassHom F m hm P μ hμ
        (Additive.ofMul (QuotientGroup.mk a)) (Additive.ofMul (QuotientGroup.mk b)) =
      kummerCupSymb F m hm P μ hμ a b := by
  change TauCeti.ContCohomology.explicitCup11 (TauCeti.AbsoluteGaloisGroup F)
      (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P μ continuous_of_discreteTopology hμ
      (Multiplicative.toAdd (TauCeti.kummerIso F m hm (QuotientGroup.mk a)))
      (Multiplicative.toAdd (TauCeti.kummerIso F m hm (QuotientGroup.mk b))) =
    kummerCupSymb F m hm P μ hμ a b
  rw [TauCeti.kummerIso_mk, TauCeti.kummerIso_mk, kummerCupSymb_eq_explicitCup11]

/-- Factorization of `kummerCupSymb` through `TauCeti.powerClassHom Fˣ m : Fˣ →* Fˣ ⧸ (Fˣ)^m`. -/
theorem kummerCupPowerClassHom_powerClassHom (a b : Fˣ) :
    kummerCupPowerClassHom F m hm P μ hμ
        (Additive.ofMul (TauCeti.powerClassHom Fˣ m a))
        (Additive.ofMul (TauCeti.powerClassHom Fˣ m b)) =
      kummerCupSymb F m hm P μ hμ a b := by
  rw [TauCeti.powerClassHom_apply, TauCeti.powerClassHom_apply, kummerCupPowerClassHom_mk]

/-- Uniqueness of the biadditive power-class factorization through `TauCeti.powerClassHom Fˣ m`. -/
theorem kummerCupPowerClassHom_unique
    (Φ : Additive (TauCeti.powerClassQuotient Fˣ m) →+
      Additive (TauCeti.powerClassQuotient Fˣ m) →+
        TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) P)
    (hΦ : ∀ a b : Fˣ, Φ (Additive.ofMul (TauCeti.powerClassHom Fˣ m a))
      (Additive.ofMul (TauCeti.powerClassHom Fˣ m b)) = kummerCupSymb F m hm P μ hμ a b) :
    Φ = kummerCupPowerClassHom F m hm P μ hμ := by
  refine AddMonoidHom.ext fun x ↦ AddMonoidHom.ext fun y ↦ ?_
  obtain ⟨a, ha⟩ := TauCeti.powerClassHom_surjective Fˣ m x.toMul
  obtain ⟨b, hb⟩ := TauCeti.powerClassHom_surjective Fˣ m y.toMul
  have hx : x = Additive.ofMul (TauCeti.powerClassHom Fˣ m a) := by rw [ha, ofMul_toMul]
  have hy : y = Additive.ofMul (TauCeti.powerClassHom Fˣ m b) := by rw [hb, ofMul_toMul]
  rw [hx, hy, hΦ, kummerCupPowerClassHom_powerClassHom]

end PowerClassFactorization

/-! ### 3. Steinberg Vanishing, Derived Symbol Calculus, and Norm Annihilation -/

section SteinbergAndCalculus

variable (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
  (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
  [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
  (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
  (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
    μ (g • x) (g • y) = g • μ x y)

/-- **Steinberg vanishing theorem**: if `(a : F) + (b : F) = 1`, then `(a, b)_{F, m}^μ = 0` in
`H²(G_F, P)` for every `G_F`-equivariant biadditive pairing `μ : μ_m × μ_m → P`. -/
theorem kummerCupSymb_eq_zero_of_add_eq_one {a b : Fˣ} (hab : (a : F) + (b : F) = 1) :
    kummerCupSymb F m hm P μ hμ a b = 0 :=
  TauCeti.explicitCup11_kummerMap_eq_zero_of_add_eq_one μ hμ hm hab

/-- Right `1 - a` form of the Steinberg relation: if `(b : F) = 1 - (a : F)`, then `(a, b) = 0`. -/
theorem kummerCupSymb_eq_zero_of_eq_one_sub_right {a b : Fˣ} (hb : (b : F) = 1 - (a : F)) :
    kummerCupSymb F m hm P μ hμ a b = 0 :=
  kummerCupSymb_eq_zero_of_add_eq_one F m hm P μ hμ (by rw [hb, add_sub_cancel])

/-- Coprime-power Steinberg vanishing: if `(a : F) ^ k + (b : F) = 1` with `Nat.Coprime k m`,
then `(a, b)_{F, m}^μ = 0`. -/
theorem kummerCupSymb_eq_zero_of_pow_add_eq_one_of_coprime {a b : Fˣ} {k : ℕ}
    (hab : (a : F) ^ k + (b : F) = 1) (hcop : Nat.Coprime k m) :
    kummerCupSymb F m hm P μ hμ a b = 0 := by
  have hk : (k : ℤ) • kummerCupSymb F m hm P μ hμ a b = 0 := by
    rw [natCast_zsmul, ← kummerCupSymb_pow_left]
    exact kummerCupSymb_eq_zero_of_add_eq_one F m hm P μ hμ (by rwa [Units.val_pow_eq_pow_val])
  have hm_z : (m : ℤ) • kummerCupSymb F m hm P μ hμ a b = 0 := by
    rw [natCast_zsmul, nsmul_self_kummerCupSymb]
  have hbez : (k : ℤ) * Nat.gcdA k m + (m : ℤ) * Nat.gcdB k m = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab k m
    rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
    exact hgcd.symm
  calc
    kummerCupSymb F m hm P μ hμ a b = (1 : ℤ) • kummerCupSymb F m hm P μ hμ a b :=
      (one_zsmul _).symm
    _ = (Nat.gcdA k m * (k : ℤ) + Nat.gcdB k m * (m : ℤ)) • kummerCupSymb F m hm P μ hμ a b := by
      congr 1
      linear_combination -hbez
    _ = Nat.gcdA k m • ((k : ℤ) • kummerCupSymb F m hm P μ hμ a b) +
        Nat.gcdB k m • ((m : ℤ) • kummerCupSymb F m hm P μ hμ a b) := by
      rw [add_zsmul, mul_zsmul, mul_zsmul]
    _ = 0 := by rw [hk, hm_z, smul_zero, smul_zero, add_zero]

/-- **Anti-self-annihilation**: `(a, -a)_{F, m}^μ = 0` for every unit `a ∈ Fˣ`, proved via
`-a = (1 - a) / (1 - a⁻¹)` for `a ≠ 1`. -/
@[simp] theorem kummerCupSymb_neg_self (a : Fˣ) :
    kummerCupSymb F m hm P μ hμ a (-a) = 0 := by
  by_cases ha : a = 1
  · rw [ha, kummerCupSymb_one_left]
  · have ha_val : 1 - (a : F) ≠ 0 := fun hsub ↦ ha (Units.ext (sub_eq_zero.mp hsub).symm)
    have hainv_val : 1 - ((a⁻¹ : Fˣ) : F) ≠ 0 := fun hsub ↦
      ha (inv_eq_one.mp (Units.ext (sub_eq_zero.mp hsub).symm))
    let u : Fˣ := Units.mk0 (1 - (a : F)) ha_val
    let v : Fˣ := Units.mk0 (1 - ((a⁻¹ : Fˣ) : F)) hainv_val
    have hdecomp : -a = u / v := by
      have hmul : (-a) * v = u := by
        apply Units.ext
        simp only [u, v, Units.val_mul, Units.val_neg, Units.val_mk0]
        rw [mul_sub, mul_one, neg_mul, a.mul_inv]
        ring
      rw [← hmul, mul_div_cancel_right]
    have hu := kummerCupSymb_eq_zero_of_eq_one_sub_right F m hm P μ hμ (Units.val_mk0 ha_val)
    have hv_inv := kummerCupSymb_eq_zero_of_eq_one_sub_right F m hm P μ hμ (Units.val_mk0 hainv_val)
    rw [kummerCupSymb_inv_left, neg_eq_zero] at hv_inv
    rw [hdecomp, kummerCupSymb_div_right, hu, hv_inv, sub_zero]

/-- Pairing any unit `a ∈ Fˣ` with `-1` on the right produces a `2`-torsion class. -/
theorem two_nsmul_kummerCupSymb_neg_one_right (a : Fˣ) :
    2 • kummerCupSymb F m hm P μ hμ a (-1) = 0 := by
  have hsq : (-1 : Fˣ) ^ 2 = 1 := Units.ext (by norm_num)
  rw [← kummerCupSymb_pow_right, hsq, kummerCupSymb_one_right]

/-- Because `(a, -1)` is `2`-torsion, its additive inverse equals `(a, -1)` itself. -/
theorem neg_kummerCupSymb_neg_one_right (a : Fˣ) :
    -kummerCupSymb F m hm P μ hμ a (-1) = kummerCupSymb F m hm P μ hμ a (-1) := by
  have hinv : (-1 : Fˣ)⁻¹ = -1 := Units.ext (by norm_num)
  rw [← kummerCupSymb_inv_right, hinv]

/-- **Diagonal identity**: `(a, a)_{F, m}^μ = (a, -1)_{F, m}^μ` for every unit `a ∈ Fˣ`. -/
theorem kummerCupSymb_self (a : Fˣ) :
    kummerCupSymb F m hm P μ hμ a a = kummerCupSymb F m hm P μ hμ a (-1) := by
  have hneg : -a = a * (-1) := Units.ext (by simp)
  have h0 := kummerCupSymb_neg_self F m hm P μ hμ a
  rw [hneg, kummerCupSymb_mul_right] at h0
  rw [eq_neg_of_add_eq_zero_left h0, neg_kummerCupSymb_neg_one_right]

/-- Every diagonal Kummer cup-product symbol `(a, a)_{F, m}^μ` is `2`-torsion in `H²(G_F, P)`. -/
theorem two_nsmul_kummerCupSymb_self (a : Fˣ) :
    2 • kummerCupSymb F m hm P μ hμ a a = 0 := by
  rw [kummerCupSymb_self, two_nsmul_kummerCupSymb_neg_one_right]

/-- **Graded skew-symmetry (additive form)**: `(a, b)_{F, m}^μ + (b, a)_{F, m}^μ = 0`. -/
theorem kummerCupSymb_add_swap (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ a b + kummerCupSymb F m hm P μ hμ b a = 0 := by
  have hab : -(a * b) = (-a) * b := Units.ext (by simp [neg_mul])
  have h0 := kummerCupSymb_neg_self F m hm P μ hμ (a * b)
  rw [hab, kummerCupSymb_mul_left, kummerCupSymb_mul_right, kummerCupSymb_mul_right,
    kummerCupSymb_neg_self, zero_add] at h0
  have hna : -a = (-1) * a := Units.ext (by simp)
  have htail :
      kummerCupSymb F m hm P μ hμ b (-a) + kummerCupSymb F m hm P μ hμ b b =
        kummerCupSymb F m hm P μ hμ b a := by
    rw [hna, kummerCupSymb_mul_right, kummerCupSymb_self F m hm P μ hμ b]
    calc
      kummerCupSymb F m hm P μ hμ b (-1) + kummerCupSymb F m hm P μ hμ b a +
          kummerCupSymb F m hm P μ hμ b (-1) =
          kummerCupSymb F m hm P μ hμ b a + 2 • kummerCupSymb F m hm P μ hμ b (-1) := by
        rw [two_nsmul]
        abel
      _ = kummerCupSymb F m hm P μ hμ b a := by
        rw [two_nsmul_kummerCupSymb_neg_one_right, add_zero]
  rwa [htail] at h0

/-- **Graded skew-symmetry**: `(b, a)_{F, m}^μ = -(a, b)_{F, m}^μ` for all units `a, b ∈ Fˣ`. -/
theorem kummerCupSymb_swap (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ b a = -kummerCupSymb F m hm P μ hμ a b :=
  eq_neg_of_add_eq_zero_right (kummerCupSymb_add_swap F m hm P μ hμ a b)

/-- Left anti-self-annihilation: `(-a, a)_{F, m}^μ = 0` for every unit `a ∈ Fˣ`. -/
@[simp] theorem kummerCupSymb_neg_self_left (a : Fˣ) :
    kummerCupSymb F m hm P μ hμ (-a) a = 0 := by
  rw [kummerCupSymb_swap, kummerCupSymb_neg_self, neg_zero]

/-- When `P` is `2`-torsion (`∀ p : P, 2 • p = 0`), the Kummer cup-product symbol is symmetric. -/
theorem kummerCupSymb_swap_eq_self_of_two_nsmul_eq_zero (hP : ∀ p : P, 2 • p = 0) (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ b a = kummerCupSymb F m hm P μ hμ a b := by
  have h2 : 2 • kummerCupSymb F m hm P μ hμ a b = 0 :=
    TauCeti.ContCohomology.nsmul_H2_eq_zero hP (kummerCupSymb F m hm P μ hμ a b)
  rw [two_nsmul] at h2
  rw [kummerCupSymb_swap]
  exact neg_eq_of_add_eq_zero_right h2

/-- When `m` is odd, the Kummer class of `-1` in `H¹(G_F, μ_m)` is trivial (`(-1)^m = -1`). -/
theorem kummerMap_neg_one_eq_one_of_odd (hodd : Odd m) :
    TauCeti.kummerMap F m hm (-1) = 1 :=
  (TauCeti.kummerMap_eq_one_iff hm (-1)).mpr ⟨-1, hodd.neg_one_pow⟩

/-- When `m` is odd, `(a, -1)_{F, m}^μ = 0` for every unit `a ∈ Fˣ`. -/
theorem kummerCupSymb_neg_one_right_eq_zero_of_odd (hodd : Odd m) (a : Fˣ) :
    kummerCupSymb F m hm P μ hμ a (-1) = 0 :=
  kummerCupSymb_eq_zero_of_exists_pow_right F m hm P μ hμ a ⟨-1, hodd.neg_one_pow⟩

/-- **Alternating property at odd exponents**: when `m` is odd, `(a, a)_{F, m}^μ = 0`. -/
theorem kummerCupSymb_self_eq_zero_of_odd (hodd : Odd m) (a : Fˣ) :
    kummerCupSymb F m hm P μ hμ a a = 0 := by
  rw [kummerCupSymb_self]
  exact kummerCupSymb_neg_one_right_eq_zero_of_odd F m hm P μ hμ hodd a

/-- **Norm annihilation on the right**: if `a ∈ Fˣ` becomes an `m`-th power `β^m = a` in a finite
separable extension `L/F` (`σ : L →ₐ[F] Fˢ`), then `(a, N_{L/F}(c))_{F, m}^μ = 0` for `c ∈ Lˣ`. -/
theorem kummerCupSymb_normUnits_eq_zero {L : Type w} [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ m = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    kummerCupSymb F m hm P μ hμ a (TauCeti.Algebra.normUnits F c) = 0 :=
  TauCeti.explicitCup11_kummerMap_normUnits_eq_zero μ hμ hm σ hβ c

/-- **Norm annihilation on the left**: if `a ∈ Fˣ` becomes an `m`-th power in `L/F`
(`σ : L →ₐ[F] Fˢ`), then `(N_{L/F}(c), a)_{F, m}^μ = 0` for every `c ∈ Lˣ`. -/
theorem kummerCupSymb_normUnits_left_eq_zero {L : Type w} [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ m = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    kummerCupSymb F m hm P μ hμ (TauCeti.Algebra.normUnits F c) a = 0 := by
  rw [kummerCupSymb_swap, kummerCupSymb_normUnits_eq_zero F m hm P μ hμ σ hβ c, neg_zero]

end SteinbergAndCalculus

/-! ### 4. Automatic Pairing Symmetry, Naturality in Target Pairing, Level & Base Change -/

/-- **Automatic symmetry of biadditive pairings on `μ_m`**: when `IsUnit (m : F)`, `KummerCoeff F m`
is cyclic of order `m`, so every biadditive `μ : KummerCoeff F m →+ KummerCoeff F m →+ P` satisfies
`μ x y = μ y x`. -/
theorem kummerCup_pairing_comm {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    {P : Type v} [AddCommGroup P] (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
    (x y : TauCeti.KummerCoeff F m) : μ x y = μ y x := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hm
    exact not_isUnit_zero hm
  have _ : NeZero m := ⟨hm0⟩
  let e := TauCeti.kummerCoeffAddEquivZMod hm
  let g₀ : TauCeti.KummerCoeff F m := e.symm 1
  have hx : x = (e x).val • g₀ := e.injective <| by
    rw [map_nsmul, AddEquiv.apply_symm_apply, nsmul_one, ZMod.natCast_zmod_val]
  have hy : y = (e y).val • g₀ := e.injective <| by
    rw [map_nsmul, AddEquiv.apply_symm_apply, nsmul_one, ZMod.natCast_zmod_val]
  rw [hx, hy]
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, ← mul_nsmul]
  rw [Nat.mul_comm]

/-- For `IsUnit (m : F)`, every biadditive pairing `μ` on `KummerCoeff F m` equals `μ.flip`. -/
theorem kummerCup_pairing_flip {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    {P : Type v} [AddCommGroup P] (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P) :
    μ.flip = μ := by
  ext x y
  exact kummerCup_pairing_comm hm μ y x

section TargetNaturality

variable (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
  (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
  [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
  (Q : Type w) [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) Q]
  [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) Q]
  (μP : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
  (hμP : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
    μP (g • x) (g • y) = g • μP x y)
  (μQ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ Q)
  (hμQ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
    μQ (g • x) (g • y) = g • μQ x y)

/-- **Naturality of `kummerCupSymb` in the target module**: an equivariant `f : P →+[G_F] Q`
intertwining `μP` and `μQ` maps `(a, b)_{F, m}^{μP}` to `(a, b)_{F, m}^{μQ}`. -/
theorem explicitCoeff2_kummerCupSymb (f : P →+[TauCeti.AbsoluteGaloisGroup F] Q)
    (hf : ∀ x y : TauCeti.KummerCoeff F m, f (μP x y) = μQ x y) (a b : Fˣ) :
    TauCeti.ContCohomology.explicitCoeff2 (TauCeti.AbsoluteGaloisGroup F) P f
        continuous_of_discreteTopology (kummerCupSymb F m hm P μP hμP a b) =
      kummerCupSymb F m hm Q μQ hμQ a b := by
  rw [kummerCupSymb_eq_explicitCup11, kummerCupSymb_eq_explicitCup11]
  have hnat := TauCeti.ContCohomology.explicitCoeff2_explicitCup11
    (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P
    (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) Q
    μP continuous_of_discreteTopology hμP μQ continuous_of_discreteTopology hμQ
    (DistribMulActionHom.id (TauCeti.AbsoluteGaloisGroup F))
    (DistribMulActionHom.id (TauCeti.AbsoluteGaloisGroup F)) f
    continuous_id continuous_id continuous_of_discreteTopology (fun x y ↦ hf x y)
    (TauCeti.kummerMap F m hm a).toAdd (TauCeti.kummerMap F m hm b).toAdd
  simpa only [TauCeti.ContCohomology.explicitCoeff1_id, AddMonoidHom.id_apply] using hnat

/-- **Equivalence naturality of `kummerCupSymb`** along an equivariant `e : P ≃+ Q`. -/
theorem explicitCoeff2Equiv_kummerCupSymb (e : P ≃+ Q)
    (he : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (p : P), e (g • p) = g • e p)
    (hpair : ∀ x y : TauCeti.KummerCoeff F m, e (μP x y) = μQ x y) (a b : Fˣ) :
    TauCeti.ContCohomology.explicitCoeff2Equiv (TauCeti.AbsoluteGaloisGroup F) P e
        continuous_of_discreteTopology continuous_of_discreteTopology he
        (kummerCupSymb F m hm P μP hμP a b) =
      kummerCupSymb F m hm Q μQ hμQ a b := by
  rw [TauCeti.ContCohomology.explicitCoeff2Equiv_apply]
  exact explicitCoeff2_kummerCupSymb F m hm P Q μP hμP μQ hμQ
    { e.toAddMonoidHom with map_smul' := he } hpair a b

/-- Non-vanishing detection along an equivariant target map intertwining `μP` and `μQ`. -/
theorem kummerCupSymb_ne_zero_of_intertwining (f : P →+[TauCeti.AbsoluteGaloisGroup F] Q)
    (hf : ∀ x y : TauCeti.KummerCoeff F m, f (μP x y) = μQ x y)
    {a b : Fˣ} (hne : kummerCupSymb F m hm Q μQ hμQ a b ≠ 0) :
    kummerCupSymb F m hm P μP hμP a b ≠ 0 := by
  intro hz
  apply hne
  rw [← explicitCoeff2_kummerCupSymb F m hm P Q μP hμP μQ hμQ f hf a b, hz, map_zero]

end TargetNaturality

section PairingLinearityAndFunctoriality

variable (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
  (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
  [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]

/-- Linearity of `kummerCupSymb` in the pairing: `(a, b)^{μ₁ + μ₂} = (a, b)^{μ₁} + (a, b)^{μ₂}`. -/
theorem kummerCupSymb_add_pairing
    (μ₁ μ₂ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
    (hμ₁ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ₁ (g • x) (g • y) = g • μ₁ x y)
    (hμ₂ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ₂ (g • x) (g • y) = g • μ₂ x y)
    (hμ₁₂ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      (μ₁ + μ₂) (g • x) (g • y) = g • (μ₁ + μ₂) x y) (a b : Fˣ) :
    kummerCupSymb F m hm P (μ₁ + μ₂) hμ₁₂ a b =
      kummerCupSymb F m hm P μ₁ hμ₁ a b + kummerCupSymb F m hm P μ₂ hμ₂ a b := by
  obtain ⟨α, hα⟩ := TauCeti.exists_pow_eq_units_map hm a
  obtain ⟨β, hβ⟩ := TauCeti.exists_pow_eq_units_map hm b
  rw [kummerCupSymb_eq_H2pi_kummerCupCocycle (μ₁ + μ₂) hμ₁₂ hm hα hβ,
    kummerCupSymb_eq_H2pi_kummerCupCocycle μ₁ hμ₁ hm hα hβ,
    kummerCupSymb_eq_H2pi_kummerCupCocycle μ₂ hμ₂ hm hα hβ,
    ← (TauCeti.ContCohomology.H2pi (TauCeti.AbsoluteGaloisGroup F) P).map_add]
  exact congrArg _ (Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl))

/-- **Level-change compatibility**: for `d ∣ m` with `IsUnit (m : F)`, pulling a level-`d`
pairing `μ` back along `TauCeti.kummerCoeffPow F hd : μ_m →+[G_F] μ_d` preserves the symbol. -/
theorem kummerCupSymb_kummerCoeffPow {d : ℕ} (hd : d ∣ m)
    (μ : TauCeti.KummerCoeff F d →+ TauCeti.KummerCoeff F d →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F d),
      μ (g • x) (g • y) = g • μ x y)
    (hμ_pull : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      ((μ.comp (TauCeti.kummerCoeffPow F hd).toAddMonoidHom).compl₂
        (TauCeti.kummerCoeffPow F hd).toAddMonoidHom) (g • x) (g • y) =
        g • ((μ.comp (TauCeti.kummerCoeffPow F hd).toAddMonoidHom).compl₂
          (TauCeti.kummerCoeffPow F hd).toAddMonoidHom) x y) (a b : Fˣ) :
    kummerCupSymb F m hm P ((μ.comp (TauCeti.kummerCoeffPow F hd).toAddMonoidHom).compl₂
        (TauCeti.kummerCoeffPow F hd).toAddMonoidHom) hμ_pull a b =
      kummerCupSymb F d (isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hm) P μ hμ a b := by
  rw [kummerCupSymb_eq_explicitCup11, kummerCupSymb_eq_explicitCup11]
  have hnat := TauCeti.ContCohomology.explicitCoeff2_explicitCup11
    (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P
    (TauCeti.KummerCoeff F d) (TauCeti.KummerCoeff F d) P
    ((μ.comp (TauCeti.kummerCoeffPow F hd).toAddMonoidHom).compl₂
      (TauCeti.kummerCoeffPow F hd).toAddMonoidHom) continuous_of_discreteTopology hμ_pull
    μ continuous_of_discreteTopology hμ (TauCeti.kummerCoeffPow F hd) (TauCeti.kummerCoeffPow F hd)
    (DistribMulActionHom.id (TauCeti.AbsoluteGaloisGroup F))
    continuous_of_discreteTopology continuous_of_discreteTopology continuous_id (fun _ _ ↦ rfl)
    (TauCeti.kummerMap F m hm a).toAdd (TauCeti.kummerMap F m hm b).toAdd
  simp only [TauCeti.ContCohomology.explicitCoeff2_id, AddMonoidHom.id_apply] at hnat
  rw [hnat, TauCeti.explicitCoeff1_kummerCoeffPow_kummerMap hm hd a,
    TauCeti.explicitCoeff1_kummerCoeffPow_kummerMap hm hd b]

/-- **Functoriality under field extensions**: along `τ : SeparableClosure F →ₐ[F]
SeparableClosure L` and `fP : P →+ Q` intertwining `μP` and `μQ`, `explicitMap2` maps
`(a, b)_{F, m}^{μP}` to `(algebraMap F L a, algebraMap F L b)_{L, m}^{μQ}`. -/
theorem explicitMap2_kummerCupSymb_baseChange {L : Type w} [Field L] [Algebra F L]
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L)
    (Q : Type*) [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup L) Q]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup L) Q]
    (μP : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
    (hμP : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μP (g • x) (g • y) = g • μP x y)
    (μQ : TauCeti.KummerCoeff L m →+ TauCeti.KummerCoeff L m →+ Q)
    (hμQ : ∀ (g : TauCeti.AbsoluteGaloisGroup L) (x y : TauCeti.KummerCoeff L m),
      μQ (g • x) (g • y) = g • μQ x y) (fP : P →+ Q)
    (hfP : ∀ (g : TauCeti.AbsoluteGaloisGroup L) (p : P),
      fP (TauCeti.absoluteGaloisGroupMap τ g • p) = g • fP p)
    (hpair : ∀ x y : TauCeti.KummerCoeff F m, fP (μP x y) =
      μQ (TauCeti.kummerCoeffBaseChange m τ x) (TauCeti.kummerCoeffBaseChange m τ y))
    (a b : Fˣ) :
    TauCeti.ContCohomology.explicitMap2 (TauCeti.AbsoluteGaloisGroup F) P
        (TauCeti.AbsoluteGaloisGroup L) Q (TauCeti.absoluteGaloisGroupMap τ) fP
        continuous_of_discreteTopology hfP (kummerCupSymb F m hm P μP hμP a b) =
      kummerCupSymb L m (by simpa using hm.map (algebraMap F L)) Q μQ hμQ
        (Units.map (algebraMap F L).toMonoidHom a) (Units.map (algebraMap F L).toMonoidHom b) := by
  rw [kummerCupSymb_eq_explicitCup11, kummerCupSymb_eq_explicitCup11,
    TauCeti.ContCohomology.explicitMap2_explicitCup11
      (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) P
      μP continuous_of_discreteTopology hμP
      (TauCeti.AbsoluteGaloisGroup L) (TauCeti.KummerCoeff L m) (TauCeti.KummerCoeff L m) Q
      μQ continuous_of_discreteTopology hμQ (TauCeti.absoluteGaloisGroupMap τ)
      (TauCeti.kummerCoeffBaseChange m τ) (TauCeti.kummerCoeffBaseChange m τ) fP
      continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
      (TauCeti.kummerCoeffBaseChange_smul m τ) (TauCeti.kummerCoeffBaseChange_smul m τ) hfP hpair,
    TauCeti.explicitMap1_kummerMap m τ hm a, TauCeti.explicitMap1_kummerMap m τ hm b]
  rfl

end PairingLinearityAndFunctoriality

/-! ### 5. Mod-2 Specialization, Quaternion Comparison, and Non-Vanishing over `ℝ` and `ℚ` -/

section MuTwoAndArithmetic

/-- Canonical `G_F`-equivariant multiplication pairing `μ₂ × μ₂ → μ₂` transported from `ZMod 2`
along `TauCeti.mu2EquivZMod2 F : KummerCoeff F 2 ≃+ ZMod 2`. -/
@[expose]
noncomputable def mu2MulPairing (F : Type u) [Field F] [Invertible (2 : F)] :
    TauCeti.KummerCoeff F 2 →+ TauCeti.KummerCoeff F 2 →+ TauCeti.KummerCoeff F 2 :=
  ((AddMonoidHom.mul.comp (TauCeti.mu2EquivZMod2 F).toAddMonoidHom).compl₂
    (TauCeti.mu2EquivZMod2 F).toAddMonoidHom).compr₂
    (TauCeti.mu2EquivZMod2 F).symm.toAddMonoidHom

@[simp] theorem mu2MulPairing_apply (F : Type u) [Field F] [Invertible (2 : F)]
    (x y : TauCeti.KummerCoeff F 2) :
    mu2MulPairing F x y =
      (TauCeti.mu2EquivZMod2 F).symm (TauCeti.mu2EquivZMod2 F x * TauCeti.mu2EquivZMod2 F y) := rfl

/-- `G_F`-equivariance of `mu2MulPairing F`, automatic because `G_F` acts trivially on `μ₂`. -/
theorem mu2MulPairing_smul (F : Type u) [Field F] [Invertible (2 : F)]
    (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F 2) :
    mu2MulPairing F (g • x) (g • y) = g • mu2MulPairing F x y := by
  simp only [TauCeti.mu2_smul_eq_self]

/-- On the nontrivial generator `mu2NegOne` (`-1 ∈ μ₂`), `mu2MulPairing F` returns `mu2NegOne`. -/
theorem mu2MulPairing_mu2NegOne_mu2NegOne (F : Type u) [Field F] [Invertible (2 : F)] :
    mu2MulPairing F TauCeti.mu2NegOne TauCeti.mu2NegOne = TauCeti.mu2NegOne := by
  rw [mu2MulPairing_apply, TauCeti.mu2EquivZMod2_apply_mu2NegOne, mul_one,
    ← TauCeti.mu2EquivZMod2_apply_mu2NegOne (K := F), AddEquiv.symm_apply_apply]

/-- Every element of `KummerCoeff F 2` is `2`-torsion (`2 • x = 0`). -/
theorem two_nsmul_kummerCoeff_two (F : Type u) [Field F] (x : TauCeti.KummerCoeff F 2) :
    2 • x = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [toMul_nsmul, toMul_zero, OneMemClass.coe_one]
  exact (mem_rootsOfUnity 2 _).mp x.toMul.2

section MuTwoComparisonBridge

attribute [local instance] TopRep.distribMulAction

local instance instKummerCupContinuousSMulTrivialF2 (F : Type u) [Field F] :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup F)
      (TauCeti.trivialF2 (TauCeti.AbsoluteGaloisGroup F)).V :=
  (TauCeti.isSmoothDiscrete_trivialF2 (TauCeti.AbsoluteGaloisGroup F)).continuousSMul

local instance instKummerCupLocallyCompactAbsoluteGaloisGroup (F : Type u) [Field F] :
    LocallyCompactSpace (TauCeti.AbsoluteGaloisGroup F) :=
  have _ : R1Space (TauCeti.AbsoluteGaloisGroup F) := @T2Space.r1Space _ _ krullTopology_t2
  have _ : WeaklyLocallyCompactSpace (TauCeti.AbsoluteGaloisGroup F) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

private theorem kummerCup_eqToIso_apply {X Y : TopModuleCat ℤ} (h : X = Y) (x : X) :
    (CategoryTheory.eqToIso h).toContinuousLinearEquiv.toAddEquiv x =
      (CategoryTheory.eqToHom h).hom x := by
  cases h
  rfl

private theorem kummerCup_kummerCoeffEquiv_mu2MulPairing (F : Type u) [Field F]
    [Invertible (2 : F)] (x y : TauCeti.KummerCoeff F 2) :
    TauCeti.kummerCoeffEquiv F (mu2MulPairing F x y) =
      TauCeti.trivialF2Pairing (TauCeti.AbsoluteGaloisGroup F)
        (TauCeti.kummerCoeffEquiv F x) (TauCeti.kummerCoeffEquiv F y) := by
  rw [mu2MulPairing_apply, TauCeti.kummerCoeffEquiv_apply, TauCeti.kummerCoeffEquiv_apply,
    TauCeti.kummerCoeffEquiv_apply, TauCeti.trivialF2Pairing_apply]
  simp only [AddEquiv.apply_symm_apply]

/-- Canonical additive isomorphism comparing explicit `H²(G_F, μ₂)` with `cohomF2 G_F 2`. -/
@[expose]
noncomputable def mu2H2EquivCohomF2 (F : Type u) [Field F] [Invertible (2 : F)] :
    TauCeti.ContCohomology.H2 (TauCeti.AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F 2) ≃+
      TauCeti.cohomF2 (TauCeti.AbsoluteGaloisGroup F) 2 :=
  (TauCeti.ContCohomology.explicitCoeff2Equiv (TauCeti.AbsoluteGaloisGroup F)
    (TauCeti.KummerCoeff F 2) (TauCeti.kummerCoeffEquiv F)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (TauCeti.kummerCoeffEquiv_equivariant F)).trans
    ((TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology
      (TauCeti.AbsoluteGaloisGroup F) (TauCeti.trivialF2 (TauCeti.AbsoluteGaloisGroup F)).V).trans
      ((CategoryTheory.eqToIso (congrArg (_root_.continuousCohomology 2)
        (TauCeti.ofDiscreteModule_trivialF2
          (TauCeti.AbsoluteGaloisGroup F)))).toContinuousLinearEquiv.toAddEquiv))

/-- **Comparison at `m = 2`**: `mu2H2EquivCohomF2 F` transports `(a, b)_{F, 2}^{mu2MulPairing F}`
to `(a) ∪ (b)` in `H²_cont(G_F, 𝔽₂)`. -/
theorem mu2H2EquivCohomF2_kummerCupSymb (F : Type u) [Field F] [Invertible (2 : F)]
    (hm : IsUnit ((2 : ℕ) : F)) (a b : Fˣ) :
    mu2H2EquivCohomF2 F (kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2)
        (mu2MulPairing F) (mu2MulPairing_smul F) a b) =
      (TauCeti.trivialF2TopPairing (TauCeti.AbsoluteGaloisGroup F)).cup 1 1
        (TauCeti.kummerClass a) (TauCeti.kummerClass b) := by
  let hm2 : IsUnit ((2 : ℕ) : F) := isUnit_of_invertible (2 : F)
  have hhm : hm = hm2 := Subsingleton.elim _ _
  let eHom : TauCeti.KummerCoeff F 2 →+[TauCeti.AbsoluteGaloisGroup F]
      (TauCeti.trivialF2 (TauCeti.AbsoluteGaloisGroup F)).V :=
    { (TauCeti.kummerCoeffEquiv F).toAddMonoidHom with
      map_smul' := TauCeti.kummerCoeffEquiv_equivariant F }
  have hstep1 := TauCeti.ContCohomology.explicitCoeff2_explicitCup11
    (TauCeti.AbsoluteGaloisGroup F)
    (TauCeti.KummerCoeff F 2) (TauCeti.KummerCoeff F 2) (TauCeti.KummerCoeff F 2)
    (TauCeti.trivialF2 (TauCeti.AbsoluteGaloisGroup F)).V
    (TauCeti.trivialF2 (TauCeti.AbsoluteGaloisGroup F)).V
    (TauCeti.trivialF2 (TauCeti.AbsoluteGaloisGroup F)).V
    (mu2MulPairing F) continuous_of_discreteTopology (mu2MulPairing_smul F)
    (TauCeti.trivialF2Pairing (TauCeti.AbsoluteGaloisGroup F)) continuous_of_discreteTopology
    (TauCeti.trivialF2Pairing_smul_smul (TauCeti.AbsoluteGaloisGroup F)) eHom eHom eHom
    continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
    (kummerCup_kummerCoeffEquiv_mu2MulPairing F)
    (TauCeti.kummerMap F 2 hm2 a).toAdd (TauCeti.kummerMap F 2 hm2 b).toAdd
  have hclass : ∀ c : Fˣ,
      (CategoryTheory.eqToHom (congrArg (_root_.continuousCohomology 1)
          (TauCeti.ofDiscreteModule_trivialF2 (TauCeti.AbsoluteGaloisGroup F)))).hom
        (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology
          (TauCeti.AbsoluteGaloisGroup F) (TauCeti.trivialF2 (TauCeti.AbsoluteGaloisGroup F)).V
          (TauCeti.ContCohomology.explicitCoeff1 (TauCeti.AbsoluteGaloisGroup F)
            (TauCeti.KummerCoeff F 2) eHom continuous_of_discreteTopology
            (TauCeti.kummerMap F 2 hm2 c).toAdd)) = TauCeti.kummerClass c := fun c ↦ by
    rw [← TauCeti.ContCohomology.explicitCoeff1Equiv_apply (TauCeti.AbsoluteGaloisGroup F)
      (TauCeti.KummerCoeff F 2) (TauCeti.kummerCoeffEquiv F)
      continuous_of_discreteTopology continuous_of_discreteTopology
      (TauCeti.kummerCoeffEquiv_equivariant F),
      ← TauCeti.kummerCohomMap_explicitH1 F ((TauCeti.kummerMap F 2 hm2 c).toAdd),
      ← TauCeti.explicitIso_kummerMap F 2 hm2 c]
    exact (TauCeti.kummerClass_def c).symm
  rw [hhm, mu2H2EquivCohomF2, AddEquiv.trans_apply, AddEquiv.trans_apply,
    kummerCup_eqToIso_apply, TauCeti.ContCohomology.explicitCoeff2Equiv_apply,
    kummerCupSymb_eq_explicitCup11, hstep1,
    ← TauCeti.trivialF2TopPairing_cup_one_one_explicitH1 (TauCeti.AbsoluteGaloisGroup F),
    hclass a, hclass b]

end MuTwoComparisonBridge

section MuTwoCriteria

variable (F : Type u) [Field F] [Invertible (2 : F)] (hm : IsUnit ((2 : ℕ) : F))

/-- Comparison with `TauCeti.kummerCup` on square classes `[a], [b] ∈ Fˣ ⧸ (Fˣ)²`. -/
theorem mu2H2EquivCohomF2_kummerCupSymb_eq_kummerCup (a b : Fˣ) :
    mu2H2EquivCohomF2 F (kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2)
        (mu2MulPairing F) (mu2MulPairing_smul F) a b) =
      TauCeti.kummerCup F (TauCeti.squareClass a) (TauCeti.squareClass b) := by
  rw [mu2H2EquivCohomF2_kummerCupSymb, TauCeti.kummerCup_squareClass_squareClass]

/-- At `m = 2`, `(a, b)_{F, 2}^{mu2MulPairing F} = 0` iff `(a) ∪ (b) = 0` in `H²_cont(G_F, 𝔽₂)`. -/
theorem kummerCupSymb_two_eq_zero_iff_cup_kummerClass_eq_zero (a b : Fˣ) :
    kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2)
        (mu2MulPairing F) (mu2MulPairing_smul F) a b = 0 ↔
      (TauCeti.trivialF2TopPairing (TauCeti.AbsoluteGaloisGroup F)).cup 1 1
        (TauCeti.kummerClass a) (TauCeti.kummerClass b) = 0 := by
  rw [← (mu2H2EquivCohomF2 F).map_eq_zero_iff, mu2H2EquivCohomF2_kummerCupSymb]

/-- **Quaternion Brauer criterion (`m = 2`)**: `(a, b)_{F, 2} = 0` iff `[(a, b)] = 1` in `Br(F)`. -/
theorem kummerCupSymb_two_eq_zero_iff_quaternionClass_eq_one (a b : Fˣ) :
    kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2)
        (mu2MulPairing F) (mu2MulPairing_smul F) a b = 0 ↔
      TauCeti.BrauerGroup.quaternionClass a b = 1 :=
  (kummerCupSymb_two_eq_zero_iff_cup_kummerClass_eq_zero F hm a b).trans
    (TauCeti.cup_kummerClass_eq_zero_iff_quaternionClass_eq_one a b)

/-- Two mod-`2` Kummer cup-product symbols agree iff their quaternion classes agree in `Br(F)`. -/
theorem kummerCupSymb_two_eq_iff_quaternionClass_eq (a b c d : Fˣ) :
    kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2) (mu2MulPairing F) (mu2MulPairing_smul F) a b =
        kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2)
          (mu2MulPairing F) (mu2MulPairing_smul F) c d ↔
      TauCeti.BrauerGroup.quaternionClass a b = TauCeti.BrauerGroup.quaternionClass c d := by
  rw [← (mu2H2EquivCohomF2 F).injective.eq_iff,
    mu2H2EquivCohomF2_kummerCupSymb, mu2H2EquivCohomF2_kummerCupSymb]
  exact TauCeti.cup_kummerClass_eq_cup_kummerClass_iff_quaternionClass_eq a b c d

/-- **Cup-norm criterion at `m = 2`**: `(a, b)_{F, 2} = 0` iff `b = x^2 - a * y^2` in `F`. -/
theorem kummerCupSymb_two_eq_zero_iff_exists_sq_sub_mul_sq (a b : Fˣ) :
    kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2)
        (mu2MulPairing F) (mu2MulPairing_smul F) a b = 0 ↔
      ∃ x y : F, (b : F) = x ^ 2 - (a : F) * y ^ 2 :=
  (kummerCupSymb_two_eq_zero_iff_cup_kummerClass_eq_zero F hm a b).trans
    (TauCeti.cup_kummerClass_eq_zero_iff a b)

/-- Symmetry of the mod-`2` Kummer cup-product symbol: `(b, a)_{F, 2} = (a, b)_{F, 2}`. -/
theorem kummerCupSymb_two_swap (a b : Fˣ) :
    kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2) (mu2MulPairing F) (mu2MulPairing_smul F) b a =
      kummerCupSymb F 2 hm (TauCeti.KummerCoeff F 2)
        (mu2MulPairing F) (mu2MulPairing_smul F) a b :=
  kummerCupSymb_swap_eq_self_of_two_nsmul_eq_zero F 2 hm (TauCeti.KummerCoeff F 2)
    (mu2MulPairing F) (mu2MulPairing_smul F) (two_nsmul_kummerCoeff_two F) a b

end MuTwoCriteria

/-- **Real mod-`2` vanishing characterization**: `(a, b)_{ℝ, 2} = 0` iff `0 < a ∨ 0 < b`. -/
theorem kummerCupSymb_real_two_eq_zero_iff (hm : IsUnit ((2 : ℕ) : ℝ)) (a b : ℝˣ) :
    kummerCupSymb ℝ 2 hm (TauCeti.KummerCoeff ℝ 2)
        (mu2MulPairing ℝ) (mu2MulPairing_smul ℝ) a b = 0 ↔ 0 < (a : ℝ) ∨ 0 < (b : ℝ) :=
  (kummerCupSymb_two_eq_zero_iff_cup_kummerClass_eq_zero ℝ hm a b).trans
    (TauCeti.cup_kummerClass_eq_zero_iff_real a b)

/-- **Unconditional non-vanishing of `(-1, -1)_{ℝ, 2}`** in `H²(G_ℝ, μ₂)`. -/
theorem kummerCupSymb_real_two_neg_one_neg_one_ne_zero (hm : IsUnit ((2 : ℕ) : ℝ)) :
    kummerCupSymb ℝ 2 hm (TauCeti.KummerCoeff ℝ 2)
      (mu2MulPairing ℝ) (mu2MulPairing_smul ℝ) (-1) (-1) ≠ 0 := by
  rw [Ne, kummerCupSymb_two_eq_zero_iff_cup_kummerClass_eq_zero ℝ hm]
  exact TauCeti.cup_kummerClass_neg_one_neg_one_ne_zero_real

/-- Over `ℚ`, any two negative rational units `a, b ∈ ℚˣ` satisfy `(a, b)_{ℚ, 2} ≠ 0`. -/
theorem kummerCupSymb_rat_two_ne_zero_of_neg_of_neg (hm : IsUnit ((2 : ℕ) : ℚ)) {a b : ℚˣ}
    (ha : (a : ℚ) < 0) (hb : (b : ℚ) < 0) :
    kummerCupSymb ℚ 2 hm (TauCeti.KummerCoeff ℚ 2)
      (mu2MulPairing ℚ) (mu2MulPairing_smul ℚ) a b ≠ 0 := by
  rw [Ne, kummerCupSymb_two_eq_zero_iff_exists_sq_sub_mul_sq ℚ hm]
  rintro ⟨x, y, hxy⟩
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy2 : 0 ≤ -(a : ℚ) * y ^ 2 := mul_nonneg (neg_nonneg.mpr ha.le) (sq_nonneg y)
  linarith

/-- **Unconditional non-vanishing of `(-1, -1)_{ℚ, 2}`** in `H²(G_ℚ, μ₂)`. -/
theorem kummerCupSymb_rat_two_neg_one_neg_one_ne_zero (hm : IsUnit ((2 : ℕ) : ℚ)) :
    kummerCupSymb ℚ 2 hm (TauCeti.KummerCoeff ℚ 2)
      (mu2MulPairing ℚ) (mu2MulPairing_smul ℚ) (-1) (-1) ≠ 0 :=
  kummerCupSymb_rat_two_ne_zero_of_neg_of_neg hm (by norm_num) (by norm_num)

section RatGeneralEvaluations

variable (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ) P]
  [ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℚ) P]

/-- **Explicit vanishing witness `(2, -1)_{ℚ, 2} = 0`** since `2 + (-1) = 1` in `ℚ`. -/
theorem kummerCupSymb_rat_two_two_neg_one_eq_zero (hm : IsUnit ((2 : ℕ) : ℚ))
    (μ : TauCeti.KummerCoeff ℚ 2 →+ TauCeti.KummerCoeff ℚ 2 →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup ℚ) (x y : TauCeti.KummerCoeff ℚ 2),
      μ (g • x) (g • y) = g • μ x y) :
    kummerCupSymb ℚ 2 hm P μ hμ (Units.mk0 (2 : ℚ) (by norm_num)) (-1) = 0 :=
  kummerCupSymb_eq_zero_of_add_eq_one ℚ 2 hm P μ hμ (by norm_num)

/-- **Explicit odd-exponent diagonal vanishing `(a, a)_{ℚ, 3} = 0`** since `3` is odd. -/
theorem kummerCupSymb_rat_three_self_eq_zero (hm : IsUnit ((3 : ℕ) : ℚ))
    (μ : TauCeti.KummerCoeff ℚ 3 →+ TauCeti.KummerCoeff ℚ 3 →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup ℚ) (x y : TauCeti.KummerCoeff ℚ 3),
      μ (g • x) (g • y) = g • μ x y) (a : ℚˣ) :
    kummerCupSymb ℚ 3 hm P μ hμ a a = 0 :=
  kummerCupSymb_self_eq_zero_of_odd ℚ 3 hm P μ hμ (by decide) a

end RatGeneralEvaluations

end MuTwoAndArithmetic

/-! ### 6. Sharpness Counterexamples: Separably Closed Fields vs `ℝ`/`ℚ` and Odd `m` vs `m = 2` -/

section Sharpness

/-- Over a separably closed field `F`, every `a ∈ Fˣ` is an `m`-th power when `IsUnit (m : F)`. -/
theorem kummerCup_exists_pow_eq_of_isSepClosed (F : Type u) [Field F] [IsSepClosed F] {m : ℕ}
    (hm : IsUnit (m : F)) (a : Fˣ) : ∃ u : Fˣ, u ^ m = a := by
  have hm0 : (m : F) ≠ 0 := hm.ne_zero
  have hm_nat : m ≠ 0 := fun h ↦ hm0 (by rw [h, Nat.cast_zero])
  have _ : NeZero (m : F) := ⟨hm0⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (a : F) m
  have hz0 : z ≠ 0 := fun h0 ↦ a.ne_zero (by rw [← hz, h0, zero_pow hm_nat])
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

/-- Over any separably closed field `F` with `IsUnit (m : F)`, `TauCeti.kummerMap F m hm` is `1`. -/
theorem kummerMap_eq_one_of_isSepClosed (F : Type u) [Field F] [IsSepClosed F] (m : ℕ)
    (hm : IsUnit (m : F)) (a : Fˣ) : TauCeti.kummerMap F m hm a = 1 :=
  (TauCeti.kummerMap_eq_one_iff hm a).mpr (kummerCup_exists_pow_eq_of_isSepClosed F hm a)

/-- **Triviality over separably closed fields**: `(a, b)_{F, m}^μ = 0` identically on `Fˣ × Fˣ`. -/
@[simp] theorem kummerCupSymb_eq_zero_of_isSepClosed (F : Type u) [Field F] [IsSepClosed F] (m : ℕ)
    (hm : IsUnit (m : F)) (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) P]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) P]
    (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y) (a b : Fˣ) :
    kummerCupSymb F m hm P μ hμ a b = 0 :=
  kummerCupSymb_eq_zero_of_exists_pow_left F m hm P μ hμ
    (kummerCup_exists_pow_eq_of_isSepClosed F hm a) b

/-- **Identical vanishing over `ℂ`**: `(a, b)_{ℂ, m}^μ = 0` for all `a, b ∈ ℂˣ`. -/
theorem kummerCupSymb_complex_eq_zero (m : ℕ) (hm : IsUnit (m : ℂ))
    (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup ℂ) P]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℂ) P]
    (μ : TauCeti.KummerCoeff ℂ m →+ TauCeti.KummerCoeff ℂ m →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup ℂ) (x y : TauCeti.KummerCoeff ℂ m),
      μ (g • x) (g • y) = g • μ x y) (a b : ℂˣ) :
    kummerCupSymb ℂ m hm P μ hμ a b = 0 :=
  kummerCupSymb_eq_zero_of_isSepClosed ℂ m hm P μ hμ a b

/-- **Sharpness counterexample 1 (Base-field sensitivity)**: at `m = 2`, the symbol vanishes
identically on `ℂˣ × ℂˣ`, whereas `(-1, -1)` is nonzero over both `ℝ` and `ℚ`. -/
theorem kummerCupSymb_sharpness_complex_vs_real_and_rat
    (hmC : IsUnit ((2 : ℕ) : ℂ)) (hmR : IsUnit ((2 : ℕ) : ℝ)) (hmQ : IsUnit ((2 : ℕ) : ℚ)) :
    (∀ a b : ℂˣ, kummerCupSymb ℂ 2 hmC (TauCeti.KummerCoeff ℂ 2)
      (mu2MulPairing ℂ) (mu2MulPairing_smul ℂ) a b = 0) ∧
      kummerCupSymb ℝ 2 hmR (TauCeti.KummerCoeff ℝ 2)
        (mu2MulPairing ℝ) (mu2MulPairing_smul ℝ) (-1) (-1) ≠ 0 ∧
      kummerCupSymb ℚ 2 hmQ (TauCeti.KummerCoeff ℚ 2)
        (mu2MulPairing ℚ) (mu2MulPairing_smul ℚ) (-1) (-1) ≠ 0 :=
  ⟨fun a b ↦ kummerCupSymb_complex_eq_zero 2 hmC (TauCeti.KummerCoeff ℂ 2)
      (mu2MulPairing ℂ) (mu2MulPairing_smul ℂ) a b,
    kummerCupSymb_real_two_neg_one_neg_one_ne_zero hmR,
    kummerCupSymb_rat_two_neg_one_neg_one_ne_zero hmQ⟩

/-- Over `ℚ` at exponent `m = 3`, the Kummer class of `-1` is trivial (`(-1)^3 = -1`). -/
theorem kummerMap_rat_three_neg_one_eq_one (hm : IsUnit ((3 : ℕ) : ℚ)) :
    TauCeti.kummerMap ℚ 3 hm (-1) = 1 :=
  kummerMap_neg_one_eq_one_of_odd ℚ 3 hm (by decide)

/-- **Sharpness counterexample 2 (Odd-exponent vs `m = 2` diagonal contrast)**: over `ℚ`,
`(a, a)_{ℚ, 3}^μ = 0` identically, whereas `(-1, -1)_{ℚ, 2} ≠ 0`. -/
theorem kummerCupSymb_sharpness_odd_vs_two_diagonal
    (hm3 : IsUnit ((3 : ℕ) : ℚ)) (hm2 : IsUnit ((2 : ℕ) : ℚ))
    (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ) P]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℚ) P]
    (μ : TauCeti.KummerCoeff ℚ 3 →+ TauCeti.KummerCoeff ℚ 3 →+ P)
    (hμ : ∀ (g : TauCeti.AbsoluteGaloisGroup ℚ) (x y : TauCeti.KummerCoeff ℚ 3),
      μ (g • x) (g • y) = g • μ x y) :
    (∀ a : ℚˣ, kummerCupSymb ℚ 3 hm3 P μ hμ a a = 0) ∧
      kummerCupSymb ℚ 2 hm2 (TauCeti.KummerCoeff ℚ 2)
        (mu2MulPairing ℚ) (mu2MulPairing_smul ℚ) (-1) (-1) ≠ 0 :=
  ⟨kummerCupSymb_rat_three_self_eq_zero P hm3 μ hμ,
    kummerCupSymb_rat_two_neg_one_neg_one_ne_zero hm2⟩

end Sharpness

end PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol
