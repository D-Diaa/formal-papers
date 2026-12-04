module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Prod

import Mathlib.Tactic.Abel

/-!
# Closed Tropical Modification Prism Chain Complexes: Definitions and Homotopy

This module defines the closed tropical modification prism chain modules
$\mathrm{CTM}(C^\Sigma, K, D, \theta)$ over an arbitrary ring $R$, together with the twisted
prism boundary condition $\theta_q \circ d_{q+1}^\Sigma + d_q^K \circ \theta_{q+1} = 0$, the
degree-$0$ and positive-degree prism differentials $d_q^{\mathrm{CTM}}$, the proper pushforward
$\pi_q$, the prism section $\sigma_q$, and the prism chain homotopy $h_q$, and proves the
square-zero characterization and explicit chain-homotopy identities.

## Main declarations

* `ChainComplex.ClosedTropModModule`: degree-$q$ chain module of the closed tropical modification
  prism complex, with `AddCommGroup` and `Module R` instances.
* `ChainComplex.IsTwistedPrismMap`: twisted prism boundary condition
  $\theta_q \circ d_{q+1}^\Sigma + d_q^K \circ \theta_{q+1} = 0$ across all degrees $q \in
  \mathbb{N}$.
* `ChainComplex.closedTropModDiffZero`, `ChainComplex.closedTropModDiffSucc`,
  `ChainComplex.closedTropModDiff`: degree-$0$, positive-degree, and graded $R$-linear prism
  differentials $d_q^{\mathrm{CTM}}$.
* `ChainComplex.closedTropModProjLinear`, `ChainComplex.closedTropModSectionLinear`,
  `ChainComplex.closedTropModHomotopyLinear`: proper pushforward $\pi_q$, prism section
  $\sigma_q$, and prism chain homotopy $h_q$.
* `ChainComplex.closedTropModDiff_comp_eq_zero_iff`,
  `ChainComplex.forall_closedTropModDiff_comp_eq_zero_iff`: equivalence between
  $d_q^{\mathrm{CTM}} \circ d_{q+1}^{\mathrm{CTM}} = 0$ and the twisted prism boundary condition.
* `ChainComplex.closedTropModProjLinear_comp_diff`,
  `ChainComplex.closedTropModDiff_comp_sectionLinear`,
  `ChainComplex.closedTropModProjLinear_comp_sectionLinear`,
  `ChainComplex.closedTropModDiff_zero_comp_homotopyLinear_zero`,
  `ChainComplex.closedTropModDiff_succ_comp_homotopyLinear_succ`: chain-map, retraction, and
  explicit prism chain-homotopy identities.
-/

@[expose] public section

universe v u

namespace ChainComplex

section PrismCarrier

/-- Degree-$q$ chain module of the closed tropical modification prism complex:
$C_0^{\mathrm{CTM}} = (C_0^\Sigma \times K_0) \times D_0$ and
$C_{q+1}^{\mathrm{CTM}} = (C_{q+1}^\Sigma \times K_{q+1}) \times ((K_q \times D_q) \times
D_{q+1})$. -/
def ClosedTropModModule (CB K D : ℕ → Type v) : ℕ → Type v
  | 0 => (CB 0 × K 0) × D 0
  | q + 1 => (CB (q + 1) × K (q + 1)) × ((K q × D q) × D (q + 1))

/-- Degree-$0$ carrier identity for `ChainComplex.ClosedTropModModule`. -/
lemma ClosedTropModModule_zero (CB K D : ℕ → Type v) :
    ClosedTropModModule CB K D 0 = ((CB 0 × K 0) × D 0) := rfl

/-- Positive-degree carrier identity for `ChainComplex.ClosedTropModModule`. -/
lemma ClosedTropModModule_succ (CB K D : ℕ → Type v) (q : ℕ) :
    ClosedTropModModule CB K D (q + 1) =
      ((CB (q + 1) × K (q + 1)) × ((K q × D q) × D (q + 1))) := rfl

end PrismCarrier

section ExplicitModulePrismComplex

variable {R : Type u} [Ring R]
variable {CB K D : ℕ → Type v}
variable [∀ q, AddCommGroup (CB q)] [∀ q, Module R (CB q)]
variable [∀ q, AddCommGroup (K q)] [∀ q, Module R (K q)]
variable [∀ q, AddCommGroup (D q)] [∀ q, Module R (D q)]

/-- Additive commutative group structure on each degree of `ClosedTropModModule`. -/
instance instAddCommGroupClosedTropModModule (q : ℕ) :
    AddCommGroup (ClosedTropModModule CB K D q) where
  add := match q with
    | 0 => ((· + ·) : ((CB 0 × K 0) × D 0) → _ → _)
    | r + 1 => ((· + ·) : ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) → _ → _)
  zero := match q with
    | 0 => (0 : (CB 0 × K 0) × D 0)
    | r + 1 => (0 : (CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1)))
  neg := match q with
    | 0 => ((- ·) : ((CB 0 × K 0) × D 0) → _)
    | r + 1 => ((- ·) : ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) → _)
  sub := match q with
    | 0 => ((· - ·) : ((CB 0 × K 0) × D 0) → _ → _)
    | r + 1 => ((· - ·) : ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) → _ → _)
  nsmul n := match q with
    | 0 => ((n • ·) : ((CB 0 × K 0) × D 0) → _)
    | r + 1 => ((n • ·) : ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) → _)
  zsmul n := match q with
    | 0 => ((n • ·) : ((CB 0 × K 0) × D 0) → _)
    | r + 1 => ((n • ·) : ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) → _)
  add_assoc := match q with
    | 0 => @add_assoc ((CB 0 × K 0) × D 0) _
    | r + 1 => @add_assoc ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _
  zero_add := match q with
    | 0 => @zero_add ((CB 0 × K 0) × D 0) _
    | r + 1 => @zero_add ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _
  add_zero := match q with
    | 0 => @add_zero ((CB 0 × K 0) × D 0) _
    | r + 1 => @add_zero ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _
  nsmul_zero := match q with
    | 0 => @zero_nsmul ((CB 0 × K 0) × D 0) _
    | r + 1 => @zero_nsmul ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _
  nsmul_succ n := match q with
    | 0 => fun x : (CB 0 × K 0) × D 0 ↦ succ_nsmul x n
    | r + 1 => fun x : (CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1)) ↦ succ_nsmul x n
  sub_eq_add_neg := match q with
    | 0 => @sub_eq_add_neg ((CB 0 × K 0) × D 0) _
    | r + 1 => @sub_eq_add_neg ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _
  zsmul_zero' := match q with
    | 0 => @zero_zsmul ((CB 0 × K 0) × D 0) _
    | r + 1 => @zero_zsmul ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _
  zsmul_succ' n := match q with
    | 0 => @SubNegMonoid.zsmul_succ' ((CB 0 × K 0) × D 0) _ n
    | r + 1 => @SubNegMonoid.zsmul_succ' ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _ n
  zsmul_neg' n := match q with
    | 0 => @SubNegMonoid.zsmul_neg' ((CB 0 × K 0) × D 0) _ n
    | r + 1 => @SubNegMonoid.zsmul_neg' ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _ n
  neg_add_cancel := match q with
    | 0 => @neg_add_cancel ((CB 0 × K 0) × D 0) _
    | r + 1 => @neg_add_cancel ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _
  add_comm := match q with
    | 0 => @add_comm ((CB 0 × K 0) × D 0) _
    | r + 1 => @add_comm ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _

/-- Left $R$-module structure on each degree of `ClosedTropModModule`. -/
instance instModuleClosedTropModModule (q : ℕ) :
    Module R (ClosedTropModModule CB K D q) where
  smul c := match q with
    | 0 => ((c • ·) : ((CB 0 × K 0) × D 0) → _)
    | r + 1 => ((c • ·) : ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) → _)
  one_smul := match q with
    | 0 => @one_smul R ((CB 0 × K 0) × D 0) _ _
    | r + 1 => @one_smul R ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _ _
  mul_smul := match q with
    | 0 => @mul_smul R ((CB 0 × K 0) × D 0) _ _
    | r + 1 => @mul_smul R ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _ _
  smul_zero a := match q with
    | 0 => @smul_zero R ((CB 0 × K 0) × D 0) _ _ a
    | r + 1 => @smul_zero R ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _ _ a
  smul_add a := match q with
    | 0 => @smul_add R ((CB 0 × K 0) × D 0) _ _ a
    | r + 1 => @smul_add R ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _ _ a
  add_smul := match q with
    | 0 => @add_smul R ((CB 0 × K 0) × D 0) _ _ _
    | r + 1 => @add_smul R ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _ _ _
  zero_smul := match q with
    | 0 => @zero_smul R ((CB 0 × K 0) × D 0) _ _ _
    | r + 1 => @zero_smul R ((CB (r + 1) × K (r + 1)) × ((K r × D r) × D (r + 1))) _ _ _

/-- The twisted prism boundary condition $\theta_q \circ d_{q+1}^\Sigma + d_q^K \circ \theta_{q+1}
= 0$ for all $q \in \mathbb{N}$ on a family of $R$-linear twisting maps
$\theta_q : C_{q+1}^\Sigma \to_R K_q$. -/
def IsTwistedPrismMap (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (θ : ∀ q, CB (q + 1) →ₗ[R] K q) : Prop :=
  ∀ q : ℕ, (θ q).comp (dB (q + 1)) + (dK q).comp (θ (q + 1)) = 0

/-- Explicit defining formula for `ChainComplex.IsTwistedPrismMap`. -/
lemma isTwistedPrismMap_def (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (θ : ∀ q, CB (q + 1) →ₗ[R] K q) :
    IsTwistedPrismMap dB dK θ =
      (∀ q : ℕ, (θ q).comp (dB (q + 1)) + (dK q).comp (θ (q + 1)) = 0) := rfl

/-- Explicit characterization of `ChainComplex.IsTwistedPrismMap`. -/
@[simp, grind =]
lemma isTwistedPrismMap_iff {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    {θ : ∀ q, CB (q + 1) →ₗ[R] K q} :
    IsTwistedPrismMap dB dK θ ↔
      ∀ q : ℕ, (θ q).comp (dB (q + 1)) + (dK q).comp (θ (q + 1)) = 0 := Iff.rfl

/-- The zero family of twisting maps satisfies `IsTwistedPrismMap` for any differentials. -/
lemma isTwistedPrismMap_zero (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q) :
    IsTwistedPrismMap dB dK (fun _ ↦ 0) := fun _ ↦ by simp

/-- Pointwise form $\theta_q(d_{q+1}^\Sigma(b)) + d_q^K(\theta_{q+1}(b)) = 0$ of
`IsTwistedPrismMap`. -/
lemma IsTwistedPrismMap.apply_add_apply_eq_zero {dB : ∀ q, CB (q + 1) →ₗ[R] CB q}
    {dK : ∀ q, K (q + 1) →ₗ[R] K q} {θ : ∀ q, CB (q + 1) →ₗ[R] K q}
    (hθ : IsTwistedPrismMap dB dK θ) (q : ℕ) (b : CB (q + 2)) :
    θ q (dB (q + 1) b) + dK q (θ (q + 1) b) = 0 := by
  simpa using LinearMap.congr_fun (hθ q) b

/-- Equivalent negated-commutation form $d_q^K(\theta_{q+1}(b)) = -\theta_q(d_{q+1}^\Sigma(b))$ of
`IsTwistedPrismMap`. -/
lemma IsTwistedPrismMap.dK_theta_eq_neg {dB : ∀ q, CB (q + 1) →ₗ[R] CB q}
    {dK : ∀ q, K (q + 1) →ₗ[R] K q} {θ : ∀ q, CB (q + 1) →ₗ[R] K q}
    (hθ : IsTwistedPrismMap dB dK θ) (q : ℕ) (b : CB (q + 2)) :
    dK q (θ (q + 1) b) = -θ q (dB (q + 1) b) :=
  eq_neg_of_add_eq_zero_right (hθ.apply_add_apply_eq_zero q b)

/-- Degree-$0$ $R$-linear prism differential $d_0^{\mathrm{CTM}} : C_1^{\mathrm{CTM}} \to_R
C_0^{\mathrm{CTM}}$ sending $((b_1, k_1), ((p_0^K, p_0^D), s_1))$ to
$((d_0^\Sigma(b_1), \theta_0(b_1) + d_0^K(k_1) + p_0^K), d_0^D(s_1) + p_0^D)$. -/
def closedTropModDiffZero (dB₀ : CB 1 →ₗ[R] CB 0) (dK₀ : K 1 →ₗ[R] K 0)
    (dD₀ : D 1 →ₗ[R] D 0) (θ₀ : CB 1 →ₗ[R] K 0) :
    ClosedTropModModule CB K D 1 →ₗ[R] ClosedTropModModule CB K D 0 where
  toFun x :=
    ((dB₀ x.1.1, θ₀ x.1.1 + dK₀ x.1.2 + x.2.1.1), dD₀ x.2.2 + x.2.1.2)
  map_add' x y := Prod.ext
    (Prod.ext (map_add dB₀ x.1.1 y.1.1) (by
      change θ₀ (x.1.1 + y.1.1) + dK₀ (x.1.2 + y.1.2) + (x.2.1.1 + y.2.1.1) =
        (θ₀ x.1.1 + dK₀ x.1.2 + x.2.1.1) + (θ₀ y.1.1 + dK₀ y.1.2 + y.2.1.1)
      simp only [map_add]; abel_nf))
    (by
      change dD₀ (x.2.2 + y.2.2) + (x.2.1.2 + y.2.1.2) =
        (dD₀ x.2.2 + x.2.1.2) + (dD₀ y.2.2 + y.2.1.2)
      simp only [map_add]; abel_nf)
  map_smul' r x := Prod.ext
    (Prod.ext (map_smul dB₀ r x.1.1) (by
      change θ₀ (r • x.1.1) + dK₀ (r • x.1.2) + r • x.2.1.1 =
        r • (θ₀ x.1.1 + dK₀ x.1.2 + x.2.1.1)
      simp [smul_add]))
    (by
      change dD₀ (r • x.2.2) + r • x.2.1.2 = r • (dD₀ x.2.2 + x.2.1.2)
      simp [smul_add])

/-- Explicit defining formula for `ChainComplex.closedTropModDiffZero`. -/
lemma closedTropModDiffZero_def (dB₀ : CB 1 →ₗ[R] CB 0) (dK₀ : K 1 →ₗ[R] K 0)
    (dD₀ : D 1 →ₗ[R] D 0) (θ₀ : CB 1 →ₗ[R] K 0) (x : ClosedTropModModule CB K D 1) :
    closedTropModDiffZero dB₀ dK₀ dD₀ θ₀ x =
      ((dB₀ x.1.1, θ₀ x.1.1 + dK₀ x.1.2 + x.2.1.1), dD₀ x.2.2 + x.2.1.2) := rfl

/-- Componentwise evaluation of `ChainComplex.closedTropModDiffZero`. -/
@[simp, grind =] lemma closedTropModDiffZero_apply (dB₀ : CB 1 →ₗ[R] CB 0) (dK₀ : K 1 →ₗ[R] K 0)
    (dD₀ : D 1 →ₗ[R] D 0) (θ₀ : CB 1 →ₗ[R] K 0)
    (b₁ : CB 1) (k₁ : K 1) (pK₀ : K 0) (pD₀ : D 0) (s₁ : D 1) :
    closedTropModDiffZero dB₀ dK₀ dD₀ θ₀ ((b₁, k₁), ((pK₀, pD₀), s₁)) =
      ((dB₀ b₁, θ₀ b₁ + dK₀ k₁ + pK₀), dD₀ s₁ + pD₀) := rfl

/-- Positive-degree $R$-linear prism differential
$d_{r+1}^{\mathrm{CTM}} : C_{r+2}^{\mathrm{CTM}} \to_R C_{r+1}^{\mathrm{CTM}}$ sending
$((b, k), ((p^K, p^D), s))$ to
$((d_{r+1}^\Sigma(b), \theta_{r+1}(b) + d_{r+1}^K(k) + p^K),
((-d_r^K(p^K), -d_r^D(p^D)), d_{r+1}^D(s) + p^D))$. -/
def closedTropModDiffSucc (r : ℕ) (dB₁ : CB (r + 2) →ₗ[R] CB (r + 1))
    (dK₀ : K (r + 1) →ₗ[R] K r) (dK₁ : K (r + 2) →ₗ[R] K (r + 1))
    (dD₀ : D (r + 1) →ₗ[R] D r) (dD₁ : D (r + 2) →ₗ[R] D (r + 1))
    (θ₁ : CB (r + 2) →ₗ[R] K (r + 1)) :
    ClosedTropModModule CB K D (r + 2) →ₗ[R] ClosedTropModModule CB K D (r + 1) where
  toFun x :=
    ((dB₁ x.1.1, θ₁ x.1.1 + dK₁ x.1.2 + x.2.1.1),
      ((-dK₀ x.2.1.1, -dD₀ x.2.1.2), dD₁ x.2.2 + x.2.1.2))
  map_add' x y := Prod.ext
    (Prod.ext (map_add dB₁ x.1.1 y.1.1) (by
      change θ₁ (x.1.1 + y.1.1) + dK₁ (x.1.2 + y.1.2) + (x.2.1.1 + y.2.1.1) =
        (θ₁ x.1.1 + dK₁ x.1.2 + x.2.1.1) + (θ₁ y.1.1 + dK₁ y.1.2 + y.2.1.1)
      simp only [map_add]; abel_nf))
    (Prod.ext
      (Prod.ext
        (by change -dK₀ (x.2.1.1 + y.2.1.1) = -dK₀ x.2.1.1 + -dK₀ y.2.1.1; simp [add_comm])
        (by change -dD₀ (x.2.1.2 + y.2.1.2) = -dD₀ x.2.1.2 + -dD₀ y.2.1.2; simp [add_comm]))
      (by
        change dD₁ (x.2.2 + y.2.2) + (x.2.1.2 + y.2.1.2) =
          (dD₁ x.2.2 + x.2.1.2) + (dD₁ y.2.2 + y.2.1.2)
        simp only [map_add]; abel_nf))
  map_smul' c x := Prod.ext
    (Prod.ext (map_smul dB₁ c x.1.1) (by
      change θ₁ (c • x.1.1) + dK₁ (c • x.1.2) + c • x.2.1.1 =
        c • (θ₁ x.1.1 + dK₁ x.1.2 + x.2.1.1)
      simp [smul_add]))
    (Prod.ext
      (Prod.ext
        (by change -dK₀ (c • x.2.1.1) = c • -dK₀ x.2.1.1; simp)
        (by change -dD₀ (c • x.2.1.2) = c • -dD₀ x.2.1.2; simp))
      (by
        change dD₁ (c • x.2.2) + c • x.2.1.2 = c • (dD₁ x.2.2 + x.2.1.2)
        simp [smul_add]))

/-- Explicit defining formula for `ChainComplex.closedTropModDiffSucc`. -/
lemma closedTropModDiffSucc_def (r : ℕ) (dB₁ : CB (r + 2) →ₗ[R] CB (r + 1))
    (dK₀ : K (r + 1) →ₗ[R] K r) (dK₁ : K (r + 2) →ₗ[R] K (r + 1))
    (dD₀ : D (r + 1) →ₗ[R] D r) (dD₁ : D (r + 2) →ₗ[R] D (r + 1))
    (θ₁ : CB (r + 2) →ₗ[R] K (r + 1)) (x : ClosedTropModModule CB K D (r + 2)) :
    closedTropModDiffSucc r dB₁ dK₀ dK₁ dD₀ dD₁ θ₁ x =
      ((dB₁ x.1.1, θ₁ x.1.1 + dK₁ x.1.2 + x.2.1.1),
        ((-dK₀ x.2.1.1, -dD₀ x.2.1.2), dD₁ x.2.2 + x.2.1.2)) := rfl

/-- Componentwise evaluation of `ChainComplex.closedTropModDiffSucc`. -/
@[simp, grind =] lemma closedTropModDiffSucc_apply (r : ℕ) (dB₁ : CB (r + 2) →ₗ[R] CB (r + 1))
    (dK₀ : K (r + 1) →ₗ[R] K r) (dK₁ : K (r + 2) →ₗ[R] K (r + 1))
    (dD₀ : D (r + 1) →ₗ[R] D r) (dD₁ : D (r + 2) →ₗ[R] D (r + 1))
    (θ₁ : CB (r + 2) →ₗ[R] K (r + 1))
    (b : CB (r + 2)) (k : K (r + 2)) (pK : K (r + 1)) (pD : D (r + 1)) (s : D (r + 2)) :
    closedTropModDiffSucc r dB₁ dK₀ dK₁ dD₀ dD₁ θ₁ ((b, k), ((pK, pD), s)) =
      ((dB₁ b, θ₁ b + dK₁ k + pK), ((-dK₀ pK, -dD₀ pD), dD₁ s + pD)) := rfl

/-- Graded family of $R$-linear prism differentials
$d_q^{\mathrm{CTM}} : C_{q+1}^{\mathrm{CTM}} \to_R C_q^{\mathrm{CTM}}$ ($q \in \mathbb{N}$). -/
def closedTropModDiff (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) (θ : ∀ q, CB (q + 1) →ₗ[R] K q) :
    ∀ q : ℕ, ClosedTropModModule CB K D (q + 1) →ₗ[R] ClosedTropModModule CB K D q
  | 0 => closedTropModDiffZero (dB 0) (dK 0) (dD 0) (θ 0)
  | r + 1 =>
      closedTropModDiffSucc r (dB (r + 1)) (dK r) (dK (r + 1)) (dD r) (dD (r + 1)) (θ (r + 1))

/-- Degree-$0$ specialization of `ChainComplex.closedTropModDiff`. -/
@[simp, grind =]
lemma closedTropModDiff_zero (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) (θ : ∀ q, CB (q + 1) →ₗ[R] K q) :
    closedTropModDiff dB dK dD θ 0 = closedTropModDiffZero (dB 0) (dK 0) (dD 0) (θ 0) := rfl

/-- Positive-degree specialization of `ChainComplex.closedTropModDiff`. -/
@[simp, grind =]
lemma closedTropModDiff_succ (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (r : ℕ) :
    closedTropModDiff dB dK dD θ (r + 1) =
      closedTropModDiffSucc r (dB (r + 1)) (dK r) (dK (r + 1)) (dD r) (dD (r + 1)) (θ (r + 1)) :=
  rfl

variable (R CB K D) in
/-- Proper pushforward $\pi_q : C_q^{\mathrm{CTM}} \to_R C_q^\Sigma$ projecting onto the
$C_q^\Sigma$-component. -/
def closedTropModProjLinear : ∀ q : ℕ, ClosedTropModModule CB K D q →ₗ[R] CB q
  | 0 => { toFun := fun x ↦ x.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | _ + 1 => { toFun := fun x ↦ x.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Explicit degree-$0$ defining formula for `ChainComplex.closedTropModProjLinear`. -/
lemma closedTropModProjLinear_zero_def (x : ClosedTropModModule CB K D 0) :
    closedTropModProjLinear R CB K D 0 x = x.1.1 := rfl

/-- Explicit positive-degree defining formula for `ChainComplex.closedTropModProjLinear`. -/
lemma closedTropModProjLinear_succ_def (q : ℕ) (x : ClosedTropModModule CB K D (q + 1)) :
    closedTropModProjLinear R CB K D (q + 1) x = x.1.1 := rfl

/-- Componentwise evaluation of `ChainComplex.closedTropModProjLinear` in degree $0$. -/
@[simp, grind =] lemma closedTropModProjLinear_zero_apply (b₀ : CB 0) (k₀ : K 0) (s₀ : D 0) :
    closedTropModProjLinear R CB K D 0 ((b₀, k₀), s₀) = b₀ := rfl

/-- Componentwise evaluation of `ChainComplex.closedTropModProjLinear` in positive degree. -/
@[simp, grind =] lemma closedTropModProjLinear_succ_apply (q : ℕ) (b : CB (q + 1)) (k : K (q + 1))
    (pK : K q) (pD : D q) (s : D (q + 1)) :
    closedTropModProjLinear R CB K D (q + 1) ((b, k), ((pK, pD), s)) = b := rfl

variable (D) in
/-- Prism section $\sigma_q : C_q^\Sigma \to_R C_q^{\mathrm{CTM}}$ given by
$\sigma_0(b_0) = ((b_0, 0), 0)$ and $\sigma_{q+1}(b) = ((b, 0), ((-\theta_q(b), 0), 0))$. -/
def closedTropModSectionLinear (θ : ∀ q, CB (q + 1) →ₗ[R] K q) :
    ∀ q : ℕ, CB q →ₗ[R] ClosedTropModModule CB K D q
  | 0 =>
      { toFun := fun b₀ ↦ ((b₀, (0 : K 0)), (0 : D 0))
        map_add' := fun b₁ b₂ ↦ Prod.ext (Prod.ext rfl (add_zero 0).symm) (add_zero 0).symm
        map_smul' := fun r b₀ ↦ Prod.ext (Prod.ext rfl (smul_zero r).symm) (smul_zero r).symm }
  | q + 1 =>
      { toFun := fun b ↦ ((b, (0 : K (q + 1))), ((-θ q b, (0 : D q)), (0 : D (q + 1))))
        map_add' := fun b₁ b₂ ↦ Prod.ext (Prod.ext rfl (add_zero 0).symm)
          (Prod.ext
            (Prod.ext (by change -θ q (b₁ + b₂) = -θ q b₁ + -θ q b₂; rw [map_add, neg_add])
              (add_zero 0).symm)
            (add_zero 0).symm)
        map_smul' := fun r b ↦ Prod.ext (Prod.ext rfl (smul_zero r).symm)
          (Prod.ext
            (Prod.ext (by change -θ q (r • b) = r • -θ q b; rw [map_smul, smul_neg])
              (smul_zero r).symm)
            (smul_zero r).symm) }

/-- Evaluation of `ChainComplex.closedTropModSectionLinear` in degree $0$. -/
@[simp, grind =]
lemma closedTropModSectionLinear_zero_apply (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (b₀ : CB 0) :
    closedTropModSectionLinear D θ 0 b₀ = ((b₀, 0), 0) := rfl

/-- Evaluation of `ChainComplex.closedTropModSectionLinear` in positive degree. -/
@[simp, grind =] lemma closedTropModSectionLinear_succ_apply (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (q : ℕ)
    (b : CB (q + 1)) :
    closedTropModSectionLinear D θ (q + 1) b = ((b, 0), ((-θ q b, 0), 0)) := rfl

variable (R CB K D) in
/-- Prism homotopy $h_q : C_q^{\mathrm{CTM}} \to_R C_{q+1}^{\mathrm{CTM}}$ given by
$h_0((b_0, k_0), s_0) = ((0, 0), ((k_0, s_0), 0))$ and
$h_{q+1}((b, k), ((p^K, p^D), s)) = ((0, 0), ((k, s), 0))$. -/
def closedTropModHomotopyLinear :
    ∀ q : ℕ, ClosedTropModModule CB K D q →ₗ[R] ClosedTropModModule CB K D (q + 1)
  | 0 =>
      { toFun := fun x ↦ (((0 : CB 1), (0 : K 1)), ((x.1.2, x.2), (0 : D 1)))
        map_add' := fun _ _ ↦ Prod.ext (Prod.ext (add_zero 0).symm (add_zero 0).symm)
          (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun r _ ↦ Prod.ext (Prod.ext (smul_zero r).symm (smul_zero r).symm)
          (Prod.ext rfl (smul_zero r).symm) }
  | q + 1 =>
      { toFun := fun x ↦ (((0 : CB (q + 2)), (0 : K (q + 2))), ((x.1.2, x.2.2), (0 : D (q + 2))))
        map_add' := fun _ _ ↦ Prod.ext (Prod.ext (add_zero 0).symm (add_zero 0).symm)
          (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun r _ ↦ Prod.ext (Prod.ext (smul_zero r).symm (smul_zero r).symm)
          (Prod.ext rfl (smul_zero r).symm) }

/-- Explicit degree-$0$ defining formula for `ChainComplex.closedTropModHomotopyLinear`. -/
lemma closedTropModHomotopyLinear_zero_def (x : ClosedTropModModule CB K D 0) :
    closedTropModHomotopyLinear R CB K D 0 x = ((0, 0), ((x.1.2, x.2), 0)) := rfl

/-- Explicit positive-degree defining formula for `ChainComplex.closedTropModHomotopyLinear`. -/
lemma closedTropModHomotopyLinear_succ_def (q : ℕ) (x : ClosedTropModModule CB K D (q + 1)) :
    closedTropModHomotopyLinear R CB K D (q + 1) x = ((0, 0), ((x.1.2, x.2.2), 0)) := rfl

/-- Componentwise evaluation of `ChainComplex.closedTropModHomotopyLinear` in degree $0$. -/
@[simp, grind =] lemma closedTropModHomotopyLinear_zero_apply (b₀ : CB 0) (k₀ : K 0) (s₀ : D 0) :
    closedTropModHomotopyLinear R CB K D 0 ((b₀, k₀), s₀) = ((0, 0), ((k₀, s₀), 0)) := rfl

/-- Componentwise evaluation of `ChainComplex.closedTropModHomotopyLinear` in positive degree. -/
@[simp, grind =]
lemma closedTropModHomotopyLinear_succ_apply (q : ℕ) (b : CB (q + 1)) (k : K (q + 1))
    (pK : K q) (pD : D q) (s : D (q + 1)) :
    closedTropModHomotopyLinear R CB K D (q + 1) ((b, k), ((pK, pD), s)) =
      ((0, 0), ((k, s), 0)) := rfl

/-! ### Square-zero characterization and explicit chain-homotopy identities -/

private lemma comp_apply_eq_zero_of_comp_eq_zero {A B C : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {g : B →ₗ[R] C} {f : A →ₗ[R] B} (h : g.comp f = 0) (a : A) :
    g (f a) = 0 := by
  simpa using LinearMap.congr_fun h a

/-- Explicit expansion of $d_0^{\mathrm{CTM}}(d_1^{\mathrm{CTM}}(x))$ when $C^\Sigma, K, D$ have
square-zero differentials: all coordinates vanish except the $K_0$-component
$(\theta_0 \circ d_1^\Sigma + d_0^K \circ \theta_1)(b)$. -/
theorem closedTropModDiff_zero_comp_one_apply
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    {dD : ∀ q, D (q + 1) →ₗ[R] D q}
    (hdB : ∀ q, (dB q).comp (dB (q + 1)) = 0)
    (hdK : ∀ q, (dK q).comp (dK (q + 1)) = 0)
    (hdD : ∀ q, (dD q).comp (dD (q + 1)) = 0)
    (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (x : ClosedTropModModule CB K D 2) :
    closedTropModDiff dB dK dD θ 0 (closedTropModDiff dB dK dD θ 1 x) =
      (((0 : CB 0), θ 0 (dB 1 x.1.1) + dK 0 (θ 1 x.1.1)), (0 : D 0)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact comp_apply_eq_zero_of_comp_eq_zero (hdB 0) x.1.1
  · change θ 0 (dB 1 x.1.1) + dK 0 (θ 1 x.1.1 + dK 1 x.1.2 + x.2.1.1) + -dK 0 x.2.1.1 =
      θ 0 (dB 1 x.1.1) + dK 0 (θ 1 x.1.1)
    simp only [map_add, comp_apply_eq_zero_of_comp_eq_zero (hdK 0) x.1.2]
    abel_nf
  · change dD 0 (dD 1 x.2.2 + x.2.1.2) + -dD 0 x.2.1.2 = 0
    simp only [map_add, comp_apply_eq_zero_of_comp_eq_zero (hdD 0) x.2.2]
    abel_nf

/-- Explicit expansion of $d_{r+1}^{\mathrm{CTM}}(d_{r+2}^{\mathrm{CTM}}(x))$ when $C^\Sigma, K, D$
have square-zero differentials: all coordinates vanish except the $K_{r+1}$-component
$(\theta_{r+1} \circ d_{r+2}^\Sigma + d_{r+1}^K \circ \theta_{r+2})(b)$. -/
theorem closedTropModDiff_succ_comp_succ_apply
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    {dD : ∀ q, D (q + 1) →ₗ[R] D q}
    (hdB : ∀ q, (dB q).comp (dB (q + 1)) = 0)
    (hdK : ∀ q, (dK q).comp (dK (q + 1)) = 0)
    (hdD : ∀ q, (dD q).comp (dD (q + 1)) = 0)
    (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (r : ℕ) (x : ClosedTropModModule CB K D (r + 3)) :
    closedTropModDiff dB dK dD θ (r + 1) (closedTropModDiff dB dK dD θ (r + 2) x) =
      (((0 : CB (r + 1)), θ (r + 1) (dB (r + 2) x.1.1) + dK (r + 1) (θ (r + 2) x.1.1)),
        (((0 : K r), (0 : D r)), (0 : D (r + 1)))) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
  · exact comp_apply_eq_zero_of_comp_eq_zero (hdB (r + 1)) x.1.1
  · change θ (r + 1) (dB (r + 2) x.1.1) +
        dK (r + 1) (θ (r + 2) x.1.1 + dK (r + 2) x.1.2 + x.2.1.1) + -dK (r + 1) x.2.1.1 =
      θ (r + 1) (dB (r + 2) x.1.1) + dK (r + 1) (θ (r + 2) x.1.1)
    simp only [map_add, comp_apply_eq_zero_of_comp_eq_zero (hdK (r + 1)) x.1.2]
    abel_nf
  · change -dK r (-dK (r + 1) x.2.1.1) = 0
    rw [map_neg, neg_neg]
    exact comp_apply_eq_zero_of_comp_eq_zero (hdK r) x.2.1.1
  · change -dD r (-dD (r + 1) x.2.1.2) = 0
    rw [map_neg, neg_neg]
    exact comp_apply_eq_zero_of_comp_eq_zero (hdD r) x.2.1.2
  · change dD (r + 1) (dD (r + 2) x.2.2 + x.2.1.2) + -dD (r + 1) x.2.1.2 = 0
    simp only [map_add, comp_apply_eq_zero_of_comp_eq_zero (hdD (r + 1)) x.2.2]
    abel_nf

/-- **Twisted Prism Boundary Criterion** (degreewise): when $C^\Sigma, K, D$ have square-zero
differentials, $d_q^{\mathrm{CTM}} \circ d_{q+1}^{\mathrm{CTM}} = 0$ holds if and only if
$\theta_q \circ d_{q+1}^\Sigma + d_q^K \circ \theta_{q+1} = 0$. -/
theorem closedTropModDiff_comp_eq_zero_iff
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    {dD : ∀ q, D (q + 1) →ₗ[R] D q}
    (hdB : ∀ q, (dB q).comp (dB (q + 1)) = 0)
    (hdK : ∀ q, (dK q).comp (dK (q + 1)) = 0)
    (hdD : ∀ q, (dD q).comp (dD (q + 1)) = 0)
    (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (q : ℕ) :
    (closedTropModDiff dB dK dD θ q).comp (closedTropModDiff dB dK dD θ (q + 1)) = 0 ↔
      (θ q).comp (dB (q + 1)) + (dK q).comp (θ (q + 1)) = 0 := by
  cases q with
  | zero =>
    constructor
    · intro h
      ext b
      let x₀ : ClosedTropModModule CB K D 2 :=
        ((b, (0 : K 2)), (((0 : K 1), (0 : D 1)), (0 : D 2)))
      have hx := LinearMap.congr_fun h x₀
      change closedTropModDiff dB dK dD θ 0 (closedTropModDiff dB dK dD θ 1 x₀) =
        (((0 : CB 0), (0 : K 0)), (0 : D 0)) at hx
      rw [closedTropModDiff_zero_comp_one_apply hdB hdK hdD] at hx
      simpa [x₀] using congr_arg (fun z : ClosedTropModModule CB K D 0 ↦ z.1.2) hx
    · intro h
      refine LinearMap.ext fun x ↦ ?_
      change closedTropModDiff dB dK dD θ 0 (closedTropModDiff dB dK dD θ 1 x) =
        (((0 : CB 0), (0 : K 0)), (0 : D 0))
      rw [closedTropModDiff_zero_comp_one_apply hdB hdK hdD]
      have hb : θ 0 (dB 1 x.1.1) + dK 0 (θ 1 x.1.1) = 0 := by
        simpa using LinearMap.congr_fun h x.1.1
      rw [hb]
  | succ r =>
    constructor
    · intro h
      ext b
      let x₀ : ClosedTropModModule CB K D (r + 3) :=
        ((b, (0 : K (r + 3))), (((0 : K (r + 2)), (0 : D (r + 2))), (0 : D (r + 3))))
      have hx := LinearMap.congr_fun h x₀
      change closedTropModDiff dB dK dD θ (r + 1) (closedTropModDiff dB dK dD θ (r + 2) x₀) =
        (((0 : CB (r + 1)), (0 : K (r + 1))), (((0 : K r), (0 : D r)), (0 : D (r + 1)))) at hx
      rw [closedTropModDiff_succ_comp_succ_apply hdB hdK hdD] at hx
      simpa [x₀] using congr_arg (fun z : ClosedTropModModule CB K D (r + 1) ↦ z.1.2) hx
    · intro h
      refine LinearMap.ext fun x ↦ ?_
      change closedTropModDiff dB dK dD θ (r + 1) (closedTropModDiff dB dK dD θ (r + 2) x) =
        (((0 : CB (r + 1)), (0 : K (r + 1))), (((0 : K r), (0 : D r)), (0 : D (r + 1))))
      rw [closedTropModDiff_succ_comp_succ_apply hdB hdK hdD]
      have hb : θ (r + 1) (dB (r + 2) x.1.1) + dK (r + 1) (θ (r + 2) x.1.1) = 0 := by
        simpa using LinearMap.congr_fun h x.1.1
      rw [hb]

/-- Global form of the twisted prism boundary criterion across all degrees $q \in \mathbb{N}$. -/
theorem forall_closedTropModDiff_comp_eq_zero_iff
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    {dD : ∀ q, D (q + 1) →ₗ[R] D q}
    (hdB : ∀ q, (dB q).comp (dB (q + 1)) = 0)
    (hdK : ∀ q, (dK q).comp (dK (q + 1)) = 0)
    (hdD : ∀ q, (dD q).comp (dD (q + 1)) = 0)
    (θ : ∀ q, CB (q + 1) →ₗ[R] K q) :
    (∀ q : ℕ, (closedTropModDiff dB dK dD θ q).comp (closedTropModDiff dB dK dD θ (q + 1)) = 0) ↔
      IsTwistedPrismMap dB dK θ :=
  forall_congr' (closedTropModDiff_comp_eq_zero_iff hdB hdK hdD θ)

/-- Proper pushforward $\pi_\bullet$ commutes with differentials unconditionally:
$\pi_q \circ d_q^{\mathrm{CTM}} = d_q^\Sigma \circ \pi_{q+1}$. -/
theorem closedTropModProjLinear_comp_diff
    (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (q : ℕ) :
    (closedTropModProjLinear R CB K D q).comp (closedTropModDiff dB dK dD θ q) =
      (dB q).comp (closedTropModProjLinear R CB K D (q + 1)) := by
  cases q <;> refine LinearMap.ext fun _ ↦ rfl

/-- Under `IsTwistedPrismMap`, the prism section $\sigma_\bullet$ commutes with differentials:
$d_q^{\mathrm{CTM}} \circ \sigma_{q+1} = \sigma_q \circ d_q^\Sigma$. -/
theorem closedTropModDiff_comp_sectionLinear
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) {θ : ∀ q, CB (q + 1) →ₗ[R] K q}
    (hθ : IsTwistedPrismMap dB dK θ) (q : ℕ) :
    (closedTropModDiff dB dK dD θ q).comp (closedTropModSectionLinear D θ (q + 1)) =
      (closedTropModSectionLinear D θ q).comp (dB q) := by
  cases q with
  | zero =>
    refine LinearMap.ext fun b ↦ Prod.ext (Prod.ext rfl ?_) ?_
    · change θ 0 b + dK 0 0 + -θ 0 b = 0; simp
    · change dD 0 0 + 0 = 0; simp
  | succ r =>
    refine LinearMap.ext fun b ↦ Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
    · change θ (r + 1) b + dK (r + 1) 0 + -θ (r + 1) b = 0; simp
    · change -dK r (-θ (r + 1) b) = -θ r (dB (r + 1) b)
      rw [map_neg, neg_neg, hθ.dK_theta_eq_neg r b]
    · change -dD r 0 = 0; simp
    · change dD (r + 1) 0 + 0 = 0; simp

/-- Section-pushforward retraction identity $\pi_q(\sigma_q(b)) = b$. -/
@[simp, grind =] theorem closedTropModProjLinear_sectionLinear_apply
    (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (q : ℕ) (b : CB q) :
    closedTropModProjLinear R CB K D q (closedTropModSectionLinear D θ q b) = b := by
  cases q <;> rfl

/-- Linear-map retraction identity $\pi_q \circ \sigma_q = \mathrm{id}_{C_q^\Sigma}$. -/
@[simp] theorem closedTropModProjLinear_comp_sectionLinear
    (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (q : ℕ) :
    (closedTropModProjLinear R CB K D q).comp (closedTropModSectionLinear D θ q) =
      LinearMap.id :=
  LinearMap.ext (closedTropModProjLinear_sectionLinear_apply θ q)

/-- Degree-$0$ prism homotopy identity
$d_0^{\mathrm{CTM}} \circ h_0 + \sigma_0 \circ \pi_0 = \mathrm{id}_{C_0^{\mathrm{CTM}}}$. -/
theorem closedTropModDiff_zero_comp_homotopyLinear_zero_add
    (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) (θ : ∀ q, CB (q + 1) →ₗ[R] K q) :
    (closedTropModDiff dB dK dD θ 0).comp (closedTropModHomotopyLinear R CB K D 0) +
      (closedTropModSectionLinear D θ 0).comp (closedTropModProjLinear R CB K D 0) =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ Prod.ext (Prod.ext ?_ ?_) ?_
  · change dB 0 0 + x.1.1 = x.1.1; simp
  · change (θ 0 0 + dK 0 0 + x.1.2) + 0 = x.1.2; simp
  · change (dD 0 0 + x.2) + 0 = x.2; simp

/-- Degree-$0$ prism homotopy identity in subtraction form
$d_0^{\mathrm{CTM}} \circ h_0 = \mathrm{id}_{C_0^{\mathrm{CTM}}} - \sigma_0 \circ \pi_0$. -/
theorem closedTropModDiff_zero_comp_homotopyLinear_zero
    (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) (θ : ∀ q, CB (q + 1) →ₗ[R] K q) :
    (closedTropModDiff dB dK dD θ 0).comp (closedTropModHomotopyLinear R CB K D 0) =
      LinearMap.id -
        (closedTropModSectionLinear D θ 0).comp (closedTropModProjLinear R CB K D 0) :=
  eq_sub_of_add_eq (closedTropModDiff_zero_comp_homotopyLinear_zero_add dB dK dD θ)

/-- Positive-degree prism homotopy identity
$h_q \circ d_q^{\mathrm{CTM}} + d_{q+1}^{\mathrm{CTM}} \circ h_{q+1} +
\sigma_{q+1} \circ \pi_{q+1} = \mathrm{id}_{C_{q+1}^{\mathrm{CTM}}}$. -/
theorem closedTropModHomotopyLinear_comp_diff_add_succ
    (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (q : ℕ) :
    (closedTropModHomotopyLinear R CB K D q).comp (closedTropModDiff dB dK dD θ q) +
      (closedTropModDiff dB dK dD θ (q + 1)).comp (closedTropModHomotopyLinear R CB K D (q + 1)) +
      (closedTropModSectionLinear D θ (q + 1)).comp (closedTropModProjLinear R CB K D (q + 1)) =
      LinearMap.id := by
  cases q with
  | zero =>
    refine LinearMap.ext fun x ↦ Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
    · change 0 + dB 1 0 + x.1.1 = x.1.1; simp
    · change 0 + (θ 1 0 + dK 1 0 + x.1.2) + 0 = x.1.2; simp
    · change (θ 0 x.1.1 + dK 0 x.1.2 + x.2.1.1) + -dK 0 x.1.2 + -θ 0 x.1.1 = x.2.1.1; abel_nf
    · change (dD 0 x.2.2 + x.2.1.2) + -dD 0 x.2.2 + 0 = x.2.1.2; abel_nf
    · change 0 + (dD 1 0 + x.2.2) + 0 = x.2.2; simp
  | succ r =>
    refine LinearMap.ext fun x ↦ Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
    · change 0 + dB (r + 2) 0 + x.1.1 = x.1.1; simp
    · change 0 + (θ (r + 2) 0 + dK (r + 2) 0 + x.1.2) + 0 = x.1.2; simp
    · change (θ (r + 1) x.1.1 + dK (r + 1) x.1.2 + x.2.1.1) + -dK (r + 1) x.1.2 +
        -θ (r + 1) x.1.1 = x.2.1.1; abel_nf
    · change (dD (r + 1) x.2.2 + x.2.1.2) + -dD (r + 1) x.2.2 + 0 = x.2.1.2; abel_nf
    · change 0 + (dD (r + 2) 0 + x.2.2) + 0 = x.2.2; simp

/-- Positive-degree prism homotopy identity in subtraction form
$d_{q+1}^{\mathrm{CTM}} \circ h_{q+1} + h_q \circ d_q^{\mathrm{CTM}} =
\mathrm{id}_{C_{q+1}^{\mathrm{CTM}}} - \sigma_{q+1} \circ \pi_{q+1}$. -/
theorem closedTropModDiff_succ_comp_homotopyLinear_succ
    (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (q : ℕ) :
    (closedTropModDiff dB dK dD θ (q + 1)).comp (closedTropModHomotopyLinear R CB K D (q + 1)) +
      (closedTropModHomotopyLinear R CB K D q).comp (closedTropModDiff dB dK dD θ q) =
      LinearMap.id -
        (closedTropModSectionLinear D θ (q + 1)).comp
          (closedTropModProjLinear R CB K D (q + 1)) := by
  have hcomm :
      (closedTropModDiff dB dK dD θ (q + 1)).comp (closedTropModHomotopyLinear R CB K D (q + 1)) +
        (closedTropModHomotopyLinear R CB K D q).comp (closedTropModDiff dB dK dD θ q) =
      (closedTropModHomotopyLinear R CB K D q).comp (closedTropModDiff dB dK dD θ q) +
        (closedTropModDiff dB dK dD θ (q + 1)).comp
          (closedTropModHomotopyLinear R CB K D (q + 1)) := add_comm _ _
  rw [hcomm]
  exact eq_sub_of_add_eq (closedTropModHomotopyLinear_comp_diff_add_succ dB dK dD θ q)

end ExplicitModulePrismComplex

end ChainComplex
