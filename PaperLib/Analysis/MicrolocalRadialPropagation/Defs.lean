module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Tactic.Positivity

/-!
# Melrose $\mathrm{b}$-Calculus and Semiclassical Boundary $\mathrm{b}$-Calculus

This module formalizes Melrose's $\mathrm{b}$-pseudodifferential operator calculus, variable-order
weighted $\mathrm{b}$-Sobolev seminorms and $\mathrm{b}$-wavefront sets, Minkowski operator graph
seminorms, and Vasy's semiclassical boundary $\mathrm{b}$-calculus on canonical Mathlib algebraic
and functional-analytic carriers (`Submodule` and `Seminorm`):

- `Microlocal.pairGraphSeminorm`: Minkowski operator graph $\mathbb{C}$-seminorm
  $u \mapsto \sqrt{p(u)^2 + p(P u)^2}$ with component lower bounds and subadditive upper bounds.
- `Microlocal.MelroseBCalculus`, `Microlocal.MelroseMicrolocalEllipticRegularity`,
  `Microlocal.MelroseRellichCompactness`, and `Microlocal.QuantitativeMelroseEllipticRegularity`:
  order-filtered $\mathrm{b}$-pseudodifferential algebras $\Psi_{\mathrm{b}}^m(X)$ with
  conjugate-linear formal adjoints, $\mathbb{C}$-linear principal symbols, scalar commutator
  $\mathrm{b}$-Poisson bracket laws, boundary and Mellin-reduced normal homomorphisms,
  variable-order weighted $\mathrm{b}$-Sobolev and graph seminorms, microlocal and quantitative
  $\mathrm{b}$-elliptic regularity, and weighted $\mathrm{b}$-Sobolev Rellich precompactness.
- `Microlocal.SemiclassicalBCalculus` and `Microlocal.SemiclassicalEllipticRegularity`:
  order-filtered semiclassical $\mathrm{b}$-calculi $\Psi_{\mathrm{b}, h}^m(Y)$ on $(0, h_0)$ with
  $O(h)$ scalar commutator gain, uniform $O(1)$ variable-order Sobolev boundedness, Minkowski graph
  seminorms, and arbitrary-order $O(h^K)$ semiclassical microlocal elliptic regularity.

## Main declarations

- `Microlocal.pairGraphSeminorm`, `Microlocal.le_pairGraphSeminorm_left`,
  `Microlocal.le_pairGraphSeminorm_right`, `Microlocal.pairGraphSeminorm_le_add`: Minkowski
  operator graph $\mathbb{C}$-seminorms and norm comparison bounds.
- `Microlocal.MelroseBCalculus`, `Microlocal.MelroseBCalculus.boundarySpectrum`,
  `Microlocal.MelroseBCalculus.graphNorm`: bundled Melrose $\mathrm{b}$-calculus, boundary
  (indicial) spectrum, and variable-order $\mathcal{X}^{s, \ell}$ graph seminorms.
- `Microlocal.MelroseMicrolocalEllipticRegularity`, `Microlocal.MelroseRellichCompactness`,
  `Microlocal.QuantitativeMelroseEllipticRegularity`: microlocal $\mathrm{b}$-elliptic regularity,
  Rellich precompactness, and quantitative constant-order $\mathrm{b}$-elliptic bounds.
- `Microlocal.SemiclassicalBCalculus`, `Microlocal.SemiclassicalBCalculus.graphNorm`,
  `Microlocal.SemiclassicalEllipticRegularity`: semiclassical boundary $\mathrm{b}$-calculus,
  $\mathcal{X}_h^s$ graph seminorms, and $O(h^K)$ semiclassical elliptic regularity.
-/

@[expose] public section

namespace Microlocal

section PairGraphSeminorm

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Minkowski operator graph $\mathbb{C}$-seminorm $u \mapsto \sqrt{p(u)^2 + p(P u)^2}$ associated
to a $\mathbb{C}$-seminorm `p` and a $\mathbb{C}$-linear endomorphism `P`. -/
noncomputable def pairGraphSeminorm (p : Seminorm ℂ E) (P : E →ₗ[ℂ] E) : Seminorm ℂ E where
  toFun u := Real.sqrt (p u ^ 2 + p (P u) ^ 2)
  map_zero' := by simp
  add_le' u v := by
    have ha : p (u + v) ≤ p u + p v := map_add_le_add p u v
    have hb : p (P (u + v)) ≤ p (P u) + p (P v) := by
      rw [P.map_add]; exact map_add_le_add p (P u) (P v)
    have hpu := apply_nonneg p u
    have hpv := apply_nonneg p v
    have hPu := apply_nonneg p (P u)
    have hPv := apply_nonneg p (P v)
    have h1 : p (u + v) ^ 2 + p (P (u + v)) ^ 2 ≤
        (p u + p v) ^ 2 + (p (P u) + p (P v)) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (apply_nonneg p _) ha 2)
        (pow_le_pow_left₀ (apply_nonneg p _) hb 2)
    refine (Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hcs : p u * p v + p (P u) * p (P v) ≤
        Real.sqrt (p u ^ 2 + p (P u) ^ 2) * Real.sqrt (p v ^ 2 + p (P v) ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (p u * p (P v) - p v * p (P u))]
    nlinarith [Real.sq_sqrt (show 0 ≤ p u ^ 2 + p (P u) ^ 2 by positivity),
      Real.sq_sqrt (show 0 ≤ p v ^ 2 + p (P v) ^ 2 by positivity),
      Real.sqrt_nonneg (p u ^ 2 + p (P u) ^ 2),
      Real.sqrt_nonneg (p v ^ 2 + p (P v) ^ 2)]
  neg' u := by rw [P.map_neg, map_neg_eq_map, map_neg_eq_map]
  smul' c u := by
    rw [P.map_smul, map_smul_eq_mul, map_smul_eq_mul]
    have hsq : (‖c‖ * p u) ^ 2 + (‖c‖ * p (P u)) ^ 2 =
        ‖c‖ ^ 2 * (p u ^ 2 + p (P u) ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Pointwise evaluation formula for `pairGraphSeminorm`:
`pairGraphSeminorm p P u = Real.sqrt (p u ^ 2 + p (P u) ^ 2)`. -/
@[simp, grind =] lemma pairGraphSeminorm_apply (p : Seminorm ℂ E) (P : E →ₗ[ℂ] E) (u : E) :
    pairGraphSeminorm p P u = Real.sqrt (p u ^ 2 + p (P u) ^ 2) := rfl

/-- Definitional function-level formula for `pairGraphSeminorm`. -/
lemma pairGraphSeminorm_def (p : Seminorm ℂ E) (P : E →ₗ[ℂ] E) :
    ⇑(pairGraphSeminorm p P) = fun u ↦ Real.sqrt (p u ^ 2 + p (P u) ^ 2) := rfl

/-- Input seminorm bound $p(u) \le \sqrt{p(u)^2 + p(P u)^2}$ for `pairGraphSeminorm`. -/
theorem le_pairGraphSeminorm_left (p : Seminorm ℂ E) (P : E →ₗ[ℂ] E) (u : E) :
    p u ≤ pairGraphSeminorm p P u := by
  rw [pairGraphSeminorm_apply]
  calc p u
      = Real.sqrt (p u ^ 2) := (Real.sqrt_sq (apply_nonneg p u)).symm
    _ ≤ Real.sqrt (p u ^ 2 + p (P u) ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Output seminorm bound $p(P u) \le \sqrt{p(u)^2 + p(P u)^2}$ for `pairGraphSeminorm`. -/
theorem le_pairGraphSeminorm_right (p : Seminorm ℂ E) (P : E →ₗ[ℂ] E) (u : E) :
    p (P u) ≤ pairGraphSeminorm p P u := by
  rw [pairGraphSeminorm_apply]
  calc p (P u)
      = Real.sqrt (p (P u) ^ 2) := (Real.sqrt_sq (apply_nonneg p (P u))).symm
    _ ≤ Real.sqrt (p u ^ 2 + p (P u) ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Subadditive upper bound $\sqrt{p(u)^2 + p(P u)^2} \le p(u) + p(P u)$ for `pairGraphSeminorm`. -/
theorem pairGraphSeminorm_le_add (p : Seminorm ℂ E) (P : E →ₗ[ℂ] E) (u : E) :
    pairGraphSeminorm p P u ≤ p u + p (P u) := by
  have hu := apply_nonneg p u
  have hPu := apply_nonneg p (P u)
  rw [pairGraphSeminorm_apply]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith

end PairGraphSeminorm

/-- Bundled Melrose $\mathrm{b}$-pseudodifferential and variable-order $\mathrm{b}$-Sobolev
calculus over a base carrier `X` equipped with a nonnegative boundary defining function, a
phase-space carrier `Phase`, a complex distribution module `Dist`, and a complex boundary module
`BdryDist`: packages the order-filtered $\mathbb{C}$-operator submodules $\Psi_{\mathrm{b}}^m$,
conjugate-linear formal adjoint, scalar-symbol submodules, $\mathbb{C}$-linear principal symbol,
$\mathrm{b}$-Poisson bracket, operator microsupport, boundary and Mellin-reduced normal operator
homomorphisms, variable-order weighted $\mathrm{b}$-Sobolev seminorms, and $\mathrm{b}$-wavefront
sets together with their algebraic, spectral, boundedness, and microlocality laws. -/
@[ext, grind ext]
structure MelroseBCalculus (X Phase Dist BdryDist : Type*) [AddCommGroup Dist]
    [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist] where
  /-- Base projection map $\pi_{\mathrm{b}} : \mathrm{Phase} \to X$. -/
  baseProj : Phase → X
  /-- Boundary defining function $\rho : X \to \mathbb{R}$. -/
  boundaryDefFun : X → ℝ
  /-- Order-filtered $\mathbb{C}$-submodules $\Psi_{\mathrm{b}}^m$ of endomorphisms on `Dist`. -/
  psiBOp : ℝ → Submodule ℂ (Dist →ₗ[ℂ] Dist)
  /-- Conjugate-linear formal adjoint $A \mapsto A^*$ on endomorphisms of `Dist`. -/
  formalAdjoint : (Dist →ₗ[ℂ] Dist) →ₛₗ[starRingEnd ℂ] (Dist →ₗ[ℂ] Dist)
  /-- Scalar-principal-symbol $\mathbb{C}$-submodules indexed by order $m \in \mathbb{R}$. -/
  scalarSymbolOps : ℝ → Submodule ℂ (Dist →ₗ[ℂ] Dist)
  /-- Order-$m$ $\mathrm{b}$-principal symbol $\sigma_{\mathrm{b}, m}(A)$ on `Phase`. -/
  principalSymbol : ℝ → (Dist →ₗ[ℂ] Dist) → Phase → ℂ
  /-- $\mathrm{b}$-Poisson bracket $\{p, q\}_{\mathrm{b}}$ on scalar symbols. -/
  bPoissonBracket : (Phase → ℂ) → (Phase → ℂ) → Phase → ℂ
  /-- Operator $\mathrm{b}$-microsupport $\mathrm{WF}_{\mathrm{b}}'(A) \subseteq \mathrm{Phase}$. -/
  operatorMicrosupport : (Dist →ₗ[ℂ] Dist) → Set Phase
  /-- Dilation-invariant boundary normal operator $N(A)$ on `BdryDist`. -/
  normalOp : (Dist →ₗ[ℂ] Dist) → (BdryDist →ₗ[ℂ] BdryDist)
  /-- Mellin-reduced normal operator family $\widehat{N}_\sigma(A)$ for $\sigma \in \mathbb{C}$. -/
  mellinNormalOp : (Dist →ₗ[ℂ] Dist) → ℂ → (BdryDist →ₗ[ℂ] BdryDist)
  /-- Conjugate-linear boundary formal adjoint on $\mathrm{End}_{\mathbb{C}}(\mathrm{BdryDist})$. -/
  bdryFormalAdjoint : (BdryDist →ₗ[ℂ] BdryDist) →ₛₗ[starRingEnd ℂ] (BdryDist →ₗ[ℂ] BdryDist)
  /-- Weighted variable-order $\mathrm{b}$-Sobolev seminorm on `Dist`. -/
  bSobolevNorm : (Phase → ℝ) → ℝ → Seminorm ℂ Dist
  /-- Weighted variable-order $\mathrm{b}$-wavefront set $\mathrm{WF}_{\mathrm{b}}^{s, \ell}(u)$. -/
  bWavefrontSet : (Phase → ℝ) → ℝ → Dist → Set Phase
  /-- Nonnegativity $\rho(x) \ge 0$ of the boundary defining function on `X`. -/
  boundaryDefFun_nonneg : ∀ x : X, 0 ≤ boundaryDefFun x
  /-- Membership of the identity operator in $\Psi_{\mathrm{b}}^0$. -/
  id_mem_psiBOp : LinearMap.id ∈ psiBOp 0
  /-- Monotonicity $\Psi_{\mathrm{b}}^m \le \Psi_{\mathrm{b}}^{m'}$ for $m \le m'$. -/
  psiBOp_mono : ∀ ⦃m m' : ℝ⦄, m ≤ m' → psiBOp m ≤ psiBOp m'
  /-- Graded closure of $\Psi_{\mathrm{b}}$ under operator composition. -/
  comp_mem_psiBOp : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : Dist →ₗ[ℂ] Dist⦄,
    A ∈ psiBOp m₁ → B ∈ psiBOp m₂ → A.comp B ∈ psiBOp (m₁ + m₂)
  /-- Closure of $\Psi_{\mathrm{b}}^m$ under `formalAdjoint`. -/
  formalAdjoint_mem_psiBOp : ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄,
    A ∈ psiBOp m → formalAdjoint A ∈ psiBOp m
  /-- Inclusion of scalar-symbol submodules in $\Psi_{\mathrm{b}}^m$. -/
  scalarSymbolOps_le_psiBOp : ∀ m : ℝ, scalarSymbolOps m ≤ psiBOp m
  /-- Unit principal symbol $\sigma_{\mathrm{b}, 0}(\mathrm{Id}) \equiv 1$. -/
  principalSymbol_id : ∀ q : Phase, principalSymbol 0 LinearMap.id q = 1
  /-- Additivity of $\sigma_{\mathrm{b}, m}$ on $\Psi_{\mathrm{b}}^m$. -/
  principalSymbol_add : ∀ ⦃m : ℝ⦄ ⦃A B : Dist →ₗ[ℂ] Dist⦄, A ∈ psiBOp m → B ∈ psiBOp m →
    ∀ q : Phase, principalSymbol m (A + B) q = principalSymbol m A q + principalSymbol m B q
  /-- Complex homogeneity of $\sigma_{\mathrm{b}, m}$ on $\Psi_{\mathrm{b}}^m$. -/
  principalSymbol_smul : ∀ ⦃m : ℝ⦄ (c : ℂ) ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ psiBOp m →
    ∀ q : Phase, principalSymbol m (c • A) q = c * principalSymbol m A q
  /-- Multiplicativity of principal symbols under operator composition. -/
  principalSymbol_comp : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : Dist →ₗ[ℂ] Dist⦄,
    A ∈ psiBOp m₁ → B ∈ psiBOp m₂ → ∀ q : Phase,
      principalSymbol (m₁ + m₂) (A.comp B) q = principalSymbol m₁ A q * principalSymbol m₂ B q
  /-- Complex conjugation of principal symbols under `formalAdjoint`. -/
  principalSymbol_formalAdjoint : ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ psiBOp m →
    ∀ q : Phase, principalSymbol m (formalAdjoint A) q = starRingEnd ℂ (principalSymbol m A q)
  /-- Order-$(m_1 + m_2 - 1)$ commutator membership for scalar-symbol operators. -/
  comm_mem_psiBOp : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : Dist →ₗ[ℂ] Dist⦄,
    A ∈ scalarSymbolOps m₁ → B ∈ scalarSymbolOps m₂ → A.comp B - B.comp A ∈ psiBOp (m₁ + m₂ - 1)
  /-- Scalar commutator $\mathrm{b}$-Poisson bracket principal-symbol identity. -/
  principalSymbol_comm : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : Dist →ₗ[ℂ] Dist⦄,
    A ∈ scalarSymbolOps m₁ → B ∈ scalarSymbolOps m₂ → ∀ q : Phase,
      Complex.I * principalSymbol (m₁ + m₂ - 1) (A.comp B - B.comp A) q =
        bPoissonBracket (principalSymbol m₁ A) (principalSymbol m₂ B) q
  /-- Microsupport submultiplicativity under operator composition. -/
  operatorMicrosupport_comp_subset : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : Dist →ₗ[ℂ] Dist⦄,
    A ∈ psiBOp m₁ → B ∈ psiBOp m₂ →
      operatorMicrosupport (A.comp B) ⊆ operatorMicrosupport A ∩ operatorMicrosupport B
  /-- Identity preservation $N(\mathrm{Id}) = \mathrm{Id}$ of the boundary normal operator. -/
  normalOp_id : normalOp LinearMap.id = LinearMap.id
  /-- Multiplicativity $N(A B) = N(A) N(B)$ of the boundary normal operator. -/
  normalOp_mul : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : Dist →ₗ[ℂ] Dist⦄,
    A ∈ psiBOp m₁ → B ∈ psiBOp m₂ → normalOp (A.comp B) = (normalOp A).comp (normalOp B)
  /-- Identity preservation $\widehat{N}_\sigma(\mathrm{Id}) = \mathrm{Id}$ for all $\sigma$. -/
  mellinNormalOp_id : ∀ σ : ℂ, mellinNormalOp LinearMap.id σ = LinearMap.id
  /-- Multiplicativity of the Mellin-reduced normal operator family under composition. -/
  mellinNormalOp_mul : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : Dist →ₗ[ℂ] Dist⦄,
    A ∈ psiBOp m₁ → B ∈ psiBOp m₂ → ∀ σ : ℂ,
      mellinNormalOp (A.comp B) σ = (mellinNormalOp A σ).comp (mellinNormalOp B σ)
  /-- Mellin boundary-adjoint conjugation law for `formalAdjoint`. -/
  mellinNormalOp_formalAdjoint : ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ psiBOp m → ∀ σ : ℂ,
    mellinNormalOp (formalAdjoint A) σ = bdryFormalAdjoint (mellinNormalOp A (starRingEnd ℂ σ))
  /-- Bijectivity invariance under `bdryFormalAdjoint`. -/
  bijective_bdryFormalAdjoint_iff : ∀ B : BdryDist →ₗ[ℂ] BdryDist,
    Function.Bijective (bdryFormalAdjoint B) ↔ Function.Bijective B
  /-- Monotonicity of variable-order weighted $\mathrm{b}$-Sobolev seminorms in $(s, \ell)$. -/
  bSobolevNorm_mono : ∀ ⦃s₁ s₂ : Phase → ℝ⦄ ⦃ℓ₁ ℓ₂ : ℝ⦄,
    (∀ q : Phase, s₁ q ≤ s₂ q) → ℓ₁ ≤ ℓ₂ → bSobolevNorm s₁ ℓ₁ ≤ bSobolevNorm s₂ ℓ₂
  /-- Boundedness of $A \in \Psi_{\mathrm{b}}^m$ on variable-order $\mathrm{b}$-Sobolev norms. -/
  bSobolevNorm_op_le : ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ psiBOp m →
    ∀ (s : Phase → ℝ) (ℓ : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Dist,
      bSobolevNorm (fun q ↦ s q - m) ℓ (A u) ≤ C * bSobolevNorm s ℓ u
  /-- Vanishing $\mathrm{WF}_{\mathrm{b}}^{s, \ell}(0) = \emptyset$ of the zero wavefront set. -/
  bWavefrontSet_zero : ∀ (s : Phase → ℝ) (ℓ : ℝ), bWavefrontSet s ℓ 0 = ∅
  /-- Pointwise order and weight monotonicity of `bWavefrontSet`. -/
  mem_bWavefrontSet_mono : ∀ ⦃s₁ s₂ : Phase → ℝ⦄ ⦃ℓ₁ ℓ₂ : ℝ⦄, ℓ₁ ≤ ℓ₂ →
    ∀ ⦃q : Phase⦄, s₁ q ≤ s₂ q → ∀ ⦃u : Dist⦄,
      q ∈ bWavefrontSet s₁ ℓ₁ u → q ∈ bWavefrontSet s₂ ℓ₂ u
  /-- Microlocality of $A \in \Psi_{\mathrm{b}}^m$ on weighted variable-order wavefront sets. -/
  bWavefrontSet_op_subset : ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ psiBOp m →
    ∀ (s : Phase → ℝ) (ℓ : ℝ) (u : Dist),
      bWavefrontSet (fun q ↦ s q - m) ℓ (A u) ⊆ bWavefrontSet s ℓ u ∩ operatorMicrosupport A

namespace MelroseBCalculus

/-- Constant phase-space order profile $q \mapsto s_0$. -/
def constOrder {Phase : Type*} (s₀ : ℝ) : Phase → ℝ := fun _ ↦ s₀

/-- Pointwise evaluation of the constant phase-space order profile `constOrder`. -/
@[simp, grind =] lemma constOrder_apply {Phase : Type*} (s₀ : ℝ) (q : Phase) :
    constOrder s₀ q = s₀ := rfl

/-- Definitional formula for the constant phase-space order profile `constOrder`. -/
lemma constOrder_def {Phase : Type*} (s₀ : ℝ) :
    constOrder (Phase := Phase) s₀ = fun _ ↦ s₀ := rfl

section MelroseOperations

variable {X Phase Dist BdryDist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
  [AddCommGroup BdryDist] [Module ℂ BdryDist] (M : MelroseBCalculus X Phase Dist BdryDist)

/-- Nonnegativity of the boundary defining function pulled back along `baseProj`. -/
lemma boundaryDefFun_baseProj_nonneg (q : Phase) :
    0 ≤ M.boundaryDefFun (M.baseProj q) :=
  M.boundaryDefFun_nonneg (M.baseProj q)

/-- Nonnegativity of weighted variable-order $\mathrm{b}$-Sobolev seminorms. -/
theorem bSobolevNorm_nonneg (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    0 ≤ M.bSobolevNorm s ℓ u :=
  apply_nonneg (M.bSobolevNorm s ℓ) u

/-- Boundary zero locus $\partial X = \{x \in X \mid \rho(x) = 0\}$. -/
def boundaryLocus : Set X := {x : X | M.boundaryDefFun x = 0}

/-- Membership characterization of the boundary locus $\partial X$: $x \in \partial X$ if and only
if $\rho(x) = 0$. -/
@[simp, grind =] lemma mem_boundaryLocus_iff (x : X) :
    x ∈ M.boundaryLocus ↔ M.boundaryDefFun x = 0 := Iff.rfl

/-- Definitional set formula for `MelroseBCalculus.boundaryLocus`. -/
lemma boundaryLocus_def : M.boundaryLocus = {x : X | M.boundaryDefFun x = 0} := rfl

/-- Boundary (indicial) spectrum $\mathrm{spec}_{\mathrm{b}}(A) = \{\sigma \in \mathbb{C} \mid
\neg \mathrm{Bijective}(\widehat{N}_\sigma(A))\}$ of an operator $A$. -/
def boundarySpectrum (A : Dist →ₗ[ℂ] Dist) : Set ℂ :=
  {σ : ℂ | ¬ Function.Bijective (M.mellinNormalOp A σ)}

/-- Membership characterization of the boundary spectrum $\mathrm{spec}_{\mathrm{b}}(A)$:
$\sigma \in \mathrm{spec}_{\mathrm{b}}(A)$ if and only if $\widehat{N}_\sigma(A)$ is not
bijective. -/
@[simp, grind =] lemma mem_boundarySpectrum_iff (A : Dist →ₗ[ℂ] Dist) (σ : ℂ) :
    σ ∈ M.boundarySpectrum A ↔ ¬ Function.Bijective (M.mellinNormalOp A σ) := Iff.rfl

/-- Definitional set formula for `MelroseBCalculus.boundarySpectrum`. -/
lemma boundarySpectrum_def (A : Dist →ₗ[ℂ] Dist) :
    M.boundarySpectrum A = {σ : ℂ | ¬ Function.Bijective (M.mellinNormalOp A σ)} := rfl

/-- Constant-order weighted $\mathrm{b}$-Sobolev seminorm on `Dist`. -/
def constBSobolevNorm (s₀ ℓ : ℝ) : Seminorm ℂ Dist := M.bSobolevNorm (constOrder s₀) ℓ

/-- Pointwise evaluation of the constant-order weighted $\mathrm{b}$-Sobolev seminorm
`constBSobolevNorm`. -/
@[simp, grind =] lemma constBSobolevNorm_apply (s₀ ℓ : ℝ) (u : Dist) :
    M.constBSobolevNorm s₀ ℓ u = M.bSobolevNorm (constOrder s₀) ℓ u := rfl

/-- Definitional formula for `MelroseBCalculus.constBSobolevNorm`. -/
lemma constBSobolevNorm_def (s₀ ℓ : ℝ) :
    M.constBSobolevNorm s₀ ℓ = M.bSobolevNorm (constOrder s₀) ℓ := rfl

/-- Constant-order weighted $\mathrm{b}$-wavefront set $\mathrm{WF}_{\mathrm{b}}^{s_0, \ell}(u)
\subseteq \mathrm{Phase}$. -/
def constBWavefrontSet (s₀ ℓ : ℝ) (u : Dist) : Set Phase := M.bWavefrontSet (constOrder s₀) ℓ u

/-- Membership characterization of the constant-order weighted $\mathrm{b}$-wavefront set
`constBWavefrontSet`. -/
@[simp, grind =] lemma mem_constBWavefrontSet_iff (s₀ ℓ : ℝ) (u : Dist) (q : Phase) :
    q ∈ M.constBWavefrontSet s₀ ℓ u ↔ q ∈ M.bWavefrontSet (constOrder s₀) ℓ u := Iff.rfl

/-- Definitional formula for `MelroseBCalculus.constBWavefrontSet`. -/
lemma constBWavefrontSet_def (s₀ ℓ : ℝ) (u : Dist) :
    M.constBWavefrontSet s₀ ℓ u = M.bWavefrontSet (constOrder s₀) ℓ u := rfl

/-- Global variable-order weighted $\mathrm{b}$-Sobolev membership $u \in H_{\mathrm{b}}^{s,
\ell}$, characterized microlocally by emptiness of $\mathrm{WF}_{\mathrm{b}}^{s, \ell}(u)$. -/
def MemBSobolev (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) : Prop := M.bWavefrontSet s ℓ u = ∅

/-- Characterization of global variable-order weighted $\mathrm{b}$-Sobolev membership
`MemBSobolev` by emptiness of `bWavefrontSet`. -/
@[simp, grind =] lemma memBSobolev_iff (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    M.MemBSobolev s ℓ u ↔ M.bWavefrontSet s ℓ u = ∅ := Iff.rfl

/-- Definitional equality for `MelroseBCalculus.MemBSobolev`. -/
lemma memBSobolev_def (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    M.MemBSobolev s ℓ u = (M.bWavefrontSet s ℓ u = ∅) := rfl

/-- Global constant-order weighted $\mathrm{b}$-Sobolev membership $u \in H_{\mathrm{b}}^{s_0,
\ell}$, characterized by $\mathrm{WF}_{\mathrm{b}}^{s_0, \ell}(u) = \emptyset$. -/
def MemConstBSobolev (s₀ ℓ : ℝ) (u : Dist) : Prop := M.constBWavefrontSet s₀ ℓ u = ∅

/-- Characterization of global constant-order weighted $\mathrm{b}$-Sobolev membership
`MemConstBSobolev` by emptiness of `constBWavefrontSet`. -/
@[simp, grind =] lemma memConstBSobolev_iff (s₀ ℓ : ℝ) (u : Dist) :
    M.MemConstBSobolev s₀ ℓ u ↔ M.constBWavefrontSet s₀ ℓ u = ∅ := Iff.rfl

/-- Definitional equality for `MelroseBCalculus.MemConstBSobolev`. -/
lemma memConstBSobolev_def (s₀ ℓ : ℝ) (u : Dist) :
    M.MemConstBSobolev s₀ ℓ u = (M.constBWavefrontSet s₀ ℓ u = ∅) := rfl

/-- Elliptic locus $\mathrm{ell}_{\mathrm{b}, m}(A) = \{q \in \mathrm{Phase} \mid
\sigma_{\mathrm{b}, m}(A)(q) \ne 0\}$. -/
def ellipticSet (m : ℝ) (A : Dist →ₗ[ℂ] Dist) : Set Phase :=
  {q : Phase | M.principalSymbol m A q ≠ 0}

/-- Membership characterization of the elliptic locus $\mathrm{ell}_{\mathrm{b}, m}(A)$:
$q \in \mathrm{ell}_{\mathrm{b}, m}(A)$ if and only if $\sigma_{\mathrm{b}, m}(A)(q) \ne 0$. -/
@[simp, grind =] lemma mem_ellipticSet_iff (m : ℝ) (A : Dist →ₗ[ℂ] Dist) (q : Phase) :
    q ∈ M.ellipticSet m A ↔ M.principalSymbol m A q ≠ 0 := Iff.rfl

/-- Definitional set formula for `MelroseBCalculus.ellipticSet`. -/
lemma ellipticSet_def (m : ℝ) (A : Dist →ₗ[ℂ] Dist) :
    M.ellipticSet m A = {q : Phase | M.principalSymbol m A q ≠ 0} := rfl

/-- Characteristic variety $\Sigma_{\mathrm{b}, m}(A) = \{q \in \mathrm{Phase} \mid
\sigma_{\mathrm{b}, m}(A)(q) = 0\}$. -/
def characteristicSet (m : ℝ) (A : Dist →ₗ[ℂ] Dist) : Set Phase :=
  {q : Phase | M.principalSymbol m A q = 0}

/-- Membership characterization of the characteristic variety $\Sigma_{\mathrm{b}, m}(A)$:
$q \in \Sigma_{\mathrm{b}, m}(A)$ if and only if $\sigma_{\mathrm{b}, m}(A)(q) = 0$. -/
@[simp, grind =] lemma mem_characteristicSet_iff (m : ℝ) (A : Dist →ₗ[ℂ] Dist) (q : Phase) :
    q ∈ M.characteristicSet m A ↔ M.principalSymbol m A q = 0 := Iff.rfl

/-- Definitional set formula for `MelroseBCalculus.characteristicSet`. -/
lemma characteristicSet_def (m : ℝ) (A : Dist →ₗ[ℂ] Dist) :
    M.characteristicSet m A = {q : Phase | M.principalSymbol m A q = 0} := rfl

/-- Squared variable-order $\mathcal{X}^{s, \ell}$ graph functional
$\|u\|_{H_{\mathrm{b}}^{s, \ell}}^2 + \|P u\|_{H_{\mathrm{b}}^{s, \ell}}^2$. -/
def graphNormSq (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) : ℝ :=
  M.bSobolevNorm s ℓ u ^ 2 + M.bSobolevNorm s ℓ (P u) ^ 2

/-- Pointwise evaluation of the squared variable-order $\mathcal{X}^{s, \ell}$ graph functional
`graphNormSq`. -/
@[simp, grind =] lemma graphNormSq_apply (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    M.graphNormSq P s ℓ u = M.bSobolevNorm s ℓ u ^ 2 + M.bSobolevNorm s ℓ (P u) ^ 2 := rfl

/-- Definitional function-level formula for `MelroseBCalculus.graphNormSq`. -/
lemma graphNormSq_def (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) :
    M.graphNormSq P s ℓ = fun u ↦ M.bSobolevNorm s ℓ u ^ 2 + M.bSobolevNorm s ℓ (P u) ^ 2 := rfl

/-- Variable-order $\mathcal{X}^{s, \ell}$ operator graph seminorm
$\sqrt{\|u\|_{H_{\mathrm{b}}^{s, \ell}}^2 + \|P u\|_{H_{\mathrm{b}}^{s, \ell}}^2}$ as a bundled
$\mathbb{C}$-seminorm on `Dist`. -/
noncomputable def graphNorm (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) : Seminorm ℂ Dist :=
  pairGraphSeminorm (M.bSobolevNorm s ℓ) P

/-- Pointwise evaluation of the variable-order $\mathcal{X}^{s, \ell}$ graph seminorm
`graphNorm`. -/
@[simp, grind =] lemma graphNorm_apply (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    M.graphNorm P s ℓ u = Real.sqrt (M.graphNormSq P s ℓ u) := rfl

/-- Definitional function-level formula for `MelroseBCalculus.graphNorm`. -/
lemma graphNorm_def (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) :
    ⇑(M.graphNorm P s ℓ) = fun u ↦ Real.sqrt (M.graphNormSq P s ℓ u) := rfl

/-- The elliptic locus and characteristic variety are disjoint in `Phase`. -/
theorem disjoint_ellipticSet_characteristicSet (m : ℝ) (A : Dist →ₗ[ℂ] Dist) :
    Disjoint (M.ellipticSet m A) (M.characteristicSet m A) :=
  Set.disjoint_left.mpr fun _ hne heq ↦ hne heq

/-- The elliptic locus and characteristic variety cover `Phase`. -/
theorem ellipticSet_union_characteristicSet (m : ℝ) (A : Dist →ₗ[ℂ] Dist) :
    M.ellipticSet m A ∪ M.characteristicSet m A = Set.univ :=
  Set.eq_univ_of_forall fun q ↦ ne_or_eq (M.principalSymbol m A q) 0

/-- Nonnegativity of the variable-order $\mathcal{X}^{s, \ell}$ graph seminorm. -/
theorem graphNorm_nonneg (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    0 ≤ M.graphNorm P s ℓ u :=
  apply_nonneg (M.graphNorm P s ℓ) u

/-- Variable-order $\mathrm{b}$-Sobolev bound $\|u\|_{H_{\mathrm{b}}^{s, \ell}} \le
\|u\|_{\mathcal{X}^{s, \ell}}$. -/
theorem bSobolevNorm_le_graphNorm (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    M.bSobolevNorm s ℓ u ≤ M.graphNorm P s ℓ u :=
  le_pairGraphSeminorm_left (M.bSobolevNorm s ℓ) P u

/-- Operator-output $\mathrm{b}$-Sobolev bound $\|P u\|_{H_{\mathrm{b}}^{s, \ell}} \le
\|u\|_{\mathcal{X}^{s, \ell}}$. -/
theorem op_bSobolevNorm_le_graphNorm (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    M.bSobolevNorm s ℓ (P u) ≤ M.graphNorm P s ℓ u :=
  le_pairGraphSeminorm_right (M.bSobolevNorm s ℓ) P u

/-- Subadditive upper bound $\|u\|_{\mathcal{X}^{s, \ell}} \le \|u\|_{H_{\mathrm{b}}^{s, \ell}} +
\|P u\|_{H_{\mathrm{b}}^{s, \ell}}$. -/
theorem graphNorm_le_add (P : Dist →ₗ[ℂ] Dist) (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    M.graphNorm P s ℓ u ≤ M.bSobolevNorm s ℓ u + M.bSobolevNorm s ℓ (P u) :=
  pairGraphSeminorm_le_add (M.bSobolevNorm s ℓ) P u

/-- The zero operator has identically vanishing order-$m$ principal symbol. -/
lemma principalSymbol_zero (m : ℝ) (q : Phase) : M.principalSymbol m 0 q = 0 := by
  simpa only [zero_smul, zero_mul] using M.principalSymbol_smul 0 (M.psiBOp m).zero_mem q

/-- Linearity of $\sigma_{\mathrm{b}, m}$ under operator subtraction on $\Psi_{\mathrm{b}}^m$. -/
lemma principalSymbol_sub {m : ℝ} {A B : Dist →ₗ[ℂ] Dist} (hA : A ∈ M.psiBOp m)
    (hB : B ∈ M.psiBOp m) (q : Phase) :
    M.principalSymbol m (A - B) q = M.principalSymbol m A q - M.principalSymbol m B q := by
  have hneg : -B = (-1 : ℂ) • B := (neg_one_smul ℂ B).symm
  rw [sub_eq_add_neg, M.principalSymbol_add hA ((M.psiBOp m).neg_mem hB) q, hneg,
    M.principalSymbol_smul (-1 : ℂ) hB q]
  ring

/-- Vanishing of the top-order $(m_1 + m_2)$ principal symbol of any commutator $[A, B]$ for
$A \in \Psi_{\mathrm{b}}^{m_1}$ and $B \in \Psi_{\mathrm{b}}^{m_2}$. -/
theorem principalSymbol_comm_top_eq_zero {m₁ m₂ : ℝ} {A B : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.psiBOp m₁) (hB : B ∈ M.psiBOp m₂) (q : Phase) :
    M.principalSymbol (m₁ + m₂) (A.comp B - B.comp A) q = 0 := by
  have hAB : A.comp B ∈ M.psiBOp (m₁ + m₂) := M.comp_mem_psiBOp hA hB
  have hBA : B.comp A ∈ M.psiBOp (m₁ + m₂) := by
    rw [add_comm]; exact M.comp_mem_psiBOp hB hA
  have hsymBA : M.principalSymbol (m₁ + m₂) (B.comp A) q =
      M.principalSymbol m₂ B q * M.principalSymbol m₁ A q := by
    simpa only [add_comm m₂ m₁] using M.principalSymbol_comp hB hA q
  rw [M.principalSymbol_sub hAB hBA q, M.principalSymbol_comp hA hB q, hsymBA, mul_comm, sub_self]

/-- The identity operator has empty boundary spectrum $\mathrm{spec}_{\mathrm{b}}(\mathrm{Id}) =
\emptyset$. -/
@[simp] theorem boundarySpectrum_id_eq_empty :
    M.boundarySpectrum LinearMap.id = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦
    hσ (by rw [M.mellinNormalOp_id σ]; exact Function.bijective_id)

/-- Subadditivity of the boundary spectrum under composition: $\mathrm{spec}_{\mathrm{b}}(A B)
\subseteq \mathrm{spec}_{\mathrm{b}}(A) \cup \mathrm{spec}_{\mathrm{b}}(B)$. -/
theorem boundarySpectrum_comp_subset {m₁ m₂ : ℝ} {A B : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.psiBOp m₁) (hB : B ∈ M.psiBOp m₂) :
    M.boundarySpectrum (A.comp B) ⊆ M.boundarySpectrum A ∪ M.boundarySpectrum B := by
  intro σ hσ
  rw [mem_boundarySpectrum_iff, M.mellinNormalOp_mul hA hB σ] at hσ
  by_contra hnot
  rw [Set.mem_union, mem_boundarySpectrum_iff, mem_boundarySpectrum_iff] at hnot
  push Not at hnot
  exact hσ (hnot.1.comp hnot.2)

/-- Adjoint conjugation symmetry of the boundary spectrum: $\overline{\sigma} \in
\mathrm{spec}_{\mathrm{b}}(A)$ if and only if $\sigma \in \mathrm{spec}_{\mathrm{b}}(A^*)$. -/
theorem mem_boundarySpectrum_conj_iff {m : ℝ} {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ M.psiBOp m)
    (σ : ℂ) :
    starRingEnd ℂ σ ∈ M.boundarySpectrum A ↔ σ ∈ M.boundarySpectrum (M.formalAdjoint A) := by
  rw [mem_boundarySpectrum_iff, mem_boundarySpectrum_iff, M.mellinNormalOp_formalAdjoint hA σ,
    M.bijective_bdryFormalAdjoint_iff]

/-- Variable-order to constant-order microlocal cutoff regularity: if $u \in H_{\mathrm{b}}^{s,
\ell}$ and $A \in \Psi_{\mathrm{b}}^0$ is microsupported in $\{s \ge m\}$, then $A u \in
H_{\mathrm{b}}^{m, \ell}$. -/
theorem memConstBSobolev_op_of_memBSobolev {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ M.psiBOp 0)
    {s : Phase → ℝ} {m ℓ : ℝ} (hms : ∀ q ∈ M.operatorMicrosupport A, m ≤ s q) {u : Dist}
    (hu : M.MemBSobolev s ℓ u) : M.MemConstBSobolev m ℓ (A u) := by
  rw [memConstBSobolev_iff, constBWavefrontSet_def, Set.eq_empty_iff_forall_notMem]
  intro q hq
  rcases M.bWavefrontSet_op_subset hA (constOrder m) ℓ u
      (by simpa only [sub_zero] using hq) with ⟨hq_wf, hq_ms⟩
  rw [memBSobolev_iff] at hu
  exact Set.notMem_empty q (hu ▸ M.mem_bWavefrontSet_mono le_rfl (hms q hq_ms) hq_wf)

/-- Constant-order weighted $\mathrm{b}$-Sobolev monotonicity in $(s_0, \ell)$. -/
theorem constBSobolevNorm_mono {s₁ s₂ ℓ₁ ℓ₂ : ℝ} (hs : s₁ ≤ s₂) (hℓ : ℓ₁ ≤ ℓ₂) (u : Dist) :
    M.constBSobolevNorm s₁ ℓ₁ u ≤ M.constBSobolevNorm s₂ ℓ₂ u :=
  M.bSobolevNorm_mono (fun _ ↦ hs) hℓ u

/-- Constant-order boundedness of $A \in \Psi_{\mathrm{b}}^m$ from $H_{\mathrm{b}}^{s_0, \ell}$ to
$H_{\mathrm{b}}^{s_0 - m, \ell}$. -/
theorem constBSobolevNorm_op_le {m : ℝ} {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ M.psiBOp m)
    (s₀ ℓ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Dist,
      M.constBSobolevNorm (s₀ - m) ℓ (A u) ≤ C * M.constBSobolevNorm s₀ ℓ u := by
  simpa only [constBSobolevNorm_apply, constOrder_def] using
    M.bSobolevNorm_op_le hA (constOrder s₀) ℓ

end MelroseOperations

end MelroseBCalculus

/-- Microlocal $\mathrm{b}$-elliptic parametrix regularity mixin on a `MelroseBCalculus`: for
every $A \in \Psi_{\mathrm{b}}^m$, $\mathrm{WF}_{\mathrm{b}}^{s, \ell}(u) \cap
\mathrm{ell}_{\mathrm{b}, m}(A) \subseteq \mathrm{WF}_{\mathrm{b}}^{s - m, \ell}(A u)$. -/
class MelroseMicrolocalEllipticRegularity {X Phase Dist BdryDist : Type*} [AddCommGroup Dist]
    [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) : Prop where
  /-- Microlocal $\mathrm{b}$-elliptic wavefront inclusion along `ellipticSet`. -/
  bWavefrontSet_inter_ellipticSet_subset :
    ∀ ⦃m : ℝ⦄ ⦃A : Dist →ₗ[ℂ] Dist⦄, A ∈ M.psiBOp m →
      ∀ (s : Phase → ℝ) (ℓ : ℝ) (u : Dist),
        M.bWavefrontSet s ℓ u ∩ M.ellipticSet m A ⊆
          M.bWavefrontSet (fun q ↦ s q - m) ℓ (A u)

/-- Weighted variable-order $\mathrm{b}$-Sobolev Rellich precompactness mixin on a
`MelroseBCalculus`: whenever $s' < s$ pointwise on `Phase` and $\ell' < \ell$, every
$\varepsilon > 0$ admits a finite $\varepsilon$-net in $H_{\mathrm{b}}^{s', \ell'}$ for the
$H_{\mathrm{b}}^{s, \ell}$ unit ball. -/
class MelroseRellichCompactness {X Phase Dist BdryDist : Type*} [AddCommGroup Dist]
    [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) : Prop where
  /-- Finite $\varepsilon$-net Rellich precompactness for variable-order unit balls. -/
  bSobolevNorm_rellich :
    ∀ ⦃s s' : Phase → ℝ⦄ ⦃ℓ ℓ' ε : ℝ⦄,
      (∀ q : Phase, s' q < s q) → ℓ' < ℓ → 0 < ε →
        ∃ F : Finset Dist, ∀ u : Dist, M.bSobolevNorm s ℓ u ≤ 1 →
          ∃ v ∈ F, M.bSobolevNorm s' ℓ' (u - v) < ε

/-- Quantitative constant-order microlocal $\mathrm{b}$-elliptic regularity mixin on a
`MelroseBCalculus`: whenever $A, G \in \Psi_{\mathrm{b}}^m$ satisfy $\mathrm{WF}_{\mathrm{b}}'(A)
\subseteq \mathrm{ell}_{\mathrm{b}, m}(G)$, for every radial order $s_0 \in \mathbb{R}$ and
boundary weight $\ell \in \mathbb{R}$ there exists $C \ge 0$ uniform in $u$ such that every
$u \in \mathrm{Dist}$ with $\mathrm{WF}_{\mathrm{b}}^{s_0 + m, \ell}(u) \cap
\mathrm{WF}_{\mathrm{b}}'(G) = \emptyset$ satisfies $\|A u\|_{H_{\mathrm{b}}^{s_0, \ell}} \le
C (\|G u\|_{H_{\mathrm{b}}^{s_0, \ell}} + \|u\|_{H_{\mathrm{b}}^{s_0, \ell}})$. -/
class QuantitativeMelroseEllipticRegularity {X Phase Dist BdryDist : Type*} [AddCommGroup Dist]
    [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) : Prop where
  /-- Uniform constant-order quantitative microlocal $\mathrm{b}$-elliptic estimate. -/
  bound :
    ∀ ⦃m : ℝ⦄ ⦃A G : Dist →ₗ[ℂ] Dist⦄, A ∈ M.psiBOp m → G ∈ M.psiBOp m →
      M.operatorMicrosupport A ⊆ M.ellipticSet m G →
      ∀ (s₀ ℓ : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Dist,
        Disjoint (M.constBWavefrontSet (s₀ + m) ℓ u) (M.operatorMicrosupport G) →
        M.constBSobolevNorm s₀ ℓ (A u) ≤
          C * (M.constBSobolevNorm s₀ ℓ (G u) + M.constBSobolevNorm s₀ ℓ u)

namespace MelroseBCalculus

section MelrosePillarTheorems

variable {X Phase Dist BdryDist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
  [AddCommGroup BdryDist] [Module ℂ BdryDist] (M : MelroseBCalculus X Phase Dist BdryDist)

/-- Microlocal $\mathrm{b}$-elliptic regularity: for $A \in \Psi_{\mathrm{b}}^m$, every point of
$\mathrm{WF}_{\mathrm{b}}^{s, \ell}(u)$ lies either in $\mathrm{WF}_{\mathrm{b}}^{s - m, \ell}(A
u)$ or in the characteristic variety $\Sigma_{\mathrm{b}, m}(A)$. -/
theorem bWavefrontSet_subset_union_charSet [MelroseMicrolocalEllipticRegularity M] {m : ℝ}
    {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ M.psiBOp m) (s : Phase → ℝ) (ℓ : ℝ) (u : Dist) :
    M.bWavefrontSet s ℓ u ⊆
      M.bWavefrontSet (fun q ↦ s q - m) ℓ (A u) ∪ M.characteristicSet m A := by
  intro q hq
  by_cases hchar : M.principalSymbol m A q = 0
  · exact Or.inr hchar
  · exact Or.inl
      (MelroseMicrolocalEllipticRegularity.bWavefrontSet_inter_ellipticSet_subset hA s ℓ u
        ⟨hq, hchar⟩)

/-- Global $\mathrm{b}$-elliptic regularity: if $A \in \Psi_{\mathrm{b}}^m$ has empty
characteristic variety $\Sigma_{\mathrm{b}, m}(A) = \emptyset$ and $A u \in H_{\mathrm{b}}^{s - m,
\ell}$, then $u \in H_{\mathrm{b}}^{s, \ell}$. -/
theorem memBSobolev_of_op_of_characteristicSet_eq_empty [MelroseMicrolocalEllipticRegularity M]
    {m : ℝ} {A : Dist →ₗ[ℂ] Dist} (hA : A ∈ M.psiBOp m)
    (hell : M.characteristicSet m A = ∅) {s : Phase → ℝ} {ℓ : ℝ} {u : Dist}
    (hAu : M.MemBSobolev (fun q ↦ s q - m) ℓ (A u)) : M.MemBSobolev s ℓ u := by
  rw [memBSobolev_iff] at hAu ⊢
  refine Set.eq_empty_of_subset (M.bWavefrontSet_subset_union_charSet hA s ℓ u) ?_
  rw [hAu, hell, Set.empty_union]

/-- Constant-order Rellich precompactness: whenever $s_0' < s_0$ and $\ell' < \ell$, every
$\varepsilon > 0$ admits a finite $\varepsilon$-net in $H_{\mathrm{b}}^{s_0', \ell'}$ for the
$H_{\mathrm{b}}^{s_0, \ell}$ unit ball. -/
theorem constBSobolevNorm_rellich [MelroseRellichCompactness M] {s₀ s₀' ℓ ℓ' ε : ℝ}
    (hs : s₀' < s₀) (hℓ : ℓ' < ℓ) (hε : 0 < ε) :
    ∃ F : Finset Dist, ∀ u : Dist, M.constBSobolevNorm s₀ ℓ u ≤ 1 →
      ∃ v ∈ F, M.constBSobolevNorm s₀' ℓ' (u - v) < ε :=
  MelroseRellichCompactness.bSobolevNorm_rellich (fun _ ↦ hs) hℓ hε

/-- Arbitrary-radius Rellich precompactness: for every radius $R > 0$, whenever $s' < s$ pointwise
and $\ell' < \ell$, the ball $\{u \mid \|u\|_{H_{\mathrm{b}}^{s, \ell}} \le R\}$ admits a finite
$\varepsilon$-net in $H_{\mathrm{b}}^{s', \ell'}$ for every $\varepsilon > 0$. -/
theorem bSobolevNorm_rellich_of_pos_radius [MelroseRellichCompactness M] {s s' : Phase → ℝ}
    {ℓ ℓ' R ε : ℝ} (hs : ∀ q : Phase, s' q < s q) (hℓ : ℓ' < ℓ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ F : Finset Dist, ∀ u : Dist, M.bSobolevNorm s ℓ u ≤ R →
      ∃ v ∈ F, M.bSobolevNorm s' ℓ' (u - v) < ε := by
  classical
  obtain ⟨F₀, hF₀⟩ := MelroseRellichCompactness.bSobolevNorm_rellich (M := M) hs hℓ (div_pos hε hR)
  refine ⟨F₀.image (fun v ↦ (R : ℂ) • v), fun u hu ↦ ?_⟩
  have hscale : M.bSobolevNorm s ℓ ((R : ℂ)⁻¹ • u) ≤ 1 := by
    rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (inv_mul_le_iff₀ hR).mpr (by linarith)
  obtain ⟨v, hv, hdist⟩ := hF₀ ((R : ℂ)⁻¹ • u) hscale
  refine ⟨(R : ℂ) • v, Finset.mem_image_of_mem _ hv, ?_⟩
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hu_eq : u - (R : ℂ) • v = (R : ℂ) • ((R : ℂ)⁻¹ • u - v) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hRne, one_smul]
  rw [hu_eq, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact (lt_div_iff₀' hR).mp hdist

/-- Zero-base-order specialization ($s_0 = 0$) of quantitative microlocal $\mathrm{b}$-elliptic
regularity: for $A, G \in \Psi_{\mathrm{b}}^s$ with $\mathrm{WF}_{\mathrm{b}}'(A) \subseteq
\mathrm{ell}_{\mathrm{b}, s}(G)$ and weight $\ell \in \mathbb{R}$, $\|A u\|_{H_{\mathrm{b}}^{0,
\ell}} \le C (\|G u\|_{H_{\mathrm{b}}^{0, \ell}} + \|u\|_{H_{\mathrm{b}}^{0, \ell}})$ uniformly on
all $u$ satisfying $\mathrm{WF}_{\mathrm{b}}^{s, \ell}(u) \cap \mathrm{WF}_{\mathrm{b}}'(G) =
\emptyset$. -/
theorem zeroOrder_elliptic_bound [QuantitativeMelroseEllipticRegularity M] {s : ℝ}
    {A G : Dist →ₗ[ℂ] Dist} (hA : A ∈ M.psiBOp s) (hG : G ∈ M.psiBOp s)
    (hsub : M.operatorMicrosupport A ⊆ M.ellipticSet s G) (ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Dist,
      Disjoint (M.constBWavefrontSet s ℓ u) (M.operatorMicrosupport G) →
      M.constBSobolevNorm 0 ℓ (A u) ≤
        C * (M.constBSobolevNorm 0 ℓ (G u) + M.constBSobolevNorm 0 ℓ u) := by
  rcases QuantitativeMelroseEllipticRegularity.bound (M := M) hA hG hsub 0 ℓ with ⟨C, hC, hb⟩
  refine ⟨C, hC, fun u hdisj ↦ hb u ?_⟩
  rwa [zero_add]

end MelrosePillarTheorems

end MelroseBCalculus

/-- Bundled semiclassical boundary $\mathrm{b}$-pseudodifferential calculus on $(0, h_0)$ ($h_0 >
0$) over a base carrier `X`, phase-space carrier `Phase`, and complex distribution module `Dist`:
packages the order-filtered $h$-dependent operator-family submodules $\Psi_{\mathrm{b}, h}^m$,
scalar-symbol submodules, semiclassical principal symbols, $\mathrm{b}$-Poisson bracket,
semiclassical operator microsupport, variable-order semiclassical $\mathrm{b}$-Sobolev seminorms,
and fixed-$h$ $\mathrm{b}$-wavefront sets together with their $O(h)$ commutator, uniform $O(1)$
boundedness, and microlocality laws. -/
@[ext, grind ext]
structure SemiclassicalBCalculus (X Phase Dist : Type*) [AddCommGroup Dist] [Module ℂ Dist] where
  /-- Upper Planck scale threshold $h_0 > 0$ for the semiclassical interval $(0, h_0)$. -/
  hMax : ℝ
  /-- Base projection map $\pi_{\mathrm{b}, h} : \mathrm{Phase} \to X$. -/
  baseProj : Phase → X
  /-- Boundary defining function $x_{\mathrm{b}} : X \to \mathbb{R}$. -/
  boundaryDefFun : X → ℝ
  /-- Order-filtered $h$-dependent operator submodules $\Psi_{\mathrm{b}, h}^m$. -/
  psiBhOp : ℝ → Submodule ℂ (ℝ → (Dist →ₗ[ℂ] Dist))
  /-- Scalar-principal-symbol operator submodules indexed by $m \in \mathbb{R}$. -/
  scalarSymbolOps : ℝ → Submodule ℂ (ℝ → (Dist →ₗ[ℂ] Dist))
  /-- Semiclassical principal-symbol map $\sigma_{\mathrm{b}, h, m}(A)$ on `Phase`. -/
  principalSymbol : ℝ → (ℝ → (Dist →ₗ[ℂ] Dist)) → Phase → ℂ
  /-- Semiclassical $\mathrm{b}$-Poisson bracket $\{p, q\}_{\mathrm{b}, h}$ on scalar symbols. -/
  bPoissonBracket : (Phase → ℂ) → (Phase → ℂ) → Phase → ℂ
  /-- Semiclassical operator microsupport $\mathrm{WF}_{\mathrm{b}, h}'(A)$ in `Phase`. -/
  operatorMicrosupport : (ℝ → (Dist →ₗ[ℂ] Dist)) → Set Phase
  /-- Semiclassical variable-order $\mathrm{b}$-Sobolev seminorm on `Dist`. -/
  bSobolevNorm : ℝ → (Phase → ℝ) → Seminorm ℂ Dist
  /-- Fixed-$h$ variable-order $\mathrm{b}$-wavefront set $\mathrm{WF}_{\mathrm{b}}^s(u)$. -/
  bWavefrontSet : (Phase → ℝ) → Dist → Set Phase
  /-- Positivity $h_0 > 0$ of the upper Planck threshold. -/
  hMax_pos : 0 < hMax
  /-- Nonnegativity $x_{\mathrm{b}}(x) \ge 0$ of the boundary defining function on `X`. -/
  boundaryDefFun_nonneg : ∀ x : X, 0 ≤ boundaryDefFun x
  /-- Membership of the constant identity family in $\Psi_{\mathrm{b}, h}^0$. -/
  id_mem_psiBhOp : (fun _ ↦ LinearMap.id) ∈ psiBhOp 0
  /-- Order monotonicity $\Psi_{\mathrm{b}, h}^m \le \Psi_{\mathrm{b}, h}^{m'}$ for $m \le m'$. -/
  psiBhOp_mono : ∀ ⦃m m' : ℝ⦄, m ≤ m' → psiBhOp m ≤ psiBhOp m'
  /-- Graded closure of $\Psi_{\mathrm{b}, h}$ under pointwise operator composition. -/
  comp_mem_psiBhOp : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
    A ∈ psiBhOp m₁ → B ∈ psiBhOp m₂ → (fun h ↦ (A h).comp (B h)) ∈ psiBhOp (m₁ + m₂)
  /-- Inclusion of scalar-symbol submodules in $\Psi_{\mathrm{b}, h}^m$. -/
  scalarSymbolOps_le_psiBhOp : ∀ m : ℝ, scalarSymbolOps m ≤ psiBhOp m
  /-- Unit semiclassical principal symbol $\sigma_{\mathrm{b}, h, 0}(\mathrm{Id}) \equiv 1$. -/
  principalSymbol_id : ∀ q : Phase, principalSymbol 0 (fun _ ↦ LinearMap.id) q = 1
  /-- Multiplicativity of semiclassical principal symbols under composition. -/
  principalSymbol_comp : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
    A ∈ psiBhOp m₁ → B ∈ psiBhOp m₂ → ∀ q : Phase,
      principalSymbol (m₁ + m₂) (fun h ↦ (A h).comp (B h)) q =
        principalSymbol m₁ A q * principalSymbol m₂ B q
  /-- Semiclassical $O(h)$ scalar commutator factorization and Poisson-bracket symbol law. -/
  scalar_commutator : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
    A ∈ scalarSymbolOps m₁ → B ∈ scalarSymbolOps m₂ →
      ∃ C ∈ psiBhOp (m₁ + m₂ - 1),
        (∀ h ∈ Set.Ioo 0 hMax, (A h).comp (B h) - (B h).comp (A h) = (h : ℂ) • C h) ∧
        ∀ q : Phase, Complex.I * principalSymbol (m₁ + m₂ - 1) C q =
          bPoissonBracket (principalSymbol m₁ A) (principalSymbol m₂ B) q
  /-- Submultiplicativity of semiclassical operator microsupport under composition. -/
  operatorMicrosupport_comp_subset : ∀ ⦃m₁ m₂ : ℝ⦄ ⦃A B : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
    A ∈ psiBhOp m₁ → B ∈ psiBhOp m₂ →
      operatorMicrosupport (fun h ↦ (A h).comp (B h)) ⊆
        operatorMicrosupport A ∩ operatorMicrosupport B
  /-- Order monotonicity of semiclassical $\mathrm{b}$-Sobolev seminorms on $(0, h_0)$. -/
  bSobolevNorm_mono : ∀ ⦃h : ℝ⦄, h ∈ Set.Ioo 0 hMax → ∀ ⦃s₁ s₂ : Phase → ℝ⦄,
    (∀ q : Phase, s₁ q ≤ s₂ q) → bSobolevNorm h s₁ ≤ bSobolevNorm h s₂
  /-- Uniform $O(1)$ boundedness of $A \in \Psi_{\mathrm{b}, h}^m$ across $h \in (0, h_0)$. -/
  bSobolevNorm_op_le : ∀ ⦃m : ℝ⦄ ⦃A : ℝ → (Dist →ₗ[ℂ] Dist)⦄, A ∈ psiBhOp m →
    ∀ s : Phase → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 hMax, ∀ u : Dist,
      bSobolevNorm h (fun q ↦ s q - m) (A h u) ≤ C * bSobolevNorm h s u
  /-- Vanishing $\mathrm{WF}_{\mathrm{b}}^s(0) = \emptyset$ of the zero wavefront set. -/
  bWavefrontSet_zero : ∀ s : Phase → ℝ, bWavefrontSet s 0 = ∅
  /-- Pointwise order monotonicity of the semiclassical `bWavefrontSet`. -/
  mem_bWavefrontSet_mono : ∀ ⦃s₁ s₂ : Phase → ℝ⦄ ⦃q : Phase⦄, s₁ q ≤ s₂ q →
    ∀ ⦃u : Dist⦄, q ∈ bWavefrontSet s₁ u → q ∈ bWavefrontSet s₂ u
  /-- Semiclassical microlocality of $A \in \Psi_{\mathrm{b}, h}^m$ on $(0, h_0)$. -/
  bWavefrontSet_op_subset : ∀ ⦃m : ℝ⦄ ⦃A : ℝ → (Dist →ₗ[ℂ] Dist)⦄, A ∈ psiBhOp m →
    ∀ ⦃h : ℝ⦄, h ∈ Set.Ioo 0 hMax → ∀ (s : Phase → ℝ) (u : Dist),
      bWavefrontSet (fun q ↦ s q - m) (A h u) ⊆ bWavefrontSet s u ∩ operatorMicrosupport A

namespace SemiclassicalBCalculus

section SemiclassicalOperations

variable {X Phase Dist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
  (S : SemiclassicalBCalculus X Phase Dist)

/-- Nonnegativity of the boundary defining function pulled back along `baseProj`. -/
lemma boundaryDefFun_baseProj_nonneg (q : Phase) :
    0 ≤ S.boundaryDefFun (S.baseProj q) :=
  S.boundaryDefFun_nonneg (S.baseProj q)

/-- Nonnegativity of semiclassical variable-order $\mathrm{b}$-Sobolev seminorms. -/
theorem bSobolevNorm_nonneg (h : ℝ) (s : Phase → ℝ) (u : Dist) :
    0 ≤ S.bSobolevNorm h s u :=
  apply_nonneg (S.bSobolevNorm h s) u

/-- Constant-order $\mathrm{b}$-wavefront set $\mathrm{WF}_{\mathrm{b}}^{s_0}(u) \subseteq
\mathrm{Phase}$ in a semiclassical $\mathrm{b}$-calculus. -/
def constBWavefrontSet (s₀ : ℝ) (u : Dist) : Set Phase := S.bWavefrontSet (fun _ ↦ s₀) u

/-- Membership characterization of the constant-order semiclassical $\mathrm{b}$-wavefront set
`constBWavefrontSet`. -/
@[simp, grind =] lemma mem_constBWavefrontSet_iff (s₀ : ℝ) (u : Dist) (q : Phase) :
    q ∈ S.constBWavefrontSet s₀ u ↔ q ∈ S.bWavefrontSet (fun _ ↦ s₀) u := Iff.rfl

/-- Definitional formula for `SemiclassicalBCalculus.constBWavefrontSet`. -/
lemma constBWavefrontSet_def (s₀ : ℝ) (u : Dist) :
    S.constBWavefrontSet s₀ u = S.bWavefrontSet (fun _ ↦ s₀) u := rfl

/-- Variable-order Sobolev membership $u \in H^s$, characterized by
$\mathrm{WF}_{\mathrm{b}}^s(u) = \emptyset$. -/
def MemBSobolev (s : Phase → ℝ) (u : Dist) : Prop := S.bWavefrontSet s u = ∅

/-- Characterization of semiclassical variable-order Sobolev membership `MemBSobolev` by emptiness
of `bWavefrontSet`. -/
@[simp, grind =] lemma memBSobolev_iff (s : Phase → ℝ) (u : Dist) :
    S.MemBSobolev s u ↔ S.bWavefrontSet s u = ∅ := Iff.rfl

/-- Definitional equality for `SemiclassicalBCalculus.MemBSobolev`. -/
lemma memBSobolev_def (s : Phase → ℝ) (u : Dist) :
    S.MemBSobolev s u = (S.bWavefrontSet s u = ∅) := rfl

/-- Constant-order Sobolev membership $u \in H^{s_0}$, characterized by
$\mathrm{WF}_{\mathrm{b}}^{s_0}(u) = \emptyset$. -/
def MemConstBSobolev (s₀ : ℝ) (u : Dist) : Prop := S.constBWavefrontSet s₀ u = ∅

/-- Characterization of semiclassical constant-order Sobolev membership `MemConstBSobolev` by
emptiness of `constBWavefrontSet`. -/
@[simp, grind =] lemma memConstBSobolev_iff (s₀ : ℝ) (u : Dist) :
    S.MemConstBSobolev s₀ u ↔ S.constBWavefrontSet s₀ u = ∅ := Iff.rfl

/-- Definitional equality for `SemiclassicalBCalculus.MemConstBSobolev`. -/
lemma memConstBSobolev_def (s₀ : ℝ) (u : Dist) :
    S.MemConstBSobolev s₀ u = (S.constBWavefrontSet s₀ u = ∅) := rfl

/-- Semiclassical elliptic locus $\mathrm{ell}_{\mathrm{b}, h, m}(A) = \{q \in \mathrm{Phase} \mid
\sigma_{\mathrm{b}, h, m}(A)(q) \ne 0\}$. -/
def ellipticSet (m : ℝ) (A : ℝ → (Dist →ₗ[ℂ] Dist)) : Set Phase :=
  {q : Phase | S.principalSymbol m A q ≠ 0}

/-- Membership characterization of the semiclassical elliptic locus
$\mathrm{ell}_{\mathrm{b}, h, m}(A)$: $q \in \mathrm{ell}_{\mathrm{b}, h, m}(A)$ if and only
if $\sigma_{\mathrm{b}, h, m}(A)(q) \ne 0$. -/
@[simp, grind =] lemma mem_ellipticSet_iff (m : ℝ) (A : ℝ → (Dist →ₗ[ℂ] Dist)) (q : Phase) :
    q ∈ S.ellipticSet m A ↔ S.principalSymbol m A q ≠ 0 := Iff.rfl

/-- Definitional set formula for `SemiclassicalBCalculus.ellipticSet`. -/
lemma ellipticSet_def (m : ℝ) (A : ℝ → (Dist →ₗ[ℂ] Dist)) :
    S.ellipticSet m A = {q : Phase | S.principalSymbol m A q ≠ 0} := rfl

/-- Semiclassical characteristic variety $\Sigma_{\mathrm{b}, h, m}(A) = \{q \in \mathrm{Phase}
\mid \sigma_{\mathrm{b}, h, m}(A)(q) = 0\}$. -/
def characteristicSet (m : ℝ) (A : ℝ → (Dist →ₗ[ℂ] Dist)) : Set Phase :=
  {q : Phase | S.principalSymbol m A q = 0}

/-- Membership characterization of the semiclassical characteristic variety
$\Sigma_{\mathrm{b}, h, m}(A)$: $q \in \Sigma_{\mathrm{b}, h, m}(A)$ if and only if
$\sigma_{\mathrm{b}, h, m}(A)(q) = 0$. -/
@[simp, grind =] lemma mem_characteristicSet_iff (m : ℝ) (A : ℝ → (Dist →ₗ[ℂ] Dist)) (q : Phase) :
    q ∈ S.characteristicSet m A ↔ S.principalSymbol m A q = 0 := Iff.rfl

/-- Definitional set formula for `SemiclassicalBCalculus.characteristicSet`. -/
lemma characteristicSet_def (m : ℝ) (A : ℝ → (Dist →ₗ[ℂ] Dist)) :
    S.characteristicSet m A = {q : Phase | S.principalSymbol m A q = 0} := rfl

/-- Squared semiclassical variable-order $\mathcal{X}_h^s$ graph functional
$\|u\|_{H_{\mathrm{b}, h}^s}^2 + \|P_h u\|_{H_{\mathrm{b}, h}^s}^2$. -/
def graphNormSq (P : ℝ → (Dist →ₗ[ℂ] Dist)) (h : ℝ) (s : Phase → ℝ) (u : Dist) : ℝ :=
  S.bSobolevNorm h s u ^ 2 + S.bSobolevNorm h s (P h u) ^ 2

/-- Pointwise evaluation of the squared semiclassical $\mathcal{X}_h^s$ graph functional
`graphNormSq`. -/
@[simp, grind =] lemma graphNormSq_apply (P : ℝ → (Dist →ₗ[ℂ] Dist)) (h : ℝ) (s : Phase → ℝ)
    (u : Dist) :
    S.graphNormSq P h s u = S.bSobolevNorm h s u ^ 2 + S.bSobolevNorm h s (P h u) ^ 2 := rfl

/-- Definitional function-level formula for `SemiclassicalBCalculus.graphNormSq`. -/
lemma graphNormSq_def (P : ℝ → (Dist →ₗ[ℂ] Dist)) (h : ℝ) (s : Phase → ℝ) :
    S.graphNormSq P h s = fun u ↦ S.bSobolevNorm h s u ^ 2 + S.bSobolevNorm h s (P h u) ^ 2 := rfl

/-- Semiclassical variable-order $\mathcal{X}_h^s$ operator graph seminorm
$\sqrt{\|u\|_{H_{\mathrm{b}, h}^s}^2 + \|P_h u\|_{H_{\mathrm{b}, h}^s}^2}$ as a bundled
$\mathbb{C}$-seminorm on `Dist`. -/
noncomputable def graphNorm (P : ℝ → (Dist →ₗ[ℂ] Dist)) (h : ℝ) (s : Phase → ℝ) :
    Seminorm ℂ Dist :=
  pairGraphSeminorm (S.bSobolevNorm h s) (P h)

/-- Pointwise evaluation of the semiclassical $\mathcal{X}_h^s$ graph seminorm `graphNorm`. -/
@[simp, grind =] lemma graphNorm_apply (P : ℝ → (Dist →ₗ[ℂ] Dist)) (h : ℝ) (s : Phase → ℝ)
    (u : Dist) : S.graphNorm P h s u = Real.sqrt (S.graphNormSq P h s u) := rfl

/-- Definitional function-level formula for `SemiclassicalBCalculus.graphNorm`. -/
lemma graphNorm_def (P : ℝ → (Dist →ₗ[ℂ] Dist)) (h : ℝ) (s : Phase → ℝ) :
    ⇑(S.graphNorm P h s) = fun u ↦ Real.sqrt (S.graphNormSq P h s u) := rfl

/-- Disjointness of the semiclassical elliptic locus and characteristic variety. -/
theorem disjoint_ellipticSet_characteristicSet (m : ℝ) (A : ℝ → (Dist →ₗ[ℂ] Dist)) :
    Disjoint (S.ellipticSet m A) (S.characteristicSet m A) :=
  Set.disjoint_left.mpr fun _ hne heq ↦ hne heq

/-- The semiclassical elliptic locus and characteristic variety cover `Phase`. -/
theorem ellipticSet_union_characteristicSet (m : ℝ) (A : ℝ → (Dist →ₗ[ℂ] Dist)) :
    S.ellipticSet m A ∪ S.characteristicSet m A = Set.univ :=
  Set.eq_univ_of_forall fun q ↦ ne_or_eq (S.principalSymbol m A q) 0

/-- Semiclassical Sobolev bound $\|u\|_{H_{\mathrm{b}, h}^s} \le \|u\|_{\mathcal{X}_h^s}$. -/
theorem bSobolevNorm_le_graphNorm (P : ℝ → (Dist →ₗ[ℂ] Dist)) (h : ℝ) (s : Phase → ℝ) (u : Dist) :
    S.bSobolevNorm h s u ≤ S.graphNorm P h s u :=
  le_pairGraphSeminorm_left (S.bSobolevNorm h s) (P h) u

/-- Semiclassical operator-output bound $\|P_h u\|_{H_{\mathrm{b}, h}^s} \le
\|u\|_{\mathcal{X}_h^s}$. -/
theorem op_bSobolevNorm_le_graphNorm (P : ℝ → (Dist →ₗ[ℂ] Dist)) (h : ℝ) (s : Phase → ℝ)
    (u : Dist) : S.bSobolevNorm h s (P h u) ≤ S.graphNorm P h s u :=
  le_pairGraphSeminorm_right (S.bSobolevNorm h s) (P h) u

/-- Subadditive upper bound $\|u\|_{\mathcal{X}_h^s} \le \|u\|_{H_{\mathrm{b}, h}^s} +
\|P_h u\|_{H_{\mathrm{b}, h}^s}$. -/
theorem graphNorm_le_add (P : ℝ → (Dist →ₗ[ℂ] Dist)) (h : ℝ) (s : Phase → ℝ) (u : Dist) :
    S.graphNorm P h s u ≤ S.bSobolevNorm h s u + S.bSobolevNorm h s (P h u) :=
  pairGraphSeminorm_le_add (S.bSobolevNorm h s) (P h) u

/-- Variable-order to constant-order microlocal cutoff regularity in a semiclassical
$\mathrm{b}$-calculus: if $u \in H^s$ and $A \in \Psi_{\mathrm{b}, h}^0$ is microsupported in
$\{s \ge m\}$, then $A_h u \in H^m$ for every $h \in (0, h_0)$. -/
theorem memConstBSobolev_op_of_memBSobolev {A : ℝ → (Dist →ₗ[ℂ] Dist)} (hA : A ∈ S.psiBhOp 0)
    {h : ℝ} (hh : h ∈ Set.Ioo 0 S.hMax) {s : Phase → ℝ} {m : ℝ}
    (hms : ∀ q ∈ S.operatorMicrosupport A, m ≤ s q) {u : Dist} (hu : S.MemBSobolev s u) :
    S.MemConstBSobolev m (A h u) := by
  rw [memConstBSobolev_iff, constBWavefrontSet_def, Set.eq_empty_iff_forall_notMem]
  intro q hq
  rcases S.bWavefrontSet_op_subset hA hh (fun _ ↦ m) u
      (by simpa only [sub_zero] using hq) with ⟨hq_wf, hq_ms⟩
  rw [memBSobolev_iff] at hu
  exact Set.notMem_empty q (hu ▸ S.mem_bWavefrontSet_mono (hms q hq_ms) hq_wf)

end SemiclassicalOperations

end SemiclassicalBCalculus

/-- Arbitrary-order $O(h^K)$ semiclassical microlocal elliptic regularity mixin on a
`SemiclassicalBCalculus`: whenever $A_h, G_h \in \Psi_{\mathrm{b}, h}^0$ satisfy
$\mathrm{WF}_{\mathrm{b}, h}'(A_h) \subseteq \mathrm{ell}_{\mathrm{b}, h, 0}(G_h)$, for every
variable order $s$, $K \in \mathbb{N}$, and $N \in \mathbb{R}$ there exists $C \ge 0$ such that
$\|A_h u\|_{H_{\mathrm{b}, h}^s} \le C \|G_h u\|_{H_{\mathrm{b}, h}^s} + C h^K
\|u\|_{H_{\mathrm{b}, h}^{-N}}$ on $(0, h_0)$. -/
class SemiclassicalEllipticRegularity {X Phase Dist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
    (S : SemiclassicalBCalculus X Phase Dist) : Prop where
  /-- Arbitrary-order $O(h^K)$ semiclassical microlocal elliptic estimate on $(0, h_0)$. -/
  elliptic_regularity :
    ∀ ⦃A G : ℝ → (Dist →ₗ[ℂ] Dist)⦄, A ∈ S.psiBhOp 0 → G ∈ S.psiBhOp 0 →
      S.operatorMicrosupport A ⊆ S.ellipticSet 0 G →
      ∀ (s : Phase → ℝ) (K : ℕ) (N : ℝ),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
          S.bSobolevNorm h s (A h u) ≤ C * S.bSobolevNorm h s (G h u) +
            C * h ^ K * S.bSobolevNorm h (fun _ ↦ -N) u

/-- Global semiclassical elliptic a priori bound: if $G \in \Psi_{\mathrm{b}, h}^0$ is everywhere
elliptic ($\mathrm{ell}_{\mathrm{b}, h, 0}(G) = \mathrm{Set.univ}$), then for every $s$,
$K \in \mathbb{N}$, and $N \in \mathbb{R}$ there exists $C \ge 0$ such that
$\|u\|_{H_{\mathrm{b}, h}^s} \le C \|G_h u\|_{H_{\mathrm{b}, h}^s} + C h^K
\|u\|_{H_{\mathrm{b}, h}^{-N}}$ on $(0, h_0)$. -/
theorem SemiclassicalBCalculus.global_elliptic_bound {X Phase Dist : Type*} [AddCommGroup Dist]
    [Module ℂ Dist] (S : SemiclassicalBCalculus X Phase Dist) [SemiclassicalEllipticRegularity S]
    {G : ℝ → (Dist →ₗ[ℂ] Dist)} (hG : G ∈ S.psiBhOp 0) (hell : S.ellipticSet 0 G = Set.univ)
    (s : Phase → ℝ) (K : ℕ) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
      S.bSobolevNorm h s u ≤ C * S.bSobolevNorm h s (G h u) +
        C * h ^ K * S.bSobolevNorm h (fun _ ↦ -N) u := by
  have hsub : S.operatorMicrosupport (fun _ ↦ LinearMap.id) ⊆ S.ellipticSet 0 G := by
    rw [hell]; exact Set.subset_univ _
  simpa only [LinearMap.id_apply] using
    SemiclassicalEllipticRegularity.elliptic_regularity S.id_mem_psiBhOp hG hsub s K N

end Microlocal
