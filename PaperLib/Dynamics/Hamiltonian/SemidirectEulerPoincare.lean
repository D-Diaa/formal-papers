module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Semidirect-Product Euler--Poincar\'e and Lie--Poisson Mechanics

Universe-polymorphic algebraic and calculus framework for semidirect-product Euler--Poincar\'e
reduction and Lie--Poisson Hamiltonian mechanics with advected quantities over $\mathbb{R}$, under
standard Lean axioms.

## Main declarations

- **Duality pairings**: `Dynamics.SemidirectEulerPoincare.DualityPairing`,
  `Dynamics.SemidirectEulerPoincare.DualityPairing.IsNonDegenerate`,
  `Dynamics.SemidirectEulerPoincare.DualityPairing.swap`.
- **Adjoint and coadjoint actions**: `Dynamics.SemidirectEulerPoincare.ad`,
  `Dynamics.SemidirectEulerPoincare.CoadjointAction`,
  `Dynamics.SemidirectEulerPoincare.CoadjointAction.unique_of_isNonDegenerate`,
  `Dynamics.SemidirectEulerPoincare.CoadjointAction.adStar_pair_self`,
  `Dynamics.SemidirectEulerPoincare.CoadjointAction.adStar_pair_skew`,
  `Dynamics.SemidirectEulerPoincare.CoadjointAction.adStar_lie_of_isNonDegenerate`.
- **Infinitesimal actions and diamond operator**:
  `Dynamics.SemidirectEulerPoincare.InfinitesimalAction`,
  `Dynamics.SemidirectEulerPoincare.CoadjointAction.toInfinitesimalAction`,
  `Dynamics.SemidirectEulerPoincare.DiamondPairing`,
  `Dynamics.SemidirectEulerPoincare.DiamondPairing.unique_of_isNonDegenerate`,
  `Dynamics.SemidirectEulerPoincare.DiamondPairing.noether_conservation_iff`,
  `Dynamics.SemidirectEulerPoincare.DiamondPairing.noether_isotropy_iff`,
  `Dynamics.SemidirectEulerPoincare.DiamondPairing.momentumMap`,
  `Dynamics.SemidirectEulerPoincare.DiamondPairing.adStar_momentumMap_pair`,
  `Dynamics.SemidirectEulerPoincare.DiamondPairing.adStar_momentumMap_of_dual`.
- **Semidirect Euler--Poincar\'e equations, curve predicates, and Lie--Poisson brackets**:
  `Dynamics.SemidirectEulerPoincare.IsRightEulerPoincareAt`,
  `Dynamics.SemidirectEulerPoincare.IsLeftEulerPoincareAt`,
  `Dynamics.SemidirectEulerPoincare.IsAdvectedAt`,
  `Dynamics.SemidirectEulerPoincare.IsRightEulerPoincareCurve`,
  `Dynamics.SemidirectEulerPoincare.IsLeftEulerPoincareCurve`,
  `Dynamics.SemidirectEulerPoincare.IsAdvectedCurve`,
  `Dynamics.SemidirectEulerPoincare.semidirectLiePoissonBracket`,
  `Dynamics.SemidirectEulerPoincare.semidirectLiePoissonBracketPlus`,
  `Dynamics.SemidirectEulerPoincare.liePoissonPlus_evolution_of_isRightEulerPoincareAt`,
  `Dynamics.SemidirectEulerPoincare.liePoisson_evolution_of_isLeftEulerPoincareAt`,
  `Dynamics.SemidirectEulerPoincare.liePoisson_evolution_of_isRightEulerPoincareAt`,
  `Dynamics.SemidirectEulerPoincare.liePoissonPlus_evolution_of_eulerPoincare`,
  `Dynamics.SemidirectEulerPoincare.liePoisson_evolution_of_leftEulerPoincare`,
  `Dynamics.SemidirectEulerPoincare.liePoisson_evolution_of_eulerPoincare`.
- **Heavy top witness on $\mathbb{R}^3$**:
  `Dynamics.SemidirectEulerPoincare.euclideanDotPairing`,
  `Dynamics.SemidirectEulerPoincare.euclideanDotPairing_isNonDegenerate`,
  `Dynamics.SemidirectEulerPoincare.heavyTopCoadjoint`,
  `Dynamics.SemidirectEulerPoincare.heavyTopInfinitesimalAction`,
  `Dynamics.SemidirectEulerPoincare.heavyTopDiamond`,
  `Dynamics.SemidirectEulerPoincare.heavyTopDiamond_basis_witness`,
  `Dynamics.SemidirectEulerPoincare.heavyTopDiamond_basis_witness_ne_zero`,
  `Dynamics.SemidirectEulerPoincare.heavyTop_exists_nondegenerate_witness`,
  `Dynamics.SemidirectEulerPoincare.heavyTop_exists_nontrivial_solution`.
-/

public section

open Matrix

namespace Dynamics.SemidirectEulerPoincare

universe u v w z

/-! ### 1. Bilinear Duality Pairings -/

section Duality

/-- A real bilinear duality pairing $\langle \cdot, \cdot \rangle \colon D \times P \to \mathbb{R}$
between real vector spaces $D$ and $P$. -/
structure DualityPairing (D : Type u) (P : Type v)
    [AddCommGroup D] [Module ℝ D] [AddCommGroup P] [Module ℝ P] where
  /-- The underlying $\mathbb{R}$-bilinear pairing map
  $D \to_{\mathbb{R}} P \to_{\mathbb{R}} \mathbb{R}$. -/
  pair : D →ₗ[ℝ] P →ₗ[ℝ] ℝ

variable {D : Type u} {P : Type v}
  [AddCommGroup D] [Module ℝ D] [AddCommGroup P] [Module ℝ P]

@[ext]
theorem DualityPairing.ext {p₁ p₂ : DualityPairing D P}
    (h : ∀ (d : D) (p : P), p₁.pair d p = p₂.pair d p) : p₁ = p₂ := by
  cases p₁; cases p₂; congr 1; ext d p; exact h d p

theorem DualityPairing.pair_zero_left (pg : DualityPairing D P) (p : P) :
    pg.pair 0 p = 0 := by simp

@[simp]
theorem DualityPairing.pair_zero_right (pg : DualityPairing D P) (d : D) :
    pg.pair d 0 = 0 := by simp

theorem DualityPairing.pair_add_left (pg : DualityPairing D P) (d₁ d₂ : D) (p : P) :
    pg.pair (d₁ + d₂) p = pg.pair d₁ p + pg.pair d₂ p := by simp

@[simp]
theorem DualityPairing.pair_add_right (pg : DualityPairing D P) (d : D) (p₁ p₂ : P) :
    pg.pair d (p₁ + p₂) = pg.pair d p₁ + pg.pair d p₂ := by simp

theorem DualityPairing.pair_sub_left (pg : DualityPairing D P) (d₁ d₂ : D) (p : P) :
    pg.pair (d₁ - d₂) p = pg.pair d₁ p - pg.pair d₂ p := by simp

@[simp]
theorem DualityPairing.pair_sub_right (pg : DualityPairing D P) (d : D) (p₁ p₂ : P) :
    pg.pair d (p₁ - p₂) = pg.pair d p₁ - pg.pair d p₂ := by simp

theorem DualityPairing.pair_neg_left (pg : DualityPairing D P) (d : D) (p : P) :
    pg.pair (-d) p = -pg.pair d p := by simp

@[simp]
theorem DualityPairing.pair_neg_right (pg : DualityPairing D P) (d : D) (p : P) :
    pg.pair d (-p) = -pg.pair d p := by simp

theorem DualityPairing.pair_smul_left (pg : DualityPairing D P) (c : ℝ) (d : D) (p : P) :
    pg.pair (c • d) p = c * pg.pair d p := by simp

theorem DualityPairing.pair_smul_right (pg : DualityPairing D P) (c : ℝ) (d : D) (p : P) :
    pg.pair d (c • p) = c * pg.pair d p := by simp

/-- Non-degeneracy of a bilinear pairing `pg : DualityPairing D P`: zero annihilators on both
sides. -/
@[expose]
def DualityPairing.IsNonDegenerate (pg : DualityPairing D P) : Prop :=
  (∀ d : D, (∀ p : P, pg.pair d p = 0) → d = 0) ∧
    (∀ p : P, (∀ d : D, pg.pair d p = 0) → p = 0)

theorem DualityPairing.isNonDegenerate_def (pg : DualityPairing D P) :
    pg.IsNonDegenerate =
      ((∀ d : D, (∀ p : P, pg.pair d p = 0) → d = 0) ∧
        (∀ p : P, (∀ d : D, pg.pair d p = 0) → p = 0)) := rfl

@[simp]
theorem DualityPairing.isNonDegenerate_iff (pg : DualityPairing D P) :
    pg.IsNonDegenerate ↔
      (∀ d : D, (∀ p : P, pg.pair d p = 0) → d = 0) ∧
        (∀ p : P, (∀ d : D, pg.pair d p = 0) → p = 0) := Iff.rfl

theorem DualityPairing.IsNonDegenerate.eq_zero_left {pg : DualityPairing D P}
    (hpg : pg.IsNonDegenerate) {d : D} (hd : ∀ p : P, pg.pair d p = 0) : d = 0 := hpg.1 d hd

theorem DualityPairing.IsNonDegenerate.eq_zero_right {pg : DualityPairing D P}
    (hpg : pg.IsNonDegenerate) {p : P} (hp : ∀ d : D, pg.pair d p = 0) : p = 0 := hpg.2 p hp

theorem DualityPairing.IsNonDegenerate.ext_left {pg : DualityPairing D P}
    (hpg : pg.IsNonDegenerate) {d₁ d₂ : D}
    (h : ∀ p : P, pg.pair d₁ p = pg.pair d₂ p) : d₁ = d₂ := by
  apply sub_eq_zero.mp
  exact hpg.eq_zero_left fun p => by rw [pg.pair_sub_left, h p, sub_self]

theorem DualityPairing.IsNonDegenerate.ext_right {pg : DualityPairing D P}
    (hpg : pg.IsNonDegenerate) {p₁ p₂ : P}
    (h : ∀ d : D, pg.pair d p₁ = pg.pair d p₂) : p₁ = p₂ := by
  apply sub_eq_zero.mp
  exact hpg.eq_zero_right fun d => by rw [pg.pair_sub_right, h d, sub_self]

/-- The swapped bilinear duality pairing $P \times D \to \mathbb{R}$ obtained by flipping the
arguments of `pg`. -/
@[expose]
def DualityPairing.swap (pg : DualityPairing D P) : DualityPairing P D where
  pair := pg.pair.flip

theorem DualityPairing.swap_def (pg : DualityPairing D P) : pg.swap = ⟨pg.pair.flip⟩ := rfl

@[simp]
theorem DualityPairing.swap_pair_apply (pg : DualityPairing D P) (p : P) (d : D) :
    pg.swap.pair p d = pg.pair d p := rfl

theorem DualityPairing.swap_isNonDegenerate_iff (pg : DualityPairing D P) :
    pg.swap.IsNonDegenerate ↔ pg.IsNonDegenerate := by
  simp only [DualityPairing.isNonDegenerate_iff, DualityPairing.swap_pair_apply]
  exact and_comm

end Duality

/-! ### 2. Adjoint and Coadjoint Actions -/

section AdjointCoadjoint

/-- The adjoint representation $\mathrm{ad}_\xi(\eta) = [\xi, \eta]$ of a real Lie algebra
$\mathfrak{g}$. -/
@[expose]
def ad (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤 :=
  LinearMap.mk₂ ℝ (fun ξ η : 𝔤 => ⁅ξ, η⁆)
    (fun _ _ _ => add_lie _ _ _)
    (fun _ _ _ => smul_lie _ _ _)
    (fun _ _ _ => lie_add _ _ _)
    (fun _ _ _ => lie_smul _ _ _)

theorem ad_def (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    ad 𝔤 =
      LinearMap.mk₂ ℝ (fun ξ η : 𝔤 => ⁅ξ, η⁆)
        (fun _ _ _ => add_lie _ _ _)
        (fun _ _ _ => smul_lie _ _ _)
        (fun _ _ _ => lie_add _ _ _)
        (fun _ _ _ => lie_smul _ _ _) := rfl

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {𝔤Star : Type v} [AddCommGroup 𝔤Star] [Module ℝ 𝔤Star]

@[simp]
theorem ad_apply (ξ η : 𝔤) : ad 𝔤 ξ η = ⁅ξ, η⁆ := rfl

theorem ad_self (ξ : 𝔤) : ad 𝔤 ξ ξ = 0 := lie_self ξ

theorem ad_skew (ξ η : 𝔤) : ad 𝔤 ξ η = -ad 𝔤 η ξ := (lie_skew ξ η).symm

theorem ad_lie (ξ η ζ : 𝔤) :
    ad 𝔤 ⁅ξ, η⁆ ζ = ad 𝔤 ξ (ad 𝔤 η ζ) - ad 𝔤 η (ad 𝔤 ξ ζ) := lie_lie ξ η ζ

/-- The infinitesimal coadjoint action $\mathrm{ad}^* \colon \mathfrak{g} \to \mathfrak{g}^* \to
\mathfrak{g}^*$ dual to the adjoint bracket via `pg`, characterized by
$\langle \mathrm{ad}^*_\xi \mu, \eta \rangle = \langle \mu, [\xi, \eta] \rangle$. -/
structure CoadjointAction (pg : DualityPairing 𝔤Star 𝔤) where
  /-- The bilinear coadjoint action map
  $\mathfrak{g} \to_{\mathbb{R}} \mathfrak{g}^* \to_{\mathbb{R}} \mathfrak{g}^*$. -/
  adStar : 𝔤 →ₗ[ℝ] 𝔤Star →ₗ[ℝ] 𝔤Star
  /-- Duality characterization $\langle \mathrm{ad}^*_\xi \mu, \eta \rangle =
  \langle \mu, [\xi, \eta] \rangle$. -/
  adStar_pair : ∀ (ξ : 𝔤) (μ : 𝔤Star) (η : 𝔤), pg.pair (adStar ξ μ) η = pg.pair μ ⁅ξ, η⁆

@[ext]
theorem CoadjointAction.ext {pg : DualityPairing 𝔤Star 𝔤} {c₁ c₂ : CoadjointAction pg}
    (h : ∀ (ξ : 𝔤) (μ : 𝔤Star), c₁.adStar ξ μ = c₂.adStar ξ μ) : c₁ = c₂ := by
  cases c₁; cases c₂; congr 1; ext ξ μ; exact h ξ μ

/-- Uniqueness of the coadjoint action under non-degeneracy of the Lie algebra pairing. -/
theorem CoadjointAction.unique_of_isNonDegenerate {pg : DualityPairing 𝔤Star 𝔤}
    (hpg : pg.IsNonDegenerate) (c₁ c₂ : CoadjointAction pg) : c₁ = c₂ := by
  ext ξ μ
  exact hpg.ext_left fun η => by rw [c₁.adStar_pair, c₂.adStar_pair]

@[simp]
theorem CoadjointAction.adStar_pair_self {pg : DualityPairing 𝔤Star 𝔤}
    (c : CoadjointAction pg) (ξ : 𝔤) (μ : 𝔤Star) :
    pg.pair (c.adStar ξ μ) ξ = 0 := by
  rw [c.adStar_pair, lie_self, pg.pair_zero_right]

theorem CoadjointAction.adStar_pair_skew {pg : DualityPairing 𝔤Star 𝔤}
    (c : CoadjointAction pg) (ξ η : 𝔤) (μ : 𝔤Star) :
    pg.pair (c.adStar ξ μ) η = -pg.pair (c.adStar η μ) ξ := by
  rw [c.adStar_pair, c.adStar_pair, ← lie_skew ξ η, pg.pair_neg_right]

theorem CoadjointAction.adStar_lie_pair {pg : DualityPairing 𝔤Star 𝔤}
    (c : CoadjointAction pg) (ξ η ζ : 𝔤) (μ : 𝔤Star) :
    pg.pair (c.adStar ⁅ξ, η⁆ μ) ζ =
      pg.pair (c.adStar η (c.adStar ξ μ) - c.adStar ξ (c.adStar η μ)) ζ := by
  rw [c.adStar_pair, pg.pair_sub_left, c.adStar_pair, c.adStar_pair,
    c.adStar_pair, c.adStar_pair, lie_lie, pg.pair_sub_right]

/-- Lie algebra anti-homomorphism property of the coadjoint action under non-degeneracy:
$\mathrm{ad}^*_{[\xi, \eta]} \mu = \mathrm{ad}^*_\eta (\mathrm{ad}^*_\xi \mu) -
\mathrm{ad}^*_\xi (\mathrm{ad}^*_\eta \mu)$. -/
theorem CoadjointAction.adStar_lie_of_isNonDegenerate {pg : DualityPairing 𝔤Star 𝔤}
    (c : CoadjointAction pg) (hpg : pg.IsNonDegenerate) (ξ η : 𝔤) (μ : 𝔤Star) :
    c.adStar ⁅ξ, η⁆ μ = c.adStar η (c.adStar ξ μ) - c.adStar ξ (c.adStar η μ) :=
  hpg.ext_left fun ζ => c.adStar_lie_pair ξ η ζ μ

end AdjointCoadjoint

/-! ### 3. Infinitesimal Lie Action and Diamond Operator -/

section ActionDiamond

/-- An infinitesimal Lie algebra action (Lie derivative) $\mathcal{L} \colon \mathfrak{g} \to V \to
V$ satisfying the push-forward / left-action anti-representation identity
$\mathcal{L}_{[\xi, \eta]} a = \mathcal{L}_\eta(\mathcal{L}_\xi a) -
\mathcal{L}_\xi(\mathcal{L}_\eta a)$. -/
structure InfinitesimalAction (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (V : Type w) [AddCommGroup V] [Module ℝ V] where
  /-- The bilinear infinitesimal action map $\mathfrak{g} \to_{\mathbb{R}} V \to_{\mathbb{R}} V$. -/
  lieDeriv : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V
  /-- Anti-representation identity $\mathcal{L}_{[\xi, \eta]} a =
  \mathcal{L}_\eta(\mathcal{L}_\xi a) - \mathcal{L}_\xi(\mathcal{L}_\eta a)$. -/
  lieDeriv_lie : ∀ (ξ η : 𝔤) (a : V),
    lieDeriv ⁅ξ, η⁆ a = lieDeriv η (lieDeriv ξ a) - lieDeriv ξ (lieDeriv η a)

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {𝔤Star : Type v} [AddCommGroup 𝔤Star] [Module ℝ 𝔤Star]
variable {V : Type w} [AddCommGroup V] [Module ℝ V]
variable {VStar : Type z} [AddCommGroup VStar] [Module ℝ VStar]

@[ext]
theorem InfinitesimalAction.ext {act₁ act₂ : InfinitesimalAction 𝔤 V}
    (h : ∀ (ξ : 𝔤) (a : V), act₁.lieDeriv ξ a = act₂.lieDeriv ξ a) : act₁ = act₂ := by
  cases act₁; cases act₂; congr 1; ext ξ a; exact h ξ a

theorem InfinitesimalAction.lieDeriv_zero_left (act : InfinitesimalAction 𝔤 V) (a : V) :
    act.lieDeriv 0 a = 0 := by simp

@[simp]
theorem InfinitesimalAction.lieDeriv_zero_right (act : InfinitesimalAction 𝔤 V) (ξ : 𝔤) :
    act.lieDeriv ξ 0 = 0 := by simp

/-- Every coadjoint action over a non-degenerate pairing defines an infinitesimal Lie algebra
action on $\mathfrak{g}^*$. -/
@[expose]
def CoadjointAction.toInfinitesimalAction {pg : DualityPairing 𝔤Star 𝔤}
    (c : CoadjointAction pg) (hpg : pg.IsNonDegenerate) : InfinitesimalAction 𝔤 𝔤Star where
  lieDeriv := c.adStar
  lieDeriv_lie := c.adStar_lie_of_isNonDegenerate hpg

theorem CoadjointAction.toInfinitesimalAction_def {pg : DualityPairing 𝔤Star 𝔤}
    (c : CoadjointAction pg) (hpg : pg.IsNonDegenerate) :
    c.toInfinitesimalAction hpg = ⟨c.adStar, c.adStar_lie_of_isNonDegenerate hpg⟩ := rfl

@[simp]
theorem CoadjointAction.toInfinitesimalAction_lieDeriv_apply {pg : DualityPairing 𝔤Star 𝔤}
    (c : CoadjointAction pg) (hpg : pg.IsNonDegenerate) (ξ : 𝔤) (μ : 𝔤Star) :
    (c.toInfinitesimalAction hpg).lieDeriv ξ μ = c.adStar ξ μ := rfl

/-- The diamond operator $(\cdot \diamond \cdot) \colon V^* \times V \to \mathfrak{g}^*$
associated to an infinitesimal action `act` and dual pairings `pg`, `pv`, characterized by
$\langle b \diamond a, \xi \rangle = \langle b, -\mathcal{L}_\xi a \rangle$. -/
structure DiamondPairing (pg : DualityPairing 𝔤Star 𝔤) (pv : DualityPairing VStar V)
    (act : InfinitesimalAction 𝔤 V) where
  /-- The bilinear diamond map $V^* \to_{\mathbb{R}} V \to_{\mathbb{R}} \mathfrak{g}^*$. -/
  diamond : VStar →ₗ[ℝ] V →ₗ[ℝ] 𝔤Star
  /-- Duality characterization $\langle b \diamond a, \xi \rangle =
  \langle b, -\mathcal{L}_\xi a \rangle$. -/
  diamond_pair : ∀ (b : VStar) (a : V) (ξ : 𝔤),
    pg.pair (diamond b a) ξ = pv.pair b (-act.lieDeriv ξ a)

@[ext]
theorem DiamondPairing.ext {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} {d₁ d₂ : DiamondPairing pg pv act}
    (h : ∀ (b : VStar) (a : V), d₁.diamond b a = d₂.diamond b a) : d₁ = d₂ := by
  cases d₁; cases d₂; congr 1; ext b a; exact h b a

/-- Uniqueness of the diamond operator under non-degeneracy of the Lie algebra pairing. -/
theorem DiamondPairing.unique_of_isNonDegenerate {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    (hpg : pg.IsNonDegenerate) (d₁ d₂ : DiamondPairing pg pv act) : d₁ = d₂ := by
  ext b a
  exact hpg.ext_left fun ξ => by rw [d₁.diamond_pair, d₂.diamond_pair]

/-- Pointwise Noether symmetry characterization: $\langle p, \mathcal{L}_\xi q \rangle = 0$ if
and only if $\langle p \diamond q, \xi \rangle = 0$. -/
theorem DiamondPairing.noether_conservation_iff {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    (dp : DiamondPairing pg pv act) (p : VStar) (q : V) (ξ : 𝔤) :
    pv.pair p (act.lieDeriv ξ q) = 0 ↔ pg.pair (dp.diamond p q) ξ = 0 := by
  rw [dp.diamond_pair, pv.pair_neg_right, neg_eq_zero]

/-- Isotropy characterization of the diamond operator under non-degeneracy: $p \diamond q = 0$
if and only if $\langle p, \mathcal{L}_\xi q \rangle = 0$ for all $\xi \in \mathfrak{g}$. -/
theorem DiamondPairing.noether_isotropy_iff {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    (dp : DiamondPairing pg pv act) (hpg : pg.IsNonDegenerate) (p : VStar) (q : V) :
    (∀ ξ : 𝔤, pv.pair p (act.lieDeriv ξ q) = 0) ↔ dp.diamond p q = 0 := by
  constructor
  · intro h
    apply hpg.ext_left
    intro ξ
    rw [pg.pair_zero_left]
    exact (dp.noether_conservation_iff p q ξ).mp (h ξ)
  · intro h ξ
    apply (dp.noether_conservation_iff p q ξ).mpr
    rw [h, pg.pair_zero_left]

/-- The cotangent-lift momentum map $J(p, q) = p \diamond q \in \mathfrak{g}^*$. -/
@[expose]
def DiamondPairing.momentumMap {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (dp : DiamondPairing pg pv act) (p : VStar) (q : V) : 𝔤Star :=
  dp.diamond p q

theorem DiamondPairing.momentumMap_def {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (dp : DiamondPairing pg pv act) (p : VStar) (q : V) :
    dp.momentumMap p q = dp.diamond p q := rfl

@[simp]
theorem DiamondPairing.momentumMap_apply {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (dp : DiamondPairing pg pv act) (p : VStar) (q : V) :
    dp.momentumMap p q = dp.diamond p q := rfl

/-- Weak pairing form of infinitesimal $\mathrm{ad}^*$-equivariance for the cotangent momentum
map $J(p, q) = p \diamond q$. -/
theorem DiamondPairing.adStar_momentumMap_pair {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    (coad : CoadjointAction pg) (dp : DiamondPairing pg pv act)
    (ξ η : 𝔤) (p : VStar) (q : V) :
    pg.pair (coad.adStar ξ (dp.momentumMap p q)) η =
      pg.pair (dp.momentumMap p (act.lieDeriv ξ q)) η +
        pv.pair p (act.lieDeriv ξ (act.lieDeriv η q)) := by
  simp only [DiamondPairing.momentumMap_apply]
  rw [coad.adStar_pair, dp.diamond_pair, dp.diamond_pair, act.lieDeriv_lie]
  simp only [pv.pair_neg_right, pv.pair_sub_right]
  ring

/-- Infinitesimal $\mathrm{ad}^*$-equivariance of the cotangent momentum map
$J(p, q) = p \diamond q$ under a dual Lie derivative $\mathcal{L}^*_\xi$ satisfying
$\langle \mathcal{L}^*_\xi p, q \rangle = -\langle p, \mathcal{L}_\xi q \rangle$:
$\mathrm{ad}^*_\xi J(p, q) = J(\mathcal{L}^*_\xi p, q) + J(p, \mathcal{L}_\xi q)$. -/
theorem DiamondPairing.adStar_momentumMap_of_dual {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    (hpg : pg.IsNonDegenerate) (coad : CoadjointAction pg) (dp : DiamondPairing pg pv act)
    (dualLieDeriv : 𝔤 →ₗ[ℝ] VStar →ₗ[ℝ] VStar)
    (hdual : ∀ (ξ : 𝔤) (b : VStar) (a : V),
      pv.pair (dualLieDeriv ξ b) a = -pv.pair b (act.lieDeriv ξ a))
    (ξ : 𝔤) (p : VStar) (q : V) :
    coad.adStar ξ (dp.momentumMap p q) =
      dp.momentumMap (dualLieDeriv ξ p) q + dp.momentumMap p (act.lieDeriv ξ q) := by
  apply hpg.ext_left
  intro η
  rw [pg.pair_add_left, dp.adStar_momentumMap_pair coad ξ η p q, add_comm]
  congr 1
  simp only [DiamondPairing.momentumMap_apply]
  rw [dp.diamond_pair, pv.pair_neg_right, hdual, neg_neg]

end ActionDiamond

/-! ### 4. Semidirect Euler--Poincar\'e and Lie--Poisson Equations -/

section EulerPoincareLiePoisson

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {𝔤Star : Type v} [AddCommGroup 𝔤Star] [Module ℝ 𝔤Star]
variable {V : Type w} [AddCommGroup V] [Module ℝ V]
variable {VStar : Type z} [AddCommGroup VStar] [Module ℝ VStar]

/-- Pointwise right-invariant semidirect Euler--Poincar\'e equation
$d\mu + \mathrm{ad}^*_u \mu = \frac{\delta \ell}{\delta a} \diamond a$. -/
@[expose]
def IsRightEulerPoincareAt {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (coad : CoadjointAction pg)
    (dp : DiamondPairing pg pv act)
    (u : 𝔤) (a : V) (μ dμ : 𝔤Star) (dLda : VStar) : Prop :=
  dμ + coad.adStar u μ = dp.diamond dLda a

theorem isRightEulerPoincareAt_def {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (coad : CoadjointAction pg)
    (dp : DiamondPairing pg pv act)
    (u : 𝔤) (a : V) (μ dμ : 𝔤Star) (dLda : VStar) :
    IsRightEulerPoincareAt coad dp u a μ dμ dLda =
      (dμ + coad.adStar u μ = dp.diamond dLda a) := rfl

@[simp]
theorem isRightEulerPoincareAt_iff {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (coad : CoadjointAction pg)
    (dp : DiamondPairing pg pv act)
    (u : 𝔤) (a : V) (μ dμ : 𝔤Star) (dLda : VStar) :
    IsRightEulerPoincareAt coad dp u a μ dμ dLda ↔
      dμ + coad.adStar u μ = dp.diamond dLda a := Iff.rfl

/-- Pointwise left-invariant semidirect Euler--Poincar\'e relation
$d\mu - \mathrm{ad}^*_u \mu = -\frac{\delta \ell}{\delta a} \diamond a$ paired with the
left-trivialized advection relation $da - \mathcal{L}_u a = 0$. -/
@[expose]
def IsLeftEulerPoincareAt {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (coad : CoadjointAction pg)
    (dp : DiamondPairing pg pv act)
    (u : 𝔤) (a : V) (μ dμ : 𝔤Star) (dLda : VStar) : Prop :=
  dμ - coad.adStar u μ = -dp.diamond dLda a

theorem isLeftEulerPoincareAt_def {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (coad : CoadjointAction pg)
    (dp : DiamondPairing pg pv act)
    (u : 𝔤) (a : V) (μ dμ : 𝔤Star) (dLda : VStar) :
    IsLeftEulerPoincareAt coad dp u a μ dμ dLda =
      (dμ - coad.adStar u μ = -dp.diamond dLda a) := rfl

@[simp]
theorem isLeftEulerPoincareAt_iff {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (coad : CoadjointAction pg)
    (dp : DiamondPairing pg pv act)
    (u : 𝔤) (a : V) (μ dμ : 𝔤Star) (dLda : VStar) :
    IsLeftEulerPoincareAt coad dp u a μ dμ dLda ↔
      dμ - coad.adStar u μ = -dp.diamond dLda a := Iff.rfl

/-- Pointwise advection equation $da + \mathcal{L}_u a = 0$ (right-invariant reduction). -/
@[expose]
def IsAdvectedAt (act : InfinitesimalAction 𝔤 V) (u : 𝔤) (a da : V) : Prop :=
  da + act.lieDeriv u a = 0

theorem isAdvectedAt_def (act : InfinitesimalAction 𝔤 V) (u : 𝔤) (a da : V) :
    IsAdvectedAt act u a da = (da + act.lieDeriv u a = 0) := rfl

@[simp]
theorem isAdvectedAt_iff (act : InfinitesimalAction 𝔤 V) (u : 𝔤) (a da : V) :
    IsAdvectedAt act u a da ↔ da + act.lieDeriv u a = 0 := Iff.rfl

/-- Pointwise left-invariant advection equation $da - \mathcal{L}_u a = 0$ (equivalently
$da + \rho(u) a = 0$ for the left representation $\rho = -\mathcal{L}$). -/
@[expose]
def IsLeftAdvectedAt (act : InfinitesimalAction 𝔤 V) (u : 𝔤) (a da : V) : Prop :=
  da - act.lieDeriv u a = 0

theorem isLeftAdvectedAt_def (act : InfinitesimalAction 𝔤 V) (u : 𝔤) (a da : V) :
    IsLeftAdvectedAt act u a da = (da - act.lieDeriv u a = 0) := rfl

@[simp]
theorem isLeftAdvectedAt_iff (act : InfinitesimalAction 𝔤 V) (u : 𝔤) (a da : V) :
    IsLeftAdvectedAt act u a da ↔ da - act.lieDeriv u a = 0 := Iff.rfl

/-- The minus semidirect Lie--Poisson bracket at $(\mu, a) \in \mathfrak{g}^* \times V$:
$$\{f, g\}_-(\mu, a) = -\left\langle \mu, \left[\frac{\delta f}{\delta \mu},
\frac{\delta g}{\delta \mu}\right]\right\rangle + \left\langle \frac{\delta f}{\delta a},
\mathcal{L}_{\frac{\delta g}{\delta \mu}} a \right\rangle -
\left\langle \frac{\delta g}{\delta a},
  \mathcal{L}_{\frac{\delta f}{\delta \mu}} a \right\rangle = -\{f, g\}_+(\mu, a).$$ -/
@[expose]
def semidirectLiePoissonBracket (pg : DualityPairing 𝔤Star 𝔤) (pv : DualityPairing VStar V)
    (act : InfinitesimalAction 𝔤 V) (μ : 𝔤Star) (a : V) (df dg : 𝔤 × VStar) : ℝ :=
  -pg.pair μ ⁅df.1, dg.1⁆ + pv.pair df.2 (act.lieDeriv dg.1 a) -
    pv.pair dg.2 (act.lieDeriv df.1 a)

theorem semidirectLiePoissonBracket_def (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (μ : 𝔤Star) (a : V) (df dg : 𝔤 × VStar) :
    semidirectLiePoissonBracket pg pv act μ a df dg =
      -pg.pair μ ⁅df.1, dg.1⁆ + pv.pair df.2 (act.lieDeriv dg.1 a) -
        pv.pair dg.2 (act.lieDeriv df.1 a) := rfl

@[simp]
theorem semidirectLiePoissonBracket_apply (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (μ : 𝔤Star) (a : V) (df dg : 𝔤 × VStar) :
    semidirectLiePoissonBracket pg pv act μ a df dg =
      -pg.pair μ ⁅df.1, dg.1⁆ + pv.pair df.2 (act.lieDeriv dg.1 a) -
        pv.pair dg.2 (act.lieDeriv df.1 a) := rfl

theorem semidirectLiePoissonBracket_skew (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (μ : 𝔤Star) (a : V) (df dg : 𝔤 × VStar) :
    semidirectLiePoissonBracket pg pv act μ a df dg =
      -semidirectLiePoissonBracket pg pv act μ a dg df := by
  simp only [semidirectLiePoissonBracket_apply]
  rw [← lie_skew df.1 dg.1, pg.pair_neg_right]
  ring

theorem semidirectLiePoissonBracket_self (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (μ : 𝔤Star) (a : V) (df : 𝔤 × VStar) :
    semidirectLiePoissonBracket pg pv act μ a df df = 0 := by
  simp only [semidirectLiePoissonBracket_apply, lie_self, pg.pair_zero_right]
  ring

/-- The plus semidirect Lie--Poisson bracket at $(\mu, a) \in \mathfrak{g}^* \times V$:
$$\{f, g\}_+(\mu, a) = \left\langle \mu, \left[\frac{\delta f}{\delta \mu},
\frac{\delta g}{\delta \mu}\right]\right\rangle - \left\langle \frac{\delta f}{\delta a},
\mathcal{L}_{\frac{\delta g}{\delta \mu}} a \right\rangle +
\left\langle \frac{\delta g}{\delta a},
  \mathcal{L}_{\frac{\delta f}{\delta \mu}} a \right\rangle.$$ -/
@[expose]
def semidirectLiePoissonBracketPlus (pg : DualityPairing 𝔤Star 𝔤) (pv : DualityPairing VStar V)
    (act : InfinitesimalAction 𝔤 V) (μ : 𝔤Star) (a : V) (df dg : 𝔤 × VStar) : ℝ :=
  pg.pair μ ⁅df.1, dg.1⁆ - pv.pair df.2 (act.lieDeriv dg.1 a) +
    pv.pair dg.2 (act.lieDeriv df.1 a)

theorem semidirectLiePoissonBracketPlus_def (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (μ : 𝔤Star) (a : V) (df dg : 𝔤 × VStar) :
    semidirectLiePoissonBracketPlus pg pv act μ a df dg =
      pg.pair μ ⁅df.1, dg.1⁆ - pv.pair df.2 (act.lieDeriv dg.1 a) +
        pv.pair dg.2 (act.lieDeriv df.1 a) := rfl

@[simp]
theorem semidirectLiePoissonBracketPlus_apply (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (μ : 𝔤Star) (a : V) (df dg : 𝔤 × VStar) :
    semidirectLiePoissonBracketPlus pg pv act μ a df dg =
      pg.pair μ ⁅df.1, dg.1⁆ - pv.pair df.2 (act.lieDeriv dg.1 a) +
        pv.pair dg.2 (act.lieDeriv df.1 a) := rfl

theorem semidirectLiePoissonBracket_eq_neg_plus (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (μ : 𝔤Star) (a : V) (df dg : 𝔤 × VStar) :
    semidirectLiePoissonBracket pg pv act μ a df dg =
      -semidirectLiePoissonBracketPlus pg pv act μ a df dg := by
  simp only [semidirectLiePoissonBracket_apply, semidirectLiePoissonBracketPlus_apply]
  ring

theorem semidirectLiePoissonBracketPlus_skew (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (μ : 𝔤Star) (a : V) (df dg : 𝔤 × VStar) :
    semidirectLiePoissonBracketPlus pg pv act μ a df dg =
      -semidirectLiePoissonBracketPlus pg pv act μ a dg df := by
  simp only [semidirectLiePoissonBracketPlus_apply]
  rw [← lie_skew df.1 dg.1, pg.pair_neg_right]
  ring

theorem semidirectLiePoissonBracketPlus_self (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (μ : 𝔤Star) (a : V) (df : 𝔤 × VStar) :
    semidirectLiePoissonBracketPlus pg pv act μ a df df = 0 := by
  simp only [semidirectLiePoissonBracketPlus_apply, lie_self, pg.pair_zero_right]
  ring

/-- **Jacobi identity for the plus semidirect Lie--Poisson bracket** on linear functionals
$f_i(\mu, a) = \langle \mu, \xi_i \rangle + \langle b_i, a \rangle$, given a dual Lie derivative
$\mathcal{L}^*_\xi$ satisfying $\langle \mathcal{L}^*_\xi b, a \rangle = -\langle b,
\mathcal{L}_\xi a \rangle$. -/
theorem semidirectLiePoissonBracketPlus_jacobi (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (dualLieDeriv : 𝔤 →ₗ[ℝ] VStar →ₗ[ℝ] VStar)
    (hdual : ∀ (ξ : 𝔤) (b : VStar) (a : V),
      pv.pair (dualLieDeriv ξ b) a = -pv.pair b (act.lieDeriv ξ a))
    (μ : 𝔤Star) (a : V) (df dg dh : 𝔤 × VStar) :
    let br : 𝔤 × VStar → 𝔤 × VStar → 𝔤 × VStar :=
      fun x y => (⁅x.1, y.1⁆, dualLieDeriv y.1 x.2 - dualLieDeriv x.1 y.2)
    semidirectLiePoissonBracketPlus pg pv act μ a (br df dg) dh +
      semidirectLiePoissonBracketPlus pg pv act μ a (br dg dh) df +
      semidirectLiePoissonBracketPlus pg pv act μ a (br dh df) dg = 0 := by
  intro br
  simp only [br, semidirectLiePoissonBracketPlus_apply]
  have hjac : ⁅⁅df.1, dg.1⁆, dh.1⁆ + ⁅⁅dg.1, dh.1⁆, df.1⁆ + ⁅⁅dh.1, df.1⁆, dg.1⁆ = 0 := by
    have h := lie_jacobi df.1 dg.1 dh.1
    rw [← lie_skew df.1 ⁅dg.1, dh.1⁆, ← lie_skew dg.1 ⁅dh.1, df.1⁆,
      ← lie_skew dh.1 ⁅df.1, dg.1⁆] at h
    apply neg_eq_zero.mp
    rw [← h]
    abel
  have hpg_jac : pg.pair μ ⁅⁅df.1, dg.1⁆, dh.1⁆ + pg.pair μ ⁅⁅dg.1, dh.1⁆, df.1⁆ +
      pg.pair μ ⁅⁅dh.1, df.1⁆, dg.1⁆ = 0 := by
    rw [← pg.pair_add_right, ← pg.pair_add_right, hjac, pg.pair_zero_right]
  rw [pv.pair_sub_left, pv.pair_sub_left, pv.pair_sub_left,
    hdual, hdual, hdual, hdual, hdual, hdual,
    act.lieDeriv_lie, act.lieDeriv_lie, act.lieDeriv_lie,
    pv.pair_sub_right, pv.pair_sub_right, pv.pair_sub_right]
  linarith

/-- **Jacobi identity for the minus semidirect Lie--Poisson bracket** on linear functionals
$f_i(\mu, a) = \langle \mu, \xi_i \rangle + \langle b_i, a \rangle$. -/
theorem semidirectLiePoissonBracket_jacobi (pg : DualityPairing 𝔤Star 𝔤)
    (pv : DualityPairing VStar V) (act : InfinitesimalAction 𝔤 V)
    (dualLieDeriv : 𝔤 →ₗ[ℝ] VStar →ₗ[ℝ] VStar)
    (hdual : ∀ (ξ : 𝔤) (b : VStar) (a : V),
      pv.pair (dualLieDeriv ξ b) a = -pv.pair b (act.lieDeriv ξ a))
    (μ : 𝔤Star) (a : V) (df dg dh : 𝔤 × VStar) :
    let br : 𝔤 × VStar → 𝔤 × VStar → 𝔤 × VStar :=
      fun x y => (-⁅x.1, y.1⁆, dualLieDeriv x.1 y.2 - dualLieDeriv y.1 x.2)
    semidirectLiePoissonBracket pg pv act μ a (br df dg) dh +
      semidirectLiePoissonBracket pg pv act μ a (br dg dh) df +
      semidirectLiePoissonBracket pg pv act μ a (br dh df) dg = 0 := by
  intro br
  have hplus := semidirectLiePoissonBracketPlus_jacobi pg pv act dualLieDeriv hdual μ a df dg dh
  have hterm : ∀ x y z : 𝔤 × VStar,
      semidirectLiePoissonBracket pg pv act μ a (br x y) z =
        semidirectLiePoissonBracketPlus pg pv act μ a
          (⁅x.1, y.1⁆, dualLieDeriv y.1 x.2 - dualLieDeriv x.1 y.2) z := by
    intro x y z
    simp only [br, semidirectLiePoissonBracket_apply, semidirectLiePoissonBracketPlus_apply,
      neg_lie, pg.pair_neg_right, pv.pair_sub_left, map_neg, LinearMap.neg_apply,
      pv.pair_neg_right, neg_neg]
    ring
  rw [hterm df dg dh, hterm dg dh df, hterm dh df dg]
  exact hplus

/-- Pointwise Lie--Poisson evolution identity for the plus bracket under the right-invariant
semidirect Euler--Poincar\'e and advection relations with $\delta h/\delta a = -\delta\ell/\delta
a$. -/
theorem liePoissonPlus_evolution_of_isRightEulerPoincareAt
    {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {coad : CoadjointAction pg} {act : InfinitesimalAction 𝔤 V}
    {dp : DiamondPairing pg pv act}
    {u : 𝔤} {a : V} {μ dμ : 𝔤Star} {dLda : VStar} {da : V}
    (hep : IsRightEulerPoincareAt coad dp u a μ dμ dLda)
    (hadv : IsAdvectedAt act u a da)
    (df_dμ : 𝔤) (df_da : VStar) :
    semidirectLiePoissonBracketPlus pg pv act μ a (df_dμ, df_da) (u, -dLda) =
      pg.pair dμ df_dμ + pv.pair df_da da := by
  rw [isRightEulerPoincareAt_iff] at hep
  rw [isAdvectedAt_iff] at hadv
  have h1 : dμ = dp.diamond dLda a - coad.adStar u μ := eq_sub_of_add_eq hep
  have h2 : da = -act.lieDeriv u a := eq_neg_of_add_eq_zero_left hadv
  simp only [semidirectLiePoissonBracketPlus_apply]
  rw [← lie_skew df_dμ u, pg.pair_neg_right, ← coad.adStar_pair,
    pv.pair_neg_left, ← pv.pair_neg_right dLda, ← dp.diamond_pair,
    h1, h2, pg.pair_sub_left, pv.pair_neg_right]
  ring

/-- Pointwise Lie--Poisson evolution identity for the minus bracket under the left-invariant
semidirect Euler--Poincar\'e and left-advection relations with
$\delta h/\delta a = -\delta\ell/\delta a$. -/
theorem liePoisson_evolution_of_isLeftEulerPoincareAt
    {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {coad : CoadjointAction pg} {act : InfinitesimalAction 𝔤 V}
    {dp : DiamondPairing pg pv act}
    {u : 𝔤} {a : V} {μ dμ : 𝔤Star} {dLda : VStar} {da : V}
    (hep : IsLeftEulerPoincareAt coad dp u a μ dμ dLda)
    (hadv : IsLeftAdvectedAt act u a da)
    (df_dμ : 𝔤) (df_da : VStar) :
    semidirectLiePoissonBracket pg pv act μ a (df_dμ, df_da) (u, -dLda) =
      pg.pair dμ df_dμ + pv.pair df_da da := by
  rw [isLeftEulerPoincareAt_iff] at hep
  rw [isLeftAdvectedAt_iff] at hadv
  have h1 : dμ = coad.adStar u μ - dp.diamond dLda a := by
    have h0 := sub_eq_iff_eq_add.mp hep
    rw [h0, neg_add_eq_sub]
  have h2 : da = act.lieDeriv u a := sub_eq_zero.mp hadv
  simp only [semidirectLiePoissonBracket_apply]
  rw [← lie_skew df_dμ u, pg.pair_neg_right, neg_neg, ← coad.adStar_pair,
    pv.pair_neg_left, ← pv.pair_neg_right dLda, ← dp.diamond_pair,
    h1, h2, pg.pair_sub_left]
  ring

/-- Pointwise Lie--Poisson evolution identity for the minus bracket under the right-invariant
semidirect Euler--Poincar\'e and advection relations: since $\{f, h\}_- = -\{f, h\}_+$, the minus
bracket gives the negated evolution $-(\langle d\mu, \delta f/\delta\mu \rangle +
\langle \delta f/\delta a, da \rangle)$. -/
theorem liePoisson_evolution_of_isRightEulerPoincareAt
    {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {coad : CoadjointAction pg} {act : InfinitesimalAction 𝔤 V}
    {dp : DiamondPairing pg pv act}
    {u : 𝔤} {a : V} {μ dμ : 𝔤Star} {dLda : VStar} {da : V}
    (hep : IsRightEulerPoincareAt coad dp u a μ dμ dLda)
    (hadv : IsAdvectedAt act u a da)
    (df_dμ : 𝔤) (df_da : VStar) :
    semidirectLiePoissonBracket pg pv act μ a (df_dμ, df_da) (u, -dLda) =
      -(pg.pair dμ df_dμ + pv.pair df_da da) := by
  rw [semidirectLiePoissonBracket_eq_neg_plus,
    liePoissonPlus_evolution_of_isRightEulerPoincareAt hep hadv df_dμ df_da]

end EulerPoincareLiePoisson

section EulerPoincareCurves

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {𝔤Star : Type v} [NormedAddCommGroup 𝔤Star] [NormedSpace ℝ 𝔤Star]
variable {V : Type w} [AddCommGroup V] [Module ℝ V]
variable {VStar : Type z} [AddCommGroup VStar] [Module ℝ VStar]

/-- A differentiable curve $\mu \colon \mathbb{R} \to \mathfrak{g}^*$ satisfies the
right-invariant semidirect Euler--Poincar\'e equation along $(u, a, \delta \ell / \delta a)$ when
$\mu$ is everywhere differentiable and
$\frac{d}{dt}\mu(t) + \mathrm{ad}^*_{u(t)} \mu(t) = \frac{\delta \ell}{\delta a}(t) \diamond a(t)$
for all $t \in \mathbb{R}$. -/
@[expose]
def IsRightEulerPoincareCurve {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (coad : CoadjointAction pg)
    (dp : DiamondPairing pg pv act)
    (u : ℝ → 𝔤) (a : ℝ → V) (μ : ℝ → 𝔤Star) (dLda : ℝ → VStar) : Prop :=
  Differentiable ℝ μ ∧
    ∀ t : ℝ, deriv μ t + coad.adStar (u t) (μ t) = dp.diamond (dLda t) (a t)

theorem isRightEulerPoincareCurve_def {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    (coad : CoadjointAction pg) (dp : DiamondPairing pg pv act)
    (u : ℝ → 𝔤) (a : ℝ → V) (μ : ℝ → 𝔤Star) (dLda : ℝ → VStar) :
    IsRightEulerPoincareCurve coad dp u a μ dLda =
      (Differentiable ℝ μ ∧
        ∀ t : ℝ, deriv μ t + coad.adStar (u t) (μ t) = dp.diamond (dLda t) (a t)) := rfl

@[simp]
theorem isRightEulerPoincareCurve_iff {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    (coad : CoadjointAction pg) (dp : DiamondPairing pg pv act)
    (u : ℝ → 𝔤) (a : ℝ → V) (μ : ℝ → 𝔤Star) (dLda : ℝ → VStar) :
    IsRightEulerPoincareCurve coad dp u a μ dLda ↔
      Differentiable ℝ μ ∧
        ∀ t : ℝ, deriv μ t + coad.adStar (u t) (μ t) = dp.diamond (dLda t) (a t) := Iff.rfl

theorem IsRightEulerPoincareCurve.differentiable {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (h : IsRightEulerPoincareCurve coad dp u a μ dLda) : Differentiable ℝ μ := h.1

theorem IsRightEulerPoincareCurve.differentiableAt {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (h : IsRightEulerPoincareCurve coad dp u a μ dLda) (t : ℝ) :
    DifferentiableAt ℝ μ t := h.1 t

theorem IsRightEulerPoincareCurve.isRightEulerPoincareAt {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (h : IsRightEulerPoincareCurve coad dp u a μ dLda) (t : ℝ) :
    IsRightEulerPoincareAt coad dp (u t) (a t) (μ t) (deriv μ t) (dLda t) := h.2 t

theorem IsRightEulerPoincareCurve.hasDerivAt {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (h : IsRightEulerPoincareCurve coad dp u a μ dLda) (t : ℝ) :
    HasDerivAt μ (dp.diamond (dLda t) (a t) - coad.adStar (u t) (μ t)) t := by
  have hd : deriv μ t = dp.diamond (dLda t) (a t) - coad.adStar (u t) (μ t) :=
    eq_sub_of_add_eq (h.2 t)
  rw [← hd]
  exact (h.1 t).hasDerivAt

theorem isRightEulerPoincareCurve_of_hasDerivAt {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ dμ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (hderiv : ∀ t : ℝ, HasDerivAt μ (dμ t) t)
    (hep : ∀ t : ℝ, IsRightEulerPoincareAt coad dp (u t) (a t) (μ t) (dμ t) (dLda t)) :
    IsRightEulerPoincareCurve coad dp u a μ dLda := by
  refine ⟨fun t => (hderiv t).differentiableAt, fun t => ?_⟩
  rw [(hderiv t).deriv]
  exact hep t

/-- A differentiable curve $\mu \colon \mathbb{R} \to \mathfrak{g}^*$ satisfies the
left-invariant semidirect Euler--Poincar\'e equation along $(u, a, \delta \ell / \delta a)$ when
$\mu$ is everywhere differentiable and
$\frac{d}{dt}\mu(t) - \mathrm{ad}^*_{u(t)} \mu(t) = \frac{\delta \ell}{\delta a}(t) \diamond a(t)$
for all $t \in \mathbb{R}$. -/
@[expose]
def IsLeftEulerPoincareCurve {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {act : InfinitesimalAction 𝔤 V} (coad : CoadjointAction pg)
    (dp : DiamondPairing pg pv act)
    (u : ℝ → 𝔤) (a : ℝ → V) (μ : ℝ → 𝔤Star) (dLda : ℝ → VStar) : Prop :=
  Differentiable ℝ μ ∧
    ∀ t : ℝ, deriv μ t - coad.adStar (u t) (μ t) = -dp.diamond (dLda t) (a t)

theorem isLeftEulerPoincareCurve_def {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    (coad : CoadjointAction pg) (dp : DiamondPairing pg pv act)
    (u : ℝ → 𝔤) (a : ℝ → V) (μ : ℝ → 𝔤Star) (dLda : ℝ → VStar) :
    IsLeftEulerPoincareCurve coad dp u a μ dLda =
      (Differentiable ℝ μ ∧
        ∀ t : ℝ, deriv μ t - coad.adStar (u t) (μ t) = -dp.diamond (dLda t) (a t)) := rfl

@[simp]
theorem isLeftEulerPoincareCurve_iff {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    (coad : CoadjointAction pg) (dp : DiamondPairing pg pv act)
    (u : ℝ → 𝔤) (a : ℝ → V) (μ : ℝ → 𝔤Star) (dLda : ℝ → VStar) :
    IsLeftEulerPoincareCurve coad dp u a μ dLda ↔
      Differentiable ℝ μ ∧
        ∀ t : ℝ, deriv μ t - coad.adStar (u t) (μ t) = -dp.diamond (dLda t) (a t) := Iff.rfl

theorem IsLeftEulerPoincareCurve.differentiable {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (h : IsLeftEulerPoincareCurve coad dp u a μ dLda) : Differentiable ℝ μ := h.1

theorem IsLeftEulerPoincareCurve.differentiableAt {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (h : IsLeftEulerPoincareCurve coad dp u a μ dLda) (t : ℝ) :
    DifferentiableAt ℝ μ t := h.1 t

theorem IsLeftEulerPoincareCurve.isLeftEulerPoincareAt {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (h : IsLeftEulerPoincareCurve coad dp u a μ dLda) (t : ℝ) :
    IsLeftEulerPoincareAt coad dp (u t) (a t) (μ t) (deriv μ t) (dLda t) := h.2 t

theorem IsLeftEulerPoincareCurve.hasDerivAt {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (h : IsLeftEulerPoincareCurve coad dp u a μ dLda) (t : ℝ) :
    HasDerivAt μ (coad.adStar (u t) (μ t) - dp.diamond (dLda t) (a t)) t := by
  have hd : deriv μ t = coad.adStar (u t) (μ t) - dp.diamond (dLda t) (a t) := by
    have h0 := sub_eq_iff_eq_add.mp (h.2 t)
    rw [h0, neg_add_eq_sub]
  rw [← hd]
  exact (h.1 t).hasDerivAt

theorem isLeftEulerPoincareCurve_of_hasDerivAt {pg : DualityPairing 𝔤Star 𝔤}
    {pv : DualityPairing VStar V} {act : InfinitesimalAction 𝔤 V}
    {coad : CoadjointAction pg} {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ dμ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (hderiv : ∀ t : ℝ, HasDerivAt μ (dμ t) t)
    (hep : ∀ t : ℝ, IsLeftEulerPoincareAt coad dp (u t) (a t) (μ t) (dμ t) (dLda t)) :
    IsLeftEulerPoincareCurve coad dp u a μ dLda := by
  refine ⟨fun t => (hderiv t).differentiableAt, fun t => ?_⟩
  rw [(hderiv t).deriv]
  exact hep t

end EulerPoincareCurves

section AdvectionCurves

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A differentiable curve $a \colon \mathbb{R} \to V$ satisfies the advection equation along
$u \colon \mathbb{R} \to \mathfrak{g}$ when $a$ is everywhere differentiable and
$\frac{d}{dt} a(t) + \mathcal{L}_{u(t)} a(t) = 0$ for all $t \in \mathbb{R}$. -/
@[expose]
def IsAdvectedCurve (act : InfinitesimalAction 𝔤 V) (u : ℝ → 𝔤) (a : ℝ → V) : Prop :=
  Differentiable ℝ a ∧ ∀ t : ℝ, deriv a t + act.lieDeriv (u t) (a t) = 0

theorem isAdvectedCurve_def (act : InfinitesimalAction 𝔤 V) (u : ℝ → 𝔤) (a : ℝ → V) :
    IsAdvectedCurve act u a =
      (Differentiable ℝ a ∧ ∀ t : ℝ, deriv a t + act.lieDeriv (u t) (a t) = 0) := rfl

@[simp]
theorem isAdvectedCurve_iff (act : InfinitesimalAction 𝔤 V) (u : ℝ → 𝔤) (a : ℝ → V) :
    IsAdvectedCurve act u a ↔
      Differentiable ℝ a ∧ ∀ t : ℝ, deriv a t + act.lieDeriv (u t) (a t) = 0 := Iff.rfl

theorem IsAdvectedCurve.differentiable {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a : ℝ → V} (h : IsAdvectedCurve act u a) : Differentiable ℝ a := h.1

theorem IsAdvectedCurve.differentiableAt {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a : ℝ → V} (h : IsAdvectedCurve act u a) (t : ℝ) :
    DifferentiableAt ℝ a t := h.1 t

theorem IsAdvectedCurve.isAdvectedAt {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a : ℝ → V} (h : IsAdvectedCurve act u a) (t : ℝ) :
    IsAdvectedAt act (u t) (a t) (deriv a t) := h.2 t

theorem IsAdvectedCurve.hasDerivAt {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a : ℝ → V} (h : IsAdvectedCurve act u a) (t : ℝ) :
    HasDerivAt a (-act.lieDeriv (u t) (a t)) t := by
  have hd : deriv a t = -act.lieDeriv (u t) (a t) := eq_neg_of_add_eq_zero_left (h.2 t)
  rw [← hd]
  exact (h.1 t).hasDerivAt

theorem isAdvectedCurve_of_hasDerivAt {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a da : ℝ → V}
    (hderiv : ∀ t : ℝ, HasDerivAt a (da t) t)
    (hadv : ∀ t : ℝ, IsAdvectedAt act (u t) (a t) (da t)) :
    IsAdvectedCurve act u a := by
  refine ⟨fun t => (hderiv t).differentiableAt, fun t => ?_⟩
  rw [(hderiv t).deriv]
  exact hadv t

/-- A differentiable curve $a \colon \mathbb{R} \to V$ satisfies the left-invariant advection
equation along $u \colon \mathbb{R} \to \mathfrak{g}$ when $a$ is everywhere differentiable and
$\frac{d}{dt} a(t) - \mathcal{L}_{u(t)} a(t) = 0$ for all $t \in \mathbb{R}$. -/
@[expose]
def IsLeftAdvectedCurve (act : InfinitesimalAction 𝔤 V) (u : ℝ → 𝔤) (a : ℝ → V) : Prop :=
  Differentiable ℝ a ∧ ∀ t : ℝ, deriv a t - act.lieDeriv (u t) (a t) = 0

theorem isLeftAdvectedCurve_def (act : InfinitesimalAction 𝔤 V) (u : ℝ → 𝔤) (a : ℝ → V) :
    IsLeftAdvectedCurve act u a =
      (Differentiable ℝ a ∧ ∀ t : ℝ, deriv a t - act.lieDeriv (u t) (a t) = 0) := rfl

@[simp]
theorem isLeftAdvectedCurve_iff (act : InfinitesimalAction 𝔤 V) (u : ℝ → 𝔤) (a : ℝ → V) :
    IsLeftAdvectedCurve act u a ↔
      Differentiable ℝ a ∧ ∀ t : ℝ, deriv a t - act.lieDeriv (u t) (a t) = 0 := Iff.rfl

theorem IsLeftAdvectedCurve.differentiable {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a : ℝ → V} (h : IsLeftAdvectedCurve act u a) : Differentiable ℝ a := h.1

theorem IsLeftAdvectedCurve.differentiableAt {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a : ℝ → V} (h : IsLeftAdvectedCurve act u a) (t : ℝ) :
    DifferentiableAt ℝ a t := h.1 t

theorem IsLeftAdvectedCurve.isLeftAdvectedAt {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a : ℝ → V} (h : IsLeftAdvectedCurve act u a) (t : ℝ) :
    IsLeftAdvectedAt act (u t) (a t) (deriv a t) := h.2 t

theorem IsLeftAdvectedCurve.hasDerivAt {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a : ℝ → V} (h : IsLeftAdvectedCurve act u a) (t : ℝ) :
    HasDerivAt a (act.lieDeriv (u t) (a t)) t := by
  have hd : deriv a t = act.lieDeriv (u t) (a t) := sub_eq_zero.mp (h.2 t)
  rw [← hd]
  exact (h.1 t).hasDerivAt

theorem isLeftAdvectedCurve_of_hasDerivAt {act : InfinitesimalAction 𝔤 V}
    {u : ℝ → 𝔤} {a da : ℝ → V}
    (hderiv : ∀ t : ℝ, HasDerivAt a (da t) t)
    (hadv : ∀ t : ℝ, IsLeftAdvectedAt act (u t) (a t) (da t)) :
    IsLeftAdvectedCurve act u a := by
  refine ⟨fun t => (hderiv t).differentiableAt, fun t => ?_⟩
  rw [(hderiv t).deriv]
  exact hadv t

end AdvectionCurves

section CurveEvolution

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {𝔤Star : Type v} [NormedAddCommGroup 𝔤Star] [NormedSpace ℝ 𝔤Star]
variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {VStar : Type z} [AddCommGroup VStar] [Module ℝ VStar]

/-- Along any differentiable curve solving the right-invariant semidirect Euler--Poincar\'e and
advection equations with Legendre relation $\mu = \delta \ell / \delta u$ and
$\delta h / \delta a = -\delta \ell / \delta a$, the plus Lie--Poisson bracket with the
Hamiltonian differentials $(u(t), -\delta \ell / \delta a(t))$ equals
$\langle \dot{\mu}(t), \delta f / \delta \mu \rangle +
\langle \delta f / \delta a, \dot{a}(t) \rangle$. -/
theorem liePoissonPlus_evolution_of_eulerPoincare
    {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {coad : CoadjointAction pg} {act : InfinitesimalAction 𝔤 V}
    {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (hep : IsRightEulerPoincareCurve coad dp u a μ dLda)
    (hadv : IsAdvectedCurve act u a)
    (t : ℝ) (df_dμ : 𝔤) (df_da : VStar) :
    semidirectLiePoissonBracketPlus pg pv act (μ t) (a t) (df_dμ, df_da) (u t, -dLda t) =
      pg.pair (deriv μ t) df_dμ + pv.pair df_da (deriv a t) :=
  liePoissonPlus_evolution_of_isRightEulerPoincareAt
    (hep.isRightEulerPoincareAt t) (hadv.isAdvectedAt t) df_dμ df_da

/-- Along any differentiable curve solving the left-invariant semidirect Euler--Poincar\'e and
left-advection equations with Legendre relation $\mu = \delta \ell / \delta u$ and
$\delta h / \delta a = -\delta \ell / \delta a$, the minus Lie--Poisson bracket with the
Hamiltonian differentials $(u(t), -\delta \ell / \delta a(t))$ equals
$\langle \dot{\mu}(t), \delta f / \delta \mu \rangle +
\langle \delta f / \delta a, \dot{a}(t) \rangle$. -/
theorem liePoisson_evolution_of_leftEulerPoincare
    {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {coad : CoadjointAction pg} {act : InfinitesimalAction 𝔤 V}
    {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (hep : IsLeftEulerPoincareCurve coad dp u a μ dLda)
    (hadv : IsLeftAdvectedCurve act u a)
    (t : ℝ) (df_dμ : 𝔤) (df_da : VStar) :
    semidirectLiePoissonBracket pg pv act (μ t) (a t) (df_dμ, df_da) (u t, -dLda t) =
      pg.pair (deriv μ t) df_dμ + pv.pair df_da (deriv a t) :=
  liePoisson_evolution_of_isLeftEulerPoincareAt
    (hep.isLeftEulerPoincareAt t) (hadv.isLeftAdvectedAt t) df_dμ df_da

/-- Evolution identity for the minus semidirect Lie--Poisson bracket along any differentiable
solution of `IsRightEulerPoincareCurve` and `IsAdvectedCurve`. -/
theorem liePoisson_evolution_of_eulerPoincare
    {pg : DualityPairing 𝔤Star 𝔤} {pv : DualityPairing VStar V}
    {coad : CoadjointAction pg} {act : InfinitesimalAction 𝔤 V}
    {dp : DiamondPairing pg pv act}
    {u : ℝ → 𝔤} {a : ℝ → V} {μ : ℝ → 𝔤Star} {dLda : ℝ → VStar}
    (hep : IsRightEulerPoincareCurve coad dp u a μ dLda)
    (hadv : IsAdvectedCurve act u a)
    (t : ℝ) (df_dμ : 𝔤) (df_da : VStar) :
    semidirectLiePoissonBracket pg pv act (μ t) (a t) (df_dμ, df_da) (u t, -dLda t) =
      -(pg.pair (deriv μ t) df_dμ + pv.pair df_da (deriv a t)) :=
  liePoisson_evolution_of_isRightEulerPoincareAt
    (hep.isRightEulerPoincareAt t) (hadv.isAdvectedAt t) df_dμ df_da

end CurveEvolution

/-! ### 5. Non-Degenerate Witness: Heavy Top on $\mathbb{R}^3$ -/

section HeavyTop

/-- Scoped `LieRing` instance on `Fin 3 → ℝ` given by the 3D cross product `Cross.lieRing`. -/
scoped instance instHeavyTopCrossLieRing : LieRing (Fin 3 → ℝ) := Cross.lieRing

/-- Scoped `LieAlgebra ℝ` instance on `Fin 3 → ℝ` compatible with the 3D cross product. -/
scoped instance instHeavyTopCrossLieAlgebra : LieAlgebra ℝ (Fin 3 → ℝ) where
  lie_smul c x y := by
    change x ⨯₃ (c • y) = c • (x ⨯₃ y)
    exact map_smul (crossProduct x) c y

/-- The standard Euclidean dot-product duality pairing on $\mathbb{R}^3 \cong \mathrm{Fin}\,3 \to
\mathbb{R}$. -/
@[expose]
def euclideanDotPairing : DualityPairing (Fin 3 → ℝ) (Fin 3 → ℝ) where
  pair := LinearMap.mk₂ ℝ (fun u v : Fin 3 → ℝ => u ⬝ᵥ v)
    (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _)
    (fun _ _ _ => dotProduct_add _ _ _)
    (fun _ _ _ => dotProduct_smul _ _ _)

theorem euclideanDotPairing_def :
    euclideanDotPairing =
      ⟨LinearMap.mk₂ ℝ (fun u v : Fin 3 → ℝ => u ⬝ᵥ v)
        (fun _ _ _ => add_dotProduct _ _ _)
        (fun _ _ _ => smul_dotProduct _ _ _)
        (fun _ _ _ => dotProduct_add _ _ _)
        (fun _ _ _ => dotProduct_smul _ _ _)⟩ := rfl

@[simp]
theorem euclideanDotPairing_pair_apply (u v : Fin 3 → ℝ) :
    euclideanDotPairing.pair u v = u ⬝ᵥ v := rfl

private theorem dotProduct_self_eq_zero_iff (u : Fin 3 → ℝ) : u ⬝ᵥ u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u j * u j :=
      fun j _ => mul_self_nonneg (u j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp

/-- Non-degeneracy of the Euclidean dot product on $\mathbb{R}^3$. -/
theorem euclideanDotPairing_isNonDegenerate : euclideanDotPairing.IsNonDegenerate := by
  rw [DualityPairing.isNonDegenerate_iff]
  refine ⟨fun u hu => ?_, fun v hv => ?_⟩
  · exact (dotProduct_self_eq_zero_iff u).mp (hu u)
  · exact (dotProduct_self_eq_zero_iff v).mp (hv v)

/-- The coadjoint action $\mathrm{ad}^*_u \mu = \mu \times u$ of $(\mathbb{R}^3, \times)$ under
the Euclidean dot product. -/
@[expose]
def heavyTopCoadjoint : CoadjointAction euclideanDotPairing where
  adStar := LinearMap.mk₂ ℝ (fun u μ : Fin 3 → ℝ => μ ⨯₃ u)
    (fun _ _ _ => map_add _ _ _)
    (fun _ _ _ => map_smul _ _ _)
    (fun _ _ _ => LinearMap.map_add₂ _ _ _ _)
    (fun _ _ _ => LinearMap.map_smul₂ _ _ _ _)
  adStar_pair u μ v := by
    simp only [euclideanDotPairing_pair_apply, LinearMap.mk₂_apply]
    change (μ ⨯₃ u) ⬝ᵥ v = μ ⬝ᵥ (u ⨯₃ v)
    rw [dotProduct_comm, triple_product_permutation]

theorem heavyTopCoadjoint_def :
    heavyTopCoadjoint.adStar =
      LinearMap.mk₂ ℝ (fun u μ : Fin 3 → ℝ => μ ⨯₃ u)
        (fun _ _ _ => map_add _ _ _)
        (fun _ _ _ => map_smul _ _ _)
        (fun _ _ _ => LinearMap.map_add₂ _ _ _ _)
        (fun _ _ _ => LinearMap.map_smul₂ _ _ _ _) := rfl

@[simp]
theorem heavyTopCoadjoint_adStar_apply (u μ : Fin 3 → ℝ) :
    heavyTopCoadjoint.adStar u μ = μ ⨯₃ u := rfl

/-- The infinitesimal action $\mathcal{L}_u a = -(u \times a)$ of $(\mathbb{R}^3, \times)$ on
advected vectors $a \in \mathbb{R}^3$. -/
@[expose]
def heavyTopInfinitesimalAction : InfinitesimalAction (Fin 3 → ℝ) (Fin 3 → ℝ) where
  lieDeriv := -crossProduct
  lieDeriv_lie u v a := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    change -((u ⨯₃ v) ⨯₃ a) = (v ⨯₃ (u ⨯₃ a)) - (u ⨯₃ (v ⨯₃ a))
    rw [cross_cross]
    abel

theorem heavyTopInfinitesimalAction_def :
    heavyTopInfinitesimalAction.lieDeriv = -crossProduct := rfl

@[simp]
theorem heavyTopInfinitesimalAction_lieDeriv_apply (u a : Fin 3 → ℝ) :
    heavyTopInfinitesimalAction.lieDeriv u a = -(u ⨯₃ a) := rfl

/-- The heavy-top diamond operator $b \diamond a = a \times b$ on $\mathbb{R}^3$. -/
@[expose]
def heavyTopDiamond :
    DiamondPairing euclideanDotPairing euclideanDotPairing heavyTopInfinitesimalAction where
  diamond := LinearMap.mk₂ ℝ (fun b a : Fin 3 → ℝ => a ⨯₃ b)
    (fun _ _ _ => map_add _ _ _)
    (fun _ _ _ => map_smul _ _ _)
    (fun _ _ _ => LinearMap.map_add₂ _ _ _ _)
    (fun _ _ _ => LinearMap.map_smul₂ _ _ _ _)
  diamond_pair b a u := by
    simp only [euclideanDotPairing_pair_apply, LinearMap.mk₂_apply,
      heavyTopInfinitesimalAction_lieDeriv_apply, neg_neg]
    rw [dotProduct_comm, ← triple_product_permutation b u a]

theorem heavyTopDiamond_def :
    heavyTopDiamond.diamond =
      LinearMap.mk₂ ℝ (fun b a : Fin 3 → ℝ => a ⨯₃ b)
        (fun _ _ _ => map_add _ _ _)
        (fun _ _ _ => map_smul _ _ _)
        (fun _ _ _ => LinearMap.map_add₂ _ _ _ _)
        (fun _ _ _ => LinearMap.map_smul₂ _ _ _ _) := rfl

@[simp]
theorem heavyTopDiamond_apply (b a : Fin 3 → ℝ) :
    heavyTopDiamond.diamond b a = a ⨯₃ b := rfl

/-- Explicit basis computation $e_2 \diamond e_1 = e_1 \times e_2 = e_3$ for the heavy-top
diamond operator on $\mathbb{R}^3$. -/
theorem heavyTopDiamond_basis_witness :
    heavyTopDiamond.diamond ![0, 1, 0] ![1, 0, 0] = ![0, 0, 1] := by
  rw [heavyTopDiamond_apply, cross_apply]
  ext i
  fin_cases i <;> simp

/-- Non-vanishing witness $e_2 \diamond e_1 = e_3 \neq 0$ for the heavy-top diamond operator. -/
theorem heavyTopDiamond_basis_witness_ne_zero :
    heavyTopDiamond.diamond ![0, 1, 0] ![1, 0, 0] ≠ 0 := by
  rw [heavyTopDiamond_basis_witness]
  intro h
  have h2 := congr_fun h 2
  simp at h2

/-- Joint non-degeneracy witness for the heavy-top coadjoint and diamond operators on
$\mathbb{R}^3$. -/
theorem heavyTop_exists_nondegenerate_witness :
    ∃ (b a : Fin 3 → ℝ),
      heavyTopDiamond.diamond b a ≠ 0 ∧ heavyTopCoadjoint.adStar b a ≠ 0 := by
  refine ⟨![0, 1, 0], ![1, 0, 0], heavyTopDiamond_basis_witness_ne_zero, ?_⟩
  rw [heavyTopCoadjoint_adStar_apply, ← heavyTopDiamond_apply]
  exact heavyTopDiamond_basis_witness_ne_zero

private def heavyTopWitnessU : ℝ → Fin 3 → ℝ := fun _ => ![2, 0, 0]

private noncomputable def heavyTopWitnessA : ℝ → Fin 3 → ℝ :=
  fun t => ![0, Real.cos (2 * t), Real.sin (2 * t)]

private noncomputable def heavyTopWitnessMu : ℝ → Fin 3 → ℝ :=
  fun t => ![t, Real.cos (2 * t), Real.sin (2 * t)]

private noncomputable def heavyTopWitnessDLda : ℝ → Fin 3 → ℝ :=
  fun t => ![0, -Real.sin (2 * t), Real.cos (2 * t)]

private theorem hasDerivAt_cos_two_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t := by
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    have hmul : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) (2 * 1) t :=
      (hasDerivAt_id' t).const_mul (2 : ℝ)
    simpa using hmul
  exact ((Real.hasDerivAt_cos (2 * t)).comp t h2).congr_deriv (by ring)

private theorem hasDerivAt_sin_two_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (2 * Real.cos (2 * t)) t := by
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    have hmul : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) (2 * 1) t :=
      (hasDerivAt_id' t).const_mul (2 : ℝ)
    simpa using hmul
  exact ((Real.hasDerivAt_sin (2 * t)).comp t h2).congr_deriv (by ring)

private theorem heavyTopWitnessA_hasDerivAt (t : ℝ) :
    HasDerivAt heavyTopWitnessA
      ![0, -2 * Real.sin (2 * t), 2 * Real.cos (2 * t)] t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · simpa [heavyTopWitnessA] using hasDerivAt_const t (0 : ℝ)
  · simpa [heavyTopWitnessA] using hasDerivAt_cos_two_mul t
  · simpa [heavyTopWitnessA] using hasDerivAt_sin_two_mul t

private theorem heavyTopWitnessMu_hasDerivAt (t : ℝ) :
    HasDerivAt heavyTopWitnessMu
      ![1, -2 * Real.sin (2 * t), 2 * Real.cos (2 * t)] t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · simpa [heavyTopWitnessMu] using hasDerivAt_id' t
  · simpa [heavyTopWitnessMu] using hasDerivAt_cos_two_mul t
  · simpa [heavyTopWitnessMu] using hasDerivAt_sin_two_mul t

private theorem cos_sin_pair_ne_zero (θ : ℝ) :
    Real.cos θ ≠ 0 ∨ Real.sin θ ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [h.1, h.2] at h1
  norm_num at h1

/-- Explicit smooth time-dependent solution witness for the heavy-top semidirect
Euler--Poincar\'e and advection equations on $\mathbb{R}^3$, with everywhere non-zero velocity,
advected vector, angular momentum, variational derivative, time derivatives, and diamond torque. -/
theorem heavyTop_exists_nontrivial_solution :
    ∃ (u a μ dLda : ℝ → Fin 3 → ℝ),
      IsRightEulerPoincareCurve heavyTopCoadjoint heavyTopDiamond u a μ dLda ∧
        IsAdvectedCurve heavyTopInfinitesimalAction u a ∧
          ∀ t : ℝ,
            u t ≠ 0 ∧ a t ≠ 0 ∧ μ t ≠ 0 ∧ dLda t ≠ 0 ∧
              deriv μ t ≠ 0 ∧ deriv a t ≠ 0 ∧
                heavyTopDiamond.diamond (dLda t) (a t) ≠ 0 := by
  refine ⟨heavyTopWitnessU, heavyTopWitnessA, heavyTopWitnessMu, heavyTopWitnessDLda,
    ?_, ?_, ?_⟩
  · refine isRightEulerPoincareCurve_of_hasDerivAt heavyTopWitnessMu_hasDerivAt fun t => ?_
    rw [isRightEulerPoincareAt_iff, heavyTopCoadjoint_adStar_apply, heavyTopDiamond_apply]
    dsimp only [heavyTopWitnessU, heavyTopWitnessA, heavyTopWitnessMu, heavyTopWitnessDLda]
    rw [cross_apply, cross_apply]
    ext i
    fin_cases i
    · have h1 := Real.sin_sq_add_cos_sq (2 * t)
      have h0 : (1 : ℝ) + (Real.cos (2 * t) * 0 - Real.sin (2 * t) * 0) =
          Real.cos (2 * t) * Real.cos (2 * t) - Real.sin (2 * t) * (-Real.sin (2 * t)) := by
        nlinarith
      simpa using h0
    · simp [mul_comm]
    · simp [mul_comm]
  · refine isAdvectedCurve_of_hasDerivAt heavyTopWitnessA_hasDerivAt fun t => ?_
    rw [isAdvectedAt_iff, heavyTopInfinitesimalAction_lieDeriv_apply]
    dsimp only [heavyTopWitnessU, heavyTopWitnessA]
    rw [cross_apply]
    ext i
    fin_cases i <;> simp
  · intro t
    have hdm : deriv heavyTopWitnessMu t =
        ![1, -2 * Real.sin (2 * t), 2 * Real.cos (2 * t)] :=
      (heavyTopWitnessMu_hasDerivAt t).deriv
    have hda : deriv heavyTopWitnessA t =
        ![0, -2 * Real.sin (2 * t), 2 * Real.cos (2 * t)] :=
      (heavyTopWitnessA_hasDerivAt t).deriv
    have hcs := cos_sin_pair_ne_zero (2 * t)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h0 := congr_fun h 0
      simp [heavyTopWitnessU] at h0
    · intro h
      rcases hcs with hc | hs
      · exact hc (by simpa [heavyTopWitnessA] using congr_fun h 1)
      · exact hs (by simpa [heavyTopWitnessA] using congr_fun h 2)
    · intro h
      rcases hcs with hc | hs
      · exact hc (by simpa [heavyTopWitnessMu] using congr_fun h 1)
      · exact hs (by simpa [heavyTopWitnessMu] using congr_fun h 2)
    · intro h
      rcases hcs with hc | hs
      · exact hc (by simpa [heavyTopWitnessDLda] using congr_fun h 2)
      · exact hs (by simpa [heavyTopWitnessDLda] using congr_fun h 1)
    · rw [hdm]
      intro h
      have h0 := congr_fun h 0
      simp at h0
    · rw [hda]
      intro h
      rcases hcs with hc | hs
      · have h2 : 2 * Real.cos (2 * t) = 0 := by simpa using congr_fun h 2
        exact hc (by linarith)
      · have h1 : -2 * Real.sin (2 * t) = 0 := by simpa using congr_fun h 1
        exact hs (by linarith)
    · rw [heavyTopDiamond_apply, cross_apply]
      dsimp only [heavyTopWitnessA, heavyTopWitnessDLda]
      intro h
      have h0 : Real.cos (2 * t) * Real.cos (2 * t) -
          Real.sin (2 * t) * (-Real.sin (2 * t)) = 0 := by
        simpa using congr_fun h 0
      have h1 := Real.sin_sq_add_cos_sq (2 * t)
      nlinarith

end HeavyTop

end Dynamics.SemidirectEulerPoincare
