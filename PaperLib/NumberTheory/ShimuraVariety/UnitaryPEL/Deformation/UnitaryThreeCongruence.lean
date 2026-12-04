/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeDimension

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definite $\mathrm{U}(3)$ Twisted Borel Three-Block GMAs and Congruence Annihilator Bounds

Textbook-general theory of residually reducible three-block twisted Borel generalized matrix
algebras (GMAs) on definite $\mathrm{U}(3)$ and polynomial-logarithmic bounds on integral Hecke
Eisenstein congruence annihilators, built on `UnitaryThreeDimension` and proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Twisted Group Cohomology, Cup Products, and $\tau$-Involution $\pm$-Sectors**:
   $1$- and $2$-coboundary operators `twistedCoboundary1`, `twistedCoboundary2` ($d_2 \circ d_1 =
   0$), twisted cup products `twistedCupProduct` ($Z^1(r_{01}) \times Z^1(r_{12}) \to
   Z^2(r_{01} r_{12})$), $\tau$-involution $\pm$-sector projections `plusSector1`, `minusSector1`,
   `plusSector2`, `minusSector2`, and `dualPair_cupProduct_plusSector_coboundary` proving that the
   cup product of any $\tau$-dual pair of $1$-cocycles automatically vanishes in the $+$-sector and
   lives purely in the minus sector.
2. **Twisted Borel Three-Block GMAs and Minus-Sector Cup Product Obstruction**:
   data-only `TwistedBorelThreeBlockGma`, standalone predicates `IsTwistedBorelThreeBlockHom` and
   `IsConjugateSelfDualThreeBlock`, matrix realization `ofUpperTriangularGL3` from concrete
   $3 \times 3$ conjugate-self-dual representations $\rho(\tau g) J_\varepsilon \rho(g)^T =
   \mu(g) J_\varepsilon$, `twistedBorelThreeBlockGma_cupProduct_minusSector`, and descent of the
   corner $b_{02}$ to a minus-sector $1$-cocycle modulo $\mathrm{im}(\mathrm{pair})$.
3. **Integral Hecke Congruence Annihilator and Polynomial-Logarithmic Bound**:
   characteristic-polynomial annihilator `heckeCongruenceAnnihilator`, Cayley--Hamilton inclusion
   `heckeCongruenceAnnihilator_mem_ideal`, complex spectral factorization via
   `definiteU3_satake_vs_eisenstein_trace_gap_gt_four`, prime-power quotient divisibility,
   `definiteU3_congruence_annihilator_log_poly_bound` proving
   $\log |\Delta_{\mathrm{cong}}| \le 3 C_d (\log q) q_0^9 e^4$, combined GMA--annihilator
   synthesis, closed `0`-binder ground realizations, and drop-one sharpness counterexamples.

## References

* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. **123**, Princeton Univ. Press, 1990, ISBN 978-0-691-08587-6, MR1081540, Zbl 0724.11031.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, SMF, Paris, 2009, Ch. 9, ISBN 978-2-85629-264-8, MR2656025, Zbl 1192.11035.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117--290, MR2104361.
* T. Berger and K. Klosin, *On deformation rings of residually reducible Galois representations
  and $R = T$ theorems*, Math. Ann. **355** (2013), no. 2, 481--518, MR3010137.
-/

public section

noncomputable section

open scoped BigOperators
open Complex Matrix Polynomial
open PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeDimension

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeCongruence

/-! ### Section 1: Twisted Group Cohomology, Cup Products, and $\tau$-Involution $\pm$-Sectors -/

section TwistedCohomologyAndSectors

variable {S G M M₀₁ M₁₂ M₀₂ : Type*}
variable [CommRing S] [Group G]
variable [AddCommGroup M] [Module S M]
variable [AddCommGroup M₀₁] [Module S M₀₁]
variable [AddCommGroup M₁₂] [Module S M₁₂]
variable [AddCommGroup M₀₂] [Module S M₀₂]

/-- Twisted $1$-coboundary operator $(d_1 f)(g, h) = r(g) \cdot f(h) - f(g h) + f(g)$. -/
@[expose] def twistedCoboundary1 (r : G →* Sˣ) (f : G → M) (g h : G) : M :=
  (r g : S) • f h - f (g * h) + f g

/-- Twisted $2$-coboundary operator
$(d_2 \alpha)(g, h, k) = r(g) \cdot \alpha(h, k) - \alpha(g h, k) + \alpha(g, h k) - \alpha(g, h)$.
-/
@[expose] def twistedCoboundary2 (r : G →* Sˣ) (α : G → G → M) (g h k : G) : M :=
  (r g : S) • α h k - α (g * h) k + α g (h * k) - α g h

/-- Predicate that $c : G \to M$ is a twisted $1$-cocycle for character $r : G \to S^\times$. -/
@[expose] def IsTwistedOneCocycle (r : G →* Sˣ) (c : G → M) : Prop :=
  ∀ g h : G, c (g * h) = (r g : S) • c h + c g

/-- Equivalence between `IsTwistedOneCocycle` and vanishing of `twistedCoboundary1`. -/
theorem isTwistedOneCocycle_iff_coboundary_zero (r : G →* Sˣ) (c : G → M) :
    IsTwistedOneCocycle r c ↔ ∀ g h : G, twistedCoboundary1 r c g h = 0 := by
  constructor
  · intro hc g h; unfold twistedCoboundary1; rw [hc g h]; abel
  · intro h0 g h
    have hgh := h0 g h; unfold twistedCoboundary1 at hgh
    have h1 : (r g : S) • c h + c g - c (g * h) = 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hgh
    exact (sub_eq_zero.mp h1).symm

/-- Predicate that $\alpha : G \times G \to M$ is a twisted $2$-cocycle for $r$. -/
@[expose] def IsTwistedTwoCocycle (r : G →* Sˣ) (α : G → G → M) : Prop :=
  ∀ g h k : G, twistedCoboundary2 r α g h k = 0

/-- Predicate that $\alpha : G \times G \to M$ is a twisted $2$-coboundary ($\alpha = d_1 f$). -/
@[expose] def IsTwistedTwoCoboundary (r : G →* Sˣ) (α : G → G → M) : Prop :=
  ∃ f : G → M, ∀ g h : G, α g h = twistedCoboundary1 r f g h

/-- Fundamental cochain identity $d_2 \circ d_1 = 0$ for twisted group cochains. -/
theorem twistedCoboundary2_twistedCoboundary1 (r : G →* Sˣ) (f : G → M) (g h k : G) :
    twistedCoboundary2 r (twistedCoboundary1 r f) g h k = 0 := by
  unfold twistedCoboundary2 twistedCoboundary1
  simp only [smul_add, smul_sub, smul_smul, map_mul, Units.val_mul, mul_assoc]; abel

/-- Twisted cup product $(c_{01} \cup c_{12})(g, h) = r_{12}(g) \cdot \mathrm{pair}(c_{01}(g),
c_{12}(h))$ pairing $Z^1(r_{01})$ with $Z^1(r_{12})$ into $Z^2(r_{01} r_{12})$. -/
@[expose] def twistedCupProduct (r₁₂ : G →* Sˣ) (pair : M₀₁ →ₗ[S] M₁₂ →ₗ[S] M₀₂)
    (c₀₁ : G → M₀₁) (c₁₂ : G → M₁₂) (g h : G) : M₀₂ :=
  (r₁₂ g : S) • pair (c₀₁ g) (c₁₂ h)

/-- Every pair of twisted $1$-cocycles $(c_{01}, c_{12})$ has a twisted $2$-cocycle cup product
for the product character $r_{01} r_{12}$. -/
theorem isTwistedTwoCocycle_twistedCupProduct {r₀₁ r₁₂ : G →* Sˣ}
    (pair : M₀₁ →ₗ[S] M₁₂ →ₗ[S] M₀₂) {c₀₁ : G → M₀₁} {c₁₂ : G → M₁₂}
    (h01 : IsTwistedOneCocycle r₀₁ c₀₁) (h12 : IsTwistedOneCocycle r₁₂ c₁₂) :
    IsTwistedTwoCocycle (r₀₁ * r₁₂) (twistedCupProduct r₁₂ pair c₀₁ c₁₂) := by
  intro g h k
  unfold twistedCoboundary2 twistedCupProduct
  rw [h01 g h, h12 h k]
  simp only [MonoidHom.mul_apply, map_mul, Units.val_mul, map_add, LinearMap.add_apply,
    LinearMap.map_smul, LinearMap.smul_apply, smul_add, smul_smul]
  have h1 : (r₀₁ g : S) * (r₁₂ g : S) * (r₁₂ h : S) = (r₁₂ g : S) * (r₁₂ h : S) * (r₀₁ g : S) := by
    ring
  rw [h1]
  abel

/-- Pullback of a $1$-cochain along a group involution $\tau : G \simeq^* G$. -/
@[expose] def tauPullback1 (τ : G ≃* G) (f : G → M) (g : G) : M := f (τ g)

/-- Pullback of a $2$-cochain along a group involution $\tau : G \simeq^* G$. -/
@[expose] def tauPullback2 (τ : G ≃* G) (α : G → G → M) (g h : G) : M := α (τ g) (τ h)

/-- Plus-sector projection $f^+ = \mathrm{inv2} \cdot (f + \tau^* f)$ of a $1$-cochain. -/
@[expose] def plusSector1 (τ : G ≃* G) (inv2 : S) (f : G → M) (g : G) : M := inv2 • (f g + f (τ g))

/-- Minus-sector projection $f^- = \mathrm{inv2} \cdot (f - \tau^* f)$ of a $1$-cochain. -/
@[expose] def minusSector1 (τ : G ≃* G) (inv2 : S) (f : G → M) (g : G) : M :=
  inv2 • (f g - f (τ g))

/-- Plus-sector projection $\alpha^+ = \mathrm{inv2} \cdot (\alpha + \tau^* \alpha)$. -/
@[expose] def plusSector2 (τ : G ≃* G) (inv2 : S) (α : G → G → M) (g h : G) : M :=
  inv2 • (α g h + α (τ g) (τ h))

/-- Minus-sector projection $\alpha^- = \mathrm{inv2} \cdot (\alpha - \tau^* \alpha)$. -/
@[expose] def minusSector2 (τ : G ≃* G) (inv2 : S) (α : G → G → M) (g h : G) : M :=
  inv2 • (α g h - α (τ g) (τ h))

/-- Exact $\pm$-sector decomposition $f = f^+ + f^-$ when $2 \cdot \mathrm{inv2} = 1$. -/
theorem plusSector1_add_minusSector1 (τ : G ≃* G) {inv2 : S} (h2 : (2 : S) * inv2 = 1)
    (f : G → M) (g : G) : plusSector1 τ inv2 f g + minusSector1 τ inv2 f g = f g := by
  unfold plusSector1 minusSector1; rw [← smul_add]
  have hsum : f g + f (τ g) + (f g - f (τ g)) = (2 : S) • f g := by rw [two_smul]; abel
  rw [hsum, smul_smul, mul_comm, h2, one_smul]

/-- Exact $\pm$-sector decomposition $\alpha = \alpha^+ + \alpha^-$ for $2$-cochains. -/
theorem plusSector2_add_minusSector2 (τ : G ≃* G) {inv2 : S} (h2 : (2 : S) * inv2 = 1)
    (α : G → G → M) (g h : G) :
    plusSector2 τ inv2 α g h + minusSector2 τ inv2 α g h = α g h := by
  unfold plusSector2 minusSector2; rw [← smul_add]
  have hsum : α g h + α (τ g) (τ h) + (α g h - α (τ g) (τ h)) = (2 : S) • α g h := by
    rw [two_smul]; abel
  rw [hsum, smul_smul, mul_comm, h2, one_smul]

/-- Eigenvalue properties $\tau^*(f^+) = +f^+$ and $\tau^*(f^-) = -f^-$ for an involution $\tau$.
-/
theorem tauPullback1_sectors {τ : G ≃* G} (hτ : ∀ g, τ (τ g) = g) (inv2 : S)
    (f : G → M) (g : G) :
    tauPullback1 τ (plusSector1 τ inv2 f) g = plusSector1 τ inv2 f g ∧
      tauPullback1 τ (minusSector1 τ inv2 f) g = -(minusSector1 τ inv2 f g) := by
  unfold tauPullback1 plusSector1 minusSector1; rw [hτ g]
  exact ⟨by rw [add_comm], by rw [← smul_neg, neg_sub]⟩

/-- Eigenvalue properties $\tau^*(\alpha^+) = +\alpha^+$ and $\tau^*(\alpha^-) = -\alpha^-$. -/
theorem tauPullback2_sectors {τ : G ≃* G} (hτ : ∀ g, τ (τ g) = g) (inv2 : S)
    (α : G → G → M) (g h : G) :
    tauPullback2 τ (plusSector2 τ inv2 α) g h = plusSector2 τ inv2 α g h ∧
      tauPullback2 τ (minusSector2 τ inv2 α) g h = -(minusSector2 τ inv2 α g h) := by
  unfold tauPullback2 plusSector2 minusSector2; rw [hτ g, hτ h]
  exact ⟨by rw [add_comm], by rw [← smul_neg, neg_sub]⟩

/-- Equivariance of $d_1$ with respect to $\tau^*$ and the $\pm$-sector projections whenever
$r(\tau g) = r(g)$. -/
theorem twistedCoboundary1_sectors {τ : G ≃* G} {r : G →* Sˣ}
    (hr : ∀ g, r (τ g) = r g) (inv2 : S) (f : G → M) (g h : G) :
    twistedCoboundary1 r (tauPullback1 τ f) g h =
        tauPullback2 τ (twistedCoboundary1 r f) g h ∧
      twistedCoboundary1 r (plusSector1 τ inv2 f) g h =
        plusSector2 τ inv2 (twistedCoboundary1 r f) g h ∧
      twistedCoboundary1 r (minusSector1 τ inv2 f) g h =
        minusSector2 τ inv2 (twistedCoboundary1 r f) g h := by
  refine ⟨?_, ?_, ?_⟩
  · unfold twistedCoboundary1 tauPullback1 tauPullback2
    dsimp only; rw [map_mul, hr g]
  · unfold twistedCoboundary1 plusSector1 plusSector2
    dsimp only; simp only [map_mul, hr g, smul_add, smul_sub]
    rw [smul_comm (r g : S) inv2, smul_comm (r g : S) inv2]; abel
  · unfold twistedCoboundary1 minusSector1 minusSector2
    dsimp only; simp only [map_mul, hr g, smul_add, smul_sub]
    rw [smul_comm (r g : S) inv2, smul_comm (r g : S) inv2]; abel

/-- **Automatic Minus-Sector Localization of $\tau$-Dual Cup Products**:
for any $\tau$-dual pair of twisted $1$-cocycles $(c_{01}, c_{12})$ with characters swapped by
$\tau$ ($r_{12} \circ \tau = r_{01}$) and sign $\varepsilon \in S^\times$ ($\varepsilon^2 = 1$),
the $+$-sector projection of $c_{01} \cup c_{12}$ is unconditionally a twisted $2$-coboundary
killed by $-\mathrm{inv2}\,\mathrm{pair}(c_{01}, c_{12})$. -/
theorem dualPair_cupProduct_plusSector_coboundary
    (τ : G ≃* G) (ε : Sˣ) (hε : ε * ε = 1) {inv2 : S}
    {r₀₁ r₁₂ : G →* Sˣ} (hr : ∀ g, r₁₂ (τ g) = r₀₁ g)
    (pair : M₀₁ →ₗ[S] M₁₂ →ₗ[S] M₀₂) (swap : M₀₁ ≃ₗ[S] M₁₂)
    (hpair : ∀ x y, pair (swap.symm y) (swap x) = pair x y)
    {c₀₁ : G → M₀₁} {c₁₂ : G → M₁₂}
    (h01 : IsTwistedOneCocycle r₀₁ c₀₁) (h12 : IsTwistedOneCocycle r₁₂ c₁₂)
    (hτ01 : ∀ g, c₀₁ (τ g) = -((ε : S) • swap.symm (c₁₂ g)))
    (hτ12 : ∀ g, c₁₂ (τ g) = -((ε : S) • swap (c₀₁ g))) :
    (∀ g h : G,
      twistedCupProduct r₁₂ pair c₀₁ c₁₂ g h +
          tauPullback2 τ (twistedCupProduct r₁₂ pair c₀₁ c₁₂) g h =
        twistedCoboundary1 (r₀₁ * r₁₂) (fun x ↦ -(pair (c₀₁ x) (c₁₂ x))) g h) ∧
      (∀ g h : G,
        plusSector2 τ inv2 (twistedCupProduct r₁₂ pair c₀₁ c₁₂) g h =
          twistedCoboundary1 (r₀₁ * r₁₂) (fun x ↦ -(inv2 • pair (c₀₁ x) (c₁₂ x))) g h) := by
  have hεS : (ε : S) * (ε : S) = 1 := by
    simpa [Units.val_mul] using congrArg Units.val hε
  have hsum : ∀ g h : G,
      twistedCupProduct r₁₂ pair c₀₁ c₁₂ g h +
          tauPullback2 τ (twistedCupProduct r₁₂ pair c₀₁ c₁₂) g h =
        twistedCoboundary1 (r₀₁ * r₁₂) (fun x ↦ -(pair (c₀₁ x) (c₁₂ x))) g h := by
    intro g h
    have htau : tauPullback2 τ (twistedCupProduct r₁₂ pair c₀₁ c₁₂) g h =
        (r₀₁ g : S) • pair (c₀₁ h) (c₁₂ g) := by
      unfold tauPullback2 twistedCupProduct
      rw [hr g, hτ01 g, hτ12 h]
      simp only [map_neg, LinearMap.neg_apply, neg_neg, LinearMap.map_smul, LinearMap.smul_apply,
        smul_smul, hpair]
      have hcoef : (r₀₁ g : S) * ((ε : S) * (ε : S)) = (r₀₁ g : S) := by rw [hεS, mul_one]
      rw [hcoef]
    rw [htau]
    unfold twistedCupProduct twistedCoboundary1
    dsimp only
    rw [h01 g h, h12 g h]
    simp only [MonoidHom.mul_apply, Units.val_mul, map_add, LinearMap.add_apply,
      LinearMap.map_smul, LinearMap.smul_apply, smul_neg, smul_smul, neg_add]
    have hcomm : (r₀₁ g : S) * (r₁₂ g : S) = (r₁₂ g : S) * (r₀₁ g : S) := mul_comm _ _
    rw [hcomm]
    abel
  refine ⟨hsum, fun g h ↦ ?_⟩
  unfold plusSector2
  have hgh := hsum g h
  unfold tauPullback2 at hgh
  rw [hgh]
  unfold twistedCoboundary1
  dsimp only
  simp only [smul_add, smul_sub, smul_neg, smul_comm inv2]

end TwistedCohomologyAndSectors

/-! ### Section 2: Twisted Borel Three-Block GMAs and Minus-Sector Cup Product -/

section TwistedBorelThreeBlockGmaSection

/-- Pure data-only carrier for a three-block twisted Borel generalized matrix algebra (GMA)
representation $\rho : G \to \mathcal{A}^\times$ modulo its reducibility ideal (Bellaïche--Chenevier
2009 Ch. 9; Berger--Klosin 2013). -/
structure TwistedBorelThreeBlockGma (S G M₀₁ M₁₂ M₀₂ : Type*)
    [CommRing S] [Group G] [AddCommGroup M₀₁] [Module S M₀₁]
    [AddCommGroup M₁₂] [Module S M₁₂] [AddCommGroup M₀₂] [Module S M₀₂] where
  /-- Top-left residual diagonal character $\chi_0 : G \to S^\times$. -/ χ₀ : G →* Sˣ
  /-- Middle residual diagonal character $\chi_1 : G \to S^\times$. -/ χ₁ : G →* Sˣ
  /-- Bottom-right residual diagonal character $\chi_2 : G \to S^\times$. -/ χ₂ : G →* Sˣ
  /-- Conjugate-self-dual multiplier character $\mu : G \to S^\times$. -/ μ : G →* Sˣ
  /-- $(0, 1)$-block off-diagonal matrix entry $\rho_{01} : G \to M_{01}$. -/ ρ₀₁ : G → M₀₁
  /-- $(1, 2)$-block off-diagonal matrix entry $\rho_{12} : G \to M_{12}$. -/ ρ₁₂ : G → M₁₂
  /-- $(0, 2)$-corner off-diagonal matrix entry $\rho_{02} : G \to M_{02}$. -/ ρ₀₂ : G → M₀₂
  /-- GMA multiplication pairing $M_{01} \otimes_S M_{12} \to M_{02}$. -/
  pair : M₀₁ →ₗ[S] M₁₂ →ₗ[S] M₀₂
  /-- Conjugate-duality isomorphism $M_{01} \simeq_S M_{12}$. -/ swap : M₀₁ ≃ₗ[S] M₁₂

variable {S G M₀₁ M₁₂ M₀₂ : Type*}
variable [CommRing S] [Group G]
variable [AddCommGroup M₀₁] [Module S M₀₁]
variable [AddCommGroup M₁₂] [Module S M₁₂]
variable [AddCommGroup M₀₂] [Module S M₀₂]

namespace TwistedBorelThreeBlockGma

/-- Adjacent root character ratio $r_{01} = \chi_0 \chi_1^{-1}$. -/
@[expose] def ratio01 (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) : G →* Sˣ := B.χ₀ * B.χ₁⁻¹

/-- Adjacent root character ratio $r_{12} = \chi_1 \chi_2^{-1}$. -/
@[expose] def ratio12 (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) : G →* Sˣ := B.χ₁ * B.χ₂⁻¹

/-- Long-root corner character ratio $r_{02} = \chi_0 \chi_2^{-1} = r_{01} r_{12}$. -/
@[expose] def ratio02 (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) : G →* Sˣ := B.χ₀ * B.χ₂⁻¹

/-- Exact factorization $r_{02} = r_{01} r_{12}$. -/
theorem ratio02_eq_mul (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) :
    B.ratio02 = B.ratio01 * B.ratio12 := by ext g; simp [ratio01, ratio12, ratio02, mul_assoc]

/-- Normalized $(0, 1)$-block twisted $1$-cochain $c_{01}(g) = \chi_1(g)^{-1} \rho_{01}(g)$. -/
@[expose] def cocycle01 (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) (g : G) : M₀₁ :=
  (((B.χ₁ g)⁻¹ : Sˣ) : S) • B.ρ₀₁ g

/-- Normalized $(1, 2)$-block twisted $1$-cochain $c_{12}(g) = \chi_2(g)^{-1} \rho_{12}(g)$. -/
@[expose] def cocycle12 (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) (g : G) : M₁₂ :=
  (((B.χ₂ g)⁻¹ : Sˣ) : S) • B.ρ₁₂ g

/-- Normalized $(0, 2)$-corner $1$-cochain $b_{02}(g) = \chi_2(g)^{-1} \rho_{02}(g)$. -/
@[expose] def cornerCochain02 (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) (g : G) : M₀₂ :=
  (((B.χ₂ g)⁻¹ : Sˣ) : S) • B.ρ₀₂ g

/-- Diagonal cup-pairing $1$-cochain $p(g) = \mathrm{pair}(c_{01}(g), c_{12}(g))$. -/
@[expose] def diagonalPairCochain (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) (g : G) : M₀₂ :=
  B.pair (B.cocycle01 g) (B.cocycle12 g)

/-- Submodule $\mathrm{im}(\mathrm{pair}) \le M_{02}$ generated by two-step GMA products. -/
@[expose] def pairRange (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) : Submodule S M₀₂ :=
  Submodule.span S {z : M₀₂ | ∃ x y, B.pair x y = z}

/-- Membership characterization for `pairRange`. -/
theorem mem_pairRange_iff (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) (z : M₀₂) :
    z ∈ B.pairRange ↔ z ∈ Submodule.span S {w : M₀₂ | ∃ x y, B.pair x y = w} := Iff.rfl

/-- Every pairing value $\mathrm{pair}(x, y)$ belongs to `B.pairRange`. -/
theorem pair_mem_pairRange (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) (x : M₀₁) (y : M₁₂) :
    B.pair x y ∈ B.pairRange := Submodule.subset_span ⟨x, y, rfl⟩

end TwistedBorelThreeBlockGma

/-- Multiplicative three-block upper-triangular GMA homomorphism predicate. -/
@[expose]
def IsTwistedBorelThreeBlockHom (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) : Prop :=
  (∀ g h : G, B.ρ₀₁ (g * h) = (B.χ₀ g : S) • B.ρ₀₁ h + (B.χ₁ h : S) • B.ρ₀₁ g) ∧
    (∀ g h : G, B.ρ₁₂ (g * h) = (B.χ₁ g : S) • B.ρ₁₂ h + (B.χ₂ h : S) • B.ρ₁₂ g) ∧
    (∀ g h : G,
      B.ρ₀₂ (g * h) =
        (B.χ₀ g : S) • B.ρ₀₂ h + B.pair (B.ρ₀₁ g) (B.ρ₁₂ h) + (B.χ₂ h : S) • B.ρ₀₂ g)

/-- Conjugate-self-duality predicate for a three-block twisted Borel GMA with respect to an
order-$2$ involution $\tau : G \simeq^* G$ and polarization sign $\varepsilon \in S^\times$
($\varepsilon^2 = 1$). -/
@[expose]
def IsConjugateSelfDualThreeBlock (τ : G ≃* G) (ε : Sˣ)
    (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂) : Prop :=
  (∀ g : G, τ (τ g) = g) ∧
    ε * ε = 1 ∧
    (∀ g : G,
      B.χ₂ (τ g) = B.μ g * (B.χ₀ g)⁻¹ ∧
        B.χ₁ (τ g) = B.μ g * (B.χ₁ g)⁻¹ ∧
        B.χ₀ (τ g) = B.μ g * (B.χ₂ g)⁻¹) ∧
    (∀ x y, B.pair (B.swap.symm y) (B.swap x) = B.pair x y) ∧
    (∀ g : G,
      B.cocycle01 (τ g) = -((ε : S) • B.swap.symm (B.cocycle12 g)) ∧
        B.cocycle12 (τ g) = -((ε : S) • B.swap (B.cocycle01 g)) ∧
        B.cornerCochain02 (τ g) = B.diagonalPairCochain g - B.cornerCochain02 g)

/-- Anti-diagonal $3 \times 3$ polarization matrix $J_\varepsilon = \mathrm{antidiag}(1,
\varepsilon, 1)$ for $\varepsilon \in S^\times$. -/
@[expose]
def antiDiagPolarization (ε : Sˣ) : Matrix (Fin 3) (Fin 3) S :=
  fun i j ↦ if i.1 + j.1 = 2 then (if i = 1 then (ε : S) else 1) else 0

/-- Concrete three-block GMA extracted from an upper-triangular representation
$\rho : G \to \mathrm{GL}_3(S)$. -/
@[expose] def ofUpperTriangularGL3 (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) S)
    (χ₀ χ₁ χ₂ μ : G →* Sˣ) : TwistedBorelThreeBlockGma S G S S S :=
  ⟨χ₀, χ₁, χ₂, μ, fun g ↦ (ρ g : Matrix (Fin 3) (Fin 3) S) 0 1,
    fun g ↦ (ρ g : Matrix (Fin 3) (Fin 3) S) 1 2,
    fun g ↦ (ρ g : Matrix (Fin 3) (Fin 3) S) 0 2, LinearMap.mul S S, LinearEquiv.refl S S⟩

/-- Any upper-triangular $3 \times 3$ matrix representation $\rho : G \to \mathrm{GL}_3(S)$
satisfies `IsTwistedBorelThreeBlockHom`. -/
theorem isTwistedBorelThreeBlockHom_ofUpperTriangularGL3
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) S) (χ₀ χ₁ χ₂ μ : G →* Sˣ)
    (hdiag : ∀ g : G, (ρ g : Matrix (Fin 3) (Fin 3) S) 0 0 = (χ₀ g : S) ∧
        (ρ g : Matrix (Fin 3) (Fin 3) S) 1 1 = (χ₁ g : S) ∧
        (ρ g : Matrix (Fin 3) (Fin 3) S) 2 2 = (χ₂ g : S))
    (hlow : ∀ g : G, (ρ g : Matrix (Fin 3) (Fin 3) S) 1 0 = 0 ∧
        (ρ g : Matrix (Fin 3) (Fin 3) S) 2 0 = 0 ∧ (ρ g : Matrix (Fin 3) (Fin 3) S) 2 1 = 0) :
    IsTwistedBorelThreeBlockHom (ofUpperTriangularGL3 ρ χ₀ χ₁ χ₂ μ) := by
  refine ⟨fun g h ↦ ?_, fun g h ↦ ?_, fun g h ↦ ?_⟩
  · change (ρ (g * h) : Matrix (Fin 3) (Fin 3) S) 0 1 = _
    rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, (hdiag g).1, (hdiag h).2.1,
      (hlow h).2.2]; simp [ofUpperTriangularGL3, mul_comm]
  · change (ρ (g * h) : Matrix (Fin 3) (Fin 3) S) 1 2 = _
    rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, (hlow g).1, (hdiag g).2.1,
      (hdiag h).2.2]; simp [ofUpperTriangularGL3, mul_comm]
  · change (ρ (g * h) : Matrix (Fin 3) (Fin 3) S) 0 2 = _
    rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, (hdiag g).1, (hdiag h).2.2]
    simp [ofUpperTriangularGL3, mul_comm, add_assoc]

/-- Any upper-triangular $3 \times 3$ representation $\rho : G \to \mathrm{GL}_3(S)$ satisfying the
concrete matrix conjugate-self-duality law $\rho(\tau g) J_\varepsilon \rho(g)^T =
\mu(g) J_\varepsilon$ satisfies `IsConjugateSelfDualThreeBlock`. -/
theorem isConjugateSelfDualThreeBlock_ofUpperTriangularGL3
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) S) (χ₀ χ₁ χ₂ μ : G →* Sˣ)
    (τ : G ≃* G) (hτ : ∀ g, τ (τ g) = g) (ε : Sˣ) (hε : ε * ε = 1)
    (hdiag : ∀ g : G,
      (ρ g : Matrix (Fin 3) (Fin 3) S) 0 0 = (χ₀ g : S) ∧
        (ρ g : Matrix (Fin 3) (Fin 3) S) 1 1 = (χ₁ g : S) ∧
        (ρ g : Matrix (Fin 3) (Fin 3) S) 2 2 = (χ₂ g : S))
    (hlow : ∀ g : G,
      (ρ g : Matrix (Fin 3) (Fin 3) S) 1 0 = 0 ∧
        (ρ g : Matrix (Fin 3) (Fin 3) S) 2 0 = 0 ∧
        (ρ g : Matrix (Fin 3) (Fin 3) S) 2 1 = 0)
    (hcsd : ∀ g : G,
      (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) * antiDiagPolarization ε *
          (ρ g : Matrix (Fin 3) (Fin 3) S)ᵀ =
        (μ g : S) • antiDiagPolarization ε) :
    IsConjugateSelfDualThreeBlock τ ε (ofUpperTriangularGL3 ρ χ₀ χ₁ χ₂ μ) := by
  have hentry : ∀ g i j,
      ((ρ (τ g) : Matrix (Fin 3) (Fin 3) S) * antiDiagPolarization ε *
          (ρ g : Matrix (Fin 3) (Fin 3) S)ᵀ) i j =
        (μ g : S) * antiDiagPolarization ε i j := fun g i j ↦ by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun (hcsd g) i) j
  have hεS : (ε : S) * (ε : S) = 1 := by
    simpa [Units.val_mul] using congrArg Units.val hε
  have hchars : ∀ g : G,
      χ₂ (τ g) = μ g * (χ₀ g)⁻¹ ∧
        χ₁ (τ g) = μ g * (χ₁ g)⁻¹ ∧
        χ₀ (τ g) = μ g * (χ₂ g)⁻¹ := by
    intro g
    have h20 : (χ₂ (τ g) : S) * (χ₀ g : S) = (μ g : S) := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, antiDiagPolarization,
        (hdiag g).1, (hdiag (τ g)).2.2, (hlow (τ g)).2.1, (hlow (τ g)).2.2] using hentry g 2 0
    have h11 : (χ₁ (τ g) : S) * (ε : S) * (χ₁ g : S) = (μ g : S) * (ε : S) := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, antiDiagPolarization,
        (hdiag g).2.1, (hdiag (τ g)).2.1, (hlow g).1, (hlow (τ g)).1] using hentry g 1 1
    have h02 : (χ₀ (τ g) : S) * (χ₂ g : S) = (μ g : S) := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, antiDiagPolarization,
        (hdiag g).2.2, (hdiag (τ g)).1, (hlow g).2.1, (hlow g).2.2] using hentry g 0 2
    refine ⟨Units.ext ?_, Units.ext ?_, Units.ext ?_⟩
    · calc (χ₂ (τ g) : S) = (χ₂ (τ g) : S) * (χ₀ g : S) * ((χ₀ g)⁻¹ : Sˣ) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = (μ g : S) * ((χ₀ g)⁻¹ : Sˣ) := by rw [h20]
    · have h11s : (χ₁ (τ g) : S) * (χ₁ g : S) = (μ g : S) := by
        apply ε.isUnit.mul_right_cancel
        calc (χ₁ (τ g) : S) * (χ₁ g : S) * (ε : S) = (χ₁ (τ g) : S) * (ε : S) * (χ₁ g : S) := by
              ring
          _ = (μ g : S) * (ε : S) := h11
      calc (χ₁ (τ g) : S) = (χ₁ (τ g) : S) * (χ₁ g : S) * ((χ₁ g)⁻¹ : Sˣ) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = (μ g : S) * ((χ₁ g)⁻¹ : Sˣ) := by rw [h11s]
    · calc (χ₀ (τ g) : S) = (χ₀ (τ g) : S) * (χ₂ g : S) * ((χ₂ g)⁻¹ : Sˣ) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = (μ g : S) * ((χ₂ g)⁻¹ : Sˣ) := by rw [h02]
  refine ⟨hτ, hε, hchars, fun x y ↦ mul_comm y x, fun g ↦ ?_⟩
  have h01_eq : (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 1 * (ε : S) * (χ₁ g : S) +
      (χ₀ (τ g) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 1 2 = 0 := by
    have hraw := hentry g 0 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, antiDiagPolarization,
      (hdiag g).2.1, (hdiag (τ g)).1, (hlow g).1] at hraw
    simpa [add_comm] using hraw
  have h10_eq : (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 1 2 * (χ₀ g : S) +
      (χ₁ (τ g) : S) * (ε : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 0 1 = 0 := by
    have hraw := hentry g 1 0
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, antiDiagPolarization,
      (hdiag g).1, (hdiag (τ g)).2.1, (hlow (τ g)).1] at hraw
    simpa [add_comm] using hraw
  have h00_eq : (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 2 * (χ₀ g : S) +
      (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 1 * (ε : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 0 1 +
      (χ₀ (τ g) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 0 2 = 0 := by
    have hraw := hentry g 0 0
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, antiDiagPolarization,
      (hdiag g).1, (hdiag (τ g)).1] at hraw
    simpa [add_comm, add_assoc, add_left_comm] using hraw
  have hinv0 : (χ₀ g : S) * (((χ₀ g)⁻¹ : Sˣ) : S) = 1 := Units.mul_inv (χ₀ g)
  have hinv1 : (χ₁ g : S) * (((χ₁ g)⁻¹ : Sˣ) : S) = 1 := Units.mul_inv (χ₁ g)
  have hμ1 : (((χ₁ (τ g))⁻¹ : Sˣ) : S) * (μ g : S) = (χ₁ g : S) := by
    rw [(hchars g).2.1]; simp [mul_assoc]
  have hμ2 : (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (μ g : S) = (χ₀ g : S) := by
    rw [(hchars g).1]; simp [mul_assoc]
  have h0τ : (χ₀ (τ g) : S) = (μ g : S) * (((χ₂ g)⁻¹ : Sˣ) : S) := by
    rw [(hchars g).2.2, Units.val_mul]
  have h1τ : (χ₁ (τ g) : S) = (μ g : S) * (((χ₁ g)⁻¹ : Sˣ) : S) := by
    rw [(hchars g).2.1, Units.val_mul]
  have hc01 : (((χ₁ (τ g))⁻¹ : Sˣ) : S) * (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 1 =
      -((ε : S) * ((((χ₂ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 1 2)) := by
    have h1 := eq_neg_of_add_eq_zero_left h01_eq
    have hu : (ε : S) * (ε : S) * ((χ₁ g : S) * (((χ₁ g)⁻¹ : Sˣ) : S)) = 1 := by
      rw [hεS, hinv1, mul_one]
    have h2 : (((χ₁ (τ g))⁻¹ : Sˣ) : S) * (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 1 =
        (((χ₁ (τ g))⁻¹ : Sˣ) : S) * ((ε : S) * (((χ₁ g)⁻¹ : Sˣ) : S)) *
          ((ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 1 * (ε : S) * (χ₁ g : S)) := by
      trans (((χ₁ (τ g))⁻¹ : Sˣ) : S) * (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 1 * 1
      · rw [mul_one]
      · rw [← hu]; ring
    rw [h2, h1, h0τ]
    trans -((ε : S) * ((((χ₁ (τ g))⁻¹ : Sˣ) : S) * (μ g : S)) * (((χ₁ g)⁻¹ : Sˣ) : S) *
      ((((χ₂ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 1 2))
    · ring
    · rw [hμ1, mul_assoc (ε : S) (χ₁ g : S), hinv1, mul_one]
  have hc12 : (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 1 2 =
      -((ε : S) * ((((χ₁ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 0 1)) := by
    have h1 := eq_neg_of_add_eq_zero_left h10_eq
    have h2 : (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 1 2 =
        (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (((χ₀ g)⁻¹ : Sˣ) : S) *
          ((ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 1 2 * (χ₀ g : S)) := by
      trans (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 1 2 * 1
      · rw [mul_one]
      · rw [← hinv0]; ring
    rw [h2, h1, h1τ]
    trans -((ε : S) * ((((χ₂ (τ g))⁻¹ : Sˣ) : S) * (μ g : S)) * (((χ₀ g)⁻¹ : Sˣ) : S) *
      ((((χ₁ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 0 1))
    · ring
    · rw [hμ2, mul_assoc (ε : S) (χ₀ g : S), hinv0, mul_one]
  have hb02 : (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 2 =
      ((((χ₁ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 0 1) *
        ((((χ₂ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 1 2) -
        (((χ₂ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 0 2 := by
    have hρ01 : (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 1 =
        -((ε : S) * (χ₁ (τ g) : S) *
          ((((χ₂ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 1 2)) := by
      have hsub := congrArg ((χ₁ (τ g) : S) * ·) hc01
      rw [← mul_assoc, Units.mul_inv, one_mul] at hsub; rw [hsub]; ring
    have hsum0 := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h00_eq)
    have hkill : (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (μ g : S) * (((χ₀ g)⁻¹ : Sˣ) : S) = 1 := by
      rw [hμ2, hinv0]
    have h2 : (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 2 =
        (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (((χ₀ g)⁻¹ : Sˣ) : S) *
          ((ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 2 * (χ₀ g : S)) := by
      trans (((χ₂ (τ g))⁻¹ : Sˣ) : S) * (ρ (τ g) : Matrix (Fin 3) (Fin 3) S) 0 2 * 1
      · rw [mul_one]
      · rw [← hinv0]; ring
    rw [h2, hsum0, h0τ, hρ01, h1τ]
    trans ((((χ₂ (τ g))⁻¹ : Sˣ) : S) * (μ g : S) * (((χ₀ g)⁻¹ : Sˣ) : S)) *
      (((ε : S) * (ε : S)) * ((((χ₁ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 0 1) *
        ((((χ₂ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 1 2) -
        (((χ₂ g)⁻¹ : Sˣ) : S) * (ρ g : Matrix (Fin 3) (Fin 3) S) 0 2)
    · ring
    · rw [hkill, hεS, one_mul, one_mul]
  exact ⟨hc01, hc12, hb02⟩

private lemma cornerCochain02_mul (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂)
    (hhom : IsTwistedBorelThreeBlockHom B) (g h : G) :
    B.cornerCochain02 (g * h) =
      (B.ratio02 g : S) • B.cornerCochain02 h +
        twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12 g h +
        B.cornerCochain02 g := by
  unfold TwistedBorelThreeBlockGma.cornerCochain02 TwistedBorelThreeBlockGma.ratio02
    twistedCupProduct TwistedBorelThreeBlockGma.ratio12 TwistedBorelThreeBlockGma.cocycle01
    TwistedBorelThreeBlockGma.cocycle12
  rw [hhom.2.2 g h, map_mul, mul_inv, Units.val_mul, smul_add, smul_add, smul_smul, smul_smul]
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, LinearMap.map_smul, LinearMap.smul_apply,
    smul_smul, Units.val_mul]
  have hA : (((B.χ₂ g)⁻¹ : Sˣ) : S) * (((B.χ₂ h)⁻¹ : Sˣ) : S) * (B.χ₀ g : S) =
      (B.χ₀ g : S) * (((B.χ₂ g)⁻¹ : Sˣ) : S) * (((B.χ₂ h)⁻¹ : Sˣ) : S) := by ring
  have hC : (((B.χ₂ g)⁻¹ : Sˣ) : S) * (((B.χ₂ h)⁻¹ : Sˣ) : S) * (B.χ₂ h : S) =
      (((B.χ₂ g)⁻¹ : Sˣ) : S) := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hB : (((B.χ₂ g)⁻¹ : Sˣ) : S) * (((B.χ₂ h)⁻¹ : Sˣ) : S) =
      (B.χ₁ g : S) * (((B.χ₂ g)⁻¹ : Sˣ) : S) *
        ((((B.χ₁ g)⁻¹ : Sˣ) : S) * (((B.χ₂ h)⁻¹ : Sˣ) : S)) := by
    calc (((B.χ₂ g)⁻¹ : Sˣ) : S) * (((B.χ₂ h)⁻¹ : Sˣ) : S)
        = ((B.χ₁ g : S) * (((B.χ₁ g)⁻¹ : Sˣ) : S)) *
            ((((B.χ₂ g)⁻¹ : Sˣ) : S) * (((B.χ₂ h)⁻¹ : Sˣ) : S)) := by rw [Units.mul_inv, one_mul]
      _ = _ := by ring
  rw [hA, hC, hB]

private lemma normalized_cocycle_of_hom {M : Type*} [AddCommGroup M] [Module S M]
    (χa χb : G →* Sˣ) (ρ : G → M)
    (hρ : ∀ g h : G, ρ (g * h) = (χa g : S) • ρ h + (χb h : S) • ρ g) :
    IsTwistedOneCocycle (χa * χb⁻¹) (fun g ↦ (((χb g)⁻¹ : Sˣ) : S) • ρ g) := by
  intro g h; dsimp only
  rw [hρ g h, map_mul, mul_inv, Units.val_mul, smul_add, smul_smul, smul_smul]
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, smul_smul, Units.val_mul]
  have hL : (((χb g)⁻¹ : Sˣ) : S) * (((χb h)⁻¹ : Sˣ) : S) * (χa g : S) =
      (χa g : S) * (((χb g)⁻¹ : Sˣ) : S) * (((χb h)⁻¹ : Sˣ) : S) := by ring
  have hR : (((χb g)⁻¹ : Sˣ) : S) * (((χb h)⁻¹ : Sˣ) : S) * (χb h : S) =
      (((χb g)⁻¹ : Sˣ) : S) := by rw [mul_assoc, Units.inv_mul, mul_one]
  rw [hL, hR]

/-- **Twisted Borel Three-Block GMA Minus-Sector Cup Product Theorem**
(Bellaïche--Chenevier 2009 Ch. 9; Berger--Klosin 2013):
for any conjugate-self-dual three-block twisted Borel GMA representation $B$ over a commutative
ring $S$ with $2 \cdot \mathrm{inv2} = 1$:
1. $c_{01} \in Z^1(G, M_{01}(r_{01}))$, $c_{12} \in Z^1(G, M_{12}(r_{12}))$, and
   $c_{01} \cup c_{12} \in Z^2(G, M_{02}(r_{02}))$;
2. sector completeness holds: $b_{02}^+ + b_{02}^- = b_{02}$ and
   $(c_{01} \cup c_{12})^+ + (c_{01} \cup c_{12})^- = c_{01} \cup c_{12}$;
3. $(c_{01} \cup c_{12})^+ = d_1(-\mathrm{inv2} \cdot \mathrm{pair}(c_{01}, c_{12}))$ and
   $b_{02}^+ = \mathrm{inv2} \cdot \mathrm{pair}(c_{01}, c_{12})$;
4. $b_{02}^-$ is $\tau$-anti-invariant and kills the minus-sector cup product obstruction:
   $d_1(-b_{02}^-) = (c_{01} \cup c_{12})^-$. -/
theorem twistedBorelThreeBlockGma_cupProduct_minusSector
    (τ : G ≃* G) (ε : Sˣ) {inv2 : S} (h2 : (2 : S) * inv2 = 1)
    (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂)
    (hhom : IsTwistedBorelThreeBlockHom B)
    (hcsd : IsConjugateSelfDualThreeBlock τ ε B) :
    IsTwistedOneCocycle B.ratio01 B.cocycle01 ∧
      IsTwistedOneCocycle B.ratio12 B.cocycle12 ∧
      IsTwistedTwoCocycle B.ratio02
        (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) ∧
      (∀ g : G, plusSector1 τ inv2 B.cornerCochain02 g +
          minusSector1 τ inv2 B.cornerCochain02 g = B.cornerCochain02 g) ∧
      (∀ g h : G,
        plusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h +
          minusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h =
          twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12 g h) ∧
      (∀ g h : G,
        plusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h =
          twistedCoboundary1 B.ratio02 (fun x ↦ -(inv2 • B.diagonalPairCochain x)) g h) ∧
      (∀ g : G, plusSector1 τ inv2 B.cornerCochain02 g = inv2 • B.diagonalPairCochain g) ∧
      (∀ g : G, tauPullback1 τ (minusSector1 τ inv2 B.cornerCochain02) g =
        -(minusSector1 τ inv2 B.cornerCochain02 g)) ∧
      (∀ g h : G,
        minusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h =
          twistedCoboundary1 B.ratio02
            (fun x ↦ -(minusSector1 τ inv2 B.cornerCochain02 x)) g h) := by
  have h01 : IsTwistedOneCocycle B.ratio01 B.cocycle01 :=
    normalized_cocycle_of_hom B.χ₀ B.χ₁ B.ρ₀₁ hhom.1
  have h12 : IsTwistedOneCocycle B.ratio12 B.cocycle12 :=
    normalized_cocycle_of_hom B.χ₁ B.χ₂ B.ρ₁₂ hhom.2.1
  have h2coc : IsTwistedTwoCocycle B.ratio02
      (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) := by
    rw [B.ratio02_eq_mul]; exact isTwistedTwoCocycle_twistedCupProduct B.pair h01 h12
  have hcomp1 := plusSector1_add_minusSector1 τ h2 B.cornerCochain02
  have hcomp2 := plusSector2_add_minusSector2 τ h2
    (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12)
  have hb02_cob : ∀ g h : G,
      twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12 g h =
        twistedCoboundary1 B.ratio02 (fun x ↦ -(B.cornerCochain02 x)) g h := by
    intro g h; unfold twistedCoboundary1; dsimp only
    rw [cornerCochain02_mul B hhom g h]; simp only [smul_neg, neg_add]; abel
  have hr12_swap : ∀ g : G, B.ratio12 (τ g) = B.ratio01 g := fun g ↦ by
    rcases hcsd.2.2.1 g with ⟨h2τ, h1τ, _⟩
    apply Units.ext
    simp only [TwistedBorelThreeBlockGma.ratio12, TwistedBorelThreeBlockGma.ratio01,
      MonoidHom.mul_apply, MonoidHom.inv_apply, h1τ, h2τ, mul_inv, inv_inv, Units.val_mul]
    calc (B.μ g : S) * (((B.χ₁ g)⁻¹ : Sˣ) : S) * ((((B.μ g)⁻¹ : Sˣ) : S) * (B.χ₀ g : S))
        = ((B.μ g : S) * (((B.μ g)⁻¹ : Sˣ) : S)) * ((B.χ₀ g : S) * (((B.χ₁ g)⁻¹ : Sˣ) : S)) := by
          ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  have hr02_fix : ∀ g : G, B.ratio02 (τ g) = B.ratio02 g := fun g ↦ by
    rcases hcsd.2.2.1 g with ⟨h2τ, _, h0τ⟩
    apply Units.ext
    simp only [TwistedBorelThreeBlockGma.ratio02, MonoidHom.mul_apply, MonoidHom.inv_apply,
      h0τ, h2τ, mul_inv, inv_inv, Units.val_mul]
    calc (B.μ g : S) * (((B.χ₂ g)⁻¹ : Sˣ) : S) * ((((B.μ g)⁻¹ : Sˣ) : S) * (B.χ₀ g : S))
        = ((B.μ g : S) * (((B.μ g)⁻¹ : Sˣ) : S)) * ((B.χ₀ g : S) * (((B.χ₂ g)⁻¹ : Sˣ) : S)) := by
          ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  have hplus_cup : ∀ g h : G,
      plusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h =
        twistedCoboundary1 B.ratio02 (fun x ↦ -(inv2 • B.diagonalPairCochain x)) g h := by
    rw [B.ratio02_eq_mul]
    exact (dualPair_cupProduct_plusSector_coboundary τ ε hcsd.2.1 hr12_swap B.pair B.swap
      hcsd.2.2.2.1 h01 h12 (fun g ↦ (hcsd.2.2.2.2 g).1) (fun g ↦ (hcsd.2.2.2.2 g).2.1)).2
  have hplus_b02 : ∀ g : G,
      plusSector1 τ inv2 B.cornerCochain02 g = inv2 • B.diagonalPairCochain g := fun g ↦ by
    unfold plusSector1; rw [(hcsd.2.2.2.2 g).2.2]; congr 1; abel
  have hanti_b02 : ∀ g : G,
      tauPullback1 τ (minusSector1 τ inv2 B.cornerCochain02) g =
        -(minusSector1 τ inv2 B.cornerCochain02 g) :=
    fun g ↦ (tauPullback1_sectors hcsd.1 inv2 B.cornerCochain02 g).2
  have hminus_cup : ∀ g h : G,
      minusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h =
        twistedCoboundary1 B.ratio02
          (fun x ↦ -(minusSector1 τ inv2 B.cornerCochain02 x)) g h := fun g h ↦ by
    have hcob_minus := (twistedCoboundary1_sectors hr02_fix inv2
      (fun x ↦ -(B.cornerCochain02 x)) g h).2.2
    have hfun_eq : minusSector1 τ inv2 (fun y ↦ -(B.cornerCochain02 y)) =
        fun x ↦ -(minusSector1 τ inv2 B.cornerCochain02 x) := funext fun x ↦ by
      unfold minusSector1; rw [← smul_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]
    rw [hfun_eq] at hcob_minus
    rw [hcob_minus]; unfold minusSector2; rw [hb02_cob g h, hb02_cob (τ g) (τ h)]
  exact ⟨h01, h12, h2coc, hcomp1, hcomp2, hplus_cup, hplus_b02, hanti_b02, hminus_cup⟩

/-- **Minus-Sector $1$-Cocycle Descent Modulo $\mathrm{im}(\mathrm{pair})$**:
passing to $M_{02} / \mathrm{im}(\mathrm{pair})$, the corner $b_{02}$ defines a genuine
$\tau$-anti-invariant twisted $1$-cocycle in
$Z^1(G, (M_{02} / \mathrm{im}(\mathrm{pair}))(r_{02}))^-$. -/
theorem twistedBorelThreeBlockGma_corner_minusSector_oneCocycle_mod_pair
    (τ : G ≃* G) (ε : Sˣ) (B : TwistedBorelThreeBlockGma S G M₀₁ M₁₂ M₀₂)
    (hhom : IsTwistedBorelThreeBlockHom B)
    (hcsd : IsConjugateSelfDualThreeBlock τ ε B) :
    let q : G → M₀₂ ⧸ B.pairRange := fun g ↦ Submodule.Quotient.mk (B.cornerCochain02 g)
    IsTwistedOneCocycle B.ratio02 q ∧ ∀ g : G, q (τ g) = -(q g) := by
  dsimp only
  have hpair_zero : ∀ x y, (Submodule.Quotient.mk (B.pair x y) : M₀₂ ⧸ B.pairRange) = 0 := by
    intro x y; rw [Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span ⟨x, y, rfl⟩
  refine ⟨fun g h ↦ ?_, fun g ↦ ?_⟩
  · dsimp only
    rw [cornerCochain02_mul B hhom g h]
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
    have hcup0 : (Submodule.Quotient.mk
        (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12 g h) : M₀₂ ⧸ B.pairRange) =
        0 := by
      unfold twistedCupProduct
      rw [Submodule.Quotient.mk_smul, hpair_zero, smul_zero]
    rw [hcup0, add_zero]
  · rw [(hcsd.2.2.2.2 g).2.2, Submodule.Quotient.mk_sub,
      TwistedBorelThreeBlockGma.diagonalPairCochain, hpair_zero, zero_sub]

end TwistedBorelThreeBlockGmaSection

/-! ### Section 3: Hecke Congruence Annihilator and Polynomial-Logarithmic Bound -/

section CongruenceAnnihilator

/-- Matrix of left multiplication by $T_q \in \mathbb{T}_0$ in a finite $\mathbb{Z}$-basis $b$. -/
@[expose] def heckeEndMatrix {𝕋₀ : Type*} [CommRing 𝕋₀] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ 𝕋₀) (Tq : 𝕋₀) : Matrix (Fin r) (Fin r) ℤ :=
  LinearMap.toMatrix b b (Algebra.lmul ℤ 𝕋₀ Tq)

/-- **Eisenstein Congruence Annihilator** $\Delta_{\mathrm{cong}} = \chi_{T_q}(E_q) \in \mathbb{Z}$,
the characteristic polynomial of $T_q \in \mathrm{End}_{\mathbb{Z}}(\mathbb{T}_0)$ evaluated at
the Eisenstein eigenvalue $E_q \in \mathbb{Z}$. -/
@[expose] def heckeCongruenceAnnihilator {𝕋₀ : Type*} [CommRing 𝕋₀] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ 𝕋₀) (Tq : 𝕋₀) (Eq : ℤ) : ℤ :=
  (heckeEndMatrix b Tq).charpoly.eval Eq

/-- **Cayley--Hamilton Annihilation**: whenever $T_q - E_q \in I_{\mathrm{Eis}}$, the congruence
annihilator $\Delta_{\mathrm{cong}} = \chi_{T_q}(E_q)$ lies in $I_{\mathrm{Eis}} \cap \mathbb{Z}$
and annihilates $\mathbb{T}_0 / I_{\mathrm{Eis}}$. -/
theorem heckeCongruenceAnnihilator_mem_ideal {𝕋₀ : Type*} [CommRing 𝕋₀] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ 𝕋₀) (Tq : 𝕋₀) (Eq : ℤ) {I_Eis : Ideal 𝕋₀}
    (hEis : Tq - (Eq : 𝕋₀) ∈ I_Eis) :
    (heckeCongruenceAnnihilator b Tq Eq : 𝕋₀) ∈ I_Eis := by
  let M : Matrix (Fin r) (Fin r) ℤ := heckeEndMatrix b Tq
  let P : Polynomial ℤ := M.charpoly
  have hCH_end : Polynomial.aeval (Algebra.lmul ℤ 𝕋₀ Tq) P = 0 := by
    have hmap := congrArg (LinearMap.toMatrixAlgEquiv b).symm (Matrix.aeval_self_charpoly M)
    rw [map_zero] at hmap
    have h1 := Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b).symm.toAlgHom M P
    have hM : (LinearMap.toMatrixAlgEquiv b).symm.toAlgHom M = Algebra.lmul ℤ 𝕋₀ Tq :=
      (LinearMap.toMatrixAlgEquiv b).symm_apply_apply _
    rw [hM] at h1; exact h1.trans hmap
  have hCH_ring : Polynomial.aeval Tq P = 0 := by
    have ha := Polynomial.aeval_algHom_apply (Algebra.lmul ℤ 𝕋₀) Tq P
    simpa using congrArg (fun f : Module.End ℤ 𝕋₀ ↦ f 1) (ha.symm.trans hCH_end)
  obtain ⟨Q, hQ⟩ : (Polynomial.X - Polynomial.C Eq) ∣ (P - Polynomial.C (P.eval Eq)) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  have heval := congrArg (Polynomial.aeval Tq) hQ
  simp only [map_sub, map_mul, Polynomial.aeval_X, hCH_ring, zero_sub] at heval
  have hneg : -((heckeCongruenceAnnihilator b Tq Eq : ℤ) : 𝕋₀) ∈ I_Eis := by
    have hC : (Polynomial.aeval Tq) (Polynomial.C (P.eval Eq)) =
        ((heckeCongruenceAnnihilator b Tq Eq : ℤ) : 𝕋₀) := by
      simp [heckeCongruenceAnnihilator, P, M]
    rw [← hC, heval]; have hEqC : (Polynomial.aeval Tq) (Polynomial.C Eq) = (Eq : 𝕋₀) := by simp
    rw [hEqC]; exact I_Eis.mul_mem_right _ hEis
  exact (I_Eis.neg_mem_iff).mp hneg

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ ↦ ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma multiset_prod_bounds_real {α : Type*} (s : Multiset α) (f : α → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hf : ∀ x ∈ s, a ≤ f x ∧ f x ≤ b) :
    a ^ s.card ≤ (s.map f).prod ∧ (s.map f).prod ≤ b ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have hx := hf x (Multiset.mem_cons_self x t)
    have ht := ih fun y hy ↦ hf y (Multiset.mem_cons_of_mem hy)
    have hfx_nn : 0 ≤ f x := ha.trans hx.1
    have ht_nn : 0 ≤ (t.map f).prod := (pow_nonneg ha _).trans ht.1
    have hb : 0 ≤ b := hfx_nn.trans hx.2
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact ⟨mul_le_mul hx.1 ht.1 (pow_nonneg ha _) hfx_nn,
      mul_le_mul hx.2 ht.2 ht_nn hb⟩

/-- **Spectral Factorization and Archimedean Bounds for `heckeCongruenceAnnihilator`**:
if every complex root of $\chi_{T_q}$ is a tempered Satake trace at $(e, q)$ ($e \ge 1$, $q \ge 7$)
and $E_q$ is a twisted Borel Eisenstein trace, then $\Delta_{\mathrm{cong}} \ne 0$,
$4^r \le |\Delta_{\mathrm{cong}}| \le (q^{2e} + 4 q^e + 1)^r$, and
$\log |\Delta_{\mathrm{cong}}| \le 3 r e \log q$. -/
theorem heckeCongruenceAnnihilator_spectral_bounds
    (D : FixedQuadraticU3Datum) (he : 1 ≤ D.e) (hq : 7 ≤ D.q)
    {𝕋₀ : Type*} [CommRing 𝕋₀] {r : ℕ} (b : Module.Basis (Fin r) ℤ 𝕋₀)
    (Tq : 𝕋₀) (Eq : ℤ)
    (hu : ∃ u : Fin 3 → ℂ, (∀ j, ‖u j‖ = 1) ∧ (Eq : ℂ) = twistedBorelEisensteinTrace D.e D.q u)
    (hspec : ∀ μ : ℂ, ((heckeEndMatrix b Tq).charpoly.map (Int.castRingHom ℂ)).IsRoot μ →
      ∃ α : Fin 3 → ℂ, (∀ j, ‖α j‖ = 1) ∧ μ = temperedSatakeTrace D.e D.q α) :
    heckeCongruenceAnnihilator b Tq Eq ≠ 0 ∧
      (4 : ℝ) ^ r ≤ ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ) ∧
      ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ) ≤
        ((D.q : ℝ) ^ (2 * D.e) + 4 * (D.q : ℝ) ^ D.e + 1) ^ r ∧
      Real.log ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ) ≤
        3 * (r : ℝ) * (D.e : ℝ) * Real.log (D.q : ℝ) := by
  obtain ⟨u, hu_norm, hu_eq⟩ := hu
  let P_C : Polynomial ℂ := (heckeEndMatrix b Tq).charpoly.map (Int.castRingHom ℂ)
  have hmonic : P_C.Monic := (Matrix.charpoly_monic _).map _
  have hdeg : P_C.natDegree = r := by
    rw [((Matrix.charpoly_monic (heckeEndMatrix b Tq)).natDegree_map (Int.castRingHom ℂ)),
      Matrix.charpoly_natDegree_eq_dim]
    simp
  have hsplits : P_C.Splits := IsAlgClosed.splits P_C
  have hcard : P_C.roots.card = r := hsplits.natDegree_eq_card_roots.symm.trans hdeg
  have heval_C : ((heckeCongruenceAnnihilator b Tq Eq : ℤ) : ℂ) =
      (P_C.roots.map fun μ ↦ (Eq : ℂ) - μ).prod := by
    unfold heckeCongruenceAnnihilator
    have h1 : (((heckeEndMatrix b Tq).charpoly.eval Eq : ℤ) : ℂ) = P_C.eval (Eq : ℂ) := by
      simp [P_C]
    rw [h1, hsplits.eval_eq_prod_roots_of_monic hmonic (Eq : ℂ)]
  have hnorm_eq : ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ) =
      (P_C.roots.map fun μ ↦ ‖(Eq : ℂ) - μ‖).prod := by
    have h1 : ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ) =
        ‖((heckeCongruenceAnnihilator b Tq Eq : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [h1, heval_C, norm_multiset_prod_complex, Multiset.map_map]
    rfl
  have hfactor : ∀ μ ∈ P_C.roots,
      (4 : ℝ) ≤ ‖(Eq : ℂ) - μ‖ ∧
        ‖(Eq : ℂ) - μ‖ ≤ (D.q : ℝ) ^ (2 * D.e) + 4 * (D.q : ℝ) ^ D.e + 1 := by
    intro μ hμ
    have hroot : P_C.IsRoot μ := (Polynomial.mem_roots hmonic.ne_zero).mp hμ
    obtain ⟨α, hα_norm, rfl⟩ := hspec μ hroot
    rw [hu_eq]
    have hgap := definiteU3_satake_vs_eisenstein_trace_gap_gt_four D he hq u α hu_norm hα_norm
    exact ⟨hgap.2.1.le, hgap.2.2⟩
  have hbd := multiset_prod_bounds_real P_C.roots (fun μ ↦ ‖(Eq : ℂ) - μ‖) (by norm_num) hfactor
  rw [hcard, ← hnorm_eq] at hbd
  have hne : heckeCongruenceAnnihilator b Tq Eq ≠ 0 := by
    intro h0
    have hlow := hbd.1
    rw [h0, Int.natAbs_zero, Nat.cast_zero] at hlow
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
    linarith
  have hpos_abs : (0 : ℝ) < ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ) :=
    lt_of_lt_of_le (by positivity) hbd.1
  have hlog : Real.log ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ) ≤
      3 * (r : ℝ) * (D.e : ℝ) * Real.log (D.q : ℝ) := by
    have hlog1 := Real.log_le_log hpos_abs hbd.2
    rw [Real.log_pow] at hlog1
    have hcap := (log_eisensteinTraceGapCap_le (by omega : 5 ≤ D.q) he).2
    have hmul : (r : ℝ) * Real.log ((D.q : ℝ) ^ (2 * D.e) + 4 * (D.q : ℝ) ^ D.e + 1) ≤
        (r : ℝ) * (3 * (D.e : ℝ) * Real.log (D.q : ℝ)) :=
      mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg r)
    linarith
  exact ⟨hne, hbd.1, hbd.2, hlog⟩

/-- **Prime-Power Congruence Divisibility**: any ring homomorphism
$\varphi : \mathbb{T}_0 / I_{\mathrm{Eis}} \to \mathbb{Z} / \ell^m \mathbb{Z}$ forces every
integer annihilator $\Delta \in I_{\mathrm{Eis}} \cap \mathbb{Z}$ to satisfy $\ell^m \mid \Delta$,
and (when $\Delta \ne 0$) $m \log \ell \le \log |\Delta|$. -/
theorem primePow_dvd_annihilator_of_quotient_hom {𝕋₀ : Type*} [CommRing 𝕋₀]
    {I_Eis : Ideal 𝕋₀} {Δ : ℤ} (hΔ_mem : (Δ : 𝕋₀) ∈ I_Eis) (hΔ_ne : Δ ≠ 0)
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (φ : 𝕋₀ ⧸ I_Eis →+* ZMod (ℓ ^ m)) :
    ((ℓ ^ m : ℕ) : ℤ) ∣ Δ ∧ (m : ℝ) * Real.log (ℓ : ℝ) ≤ Real.log (Δ.natAbs : ℝ) := by
  have h0 : φ (Ideal.Quotient.mk I_Eis (Δ : 𝕋₀)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hΔ_mem, map_zero]
  have hdvd : ((ℓ ^ m : ℕ) : ℤ) ∣ Δ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd Δ (ℓ ^ m)).mp (by simpa [map_intCast] using h0)
  have hle_nat : ℓ ^ m ≤ Δ.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ_ne) (Int.natCast_dvd.mp hdvd)
  have hpow_pos : (0 : ℝ) < ((ℓ ^ m : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Nat.pos_of_ne_zero (by omega)) m
  have hlog := Real.log_le_log hpow_pos
    (by exact_mod_cast hle_nat : ((ℓ ^ m : ℕ) : ℝ) ≤ (Δ.natAbs : ℝ))
  rw [Nat.cast_pow, Real.log_pow] at hlog
  exact ⟨hdvd, hlog⟩

/-- **Fixed-Quadratic-Field Definite-$\mathrm{U}(3)$ Congruence Annihilator Polynomial-Logarithmic
Bound**: combining Mod 1's polynomial dimension bound $\dim M \le C_d q_0^9 e^3$ with split-prime
Satake--Eisenstein trace separation $> 4$ and Cayley--Hamilton annihilation proves:
1. $\Delta_{\mathrm{cong}} \in I_{\mathrm{Eis}} \cap \mathbb{Z}$, $\Delta_{\mathrm{cong}} \ne 0$,
   and $|\Delta_{\mathrm{cong}}| \ge 4^r$;
2. $\log |\Delta_{\mathrm{cong}}| \le 3 C_d (\log q) q_0^9 e^4$;
3. every prime-power congruence quotient $\mathbb{T}_0 / I_{\mathrm{Eis}} \to
   \mathbb{Z} / \ell^m \mathbb{Z}$ ($\ell \ge 1$) satisfies $\ell^m \mid \Delta_{\mathrm{cong}}$
   and $m \log \ell \le 3 C_d (\log q) q_0^9 e^4$. -/
theorem definiteU3_congruence_annihilator_log_poly_bound
    (D : FixedQuadraticU3Datum) (he : 1 ≤ D.e) (hq : 7 ≤ D.q)
    {G : Type*} [Group G] (Γ K₁ K' : Subgroup G) (hK : K' ≤ K₁) (hidx : K'.relIndex K₁ ≠ 0)
    [Fintype (DoubleCosetSpace Γ K₁)]
    (hstab : ∀ g : G, Finite (arithStabilizer Γ K₁ g))
    (hmass : weightedGenusMass Γ K₁ = D.genusMass)
    {S_d κ_d : ℕ}
    (hS : ∀ x : DoubleCosetSpace Γ K', arithStabilizerCard Γ K' x ≤ S_d)
    (hκ : (K'.relIndex K₁ : ℚ) ≤ (κ_d : ℚ) * (D.q₀ : ℚ) ^ 9)
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 Γ V)
    (hdimV : (Module.finrank 𝕜 V : ℤ) ≤ u3WeylDim (2 * (D.e : ℤ)) (D.e : ℤ) 0)
    {𝕋₀ : Type*} [CommRing 𝕋₀] {r : ℕ} (b : Module.Basis (Fin r) ℤ 𝕋₀)
    (hrank : r ≤ Module.finrank 𝕜 (algModFormSubmodule Γ K' ρ))
    (Tq : 𝕋₀) (Eq : ℤ) {I_Eis : Ideal 𝕋₀} (hEis : Tq - (Eq : 𝕋₀) ∈ I_Eis)
    (hu : ∃ u : Fin 3 → ℂ, (∀ j, ‖u j‖ = 1) ∧ (Eq : ℂ) = twistedBorelEisensteinTrace D.e D.q u)
    (hspec : ∀ μ : ℂ, ((heckeEndMatrix b Tq).charpoly.map (Int.castRingHom ℂ)).IsRoot μ →
      ∃ α : Fin 3 → ℂ, (∀ j, ‖α j‖ = 1) ∧ μ = temperedSatakeTrace D.e D.q α) :
    let Δ := heckeCongruenceAnnihilator b Tq Eq
    (Δ : 𝕋₀) ∈ I_Eis ∧
      Δ ≠ 0 ∧
      (4 : ℝ) ^ r ≤ (Δ.natAbs : ℝ) ∧
      Real.log (Δ.natAbs : ℝ) ≤
        3 * (fixedQuadDimConst S_d κ_d D.genusMass : ℝ) * Real.log (D.q : ℝ) *
          (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4 ∧
      (∀ {ℓ m : ℕ}, 1 ≤ ℓ → (𝕋₀ ⧸ I_Eis →+* ZMod (ℓ ^ m)) →
        ((ℓ ^ m : ℕ) : ℤ) ∣ Δ ∧
          (m : ℝ) * Real.log (ℓ : ℝ) ≤
            3 * (fixedQuadDimConst S_d κ_d D.genusMass : ℝ) * Real.log (D.q : ℝ) *
              (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) := by
  dsimp only
  have hmem := heckeCongruenceAnnihilator_mem_ideal b Tq Eq hEis
  have hsb := heckeCongruenceAnnihilator_spectral_bounds D he hq b Tq Eq hu hspec
  have hdim_q := definiteU3_principalCongruence_dim_le_poly D he Γ K₁ K' hK hidx hstab hmass
    hS hκ ρ hdimV
  have hr_q : (r : ℚ) ≤ fixedQuadDimConst S_d κ_d D.genusMass * (D.q₀ : ℚ) ^ 9 * (D.e : ℚ) ^ 3 :=
    (Nat.cast_le.mpr hrank).trans hdim_q
  have hr_r : (r : ℝ) ≤ (fixedQuadDimConst S_d κ_d D.genusMass : ℝ) *
      (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 3 := by exact_mod_cast hr_q
  have hlogq_nonneg : 0 ≤ Real.log (D.q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D.q))
  have hfactor_nonneg : 0 ≤ 3 * (D.e : ℝ) * Real.log (D.q : ℝ) := by positivity
  have hlog_poly : Real.log ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ) ≤
      3 * (fixedQuadDimConst S_d κ_d D.genusMass : ℝ) * Real.log (D.q : ℝ) *
        (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4 := by
    calc
      Real.log ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ)
          ≤ 3 * (r : ℝ) * (D.e : ℝ) * Real.log (D.q : ℝ) := hsb.2.2.2
      _ = (r : ℝ) * (3 * (D.e : ℝ) * Real.log (D.q : ℝ)) := by ring
      _ ≤ ((fixedQuadDimConst S_d κ_d D.genusMass : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 3) *
            (3 * (D.e : ℝ) * Real.log (D.q : ℝ)) :=
          mul_le_mul_of_nonneg_right hr_r hfactor_nonneg
      _ = 3 * (fixedQuadDimConst S_d κ_d D.genusMass : ℝ) * Real.log (D.q : ℝ) *
            (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4 := by ring
  refine ⟨hmem, hsb.1, hsb.2.1, hlog_poly, fun hℓ φ ↦ ?_⟩
  have hpp := primePow_dvd_annihilator_of_quotient_hom hmem hsb.1 hℓ φ
  exact ⟨hpp.1, hpp.2.trans hlog_poly⟩

/-- **Combined Twisted Borel GMA and Congruence Annihilator Synthesis**:
pairs `twistedBorelThreeBlockGma_cupProduct_minusSector` over $\mathbb{T}_0 / I_{\mathrm{Eis}}$
with `definiteU3_congruence_annihilator_log_poly_bound`. -/
theorem definiteU3_threeBlockGma_congruence_synthesis
    (D : FixedQuadraticU3Datum) (he : 1 ≤ D.e) (hq : 7 ≤ D.q)
    {G : Type*} [Group G] (Γ K₁ K' : Subgroup G) (hK : K' ≤ K₁) (hidx : K'.relIndex K₁ ≠ 0)
    [Fintype (DoubleCosetSpace Γ K₁)]
    (hstab : ∀ g : G, Finite (arithStabilizer Γ K₁ g))
    (hmass : weightedGenusMass Γ K₁ = D.genusMass)
    {S_d κ_d : ℕ} (hS : ∀ x : DoubleCosetSpace Γ K', arithStabilizerCard Γ K' x ≤ S_d)
    (hκ : (K'.relIndex K₁ : ℚ) ≤ (κ_d : ℚ) * (D.q₀ : ℚ) ^ 9)
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 Γ V)
    (hdimV : (Module.finrank 𝕜 V : ℤ) ≤ u3WeylDim (2 * (D.e : ℤ)) (D.e : ℤ) 0)
    {𝕋₀ : Type*} [CommRing 𝕋₀] {r : ℕ} (b : Module.Basis (Fin r) ℤ 𝕋₀)
    (hrank : r ≤ Module.finrank 𝕜 (algModFormSubmodule Γ K' ρ))
    (Tq : 𝕋₀) (Eq : ℤ) {I_Eis : Ideal 𝕋₀} (hEis : Tq - (Eq : 𝕋₀) ∈ I_Eis)
    (hu : ∃ u : Fin 3 → ℂ, (∀ j, ‖u j‖ = 1) ∧ (Eq : ℂ) = twistedBorelEisensteinTrace D.e D.q u)
    (hspec : ∀ μ : ℂ, ((heckeEndMatrix b Tq).charpoly.map (Int.castRingHom ℂ)).IsRoot μ →
      ∃ α : Fin 3 → ℂ, (∀ j, ‖α j‖ = 1) ∧ μ = temperedSatakeTrace D.e D.q α)
    {ΓG M₀₁ M₁₂ M₀₂ : Type*} [Group ΓG] [AddCommGroup M₀₁] [Module (𝕋₀ ⧸ I_Eis) M₀₁]
    [AddCommGroup M₁₂] [Module (𝕋₀ ⧸ I_Eis) M₁₂] [AddCommGroup M₀₂] [Module (𝕋₀ ⧸ I_Eis) M₀₂]
    (τ : ΓG ≃* ΓG) (ε : (𝕋₀ ⧸ I_Eis)ˣ) {inv2 : 𝕋₀ ⧸ I_Eis} (h2 : (2 : 𝕋₀ ⧸ I_Eis) * inv2 = 1)
    (B : TwistedBorelThreeBlockGma (𝕋₀ ⧸ I_Eis) ΓG M₀₁ M₁₂ M₀₂)
    (hhom : IsTwistedBorelThreeBlockHom B) (hcsd : IsConjugateSelfDualThreeBlock τ ε B) :
    (∀ g : ΓG, plusSector1 τ inv2 B.cornerCochain02 g +
        minusSector1 τ inv2 B.cornerCochain02 g = B.cornerCochain02 g) ∧
      (∀ g h : ΓG,
        plusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h +
          minusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h =
          twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12 g h) ∧
      (∀ g h : ΓG,
        minusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h =
          twistedCoboundary1 B.ratio02 (fun x ↦ -(minusSector1 τ inv2 B.cornerCochain02 x)) g h) ∧
      ((heckeCongruenceAnnihilator b Tq Eq : 𝕋₀) ∈ I_Eis ∧
        heckeCongruenceAnnihilator b Tq Eq ≠ 0 ∧
        Real.log ((heckeCongruenceAnnihilator b Tq Eq).natAbs : ℝ) ≤
          3 * (fixedQuadDimConst S_d κ_d D.genusMass : ℝ) * Real.log (D.q : ℝ) *
            (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) := by
  have hg := twistedBorelThreeBlockGma_cupProduct_minusSector τ ε h2 B hhom hcsd
  have ha := definiteU3_congruence_annihilator_log_poly_bound D he hq Γ K₁ K' hK hidx hstab
    hmass hS hκ ρ hdimV b hrank Tq Eq hEis hu hspec
  exact ⟨hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.2.2.2, ha.1, ha.2.1, ha.2.2.2.1⟩

end CongruenceAnnihilator

/-! ### Section 4: Closed `0`-Binder Ground Realizations and Drop-One Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Concrete finite Borel group $B_3(\mathbb{Z}/5\mathbb{Z})$ of upper-triangular matrices
$\mathrm{diag}(u, 1, u^{-1})$ with unipotent entries $(x, y, z) \in (\mathbb{Z}/5\mathbb{Z})^3$. -/
@[ext] structure TwistedBorelMod5 : Type where
  /-- Diagonal torus unit $u \in (\mathbb{Z}/5\mathbb{Z})^\times$. -/ u : (ZMod 5)ˣ
  /-- Normalized $(0, 1)$-entry $x \in \mathbb{Z}/5\mathbb{Z}$. -/ x : ZMod 5
  /-- Normalized $(1, 2)$-entry $y \in \mathbb{Z}/5\mathbb{Z}$. -/ y : ZMod 5
  /-- Normalized $(0, 2)$-entry $z \in \mathbb{Z}/5\mathbb{Z}$. -/ z : ZMod 5

/-- Group structure on `TwistedBorelMod5`. -/
@[expose, instance_reducible]
def twistedBorelMod5Group : Group TwistedBorelMod5 :=
  let mulFn : TwistedBorelMod5 → TwistedBorelMod5 → TwistedBorelMod5 := fun a b ↦
    ⟨a.u * b.u, (a.u : ZMod 5) * b.x + a.x, (a.u : ZMod 5) * b.y + a.y,
      (a.u : ZMod 5) * (a.u : ZMod 5) * b.z + (a.u : ZMod 5) * a.x * b.y + a.z⟩
  let invFn : TwistedBorelMod5 → TwistedBorelMod5 := fun a ↦
    ⟨a.u⁻¹, -(((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.x),
      -(((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.y),
      (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * ((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * (a.x * a.y - a.z)⟩
  { mul := mulFn
    one := ⟨1, 0, 0, 0⟩
    inv := invFn
    mul_assoc := fun a b c ↦ by
      refine TwistedBorelMod5.ext (mul_assoc a.u b.u c.u) ?_ ?_ ?_
      · change ((a.u * b.u : (ZMod 5)ˣ) : ZMod 5) * c.x + ((a.u : ZMod 5) * b.x + a.x) =
          (a.u : ZMod 5) * ((b.u : ZMod 5) * c.x + b.x) + a.x
        rw [Units.val_mul]; ring
      · change ((a.u * b.u : (ZMod 5)ˣ) : ZMod 5) * c.y + ((a.u : ZMod 5) * b.y + a.y) =
          (a.u : ZMod 5) * ((b.u : ZMod 5) * c.y + b.y) + a.y
        rw [Units.val_mul]; ring
      · change ((a.u * b.u : (ZMod 5)ˣ) : ZMod 5) * ((a.u * b.u : (ZMod 5)ˣ) : ZMod 5) * c.z +
            ((a.u * b.u : (ZMod 5)ˣ) : ZMod 5) * ((a.u : ZMod 5) * b.x + a.x) * c.y +
            ((a.u : ZMod 5) * (a.u : ZMod 5) * b.z + (a.u : ZMod 5) * a.x * b.y + a.z) =
          (a.u : ZMod 5) * (a.u : ZMod 5) *
              ((b.u : ZMod 5) * (b.u : ZMod 5) * c.z + (b.u : ZMod 5) * b.x * c.y + b.z) +
            (a.u : ZMod 5) * a.x * ((b.u : ZMod 5) * c.y + b.y) + a.z
        rw [Units.val_mul]; ring
    one_mul := fun a ↦ TwistedBorelMod5.ext (one_mul a.u)
      (by change (1 : ZMod 5) * a.x + 0 = a.x; ring)
      (by change (1 : ZMod 5) * a.y + 0 = a.y; ring)
      (by change (1 : ZMod 5) * 1 * a.z + 1 * 0 * a.y + 0 = a.z; ring)
    mul_one := fun a ↦ TwistedBorelMod5.ext (mul_one a.u)
      (by change (a.u : ZMod 5) * 0 + a.x = a.x; ring)
      (by change (a.u : ZMod 5) * 0 + a.y = a.y; ring)
      (by change (a.u : ZMod 5) * (a.u : ZMod 5) * 0 + (a.u : ZMod 5) * a.x * 0 + a.z = a.z; ring)
    inv_mul_cancel := fun a ↦ by
      refine TwistedBorelMod5.ext (inv_mul_cancel a.u) ?_ ?_ ?_
      · change (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * a.x +
            -((((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * a.x) = 0; ring
      · change (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * a.y +
            -((((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * a.y) = 0; ring
      · change (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * a.z +
            (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) *
              (-((((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * a.x)) * a.y +
            (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) *
              (a.x * a.y - a.z) = 0; ring }

/-- Order-$2$ conjugate-self-dual involution on `TwistedBorelMod5`. -/
@[expose]
def twistedBorelMod5Tau :
    let _ := twistedBorelMod5Group
    TwistedBorelMod5 ≃* TwistedBorelMod5 :=
  let _ := twistedBorelMod5Group
  { toFun := fun a ↦ ⟨a.u, -a.y, -a.x, a.x * a.y - a.z⟩
    invFun := fun a ↦ ⟨a.u, -a.y, -a.x, a.x * a.y - a.z⟩
    left_inv := fun a ↦ TwistedBorelMod5.ext rfl (neg_neg a.x) (neg_neg a.y)
      (by change (-a.y) * (-a.x) - (a.x * a.y - a.z) = a.z; ring)
    right_inv := fun a ↦ TwistedBorelMod5.ext rfl (neg_neg a.x) (neg_neg a.y)
      (by change (-a.y) * (-a.x) - (a.x * a.y - a.z) = a.z; ring)
    map_mul' := fun a b ↦ TwistedBorelMod5.ext rfl
      (by change -((a.u : ZMod 5) * b.y + a.y) = (a.u : ZMod 5) * -b.y + -a.y; ring)
      (by change -((a.u : ZMod 5) * b.x + a.x) = (a.u : ZMod 5) * -b.x + -a.x; ring)
      (by change ((a.u : ZMod 5) * b.x + a.x) * ((a.u : ZMod 5) * b.y + a.y) -
            ((a.u : ZMod 5) * (a.u : ZMod 5) * b.z + (a.u : ZMod 5) * a.x * b.y + a.z) =
          (a.u : ZMod 5) * (a.u : ZMod 5) * (b.x * b.y - b.z) +
            (a.u : ZMod 5) * -a.y * -b.x + (a.x * a.y - a.z); ring) }

/-- Canonical three-block twisted Borel GMA on `TwistedBorelMod5` over $\mathbb{Z}/5\mathbb{Z}$
with pairwise distinct diagonal characters $\chi_0(u) = u$, $\chi_1(u) = 1$,
$\chi_2(u) = u^{-1}$. -/
@[expose]
def twistedBorelMod5Gma :
    let _ := twistedBorelMod5Group
    TwistedBorelThreeBlockGma (ZMod 5) TwistedBorelMod5 (ZMod 5) (ZMod 5) (ZMod 5) :=
  let _ := twistedBorelMod5Group
  { χ₀ := { toFun := fun a ↦ a.u, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    χ₁ := 1
    χ₂ :=
      { toFun := fun a ↦ a.u⁻¹
        map_one' := inv_one
        map_mul' := fun a b ↦ by
          change (a.u * b.u)⁻¹ = a.u⁻¹ * b.u⁻¹
          rw [mul_inv, mul_comm] }
    μ := 1
    ρ₀₁ := fun a ↦ a.x
    ρ₁₂ := fun a ↦ ((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.y
    ρ₀₂ := fun a ↦ ((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.z
    pair := LinearMap.mul (ZMod 5) (ZMod 5)
    swap := LinearEquiv.refl (ZMod 5) (ZMod 5) }

/-- Coordinate-swap involution $(a, b) \mapsto (b, a)$ on `Multiplicative (ZMod 5 × ZMod 5)`. -/
@[expose]
def swapAutMod5 : Multiplicative (ZMod 5 × ZMod 5) ≃* Multiplicative (ZMod 5 × ZMod 5) where
  toFun p := Multiplicative.ofAdd ((Multiplicative.toAdd p).2, (Multiplicative.toAdd p).1)
  invFun p := Multiplicative.ofAdd ((Multiplicative.toAdd p).2, (Multiplicative.toAdd p).1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Quarter-turn automorphism $(a, b) \mapsto (b, -a)$ on `Multiplicative (ZMod 5 × ZMod 5)`. -/
@[expose]
def quarterTurnAutMod5 :
    Multiplicative (ZMod 5 × ZMod 5) ≃* Multiplicative (ZMod 5 × ZMod 5) where
  toFun p := Multiplicative.ofAdd ((Multiplicative.toAdd p).2, -(Multiplicative.toAdd p).1)
  invFun p := Multiplicative.ofAdd (-(Multiplicative.toAdd p).2, (Multiplicative.toAdd p).1)
  left_inv p := by apply Multiplicative.toAdd.injective; ext <;> simp
  right_inv p := by apply Multiplicative.toAdd.injective; ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    ext
    · rfl
    · change -((Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1) =
        -(Multiplicative.toAdd a).1 + -(Multiplicative.toAdd b).1; ring

private lemma heckeEndMatrix_piBasis_eq_diagonal {n : ℕ} (v : Fin n → ℤ) :
    heckeEndMatrix (Pi.basisFun ℤ (Fin n)) v = Matrix.diagonal v := by
  ext i j; unfold heckeEndMatrix
  rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]

/-- Closed `0`-binder ground realization for Mod 2:
1. `twistedBorelMod5Gma` has pairwise distinct characters $\chi_0 \ne \chi_1 \ne \chi_2$, satisfies
   `IsTwistedBorelThreeBlockHom` and `IsConjugateSelfDualThreeBlock`, and has a nonzero
   minus-sector corner;
2. on `Multiplicative (ZMod 5 × ZMod 5)`, the $\tau$-dual cup product has trivial $+$-sector yet
   non-coboundary $-$-sector (obstructing any $3$-block Borel lift);
3. rank-$2$ integral Hecke algebra $\mathbb{T}_0 = \mathbb{Z}^2$ with $T_q = (7, -7)$, $E_q = 57$
   ($q = 7, e = 1$) gives $\Delta_{\mathrm{cong}} = 3200$, $25 \mid 3200$, $16 < 3200$, and
   $\log 3200 \le 6 \log 7$. -/
theorem unitaryThreeCongruence_ground_realization :
    -- (1) Twisted Borel 3-block GMA with pairwise distinct characters and nonzero minus corner
    (let _ := twistedBorelMod5Group
     let u2 : (ZMod 5)ˣ := Units.mk (2 : ZMod 5) (3 : ZMod 5) (by decide) (by decide)
     let g_tor : TwistedBorelMod5 := ⟨u2, 0, 0, 0⟩
     let g_cen : TwistedBorelMod5 := ⟨1, 0, 0, 1⟩
     let B := twistedBorelMod5Gma
     B.χ₀ g_tor ≠ B.χ₁ g_tor ∧ B.χ₁ g_tor ≠ B.χ₂ g_tor ∧ B.χ₀ g_tor ≠ B.χ₂ g_tor ∧
       IsTwistedBorelThreeBlockHom B ∧
       IsConjugateSelfDualThreeBlock twistedBorelMod5Tau 1 B ∧
       minusSector1 twistedBorelMod5Tau (3 : ZMod 5) B.cornerCochain02 g_cen ≠ 0) ∧
    -- (2) Nonzero minus-sector cup product obstruction on (ZMod 5)^2
    (let G₂ := Multiplicative (ZMod 5 × ZMod 5)
     let c₀₁ : G₂ → ZMod 5 := fun p ↦ (Multiplicative.toAdd p).1
     let c₁₂ : G₂ → ZMod 5 := fun p ↦ -(Multiplicative.toAdd p).2
     let cup := twistedCupProduct (1 : G₂ →* (ZMod 5)ˣ)
       (LinearMap.mul (ZMod 5) (ZMod 5)) c₀₁ c₁₂
     IsTwistedTwoCoboundary (1 : G₂ →* (ZMod 5)ˣ) (plusSector2 swapAutMod5 (3 : ZMod 5) cup) ∧
       ¬ IsTwistedTwoCoboundary (1 : G₂ →* (ZMod 5)ˣ)
         (minusSector2 swapAutMod5 (3 : ZMod 5) cup)) ∧
    -- (3) Rank-2 Hecke algebra congruence annihilator Delta = 3200 at q = 7, e = 1
    (let b₂ : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := Pi.basisFun ℤ (Fin 2)
     let Tq : Fin 2 → ℤ := ![7, -7]
     heckeCongruenceAnnihilator b₂ Tq 57 = 3200 ∧
       (25 : ℤ) ∣ heckeCongruenceAnnihilator b₂ Tq 57 ∧
       (16 : ℝ) < ((heckeCongruenceAnnihilator b₂ Tq 57).natAbs : ℝ) ∧
       Real.log ((heckeCongruenceAnnihilator b₂ Tq 57).natAbs : ℝ) ≤
         3 * (2 : ℝ) * (1 : ℝ) * Real.log (7 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · let _ := twistedBorelMod5Group
    dsimp only
    let u2 : (ZMod 5)ˣ := Units.mk (2 : ZMod 5) (3 : ZMod 5) (by decide) (by decide)
    have h01_ne : twistedBorelMod5Gma.χ₀ ⟨u2, 0, 0, 0⟩ ≠
        twistedBorelMod5Gma.χ₁ ⟨u2, 0, 0, 0⟩ := by
      intro h; exact absurd (congrArg Units.val h) (by decide)
    have h12_ne : twistedBorelMod5Gma.χ₁ ⟨u2, 0, 0, 0⟩ ≠
        twistedBorelMod5Gma.χ₂ ⟨u2, 0, 0, 0⟩ := by
      intro h; exact absurd (congrArg Units.val h) (by decide)
    have h02_ne : twistedBorelMod5Gma.χ₀ ⟨u2, 0, 0, 0⟩ ≠
        twistedBorelMod5Gma.χ₂ ⟨u2, 0, 0, 0⟩ := by
      intro h; exact absurd (congrArg Units.val h) (by decide)
    have hhom : IsTwistedBorelThreeBlockHom twistedBorelMod5Gma := by
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
      · change (a.u : ZMod 5) * b.x + a.x = (a.u : ZMod 5) * b.x + 1 * a.x; ring
      · change (((a.u * b.u)⁻¹ : (ZMod 5)ˣ) : ZMod 5) * ((a.u : ZMod 5) * b.y + a.y) =
          1 * (((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * b.y) +
            ((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.y)
        rw [mul_inv, Units.val_mul]
        have h1 : (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * (a.u : ZMod 5) = 1 := Units.inv_mul a.u
        calc (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * ((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) *
              ((a.u : ZMod 5) * b.y + a.y)
            = (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (a.u : ZMod 5)) *
                (((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * b.y) +
              ((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.y) := by ring
          _ = _ := by rw [h1]
      · change (((a.u * b.u)⁻¹ : (ZMod 5)ˣ) : ZMod 5) *
            ((a.u : ZMod 5) * (a.u : ZMod 5) * b.z + (a.u : ZMod 5) * a.x * b.y + a.z) =
          (a.u : ZMod 5) * (((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * b.z) +
            a.x * (((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * b.y) +
            ((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.z)
        rw [mul_inv, Units.val_mul]
        have h1 : (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) * (a.u : ZMod 5) = 1 := Units.inv_mul a.u
        calc (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * ((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) *
              ((a.u : ZMod 5) * (a.u : ZMod 5) * b.z + (a.u : ZMod 5) * a.x * b.y + a.z)
            = (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (a.u : ZMod 5)) *
                ((a.u : ZMod 5) * (((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * b.z) +
                  a.x * (((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * b.y)) +
              ((b.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.z) := by ring
          _ = _ := by rw [h1, one_mul]
    have hcsd : IsConjugateSelfDualThreeBlock twistedBorelMod5Tau 1 twistedBorelMod5Gma := by
      refine ⟨fun a ↦ twistedBorelMod5Tau.left_inv a, mul_one 1,
        fun a ↦ ⟨by simp [twistedBorelMod5Gma, twistedBorelMod5Tau],
          by simp [twistedBorelMod5Gma], by simp [twistedBorelMod5Gma, twistedBorelMod5Tau]⟩,
        fun x y ↦ mul_comm y x, fun a ↦ ?_⟩
      have h1 : (a.u : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5)) = 1 := Units.mul_inv a.u
      refine ⟨?_, ?_, ?_⟩
      · change (1 : ZMod 5) * (-a.y) = -((1 : ZMod 5) * ((a.u : ZMod 5) *
          (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.y)))
        rw [← mul_assoc (a.u : ZMod 5), h1]; ring
      · change (a.u : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (-a.x)) =
          -((1 : ZMod 5) * ((1 : ZMod 5) * a.x))
        rw [← mul_assoc (a.u : ZMod 5), h1]; ring
      · change (a.u : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (a.x * a.y - a.z)) =
          ((1 : ZMod 5) * a.x) * ((a.u : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.y)) -
            (a.u : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.z)
        have hl : (a.u : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (a.x * a.y - a.z)) =
            a.x * a.y - a.z := by rw [← mul_assoc, h1, one_mul]
        have hr1 : (a.u : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.y) = a.y := by
          rw [← mul_assoc, h1, one_mul]
        have hr2 : (a.u : ZMod 5) * (((a.u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a.z) = a.z := by
          rw [← mul_assoc, h1, one_mul]
        rw [hl, hr1, hr2]; ring
    have hcen_ne : minusSector1 twistedBorelMod5Tau (3 : ZMod 5)
        twistedBorelMod5Gma.cornerCochain02 ⟨1, 0, 0, 1⟩ ≠ 0 := by
      change (3 : ZMod 5) * ((1 : ZMod 5) * ((1 : ZMod 5) * 1) -
        (1 : ZMod 5) * ((1 : ZMod 5) * (0 * 0 - 1))) ≠ 0; decide
    exact ⟨h01_ne, h12_ne, h02_ne, hhom, hcsd, hcen_ne⟩
  · dsimp only
    let G₂ := Multiplicative (ZMod 5 × ZMod 5)
    let c₀₁ : G₂ → ZMod 5 := fun p ↦ (Multiplicative.toAdd p).1
    let c₁₂ : G₂ → ZMod 5 := fun p ↦ -(Multiplicative.toAdd p).2
    have h01 : IsTwistedOneCocycle (1 : G₂ →* (ZMod 5)ˣ) c₀₁ := fun g h ↦ by
      change (Multiplicative.toAdd g).1 + (Multiplicative.toAdd h).1 =
        (1 : ZMod 5) * (Multiplicative.toAdd h).1 + (Multiplicative.toAdd g).1; ring
    have h12 : IsTwistedOneCocycle (1 : G₂ →* (ZMod 5)ˣ) c₁₂ := fun g h ↦ by
      change -((Multiplicative.toAdd g).2 + (Multiplicative.toAdd h).2) =
        (1 : ZMod 5) * -(Multiplicative.toAdd h).2 + -(Multiplicative.toAdd g).2; ring
    have hplus : IsTwistedTwoCoboundary (1 : G₂ →* (ZMod 5)ˣ)
        (plusSector2 swapAutMod5 (3 : ZMod 5)
          (twistedCupProduct (1 : G₂ →* (ZMod 5)ˣ) (LinearMap.mul (ZMod 5) (ZMod 5)) c₀₁ c₁₂)) := by
      refine ⟨fun x ↦ -((3 : ZMod 5) • (c₀₁ x * c₁₂ x)), ?_⟩
      have hτ01 : ∀ g : G₂, c₀₁ (swapAutMod5 g) = -((1 : ZMod 5) • c₁₂ g) := fun g ↦ by
        change (Multiplicative.toAdd g).2 = -((1 : ZMod 5) * -(Multiplicative.toAdd g).2); ring
      have hτ12 : ∀ g : G₂, c₁₂ (swapAutMod5 g) = -((1 : ZMod 5) • c₀₁ g) := fun g ↦ by
        change -(Multiplicative.toAdd g).1 = -((1 : ZMod 5) * (Multiplicative.toAdd g).1); ring
      exact (dualPair_cupProduct_plusSector_coboundary swapAutMod5 (1 : (ZMod 5)ˣ)
        (mul_one 1) (inv2 := (3 : ZMod 5)) (r₀₁ := 1) (r₁₂ := 1) (fun _ ↦ rfl)
        (LinearMap.mul (ZMod 5) (ZMod 5)) (LinearEquiv.refl (ZMod 5) (ZMod 5))
        (fun x y ↦ mul_comm y x) h01 h12 hτ01 hτ12).2
    have hminus : ¬ IsTwistedTwoCoboundary (1 : G₂ →* (ZMod 5)ˣ)
        (minusSector2 swapAutMod5 (3 : ZMod 5)
          (twistedCupProduct (1 : G₂ →* (ZMod 5)ˣ) (LinearMap.mul (ZMod 5) (ZMod 5)) c₀₁ c₁₂)) := by
      rintro ⟨f, hf⟩
      let e₁ : G₂ := Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5))
      let e₂ : G₂ := Multiplicative.ofAdd ((0 : ZMod 5), (1 : ZMod 5))
      have hsym : twistedCoboundary1 (1 : G₂ →* (ZMod 5)ˣ) f e₁ e₂ =
          twistedCoboundary1 (1 : G₂ →* (ZMod 5)ˣ) f e₂ e₁ := by
        unfold twistedCoboundary1
        simp only [MonoidHom.one_apply, Units.val_one, one_smul, mul_comm e₁ e₂]; abel
      have h12_eq := hf e₁ e₂
      have h21_eq := hf e₂ e₁
      have hval12 : minusSector2 swapAutMod5 (3 : ZMod 5)
          (twistedCupProduct (1 : G₂ →* (ZMod 5)ˣ) (LinearMap.mul (ZMod 5) (ZMod 5)) c₀₁ c₁₂)
          e₁ e₂ = (2 : ZMod 5) := by decide
      have hval21 : minusSector2 swapAutMod5 (3 : ZMod 5)
          (twistedCupProduct (1 : G₂ →* (ZMod 5)ˣ) (LinearMap.mul (ZMod 5) (ZMod 5)) c₀₁ c₁₂)
          e₂ e₁ = (3 : ZMod 5) := by decide
      rw [hval12] at h12_eq; rw [hval21] at h21_eq
      exact absurd (h12_eq.trans (hsym.trans h21_eq.symm)) (by decide)
    exact ⟨hplus, hminus⟩
  · dsimp only
    let b₂ : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := Pi.basisFun ℤ (Fin 2)
    let Tq : Fin 2 → ℤ := ![7, -7]
    have hchar : (heckeEndMatrix b₂ Tq).charpoly =
        (Polynomial.X - Polynomial.C (7 : ℤ)) * (Polynomial.X - Polynomial.C (-7 : ℤ)) := by
      rw [heckeEndMatrix_piBasis_eq_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_two]
      simp [Tq]
    have hann : heckeCongruenceAnnihilator b₂ Tq 57 = 3200 := by
      unfold heckeCongruenceAnnihilator; rw [hchar]
      simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X]
    have hlog : Real.log ((heckeCongruenceAnnihilator b₂ Tq 57).natAbs : ℝ) ≤
        3 * (2 : ℝ) * (1 : ℝ) * Real.log (7 : ℝ) := by
      rw [hann]
      have h3200 : ((3200 : ℕ) : ℝ) ≤ (7 : ℝ) ^ (6 : ℕ) := by norm_num
      have h1 := Real.log_le_log (by norm_num) h3200
      rw [Real.log_pow] at h1
      have h6 : (3 : ℝ) * 2 * 1 * Real.log (7 : ℝ) = ((6 : ℕ) : ℝ) * Real.log (7 : ℝ) := by
        norm_num
      rw [h6]; exact h1
    refine ⟨hann, by rw [hann]; norm_num, by rw [hann]; norm_num, hlog⟩

/-- Drop-one sharpness counterexamples for Mod 2:
1. Dropping conjugate-self-duality sign compatibility via `quarterTurnAutMod5` flips the cup
   product out of the minus sector into the $+$-sector (`plusSector2` is not a coboundary).
2. Dropping `IsUnit (2 : S)` ($\mathrm{char}\,S = 2$, $S = \mathbb{Z}/2\mathbb{Z}$): no `inv2`
   exists with $2 \cdot \mathrm{inv2} = 1$.
3. Dropping temperedness (abelian CAP eigenvalue $T_q = 57 = E_q$): `heckeCongruenceAnnihilator`
   collapses to $0$.
4. Dropping $T_q - E_q \in I_{\mathrm{Eis}}$ ($I_{\mathrm{Eis}} = \bot$ with $T_q = 7$, $E_q = 57$):
   `heckeCongruenceAnnihilator = 50 ∉ ⊥`. -/
theorem unitaryThreeCongruence_sharpness_counterexamples :
    -- (1) Asymmetric tau-sign flips cup product into the +-sector
    (let G₂ := Multiplicative (ZMod 5 × ZMod 5)
     let c₀₁ : G₂ → ZMod 5 := fun p ↦ (Multiplicative.toAdd p).1
     let c₁₂ : G₂ → ZMod 5 := fun p ↦ (Multiplicative.toAdd p).2
     let cup := twistedCupProduct (1 : G₂ →* (ZMod 5)ˣ)
       (LinearMap.mul (ZMod 5) (ZMod 5)) c₀₁ c₁₂
     ¬ IsTwistedTwoCoboundary (1 : G₂ →* (ZMod 5)ˣ)
         (plusSector2 quarterTurnAutMod5 (3 : ZMod 5) cup)) ∧
    -- (2) Characteristic 2 breaks 2 * inv2 = 1
    (¬ ∃ inv2 : ZMod 2, (2 : ZMod 2) * inv2 = 1) ∧
    -- (3) Dropping temperedness (abelian CAP Tq = 57 = Eq) forces Delta = 0
    (heckeCongruenceAnnihilator (Pi.basisFun ℤ (Fin 1)) (![57] : Fin 1 → ℤ) 57 = 0) ∧
    -- (4) Dropping Tq - Eq ∈ I_Eis gives Delta = 50 ∉ ⊥
    ((heckeCongruenceAnnihilator (Pi.basisFun ℤ (Fin 1)) (![7] : Fin 1 → ℤ) 57 : Fin 1 → ℤ) ∉
      (⊥ : Ideal (Fin 1 → ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    let G₂ := Multiplicative (ZMod 5 × ZMod 5)
    let c₀₁ : G₂ → ZMod 5 := fun p ↦ (Multiplicative.toAdd p).1
    let c₁₂ : G₂ → ZMod 5 := fun p ↦ (Multiplicative.toAdd p).2
    rintro ⟨f, hf⟩
    let e₁ : G₂ := Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5))
    let e₂ : G₂ := Multiplicative.ofAdd ((0 : ZMod 5), (1 : ZMod 5))
    have hsym : twistedCoboundary1 (1 : G₂ →* (ZMod 5)ˣ) f e₁ e₂ =
        twistedCoboundary1 (1 : G₂ →* (ZMod 5)ˣ) f e₂ e₁ := by
      unfold twistedCoboundary1
      simp only [MonoidHom.one_apply, Units.val_one, one_smul, mul_comm e₁ e₂]; abel
    have h12_eq := hf e₁ e₂; have h21_eq := hf e₂ e₁
    have hval12 : plusSector2 quarterTurnAutMod5 (3 : ZMod 5)
        (twistedCupProduct (1 : G₂ →* (ZMod 5)ˣ) (LinearMap.mul (ZMod 5) (ZMod 5)) c₀₁ c₁₂)
        e₁ e₂ = (3 : ZMod 5) := by decide
    have hval21 : plusSector2 quarterTurnAutMod5 (3 : ZMod 5)
        (twistedCupProduct (1 : G₂ →* (ZMod 5)ˣ) (LinearMap.mul (ZMod 5) (ZMod 5)) c₀₁ c₁₂)
        e₂ e₁ = (2 : ZMod 5) := by decide
    rw [hval12] at h12_eq; rw [hval21] at h21_eq
    exact absurd (h12_eq.trans (hsym.trans h21_eq.symm)) (by decide)
  · rintro ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide)
  · unfold heckeCongruenceAnnihilator
    rw [heckeEndMatrix_piBasis_eq_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_one]; simp
  · have h50 : heckeCongruenceAnnihilator (Pi.basisFun ℤ (Fin 1)) (![7] : Fin 1 → ℤ) 57 = 50 := by
      unfold heckeCongruenceAnnihilator
      rw [heckeEndMatrix_piBasis_eq_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_one]; simp
    rw [h50, Ideal.mem_bot]; intro h0; have h0' := congrFun h0 0; norm_num at h0'

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeCongruence
