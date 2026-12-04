/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.AmiceIwasawaAlgebra
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.TemperedDistributions
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.KerPsiTwists
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.CyclotomicWachFrobenius
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.ColemanKubotaLeopoldt
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.BigExponentialMap
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.IwasawaLambdaPairing

/-!
# Iwasawa Local Tate Pairing, Perrin-Riou Big Logarithm, and Colmez Explicit Reciprocity Law

This is the primary entry module for the cyclotomic Amice–Mellin transform, Perrin-Riou big
exponential map, and Colmez explicit reciprocity law over $\mathbb{Q}_p$. It integrates the
analytic Iwasawa / tempered-distribution / $\psi$-kernel algebras (`AmiceIwasawaAlgebra`,
`TemperedDistributions`, `KerPsiTwists`),
crystalline filtered $(\varphi, N)$-modules and Frobenius solution operators
(`CyclotomicWachFrobenius`), Coleman logarithmic regulators and Gauss-sum twists
(`ColemanKubotaLeopoldt`), Perrin-Riou's big exponential map (`BigExponentialMap`), and the
$\Lambda$-valued Iwasawa pairing (`IwasawaLambdaPairing`).

## Main Definitions

* `SyntomicRegulator.iwasawaTatePairingSpec`: the twist-$j$ Iwasawa local Tate pairing on
  $H^1_{\mathrm{Iw}} \times (H^1_{\mathrm{Iw}, \mathrm{dual}})^\iota$ induced by a local
  cohomology specialization tower and local Tate pairing $B_j$.
* `SyntomicRegulator.perrinRiouBigLogSpec` and `SyntomicRegulator.perrinRiouBigLogD`: Perrin-Riou's
  big logarithm $\mathcal{L}_{M, h}$ defined as the sign-normalized dual of
  $\Omega_{M^*(1), 1 - h}$ under the local Tate pairing.
* `SyntomicRegulator.tatePerrinRiouBigLogSpec`: explicit Tate-module ($V = \mathbb{Q}_p(1)$,
  $h = 1$) Perrin-Riou big logarithm specialization via
  $(1 - p^{-1}\varphi)\log \circ \mathrm{Col}$.

## Main Theorems

* `SyntomicRegulator.colmezExplicitReciprocity_lambdaPairing`,
  `SyntomicRegulator.colmezExplicitReciprocity_bigLog_eq_lambdaPairing`, and
  `SyntomicRegulator.colmezExplicitReciprocity_bigLogD_eq_evalTwist`: Colmez's explicit reciprocity
  law identifying the local Tate pairing of $\Omega_{M, h}$ against $\Omega_{M^*(1), 1 - h}$ (and
  hence $\mathcal{L}_{M, h}$ dual to $\Omega_{M^*(1), 1 - h}$) with the $\Lambda$-valued Iwasawa
  pairing with exact Euler-factor and factorial cancellation, together with $D$-valued
  dual-exponential inversion $\mathcal{L}^D_{M, h, j}(z) = \mathrm{ev}_{-j}(g)$.
* `SyntomicRegulator.colmezColeman_tate_specialization`,
  `SyntomicRegulator.colmezColeman_mazurCyclotomicUnit_kubotaLeopoldt`, and
  `SyntomicRegulator.colmezColeman_gaussTwist_normalization`: Colmez–Coleman explicit reciprocity
  for $V = \mathbb{Q}_p(1)$ ($h = 1$) recovering $((j - 1)!)^{-1}(1 - p^{j - 1})\delta_j$,
  Kubota–Leopoldt Bernoulli values $(1 - p^{j - 1})(c^j - 1) B_j / j!$, and primitive Gauss-sum
  twists.
* `SyntomicRegulator.colmezExplicitReciprocity_tate_witness`,
  `SyntomicRegulator.colmezExplicitReciprocity_bigLog_tate_witness`, and
  `SyntomicRegulator.colmezExplicitReciprocity_rankTwo_witness`: instantiated crystalline
  weakly-admissible non-vacuity witnesses for $V = \mathbb{Q}_p(1)$ ($h = 1$, both exponential and
  dual-exponential / big-logarithm regimes) and the rank-two module $D_{1, p}$ ($\alpha = 1,
  \beta = p$).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* B. Perrin-Riou (1994), *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  Invent. Math. 115, 81–161.
* P. Colmez (1998), *Théorie d'Iwasawa des représentations de de Rham d'un corps local*,
  Ann. of Math. (2) 148, 485–571.
* L. Berger (2003), *Bloch and Kato's exponential map: three explicit formulas*,
  Doc. Math. Extra Vol. Kazuya Kato, 99–129.
* D. Loeffler and S. L. Zerbes (2014), *Iwasawa theory and $p$-adic $L$-functions over
  $\mathbb{Z}_p^2$-extensions*, Int. J. Number Theory 10, 2045–2095.
-/

open scoped TensorProduct PowerSeries Polynomial

namespace SyntomicRegulator

public section

noncomputable section

/-! ### 1. Iwasawa Local Tate Pairing, Perrin-Riou Big Logarithm, and Colmez Explicit Reciprocity -/

section ColmezReciprocity

variable {p : ℕ} [hp : Fact p.Prime]

/-- The twist-$j$ Iwasawa local Tate pairing on $H^1_{\mathrm{Iw}} \times H^1_{\mathrm{Iw},
\mathrm{dual}}$ obtained by composing finite-level specializations $\mathrm{sp}_j :
H^1_{\mathrm{Iw}} \to H^1_j$ and $\mathrm{sp}^*_{-j} : H^1_{\mathrm{Iw}, \mathrm{dual}} \to
H^1_{\mathrm{dual}, -j}$ with the local Tate pairing $B_j : H^1_j \times H^1_{\mathrm{dual}, -j}
\to \mathbb{Q}_p$. -/
def iwasawaTatePairingSpec {HIw HIwDual H1 H1Dual : Type*}
    [AddCommGroup HIw] [Module ℚ_[p] HIw] [AddCommGroup HIwDual] [Module ℚ_[p] HIwDual]
    [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (sp : HIw →ₗ[ℚ_[p]] H1) (spDual : HIwDual →ₗ[ℚ_[p]] H1Dual) :
    HIw →ₗ[ℚ_[p]] HIwDual →ₗ[ℚ_[p]] ℚ_[p] where
  toFun z := (B (sp z)).comp spDual
  map_add' z₁ z₂ := by ext w; simp
  map_smul' c z := by ext w; simp

@[simp]
theorem iwasawaTatePairingSpec_apply {HIw HIwDual H1 H1Dual : Type*}
    [AddCommGroup HIw] [Module ℚ_[p] HIw] [AddCommGroup HIwDual] [Module ℚ_[p] HIwDual]
    [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (sp : HIw →ₗ[ℚ_[p]] H1) (spDual : HIwDual →ₗ[ℚ_[p]] H1Dual) (z : HIw) (w : HIwDual) :
    iwasawaTatePairingSpec B sp spDual z w = B (sp z) (spDual w) := by
  rfl

/-- Diagonal $\Gamma$-invariance of the twist-$j$ Iwasawa local Tate pairing when the
specializations $\mathrm{sp}_j$ and $\mathrm{sp}^*_{-j}$ transform by opposite cyclotomic weights
$u^{-j}$ and $u^j$. -/
theorem iwasawaTatePairingSpec_gammaAct_diag {HIw HIwDual H1 H1Dual : Type*}
    [AddCommGroup HIw] [Module ℚ_[p] HIw] [AddCommGroup HIwDual] [Module ℚ_[p] HIwDual]
    [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (sp : HIw →ₗ[ℚ_[p]] H1) (spDual : HIwDual →ₗ[ℚ_[p]] H1Dual)
    (act : ℤ_[p]ˣ → HIw →ₗ[ℚ_[p]] HIw) (actDual : ℤ_[p]ˣ → HIwDual →ₗ[ℚ_[p]] HIwDual)
    (j : ℤ)
    (hsp : ∀ (u : ℤ_[p]ˣ) (z : HIw), sp (act u z) = ((u : ℤ_[p]) : ℚ_[p]) ^ (-j) • sp z)
    (hspDual : ∀ (u : ℤ_[p]ˣ) (w : HIwDual),
      spDual (actDual u w) = ((u : ℤ_[p]) : ℚ_[p]) ^ j • spDual w)
    (u : ℤ_[p]ˣ) (z : HIw) (w : HIwDual) :
    iwasawaTatePairingSpec B sp spDual (act u z) (actDual u w) =
      iwasawaTatePairingSpec B sp spDual z w := by
  have hu0 : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr u.ne_zero
  rw [iwasawaTatePairingSpec_apply, iwasawaTatePairingSpec_apply, hsp, hspDual, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
    zpow_zero, one_mul]

variable {D : Type*} [AddCommGroup D] [Module ℚ_[p] D]

/-- Perrin-Riou's big logarithm specialization $\mathcal{L}^{\mathrm{spec}}_{M, h, j}$, defined as
the sign-normalized dual of the Bloch–Kato Perrin-Riou big exponential map
$\Omega^{\mathrm{BK}}_{M^*(1), 1 - h, -j}$ under the local Tate pairing
$B : H^1 \times H^1_{\mathrm{dual}} \to \mathbb{Q}_p$:
$$\mathcal{L}^{\mathrm{spec}}_{M, h, j}(z)(g^*) \coloneqq
  \varepsilon(h, j) \cdot B\bigl(z,\; \Omega^{\mathrm{BK}}_{M^*(1), 1 - h, -j}(g^*)\bigr).$$ -/
def perrinRiouBigLogSpec [FiniteDimensional ℚ_[p] D] {H1 H1Dual : Type*}
    [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] D))
    (δDual : Module.Dual ℚ_[p] D →ₗ[ℚ_[p]] H1Dual)
    (hfilDual : fil0Dual ≤ LinearMap.ker δDual) :
    H1 →ₗ[ℚ_[p]] Module.Dual ℚ_[p] (IwasawaKerPsi p (Module.Dual ℚ_[p] D)) :=
  perrinRiouDualSign p h j •
    ((LinearMap.dualMap
        (perrinRiouBlochKatoExpSpec (tateDualPhiModule M hp0) (1 - h) (-j) hp0 hbijDual
          fil0Dual δDual hfilDual)).comp B)

theorem perrinRiouBigLogSpec_apply [FiniteDimensional ℚ_[p] D] {H1 H1Dual : Type*}
    [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] D))
    (δDual : Module.Dual ℚ_[p] D →ₗ[ℚ_[p]] H1Dual)
    (hfilDual : fil0Dual ≤ LinearMap.ker δDual)
    (z : H1) (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) :
    perrinRiouBigLogSpec M h j hp0 hbijDual B fil0Dual δDual hfilDual z gDual =
      perrinRiouDualSign p h j *
        B z (perrinRiouBlochKatoExpSpec (tateDualPhiModule M hp0) (1 - h) (-j) hp0 hbijDual
          fil0Dual δDual hfilDual gDual) := by
  rw [perrinRiouBigLogSpec, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.dualMap_apply, smul_eq_mul]

/-- $\Gamma$-equivariance of Perrin-Riou's big logarithm specialization:
$\mathcal{L}^{\mathrm{spec}}_{M, h, j}(z)(\sigma_u g^*) =
  u^j \cdot \mathcal{L}^{\mathrm{spec}}_{M, h, j}(z)(g^*)$. -/
theorem perrinRiouBigLogSpec_gammaAct [FiniteDimensional ℚ_[p] D] {H1 H1Dual : Type*}
    [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] D))
    (δDual : Module.Dual ℚ_[p] D →ₗ[ℚ_[p]] H1Dual)
    (hfilDual : fil0Dual ≤ LinearMap.ker δDual)
    (u : ℤ_[p]ˣ) (z : H1) (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) :
    perrinRiouBigLogSpec M h j hp0 hbijDual B fil0Dual δDual hfilDual z
        (iwasawaGammaAct p (Module.Dual ℚ_[p] D) u gDual) =
      ((u : ℤ_[p]) : ℚ_[p]) ^ j *
        perrinRiouBigLogSpec M h j hp0 hbijDual B fil0Dual δDual hfilDual z gDual := by
  rw [perrinRiouBigLogSpec_apply, perrinRiouBigLogSpec_apply, perrinRiouBlochKatoExpSpec_gammaAct,
    neg_neg, map_smul, smul_eq_mul]
  ring

/-- The $D$-valued Perrin-Riou big logarithm specialization $\mathcal{L}^D_{M, h, j} : H^1 \to D$
for finite-dimensional $D$, obtained by evaluating the dual exponential against the dual Euler
operator $E_{M^*(1), -j}$ and canonically identifying $(D^*)^* \cong D$ via `Module.evalEquiv`. -/
def perrinRiouBigLogD [FiniteDimensional ℚ_[p] D] {H1 H1Dual : Type*}
    [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] D))
    (δDual : Module.Dual ℚ_[p] D →ₗ[ℚ_[p]] H1Dual)
    (hfilDual : fil0Dual ≤ LinearMap.ker δDual) :
    H1 →ₗ[ℚ_[p]] D :=
  (Module.evalEquiv ℚ_[p] D).symm.toLinearMap.comp
    ((perrinRiouDualSign p h j * perrinRiouFactor p (1 - h) (-j)) •
      ((LinearMap.dualMap
          ((Submodule.liftQ fil0Dual δDual hfilDual).comp
            ((Submodule.mkQ fil0Dual).comp
              (perrinRiouEulerOp (tateDualPhiModule M hp0) (-j) hp0 hbijDual)))).comp B))

/-- Pairing $\mathcal{L}^D_{M, h, j}(z) \in D$ against $\mathrm{ev}_j(g^*) \in D^*$ equals
$\mathcal{L}^{\mathrm{spec}}_{M, h, j}(z)(g^*)$, where $\mathrm{ev}_m(h) =
\mathrm{ev}_0(\partial^m h)$. -/
theorem perrinRiouBigLogD_eval_eq_bigLogSpec [FiniteDimensional ℚ_[p] D] {H1 H1Dual : Type*}
    [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] D))
    (δDual : Module.Dual ℚ_[p] D →ₗ[ℚ_[p]] H1Dual)
    (hfilDual : fil0Dual ≤ LinearMap.ker δDual)
    (z : H1) (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) :
    (iwasawaEvalTwist p (Module.Dual ℚ_[p] D) (-j) gDual)
        (perrinRiouBigLogD M h j hp0 hbijDual B fil0Dual δDual hfilDual z) =
      perrinRiouBigLogSpec M h j hp0 hbijDual B fil0Dual δDual hfilDual z gDual := by
  have heval : ∀ φ : Module.Dual ℚ_[p] (Module.Dual ℚ_[p] D),
      ∀ ℓ : Module.Dual ℚ_[p] D, ℓ ((Module.evalEquiv ℚ_[p] D).symm φ) = φ ℓ := by
    intro φ ℓ
    exact LinearMap.congr_fun ((Module.evalEquiv ℚ_[p] D).apply_symm_apply φ) ℓ
  unfold perrinRiouBigLogD
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [heval]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.dualMap_apply,
    Submodule.mkQ_apply, Submodule.liftQ_apply, smul_eq_mul, perrinRiouBigLogSpec_apply,
    perrinRiouBlochKatoExpSpec_apply, perrinRiouSpec_apply, map_smul, mul_assoc]

/-- **Colmez Explicit Reciprocity Law ($\Lambda$-pairing form)**:
For any finite-dimensional filtered $(\varphi, N)$-module $M$ over $\mathbb{Q}_p$, height
$h \in \mathbb{Z}$, twist $j \in \mathbb{Z}$, $g^* \in \mathcal{M}_{\mathrm{Iw}}(D^*)$, and
$g \in \mathcal{M}_{\mathrm{Iw}}(D)$,
$$\bigl\langle \Omega^{\mathrm{spec}}_{M^*(1), 1 - h, -j}(g^*),\;
  \Omega^{\mathrm{spec}}_{M, h, j}(g) \bigr\rangle_{D^*, D}
  = \varepsilon(h, j) \cdot \bigl(\partial^j \langle g^*, g \rangle_{\mathrm{Iw}}\bigr)(0).$$ -/
theorem colmezExplicitReciprocity_lambdaPairing [FiniteDimensional ℚ_[p] D]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    (perrinRiouSpec (tateDualPhiModule M hp0) (1 - h) (-j) hp0 hbijDual gDual)
        (perrinRiouSpec M h j hp0 hbij g) =
      perrinRiouDualSign p h j *
        PowerSeries.constantCoeff
          ((zpowPartialKerPsi p j (iwasawaLambdaPairing p D gDual g)).1.1 : ℚ_[p]⟦X⟧) := by
  rw [constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing, iwasawaLocalPairingTwist_apply,
    perrinRiouSpec_tateDual_pairing]

/-- **Colmez Explicit Reciprocity Law (Big Logarithm / Dual Exponential form)**:
Whenever a cohomology class $z \in H^1_j$ satisfies the dual exponential formula
$\exp^*_{M(j)}(z)([\ell]) = \langle \ell, \Omega^{\mathrm{spec}}_{M, h, j}(g) \rangle$,
evaluating Perrin-Riou's big logarithm $\mathcal{L}^{\mathrm{spec}}_{M, h, j}(z)$ against any
$g^* \in \mathcal{M}_{\mathrm{Iw}}(D^*)$ recovers the exact twist-$j$ evaluation of the
$\Lambda$-valued Iwasawa pairing:
$$\mathcal{L}^{\mathrm{spec}}_{M, h, j}(z)(g^*) =
  \bigl(\partial^j \langle g^*, g \rangle_{\mathrm{Iw}}\bigr)(0).$$ -/
theorem colmezExplicitReciprocity_bigLog_eq_lambdaPairing [FiniteDimensional ℚ_[p] D]
    {H1 H1Dual : Type*} [AddCommGroup H1] [Module ℚ_[p] H1]
    [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] D))
    (δDual : Module.Dual ℚ_[p] D →ₗ[ℚ_[p]] H1Dual)
    (hfilDual : fil0Dual ≤ LinearMap.ker δDual)
    {z : H1} {g : IwasawaKerPsi p D}
    (hdual : ∀ ℓ : Module.Dual ℚ_[p] D,
      ((LinearMap.dualMap (Submodule.liftQ fil0Dual δDual hfilDual)).comp B) z
          (Submodule.Quotient.mk ℓ) =
        ℓ (perrinRiouSpec M h j hp0 hbij g))
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) :
    perrinRiouBigLogSpec M h j hp0 hbijDual B fil0Dual δDual hfilDual z gDual =
      PowerSeries.constantCoeff
        ((zpowPartialKerPsi p j (iwasawaLambdaPairing p D gDual g)).1.1 : ℚ_[p]⟦X⟧) := by
  rw [perrinRiouBigLogSpec_apply,
    perrinRiouBlochKatoDualExpSpec_pairing M h j hp0 hbij hbijDual B fil0Dual δDual hfilDual hdual,
    ← mul_assoc, ← pow_two, perrinRiouDualSign_sq, one_mul,
    constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing, iwasawaLocalPairingTwist_apply]

/-- **Colmez Explicit Reciprocity Law ($D$-valued Big Logarithm inversion)**:
Whenever a cohomology class $z \in H^1_j$ satisfies the dual exponential formula
$\exp^*_{M(j)}(z)([\ell]) = \langle \ell, \Omega^{\mathrm{spec}}_{M, h, j}(g) \rangle$ for all
$\ell \in D^*$, the $D$-valued Perrin-Riou big logarithm inverts the Euler factor and recovers
$\mathrm{ev}_{-j}(g) = \mathrm{ev}_0(\partial^{-j} g)$ identically in $D$:
$$\mathcal{L}^D_{M, h, j}(z) = \mathrm{ev}_{-j}(g).$$ -/
theorem colmezExplicitReciprocity_bigLogD_eq_evalTwist [FiniteDimensional ℚ_[p] D]
    {H1 H1Dual : Type*} [AddCommGroup H1] [Module ℚ_[p] H1]
    [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] D))
    (δDual : Module.Dual ℚ_[p] D →ₗ[ℚ_[p]] H1Dual)
    (hfilDual : fil0Dual ≤ LinearMap.ker δDual)
    {z : H1} {g : IwasawaKerPsi p D}
    (hdual : ∀ ℓ : Module.Dual ℚ_[p] D,
      ((LinearMap.dualMap (Submodule.liftQ fil0Dual δDual hfilDual)).comp B) z
          (Submodule.Quotient.mk ℓ) =
        ℓ (perrinRiouSpec M h j hp0 hbij g)) :
    perrinRiouBigLogD M h j hp0 hbijDual B fil0Dual δDual hfilDual z =
      iwasawaEvalTwist p D j g := by
  apply (Module.evalEquiv ℚ_[p] D).injective
  ext ℓ
  change ℓ (perrinRiouBigLogD M h j hp0 hbijDual B fil0Dual δDual hfilDual z) =
    ℓ (iwasawaEvalTwist p D j g)
  set f1 : kerPsiBounded p := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] 1)
  have h1 : PowerSeries.constantCoeff ((zpowPartialKerPsi p j f1).1.1 : ℚ_[p]⟦X⟧) = 1 :=
    constantCoeff_zpowPartialKerPsi_dirac_one p j
  have hev : iwasawaEvalTwist p (Module.Dual ℚ_[p] D) (-j) (ℓ ⊗ₜ[ℚ_[p]] f1) = ℓ := by
    rw [iwasawaEvalTwist_tmul, neg_neg, h1, one_smul]
  rw [← hev, perrinRiouBigLogD_eval_eq_bigLogSpec,
    colmezExplicitReciprocity_bigLog_eq_lambdaPairing M h j hp0 hbij hbijDual B fil0Dual δDual
      hfilDual hdual (ℓ ⊗ₜ[ℚ_[p]] f1),
    constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing, iwasawaLocalPairingTwist_apply, hev]

end ColmezReciprocity

/-! ### 2. Colmez–Coleman Explicit Reciprocity for $V = \mathbb{Q}_p(1)$ ($h = 1$),
Kubota–Leopoldt $p$-adic $L$-Values, and Gauss-Sum Twists -/

section ColmezColemanTate

variable (p : ℕ) [hp : Fact p.Prime]

/-- For $j \ge 1$ in the Tate-twist exponential regime ($h = 0$, $c_{0, j} = (j - 1)!$), the dual
Perrin-Riou normalization factor weighted by $\varepsilon(0, j)$ is exactly $((j - 1)!)^{-1}$. -/
theorem perrinRiouDualSign_mul_factor_tate_one {j : ℕ} (hj : 1 ≤ j) :
    perrinRiouDualSign p 0 (j : ℤ) * perrinRiouFactor p 1 (-(j : ℤ)) =
      (((j - 1).factorial : ℕ) : ℚ_[p])⁻¹ := by
  have hpos : (1 : ℤ) ≤ 0 + (j : ℤ) := by omega
  have htoNat : (0 + (j : ℤ) - 1).toNat = j - 1 := by omega
  have hfac : perrinRiouFactor p 0 (j : ℤ) = (((j - 1).factorial : ℕ) : ℚ_[p]) := by
    rw [perrinRiouFactor_of_pos p hpos, htoNat]
  have hdual := perrinRiouFactor_dual_mul p 0 (j : ℤ)
  rw [sub_zero, hfac] at hdual
  have hmul : (perrinRiouDualSign p 0 (j : ℤ) * perrinRiouFactor p 1 (-(j : ℤ))) *
      (((j - 1).factorial : ℕ) : ℚ_[p]) = 1 := by
    rw [mul_assoc, hdual, ← pow_two, perrinRiouDualSign_sq]
  exact eq_inv_of_mul_eq_one_left hmul

/-- The explicit Perrin-Riou big logarithm specialization for $V = \mathbb{Q}_p(1)$ ($h = 1$)
at integer twist $j \ge 1$, evaluated on a Coleman power series $g \in \mathbb{Q}_p\llbracket X
\rrbracket$:
$$\mathcal{L}^{\mathrm{Col}}_{\mathbb{Q}_p(1), 1, j}(g) \coloneqq
  \frac{1}{(j - 1)!}\,\Bigl(\partial^j\bigl((1 - p^{-1}\varphi)\log(g / g(0))\bigr)\Bigr)(0).$$ -/
def tatePerrinRiouBigLogSpec (j : ℕ) (g : ℚ_[p]⟦X⟧) : ℚ_[p] :=
  (((j - 1).factorial : ℕ) : ℚ_[p])⁻¹ *
    PowerSeries.constantCoeff ((PowerSeries.mahlerDerivation ℚ_[p])^[j] (colemanBigLog p g))

theorem tatePerrinRiouBigLogSpec_def (j : ℕ) (g : ℚ_[p]⟦X⟧) :
    tatePerrinRiouBigLogSpec p j g =
      (((j - 1).factorial : ℕ) : ℚ_[p])⁻¹ *
        PowerSeries.constantCoeff
          ((PowerSeries.mahlerDerivation ℚ_[p])^[j] (colemanBigLog p g)) := by
  rfl

/-- **Colmez–Coleman explicit reciprocity formula for $V = \mathbb{Q}_p(1)$ ($h = 1$)**:
at every positive integer twist $j \ge 1$, the Perrin-Riou big logarithm
$(1 - p^{-1}\varphi)\log \circ \mathrm{Col}$ specializes to
$$((j - 1)!)^{-1} \cdot (1 - p^{j - 1}) \cdot \delta_j(g),$$
where $\delta_j$ is the $j$-th Coates–Wiles homomorphism. -/
theorem colmezColeman_tate_specialization {j : ℕ} (hj : 1 ≤ j) (g : ℚ_[p]⟦X⟧) :
    tatePerrinRiouBigLogSpec p j g =
      (((j - 1).factorial : ℕ) : ℚ_[p])⁻¹ * (1 - (p : ℚ_[p]) ^ (j - 1)) *
        coatesWilesHom p j g := by
  rw [tatePerrinRiouBigLogSpec_def,
    constantCoeff_iterate_mahlerDerivation_colemanBigLog_of_pos p hj, mul_assoc]

/-- After removing the local Euler factor $(1 - p^{j - 1})$ (invertible for all $j \ge 2$), the
Tate big logarithm specialization recovers the exact normalized Coates–Wiles homomorphism
$((j - 1)!)^{-1}\,\delta_j(g)$. -/
theorem colmezColeman_tate_div_eulerFactor {j : ℕ} (hj : 2 ≤ j) (g : ℚ_[p]⟦X⟧) :
    (1 - (p : ℚ_[p]) ^ (j - 1))⁻¹ * tatePerrinRiouBigLogSpec p j g =
      (((j - 1).factorial : ℕ) : ℚ_[p])⁻¹ * coatesWilesHom p j g := by
  rw [colmezColeman_tate_specialization p (by omega)]
  have h1p : (1 : ℚ_[p]) - (p : ℚ_[p]) ^ (j - 1) ≠ 0 := by
    intro h0
    have hpeq : (p : ℚ_[p]) ^ (j - 1) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm hpeq
    rw [norm_pow, Padic.norm_p, norm_one, inv_pow, inv_eq_one] at hnorm
    have hgt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    exact (ne_of_gt (one_lt_pow₀ hgt (by omega : j - 1 ≠ 0))) hnorm
  have hcomm : (1 - (p : ℚ_[p]) ^ (j - 1))⁻¹ *
      ((((j - 1).factorial : ℕ) : ℚ_[p])⁻¹ * (1 - (p : ℚ_[p]) ^ (j - 1)) *
        coatesWilesHom p j g) =
      (((j - 1).factorial : ℕ) : ℚ_[p])⁻¹ *
        (((1 - (p : ℚ_[p]) ^ (j - 1))⁻¹ * (1 - (p : ℚ_[p]) ^ (j - 1))) *
          coatesWilesHom p j g) := by ring
  rw [hcomm, inv_mul_cancel₀ h1p, one_mul]

/-- Multiplicative-to-additive homomorphism property of `tatePerrinRiouBigLogSpec`. -/
theorem colmezColeman_tate_mul {j : ℕ} (hj : 1 ≤ j) {g₁ g₂ : ℚ_[p]⟦X⟧}
    (hg₁ : PowerSeries.constantCoeff g₁ ≠ 0) (hg₂ : PowerSeries.constantCoeff g₂ ≠ 0) :
    tatePerrinRiouBigLogSpec p j (g₁ * g₂) =
      tatePerrinRiouBigLogSpec p j g₁ + tatePerrinRiouBigLogSpec p j g₂ := by
  rw [colmezColeman_tate_specialization p hj, colmezColeman_tate_specialization p hj,
    colmezColeman_tate_specialization p hj, coatesWilesHom_mul p j hg₁ hg₂, mul_add]

/-- **Colmez–Coleman–Kubota–Leopoldt reciprocity on Mazur's cyclotomic unit**:
for every $c \in \mathbb{Z}_p^\times$ and every integer $j \ge 2$,
$$\mathcal{L}^{\mathrm{Col}}_{\mathbb{Q}_p(1), 1, j}(g_c) =
  \frac{(1 - p^{j - 1})\,(c^j - 1)\,B_j}{j!}.$$ -/
theorem colmezColeman_mazurCyclotomicUnit_kubotaLeopoldt (c : ℤ_[p]ˣ) {j : ℕ} (hj : 2 ≤ j) :
    tatePerrinRiouBigLogSpec p j
        (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)) =
      (1 - (p : ℚ_[p]) ^ (j - 1)) * (((c : ℤ_[p]) : ℚ_[p]) ^ j - 1) *
        (bernoulli j : ℚ_[p]) / (j.factorial : ℚ_[p]) := by
  rw [tatePerrinRiouBigLogSpec_def, colemanBigLog_mazurCyclotomicUnit_value c hj]
  have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ j)).symm
  have hfac : (j.factorial : ℚ_[p]) = (j : ℚ_[p]) * (((j - 1).factorial : ℕ) : ℚ_[p]) := by
    conv_lhs => rw [hj_eq, Nat.factorial_succ]
    rw [Nat.cast_mul, ← hj_eq]
  have hj_ne : (j : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfm_ne : (((j - 1).factorial : ℕ) : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]
  field_simp [hj_ne, hfm_ne]

/-- **Finite-character Gauss-sum twist specialization at weight $j \ge 1$**:
normalizing the Gauss-twisted root sum of $\partial^j P$ by $((j - 1)!)^{-1}$ yields the exact
Gauss-sum factor $\tau(\eta^{-1}, \psi_\zeta)$ multiplying the $((j - 1)!)^{-1}$-normalized
$\eta$-twisted moment sum, with explicit inverse factor
$\frac{\eta(-1)}{N}\tau(\eta, \psi_\zeta)$. -/
theorem colmezColeman_gaussTwist_normalization {L : Type*} [Field L] {ι : Type*}
    {N : ℕ} [NeZero N] (hN : (N : L) ≠ 0) {ζ : L} (hζ : IsPrimitiveRoot ζ N)
    {η : DirichletCharacter L N} (hη : η.IsPrimitive)
    (s : Finset ι) (c : ι → L) (m : ι → ℕ) (j : ℕ) :
    (((j - 1).factorial : ℕ) : L)⁻¹ *
        gaussTwistSum N η
          (fun a ↦
            ((polyMahlerDeriv L)^[j]
              (∑ i ∈ s, Polynomial.C (c i) * (1 + Polynomial.X : L[X]) ^ (m i))).eval
              (ζ ^ a.val - 1)) =
      gaussSum η⁻¹ (rootAddChar ζ hζ) *
        ((((j - 1).factorial : ℕ) : L)⁻¹ * ∑ i ∈ s, c i * (m i : L) ^ j * η (m i : ZMod N)) ∧
    (η (-1 : ZMod N) / (N : L) * gaussSum η (rootAddChar ζ hζ)) *
        ((((j - 1).factorial : ℕ) : L)⁻¹ *
          gaussTwistSum N η
            (fun a ↦
              ((polyMahlerDeriv L)^[j]
                (∑ i ∈ s, Polynomial.C (c i) * (1 + Polynomial.X : L[X]) ^ (m i))).eval
                (ζ ^ a.val - 1))) =
      (((j - 1).factorial : ℕ) : L)⁻¹ * ∑ i ∈ s, c i * (m i : L) ^ j * η (m i : ZMod N) := by
  have h1 : (((j - 1).factorial : ℕ) : L)⁻¹ *
      gaussTwistSum N η
        (fun a ↦
          ((polyMahlerDeriv L)^[j]
            (∑ i ∈ s, Polynomial.C (c i) * (1 + Polynomial.X : L[X]) ^ (m i))).eval
            (ζ ^ a.val - 1)) =
      gaussSum η⁻¹ (rootAddChar ζ hζ) *
        ((((j - 1).factorial : ℕ) : L)⁻¹ * ∑ i ∈ s, c i * (m i : L) ^ j * η (m i : ZMod N)) := by
    rw [gaussTwistSum_finset_measure_of_isPrimitive hζ hη]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ← mul_assoc]
  have hprod := gaussSum_mul_gaussSum_inv_same_addChar hη (rootAddChar_isPrimitive hζ)
  have hsq : η (-1 : ZMod N) * η (-1 : ZMod N) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have hinv : η (-1 : ZMod N) / (N : L) * gaussSum η (rootAddChar ζ hζ) *
      gaussSum η⁻¹ (rootAddChar ζ hζ) = 1 := by
    calc
      η (-1 : ZMod N) / (N : L) * gaussSum η (rootAddChar ζ hζ) *
          gaussSum η⁻¹ (rootAddChar ζ hζ)
          = η (-1 : ZMod N) / (N : L) *
              (gaussSum η (rootAddChar ζ hζ) * gaussSum η⁻¹ (rootAddChar ζ hζ)) := by ring
      _ = η (-1 : ZMod N) / (N : L) * (η (-1 : ZMod N) * (N : L)) := by rw [hprod]
      _ = (η (-1 : ZMod N) * η (-1 : ZMod N)) * ((N : L) / (N : L)) := by ring
      _ = 1 := by rw [hsq, div_self hN, mul_one]
  rw [hinv, one_mul]

end ColmezColemanTate

/-! ### 3. Mandatory Instantiated Non-Vacuity Witnesses -/

section Witnesses

private theorem padic_zpow_ne_one_rec (p : ℕ) [hp : Fact p.Prime] {k : ℤ} (hk : k ≠ 0) :
    (p : ℚ_[p]) ^ k ≠ 1 := by
  intro h
  have hnorm : ‖(p : ℚ_[p]) ^ k‖ = ‖(1 : ℚ_[p])‖ := congrArg norm h
  rw [norm_zpow, Padic.norm_p, norm_one] at hnorm
  have h1 : ((p : ℝ)⁻¹) ^ k = 1 := hnorm
  rw [inv_zpow'] at h1
  have hgt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hne : (p : ℝ) ^ (-k) ≠ 1 := by
    rcases lt_or_gt_of_ne (neg_ne_zero.mpr hk) with hlt | hgt0
    · exact ne_of_lt (zpow_lt_one_of_neg₀ hgt hlt)
    · exact ne_of_gt (one_lt_zpow₀ hgt hgt0)
  exact hne h1

private theorem bijective_one_sub_smul_id_rec {K : Type*} [Field K] {c : K} (hc : 1 - c ≠ 0) :
    Function.Bijective (LinearMap.id - c • LinearMap.id : K →ₗ[K] K) := by
  have happ : ∀ x : K, (LinearMap.id - c • LinearMap.id : K →ₗ[K] K) x = (1 - c) * x := fun x ↦ by
    simp [sub_mul]
  constructor
  · intro x y hxy; rw [happ, happ] at hxy; exact mul_left_cancel₀ hc hxy
  · intro y; exact ⟨(1 - c)⁻¹ * y, by rw [happ, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩

private theorem bijective_dual_of_bijective {K D : Type*} [Field K] [AddCommGroup D]
    [Module K D] {f : D →ₗ[K] D} (hf : Function.Bijective f) :
    Function.Bijective (LinearMap.dualMap f) := by
  let e : D ≃ₗ[K] D := LinearEquiv.ofBijective f hf
  have hleft : Function.LeftInverse (LinearMap.dualMap e.symm.toLinearMap) (LinearMap.dualMap f) :=
    fun ℓ ↦ by
      ext x
      exact congrArg ℓ (e.apply_symm_apply x)
  have hright : Function.RightInverse (LinearMap.dualMap e.symm.toLinearMap)
      (LinearMap.dualMap f) :=
    fun ℓ ↦ by
      ext x
      exact congrArg ℓ (e.symm_apply_apply x)
  exact ⟨hleft.injective, hright.surjective⟩

private theorem bijective_tateDual_eulerFactorPos_of_eigen
    {p : ℕ} [Fact p.Prime] {D : Type*} [AddCommGroup D] [Module ℚ_[p] D]
    [FiniteDimensional ℚ_[p] D]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorDual (tateTwist M j hp0) 0)) :
    Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0) := by
  have hEq : eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0 =
      LinearMap.dualMap (eulerFactorDual (tateTwist M j hp0) 0) := by
    ext ℓ x
    have hsm : M.frobenius.symm ((p : ℚ_[p]) ^ j • x) = (p : ℚ_[p]) ^ j • M.frobenius.symm x := by
      apply M.frobenius.injective
      rw [LinearEquiv.apply_symm_apply, map_smulₛₗ, LinearEquiv.apply_symm_apply]
      rfl
    rw [eulerFactorPos_apply, LinearMap.dualMap_apply, eulerFactorDual_apply, zpow_zero, one_smul,
      LinearMap.sub_apply, map_sub, tateTwist_frobenius_apply, LinearMap.smul_apply,
      tateDualPhiModule_frobenius_apply, tateTwist_frobenius_symm_apply, map_smul, hsm,
      map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [neg_neg, sub_zero, zpow_neg_one]
    ring
  rw [hEq]
  exact bijective_dual_of_bijective hbij

/-- **Mandatory Non-Vacuity Witness 1 (Tate representation $V = \mathbb{Q}_p(1)$, $h = 1$)**:
Verifies simultaneously for every prime $p$:
1. $M = \mathbb{Q}_p(1)$ is crystalline (`monodromy = 0`) and weakly admissible;
2. Exact Colmez explicit reciprocity pairing between $(M, 1, 2)$ and $(M^*(1), 0, -2)$ on
   $\mathrm{id} \otimes \delta_{1+p}$ and $1 \otimes \delta_{1+p}$, matching the $\Lambda$-valued
   Iwasawa pairing with exact nonzero cancellation;
3. Colmez–Coleman big logarithm on Mazur's cyclotomic unit $g_{1 + p}(X)$ at $j = 2$:
   $\mathcal{L}^{\mathrm{Col}}_{\mathbb{Q}_p(1), 1, 2}(g_{1+p}) = (1 - p)\,\delta_2(g_{1+p}) =
   (1 - p)((1 + p)^2 - 1) / 12 \neq 0$;
4. Exact primitive Gauss-sum twist mod $3$ over $\mathbb{C}$ with $\tau(\eta, \psi_{\zeta_3})^2 =
   -3 \neq 0$ and normalized $((2 - 1)!)^{-1} = 1$ specialization. -/
theorem colmezExplicitReciprocity_tate_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ (hp0 : (p : ℚ_[p]) ≠ 0) (u : ℤ_[p]ˣ)
      (hbij2 : Function.Bijective (eulerFactorPos (tateTwist (tatePhiModule p 1) 2 hp0) 0))
      (hbijDual2 : Function.Bijective
        (eulerFactorPos (tateTwist (tateDualPhiModule (tatePhiModule p 1) hp0) (-2) hp0) 0))
      (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3) (η : DirichletCharacter ℂ 3),
      (tatePhiModule p 1).monodromy = 0 ∧
      (tatePhiModule p 1).IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
      (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ∧
      let f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
      let g : IwasawaKerPsi p ℚ_[p] := (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] f
      let gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] ℚ_[p]) :=
        (LinearMap.id : Module.Dual ℚ_[p] ℚ_[p]) ⊗ₜ[ℚ_[p]] f
      (perrinRiouSpec (tateDualPhiModule (tatePhiModule p 1) hp0) 0 (-2) hp0 hbijDual2 gDual)
          (perrinRiouSpec (tatePhiModule p 1) 1 2 hp0 hbij2 g) =
        perrinRiouDualSign p 1 2 *
          PowerSeries.constantCoeff
            ((zpowPartialKerPsi p 2 (iwasawaLambdaPairing p ℚ_[p] gDual g)).1.1 : ℚ_[p]⟦X⟧) ∧
      PowerSeries.constantCoeff
          ((zpowPartialKerPsi p 2 (iwasawaLambdaPairing p ℚ_[p] gDual g)).1.1 : ℚ_[p]⟦X⟧) = 1 ∧
      tatePerrinRiouBigLogSpec p 2
          (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit u)) =
        (1 - (p : ℚ_[p])) * ((1 + (p : ℚ_[p])) ^ 2 - 1) / 12 ∧
      tatePerrinRiouBigLogSpec p 2
          (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit u)) ≠ 0 ∧
      η.IsPrimitive ∧
      gaussSum η (rootAddChar ζ hζ) ^ 2 = -3 ∧
      gaussSum η (rootAddChar ζ hζ) ≠ 0 := by
  rcases tatePhiModule_one_witness p with ⟨hp0, hbij2, hcris, hwa, -, -⟩
  rcases kerPsiTwists_dirac_witness p with ⟨u, hu_int, -⟩
  rcases gaussSum_mod_three_witness with ⟨ζ, hζ, η, hη_prim, hτ_ne, hτ_sq, -⟩
  have hbijDual2 : Function.Bijective
      (eulerFactorPos (tateTwist (tateDualPhiModule (tatePhiModule p 1) hp0) (-2) hp0) 0) := by
    apply bijective_tateDual_eulerFactorPos_of_eigen (tatePhiModule p 1) 2 hp0
    have hsymm : ∀ y : ℚ_[p], (tatePhiModule p 1).frobenius.symm y = (p : ℚ_[p]) * y := by
      intro y
      apply (tatePhiModule p 1).frobenius.injective
      rw [LinearEquiv.apply_symm_apply, tatePhiModule_frobenius_apply, ← mul_assoc, zpow_neg_one,
        inv_mul_cancel₀ hp0, one_mul]
    have hEq : eulerFactorDual (tateTwist (tatePhiModule p 1) 2 hp0) 0 =
        (LinearMap.id - ((p : ℚ_[p]) ^ (2 : ℤ)) • LinearMap.id : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) := by
      apply LinearMap.ext; intro x
      simp only [eulerFactorDual_apply, sub_zero, tateTwist_frobenius_symm_apply, hsymm,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, zpow_neg_one, inv_mul_cancel₀ hp0, one_mul]
    rw [hEq]
    exact bijective_one_sub_smul_id_rec (sub_ne_zero.mpr (padic_zpow_ne_one_rec p (by omega)).symm)
  refine ⟨hp0, u, hbij2, hbijDual2, ζ, hζ, η, hcris, hwa, hu_int, ?_⟩
  dsimp only
  set f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
  set g : IwasawaKerPsi p ℚ_[p] := (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] f
  set gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] ℚ_[p]) :=
    (LinearMap.id : Module.Dual ℚ_[p] ℚ_[p]) ⊗ₜ[ℚ_[p]] f
  have hrec := colmezExplicitReciprocity_lambdaPairing (tatePhiModule p 1) 1 2 hp0 hbij2 hbijDual2
    gDual g
  have hpair : PowerSeries.constantCoeff
      ((zpowPartialKerPsi p 2 (iwasawaLambdaPairing p ℚ_[p] gDual g)).1.1 : ℚ_[p]⟦X⟧) = 1 :=
    constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing_tmul_dirac p ℚ_[p] 2 u LinearMap.id 1 rfl
  have hcol : tatePerrinRiouBigLogSpec p 2
        (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit u)) =
      (1 - (p : ℚ_[p])) * ((1 + (p : ℚ_[p])) ^ 2 - 1) / 12 := by
    rw [tatePerrinRiouBigLogSpec_def, colemanBigLog_mazurCyclotomicUnit_two u, hu_int]
    simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_natCast]
  have hcol_ne : tatePerrinRiouBigLogSpec p 2
      (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit u)) ≠ 0 := by
    rw [hcol]
    have hp1 : (1 : ℚ_[p]) - (p : ℚ_[p]) ≠ 0 :=
      sub_ne_zero.mpr (by simpa using (padic_zpow_ne_one_rec p (k := 1) one_ne_zero).symm)
    have hfac : (1 + (p : ℚ_[p])) ^ 2 - 1 ≠ 0 := by
      have hrew : (1 + (p : ℚ_[p])) ^ 2 - 1 = (p : ℚ_[p]) * ((p : ℚ_[p]) + 2) := by ring
      rw [hrew]
      refine mul_ne_zero hp0 ?_
      have h2 : ((p + 2 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add] using h2
    exact div_ne_zero (mul_ne_zero hp1 hfac) (by norm_num)
  exact ⟨hrec, hpair, hcol, hcol_ne, hη_prim, hτ_sq, hτ_ne⟩

/-- **Mandatory Non-Vacuity Witness 1b (Dual-exponential / Big-Logarithm Bloch–Kato witness for
$V = \mathbb{Q}_p(1)$, $h = 1$, $j = -2$)**:
In the dual-exponential regime $h + j = -1 \le 0$ for $M = \mathbb{Q}_p(1)$, both $M$ and
$M^*(1)$ are crystalline, $M$ is weakly admissible, and taking $\mathrm{Fil}^0 D^* = \bot$
(matching $\mathrm{Fil}^0 D^*(\mathbb{Q}_p(2)) = 0$ with $\mathrm{Fil}^0 D(\mathbb{Q}_p(-1)) =
D$) realizes Bloch–Kato dual-exponential inversion without isotropy contradiction. This witness
explicitly instantiates `perrinRiouBigLogSpec`, `perrinRiouBigLogD`, `Submodule.liftQ`,
`LinearMap.dualMap`, and `colmezExplicitReciprocity_bigLogD_eq_evalTwist` with nonzero
evaluations $\mathcal{L}^{\mathrm{spec}}(z)(g^*) = 1$ and
$\mathcal{L}^D(z) = \mathrm{ev}_2(g) = (1 + p)^2 \neq 0$. -/
theorem colmezExplicitReciprocity_bigLog_tate_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ (hp0 : (p : ℚ_[p]) ≠ 0) (u : ℤ_[p]ˣ)
      (hbij : Function.Bijective (eulerFactorPos (tateTwist (tatePhiModule p 1) (-2) hp0) 0))
      (hbijDual : Function.Bijective
        (eulerFactorPos (tateTwist (tateDualPhiModule (tatePhiModule p 1) hp0) (-(-2)) hp0) 0))
      (B : ℚ_[p] →ₗ[ℚ_[p]] Module.Dual ℚ_[p] ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p])
      (fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] ℚ_[p]))
      (hfilDual : fil0Dual ≤ LinearMap.ker (LinearMap.id : Module.Dual ℚ_[p] ℚ_[p] →ₗ[ℚ_[p]] _))
      (z : ℚ_[p]),
      (tatePhiModule p 1).monodromy = 0 ∧
      (tateDualPhiModule (tatePhiModule p 1) hp0).monodromy = 0 ∧
      (tatePhiModule p 1).IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
      fil0Dual = ⊥ ∧
      (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ∧
      let f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
      let g : IwasawaKerPsi p ℚ_[p] := (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] f
      let gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] ℚ_[p]) :=
        (LinearMap.id : Module.Dual ℚ_[p] ℚ_[p]) ⊗ₜ[ℚ_[p]] f
      (∀ ℓ : Module.Dual ℚ_[p] ℚ_[p],
        ((LinearMap.dualMap (Submodule.liftQ fil0Dual LinearMap.id hfilDual)).comp B) z
            (Submodule.Quotient.mk ℓ) =
          ℓ (perrinRiouSpec (tatePhiModule p 1) 1 (-2) hp0 hbij g)) ∧
      perrinRiouBigLogSpec (tatePhiModule p 1) 1 (-2) hp0 hbijDual B fil0Dual LinearMap.id
          hfilDual z gDual = 1 ∧
      perrinRiouBigLogD (tatePhiModule p 1) 1 (-2) hp0 hbijDual B fil0Dual LinearMap.id
          hfilDual z = iwasawaEvalTwist p ℚ_[p] (-2) g ∧
      iwasawaEvalTwist p ℚ_[p] (-2) g = (1 + (p : ℚ_[p])) ^ 2 ∧
      iwasawaEvalTwist p ℚ_[p] (-2) g ≠ 0 := by
  rcases tatePhiModule_one_witness p with ⟨hp0, -, hcris, hwa, -, -⟩
  rcases kerPsiTwists_dirac_witness p with ⟨u, hu_int, -⟩
  have hcrisDual : (tateDualPhiModule (tatePhiModule p 1) hp0).monodromy = 0 :=
    tateDualPhiModule_isCrystalline (tatePhiModule p 1) hp0 hcris
  have hbij : Function.Bijective (eulerFactorPos (tateTwist (tatePhiModule p 1) (-2) hp0) 0) := by
    have hEq : eulerFactorPos (tateTwist (tatePhiModule p 1) (-2) hp0) 0 =
        (LinearMap.id - (p : ℚ_[p]) • LinearMap.id : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) := by
      apply LinearMap.ext; intro x
      rw [eulerFactorPos_apply, zpow_zero, one_smul, tateTwist_frobenius_apply,
        tatePhiModule_frobenius_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hp0]
      norm_num
    rw [hEq]
    exact bijective_one_sub_smul_id_rec
      (sub_ne_zero.mpr (by simpa using (padic_zpow_ne_one_rec p (k := 1) one_ne_zero).symm))
  have hbijDual : Function.Bijective
      (eulerFactorPos (tateTwist (tateDualPhiModule (tatePhiModule p 1) hp0) (-(-2)) hp0) 0) := by
    apply bijective_tateDual_eulerFactorPos_of_eigen (tatePhiModule p 1) (-2) hp0
    have hsymm : ∀ y : ℚ_[p], (tatePhiModule p 1).frobenius.symm y = (p : ℚ_[p]) * y := by
      intro y
      apply (tatePhiModule p 1).frobenius.injective
      rw [LinearEquiv.apply_symm_apply, tatePhiModule_frobenius_apply, ← mul_assoc, zpow_neg_one,
        inv_mul_cancel₀ hp0, one_mul]
    have hEq : eulerFactorDual (tateTwist (tatePhiModule p 1) (-2) hp0) 0 =
        (LinearMap.id - ((p : ℚ_[p]) ^ (-2 : ℤ)) • LinearMap.id : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) := by
      apply LinearMap.ext; intro x
      simp only [eulerFactorDual_apply, sub_zero, tateTwist_frobenius_symm_apply, hsymm,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, zpow_neg_one, inv_mul_cancel₀ hp0, one_mul]
    rw [hEq]
    exact bijective_one_sub_smul_id_rec (sub_ne_zero.mpr (padic_zpow_ne_one_rec p (by omega)).symm)
  let fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] ℚ_[p]) := ⊥
  have hfilDual : fil0Dual ≤ LinearMap.ker (LinearMap.id : Module.Dual ℚ_[p] ℚ_[p] →ₗ[ℚ_[p]] _) :=
    bot_le
  let B : ℚ_[p] →ₗ[ℚ_[p]] Module.Dual ℚ_[p] ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p] :=
    (Module.evalEquiv ℚ_[p] ℚ_[p]).toLinearMap
  set f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
  set g : IwasawaKerPsi p ℚ_[p] := (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] f
  set gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] ℚ_[p]) :=
    (LinearMap.id : Module.Dual ℚ_[p] ℚ_[p]) ⊗ₜ[ℚ_[p]] f
  set z : ℚ_[p] := perrinRiouSpec (tatePhiModule p 1) 1 (-2) hp0 hbij g
  have hdual : ∀ ℓ : Module.Dual ℚ_[p] ℚ_[p],
      ((LinearMap.dualMap (Submodule.liftQ fil0Dual LinearMap.id hfilDual)).comp B) z
          (Submodule.Quotient.mk ℓ) =
        ℓ (perrinRiouSpec (tatePhiModule p 1) 1 (-2) hp0 hbij g) := fun ℓ ↦ by
    rw [LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.liftQ_apply]
    rfl
  have hlog : perrinRiouBigLogSpec (tatePhiModule p 1) 1 (-2) hp0 hbijDual B fil0Dual LinearMap.id
        hfilDual z gDual = 1 := by
    rw [colmezExplicitReciprocity_bigLog_eq_lambdaPairing (tatePhiModule p 1) 1 (-2) hp0 hbij
      hbijDual B fil0Dual LinearMap.id hfilDual hdual gDual]
    exact constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing_tmul_dirac p ℚ_[p] (-2) u
      LinearMap.id 1 rfl
  have hlogD : perrinRiouBigLogD (tatePhiModule p 1) 1 (-2) hp0 hbijDual B fil0Dual LinearMap.id
        hfilDual z = iwasawaEvalTwist p ℚ_[p] (-2) g :=
    colmezExplicitReciprocity_bigLogD_eq_evalTwist (tatePhiModule p 1) 1 (-2) hp0 hbij hbijDual B
      fil0Dual LinearMap.id hfilDual hdual
  have hev : iwasawaEvalTwist p ℚ_[p] (-2) g = (1 + (p : ℚ_[p])) ^ 2 := by
    rw [iwasawaEvalTwist_tmul, smul_eq_mul, mul_one,
      constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi, AbstractMeasure.dirac_apply]
    change ((unitsZPowCharacter p (-(-2 : ℤ)) u : ℤ_[p]) : ℚ_[p]) = (1 + (p : ℚ_[p])) ^ 2
    rw [unitsZPowCharacter_apply, neg_neg]
    have hpow : (((u ^ (2 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = (((u : ℤ_[p]) : ℚ_[p])) ^ 2 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
        PadicInt.coe_pow]
    rw [hpow, hu_int, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_natCast]
  have hev_ne : iwasawaEvalTwist p ℚ_[p] (-2) g ≠ 0 := by
    rw [hev]
    have h1p : (1 : ℚ_[p]) + (p : ℚ_[p]) ≠ 0 := by
      have hnat : ((1 + p : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add] using hnat
    exact pow_ne_zero 2 h1p
  exact ⟨hp0, u, hbij, hbijDual, B, fil0Dual, hfilDual, z,
    hcris, hcrisDual, hwa, rfl, hu_int, hdual, hlog, hlogD, hev, hev_ne⟩

private theorem bijective_rankTwo_tateDual_eulerFactorPos
    (p : ℕ) [hp : Fact p.Prime] (hp0 : (p : ℚ_[p]) ≠ 0) :
    Function.Bijective
      (eulerFactorPos
        (tateTwist
          (tateDualPhiModule (rankTwoUnramifiedPhiModule p ℚ_[p] 1 (Units.mk0 (p : ℚ_[p]) hp0))
            hp0)
          (1 : ℤ) hp0)
        0) := by
  have h1 : (1 : ℤ) = -(-1 : ℤ) := rfl
  rw [h1]
  set M₀ := rankTwoUnramifiedPhiModule p ℚ_[p] 1 (Units.mk0 (p : ℚ_[p]) hp0)
  apply bijective_tateDual_eulerFactorPos_of_eigen M₀ (-1) hp0
  have hsymm : ∀ w : Fin 2 → ℚ_[p], M₀.frobenius.symm w = ![w 0, (p : ℚ_[p])⁻¹ * w 1] := by
    intro w
    apply M₀.frobenius.injective
    rw [LinearEquiv.apply_symm_apply]
    have hfrob := rankTwoUnramifiedPhiModule_frobenius_apply p ℚ_[p] 1
      (Units.mk0 (p : ℚ_[p]) hp0) ![w 0, (p : ℚ_[p])⁻¹ * w 1]
    rw [hfrob]
    ext i
    fin_cases i
    · simp
    · simp [← mul_assoc, mul_inv_cancel₀ hp0]
  have happly : ∀ v : Fin 2 → ℚ_[p],
      eulerFactorDual (tateTwist M₀ (-1) hp0) 0 v =
      ![(1 - (p : ℚ_[p]) ^ (-2 : ℤ)) * v 0, (1 - (p : ℚ_[p]) ^ (-3 : ℤ)) * v 1] := by
    intro v
    rw [eulerFactorDual_apply, sub_zero, tateTwist_frobenius_symm_apply, hsymm]
    ext i
    fin_cases i
    · change v 0 - (p : ℚ_[p]) ^ (-1 : ℤ) * ((p : ℚ_[p]) ^ (-1 : ℤ) * v 0) =
        (1 - (p : ℚ_[p]) ^ (-2 : ℤ)) * v 0
      rw [← mul_assoc, ← zpow_add₀ hp0]
      norm_num
      ring
    · change v 1 - (p : ℚ_[p]) ^ (-1 : ℤ) * ((p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) ^ (-1 : ℤ) * v 1)) =
        (1 - (p : ℚ_[p]) ^ (-3 : ℤ)) * v 1
      rw [← zpow_neg_one, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hp0, ← zpow_add₀ hp0]
      norm_num
      ring
  have hc0 : (1 : ℚ_[p]) - (p : ℚ_[p]) ^ (-2 : ℤ) ≠ 0 :=
    sub_ne_zero.mpr (padic_zpow_ne_one_rec p (by omega)).symm
  have hc1 : (1 : ℚ_[p]) - (p : ℚ_[p]) ^ (-3 : ℤ) ≠ 0 :=
    sub_ne_zero.mpr (padic_zpow_ne_one_rec p (by omega)).symm
  constructor
  · intro x y hxy
    rw [happly, happly] at hxy
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hc0 (congrFun hxy 0)
    · exact mul_left_cancel₀ hc1 (congrFun hxy 1)
  · intro y
    refine ⟨![((1 - (p : ℚ_[p]) ^ (-2 : ℤ))⁻¹) * y 0,
      ((1 - (p : ℚ_[p]) ^ (-3 : ℤ))⁻¹) * y 1], ?_⟩
    rw [happly]
    ext i
    fin_cases i
    · change (1 - (p : ℚ_[p]) ^ (-2 : ℤ)) * ((1 - (p : ℚ_[p]) ^ (-2 : ℤ))⁻¹ * y 0) = y 0
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    · change (1 - (p : ℚ_[p]) ^ (-3 : ℤ)) * ((1 - (p : ℚ_[p]) ^ (-3 : ℤ))⁻¹ * y 1) = y 1
      rw [← mul_assoc, mul_inv_cancel₀ hc1, one_mul]

private theorem colmezExplicitReciprocity_lambdaPairing_eq {p : ℕ} [Fact p.Prime]
    {D : Type*} [AddCommGroup D] [Module ℚ_[p] D] [FiniteDimensional ℚ_[p] D]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    {h j h' j' : ℤ} (hh : h' = 1 - h) (hj : j' = -j) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) j' hp0) 0))
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    (perrinRiouSpec (tateDualPhiModule M hp0) h' j' hp0 hbijDual gDual)
        (perrinRiouSpec M h j hp0 hbij g) =
      perrinRiouDualSign p h j *
        PowerSeries.constantCoeff
          ((zpowPartialKerPsi p j (iwasawaLambdaPairing p D gDual g)).1.1 : ℚ_[p]⟦X⟧) := by
  subst hh
  subst hj
  exact colmezExplicitReciprocity_lambdaPairing M h j hp0 hbij hbijDual gDual g

/-- **Mandatory Non-Vacuity Witness 2 (Rank-two unramified crystalline $\varphi$-module $D_{1, p}$
with distinct eigenvalues $\alpha = 1, \beta = p$)**:
Verifies simultaneously for every prime $p$:
1. $M = D_{1, p}$ is crystalline (`monodromy = 0`) and weakly admissible;
2. Exact Euler-factor specializations at BOTH positive twist $j = 2$ (nonzero on $\alpha = 1$
   eigenline, exceptional zero on $\beta = p$ eigenline) and nonpositive twist $j = -1$ (nonzero
   on both eigenlines);
3. Exact Colmez explicit reciprocity pairing between $(D_{1, p}, 1, -1)$ and
   $(D_{1, p}^*(1), 0, 1)$ on BOTH eigenlines against the dual basis functionals $\mathrm{proj}_0$
   and $\mathrm{proj}_1$, matching the $\Lambda$-valued Iwasawa pairing identically. -/
theorem colmezExplicitReciprocity_rankTwo_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ (hp0 : (p : ℚ_[p]) ≠ 0) (u : ℤ_[p]ˣ)
      (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]))
      (hbij2 : Function.Bijective (eulerFactorPos (tateTwist M 2 hp0) 0))
      (hbijNeg1 : Function.Bijective (eulerFactorPos (tateTwist M (-1) hp0) 0))
      (hbijDualNeg1 : Function.Bijective
        (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (1 : ℤ) hp0) 0)),
      M = rankTwoUnramifiedPhiModule p ℚ_[p] 1 (Units.mk0 (p : ℚ_[p]) hp0) ∧
      M.monodromy = 0 ∧
      M.IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
      (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ∧
      let f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
      let g₁ : IwasawaKerPsi p (Fin 2 → ℚ_[p]) := ![(1 : ℚ_[p]), 0] ⊗ₜ[ℚ_[p]] f
      let g₂ : IwasawaKerPsi p (Fin 2 → ℚ_[p]) := ![(0 : ℚ_[p]), 1] ⊗ₜ[ℚ_[p]] f
      let gDual₁ : IwasawaKerPsi p (Module.Dual ℚ_[p] (Fin 2 → ℚ_[p])) :=
        (LinearMap.proj (0 : Fin 2) : Module.Dual ℚ_[p] (Fin 2 → ℚ_[p])) ⊗ₜ[ℚ_[p]] f
      let gDual₂ : IwasawaKerPsi p (Module.Dual ℚ_[p] (Fin 2 → ℚ_[p])) :=
        (LinearMap.proj (1 : Fin 2) : Module.Dual ℚ_[p] (Fin 2 → ℚ_[p])) ⊗ₜ[ℚ_[p]] f
      perrinRiouSpec M 1 2 hp0 hbij2 g₁ ≠ 0 ∧
      perrinRiouSpec M 1 2 hp0 hbij2 g₂ = 0 ∧
      perrinRiouSpec M 1 (-1) hp0 hbijNeg1 g₁ ≠ 0 ∧
      perrinRiouSpec M 1 (-1) hp0 hbijNeg1 g₂ ≠ 0 ∧
      (perrinRiouSpec (tateDualPhiModule M hp0) 0 (1 : ℤ) hp0 hbijDualNeg1 gDual₁)
          (perrinRiouSpec M 1 (-1) hp0 hbijNeg1 g₁) =
        perrinRiouDualSign p 1 (-1) *
          PowerSeries.constantCoeff
            ((zpowPartialKerPsi p (-1) (iwasawaLambdaPairing p (Fin 2 → ℚ_[p]) gDual₁ g₁)).1.1 :
              ℚ_[p]⟦X⟧) ∧
      PowerSeries.constantCoeff
          ((zpowPartialKerPsi p (-1) (iwasawaLambdaPairing p (Fin 2 → ℚ_[p]) gDual₁ g₁)).1.1 :
            ℚ_[p]⟦X⟧) = 1 ∧
      (perrinRiouSpec (tateDualPhiModule M hp0) 0 (1 : ℤ) hp0 hbijDualNeg1 gDual₂)
          (perrinRiouSpec M 1 (-1) hp0 hbijNeg1 g₂) =
        perrinRiouDualSign p 1 (-1) *
          PowerSeries.constantCoeff
            ((zpowPartialKerPsi p (-1) (iwasawaLambdaPairing p (Fin 2 → ℚ_[p]) gDual₂ g₂)).1.1 :
              ℚ_[p]⟦X⟧) ∧
      PowerSeries.constantCoeff
          ((zpowPartialKerPsi p (-1) (iwasawaLambdaPairing p (Fin 2 → ℚ_[p]) gDual₂ g₂)).1.1 :
            ℚ_[p]⟦X⟧) = 1 := by
  rcases perrinRiouBigExp_rankTwo_witness p with
    ⟨hp0, u, M, hbij2, hbijNeg1, hM, hcris, hwa, hu_int,
      -, h2_1_ne, h2_2, -, hN1_1_ne, -, hN1_2_ne⟩
  have hbijDualNeg1 : Function.Bijective
      (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (1 : ℤ) hp0) 0) := by
    subst hM
    exact bijective_rankTwo_tateDual_eulerFactorPos p hp0
  refine ⟨hp0, u, M, hbij2, hbijNeg1, hbijDualNeg1, hM, hcris, hwa, hu_int,
    h2_1_ne, h2_2, hN1_1_ne, hN1_2_ne, ?_, ?_, ?_, ?_⟩
  · exact colmezExplicitReciprocity_lambdaPairing_eq M (h := 1) (j := -1)
      (by norm_num) (by norm_num) hp0 hbijNeg1 hbijDualNeg1 _ _
  · exact constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing_tmul_dirac p (Fin 2 → ℚ_[p]) (-1) u
      (LinearMap.proj (0 : Fin 2)) ![(1 : ℚ_[p]), 0] (by simp)
  · exact colmezExplicitReciprocity_lambdaPairing_eq M (h := 1) (j := -1)
      (by norm_num) (by norm_num) hp0 hbijNeg1 hbijDualNeg1 _ _
  · exact constantCoeff_zpowPartialKerPsi_iwasawaLambdaPairing_tmul_dirac p (Fin 2 → ℚ_[p]) (-1) u
      (LinearMap.proj (1 : Fin 2)) ![(0 : ℚ_[p]), 1] (by simp)

end Witnesses

end

end

end SyntomicRegulator
