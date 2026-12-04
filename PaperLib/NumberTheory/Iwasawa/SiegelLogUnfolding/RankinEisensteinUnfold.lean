/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SyntomicRegulatorClosure.FilteredPhiNCore
public import PaperLib.NumberTheory.Iwasawa.SiegelLogUnfolding.SiegelLogTower
public import PaperLib.NumberTheory.PadicHodge.KatoReciprocity.RankinBettiPairing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rankin–Selberg Eisenstein Unfolding and Anti-Tautology Separation

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module connects the
genuine $q$-expansion Siegel–Eisenstein towers of `SiegelLogTower` directly to
`RankinBettiPairing`, `SyntomicExplicitReciprocity`, and `EtaleSyntomicBridge`, establishing
non-tautological ($l_{\mathrm{geom}}$-independent) Rankin–Selberg unfolding (K. Kato, *Astérisque*
**295**, 2004, §§5–7, Thm. 6.6, §11.3; G. Shimura, *Comm. Pure Appl. Math.* **29**, 1976;
A. J. Scholl, *Invent. Math.* **100**, 1990):

1. **$l_{\mathrm{geom}}$-independent Hodge functionals**: defines `fourierConvolutionEval`,
   `fourierConvolutionHodgeFunctional` (diamond-invariant), `twistedFourierHodgeFunctional`
   ($\chi$-equivariant), `cuspTraceHodgeFunctional`, and `kugaModularSymbolHodgeFunctional`,
   none parameterized by any $L$-value or external period.
2. **Genuine Gauss-sum Fourier–Mellin unfolding of smoothed Eisenstein $q$-expansions**: proves
   `smoothedEisensteinTwo_fourier_unfolding` and `smoothedEisensteinHigher_fourier_unfolding`,
   explicitly factoring out parity sign $1 + (-1)^{k_E}\chi(-1)$, Gauss sum $\tau(\chi, e_\zeta)$,
   $(c, d)$-smoothing factor, and $p$-depleted divisor-convolution Dirichlet sums.
3. **Kato critical-twist syntomic factorization & Betti/Kuga bridge**: proves
   `qExpansion_katoCritical_unfolding_factorization`,
   `eigenformCuspResidue_katoCritical_unfolding_eval`, and
   `rankinBetti_kuga_syntomic_unfolding_compat`.
4. **Anti-tautology uniqueness & bogus-$l$ separation**: proves
   `antiTautology_unique_l_geom_of_eisenstein_unfolding`, showing that for any fixed tower $T$ and
   $l_{\mathrm{geom}}$-independent functional $\ell$, when $E_p(f, j) \ne 0$ and $(c, d)$ is
   admissible, at most one `l : CoefficientField f` satisfies `heisen`, explicitly refuting every
   `l_bogus ≠ l_true`.
-/

public section
noncomputable section

open CongruenceSubgroup HeckeRing.GL2 IsDedekindDomain Matrix.GeneralLinearGroup ModularForm
open NumberField TauCeti
open NumberTheory.SiegelLogResidue NumberTheory.SiegelLogDifferential
open NumberTheory.SyntomicLogKernel NumberTheory.SyntomicModularDifferential
open NumberTheory.RankinBettiPairing
open NumberTheory.Iwasawa.SyntomicExplicitReciprocity
open NumberTheory.Iwasawa.KatoSyntomic.SchollKugaProjector
open NumberTheory.Iwasawa.KatoSyntomic.ModularCriticalPeriod
open PaperLib.NumberTheory.EulerSystems.Kato.SyntomicRegulatorClosure.FilteredPhiNCore
open PaperLib.NumberTheory.EulerSystems.Kato.ModularTowerPushforward hiding canonicalSmoothingInt
open scoped BigOperators NumberField NumberTheory.SiegelLogResidue.SmoothingPair
open scoped NumberTheory.SiegelLogDifferential NumberTheory.SyntomicLogKernel
open scoped NumberTheory.SyntomicModularDifferential NumberTheory.RankinBettiPairing

namespace PaperLib.NumberTheory.Iwasawa.SiegelLogUnfolding

/-! ### 1. $l_{\mathrm{geom}}$-Independent Fourier-Convolution and Cusp-Trace Hodge Functionals -/

section NonTautologicalHodgeFunctionals

/-- Cuspidal Fourier-convolution $q$-series functional
$\Lambda^{\mathrm{Fou}}_{f, j, B}(F) = \sum_{m=1}^{B} a_m(f)\, m^{-j}\, \mathrm{coeff}_m(F)$,
constructed solely from the Fourier coefficients of `f : HeckeNewform E N k` (completely
independent of any external $L$-value parameter). -/
@[expose] def fourierConvolutionEval {E : Type*} [Field E] {N k : ℕ}
    (f : HeckeNewform E N k) (j B : ℕ) : PowerSeries E →ₗ[E] E where
  toFun F := ∑ m ∈ Finset.Icc 1 B, f.coeff m * ((m : E) ^ j)⁻¹ * PowerSeries.coeff m F
  map_add' F G := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring

/-- Evaluation formula for `fourierConvolutionEval`. -/
@[simp] theorem fourierConvolutionEval_apply {E : Type*} [Field E] {N k : ℕ}
    (f : HeckeNewform E N k) (j B : ℕ) (F : PowerSeries E) :
    fourierConvolutionEval f j B F =
      ∑ m ∈ Finset.Icc 1 B, f.coeff m * ((m : E) ^ j)⁻¹ * PowerSeries.coeff m F := rfl

/-- Diamond-invariant, $l_{\mathrm{geom}}$-independent Fourier-convolution Hodge functional on
`TowerFil (qExpansionEigenformModule E p k hk a_p eps_p heps) N n 1`, summing
`fourierConvolutionEval f j B ((ξ.1 u).1)` over all $u \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$.
-/
@[expose] def fourierConvolutionHodgeFunctional {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (n : ℕ) (f : HeckeNewform E N k) (j B : ℕ) :
    TowerFil (qExpansionEigenformModule E p k hk a_p eps_p heps) N n 1 →ₗ[E] E :=
  tameTraceHodgeFunctional (qExpansionEigenformModule E p k hk a_p eps_p heps) N n
    ((fourierConvolutionEval f j B).comp (LinearMap.fst E (PowerSeries E) (PowerSeries E)))

/-- **Diamond Invariance of `fourierConvolutionHodgeFunctional`**: invariant under every diamond
operator $\langle a \rangle_n$ ($a \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$). -/
theorem fourierConvolutionHodgeFunctional_diamond {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (n : ℕ) (f : HeckeNewform E N k) (j B : ℕ) (a : DiamondUnits N p n)
    (ξ : TowerFil (qExpansionEigenformModule E p k hk a_p eps_p heps) N n 1) :
    fourierConvolutionHodgeFunctional hk a_p eps_p heps n f j B
        (diamondTowerFil (qExpansionEigenformModule E p k hk a_p eps_p heps) N n 1 a ξ) =
      fourierConvolutionHodgeFunctional hk a_p eps_p heps n f j B ξ :=
  tameTraceHodgeFunctional_diamond _ N n _ a ξ

/-- Dirichlet-character-twisted, $l_{\mathrm{geom}}$-independent Fourier-convolution Hodge
functional $\sum_{u \in (\mathbb{Z}/N p^n \mathbb{Z})^\times} \chi(u)\,
\Lambda^{\mathrm{Fou}}_{f, j, B}((\xi(u))_1)$. -/
@[expose] def twistedFourierHodgeFunctional {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (n : ℕ) (χ : DirichletCharacter E (N * p ^ n)) (f : HeckeNewform E N k) (j B : ℕ) :
    TowerFil (qExpansionEigenformModule E p k hk a_p eps_p heps) N n 1 →ₗ[E] E where
  toFun ξ := ∑ u : DiamondUnits N p n, χ (u : ZMod (N * p ^ n)) *
    fourierConvolutionEval f j B (ξ.1 u).1
  map_add' ξ₁ ξ₂ := by
    simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, map_add, mul_add,
      Finset.sum_add_distrib]
  map_smul' c ξ := by
    simp only [SetLike.val_smul, Pi.smul_apply, Prod.smul_fst, map_smul, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring

/-- **Exact $\chi$-Equivariance of `twistedFourierHodgeFunctional`** under every diamond operator
$\langle a \rangle_n$. -/
theorem twistedFourierHodgeFunctional_diamond {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (n : ℕ) (χ : DirichletCharacter E (N * p ^ n)) (f : HeckeNewform E N k) (j B : ℕ)
    (a : DiamondUnits N p n)
    (ξ : TowerFil (qExpansionEigenformModule E p k hk a_p eps_p heps) N n 1) :
    twistedFourierHodgeFunctional hk a_p eps_p heps n χ f j B
        (diamondTowerFil (qExpansionEigenformModule E p k hk a_p eps_p heps) N n 1 a ξ) =
      χ (a : ZMod (N * p ^ n)) *
        twistedFourierHodgeFunctional hk a_p eps_p heps n χ f j B ξ := by
  change (∑ u : DiamondUnits N p n,
      χ (u : ZMod (N * p ^ n)) * fourierConvolutionEval f j B (ξ.1 (a⁻¹ * u)).1) =
    χ (a : ZMod (N * p ^ n)) *
      ∑ u : DiamondUnits N p n, χ (u : ZMod (N * p ^ n)) * fourierConvolutionEval f j B (ξ.1 u).1
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun u : DiamondUnits N p n ↦
    χ (u : ZMod (N * p ^ n)) * fourierConvolutionEval f j B (ξ.1 (a⁻¹ * u)).1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change χ ((a * u : DiamondUnits N p n) : ZMod (N * p ^ n)) *
      fourierConvolutionEval f j B (ξ.1 (a⁻¹ * (a * u))).1 = _
  rw [Units.val_mul, map_mul, inv_mul_cancel_left, mul_assoc]

/-- Diamond-invariant, $l_{\mathrm{geom}}$-independent cusp-trace Hodge functional on the
2-dimensional companion eigenform module `eigenformFilteredModule`. -/
@[expose] def cuspTraceHodgeFunctional {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0) (n : ℕ) :
    TowerFil (eigenformFilteredModule E p k hk a_p eps_p heps) N n 1 →ₗ[E] E :=
  tameTraceHodgeFunctional (eigenformFilteredModule E p k hk a_p eps_p heps) N n
    (LinearMap.proj (R := E) (φ := fun _ : Fin 2 ↦ E) 0)

/-- **Diamond Invariance of `cuspTraceHodgeFunctional`**. -/
theorem cuspTraceHodgeFunctional_diamond {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0) (n : ℕ)
    (a : DiamondUnits N p n)
    (ξ : TowerFil (eigenformFilteredModule E p k hk a_p eps_p heps) N n 1) :
    cuspTraceHodgeFunctional hk a_p eps_p heps n
        (diamondTowerFil (eigenformFilteredModule E p k hk a_p eps_p heps) N n 1 a ξ) =
      cuspTraceHodgeFunctional hk a_p eps_p heps n ξ :=
  tameTraceHodgeFunctional_diamond _ N n _ a ξ

/-- Kuga–Sato modular-symbol coupled, diamond-invariant, $l_{\mathrm{geom}}$-independent Hodge
functional combining `cuspTraceHodgeFunctional` with Scholl's parabolic functional
`kugaParabolicLFunctional` on a class $W \in \mathrm{KugaCohomologySpace}\,(k - 2)\,E$. -/
@[expose] def kugaModularSymbolHodgeFunctional {E : Type*} [Field E] [CharZero E]
    {M N p k : ℕ} [NeZero M] [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) (n : ℕ) (uCard : Eˣ)
    (huCard : (uCard : E) = (Fintype.card (SchollKugaGroup (k - 2) N) : E))
    (χ : DirichletCharacter E M) (ξ_sym : ModularSymbol E M (k - 2))
    (W : KugaCohomologySpace (k - 2) E) :
    TowerFil (eigenformFilteredModule E p k hk a_p eps_p heps) N n 1 →ₗ[E] E :=
  (kugaParabolicLFunctional N k uCard huCard χ ξ_sym W) •
    cuspTraceHodgeFunctional hk a_p eps_p heps n

/-- **Diamond Invariance of `kugaModularSymbolHodgeFunctional`**. -/
theorem kugaModularSymbolHodgeFunctional_diamond {E : Type*} [Field E] [CharZero E]
    {M N p k : ℕ} [NeZero M] [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E)
    (heps : eps_p ≠ 0) (n : ℕ) (uCard : Eˣ)
    (huCard : (uCard : E) = (Fintype.card (SchollKugaGroup (k - 2) N) : E))
    (χ : DirichletCharacter E M) (ξ_sym : ModularSymbol E M (k - 2))
    (W : KugaCohomologySpace (k - 2) E) (a : DiamondUnits N p n)
    (ξ : TowerFil (eigenformFilteredModule E p k hk a_p eps_p heps) N n 1) :
    kugaModularSymbolHodgeFunctional hk a_p eps_p heps n uCard huCard χ ξ_sym W
        (diamondTowerFil (eigenformFilteredModule E p k hk a_p eps_p heps) N n 1 a ξ) =
      kugaModularSymbolHodgeFunctional hk a_p eps_p heps n uCard huCard χ ξ_sym W ξ := by
  simp only [kugaModularSymbolHodgeFunctional, LinearMap.smul_apply,
    cuspTraceHodgeFunctional_diamond]

end NonTautologicalHodgeFunctionals

/-! ### 2. Genuine Gauss-Sum Fourier–Mellin Unfolding of Smoothed Eisenstein Series -/

section SmoothedEisensteinFourierUnfolding

private lemma zpow_zmod_val_eq_zpow {E : Type*} [CommRing E] {M : ℕ} [NeZero M]
    (ζ : Eˣ) (hζ : ζ ^ M = 1) (t : ℤ) :
    ζ ^ ((t : ZMod M).val : ℕ) = ζ ^ t := by
  have hmod : (((t : ZMod M).val : ℕ) : ℤ) ≡ t [ZMOD (M : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have heq : (((t : ZMod M).val : ℕ) : ℤ) = t + (M : ℤ) * q := by linarith
  rw [← zpow_natCast, heq, zpow_add, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]

/-- Additive character $x \mapsto \zeta^{x.\mathrm{val}}$ on `ZMod M` induced by any $M$-th root
of unity $\zeta \in E^\times$ ($\zeta^M = 1$). -/
@[expose] def rootAddChar {E : Type*} [CommRing E] {M : ℕ} [NeZero M]
    (ζ : Eˣ) (hζ : ζ ^ M = 1) : AddChar (ZMod M) E where
  toFun x := (↑(ζ ^ x.val) : E)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    have hmod : (x + y).val = (x.val + y.val) % M := ZMod.val_add x y
    have hdiv := Nat.div_add_mod (x.val + y.val) M
    have hpow : ζ ^ ((x.val + y.val) % M) = ζ ^ (x.val + y.val) := by
      calc ζ ^ ((x.val + y.val) % M)
          = (ζ ^ M) ^ ((x.val + y.val) / M) * ζ ^ ((x.val + y.val) % M) := by
              rw [hζ, one_pow, one_mul]
        _ = ζ ^ (M * ((x.val + y.val) / M) + (x.val + y.val) % M) := by
              rw [pow_add, pow_mul]
        _ = ζ ^ (x.val + y.val) := by rw [hdiv]
    rw [hmod, hpow, pow_add, Units.val_mul]

/-- Evaluation of `rootAddChar` on an integer cast `(t : ZMod M)` recovers `ζ ^ t`. -/
theorem rootAddChar_intCast {E : Type*} [CommRing E] {M : ℕ} [NeZero M]
    (ζ : Eˣ) (hζ : ζ ^ M = 1) (t : ℤ) :
    rootAddChar ζ hζ (t : ZMod M) = (↑(ζ ^ t) : E) := by
  change (↑(ζ ^ (t : ZMod M).val) : E) = (↑(ζ ^ t) : E)
  rw [zpow_zmod_val_eq_zpow ζ hζ t]

private lemma sum_units_char_mul_bilateralSignedTrace {E : Type*} [Field E]
    {M : ℕ} [NeZero M] (k_E : ℕ) (ζ : Eˣ) (hζ : ζ ^ M = 1)
    {χ : DirichletCharacter E M} (hχ : χ.IsPrimitive) (a : ℤ) (v : ℕ) :
    ∑ u : (ZMod M)ˣ,
        χ (u : ZMod M) *
          bilateralSignedTrace k_E ζ (a * ((u : ZMod M).val : ℤ) * (v : ℤ)) =
      (1 + (-1 : E) ^ k_E * χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
        χ⁻¹ (a : ZMod M) * χ⁻¹ (v : ZMod M) := by
  let e := rootAddChar ζ hζ
  have hterm : ∀ u : (ZMod M)ˣ,
      χ (u : ZMod M) * bilateralSignedTrace k_E ζ (a * ((u : ZMod M).val : ℤ) * (v : ℤ)) =
        χ (u : ZMod M) * e ((u : ZMod M) * ((a : ZMod M) * (v : ZMod M))) +
          (-1 : E) ^ k_E *
            (χ (u : ZMod M) * e ((u : ZMod M) * ((-(a : ZMod M)) * (v : ZMod M)))) := by
    intro u
    have hpos : e ((u : ZMod M) * ((a : ZMod M) * (v : ZMod M))) =
        (↑(ζ ^ (a * ((u : ZMod M).val : ℤ) * (v : ℤ))) : E) := by
      have hcast : ((a * ((u : ZMod M).val : ℤ) * (v : ℤ) : ℤ) : ZMod M) =
          (u : ZMod M) * ((a : ZMod M) * (v : ZMod M)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      rw [← hcast]
      exact rootAddChar_intCast ζ hζ _
    have hneg : e ((u : ZMod M) * ((-(a : ZMod M)) * (v : ZMod M))) =
        (↑(ζ ^ (-(a * ((u : ZMod M).val : ℤ) * (v : ℤ)))) : E) := by
      have hcast : ((-(a * ((u : ZMod M).val : ℤ) * (v : ℤ)) : ℤ) : ZMod M) =
          (u : ZMod M) * ((-(a : ZMod M)) * (v : ZMod M)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      rw [← hcast]
      exact rootAddChar_intCast ζ hζ _
    change χ (u : ZMod M) * ((↑(ζ ^ (a * ((u : ZMod M).val : ℤ) * (v : ℤ))) : E) +
        (-1 : E) ^ k_E * (↑(ζ ^ (-(a * ((u : ZMod M).val : ℤ) * (v : ℤ)))) : E)) = _
    rw [hpos, hneg]
    ring
  have hχ_neg : χ⁻¹ (-1 : ZMod M) = χ (-1 : ZMod M) := by
    have hsq : χ (-1 : ZMod M) * χ (-1 : ZMod M) = 1 := by
      rw [← map_mul, neg_one_mul, neg_neg, map_one]
    have hinv : χ⁻¹ (-1 : ZMod M) * χ (-1 : ZMod M) = 1 := by
      rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply isUnit_one.neg]
    have hne : χ (-1 : ZMod M) ≠ 0 := left_ne_zero_of_mul_eq_one hsq
    exact mul_right_cancel₀ hne (hinv.trans hsq.symm)
  rw [Finset.sum_congr rfl (fun u _ ↦ hterm u), Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_units_char_mul_addChar_eq_gaussSum_mulShift χ e ((a : ZMod M) * (v : ZMod M)),
    sum_units_char_mul_addChar_eq_gaussSum_mulShift χ e ((-(a : ZMod M)) * (v : ZMod M)),
    gaussSum_mulShift_of_isPrimitive e hχ _, gaussSum_mulShift_of_isPrimitive e hχ _]
  rw [show (-(a : ZMod M)) * (v : ZMod M) = (-1 : ZMod M) * ((a : ZMod M) * (v : ZMod M)) by ring,
    map_mul, map_mul, map_mul, hχ_neg]
  ring

private lemma sum_units_char_mul_bilateralTrace {E : Type*} [Field E]
    {M : ℕ} [NeZero M] (ζ : Eˣ) (hζ : ζ ^ M = 1)
    {χ : DirichletCharacter E M} (hχ : χ.IsPrimitive) (a : ℤ) (v : ℕ) :
    ∑ u : (ZMod M)ˣ,
        χ (u : ZMod M) *
          bilateralTrace ζ (a * ((u : ZMod M).val : ℤ) * (v : ℤ)) =
      (1 + χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
        χ⁻¹ (a : ZMod M) * χ⁻¹ (v : ZMod M) := by
  have h := sum_units_char_mul_bilateralSignedTrace 2 ζ hζ hχ a v
  have hbil : ∀ t : ℤ, bilateralSignedTrace 2 ζ t = bilateralTrace ζ t := fun t ↦ by
    change (↑(ζ ^ t) : E) + (-1 : E) ^ 2 * (↑(ζ ^ (-t)) : E) =
      (↑(ζ ^ t) : E) + (↑(ζ ^ (-t)) : E)
    ring
  simp only [hbil] at h
  rw [h]
  ring

/-- Partial $p$-depleted twisted weight-$k_E$ Eisenstein–newform Dirichlet convolution sum
$\sum_{m=1}^{B} a_m(f)\, m^{-j} \sum_{w \mid m,\; \gcd(m/w, Np) = 1} w^{k_E - 1} \chi^{-1}(m / w)$.
-/
@[expose] def depletedEisensteinDirichletSum {E : Type*} [Field E] {N p n k : ℕ}
    (f : HeckeNewform E N k) (χ : DirichletCharacter E (N * p ^ n)) (k_E j B : ℕ) : E :=
  ∑ m ∈ Finset.Icc 1 B,
    f.coeff m * ((m : E) ^ j)⁻¹ *
      ∑ w ∈ m.divisors.filter (fun w ↦ Nat.Coprime (m / w) (N * p)),
        (w : E) ^ (k_E - 1) * χ⁻¹ ((m / w : ℕ) : ZMod (N * p ^ n))

/-- **Genuine Rankin–Selberg Fourier–Mellin Unfolding of `smoothedEisensteinTwo`**:
for every `HeckeNewform f`, smoothing pair `S` at level $N p^n$ ($n \ge 1$), root of unity
$\zeta^{N p^n} = 1$, and primitive character $\chi \bmod N p^n$, pairing $\chi(u)$ against the
Fourier convolution of `smoothedEisensteinTwo S ζ u.val` with $f$ unfolds identically into
$-(1 + \chi(-1))\,\tau(\chi, e_\zeta)\,(c^2 - \chi^{-1}(c))(d^2 - \chi^{-1}(d))$ times the
$p$-depleted Rankin–Selberg divisor convolution `depletedEisensteinDirichletSum`. -/
theorem smoothedEisensteinTwo_fourier_unfolding {E : Type*} [Field E]
    {N p n k : ℕ} [NeZero N] [NeZero p] (hn : 1 ≤ n)
    (S : SmoothingPair N p n) (ζ : Eˣ) (hζ : ζ ^ (N * p ^ n) = 1)
    {χ : DirichletCharacter E (N * p ^ n)} (hχ : χ.IsPrimitive)
    (f : HeckeNewform E N k) (j B : ℕ) :
    (∑ u : DiamondUnits N p n,
        χ (u : ZMod (N * p ^ n)) *
          fourierConvolutionEval f j B
            (smoothedEisensteinTwo S ζ ((u : ZMod (N * p ^ n)).val : ℤ))) =
      -(1 + χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
        (((S.c : E) ^ 2 - χ⁻¹ (S.c : ZMod (N * p ^ n))) *
          ((S.d : E) ^ 2 - χ⁻¹ (S.d : ZMod (N * p ^ n)))) *
        depletedEisensteinDirichletSum f χ 2 j B := by
  let M : ℕ := N * p ^ n
  have htrace_sum : ∀ v : ℕ,
      (∑ u : DiamondUnits N p n,
          χ (u : ZMod M) * smoothedTraceTwo S ζ ((u : ZMod M).val : ℤ) v) =
        (1 + χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
          (((S.c : E) ^ 2 - χ⁻¹ (S.c : ZMod M)) * ((S.d : E) ^ 2 - χ⁻¹ (S.d : ZMod M))) *
          χ⁻¹ (v : ZMod M) := by
    intro v
    have hsplit : ∀ u : DiamondUnits N p n,
        χ (u : ZMod M) * smoothedTraceTwo S ζ ((u : ZMod M).val : ℤ) v =
          ((S.c ^ 2 * S.d ^ 2 : ℤ) : E) *
              (χ (u : ZMod M) * bilateralTrace ζ (1 * ((u : ZMod M).val : ℤ) * (v : ℤ))) -
            ((S.d ^ 2 : ℤ) : E) *
              (χ (u : ZMod M) * bilateralTrace ζ (S.c * ((u : ZMod M).val : ℤ) * (v : ℤ))) -
            ((S.c ^ 2 : ℤ) : E) *
              (χ (u : ZMod M) * bilateralTrace ζ (S.d * ((u : ZMod M).val : ℤ) * (v : ℤ))) +
            (χ (u : ZMod M) * bilateralTrace ζ ((S.c * S.d) * ((u : ZMod M).val : ℤ) * (v : ℤ))) :=
      fun u ↦ by
        change χ (u : ZMod M) *
          (((S.c ^ 2 * S.d ^ 2 : ℤ) : E) * bilateralTrace ζ (((u : ZMod M).val : ℤ) * (v : ℤ)) -
            ((S.d ^ 2 : ℤ) : E) * bilateralTrace ζ (S.c * ((u : ZMod M).val : ℤ) * (v : ℤ)) -
            ((S.c ^ 2 : ℤ) : E) * bilateralTrace ζ (S.d * ((u : ZMod M).val : ℤ) * (v : ℤ)) +
            bilateralTrace ζ (S.c * S.d * ((u : ZMod M).val : ℤ) * (v : ℤ))) = _
        rw [one_mul]
        ring
    rw [Finset.sum_congr rfl (fun u _ ↦ hsplit u), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_units_char_mul_bilateralTrace ζ hζ hχ 1 v,
      sum_units_char_mul_bilateralTrace ζ hζ hχ S.c v,
      sum_units_char_mul_bilateralTrace ζ hζ hχ S.d v,
      sum_units_char_mul_bilateralTrace ζ hζ hχ (S.c * S.d) v]
    simp only [Int.cast_one, map_one, Int.cast_mul, map_mul, Int.cast_pow]
    ring
  have hcoeff_m : ∀ m ∈ Finset.Icc 1 B,
      (∑ u : DiamondUnits N p n,
          χ (u : ZMod M) *
            PowerSeries.coeff m (smoothedEisensteinTwo S ζ ((u : ZMod M).val : ℤ))) =
        -(1 + χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
          (((S.c : E) ^ 2 - χ⁻¹ (S.c : ZMod M)) * ((S.d : E) ^ 2 - χ⁻¹ (S.d : ZMod M))) *
          ∑ w ∈ m.divisors.filter (fun w ↦ Nat.Coprime (m / w) (N * p)),
            (w : E) ^ (2 - 1) * χ⁻¹ ((m / w : ℕ) : ZMod M) := by
    intro m hm
    have hm_ne : m ≠ 0 := by
      have h1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      omega
    have hcoeff : ∀ u : DiamondUnits N p n,
        χ (u : ZMod M) *
            PowerSeries.coeff m (smoothedEisensteinTwo S ζ ((u : ZMod M).val : ℤ)) =
          -∑ w ∈ m.divisors, (w : E) *
            (χ (u : ZMod M) * smoothedTraceTwo S ζ ((u : ZMod M).val : ℤ) (m / w)) := by
      intro u
      change χ (u : ZMod M) * PowerSeries.coeff m (PowerSeries.mk fun r ↦
        if r = 0 then (S.valuationShift : E) else
          -∑ w ∈ r.divisors, (w : E) * smoothedTraceTwo S ζ ((u : ZMod M).val : ℤ) (r / w)) = _
      rw [PowerSeries.coeff_mk]
      simp only [hm_ne, ↓reduceIte]
      rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl (fun u _ ↦ hcoeff u), Finset.sum_neg_distrib, Finset.sum_comm]
    have hinner : ∀ w ∈ m.divisors,
        (∑ u : DiamondUnits N p n,
            (w : E) * (χ (u : ZMod M) * smoothedTraceTwo S ζ ((u : ZMod M).val : ℤ) (m / w))) =
          ((1 + χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
            (((S.c : E) ^ 2 - χ⁻¹ (S.c : ZMod M)) * ((S.d : E) ^ 2 - χ⁻¹ (S.d : ZMod M)))) *
            ((w : E) * χ⁻¹ ((m / w : ℕ) : ZMod M)) := by
      intro w _
      rw [← Finset.mul_sum, htrace_sum (m / w)]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hfilt :
        (∑ w ∈ m.divisors, (w : E) * χ⁻¹ ((m / w : ℕ) : ZMod M)) =
          ∑ w ∈ m.divisors.filter (fun w ↦ Nat.Coprime (m / w) (N * p)),
            (w : E) * χ⁻¹ ((m / w : ℕ) : ZMod M) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun w hw hnot ↦ ?_)
      have hncop_Np : ¬ Nat.Coprime (m / w) (N * p) :=
        fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hw, hc⟩)
      have hncop_M : ¬ Nat.Coprime (m / w) M := by
        rwa [← coprime_towerModulus_iff hn] at hncop_Np
      have hnu : ¬ IsUnit ((m / w : ℕ) : ZMod M) := by rwa [ZMod.isUnit_iff_coprime]
      rw [χ⁻¹.map_nonunit hnu, mul_zero]
    rw [hfilt]
    have hpow1 :
        (∑ w ∈ m.divisors.filter (fun w ↦ Nat.Coprime (m / w) (N * p)),
            (w : E) ^ (2 - 1) * χ⁻¹ ((m / w : ℕ) : ZMod M)) =
          ∑ w ∈ m.divisors.filter (fun w ↦ Nat.Coprime (m / w) (N * p)),
            (w : E) * χ⁻¹ ((m / w : ℕ) : ZMod M) :=
      Finset.sum_congr rfl fun w _ ↦ by simp
    rw [hpow1]
    ring
  calc
    (∑ u : DiamondUnits N p n,
        χ (u : ZMod M) *
          fourierConvolutionEval f j B
            (smoothedEisensteinTwo S ζ ((u : ZMod M).val : ℤ)))
      = ∑ u : DiamondUnits N p n, ∑ m ∈ Finset.Icc 1 B,
          (f.coeff m * ((m : E) ^ j)⁻¹) *
            (χ (u : ZMod M) *
              PowerSeries.coeff m (smoothedEisensteinTwo S ζ ((u : ZMod M).val : ℤ))) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [fourierConvolutionEval_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ = ∑ m ∈ Finset.Icc 1 B, (f.coeff m * ((m : E) ^ j)⁻¹) *
          (∑ u : DiamondUnits N p n,
            χ (u : ZMod M) *
              PowerSeries.coeff m (smoothedEisensteinTwo S ζ ((u : ZMod M).val : ℤ))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    _ = _ := by
        rw [depletedEisensteinDirichletSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hcoeff_m m hm]
        ring

/-- **Genuine Rankin–Selberg Fourier–Mellin Unfolding of Higher-Weight `smoothedEisensteinHigher`**:
for any weight $k_E \ge 2$, smoothing pair `S` at level $N p^n$ ($n \ge 1$), $\zeta^{N p^n} = 1$,
and primitive $\chi \bmod N p^n$ over a characteristic-zero field $E$, pairing $\chi(u)$ against
`smoothedEisensteinHigher S k_E ζ 0 u.val` unfolds identically into
$(1 + (-1)^{k_E}\chi(-1))\,\tau(\chi, e_\zeta)\,(c^2 - c^{2-k_E}\chi^{-1}(c))
(d^2 - d^{2-k_E}\chi^{-1}(d))$ times `depletedEisensteinDirichletSum f χ k_E j B`. -/
theorem smoothedEisensteinHigher_fourier_unfolding {E : Type*} [Field E] [CharZero E]
    {N p n k : ℕ} [NeZero N] [NeZero p] (hn : 1 ≤ n)
    (S : SmoothingPair N p n) (k_E : ℕ) (ζ : Eˣ) (hζ : ζ ^ (N * p ^ n) = 1)
    {χ : DirichletCharacter E (N * p ^ n)} (hχ : χ.IsPrimitive)
    (f : HeckeNewform E N k) (j B : ℕ) :
    (∑ u : DiamondUnits N p n,
        χ (u : ZMod (N * p ^ n)) *
          fourierConvolutionEval f j B
            (smoothedEisensteinHigher S k_E ζ 0 ((u : ZMod (N * p ^ n)).val : ℤ))) =
      (1 + (-1 : E) ^ k_E * χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
        (((S.c : E) ^ 2 - (S.c : E) ^ (2 - (k_E : ℤ)) * χ⁻¹ (S.c : ZMod (N * p ^ n))) *
          ((S.d : E) ^ 2 - (S.d : E) ^ (2 - (k_E : ℤ)) * χ⁻¹ (S.d : ZMod (N * p ^ n)))) *
        depletedEisensteinDirichletSum f χ k_E j B := by
  let M : ℕ := N * p ^ n
  have htrace_sum : ∀ (w v : ℕ),
      (∑ u : DiamondUnits N p n,
          χ (u : ZMod M) * smoothedSignedTrace S k_E ζ 0 ((u : ZMod M).val : ℤ) w v) =
        (1 + (-1 : E) ^ k_E * χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
          (((S.c : E) ^ 2 - (S.c : E) ^ (2 - (k_E : ℤ)) * χ⁻¹ (S.c : ZMod M)) *
            ((S.d : E) ^ 2 - (S.d : E) ^ (2 - (k_E : ℤ)) * χ⁻¹ (S.d : ZMod M))) *
          χ⁻¹ (v : ZMod M) := by
    intro w v
    let cF : E := (S.c : E) ^ (2 - (k_E : ℤ))
    let dF : E := (S.d : E) ^ (2 - (k_E : ℤ))
    have hcF : algebraMap ℚ E ((S.c : ℚ) ^ (2 - (k_E : ℤ))) = cF := by
      simp [cF]
    have hdF : algebraMap ℚ E ((S.d : ℚ) ^ (2 - (k_E : ℤ))) = dF := by
      simp [dF]
    have hsplit : ∀ u : DiamondUnits N p n,
        χ (u : ZMod M) * smoothedSignedTrace S k_E ζ 0 ((u : ZMod M).val : ℤ) w v =
          ((S.c : E) ^ 2 * (S.d : E) ^ 2) *
              (χ (u : ZMod M) *
                bilateralSignedTrace k_E ζ (1 * ((u : ZMod M).val : ℤ) * (v : ℤ))) -
            (cF * (S.d : E) ^ 2) *
              (χ (u : ZMod M) *
                bilateralSignedTrace k_E ζ (S.c * ((u : ZMod M).val : ℤ) * (v : ℤ))) -
            ((S.c : E) ^ 2 * dF) *
              (χ (u : ZMod M) *
                bilateralSignedTrace k_E ζ (S.d * ((u : ZMod M).val : ℤ) * (v : ℤ))) +
            (cF * dF) *
              (χ (u : ZMod M) *
                bilateralSignedTrace k_E ζ ((S.c * S.d) * ((u : ZMod M).val : ℤ) * (v : ℤ))) := by
      intro u
      change χ (u : ZMod M) *
        (algebraMap ℚ E ((S.c : ℚ) ^ 2 * (S.d : ℚ) ^ 2) *
            bilateralSignedTrace k_E ζ (0 * (w : ℤ) + ((u : ZMod M).val : ℤ) * (v : ℤ)) -
          algebraMap ℚ E ((S.c : ℚ) ^ (2 - (k_E : ℤ)) * (S.d : ℚ) ^ 2) *
            bilateralSignedTrace k_E ζ (S.c * (0 * (w : ℤ) + ((u : ZMod M).val : ℤ) * (v : ℤ))) -
          algebraMap ℚ E ((S.c : ℚ) ^ 2 * (S.d : ℚ) ^ (2 - (k_E : ℤ))) *
            bilateralSignedTrace k_E ζ (S.d * (0 * (w : ℤ) + ((u : ZMod M).val : ℤ) * (v : ℤ))) +
          algebraMap ℚ E ((S.c : ℚ) ^ (2 - (k_E : ℤ)) * (S.d : ℚ) ^ (2 - (k_E : ℤ))) *
            bilateralSignedTrace k_E ζ
              (S.c * S.d * (0 * (w : ℤ) + ((u : ZMod M).val : ℤ) * (v : ℤ)))) = _
      simp only [zero_mul, zero_add, map_mul, map_pow, map_intCast, hcF, hdF, one_mul, mul_assoc]
      ring
    rw [Finset.sum_congr rfl (fun u _ ↦ hsplit u), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum,
      sum_units_char_mul_bilateralSignedTrace k_E ζ hζ hχ 1 v,
      sum_units_char_mul_bilateralSignedTrace k_E ζ hζ hχ S.c v,
      sum_units_char_mul_bilateralSignedTrace k_E ζ hζ hχ S.d v,
      sum_units_char_mul_bilateralSignedTrace k_E ζ hζ hχ (S.c * S.d) v]
    simp only [Int.cast_one, map_one, Int.cast_mul, map_mul]
    ring
  have hcoeff_m : ∀ m ∈ Finset.Icc 1 B,
      (∑ u : DiamondUnits N p n,
          χ (u : ZMod M) *
            PowerSeries.coeff m
              (smoothedEisensteinHigher S k_E ζ 0 ((u : ZMod M).val : ℤ))) =
        (1 + (-1 : E) ^ k_E * χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
          (((S.c : E) ^ 2 - (S.c : E) ^ (2 - (k_E : ℤ)) * χ⁻¹ (S.c : ZMod M)) *
            ((S.d : E) ^ 2 - (S.d : E) ^ (2 - (k_E : ℤ)) * χ⁻¹ (S.d : ZMod M))) *
          ∑ w ∈ m.divisors.filter (fun w ↦ Nat.Coprime (m / w) (N * p)),
            (w : E) ^ (k_E - 1) * χ⁻¹ ((m / w : ℕ) : ZMod M) := by
    intro m hm
    have hm_ne : m ≠ 0 := by
      have h1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      omega
    have hcoeff : ∀ u : DiamondUnits N p n,
        χ (u : ZMod M) *
            PowerSeries.coeff m
              (smoothedEisensteinHigher S k_E ζ 0 ((u : ZMod M).val : ℤ)) =
          ∑ w ∈ m.divisors, (w : E) ^ (k_E - 1) *
            (χ (u : ZMod M) * smoothedSignedTrace S k_E ζ 0 ((u : ZMod M).val : ℤ) w (m / w)) := by
      intro u
      change χ (u : ZMod M) * PowerSeries.coeff m (PowerSeries.mk fun r ↦
        if r = 0 then
          if (NumberTheory.SiegelLogResidue.towerModulus N p n : ℤ) ∣ (0 : ℤ) then
            algebraMap ℚ E (-(bernoulli k_E / (k_E : ℚ)) *
              (((S.c : ℚ) ^ 2 - (S.c : ℚ) ^ (2 - (k_E : ℤ))) *
                ((S.d : ℚ) ^ 2 - (S.d : ℚ) ^ (2 - (k_E : ℤ)))))
          else 0
        else
          ∑ w ∈ r.divisors, (w : E) ^ (k_E - 1) *
            smoothedSignedTrace S k_E ζ 0 ((u : ZMod M).val : ℤ) w (r / w)) = _
      rw [PowerSeries.coeff_mk]
      simp only [hm_ne, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl (fun u _ ↦ hcoeff u), Finset.sum_comm]
    have hinner : ∀ w ∈ m.divisors,
        (∑ u : DiamondUnits N p n, (w : E) ^ (k_E - 1) *
            (χ (u : ZMod M) * smoothedSignedTrace S k_E ζ 0 ((u : ZMod M).val : ℤ) w (m / w))) =
          ((1 + (-1 : E) ^ k_E * χ (-1)) * gaussSum χ (rootAddChar ζ hζ) *
            (((S.c : E) ^ 2 - (S.c : E) ^ (2 - (k_E : ℤ)) * χ⁻¹ (S.c : ZMod M)) *
              ((S.d : E) ^ 2 - (S.d : E) ^ (2 - (k_E : ℤ)) * χ⁻¹ (S.d : ZMod M)))) *
            ((w : E) ^ (k_E - 1) * χ⁻¹ ((m / w : ℕ) : ZMod M)) := by
      intro w _
      rw [← Finset.mul_sum, htrace_sum w (m / w)]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun w hw hnot ↦ ?_)
    have hncop_Np : ¬ Nat.Coprime (m / w) (N * p) :=
      fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hw, hc⟩)
    have hncop_M : ¬ Nat.Coprime (m / w) M := by
      rwa [← coprime_towerModulus_iff hn] at hncop_Np
    have hnu : ¬ IsUnit ((m / w : ℕ) : ZMod M) := by rwa [ZMod.isUnit_iff_coprime]
    rw [χ⁻¹.map_nonunit hnu, mul_zero]
  calc
    (∑ u : DiamondUnits N p n,
        χ (u : ZMod M) *
          fourierConvolutionEval f j B
            (smoothedEisensteinHigher S k_E ζ 0 ((u : ZMod M).val : ℤ)))
      = ∑ u : DiamondUnits N p n, ∑ m ∈ Finset.Icc 1 B,
          (f.coeff m * ((m : E) ^ j)⁻¹) *
            (χ (u : ZMod M) *
              PowerSeries.coeff m
                (smoothedEisensteinHigher S k_E ζ 0 ((u : ZMod M).val : ℤ))) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [fourierConvolutionEval_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ = ∑ m ∈ Finset.Icc 1 B, (f.coeff m * ((m : E) ^ j)⁻¹) *
          (∑ u : DiamondUnits N p n,
            χ (u : ZMod M) *
              PowerSeries.coeff m
                (smoothedEisensteinHigher S k_E ζ 0 ((u : ZMod M).val : ℤ))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    _ = _ := by
        rw [depletedEisensteinDirichletSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hcoeff_m m hm]
        ring

/-- **Opposite-Parity Vanishing of Higher-Weight Smoothed Eisenstein Unfolding**: whenever
$(-1)^{k_E} \chi(-1) = -1$, the twisted Fourier–Mellin unfolding vanishes identically. -/
theorem smoothedEisensteinHigher_fourier_unfolding_opposite_parity {E : Type*} [Field E]
    [CharZero E] {N p n k : ℕ} [NeZero N] [NeZero p] (hn : 1 ≤ n)
    (S : SmoothingPair N p n) (k_E : ℕ) (ζ : Eˣ) (hζ : ζ ^ (N * p ^ n) = 1)
    {χ : DirichletCharacter E (N * p ^ n)} (hχ : χ.IsPrimitive)
    (hopp : (-1 : E) ^ k_E * χ (-1) = -1) (f : HeckeNewform E N k) (j B : ℕ) :
    (∑ u : DiamondUnits N p n,
        χ (u : ZMod (N * p ^ n)) *
          fourierConvolutionEval f j B
            (smoothedEisensteinHigher S k_E ζ 0 ((u : ZMod (N * p ^ n)).val : ℤ))) = 0 := by
  rw [smoothedEisensteinHigher_fourier_unfolding hn S k_E ζ hζ hχ f j B, hopp,
    add_neg_cancel, zero_mul, zero_mul, zero_mul]

end SmoothedEisensteinFourierUnfolding

/-! ### 3. Kato Critical-Twist Syntomic Unfolding Factorization and Betti/Kuga Bridge -/

section KatoCriticalSyntomicFactorization

/-- **Kato's Critical-Twist Rankin–Selberg Unfolding Factorization on $q$-Expansion Towers**:
for ANY pro-$p$ `SiegelEisensteinTower T` into `qExpansionEigenformModule` (including the
cyclotomic, Steinberg, and Bernoulli $q$-expansion towers), applying the $l_{\mathrm{geom}}$-
independent functional `fourierConvolutionHodgeFunctional` to
`towerHodgeProj (towerCrisEulerOp (katoCriticalEisensteinDiff T ...))` simultaneously factors out
the nonzero Kato smoothing factor `katoSmoothingFactor E c d j k` and the holomorphic crystalline
Euler eigenvalue $1 - a_p (\varepsilon_p p^{k - 1})^{-1} p^{j - 1}$, and matches `expDual` on
`katoCriticalSyntomicElement`. -/
theorem qExpansion_katoCritical_unfolding_factorization {E D₁ W : Type*} [Field E] [CharZero E]
    [AddCommGroup D₁] [Module E D₁] [AddCommGroup W] [Module E W]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    {M₁ : FilteredFrobeniusModule E D₁ p 2} {frobW : W →ₗ[E] W}
    {P : SyntomicCupPairing M₁ (qExpansionEigenformModule E p k hk a_p eps_p heps) frobW}
    (T : SiegelEisensteinTower M₁ (qExpansionEigenformModule E p k hk a_p eps_p heps) P N)
    {n j : ℕ} (hn : 1 ≤ n) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1)
    (c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d)
    (f : HeckeNewform E N k) (B : ℕ) :
    let M₂ := qExpansionEigenformModule E p k hk a_p eps_p heps
    let detF : E := eps_p * (p : E) ^ (k - 1)
    let ℓ := fourierConvolutionHodgeFunctional hk a_p eps_p heps n f j B
    let crit := katoCriticalEisensteinDiff T hk n j c d hcd
    let raw := rawEisensteinDiff T hk n j
    ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j crit.1)) =
        katoSmoothingFactor E c d j k *
          (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) * ℓ raw ∧
      katoSmoothingFactor E c d j k ≠ 0 ∧
      (∀ hinv : IsSyntomicInvertible M₂ j,
        ℓ (expDual M₂ hk N n j hinv (katoCriticalSyntomicElement T n hj₁ hj₂ c d hcd)) =
          katoSmoothingFactor E c d j k *
            (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) * ℓ raw) := by
  intro M₂ detF ℓ crit raw
  have hdiam := diamondInvariant_eval_katoCriticalEisenstein T hk n hj₁ hj₂ c d hcd ℓ
    (fourierConvolutionHodgeFunctional_diamond hk a_p eps_p heps n f j B)
  have hraw_euler :
      towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j raw.1) =
        (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) • raw := by
    apply Subtype.ext
    funext u
    have hmem : raw.1 u ∈ M₂.fil 1 := raw.2 u
    have hsnd : (raw.1 u).2 = 0 := (mem_twoStepFil_iff _ k (by omega) (by omega) (raw.1 u)).mp hmem
    have hpair : raw.1 u = ((raw.1 u).1, (0 : PowerSeries E)) := Prod.ext rfl hsnd
    change M₂.hodgeProj (crisEulerOp M₂ j (raw.1 u)) =
      (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) • raw.1 u
    conv_lhs => rw [hpair]
    conv_rhs => rw [hpair]
    exact qExpansionEigenformModule_hodgeProj_crisEulerOp E p k j hk a_p eps_p heps (raw.1 u).1
  have heval : ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j crit.1)) =
      katoSmoothingFactor E c d j k *
        ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j raw.1)) := hdiam.2.2.1
  have hfact : ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j crit.1)) =
      katoSmoothingFactor E c d j k * (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) * ℓ raw := by
    rw [heval, hraw_euler, map_smul, smul_eq_mul]
    ring
  refine ⟨hfact, hdiam.2.2.2.2.1, fun hinv ↦ ?_⟩
  rw [(katoCritical_expDual_beilinsonKato_tower T hk hn hj₁ hj₂ hinv c d hcd).1, hfact]

/-- **Exact Nonzero Cusp-Trace Critical-Twist Unfolding on `eigenformCuspResidueSiegelTower`**:
on the genuine $q$-expansion-source cusp-residue tower into 2D `eigenformFilteredModule`,
applying the $l_{\mathrm{geom}}$-independent `cuspTraceHodgeFunctional` yields the exact closed
product of Kato's smoothing factor, the holomorphic crystalline Euler eigenvalue, $p^{-n}$,
`S₁.valuationShift`, and the Moebius-Bernoulli unit sum $\frac{1}{6}\prod_{q \mid N p^n}(1 - q)$.
-/
theorem eigenformCuspResidue_katoCritical_unfolding_eval {E : Type*} [Field E] [CharZero E]
    {N p k : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0)
    (S₁ : SmoothingPair N p 1) {n j : ℕ} (hn : 1 ≤ n) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1)
    (c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d) :
    let M₂ := eigenformFilteredModule E p k hk a_p eps_p heps
    let detF : E := eps_p * (p : E) ^ (k - 1)
    let T := eigenformCuspResidueSiegelTower hk a_p eps_p heps S₁
    let ℓ := cuspTraceHodgeFunctional hk a_p eps_p heps n
    let crit := katoCriticalEisensteinDiff T hk n j c d hcd
    let bernSum : E :=
      algebraMap ℚ E ((1 / 6 : ℚ) * ∏ q ∈ (N * p ^ n).primeFactors, (1 - (q : ℚ)))
    ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j crit.1)) =
        katoSmoothingFactor E c d j k * (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) *
          (((p : E) ^ n)⁻¹ * (S₁.valuationShift : E) * bernSum) ∧
      (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1) ≠ 0 →
        ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j crit.1)) ≠ 0) := by
  intro M₂ detF T ℓ crit bernSum
  have hdiam := diamondInvariant_eval_katoCriticalEisenstein T hk n hj₁ hj₂ c d hcd ℓ
    (cuspTraceHodgeFunctional_diamond hk a_p eps_p heps n)
  let raw := rawEisensteinDiff T hk n j
  have hraw_euler :
      towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j raw.1) =
        (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) • raw := by
    apply Subtype.ext
    funext u
    have hmem : raw.1 u ∈ M₂.fil 1 := raw.2 u
    have hv1 : raw.1 u 1 = 0 :=
      (mem_twoStepFil_iff _ k (by omega) (by omega) (raw.1 u)).mp hmem
    funext idx
    fin_cases idx
    · change raw.1 u 0 - (p : E) ^ (j - 1) * (raw.1 u 1 + a_p * (detF⁻¹ * raw.1 u 0)) =
        (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) * raw.1 u 0
      rw [hv1]
      ring
    · change (0 : E) = (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) * raw.1 u 1
      rw [hv1, mul_zero]
  have hraw_val := eigenformCuspResidueSiegelTower_cuspTrace_sum hk a_p eps_p heps S₁ hn hj₁ hj₂
  have hℓ_raw : ℓ raw = ((p : E) ^ n)⁻¹ * (S₁.valuationShift : E) * bernSum := hraw_val.1
  have heval : ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j crit.1)) =
      katoSmoothingFactor E c d j k *
        ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j raw.1)) := hdiam.2.2.1
  have hfact : ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j crit.1)) =
      katoSmoothingFactor E c d j k * (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) *
        (((p : E) ^ n)⁻¹ * (S₁.valuationShift : E) * bernSum) := by
    rw [heval, hraw_euler, map_smul, smul_eq_mul, hℓ_raw]
    ring
  refine ⟨hfact, fun heul ↦ ?_⟩
  rw [hfact]
  have hraw_ne : ((p : E) ^ n)⁻¹ * (S₁.valuationShift : E) * bernSum ≠ 0 := by
    rw [← hraw_val.1]
    exact hraw_val.2
  exact mul_ne_zero (mul_ne_zero hdiam.2.2.2.2.1 heul) hraw_ne

/-- **Unified Rankin–Betti–Kuga–Syntomic Unfolding Compatibility**: simultaneously aligns:
(1) the $l_{\mathrm{geom}}$-independent syntomic critical-twist factorization on
`qExpansionEigenformModule`, (2) `RankinBettiPairing.rankinPetersson_fourier_unfolding`,
(3) `RankinBettiPairing.rankinPetersson_cupProduct_unfolding` on `ModularBettiSymbols`, and
(4) `SyntomicExplicitReciprocity.kugaParabolicLFunctional_boundary_and_criticalLValue` (boundary
annihilation + critical $L$-value recovery). -/
theorem rankinBetti_kuga_syntomic_unfolding_compat {E : Type*} [Field E] [CharZero E]
    {N p n k j : ℕ} [NeZero N] [NeZero p] (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) {i : Fin ((k - 2) + 1)} (hi : i.val = j - 1)
    (a_p eps_p : E) (heps : eps_p ≠ 0) (S₁ : SmoothingPair N p 1)
    (c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d)
    (f : HeckeNewform E N k) (B : ℕ)
    (e : AddChar (ZMod (N * p ^ n)) E) {χ : DirichletCharacter E (N * p ^ n)}
    (hχ : χ.IsPrimitive) (μ : ModularBettiSymbols E (N * p ^ n) j) (Ω : PlusMinusPeriods E)
    (s : PlusMinusSign) (uCard : Eˣ)
    (huCard : (uCard : E) = (Fintype.card (SchollKugaGroup (k - 2) N) : E))
    (ξ_sym : ModularSymbol E (N * p ^ n) (k - 2))
    {B_bdry : KugaCohomologySpace (k - 2) E}
    (hB : B_bdry ∈ boundaryKunnethSubmodule (k - 2) E) :
    let M : ℕ := N * p ^ n
    let hcM : c.Coprime M := coprime_tower_of_coprime_six_mul n hcd.2.2.1
    let hdM : d.Coprime M := coprime_tower_of_coprime_six_mul n hcd.2.2.2
    let T := bernoulliQExpansionSiegelTower hk a_p eps_p heps S₁
    let M₂ := qExpansionEigenformModule E p k hk a_p eps_p heps
    let detF : E := eps_p * (p : E) ^ (k - 1)
    let ℓ := fourierConvolutionHodgeFunctional hk a_p eps_p heps n f j B
    ℓ (towerHodgeProj M₂ hk N n
        (towerCrisEulerOp M₂ N n j (katoCriticalEisensteinDiff T hk n j c d hcd).1)) =
      katoSmoothingFactor E c d j k * (1 - a_p * detF⁻¹ * (p : E) ^ (j - 1)) *
        ℓ (rawEisensteinDiff T hk n j) ∧
    (∑ u : (ZMod M)ˣ, χ u * eisensteinFourierPairing f e j B u) =
      gaussSum χ e * depletedTwistedPartialL f χ j B ∧
    (∑ u : (ZMod M)ˣ, χ u * μ.smoothedCupPairing (k := k) f.nebentypus Ω e c d hcM hdM s u) =
      smoothingFactorCD f.nebentypus χ k j c d * gaussSum χ e *
        μ.algebraicCriticalRatio Ω χ s ∧
    kugaModularSymbolHodgeFunctional (N := N) (p := p) hk a_p eps_p heps n uCard huCard χ ξ_sym
        B_bdry = 0 ∧
    kugaModularSymbolHodgeFunctional (N := N) (p := p) hk a_p eps_p heps n uCard huCard χ ξ_sym
        (symmH1Basis (k - 2) E i).1 =
      criticalLValue χ k j hj₁ hj₂ ξ_sym •
        cuspTraceHodgeFunctional (N := N) (p := p) hk a_p eps_p heps n := by
  intro M hcM hdM T M₂ detF ℓ
  have hfact := (qExpansion_katoCritical_unfolding_factorization hk a_p eps_p heps T hn hj₁ hj₂
    c d hcd f B).1
  have hf_unfold := rankinPetersson_fourier_unfolding hn f e hχ j B
  have hcup := rankinPetersson_cupProduct_unfolding (k := k) f.nebentypus μ Ω e hχ c d hcM hdM s
  obtain ⟨hbdry, hcrit⟩ :=
    kugaParabolicLFunctional_boundary_and_criticalLValue N hk hj₁ hj₂ hi uCard huCard χ ξ_sym hB
  refine ⟨hfact, hf_unfold, hcup, ?_, ?_⟩
  · simp only [kugaModularSymbolHodgeFunctional, hbdry, zero_smul]
  · simp only [kugaModularSymbolHodgeFunctional, hcrit]

end KatoCriticalSyntomicFactorization

/-! ### 4. Anti-Tautology Uniqueness and Bogus-$l$ Separation Theorem -/

section AntiTautologySeparation

/-- **Anti-Tautology Uniqueness & Bogus-$l$ Separation Theorem**:
for ANY fixed weight-$k$ newform `f`, prime `p`, critical twist `1 ≤ j ≤ k - 1`, admissible
smoothing `(c, d)`, ANY fixed `SiegelEisensteinTower T`, ANY fixed $l_{\mathrm{geom}}$-independent
Hodge functional `ℓ : TowerFil M₂ N n 1 →ₗ[E] E`, and ANY fixed nonzero scalar `c_eisen ≠ 0`:
whenever `localPushforwardFactor f hk p j ≠ 0`:
1. **Uniqueness**: at most one `l : CoefficientField f` satisfies `heisen`.
2. **Explicit Bogus-$l$ Refutation**: if `l_true` satisfies `heisen`, then EVERY
   `l_bogus ≠ l_true` strictly refutes `heisen`.
3. **Diamond-Invariant Smoothing Cancellation**: if `ℓ` is diamond-invariant, then `heisen` at
   `(c, d)` holds if and only if the raw unsmoothed Eisenstein identity holds with
   `katoSmoothingFactor` canceled cleanly on both sides. -/
theorem antiTautology_unique_l_geom_of_eisenstein_unfolding
    (p : ℕ) [hp : Fact p.Prime] {N : ℕ} [NeZero N] {k : ℕ}
    (f : Newform N (k : ℤ)) (hk : 2 ≤ k) [NumberField (CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (CoefficientField f)))
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1)
    {D₁ D₂ W : Type*}
    [AddCommGroup D₁] [Module (𝔭.adicCompletion (CoefficientField f)) D₁]
    [AddCommGroup D₂] [Module (𝔭.adicCompletion (CoefficientField f)) D₂]
    [AddCommGroup W] [Module (𝔭.adicCompletion (CoefficientField f)) W]
    {M₁ : FilteredFrobeniusModule (𝔭.adicCompletion (CoefficientField f)) D₁ p 2}
    {M₂ : FilteredFrobeniusModule (𝔭.adicCompletion (CoefficientField f)) D₂ p k}
    {frobW : W →ₗ[𝔭.adicCompletion (CoefficientField f)] W}
    {P : SyntomicCupPairing M₁ M₂ frobW}
    (T : let _ : NeZero p := ⟨hp.out.ne_zero⟩; SiegelEisensteinTower M₁ M₂ P N)
    (n c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d)
    (ℓ : TowerFil M₂ N n 1 →ₗ[𝔭.adicCompletion (CoefficientField f)]
      𝔭.adicCompletion (CoefficientField f))
    {c_eisen : 𝔭.adicCompletion (CoefficientField f)} (hc_eisen : c_eisen ≠ 0)
    (hEp : localPushforwardFactor f hk p j ≠ 0) :
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    let E := 𝔭.adicCompletion (CoefficientField f)
    let ι := algebraMap (CoefficientField f) E
    let lhs := ℓ (towerHodgeProj M₂ hk N n
      (towerCrisEulerOp M₂ N n j (katoCriticalEisensteinDiff T hk n j c d hcd).1))
    (∀ l₁ l₂ : CoefficientField f,
      lhs = c_eisen * ι (smoothedRankinPeriodAlg f hk p c d j l₁) →
      lhs = c_eisen * ι (smoothedRankinPeriodAlg f hk p c d j l₂) →
      l₁ = l₂) ∧
    (∀ l_true l_bogus : CoefficientField f,
      lhs = c_eisen * ι (smoothedRankinPeriodAlg f hk p c d j l_true) →
      l_bogus ≠ l_true →
      lhs ≠ c_eisen * ι (smoothedRankinPeriodAlg f hk p c d j l_bogus)) ∧
    ((∀ (a : DiamondUnits N p n) (ξ : TowerFil M₂ N n 1),
        ℓ (diamondTowerFil M₂ N n 1 a ξ) = ℓ ξ) →
      ∀ l : CoefficientField f,
        lhs = c_eisen * ι (smoothedRankinPeriodAlg f hk p c d j l) ↔
          ℓ (towerHodgeProj M₂ hk N n
              (towerCrisEulerOp M₂ N n j (rawEisensteinDiff T hk n j).1)) =
            c_eisen * ι (localPushforwardFactorAlg f hk p j * l)) := by
  intro _ E ι lhs
  let _ : CharZero E := charZero_of_injective_algebraMap ι.injective
  have hsm_Kf : katoSmoothingFactorAlg f c d j ≠ 0 :=
    katoSmoothingFactor_ne_zero_of_charZero (CoefficientField f) hcd.1 hcd.2.1 hj₁ hj₂
  have hEp_Kf : localPushforwardFactorAlg f hk p j ≠ 0 := fun h0 ↦
    hEp (by rw [← coe_localPushforwardFactorAlg, h0]; exact map_zero (CoefficientField f).subtype)
  have huniq : ∀ l₁ l₂ : CoefficientField f,
      lhs = c_eisen * ι (smoothedRankinPeriodAlg f hk p c d j l₁) →
      lhs = c_eisen * ι (smoothedRankinPeriodAlg f hk p c d j l₂) →
      l₁ = l₂ := by
    intro l₁ l₂ h₁ h₂
    have heq_E : ι (smoothedRankinPeriodAlg f hk p c d j l₁) =
        ι (smoothedRankinPeriodAlg f hk p c d j l₂) :=
      mul_left_cancel₀ hc_eisen (h₁.symm.trans h₂)
    have heq_Kf : smoothedRankinPeriodAlg f hk p c d j l₁ =
        smoothedRankinPeriodAlg f hk p c d j l₂ := ι.injective heq_E
    change katoSmoothingFactorAlg f c d j * localPushforwardFactorAlg f hk p j * l₁ =
      katoSmoothingFactorAlg f c d j * localPushforwardFactorAlg f hk p j * l₂ at heq_Kf
    exact mul_left_cancel₀ (mul_ne_zero hsm_Kf hEp_Kf) heq_Kf
  refine ⟨huniq, fun l_true l_bogus htrue hne hbogus ↦ hne (huniq l_bogus l_true hbogus htrue),
    fun hinv l ↦ ?_⟩
  have hdiam := diamondInvariant_eval_katoCriticalEisenstein T hk n hj₁ hj₂ c d hcd ℓ hinv
  have hsm_map : ι (katoSmoothingFactorAlg f c d j) = katoSmoothingFactor E c d j k :=
    map_katoSmoothingFactor ι c d j k
  have hsm_E : katoSmoothingFactor E c d j k ≠ 0 := hdiam.2.2.2.2.1
  have hrhs : c_eisen * ι (smoothedRankinPeriodAlg f hk p c d j l) =
      katoSmoothingFactor E c d j k *
        (c_eisen * ι (localPushforwardFactorAlg f hk p j * l)) := by
    change c_eisen * ι (katoSmoothingFactorAlg f c d j *
        localPushforwardFactorAlg f hk p j * l) = _
    rw [mul_assoc, map_mul, hsm_map]
    ring
  have heval : ℓ (towerHodgeProj M₂ hk N n
        (towerCrisEulerOp M₂ N n j (katoCriticalEisensteinDiff T hk n j c d hcd).1)) =
      katoSmoothingFactor E c d j k *
        ℓ (towerHodgeProj M₂ hk N n
          (towerCrisEulerOp M₂ N n j (rawEisensteinDiff T hk n j).1)) := hdiam.2.2.1
  change ℓ (towerHodgeProj M₂ hk N n
      (towerCrisEulerOp M₂ N n j (katoCriticalEisensteinDiff T hk n j c d hcd).1)) =
    c_eisen * ι (smoothedRankinPeriodAlg f hk p c d j l) ↔ _
  rw [heval, hrhs]
  exact ⟨fun h ↦ mul_left_cancel₀ hsm_E h, fun h ↦ congrArg (katoSmoothingFactor E c d j k * ·) h⟩

end AntiTautologySeparation

end PaperLib.NumberTheory.Iwasawa.SiegelLogUnfolding
