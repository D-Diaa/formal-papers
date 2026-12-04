/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.FerreroWashingtonBound
public import PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.IwasawaMainEquality
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaTheorem
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeCongruence
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeDimension

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Fixed-Quadratic-Field Definite $\mathrm{U}(3)$ Residually Reducible Congruence Annihilation

Unconditional textbook formalization of fixed-quadratic-field definite $\mathrm{U}(3)$ residually
reducible congruence annihilation, composing `AutomorphicGmaTheorem`, `UnitaryThreeDimension`,
`UnitaryThreeCongruence`, `FerreroWashingtonBound`, and `IwasawaMainEquality` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Eisenstein Quotient Finiteness and Prime-Power Annihilator Valuation Bounds**:
   `finite_heckeQuot_of_nonzero_annihilator`, `padicValNat_annihilator_log_bound`,
   `definiteU3_eisensteinQuot_finite_and_val_bound`, and
   `definiteU3_padicModule_length_le_annihilator`.
2. **Three-Block Twisted Borel GMA Coupling with Global CSD Congruence Bounds**:
   `definiteU3_threeBlockGma_annihilation_and_cup_coboundary` and
   `definiteU3_coupled_automorphicGma_and_hecke_bound`.
3. **Ferrero--Washington $\mu = 0$, Mazur--Wiles Main Conjecture, and Double-Sided Squeeze**:
   `minusSector_ferreroWashington_mazurWiles_bernoulli_bound`,
   `minusSector_dyadic_and_odd_classGroup_linear_bounds`, and
   `definiteU3_doubleSided_iwasawa_hecke_congruence_bound`.
4. **Master Fixed-Quadratic-Field Definite $\mathrm{U}(3)$ Annihilation Theorem**:
   `fixedQuadratic_definiteU3_congruence_annihilation_theorem`.
5. **Closed `0`-Binder Ground Realization and Drop-One Sharpness Counterexamples**:
   `unitaryThreeTheorem_padicFive_ground_realization` and
   `unitaryThreeTheorem_sharpness_counterexamples`.

## References

* J. Bella\"iche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Ast\'erisque **324**, Soci\'et\'e Math\'ematique de France (2009), Ch. 1 & Ch. 9,
  ISBN 978-2-85629-264-8, MR2656025, Zbl 1192.11035.
* B. Ferrero and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number
  fields*, Ann. of Math. (2) **109** (1979), no. 2, 377--395, MR0528968.
* B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*,
  Invent. Math. **76** (1984), no. 2, 179--330, MR0742853, Zbl 0545.12005.
* A. Wiles, *The Iwasawa conjecture for totally real fields*,
  Ann. of Math. (2) **131** (1990), no. 3, 493--540, MR1053488.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*,
  Ann. of Math. Stud. **123**, Princeton Univ. Press (1990), ISBN 978-0-691-08587-6,
  MR1081540, Zbl 0724.11031.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), no. 1, 1--277, MR3148103.
* T. Berger and K. Klosin, *On deformation rings of residually reducible Galois representations
  and $R = T$ theorems*, Math. Ann. **355** (2013), no. 2, 481--518, MR3010137.
-/

public section

noncomputable section

open scoped BigOperators Pointwise Polynomial PowerSeries
open scoped PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open Complex IsLocalRing Iwasawa Iwasawa.DigitMuVanishing NumberField PadicComplex PowerSeries
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion PaperLib.Iwasawa.CyclotomicTower
open PaperLib.Iwasawa.LambdaTorsionFiniteness PaperLib.Iwasawa.PlusShaGrowth.MuBase
open PaperLib.Iwasawa.PlusShaGrowth.MuVanishing
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaGluing
open PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.CongruenceIndexSelmer
open PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaTheorem
open PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeDimension
open PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeCongruence
open PaperLib.NumberTheory.Iwasawa.AbelianTwistBound
open PaperLib.GmaCongruenceLattice

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeTheorem

/-! ### Section 1: Eisenstein Quotient Finiteness and Prime-Power Valuation Bounds -/

section EisensteinQuotientFiniteness

private lemma zsmul_eq_zero_of_intCast_mem_ideal {𝕋₀ : Type*} [CommRing 𝕋₀]
    {I : Ideal 𝕋₀} {Δ : ℤ} (hΔ : (Δ : 𝕋₀) ∈ I) (x : 𝕋₀ ⧸ I) : Δ • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ t =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rw [zsmul_eq_mul]
    exact I.mul_mem_right t hΔ

private lemma nsmul_natAbs_eq_zero_of_intCast_mem_ideal {𝕋₀ : Type*} [CommRing 𝕋₀]
    {I : Ideal 𝕋₀} {Δ : ℤ} (hΔ : (Δ : 𝕋₀) ∈ I) (x : 𝕋₀ ⧸ I) : Δ.natAbs • x = 0 := by
  have hz : Δ • x = 0 := zsmul_eq_zero_of_intCast_mem_ideal hΔ x
  rcases Int.natAbs_eq Δ with hpos | hneg
  · have hcast : ((Δ.natAbs : ℕ) : ℤ) • x = 0 := by rwa [← hpos]
    simpa [natCast_zsmul] using hcast
  · have hcast : (-((Δ.natAbs : ℕ) : ℤ)) • x = 0 := by rwa [← hneg]
    rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at hcast
    exact hcast

/-- **Eisenstein Hecke Quotient Finiteness and Cardinality Bound**: whenever a commutative ring
$\mathbb{T}_0$ has a finite $\mathbb{Z}$-basis $b : \mathrm{Fin}\, r \to \mathbb{T}_0$ and an
ideal $I_{\mathrm{Eis}} \le \mathbb{T}_0$ contains a nonzero integer $\Delta \ne 0$, the quotient
$\mathbb{T}_0 / I_{\mathrm{Eis}}$ is finite, annihilated by $\Delta$, and satisfies
$|\mathbb{T}_0 / I_{\mathrm{Eis}}| \le |\Delta|^r$ and
$\log |\mathbb{T}_0 / I_{\mathrm{Eis}}| \le r \log |\Delta|$. -/
theorem finite_heckeQuot_of_nonzero_annihilator {𝕋₀ : Type*} [CommRing 𝕋₀] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ 𝕋₀) {I_Eis : Ideal 𝕋₀} {Δ : ℤ}
    (hΔ_mem : (Δ : 𝕋₀) ∈ I_Eis) (hΔ_ne : Δ ≠ 0) :
    Finite (𝕋₀ ⧸ I_Eis) ∧
      (∀ x : 𝕋₀ ⧸ I_Eis, Δ • x = 0) ∧
      Nat.card (𝕋₀ ⧸ I_Eis) ≤ Δ.natAbs ^ r ∧
      Real.log (Nat.card (𝕋₀ ⧸ I_Eis) : ℝ) ≤ (r : ℝ) * Real.log (Δ.natAbs : ℝ) := by
  have hposN : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
  have : NeZero Δ.natAbs := ⟨hposN.ne'⟩
  let φ : (Fin r → ZMod Δ.natAbs) → 𝕋₀ ⧸ I_Eis := fun v ↦
    ∑ i : Fin r, (v i).val • Ideal.Quotient.mk I_Eis (b i)
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ t =>
      refine ⟨fun i ↦ ((b.repr t i : ℤ) : ZMod Δ.natAbs), ?_⟩
      have hrepr : ∑ i : Fin r, b.repr t i • b i = t := b.sum_repr t
      have hmk : Ideal.Quotient.mk I_Eis t =
          ∑ i : Fin r, b.repr t i • Ideal.Quotient.mk I_Eis (b i) := by
        conv_lhs => rw [← hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (Ideal.Quotient.mk I_Eis).toIntLinearMap.map_smul (b.repr t i) (b i)
      change (φ fun i ↦ ((b.repr t i : ℤ) : ZMod Δ.natAbs)) = Ideal.Quotient.mk I_Eis t
      rw [hmk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiff : ((Δ.natAbs : ℕ) : ℤ) ∣ (((((b.repr t i : ℤ) : ZMod Δ.natAbs).val : ℕ) : ℤ) -
          b.repr t i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      obtain ⟨k, hk⟩ := hdiff
      have hsub : ((((((b.repr t i : ℤ) : ZMod Δ.natAbs).val : ℕ) : ℤ) - b.repr t i)) •
          Ideal.Quotient.mk I_Eis (b i) = 0 := by
        rw [hk, mul_comm, mul_zsmul, natCast_zsmul,
          nsmul_natAbs_eq_zero_of_intCast_mem_ideal hΔ_mem, zsmul_zero]
      rw [sub_zsmul, add_neg_eq_zero, natCast_zsmul] at hsub
      exact hsub
  have hfin : Finite (𝕋₀ ⧸ I_Eis) := Finite.of_surjective φ hsurj
  have hcard_le : Nat.card (𝕋₀ ⧸ I_Eis) ≤ Δ.natAbs ^ r := by
    have h1 := Nat.card_le_card_of_surjective φ hsurj
    have h2 : Nat.card (Fin r → ZMod Δ.natAbs) = Δ.natAbs ^ r := by
      simp [Nat.card_eq_fintype_card, ZMod.card]
    rwa [h2] at h1
  have hcard_pos : 0 < Nat.card (𝕋₀ ⧸ I_Eis) := Nat.card_pos
  have hlog : Real.log (Nat.card (𝕋₀ ⧸ I_Eis) : ℝ) ≤ (r : ℝ) * Real.log (Δ.natAbs : ℝ) := by
    calc Real.log (Nat.card (𝕋₀ ⧸ I_Eis) : ℝ)
        ≤ Real.log ((Δ.natAbs ^ r : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hcard_pos) (Nat.cast_le.mpr hcard_le)
      _ = (r : ℝ) * Real.log (Δ.natAbs : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
  exact ⟨hfin, zsmul_eq_zero_of_intCast_mem_ideal hΔ_mem, hcard_le, hlog⟩

/-- **$p$-Adic Valuation Logarithmic Cap for Nonzero Integers**: for every prime $p$ and nonzero
integer $\Delta \ne 0$, $v_p(|\Delta|) \cdot \log p \le \log |\Delta|$. -/
theorem padicValNat_annihilator_log_bound (p : ℕ) [hp : Fact p.Prime] {Δ : ℤ} (hΔ : Δ ≠ 0) :
    (padicValNat p Δ.natAbs : ℝ) * Real.log (p : ℝ) ≤ Real.log (Δ.natAbs : ℝ) := by
  have hfac : Δ.natAbs.factorization p = padicValNat p Δ.natAbs :=
    (Nat.factorization_def Δ.natAbs hp.1).trans Nat.padicValNat_def.symm
  have hdvd : p ^ padicValNat p Δ.natAbs ∣ Δ.natAbs := hfac ▸ Nat.ordProj_dvd Δ.natAbs p
  have hpos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ
  have hle : p ^ padicValNat p Δ.natAbs ≤ Δ.natAbs := Nat.le_of_dvd hpos hdvd
  have hpow_pos : (0 : ℝ) < ((p ^ padicValNat p Δ.natAbs : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos hp.1.pos _)
  calc (padicValNat p Δ.natAbs : ℝ) * Real.log (p : ℝ)
      = Real.log ((p ^ padicValNat p Δ.natAbs : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
    _ ≤ Real.log (Δ.natAbs : ℝ) := Real.log_le_log hpow_pos (Nat.cast_le.mpr hle)

/-- **Fixed-Quadratic-Field Definite $\mathrm{U}(3)$ Eisenstein Quotient Finiteness and $p$-Adic
Valuation Cap**: combining `definiteU3_congruence_annihilator_log_poly_bound`,
`definiteU3_principalCongruence_dim_le_poly`, and `finite_heckeQuot_of_nonzero_annihilator` yields:
1. `Finite (𝕋₀ ⧸ I_Eis)` and $\Delta_{\mathrm{cong}} \cdot (\mathbb{T}_0 / I_{\mathrm{Eis}}) = 0$;
2. $|\mathbb{T}_0 / I_{\mathrm{Eis}}| \le |\Delta_{\mathrm{cong}}|^r$ and
   $\log |\mathbb{T}_0 / I_{\mathrm{Eis}}| \le 3 C_d^2 (\log q) q_0^{18} e^7$;
3. for every prime $p$, $v_p(|\Delta_{\mathrm{cong}}|) \log p \le 3 C_d (\log q) q_0^9 e^4$. -/
theorem definiteU3_eisensteinQuot_finite_and_val_bound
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
      ∃ α : Fin 3 → ℂ, (∀ j, ‖α j‖ = 1) ∧ μ = temperedSatakeTrace D.e D.q α) :
    let Δ := heckeCongruenceAnnihilator b Tq Eq
    let C_d : ℝ := (fixedQuadDimConst S_d κ_d D.genusMass : ℝ)
    Finite (𝕋₀ ⧸ I_Eis) ∧
      (∀ x : 𝕋₀ ⧸ I_Eis, Δ • x = 0) ∧
      Nat.card (𝕋₀ ⧸ I_Eis) ≤ Δ.natAbs ^ r ∧
      Real.log (Nat.card (𝕋₀ ⧸ I_Eis) : ℝ) ≤
        3 * C_d ^ 2 * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 18 * (D.e : ℝ) ^ 7 ∧
      (∀ (p : ℕ) [Fact p.Prime],
        (padicValNat p Δ.natAbs : ℝ) * Real.log (p : ℝ) ≤
          3 * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) := by
  intro Δ C_d
  obtain ⟨hmem, hne, _, hlogΔ, _⟩ :=
    definiteU3_congruence_annihilator_log_poly_bound D he hq Γ K₁ K' hK hidx hstab hmass hS hκ
      ρ hdimV b hrank Tq Eq hEis hu hspec
  obtain ⟨hfin, hann, hcard_le, hlog_quot⟩ := finite_heckeQuot_of_nonzero_annihilator b hmem hne
  have hdim_poly := definiteU3_principalCongruence_dim_le_poly D he Γ K₁ K' hK hidx hstab hmass
    hS hκ ρ hdimV
  have hr_le : (r : ℝ) ≤ C_d * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 3 := by
    have hrQ : (r : ℚ) ≤ fixedQuadDimConst S_d κ_d D.genusMass * (D.q₀ : ℚ) ^ 9 * (D.e : ℚ) ^ 3 :=
      (Nat.cast_le.mpr hrank).trans hdim_poly
    have hrR : ((r : ℚ) : ℝ) ≤
        ((fixedQuadDimConst S_d κ_d D.genusMass * (D.q₀ : ℚ) ^ 9 * (D.e : ℚ) ^ 3 : ℚ) : ℝ) := by
      exact_mod_cast hrQ
    simpa [C_d] using hrR
  have hlogΔ_nonneg : 0 ≤ Real.log (Δ.natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hne))
  have hlog_poly_quot : Real.log (Nat.card (𝕋₀ ⧸ I_Eis) : ℝ) ≤
      3 * C_d ^ 2 * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 18 * (D.e : ℝ) ^ 7 := by
    have hstep1 : (r : ℝ) * Real.log (Δ.natAbs : ℝ) ≤
        (C_d * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 3) *
          (3 * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) := by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hCd0 : 0 ≤ C_d * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 3 := hr0.trans hr_le
      calc (r : ℝ) * Real.log (Δ.natAbs : ℝ)
          ≤ (C_d * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 3) * Real.log (Δ.natAbs : ℝ) :=
            mul_le_mul_of_nonneg_right hr_le hlogΔ_nonneg
        _ ≤ (C_d * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 3) *
              (3 * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left hlogΔ hCd0
    have hrew : (C_d * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 3) *
        (3 * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) =
        3 * C_d ^ 2 * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 18 * (D.e : ℝ) ^ 7 := by ring
    exact hlog_quot.trans (hstep1.trans_eq hrew)
  refine ⟨hfin, hann, hcard_le, hlog_poly_quot, fun p _ ↦ ?_⟩
  exact (padicValNat_annihilator_log_bound p hne).trans hlogΔ

/-- **$\mathbb{Z}_p$-Module Length and Cardinality Cap from Integer Annihilation**:
if a $\mathbb{Z}_p$-module $Q$ is generated by $m$ elements and annihilated by a nonzero integer
$\Delta \ne 0$, then $\mathrm{len}_{\mathbb{Z}_p}(Q) \le m \cdot v_p(|\Delta|)$,
$|Q| \le p^{m \cdot v_p(|\Delta|)}$, and $\log |Q| \le m \log |\Delta|$. -/
theorem definiteU3_padicModule_length_le_annihilator (p : ℕ) [hp : Fact p.Prime]
    {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q]
    {Δ : ℤ} (hΔ : Δ ≠ 0) (hann : ∀ x : Q, (Δ : ℤ_[p]) • x = 0)
    (m : ℕ) (hgen : ∃ s : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] Q, Function.Surjective s) :
    Module.length ℤ_[p] Q ≤ ((m * padicValNat p Δ.natAbs : ℕ) : ℕ∞) ∧
      Nat.card Q ≤ p ^ (m * padicValNat p Δ.natAbs) ∧
      Real.log (Nat.card Q : ℝ) ≤ (m : ℝ) * Real.log (Δ.natAbs : ℝ) := by
  obtain ⟨s, hs⟩ := hgen
  have hp_irred : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
  set k := padicValNat p Δ.natAbs
  have hΔ_eq : ∃ u : ℤ_[p]ˣ, (Δ : ℤ_[p]) = (u : ℤ_[p]) * (p : ℤ_[p]) ^ k := by
    have hfac : Δ.natAbs.factorization p = k :=
      (Nat.factorization_def Δ.natAbs hp.1).trans Nat.padicValNat_def.symm
    have hdvd : p ^ k ∣ Δ.natAbs := hfac ▸ Nat.ordProj_dvd Δ.natAbs p
    obtain ⟨c, hc⟩ := hdvd
    have hc_not_dvd : ¬ p ∣ c := by
      intro hpc
      have hpow : p ^ (k + 1) ∣ Δ.natAbs := by
        obtain ⟨d, rfl⟩ := hpc
        exact ⟨d, by rw [hc, pow_succ]; ring⟩
      have hle : k + 1 ≤ Δ.natAbs.factorization p :=
        (hp.1.pow_dvd_iff_le_factorization (Int.natAbs_pos.mpr hΔ).ne').mp hpow
      omega
    have hc_unit : IsUnit (c : ℤ_[p]) := IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at hmem
      exact hc_not_dvd ((ZMod.natCast_eq_zero_iff c p).mp hmem)
    rcases Int.natAbs_eq Δ with hpos | hneg
    · refine ⟨hc_unit.unit, ?_⟩
      have hΔcast : (Δ : ℤ_[p]) = (Δ.natAbs : ℤ_[p]) := by
        conv_lhs => rw [hpos]
        simp
      rw [hΔcast, hc, Nat.cast_mul, Nat.cast_pow, hc_unit.unit_spec, mul_comm]
    · refine ⟨-hc_unit.unit, ?_⟩
      have hΔcast : (Δ : ℤ_[p]) = -(Δ.natAbs : ℤ_[p]) := by
        have hneg' : Δ = -(Δ.natAbs : ℤ) := by omega
        conv_lhs => rw [hneg']
        simp
      rw [hΔcast, hc, Nat.cast_mul, Nat.cast_pow, Units.val_neg, hc_unit.unit_spec]
      ring
  obtain ⟨u, hu⟩ := hΔ_eq
  have hpk_ann : ∀ x : Q, ((p : ℤ_[p]) ^ k) • x = 0 := fun x ↦ by
    have h0 := hann x
    rw [hu, mul_smul] at h0
    have h1 := congrArg (fun y ↦ ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y) h0
    simpa [smul_smul, ← Units.val_mul, Units.inv_mul] using h1
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ k}
  let ψ : (Fin m → ℤ_[p] ⧸ I) →ₗ[ℤ_[p]] Q :=
    { toFun := fun v ↦ ∑ i : Fin m,
        Submodule.liftQ I (LinearMap.toSpanSingleton ℤ_[p] Q (s (Pi.single i 1)))
          (fun a ha ↦ by
            rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
            rw [mul_comm, mul_smul, hpk_ann, smul_zero]) (v i)
      map_add' := fun v w ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Finset.smul_sum] }
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨v, rfl⟩ := hs q
    refine ⟨fun i ↦ Ideal.Quotient.mk I (v i), ?_⟩
    have hv : v = ∑ i : Fin m, v i • Pi.single (M := fun _ ↦ ℤ_[p]) i (1 : ℤ_[p]) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    change ∑ i : Fin m, _ = ∑ i : Fin m, s (v i • Pi.single i 1)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]; rfl
  have hlen_quot : Module.length ℤ_[p] (ℤ_[p] ⧸ I) = (k : ℕ∞) := dvr_length_quot_span_pow hp_irred k
  have hlen_pi : Module.length ℤ_[p] (Fin m → ℤ_[p] ⧸ I) = ((m * k : ℕ) : ℕ∞) := by
    rw [Module.length_pi, hlen_quot, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_mul]
  have hlen_le : Module.length ℤ_[p] Q ≤ ((m * k : ℕ) : ℕ∞) := by
    rw [← hlen_pi]
    exact Module.length_le_of_surjective ψ hψ_surj
  have hfin : Module.length ℤ_[p] Q ≠ ⊤ := fun htop ↦ by
    rw [htop] at hlen_le
    exact (ENat.natCast_ne_top (m * k)) (top_unique hlen_le)
  have htoNat : (Module.length ℤ_[p] Q).toNat ≤ m * k := by
    have hcast : ((Module.length ℤ_[p] Q).toNat : ℕ∞) ≤ ((m * k : ℕ) : ℕ∞) := by
      simpa [ENat.natCast_toNat hfin] using hlen_le
    exact Nat.cast_le.mp hcast
  have hres_card : Nat.card (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) = p := by
    change Nat.card (ResidueField ℤ_[p]) = p
    rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card]
  have hcard_eq : Nat.card Q = p ^ (Module.length ℤ_[p] Q).toNat := by
    rw [dvr_natCard_eq_pow_length hfin, hres_card]
  have hcard_le : Nat.card Q ≤ p ^ (m * k) := by
    rw [hcard_eq]
    exact Nat.pow_le_pow_right hp.1.pos htoNat
  have hlog : Real.log (Nat.card Q : ℝ) ≤ (m : ℝ) * Real.log (Δ.natAbs : ℝ) := by
    have hq_pos : (0 : ℝ) < (Nat.card Q : ℝ) := by
      rw [hcard_eq]; exact_mod_cast pow_pos hp.1.pos _
    calc Real.log (Nat.card Q : ℝ)
        ≤ Real.log ((p ^ (m * k) : ℕ) : ℝ) := Real.log_le_log hq_pos (Nat.cast_le.mpr hcard_le)
      _ = (m : ℝ) * ((k : ℝ) * Real.log (p : ℝ)) := by
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]; ring
      _ ≤ (m : ℝ) * Real.log (Δ.natAbs : ℝ) :=
          mul_le_mul_of_nonneg_left (padicValNat_annihilator_log_bound p hΔ) (Nat.cast_nonneg m)
  exact ⟨hlen_le, hcard_le, hlog⟩

end EisensteinQuotientFiniteness

/-! ### Section 2: Three-Block Twisted Borel GMA Coupling with Global CSD Bounds -/

section ThreeBlockGmaCoupling

/-- **Definite $\mathrm{U}(3)$ Three-Block GMA Annihilation and Minus-Sector Cocycle Descent**:
unconditionally combines `definiteU3_threeBlockGma_congruence_synthesis`,
`twistedBorelThreeBlockGma_corner_minusSector_oneCocycle_mod_pair`, and
`definiteU3_eisensteinQuot_finite_and_val_bound` over $S = \mathbb{T}_0 / I_{\mathrm{Eis}}$. -/
theorem definiteU3_threeBlockGma_annihilation_and_cup_coboundary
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
    let Δ := heckeCongruenceAnnihilator b Tq Eq
    let qmod : ΓG → M₀₂ ⧸ B.pairRange := fun g ↦ Submodule.Quotient.mk (B.cornerCochain02 g)
    Finite (𝕋₀ ⧸ I_Eis) ∧
      (∀ x : 𝕋₀ ⧸ I_Eis, Δ • x = 0) ∧
      (∀ g h : ΓG,
        minusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h =
          twistedCoboundary1 B.ratio02 (fun x ↦ -(minusSector1 τ inv2 B.cornerCochain02 x)) g h) ∧
      (IsTwistedOneCocycle B.ratio02 qmod ∧ ∀ g : ΓG, qmod (τ g) = -(qmod g)) ∧
      ((Δ : 𝕋₀) ∈ I_Eis ∧ Δ ≠ 0 ∧
        Real.log (Δ.natAbs : ℝ) ≤
          3 * (fixedQuadDimConst S_d κ_d D.genusMass : ℝ) * Real.log (D.q : ℝ) *
            (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) := by
  have hsyn := definiteU3_threeBlockGma_congruence_synthesis D he hq Γ K₁ K' hK hidx hstab hmass
    hS hκ ρ hdimV b hrank Tq Eq hEis hu hspec τ ε h2 B hhom hcsd
  have hfin := definiteU3_eisensteinQuot_finite_and_val_bound D he hq Γ K₁ K' hK hidx hstab hmass
    hS hκ ρ hdimV b hrank Tq Eq hEis hu hspec
  have hdesc := twistedBorelThreeBlockGma_corner_minusSector_oneCocycle_mod_pair τ ε B hhom hcsd
  exact ⟨hfin.1, hfin.2.1, hsyn.2.2.1, hdesc, hsyn.2.2.2⟩

/-- **Coupled Definite $\mathrm{U}(3)$ Hecke Annihilator and Global CSD Automorphic GMA Bound**:
unconditionally combines `AutomorphicGmaTheorem.global_csd_automorphicGma_rankTwo_bound` with
`definiteU3_eisensteinQuot_finite_and_val_bound`: when the rank-$2$ twisted Selmer length at each
prime $p \in S$ is bounded by $m_p \cdot v_p(|\Delta_{\mathrm{cong}}|)$, the global logarithmic
congruence index and negated Bost minimal Arakelov slope are simultaneously bounded by both the
twisted Selmer sum and the definite $\mathrm{U}(3)$ polynomial-logarithmic annihilator cap. -/
theorem definiteU3_coupled_automorphicGma_and_hecke_bound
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
    {K_b V_b : Type*} [Field K_b] [AddCommGroup V_b] [Module K_b V_b]
    [FiniteDimensional K_b V_b] [Nontrivial V_b]
    {d_src d_ref : Submodule K_b V_b → ℝ}
    [Submodule.IsArakelovDegree d_src] [Submodule.IsArakelovDegree d_ref]
    (href : 0 ≤ sourceBundleMinSlope d_ref ⊤)
    (S : Finset ℕ) (Dg : ℕ → AutomorphicGmaGluingDatum)
    (𝒪 Gg P : ℕ → Type*) [∀ p, CommRing (𝒪 p)] [∀ p, IsDomain (𝒪 p)]
    [∀ p, IsDiscreteValuationRing (𝒪 p)] [∀ p, Group (Gg p)]
    (ϖ : ∀ p, 𝒪 p) (hϖ : ∀ p ∈ S, Irreducible (ϖ p))
    (hprime : ∀ p ∈ S, (Dg p).prime = p) (hDg : ∀ p ∈ S, IsAdmissibleGluingDatum (Dg p))
    (h2 : ∀ p ∈ S, (Dg p).blockCount = 2)
    (ρg : ∀ p (hp : p ∈ S), GmaRepHom (gluedGma (𝒪 p) (ϖ p) (Dg p) (hDg p hp)) (Gg p))
    (decomp : ∀ p, P p → Subgroup (Gg p))
    (F : ∀ p (hp : p ∈ S), GluedSelmerStruct (ϖ p) (Dg p) (hDg p hp) le_rfl (ρg p hp)
      ⟨0, by have := h2 p hp; omega⟩ ⟨1, by have := h2 p hp; omega⟩ (decomp p))
    (hbc : ∀ p (hp : p ∈ S),
      IsBellaicheChenevierSelmerData (ϖ p) (Dg p) (hDg p hp) le_rfl (ρg p hp)
        (show (⟨0, by have := h2 p hp; omega⟩ : Fin (Dg p).blockCount) ≠
            ⟨1, by have := h2 p hp; omega⟩ by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
        (decomp p) (F p hp))
    (hfin : ∀ p (hp : p ∈ S),
      Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (Dg p) (hDg p hp) le_rfl (ρg p hp)
        ⟨0, by have := h2 p hp; omega⟩ ⟨1, by have := h2 p hp; omega⟩ (decomp p) (F p hp)) ≠ ⊤)
    (m_mult : ℕ → ℕ)
    (hsel_le_ann : ∀ p (hp : p ∈ S),
      (Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (Dg p) (hDg p hp) le_rfl (ρg p hp)
        ⟨0, by have := h2 p hp; omega⟩ ⟨1, by have := h2 p hp; omega⟩ (decomp p) (F p hp))).toNat ≤
        m_mult p * padicValNat p (heckeCongruenceAnnihilator b Tq Eq).natAbs)
    (hb : IsCongruenceIndexBoundedBundle d_src d_ref (logarithmicCongruenceIndex S Dg)) :
    let C_d : ℝ := (fixedQuadDimConst S_d κ_d D.genusMass : ℝ)
    let cap : ℝ :=
      (∑ p ∈ S, (m_mult p : ℝ)) *
        (3 * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4)
    logarithmicCongruenceIndex S Dg ≤ cap ∧
      -cap ≤ sourceBundleMinSlope d_src ⊤ ∧
      Finite (𝕋₀ ⧸ I_Eis) := by
  intro C_d cap
  obtain ⟨hlog, hmin⟩ := global_csd_automorphicGma_rankTwo_bound href S Dg 𝒪 Gg P ϖ hϖ hprime
    hDg h2 ρg decomp F hbc hfin hb
  obtain ⟨hfinT, _, _, _, hval_cap⟩ := definiteU3_eisensteinQuot_finite_and_val_bound D he hq Γ K₁
    K' hK hidx hstab hmass hS hκ ρ hdimV b hrank Tq Eq hEis hu hspec
  have hsum_le :
      ∑ p ∈ S.attach, ((Module.length (𝒪 p.1) (gluedTwistedSelmer (ϖ p.1) (Dg p.1)
        (hDg p.1 p.2) le_rfl (ρg p.1 p.2) ⟨0, by have := h2 p.1 p.2; omega⟩
        ⟨1, by have := h2 p.1 p.2; omega⟩ (decomp p.1) (F p.1 p.2))).toNat : ℝ) *
        Real.log (p.1 : ℝ) ≤ cap := by
    have hcap_eq : cap = ∑ p ∈ S, (m_mult p : ℝ) *
        (3 * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) := by
      simp [cap, Finset.sum_mul]
    rw [hcap_eq, ← Finset.sum_attach S]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hp_prime : Nat.Prime p.1 := hprime p.1 p.2 ▸ (hDg p.1 p.2).1
    have : Fact p.1.Prime := ⟨hp_prime⟩
    have hlogp_nonneg : 0 ≤ Real.log (p.1 : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_le)
    have h1 : ((Module.length (𝒪 p.1) (gluedTwistedSelmer (ϖ p.1) (Dg p.1)
        (hDg p.1 p.2) le_rfl (ρg p.1 p.2) ⟨0, by have := h2 p.1 p.2; omega⟩
        ⟨1, by have := h2 p.1 p.2; omega⟩ (decomp p.1) (F p.1 p.2))).toNat : ℝ) *
        Real.log (p.1 : ℝ) ≤
        ((m_mult p.1 * padicValNat p.1 (heckeCongruenceAnnihilator b Tq Eq).natAbs : ℕ) : ℝ) *
          Real.log (p.1 : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsel_le_ann p.1 p.2)) hlogp_nonneg
    have h2' : ((m_mult p.1 *
        padicValNat p.1 (heckeCongruenceAnnihilator b Tq Eq).natAbs : ℕ) : ℝ) *
        Real.log (p.1 : ℝ) ≤
        (m_mult p.1 : ℝ) * (3 * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) := by
      rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hval_cap p.1) (Nat.cast_nonneg _)
    exact h1.trans h2'
  exact ⟨hlog.trans hsum_le, (neg_le_neg hsum_le).trans hmin, hfinT⟩

end ThreeBlockGmaCoupling

/-! ### Section 3: Ferrero--Washington $\mu = 0$ and Mazur--Wiles Minus-Sector Iwasawa Bounds -/

section IwasawaMinusSectorBounds

/-- **Odd-Prime Ferrero--Washington $\mu = 0$ and Mazur--Wiles Odd-Weight Bernoulli Bound**:
composes `cyclotomicTower_mainConjecture_equality` and
`bernoulli_twist_padicValRat_eq_iwasawaLength` over $\mathbb{Z}_p\llbracket X \rrbracket$
($p \ne 2$), establishing simultaneously:
1. $\mathrm{char}_\Lambda(M) = (G)$, $\mu_{\mathbb{Z}_p}(M) = 0$,
   $\lambda_{\mathbb{Z}_p}(M) = \lambda(G)$;
2. linear tower growth $v_p(|A_n|) \le \lambda(G) \cdot n + B$ and uniform mod-$p$ rank bound;
3. exact odd-weight $1 + 2e$ twisted coinvariant length and logarithmic cardinality equal to
   $v_p(-B_{1+2e,\chi}/(1+2e))$ and $v_p(-B_{1+2e,\chi}/(1+2e)) \log p$. -/
theorem minusSector_ferreroWashington_mazurWiles_bernoulli_bound
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (u : principalUnits ℤ_[p])
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ_[p] N) {e : ℕ} (he : 1 ≤ e)
    {M M_amb : Type*} [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M]
    [AddCommGroup M_amb] [Module ℤ_[p]⟦X⟧ M_amb]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module ℤ_[p] (A n)]
    (D : CyclotomicTowerControlBundle p ℤ_[p] M M_amb A) {C_ctrl : ℕ}
    (hamb : HasFiniteKernelAmbientMap D)
    (hμ_amb : TauCeti.Iwasawa.muInvariant ℤ_[p] M_amb = 0)
    (hctrl : HasUniformLayerControl D C_ctrl)
    {G : ℤ_[p]⟦X⟧} (hG_ne : G ≠ 0)
    (hdiv : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M ≤ Ideal.span {G})
    (hfinG : ∀ n, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {G})))
    {C : ℤ} {N₀ : ℕ}
    (hacnf : ∀ n ≥ N₀,
      |(padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) : ℤ) -
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {G}))) : ℤ)| ≤ C)
    (hinterp : InterpolatesKubotaLeopoldtOddWeight p (padicIntToComplexHom p) u χ e G)
    {χp L_alg : ℤ_[p]} {L_rat : ℚ} (hχp : padicIntToComplexHom p χp = χ (p : ZMod N))
    (hL_rat : L_rat ≠ 0) (hL_coe : (L_alg : ℚ_[p]) = (L_rat : ℚ_[p]))
    (hL_eq : (L_rat : ℂ_[p]) =
      -((1 + 2 * e : ℕ) : ℂ_[p])⁻¹ * χ.generalizedBernoulli (1 + 2 * e)) :
    let θ : ℤ_[p]⟦X⟧ :=
      twistSeries (((u ^ (-(1 + 2 * e : ℤ)) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {G} ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = G.lambdaInvariant ∧
      (∃ B : ℕ, ∀ n : ℕ, padicValNat p (Nat.card (A n)) ≤
        Iwasawa.residueDegree p ℤ_[p] * Iwasawa.ramificationIndex p ℤ_[p] *
          G.lambdaInvariant * n + B) ∧
      (∀ n : ℕ, Nat.card (QuotSMulTop D.uniformizer (A n)) ≤
        C_ctrl * Nat.card (ResidueField ℤ_[p]) ^ modUniformizerRank ℤ_[p] M) ∧
      ((Module.length ℤ_[p] (QuotSMulTop θ M)).toNat : ℤ) = padicValRat p L_rat ∧
      Nat.card (QuotSMulTop θ M) = p ^ (padicValRat p L_rat).toNat ∧
      Real.log (Nat.card (QuotSMulTop θ M) : ℝ) =
        ((padicValRat p L_rat).toNat : ℝ) * Real.log (p : ℝ) := by
  intro θ
  have hmc := cyclotomicTower_mainConjecture_equality D hamb hμ_amb hctrl hG_ne hdiv hfinG hacnf
  have hMtors : Module.IsTorsion ℤ_[p]⟦X⟧ M :=
    (mu_eq_zero_minusSector_of_ambient_mu_zero D hamb hμ_amb).1
  have hbern := bernoulli_twist_padicValRat_eq_iwasawaLength hp2 u χ he hMtors hmc.1 hinterp
    hχp hL_rat hL_coe hL_eq
  refine ⟨hmc.1, hmc.2.1, hmc.2.2.1, hmc.2.2.2.1, hmc.2.2.2.2, hbern.1, hbern.2, ?_⟩
  rw [hbern.2, Nat.cast_pow, Real.log_pow]

/-- **All-Prime Minus-Sector Cyclotomic Class-Group Linear Growth Bounds**:
packages the dyadic ($p = 2$, composite conductors $4 d_i$, $d_i$ odd) and odd-prime ($p \ne 2$)
Ferrero--Washington minus-sector tower bounds together with the subexponential $p$-torsion
cyclotomic class-number growth theorem. -/
theorem minusSector_dyadic_and_odd_classGroup_linear_bounds
    {ι : Type*} [Finite ι] (d : ι → ℕ) (hd : ∀ i, Odd (d i))
    (χ₂ : ∀ i, MulChar (ZMod (4 * d i)) ℤ_[2]) (hχ₂_odd : ∀ i, χ₂ i (-1) = -1)
    (hχ₂_d : ∀ i, dyadicCharOddPart (d i) (hd i) (χ₂ i) ≠ 1)
    {M₂ : Type*} [AddCommGroup M₂] [Module ℤ_[2] M₂] [Module ℤ_[2]⟦X⟧ M₂]
    [IsScalarTower ℤ_[2] ℤ_[2]⟦X⟧ M₂]
    {A₂ : ℕ → Type*} [∀ n, AddCommGroup (A₂ n)] [∀ n, Module ℤ_[2] (A₂ n)]
    (D₂ : CyclotomicTowerControlBundle 2 ℤ_[2] M₂
      (∀ i : ι, ℤ_[2]⟦X⟧ ⧸
        Ideal.span {(dyadicUnregStickelbergerSeries ℤ_[2] (prime_mem_maximalIdeal_padicInt 2)
          (d i) (hd i) (χ₂ i) (hχ₂_odd i) (hχ₂_d i))}) A₂)
    {C₂ : ℕ} (hϖ₂ : D₂.uniformizer = 2) (hfgM₂ : Module.Finite ℤ_[2]⟦X⟧ M₂)
    [Finite (LinearMap.ker D₂.ambientMap)] (hctrl₂ : HasUniformLayerControl D₂ C₂)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {N_odd : Type*} [AddCommGroup N_odd] [Module ℤ_[p] N_odd] [Module ℤ_[p]⟦X⟧ N_odd]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ N_odd] [Module.Finite ℤ_[p]⟦X⟧ N_odd]
    {τ : N_odd →ₗ[ℤ_[p]⟦X⟧] N_odd} (hτ : τ.comp τ = LinearMap.id)
    (hNtors : Module.IsTorsion ℤ_[p]⟦X⟧ N_odd)
    (hNμ : TauCeti.Iwasawa.muInvariant ℤ_[p] N_odd = 0)
    {A_p : ℕ → Type*} [∀ n, AddCommGroup (A_p n)] [∀ n, Module ℤ_[p] (A_p n)]
    (ctrl_p : ∀ n : ℕ,
      QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (minusSectorSubmodule τ) →ₗ[ℤ_[p]] A_p n)
    {C_p : ℕ}
    (hfin_om : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
      (minusSectorSubmodule τ)))
    (hcoker : ∀ n : ℕ, Finite (A_p n ⧸ LinearMap.range (ctrl_p n)) ∧
      Nat.card (A_p n ⧸ LinearMap.range (ctrl_p n)) ≤ C_p) :
    (TauCeti.Iwasawa.muInvariant ℤ_[2] M₂ = 0 ∧
      ∃ B₂ : ℕ, ∀ n : ℕ,
        padicValNat 2 (Nat.card (A₂ n)) ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[2] M₂ * n + B₂) ∧
    (TauCeti.Iwasawa.muInvariant ℤ_[p] (minusSectorSubmodule τ) = 0 ∧
      ∃ B_p : ℕ, ∀ n : ℕ,
        padicValNat p (Nat.card (A_p n)) ≤
          TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (minusSectorSubmodule τ) * n + B_p) := by
  have h2 := cyclotomicTwoTower_minusSector_layer_bound d hd χ₂ hχ₂_odd hχ₂_d D₂ hϖ₂ hfgM₂ hctrl₂
  have hp := cyclotomicOddTower_minusSector_layer_bound hp2 hτ hNtors hNμ ctrl_p hfin_om hcoker
  exact ⟨⟨h2.1, h2.2.2.2.1⟩, ⟨hp.2.1, hp.2.2.2.2.1⟩⟩

/-- **Double-Sided Definite $\mathrm{U}(3)$ Hecke and Mazur--Wiles Iwasawa Congruence Squeeze**:
if a $p$-primary congruence module $Q$ over $\mathbb{Z}_p$ ($p \ne 2$) both embeds into the
odd-weight twisted minus-sector Iwasawa coinvariant module $M / \theta_e M$ and is generated by $m$
elements and annihilated by $\Delta_{\mathrm{cong}} = \mathrm{heckeCongruenceAnnihilator}(b, T_q,
E_q)$, then unconditionally:
1. $|Q| \le p^{v_p(-B_{1+2e,\chi}/(1+2e)).\mathrm{toNat}}$ and
   $|Q| \le p^{m \cdot v_p(|\Delta_{\mathrm{cong}}|)}$;
2. $\log |Q| \le \min\bigl(v_p(-B_{1+2e,\chi}/(1+2e)).\mathrm{toNat} \cdot \log p,\;
   3 m C_d (\log q) q_0^9 e^4\bigr)$;
3. **Regularity Annihilation**: whenever $v_p(-B_{1+2e,\chi}/(1+2e)) \le 0$, $Q$ is trivial
   ($\mathrm{Subsingleton}(Q)$ and $|Q| = 1$). -/
theorem definiteU3_doubleSided_iwasawa_hecke_congruence_bound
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
    (Tq : 𝕋₀) (Eq : ℤ)
    (hu : ∃ u : Fin 3 → ℂ, (∀ j, ‖u j‖ = 1) ∧ (Eq : ℂ) = twistedBorelEisensteinTrace D.e D.q u)
    (hspec : ∀ μ : ℂ, ((heckeEndMatrix b Tq).charpoly.map (Int.castRingHom ℂ)).IsRoot μ →
      ∃ α : Fin 3 → ℂ, (∀ j, ‖α j‖ = 1) ∧ μ = temperedSatakeTrace D.e D.q α)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (u : principalUnits ℤ_[p])
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ_[p] N)
    {M M_amb : Type*} [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M]
    [AddCommGroup M_amb] [Module ℤ_[p]⟦X⟧ M_amb]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module ℤ_[p] (A n)]
    (D_iw : CyclotomicTowerControlBundle p ℤ_[p] M M_amb A) {C_ctrl : ℕ}
    (hamb : HasFiniteKernelAmbientMap D_iw)
    (hμ_amb : TauCeti.Iwasawa.muInvariant ℤ_[p] M_amb = 0)
    (hctrl : HasUniformLayerControl D_iw C_ctrl)
    {G_iw : ℤ_[p]⟦X⟧} (hG_ne : G_iw ≠ 0)
    (hdiv : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M ≤ Ideal.span {G_iw})
    (hfinG : ∀ n, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {G_iw})))
    {C_iw : ℤ} {N₀ : ℕ}
    (hacnf : ∀ n ≥ N₀,
      |(padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) : ℤ) -
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {G_iw}))) : ℤ)| ≤ C_iw)
    (hinterp : InterpolatesKubotaLeopoldtOddWeight p (padicIntToComplexHom p) u χ D.e G_iw)
    {χp L_alg : ℤ_[p]} {L_rat : ℚ} (hχp : padicIntToComplexHom p χp = χ (p : ZMod N))
    (hL_rat : L_rat ≠ 0) (hL_coe : (L_alg : ℚ_[p]) = (L_rat : ℚ_[p]))
    (hL_eq : (L_rat : ℂ_[p]) =
      -((1 + 2 * D.e : ℕ) : ℂ_[p])⁻¹ * χ.generalizedBernoulli (1 + 2 * D.e))
    {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q]
    (ι_Q : Q →ₗ[ℤ_[p]] QuotSMulTop
      (twistSeries (((u ^ (-(1 + 2 * D.e : ℤ)) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) M)
    (hι_inj : Function.Injective ι_Q)
    (hann_Q : ∀ x : Q, (heckeCongruenceAnnihilator b Tq Eq : ℤ_[p]) • x = 0)
    (m : ℕ) (hgen_Q : ∃ s : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] Q, Function.Surjective s) :
    let Δ := heckeCongruenceAnnihilator b Tq Eq
    let C_d : ℝ := (fixedQuadDimConst S_d κ_d D.genusMass : ℝ)
    Nat.card Q ≤ p ^ (padicValRat p L_rat).toNat ∧
      Nat.card Q ≤ p ^ (m * padicValNat p Δ.natAbs) ∧
      Real.log (Nat.card Q : ℝ) ≤
        min (((padicValRat p L_rat).toNat : ℝ) * Real.log (p : ℝ))
          (3 * (m : ℝ) * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) ∧
      (padicValRat p L_rat ≤ 0 → Subsingleton Q ∧ Nat.card Q = 1) := by
  intro Δ C_d
  have hiw := minusSector_ferreroWashington_mazurWiles_bernoulli_bound hp2 u χ he D_iw hamb
    hμ_amb hctrl hG_ne hdiv hfinG hacnf hinterp hχp hL_rat hL_coe hL_eq
  obtain ⟨_, hΔ_ne, _, hlogΔ, _⟩ := definiteU3_congruence_annihilator_log_poly_bound D he hq Γ K₁ K'
    hK hidx hstab hmass hS hκ ρ hdimV b hrank Tq Eq (I_Eis := ⊤) Submodule.mem_top hu hspec
  obtain ⟨_, hcard_ann, hlog_ann⟩ :=
    definiteU3_padicModule_length_le_annihilator p hΔ_ne hann_Q m hgen_Q
  let θ : ℤ_[p]⟦X⟧ :=
    twistSeries (((u ^ (-(1 + 2 * D.e : ℤ)) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
  have hfin_iw : Finite (QuotSMulTop θ M) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hiw.2.2.2.2.2.2.1]
    exact pow_ne_zero _ hp.1.ne_zero
  have hfin_Q : Finite Q := Finite.of_injective ι_Q hι_inj
  have hcard_iw : Nat.card Q ≤ p ^ (padicValRat p L_rat).toNat := by
    have h1 := Nat.card_le_card_of_injective ι_Q hι_inj
    rwa [hiw.2.2.2.2.2.2.1] at h1
  have hq_pos : (0 : ℝ) < (Nat.card Q : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hlog_iw : Real.log (Nat.card Q : ℝ) ≤
      ((padicValRat p L_rat).toNat : ℝ) * Real.log (p : ℝ) := by
    calc Real.log (Nat.card Q : ℝ)
        ≤ Real.log ((p ^ (padicValRat p L_rat).toNat : ℕ) : ℝ) :=
          Real.log_le_log hq_pos (Nat.cast_le.mpr hcard_iw)
      _ = ((padicValRat p L_rat).toNat : ℝ) * Real.log (p : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
  have hlog_hecke : Real.log (Nat.card Q : ℝ) ≤
      3 * (m : ℝ) * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hlogΔ (Nat.cast_nonneg m)
    exact hlog_ann.trans (by linarith)
  refine ⟨hcard_iw, hcard_ann, le_min hlog_iw hlog_hecke, fun hreg ↦ ?_⟩
  have hto0 : (padicValRat p L_rat).toNat = 0 := Int.toNat_eq_zero.mpr hreg
  have hle1 : Nat.card Q ≤ 1 := by simpa [hto0] using hcard_iw
  have heq1 : Nat.card Q = 1 := le_antisymm hle1 Nat.card_pos
  exact ⟨Finite.card_le_one_iff_subsingleton.mp hle1, heq1⟩

end IwasawaMinusSectorBounds

/-! ### Section 4: Master Fixed-Quadratic-Field Definite $\mathrm{U}(3)$ Annihilation Theorem -/

section MasterTheorem

/-- **Fixed-Quadratic-Field Definite $\mathrm{U}(3)$ Residually Reducible Congruence Annihilation
Theorem**: unconditionally combines:
1. the fixed-quadratic-field polynomial dimension bound $\dim_{\mathbb{k}} M(\Gamma, K'; V) \le
   C_d q_0^9 e^3$ (`UnitaryThreeDimension`);
2. integral Hecke quotient finiteness, $\Delta_{\mathrm{cong}}$-annihilation, and three-block
   twisted Borel GMA minus-sector cup-product coboundary (`UnitaryThreeCongruence` + Section 1--2);
3. global CSD automorphic GMA congruence-index and Bost minimal Arakelov slope bounds
   (`AutomorphicGmaTheorem`);
4. Ferrero--Washington $\mu = 0$, Mazur--Wiles $\mathrm{char}_\Lambda(M) = (G)$, odd-weight
   $1 + 2e$ Bernoulli length equality, and the double-sided squeeze + regularity annihilation on
   any $p$-primary congruence module $Q$ (`FerreroWashingtonBound` + `IwasawaMainEquality`). -/
theorem fixedQuadratic_definiteU3_congruence_annihilation_theorem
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
    -- Three-block CSD Borel GMA over 𝕋₀ / I_Eis
    {ΓG M₀₁ M₁₂ M₀₂ : Type*} [Group ΓG] [AddCommGroup M₀₁] [Module (𝕋₀ ⧸ I_Eis) M₀₁]
    [AddCommGroup M₁₂] [Module (𝕋₀ ⧸ I_Eis) M₁₂] [AddCommGroup M₀₂] [Module (𝕋₀ ⧸ I_Eis) M₀₂]
    (τ : ΓG ≃* ΓG) (ε : (𝕋₀ ⧸ I_Eis)ˣ) {inv2 : 𝕋₀ ⧸ I_Eis} (h2 : (2 : 𝕋₀ ⧸ I_Eis) * inv2 = 1)
    (B : TwistedBorelThreeBlockGma (𝕋₀ ⧸ I_Eis) ΓG M₀₁ M₁₂ M₀₂)
    (hhom : IsTwistedBorelThreeBlockHom B) (hcsd : IsConjugateSelfDualThreeBlock τ ε B)
    -- Global rank-2 CSD GMA & metrized source bundle (Mod 1)
    {K_b V_b : Type*} [Field K_b] [AddCommGroup V_b] [Module K_b V_b]
    [FiniteDimensional K_b V_b] [Nontrivial V_b]
    {d_src d_ref : Submodule K_b V_b → ℝ}
    [Submodule.IsArakelovDegree d_src] [Submodule.IsArakelovDegree d_ref]
    (href : 0 ≤ sourceBundleMinSlope d_ref ⊤)
    (S : Finset ℕ) (Dg : ℕ → AutomorphicGmaGluingDatum)
    (𝒪 Gg P : ℕ → Type*) [∀ p, CommRing (𝒪 p)] [∀ p, IsDomain (𝒪 p)]
    [∀ p, IsDiscreteValuationRing (𝒪 p)] [∀ p, Group (Gg p)]
    (ϖ : ∀ p, 𝒪 p) (hϖ : ∀ p ∈ S, Irreducible (ϖ p))
    (hprime : ∀ p ∈ S, (Dg p).prime = p) (hDg : ∀ p ∈ S, IsAdmissibleGluingDatum (Dg p))
    (h2g : ∀ p ∈ S, (Dg p).blockCount = 2)
    (ρg : ∀ p (hp : p ∈ S), GmaRepHom (gluedGma (𝒪 p) (ϖ p) (Dg p) (hDg p hp)) (Gg p))
    (decomp : ∀ p, P p → Subgroup (Gg p))
    (F : ∀ p (hp : p ∈ S), GluedSelmerStruct (ϖ p) (Dg p) (hDg p hp) le_rfl (ρg p hp)
      ⟨0, by have := h2g p hp; omega⟩ ⟨1, by have := h2g p hp; omega⟩ (decomp p))
    (hbc : ∀ p (hp : p ∈ S),
      IsBellaicheChenevierSelmerData (ϖ p) (Dg p) (hDg p hp) le_rfl (ρg p hp)
        (show (⟨0, by have := h2g p hp; omega⟩ : Fin (Dg p).blockCount) ≠
            ⟨1, by have := h2g p hp; omega⟩ by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
        (decomp p) (F p hp))
    (hfin : ∀ p (hp : p ∈ S),
      Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (Dg p) (hDg p hp) le_rfl (ρg p hp)
        ⟨0, by have := h2g p hp; omega⟩ ⟨1, by have := h2g p hp; omega⟩ (decomp p) (F p hp)) ≠ ⊤)
    (m_mult : ℕ → ℕ)
    (hsel_le_ann : ∀ p (hp : p ∈ S),
      (Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (Dg p) (hDg p hp) le_rfl (ρg p hp)
        ⟨0, by have := h2g p hp; omega⟩ ⟨1, by have := h2g p hp; omega⟩
        (decomp p) (F p hp))).toNat ≤
        m_mult p * padicValNat p (heckeCongruenceAnnihilator b Tq Eq).natAbs)
    (hb : IsCongruenceIndexBoundedBundle d_src d_ref (logarithmicCongruenceIndex S Dg))
    -- Ferrero-Washington & Mazur-Wiles minus-sector Iwasawa tower at odd prime p
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (u : principalUnits ℤ_[p])
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ_[p] N)
    {M M_amb : Type*} [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M]
    [AddCommGroup M_amb] [Module ℤ_[p]⟦X⟧ M_amb]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module ℤ_[p] (A n)]
    (D_iw : CyclotomicTowerControlBundle p ℤ_[p] M M_amb A) {C_ctrl : ℕ}
    (hamb : HasFiniteKernelAmbientMap D_iw)
    (hμ_amb : TauCeti.Iwasawa.muInvariant ℤ_[p] M_amb = 0)
    (hctrl : HasUniformLayerControl D_iw C_ctrl)
    {G_iw : ℤ_[p]⟦X⟧} (hG_ne : G_iw ≠ 0)
    (hdiv : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M ≤ Ideal.span {G_iw})
    (hfinG : ∀ n, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {G_iw})))
    {C_iw : ℤ} {N₀ : ℕ}
    (hacnf : ∀ n ≥ N₀,
      |(padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) : ℤ) -
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {G_iw}))) : ℤ)| ≤ C_iw)
    (hinterp : InterpolatesKubotaLeopoldtOddWeight p (padicIntToComplexHom p) u χ D.e G_iw)
    {χp L_alg : ℤ_[p]} {L_rat : ℚ} (hχp : padicIntToComplexHom p χp = χ (p : ZMod N))
    (hL_rat : L_rat ≠ 0) (hL_coe : (L_alg : ℚ_[p]) = (L_rat : ℚ_[p]))
    (hL_eq : (L_rat : ℂ_[p]) =
      -((1 + 2 * D.e : ℕ) : ℂ_[p])⁻¹ * χ.generalizedBernoulli (1 + 2 * D.e))
    {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q]
    (ι_Q : Q →ₗ[ℤ_[p]] QuotSMulTop
      (twistSeries (((u ^ (-(1 + 2 * D.e : ℤ)) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) M)
    (hι_inj : Function.Injective ι_Q)
    (hann_Q : ∀ x : Q, (heckeCongruenceAnnihilator b Tq Eq : ℤ_[p]) • x = 0)
    (m : ℕ) (hgen_Q : ∃ s : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] Q, Function.Surjective s) :
    let Δ := heckeCongruenceAnnihilator b Tq Eq
    let C_d : ℝ := (fixedQuadDimConst S_d κ_d D.genusMass : ℝ)
    let cap : ℝ :=
      (∑ p_i ∈ S, (m_mult p_i : ℝ)) *
        (3 * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4)
    ((Module.finrank 𝕜 (algModFormSubmodule Γ K' ρ) : ℚ) ≤
        fixedQuadDimConst S_d κ_d D.genusMass * (D.q₀ : ℚ) ^ 9 * (D.e : ℚ) ^ 3) ∧
      (Finite (𝕋₀ ⧸ I_Eis) ∧ (Δ : 𝕋₀) ∈ I_Eis ∧ Δ ≠ 0 ∧
        (∀ x : 𝕋₀ ⧸ I_Eis, Δ • x = 0) ∧
        Real.log (Δ.natAbs : ℝ) ≤
          3 * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) ∧
      (∀ g h : ΓG,
        minusSector2 τ inv2 (twistedCupProduct B.ratio12 B.pair B.cocycle01 B.cocycle12) g h =
          twistedCoboundary1 B.ratio02 (fun x ↦ -(minusSector1 τ inv2 B.cornerCochain02 x)) g h) ∧
      (logarithmicCongruenceIndex S Dg ≤ cap ∧ -cap ≤ sourceBundleMinSlope d_src ⊤) ∧
      (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {G_iw} ∧
        TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧
        Real.log (Nat.card Q : ℝ) ≤
          min (((padicValRat p L_rat).toNat : ℝ) * Real.log (p : ℝ))
            (3 * (m : ℝ) * C_d * Real.log (D.q : ℝ) * (D.q₀ : ℝ) ^ 9 * (D.e : ℝ) ^ 4) ∧
        (padicValRat p L_rat ≤ 0 → Subsingleton Q ∧ Nat.card Q = 1)) := by
  have hdim := definiteU3_principalCongruence_dim_le_poly D he Γ K₁ K' hK hidx hstab hmass hS hκ
    ρ hdimV
  have h3 := definiteU3_threeBlockGma_annihilation_and_cup_coboundary D he hq Γ K₁ K' hK hidx
    hstab hmass hS hκ ρ hdimV b hrank Tq Eq hEis hu hspec τ ε h2 B hhom hcsd
  have hgma := definiteU3_coupled_automorphicGma_and_hecke_bound D he hq Γ K₁ K' hK hidx hstab
    hmass hS hκ ρ hdimV b hrank Tq Eq hEis hu hspec href S Dg 𝒪 Gg P ϖ hϖ hprime hDg h2g ρg
    decomp F hbc hfin m_mult hsel_le_ann hb
  have hiw := minusSector_ferreroWashington_mazurWiles_bernoulli_bound hp2 u χ he D_iw hamb
    hμ_amb hctrl hG_ne hdiv hfinG hacnf hinterp hχp hL_rat hL_coe hL_eq
  have hsq := definiteU3_doubleSided_iwasawa_hecke_congruence_bound D he hq Γ K₁ K' hK hidx hstab
    hmass hS hκ ρ hdimV b hrank Tq Eq hu hspec hp2 u χ D_iw hamb hμ_amb hctrl hG_ne hdiv
    hfinG hacnf hinterp hχp hL_rat hL_coe hL_eq ι_Q hι_inj hann_Q m hgen_Q
  exact ⟨hdim, ⟨h3.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.1, h3.2.2.2.2.2.2⟩,
    h3.2.2.1, ⟨hgma.1, hgma.2.1⟩, ⟨hiw.1, hiw.2.1, hsq.2.2.1, hsq.2.2.2⟩⟩

end MasterTheorem

/-! ### Section 5: Closed `0`-Binder Ground Realization and Drop-One Sharpness Counterexamples -/

section GroundRealizationsAndSharpness


/-- **Drop-One Sharpness Counterexamples** proving six hypotheses are genuinely load-bearing:
1. Dropping $q \ge 7$ to $q = 5$ breaks the strict trace separation $> 4$.
2. Dropping temperedness (abelian CAP eigenvalue $T_q = 57 = E_q$) forces
   $\Delta_{\mathrm{cong}} = 0$.
3. Dropping $2 \in S^\times$ ($\mathbb{Z}/2\mathbb{Z}$) breaks $\pm$-sector splitting.
4. Dropping $\mu = 0$ on $\mathbb{Z}_5\llbracket X \rrbracket / (5)$ yields vertical exponential
   growth $v_5(|V / \omega_{5,n} V|) = 5^n$ violating any linear bound $\lambda n + B$.
5. Dropping $e \ge 1$ to $e = 0$ produces a trivial Euler-factor zero at $p = 5, \chi_4$.
6. Dropping `IsPseudoNullFree` raises the $\theta_5$-coinvariant length from $1$ to
   $2 \ne v_5(-B_{5,\chi_4}/5)$. -/
theorem unitaryThreeTheorem_sharpness_counterexamples :
    (¬ ((4 : ℝ) <
      ‖twistedBorelEisensteinTrace 1 5 ![1, -1, -1] - temperedSatakeTrace 1 5 ![1, 1, 1]‖)) ∧
    (heckeCongruenceAnnihilator (Pi.basisFun ℤ (Fin 1)) (![57] : Fin 1 → ℤ) 57 = 0) ∧
    (¬ ∃ inv2 : ZMod 2, (2 : ZMod 2) * inv2 = 1) ∧
    (have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩;
      let V := ℤ_[5]⟦X⟧ ⧸ Ideal.span {(5 : ℤ_[5]⟦X⟧)};
      TauCeti.Iwasawa.muInvariant ℤ_[5] V = 1 ∧
      ∀ n : ℕ, padicValNat 5 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n) V)) = 5 ^ n) ∧
    (have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩;
      let χ₄C : DirichletCharacter ℂ_[5] 4 := oddCharModFour.ringHomComp (algebraMap ℚ ℂ_[5]);
      PadicComplex.padicLFunction 5 (oddWeightTeichmullerTwist 5 χ₄C 0) 0 = 0) ∧
    (have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩;
      let F₀ : ℤ_[5]⟦X⟧ :=
        ((Polynomial.X - Polynomial.C ((1 * 5 : ℕ) : ℤ_[5]) : ℤ_[5][X]) : ℤ_[5]⟦X⟧);
      let M₀ := ℤ_[5]⟦X⟧ ⧸ Ideal.span {F₀};
      let P := ℤ_[5]⟦X⟧ ⧸ maximalIdeal (ℤ_[5]⟦X⟧);
      let θ₅ := twistSeries
        ((((padicOneAddP 5 ^ (-(1 + 2 * 2 : ℤ)) : principalUnits ℤ_[5]) : ℤ_[5]ˣ) : ℤ_[5]));
      (Module.length ℤ_[5] (QuotSMulTop θ₅ (M₀ × P))).toNat = 2 ∧
      (Module.length ℤ_[5] (QuotSMulTop θ₅ (M₀ × P))).toNat ≠
        (padicValRat 5 (-(oddCharModFour.generalizedBernoulli 5) / 5)).toNat) := by
  have h1 := unitaryThreeDimension_sharpness_counterexamples
  have h2 := unitaryThreeCongruence_sharpness_counterexamples
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h4 := sharpness_drop_muZero_vertical_exponential 5
  have h5 := sharpness_drop_posWeight_trivialZero_eulerFactor
  have h6 := sharpness_drop_pseudoNullFree_extra_torsion_length
  exact ⟨h1.1.2.1, h2.2.2.1, h2.2.1, ⟨h4.1, h4.2.1⟩, h5.2.2.2, ⟨h6.2.2.1, h6.2.2.2⟩⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeTheorem

end

end
