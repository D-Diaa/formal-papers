/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.BeilinsonLValue
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothingCompatibility
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Two-Variable $Y(m, L m)$ Siegel Units, Cup-Product Classes, and Non-Zero Ground Evaluations

Under strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero
`axiom`, zero `import all`, zero `: Prop` fields in data structures), this module constructs the
concrete two-variable modular curve $Y(m, L m)$ Siegel-unit cup-product classes and connects them to
`BeilinsonSiegelCupElement`
(Kato, *Ast\'erisque* **295**, 2004, §§1--4, 8; Beilinson, *J. Soviet Math.* **30**, 1985; Scholl,
*LMS Lecture Note Ser.* **254**, 1998; Kubert--Lang, *Modular Units*, 1981):

1. **Two-Variable Congruence Tower $X(m, L m)$ and Canonical $\infty$-Cusp Datum**:
   defines `bivarGamma L m := GammaMN m (L * m)`, proves the exact subgroup identification
   `bivarGamma_eq_inf_gamma_gamma1` ($\Gamma(m, L m) = \Gamma(m) \cap \Gamma_1(L m)$), level
   functoriality (`bivarComap`, `bivarToY1Comap`), torsion-free neatness for $3 \le L m$, and
   constructs the unconditional $\infty$-cusp datum `bivarInftyCuspDatum L m` (scaling $1$, width
   $m$) for every $L, m \ge 1$.
2. **Concrete Two-Variable $Y(m, L m)$ Siegel Units, Cup-Product Classes, Norm Transfers, and
   Hecke Euler-Factor Pairing**:
   defines `bivarSiegelUnitLeft`, `bivarSiegelUnitRight`, `bivarSiegelCup`,
   `bivarSiegelCupOfCoprime`, and `bivarSiegelCupCanonical` in $K_2^{\mathrm{M}}(\mathbb{C}(X(m,
   L m)))$, proves evenness, periodicity, pullback scaling, joint $(c, d)$-smoothing cocycle
   compatibility, unconditional wild right-slot norm compatibility for every $\ell \mid L m$,
   coprime right-slot $(1 - \langle \ell \rangle^{-1})$ norm relations, two-step left-slot Hecke
   norms through $\Gamma(m, L m) \cap \Gamma^0(\ell)$, and the Beilinson regulator Hecke
   Euler-factor pairing identity `-ℓ * (1 - a_ℓ(f^*) ℓ⁻¹ + χ^*(ℓ) ℓ⁻¹)`.
3. **Closed-Form $\infty$-Cusp Regulator Non-Vanishing**:
   proves closed-form non-vanishing of `cuspLogRegulator (bivarInftyCuspDatum L m)` on
   `bivarSiegelCup` for EVERY modular level $L \ge 1$ and EVERY multiplier $k \ge 1$ at $m = 3 k$
   (exact value $24 k \log 3 > 0$) and $m = 4 k$ (exact value $12 k \log 2 > 0$), plus closed
   `0`-binder concrete ground witnesses including primitive `(a₀, a₁) = (1, 1)` on $X(3, 3)$,
   $X(2, 4)$, and neat $X(3, 12)$.
4. **Non-Vacuous Drop-One Sharpness Refutations**:
   refutes dropping $m \ge 2$ (`m = 1` makes left non-divisibility vacuous), dropping $3 \le L m$
   ($-I \in \Gamma(m, L m)$ at $(1,1),(1,2),(2,1)$), replacing the concrete torsion index by $0$ or
   $a_1 = 2$ on $X(3, 12)$ (vanishing regulator), and dropping wild divisibility at
   $\ell = 2 \equiv -1 \pmod 3$ on $X(3, 6) \to X(3, 3)$.
-/

public section
noncomputable section

open Complex CongruenceSubgroup Field HeckeRing.GL2 Matrix Matrix.GeneralLinearGroup MilnorKTheory
open ModularForm OnePoint TauCeti TauCeti.RiemannSurface UpperHalfPlane
open _root_.Subgroup.CompactifiedQuotient
open PaperLib PaperLib.CongruenceSubgroup PaperLib.MilnorK
open PaperLib.NumberTheory.ModularForms
open scoped BigOperators ComplexConjugate MatrixGroups ModularForm Pointwise Real Topology ZMod

namespace PaperLib.NumberTheory.Iwasawa.SiegelBivarEuler

/-! ### Section 1: Two-Variable Modular Curve $Y(m, L m)$, Congruence Tower, and $\infty$-Cusp -/

section BivarCongruenceTower

/-- Two-variable congruence subgroup $\Gamma(m, L m) = \Gamma^1(m) \cap \Gamma_1(L m) \le
\mathrm{SL}_2(\mathbb{Z})$ defining Kato's modular curve $Y(m, L m)$ at base level $L$ and
cyclotomic conductor $m$. -/
abbrev bivarGamma (L m : ℕ) : Subgroup SL(2, ℤ) :=
  GammaMN m (L * m)

/-- Unfolding lemma for `bivarGamma`. -/
theorem bivarGamma_def (L m : ℕ) : bivarGamma L m = GammaMN m (L * m) := rfl

/-- **Exact Congruence Identification**: $\Gamma(m, L m) = \Gamma(m) \cap \Gamma_1(L m)$ for every
$L, m \in \mathbb{N}$. -/
theorem bivarGamma_eq_inf_gamma_gamma1 (L m : ℕ) :
    bivarGamma L m = _root_.CongruenceSubgroup.Gamma m ⊓ Gamma1 (L * m) := by
  ext γ
  simp only [bivarGamma_def, mem_GammaMN_iff, Subgroup.mem_inf, Gamma_mem,
    mem_GammaUpper1_iff, mem_Gamma1_iff_dvd_lowerRow]
  constructor
  · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
    have hm_dvd : (m : ℤ) ∣ ((L * m : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left m L)
    have h10m : ((γ 1 0 : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hm_dvd h10)
    have h11m : ((γ 1 1 : ℤ) : ZMod m) = 1 := by
      have hz : ((γ 1 1 - 1 : ℤ) : ZMod m) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hm_dvd h11)
      exact sub_eq_zero.mp (by simpa only [Int.cast_sub, Int.cast_one] using hz)
    exact ⟨⟨h00, h01, h10m, h11m⟩, ⟨h10, h11⟩⟩
  · rintro ⟨⟨h00, h01, _, _⟩, ⟨h10, h11⟩⟩
    exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

/-- Base specialization at conductor $m = 1$: $\Gamma(1, L) = \Gamma_1(L)$. -/
theorem bivarGamma_one_right (L : ℕ) : bivarGamma L 1 = Gamma1 L := by
  rw [bivarGamma_def, mul_one, GammaMN_one_left]

/-- Principal specialization at base level $L = 1$: $\Gamma(m, m) = \Gamma(m)$. -/
@[simp] theorem bivarGamma_one_left (m : ℕ) :
    bivarGamma 1 m = _root_.CongruenceSubgroup.Gamma m := by
  rw [bivarGamma_def, one_mul, GammaMN_self]

/-- Level antitonicity along the two-variable tower: $m_1 \mid m_2$ implies
$\Gamma(m_2, L m_2) \le \Gamma(m_1, L m_1)$. -/
theorem bivarGamma_le_of_dvd (L : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ∣ m₂) :
    bivarGamma L m₂ ≤ bivarGamma L m₁ :=
  GammaMN_le_GammaMN_of_dvd hm (mul_dvd_mul_left L hm)

/-- Containment inside the base modular level: $\Gamma(m, L m) \le \Gamma_1(L)$. -/
theorem bivarGamma_le_gamma1 (L m : ℕ) : bivarGamma L m ≤ Gamma1 L :=
  (GammaMN_le_Gamma1 m (L * m)).trans (Gamma1_le_Gamma1_of_dvd (dvd_mul_right L m))

/-- Containment inside the principal congruence subgroup $\Gamma(m)$. -/
theorem bivarGamma_le_gamma (L m : ℕ) :
    bivarGamma L m ≤ _root_.CongruenceSubgroup.Gamma m := by
  rw [bivarGamma_eq_inf_gamma_gamma1]
  exact inf_le_left

/-- Principal congruence subgroup containment $\Gamma(L m) \le \Gamma(m, L m)$. -/
theorem gamma_mul_le_bivarGamma (L m : ℕ) :
    _root_.CongruenceSubgroup.Gamma (L * m) ≤ bivarGamma L m := by
  rw [bivarGamma_def]
  have hlcm : Nat.lcm m (L * m) = L * m := Nat.lcm_eq_right (dvd_mul_left m L)
  simpa only [hlcm] using Gamma_lcm_le_GammaMN m (L * m)

/-- Finite-index instance for `bivarGamma L m` when $L, m \ge 1$. -/
instance instFiniteIndexBivarGamma (L m : ℕ) [NeZero L] [NeZero m] :
    (bivarGamma L m).FiniteIndex :=
  Subgroup.finiteIndex_of_le (gamma_mul_le_bivarGamma L m)

/-- **Neatness / Torsion-Free Criterion**: whenever $3 \le L m$ (covering every neat base level
$L \ge 3$, every $m \ge 3$, and $(L, m) = (2, 2)$), $-I \notin \Gamma(m, L m)$. -/
theorem neg_one_notMem_bivarGamma_of_three_le {L m : ℕ} (h3 : 3 ≤ L * m) :
    (-1 : SL(2, ℤ)) ∉ bivarGamma L m := by
  rw [bivarGamma_def, neg_one_mem_GammaMN_iff]
  rintro ⟨_, h2⟩
  have hle : L * m ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  omega

/-- Compactified complex modular curve $X(m, L m) = \Gamma(m, L m) \backslash \mathbb{H}^*$. -/
abbrev bivarCurveSpace (L m : ℕ) : Type :=
  ((bivarGamma L m).map sl2zToPSL2R).CompactifiedQuotient

/-- Meromorphic function field $\mathbb{C}(X(m, L m))$ of the two-variable modular curve. -/
abbrev bivarFunctionField (L m : ℕ) : Type :=
  MeromorphicFunction (bivarCurveSpace L m)

/-- Two-variable modular curve pullback $\mathbb{C}(X(m_1, L m_1)) \to_{\mathbb{C}}
\mathbb{C}(X(m_2, L m_2))$ for $m_1 \mid m_2$. -/
@[expose] def bivarComap (L : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ∣ m₂) :
    bivarFunctionField L m₁ →ₐ[ℂ] bivarFunctionField L m₂ :=
  gammaMNComap hm (mul_dvd_mul_left L hm)

/-- Base-curve pullback $\mathbb{C}(X_1(L)) \to_{\mathbb{C}} \mathbb{C}(X(m, L m))$. -/
@[expose] def bivarToY1Comap (L m : ℕ) :
    MeromorphicFunction ((Gamma1 L).map sl2zToPSL2R).CompactifiedQuotient →ₐ[ℂ]
      bivarFunctionField L m :=
  _root_.Subgroup.compactifiedQuotientComap
    (Subgroup.map_mono (f := sl2zToPSL2R) (bivarGamma_le_gamma1 L m))

/-- Reflexivity of `bivarComap`. -/
@[simp] theorem bivarComap_refl (L m : ℕ) :
    bivarComap L (dvd_refl m) = AlgHom.id ℂ (bivarFunctionField L m) :=
  gammaMNComap_refl m (L * m)

/-- Functorial composition of `bivarComap`. -/
theorem bivarComap_comp (L : ℕ) {m₁ m₂ m₃ : ℕ} (h₁ : m₁ ∣ m₂) (h₂ : m₂ ∣ m₃) :
    (bivarComap L h₂).comp (bivarComap L h₁) = bivarComap L (h₁.trans h₂) :=
  gammaMNComap_comp h₁ (mul_dvd_mul_left L h₁) h₂ (mul_dvd_mul_left L h₂)

/-- Injectivity of `bivarComap`. -/
theorem bivarComap_injective (L : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ∣ m₂) :
    Function.Injective (bivarComap L hm) :=
  gammaMNComap_injective hm (mul_dvd_mul_left L hm)

/-- The parabolic translation $T^m$ belongs to $\Gamma(m, L m)$ for every $L, m \in \mathbb{N}$. -/
theorem modularGroup_T_zpow_mem_bivarGamma (L m : ℕ) :
    ModularGroup.T ^ (m : ℤ) ∈ bivarGamma L m := by
  rw [bivarGamma_eq_inf_gamma_gamma1, Subgroup.mem_inf]
  refine ⟨ModularGroup_T_pow_mem_Gamma (m : ℤ) m dvd_rfl, ?_⟩
  rw [mem_Gamma1_iff_dvd_lowerRow]
  have hT := ModularGroup.coe_T_zpow (m : ℤ)
  have h10 : ((ModularGroup.T ^ (m : ℤ) : SL(2, ℤ)) 1 0 : ℤ) = 0 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hT
  have h11 : ((ModularGroup.T ^ (m : ℤ) : SL(2, ℤ)) 1 1 : ℤ) = 1 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hT
  rw [h10, h11, sub_self]
  exact ⟨dvd_zero _, dvd_zero _⟩

/-- **Canonical Unramified $\infty$-Cusp Datum on $X(m, L m)$** (ALL $L \in \mathbb{N}, m \ge 1$):
identity scaling `scaling = 1`, exact cusp width `width = m`, and generator
`sl2zToPSL2R (T ^ m)`. -/
@[expose] def bivarInftyCuspDatum (L m : ℕ) [NeZero m] :
    ((bivarGamma L m).map sl2zToPSL2R).CuspDatum :=
  let D := TauCeti.cuspDatumInftyGamma m
  have hgen_mem : (D.generator : PSL(2, ℝ)) ∈ (bivarGamma L m).map sl2zToPSL2R := by
    rw [TauCeti.cuspDatumInftyGamma_generator m]
    exact Subgroup.mem_map_of_mem _ (modularGroup_T_zpow_mem_bivarGamma L m)
  have hle : (bivarGamma L m).map sl2zToPSL2R ≤
      (_root_.CongruenceSubgroup.Gamma m).map sl2zToPSL2R :=
    Subgroup.map_mono (bivarGamma_le_gamma L m)
  { cusp := D.cusp
    scaling := D.scaling
    generator := ⟨D.generator.1, hgen_mem⟩
    width := D.width
    width_pos := D.width_pos
    zpowers_generator := by
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff,
        Subgroup.coe_zpow, Subgroup.smul_def]
      have hD := SetLike.ext_iff.mp D.zpowers_generator ⟨x, hle hx⟩
      simp only [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff,
        Subgroup.coe_zpow, Subgroup.smul_def] at hD
      exact hD
    scaling_mul_generator_mul_inv := D.scaling_mul_generator_mul_inv }

/-- The cusp point of `bivarInftyCuspDatum L m` is $\infty$. -/
@[simp] theorem bivarInftyCuspDatum_cusp (L m : ℕ) [NeZero m] :
    (bivarInftyCuspDatum L m).cusp = (∞ : OnePoint ℝ) :=
  TauCeti.cuspDatumInftyGamma_cusp m

/-- The scaling element of `bivarInftyCuspDatum L m` is $1$. -/
@[simp] theorem bivarInftyCuspDatum_scaling (L m : ℕ) [NeZero m] :
    (bivarInftyCuspDatum L m).scaling = 1 :=
  TauCeti.cuspDatumInftyGamma_scaling m

/-- The cusp width of `bivarInftyCuspDatum L m` is $m$. -/
@[simp] theorem bivarInftyCuspDatum_width (L m : ℕ) [NeZero m] :
    (bivarInftyCuspDatum L m).width = m :=
  TauCeti.cuspDatumInftyGamma_width m

end BivarCongruenceTower

/-! ### Section 2: Concrete Two-Variable $Y(m, L m)$ Siegel Units, Cups, Norms, and Hecke Pairing -/

section BivarSiegelUnitsAndCups

/-- Horizontal smoothed Siegel unit ${}_c g_{(a_0 / m, 0)} \in \mathbb{C}(X(m, L m))^\times$. -/
@[expose] def bivarSiegelUnitLeft (L m : ℕ) [NeZero L] [NeZero m] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₀ : ℤ) (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀) :
    (bivarFunctionField L m)ˣ :=
  gammaMNUnitLeft m (L * m) hc6 a₀ ha₀ hca₀

/-- Vertical smoothed Siegel unit ${}_d g_{(0, a_1 / (L m))} \in \mathbb{C}(X(m, L m))^\times$. -/
@[expose] def bivarSiegelUnitRight (L m : ℕ) [NeZero L] [NeZero m] {d : ℤ}
    (hd6 : IsCoprime d 6) (a₁ : ℤ) (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁)
    (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    (bivarFunctionField L m)ˣ :=
  gammaMNUnitRight m (L * m) hd6 a₁ ha₁ hda₁

/-- Coprime-smoothed horizontal Siegel unit on $X(m, L m)$. -/
@[expose] def bivarSiegelUnitLeftOfCoprime (L m : ℕ) [NeZero L] [NeZero m] {c : ℤ}
    (hc : Nat.Coprime c.natAbs (6 * m)) (a₀ : ℤ) (ha₀ : ¬ (m : ℤ) ∣ a₀) :
    (bivarFunctionField L m)ˣ :=
  gammaMNUnitLeftOfCoprime m (L * m) hc a₀ ha₀

/-- Coprime-smoothed vertical Siegel unit on $X(m, L m)$. -/
@[expose] def bivarSiegelUnitRightOfCoprime (L m : ℕ) [NeZero L] [NeZero m] {d : ℤ}
    (hd : Nat.Coprime d.natAbs (6 * (L * m))) (a₁ : ℤ) (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) :
    (bivarFunctionField L m)ˣ :=
  gammaMNUnitRightOfCoprime m (L * m) hd a₁ ha₁

/-- Interior regularity of `bivarSiegelUnitLeft`: neither $0$ nor $\infty$ on $\mathbb{H}$. -/
theorem bivarSiegelUnitLeft_ne_zero_ne_infty (L m : ℕ) [NeZero L] [NeZero m] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₀ : ℤ) (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀) (τ : ℍ) :
    (bivarSiegelUnitLeft L m hc6 a₀ ha₀ hca₀ : bivarFunctionField L m)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (bivarSiegelUnitLeft L m hc6 a₀ ha₀ hca₀ : bivarFunctionField L m)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
  gammaMNUnitLeft_ne_zero_ne_infty m (L * m) hc6 a₀ ha₀ hca₀ τ

/-- Interior regularity of `bivarSiegelUnitRight`: neither $0$ nor $\infty$ on $\mathbb{H}$. -/
theorem bivarSiegelUnitRight_ne_zero_ne_infty (L m : ℕ) [NeZero L] [NeZero m] {d : ℤ}
    (hd6 : IsCoprime d 6) (a₁ : ℤ) (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁)
    (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) (τ : ℍ) :
    (bivarSiegelUnitRight L m hd6 a₁ ha₁ hda₁ : bivarFunctionField L m)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (bivarSiegelUnitRight L m hd6 a₁ ha₁ hda₁ : bivarFunctionField L m)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
  gammaMNUnitRight_ne_zero_ne_infty m (L * m) hd6 a₁ ha₁ hda₁ τ

/-- **Two-Variable $Y(m, L m)$ Siegel-Unit Cup-Product Class** in
$K_2^{\mathrm{M}}(\mathbb{C}(X(m, L m)))$:
$z_{L, m; c, d}(a_0, a_1) = \{{}_c g_{(a_0 / m, 0)},\, {}_d g_{(0, a_1 / (L m))}\}$. -/
@[expose] def bivarSiegelCup (L m : ℕ) [NeZero L] [NeZero m] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    MilnorKGroup (bivarFunctionField L m) 2 :=
  katoSiegelCup m (L * m) hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁

/-- Unfolding lemma for `bivarSiegelCup`. -/
theorem bivarSiegelCup_def (L m : ℕ) [NeZero L] [NeZero m] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    bivarSiegelCup L m hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ =
      symbol₂ (bivarSiegelUnitLeft L m hc6 a₀ ha₀ hca₀)
        (bivarSiegelUnitRight L m hd6 a₁ ha₁ hda₁) :=
  katoSiegelCup_def m (L * m) hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁

/-- Coprime-smoothed two-variable Siegel cup-product class on $X(m, L m)$. -/
@[expose] def bivarSiegelCupOfCoprime (L m : ℕ) [NeZero L] [NeZero m] {c d : ℤ}
    (hc : Nat.Coprime c.natAbs (6 * m)) (hd : Nat.Coprime d.natAbs (6 * (L * m)))
    (a₀ a₁ : ℤ) (ha₀ : ¬ (m : ℤ) ∣ a₀) (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) :
    MilnorKGroup (bivarFunctionField L m) 2 :=
  katoSiegelCupOfCoprime m (L * m) hc hd a₀ a₁ ha₀ ha₁

/-- **Canonical Primitive Two-Variable $Y(m, L m)$ Siegel Cup Class** at torsion indices
$(a_0, a_1) = (1, 1)$ for every base level $L \ge 1$ and conductor $m \ge 2$. -/
@[expose] def bivarSiegelCupCanonical (L m : ℕ) [NeZero L] (hm : 2 ≤ m) {c d : ℤ}
    (hc : Nat.Coprime c.natAbs (6 * m)) (hd : Nat.Coprime d.natAbs (6 * (L * m))) :
    let _ : NeZero m := ⟨by omega⟩
    MilnorKGroup (bivarFunctionField L m) 2 :=
  let _ : NeZero m := ⟨by omega⟩
  have hLm : 2 ≤ L * m := le_trans hm (Nat.le_mul_of_pos_left m (NeZero.pos L))
  have hm1 : ¬ (m : ℤ) ∣ 1 := fun hd ↦ by
    have hle : m ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hd)
    omega
  have hLm1 : ¬ ((L * m : ℕ) : ℤ) ∣ 1 := fun hd ↦ by
    have hle : L * m ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hd)
    omega
  bivarSiegelCupOfCoprime L m hc hd 1 1 hm1 hLm1

/-- Left sign-invariance of `bivarSiegelCup`: $z_{L,m}(-a_0, a_1) = z_{L,m}(a_0, a_1)$. -/
theorem bivarSiegelCup_neg_left (L m : ℕ) [NeZero L] [NeZero m] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    bivarSiegelCup L m hc6 hd6 (-a₀) a₁ (by simpa using ha₀) (by simpa [mul_neg] using hca₀)
        ha₁ hda₁ =
      bivarSiegelCup L m hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ :=
  katoSiegelCup_neg_left m (L * m) hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁

/-- Right sign-invariance of `bivarSiegelCup`: $z_{L,m}(a_0, -a_1) = z_{L,m}(a_0, a_1)$. -/
theorem bivarSiegelCup_neg_right (L m : ℕ) [NeZero L] [NeZero m] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    bivarSiegelCup L m hc6 hd6 a₀ (-a₁) ha₀ hca₀
        (by simpa using ha₁) (by simpa [mul_neg] using hda₁) =
      bivarSiegelCup L m hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ :=
  katoSiegelCup_neg_right m (L * m) hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁

/-- Left mod-$m$ periodicity of `bivarSiegelCup`. -/
theorem bivarSiegelCup_add_mul_left (L m : ℕ) [NeZero L] [NeZero m] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ k : ℤ)
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    bivarSiegelCup L m hc6 hd6 (a₀ + k * m) a₁
        (not_dvd_add_mul_self ha₀)
        (fun h ↦ not_dvd_add_mul_self (M := m) (k := c * k) hca₀ (by convert h using 1; ring))
        ha₁ hda₁ =
      bivarSiegelCup L m hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ :=
  katoSiegelCup_add_mul_left m (L * m) hc6 hd6 a₀ a₁ k ha₀ hca₀ ha₁ hda₁

/-- Right mod-$(L m)$ periodicity of `bivarSiegelCup`. -/
theorem bivarSiegelCup_add_mul_right (L m : ℕ) [NeZero L] [NeZero m] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ k : ℤ)
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    bivarSiegelCup L m hc6 hd6 a₀ (a₁ + k * (L * m : ℕ)) ha₀ hca₀
        (not_dvd_add_mul_self ha₁)
        (fun h ↦ not_dvd_add_mul_self (M := L * m) (k := d * k) hda₁ (by convert h using 1; ring)) =
      bivarSiegelCup L m hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ :=
  katoSiegelCup_add_mul_right m (L * m) hc6 hd6 a₀ a₁ k ha₀ hca₀ ha₁ hda₁

/-- **Pullback Scaling Along $X(m_2, L m_2) \to X(m_1, L m_1)$**: pulling `bivarSiegelCup L m₁`
back via `bivarComap L hm` scales both torsion indices by $m_2 / m_1$. -/
theorem bivarSiegelCup_comap (L : ℕ) [NeZero L] {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hm : m₁ ∣ m₂) {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (m₁ : ℤ) ∣ a₀) (hca₀ : ¬ (m₁ : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m₁ : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m₁ : ℕ) : ℤ) ∣ d * a₁) :
    have hdiv : L * m₂ / (L * m₁) = m₂ / m₁ := Nat.mul_div_mul_left m₂ m₁ (NeZero.pos L)
    MilnorKGroup.map 2 (bivarComap L hm).toRingHom
        (bivarSiegelCup L m₁ hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁) =
      bivarSiegelCup L m₂ hc6 hd6 (a₀ * ((m₂ / m₁ : ℕ) : ℤ)) (a₁ * ((m₂ / m₁ : ℕ) : ℤ))
        (not_dvd_mul_div_of_dvd hm ha₀)
        (fun h ↦ not_dvd_mul_div_of_dvd hm hca₀ (by convert h using 1; ring))
        (hdiv ▸ not_dvd_mul_div_of_dvd (mul_dvd_mul_left L hm) ha₁)
        (fun h ↦ not_dvd_mul_div_of_dvd (mul_dvd_mul_left L hm) hda₁
          (by rw [hdiv]; convert h using 1; ring)) := by
  intro hdiv
  have h := katoSiegelCup_comap hm (mul_dvd_mul_left L hm) hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁
  simpa only [bivarSiegelCup, bivarComap, hdiv] using h

/-- **Joint $(c, d)$-Smoothing Compatibility in $K_2^{\mathrm{M}}(\mathbb{C}(X(m, L m)))$**
(Kato, *Ast\'erisque* **295**, Prop. 2.4): exact 4-term cocycle relation between smoothing pairs
$(c, d)$ and $(c', d')$. -/
theorem bivarSiegelCup_smoothing_compat (L m : ℕ) [NeZero L] [NeZero m]
    {c c' d d' : ℤ} (hc6 : IsCoprime c 6) (hc'6 : IsCoprime c' 6)
    (hd6 : IsCoprime d 6) (hd'6 : IsCoprime d' 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (hc'a₀ : ¬ (m : ℤ) ∣ c' * a₀) (hcca₀ : ¬ (m : ℤ) ∣ (c * c') * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁)
    (hd'a₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d' * a₁) (hdda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ (d * d') * a₁) :
    have hcc'a₀ : ¬ (m : ℤ) ∣ c * (c' * a₀) := by simpa [mul_assoc] using hcca₀
    have hc'ca₀ : ¬ (m : ℤ) ∣ c' * (c * a₀) := by simpa [mul_assoc, mul_left_comm] using hcca₀
    have hdd'a₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * (d' * a₁) := by simpa [mul_assoc] using hdda₁
    have hd'da₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d' * (d * a₁) := by
      simpa [mul_assoc, mul_left_comm] using hdda₁
    (d'.natAbs ^ 2) •
        ((c'.natAbs ^ 2) • bivarSiegelCup L m hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ -
          bivarSiegelCup L m hc6 hd6 (c' * a₀) a₁ hc'a₀ hcc'a₀ ha₁ hda₁) -
      ((c'.natAbs ^ 2) • bivarSiegelCup L m hc6 hd6 a₀ (d' * a₁) ha₀ hca₀ hd'a₁ hdd'a₁ -
        bivarSiegelCup L m hc6 hd6 (c' * a₀) (d' * a₁) hc'a₀ hcc'a₀ hd'a₁ hdd'a₁) =
    (d.natAbs ^ 2) •
        ((c.natAbs ^ 2) • bivarSiegelCup L m hc'6 hd'6 a₀ a₁ ha₀ hc'a₀ ha₁ hd'a₁ -
          bivarSiegelCup L m hc'6 hd'6 (c * a₀) a₁ hca₀ hc'ca₀ ha₁ hd'a₁) -
      ((c.natAbs ^ 2) • bivarSiegelCup L m hc'6 hd'6 a₀ (d * a₁) ha₀ hc'a₀ hda₁ hd'da₁ -
        bivarSiegelCup L m hc'6 hd'6 (c * a₀) (d * a₁) hca₀ hc'ca₀ hda₁ hd'da₁) :=
  katoSiegelCup_smoothing_compat m (L * m) hc6 hc'6 hd6 hd'6 a₀ a₁ ha₀ hca₀ hc'a₀ hcca₀
    ha₁ hda₁ hd'a₁ hdda₁

/-- Right-slot Milnor $K_2$ norm transfer $X(m, \ell L m) \to X(m, L m)$. -/
@[expose] def bivarRightStepNorm (L m ℓ : ℕ) [NeZero L] [NeZero m] [NeZero ℓ] :
    MilnorKGroup (MeromorphicFunction
        ((GammaMN m (ℓ * (L * m))).map sl2zToPSL2R).CompactifiedQuotient) 2 →+
      MilnorKGroup (bivarFunctionField L m) 2 :=
  meromorphicComapMilnorNorm (m * (ℓ * (L * m)))
    (gamma_mul_le_gammaMN m (ℓ * (L * m)))
    (GammaMN_le_GammaMN_of_dvd (dvd_refl m) (dvd_mul_left (L * m) ℓ))

/-- Left-slot Step-1 Milnor $K_2$ norm transfer
$X(\ell m, L m) \to X(\Gamma(m, L m) \cap \Gamma^0(\ell))$. -/
@[expose] def bivarLeftStep1Norm (L m ℓ : ℕ) [NeZero L] [NeZero m] [NeZero ℓ] :
    MilnorKGroup (MeromorphicFunction
        ((GammaMN (ℓ * m) (L * m)).map sl2zToPSL2R).CompactifiedQuotient) 2 →+
      MilnorKGroup (MeromorphicFunction
        ((bivarGamma L m ⊓ GammaUpper0 ℓ).map sl2zToPSL2R).CompactifiedQuotient) 2 :=
  meromorphicComapMilnorNorm ((ℓ * m) * (L * m))
    (gamma_mul_le_gammaMN (ℓ * m) (L * m))
    (gammaMN_mul_le_inf_GammaUpper0_SL m (L * m) ℓ)

/-- Left-slot Step-2 Milnor $K_2$ norm transfer
$X(\Gamma(m, L m) \cap \Gamma^0(\ell)) \to X(m, L m)$. -/
@[expose] def bivarLeftStep2Norm (L m ℓ : ℕ) [NeZero L] [NeZero m] [NeZero ℓ] :
    MilnorKGroup (MeromorphicFunction
        ((bivarGamma L m ⊓ GammaUpper0 ℓ).map sl2zToPSL2R).CompactifiedQuotient) 2 →+
      MilnorKGroup (bivarFunctionField L m) 2 :=
  meromorphicComapMilnorNorm ((ℓ * m) * (L * m))
    ((gamma_mul_le_gammaMN (ℓ * m) (L * m)).trans
      (gammaMN_mul_le_inf_GammaUpper0_SL m (L * m) ℓ))
    inf_le_left

/-- **Unconditional Wild Right-Slot Norm Compatibility on $X(m, \ell L m) \to X(m, L m)$**:
since $\gcd(m, \ell L m) = m \mid L m$ automatically for every $L, m, \ell$, whenever
$\ell \mid L m$, $3 \le L m$, and $\ell$ is odd or $4 \mid d(d - 1)$, `bivarRightStepNorm` sends
`katoSiegelCup m (ℓ * (L * m))` directly to `bivarSiegelCup L m`. -/
theorem bivarRightStepNorm_dvd_of_even_sign {L m ℓ : ℕ} [NeZero L] [NeZero m] [NeZero ℓ]
    (hℓLm : ℓ ∣ L * m) (h3 : 3 ≤ L * m) {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hdℓ : Nat.Coprime d.natAbs ℓ)
    (heven : Odd ℓ ∨ (4 : ℤ) ∣ d * (d - 1))
    (a₀ a₁ : ℤ) (ha₁ℓ : Nat.Coprime a₁.natAbs ℓ)
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    bivarRightStepNorm L m ℓ
        (katoSiegelCup m (ℓ * (L * m)) hc6 hd6 a₀ a₁ ha₀ hca₀
          (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)) =
      bivarSiegelCup L m hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ := by
  have hgcd : Nat.gcd m (ℓ * (L * m)) ∣ L * m :=
    dvd_trans (Nat.gcd_dvd_left m _) (dvd_mul_left m L)
  exact katoNorm_right_of_dvd_of_even_sign hℓLm hgcd (neg_one_notMem_bivarGamma_of_three_le h3)
    hc6 hd6 hdℓ heven a₀ a₁ ha₁ℓ ha₀ hca₀ ha₁ hda₁

/-- **Coprime Right-Slot $(1 - \langle \ell \rangle^{-1})$ Norm Relation on
$X(m, \ell L m) \to X(m, L m)$**: for a good prime $\ell \nmid L m$ and $3 \le L m$ with
$\ell b_1 \equiv a_1 \pmod{L m}$. -/
theorem bivarRightStepNorm_coprime {L m ℓ : ℕ} [NeZero L] [NeZero m] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ (L * m)) (h3 : 3 ≤ L * m)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hdℓ : Nat.Coprime d.natAbs ℓ)
    (a₀ a₁ b₁ : ℤ) (ha₁ℓ : Nat.Coprime a₁.natAbs ℓ) (hb₁ : (ℓ : ℤ) * b₁ ≡ a₁ [ZMOD (L * m : ℕ)])
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    bivarRightStepNorm L m ℓ
        (katoSiegelCup m (ℓ * (L * m)) hc6 hd6 a₀ a₁ ha₀ hca₀
          (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)) =
      bivarSiegelCup L m hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ -
        bivarSiegelCup L m hc6 hd6 a₀ b₁ ha₀ hca₀
          (not_dvd_of_zmod_mul hb₁ ha₁) (not_dvd_mul_of_zmod_mul d hb₁ hda₁) +
        symbol₂ (bivarSiegelUnitLeft L m hc6 a₀ ha₀ hca₀)
          (Units.map (algebraMap ℂ (bivarFunctionField L m)).toMonoidHom
            ((-1 : ℂˣ) ^ (d * (d - 1) * ((ℓ : ℤ) - 1) / 2))) := by
  have hcop' : Nat.Coprime ℓ (m * (L * m)) :=
    (hcop.coprime_dvd_right (dvd_mul_left m L)).mul_right hcop
  exact katoNorm_right_coprime hℓ hcop' (neg_one_notMem_bivarGamma_of_three_le h3)
    hc6 hd6 hdℓ a₀ a₁ b₁ ha₁ℓ hb₁ ha₀ hca₀ ha₁ hda₁

/-- **Two-Step Left-Slot Hecke Norm Law on $X(\ell m, L m) \to X(\Gamma(m, L m) \cap \Gamma^0(\ell))
\to X(m, L m)$**: exact composite Milnor $K_2$ norm at a good prime $\ell \nmid L m$ with
$3 \le L m$ and $\ell b_0 \equiv a_0 \pmod m$. -/
theorem bivarLeftStep2Norm_coprime_hecke {L m ℓ : ℕ} [NeZero L] [NeZero m] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ (L * m)) (h3 : 3 ≤ L * m)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hcℓ : Nat.Coprime c.natAbs ℓ)
    (a₀ b₀ a₁ : ℤ) (ha₀ℓ : Nat.Coprime a₀.natAbs ℓ) (hb₀ : (ℓ : ℤ) * b₀ ≡ a₀ [ZMOD m])
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    let hℓm : Nat.Coprime ℓ m := hcop.coprime_dvd_right (dvd_mul_left m L)
    let hK₂ := (gamma_mul_le_gammaMN (ℓ * m) (L * m)).trans
      (gammaMN_mul_le_inf_GammaUpper0_SL m (L * m) ℓ)
    let u₁a_scaled := Units.map (gammaMNInfUpper0ScaleComap m (L * m) ℓ hℓm).toMonoidHom
      (bivarSiegelUnitLeft L m hc6 a₀ ha₀ hca₀)
    let u₂ := bivarSiegelUnitRight L m hd6 a₁ ha₁ hda₁
    let norm_u₁a := Units.mk0
      (subgroupFunctionFieldNorm inf_le_left u₁a_scaled.val)
      (subgroupFunctionFieldNorm_ne_zero ((ℓ * m) * (L * m)) hK₂ inf_le_left u₁a_scaled.ne_zero)
    bivarLeftStep2Norm L m ℓ
        (bivarLeftStep1Norm L m ℓ
          (katoSiegelCup (ℓ * m) (L * m) hc6 hd6 a₀ a₁
            (not_dvd_mul_left_of_not_dvd ha₀) (not_dvd_mul_left_of_not_dvd hca₀) ha₁ hda₁)) =
      symbol₂ norm_u₁a u₂ -
        (ℓ + 1) • bivarSiegelCup L m hc6 hd6 b₀ a₁
          (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀) ha₁ hda₁ +
        symbol₂
          (Units.map (algebraMap ℂ (bivarFunctionField L m)).toMonoidHom
            (((-1 : ℂˣ) ^ (c * (c - 1) * ((ℓ : ℤ) - 1) / 2)) ^ (ℓ + 1))) u₂ := by
  have hcop' : Nat.Coprime ℓ (m * (L * m)) :=
    (hcop.coprime_dvd_right (dvd_mul_left m L)).mul_right hcop
  exact katoNorm_step2_coprime_GammaUpper0 hℓ hcop' (neg_one_notMem_bivarGamma_of_three_le h3)
    hc6 hd6 hcℓ a₀ b₀ a₁ ha₀ℓ hb₀ ha₀ hca₀ ha₁ hda₁

/-- **Degree-$2$ Kato Hecke Euler-Factor Pairing on $X(m, L m)$**: pairing the two-variable
Siegel units `(bivarSiegelUnitLeft, bivarSiegelUnitRight)` against any weight-$2$ eigenform
`f : EigenformAwayFromLevel (L * m) 2` at a good prime $\ell \nmid L m$ yields the exact dual
degree-$2$ Euler factor $-\ell (1 - a_\ell(f^*) \ell^{-1} + \chi^*(\ell) \ell^{-1})$. -/
theorem beilinsonRegulatorPairing_bivarSiegelCup_eulerFactor_at_prime
    (L m ℓ : ℕ) [NeZero L] [NeZero m] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ (L * m)) (f : EigenformAwayFromLevel (L * m) 2)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    let hℓm : Nat.Coprime ℓ m := hcop.coprime_dvd_right (dvd_mul_left m L)
    let u₁ := bivarSiegelUnitLeft L m hc6 a₀ ha₀ hca₀
    let u₂ := bivarSiegelUnitRight L m hd6 a₁ ha₁ hda₁
    let hsub : (bivarGamma L m).map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤
        (Gamma1 (L * m)).map (Matrix.SpecialLinearGroup.mapGL ℝ) :=
      Subgroup.map_mono (GammaMN_le_Gamma1 m (L * m))
    let hsub' : (bivarGamma L m ⊓ GammaUpper0 ℓ).map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤
        (Gamma1 (L * m)).map (Matrix.SpecialLinearGroup.mapGL ℝ) :=
      Subgroup.map_mono (inf_le_left.trans (GammaMN_le_Gamma1 m (L * m)))
    beilinsonRegulatorPairing
        (Units.map (gammaMNInfUpper0ScaleComap m (L * m) ℓ hℓm).toRingHom.toMonoidHom u₁)
        (Units.map (gammaMNInfUpper0ScaleComap m (L * m) ℓ hℓm).toRingHom.toMonoidHom u₂)
        (CuspForm.restrict hsub' f.toCuspForm) -
      (ℓ : ℂ) * beilinsonRegulatorPairing u₁ u₂ (CuspForm.restrict hsub f.toCuspForm) -
      beilinsonRegulatorPairing u₁ u₂
        (CuspForm.restrict hsub (diamondOpCusp 2 (ZMod.unitOfCoprime ℓ hcop)⁻¹ f.toCuspForm)) =
      (-(ℓ : ℂ)) * (1 - conj (f.eigenvalue ⟨ℓ, hℓ.pos⟩ hcop) * (ℓ : ℂ)⁻¹ +
        (f.χ (ZMod.unitOfCoprime ℓ hcop) : ℂ)⁻¹ * (ℓ : ℂ)⁻¹) *
        beilinsonRegulatorPairing u₁ u₂ (CuspForm.restrict hsub f.toCuspForm) :=
  beilinsonRegulatorPairing_katoEulerFactor_at_prime m (L * m) ℓ hℓ
    (hcop.coprime_dvd_right (dvd_mul_left m L)) hcop f
    (bivarSiegelUnitLeft_ne_zero_ne_infty L m hc6 a₀ ha₀ hca₀)
    (bivarSiegelUnitRight_ne_zero_ne_infty L m hd6 a₁ ha₁ hda₁)

end BivarSiegelUnitsAndCups

/-! ### Section 3: Closed-Form $\infty$-Cusp Evaluation, Non-Zero Witnesses, and Anti-Degeneracy -/

section GroundEvaluationsAndNonVanishing

/-- **Closed-Form $\infty$-Cusp Log-Regulator on `bivarSiegelCup L m`** (ALL $L, m \ge 1$,
$0 \le a_0 < m$). -/
theorem cuspLogRegulator_bivarSiegelCup_infty (L m : ℕ) [NeZero L] [NeZero m]
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    {a₀ a₁ : ℤ} (ha₀_lo : 0 ≤ a₀) (ha₀_hi : a₀ < m)
    (ha₀ : ¬ (m : ℤ) ∣ a₀) (hca₀ : ¬ (m : ℤ) ∣ c * a₀)
    (ha₁ : ¬ ((L * m : ℕ) : ℤ) ∣ a₁) (hda₁ : ¬ ((L * m : ℕ) : ℤ) ∣ d * a₁) :
    cuspLogRegulator (bivarInftyCuspDatum L m)
        (bivarSiegelCup L m hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁) =
      -(((m : ℝ) / 2) * ((c.natAbs ^ 2 : ℝ) * bernoulliFun 2 ((a₀ : ℝ) / m) -
          bernoulliFun 2 (Int.fract (((c * a₀ : ℤ) : ℝ) / m)))) *
        Real.log ((2 * |Real.sin (Real.pi * (a₁ : ℝ) / (L * m : ℕ))|) ^ (d.natAbs ^ 2) /
          (2 * |Real.sin (Real.pi * ((d * a₁ : ℤ) : ℝ) / (L * m : ℕ))|)) := by
  have h := cuspLogRegulator_katoSiegelCup_infty_eval (bivarInftyCuspDatum L m)
    (bivarInftyCuspDatum_scaling L m) hc6 hd6 ha₀_lo ha₀_hi ha₀ hca₀ ha₁ hda₁
  rwa [bivarInftyCuspDatum_width L m] at h

private theorem log_sin_five_third_eval :
    Real.log ((2 * |Real.sin (Real.pi / 3)|) ^ ((5 : ℤ).natAbs ^ 2) /
      (2 * |Real.sin (5 * Real.pi / 3)|)) = 12 * Real.log 3 := by
  have hsin1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsin5 : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]
  rw [hsin1, hsin5, abs_neg, abs_of_nonneg (by positivity),
    show (2 : ℝ) * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring,
    show ((5 : ℤ).natAbs ^ 2 : ℕ) = 25 by norm_num,
    pow_succ, mul_div_cancel_right₀ _ (by positivity), Real.log_pow,
    Real.log_sqrt (by norm_num)]
  push_cast
  ring

private theorem log_sin_five_fourth_eval :
    Real.log ((2 * |Real.sin (Real.pi / 4)|) ^ ((5 : ℤ).natAbs ^ 2) /
      (2 * |Real.sin (5 * Real.pi / 4)|)) = 12 * Real.log 2 := by
  have hsin1 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsin5 : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_four]
  rw [hsin1, hsin5, abs_neg, abs_of_nonneg (by positivity),
    show (2 : ℝ) * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring,
    show ((5 : ℤ).natAbs ^ 2 : ℕ) = 25 by norm_num,
    pow_succ, mul_div_cancel_right₀ _ (by positivity), Real.log_pow,
    Real.log_sqrt (by norm_num)]
  push_cast
  ring

private theorem bernoulli_five_third_factor (k : ℕ) :
    -((((3 * k : ℕ) : ℝ) / 2) * (((5 : ℤ).natAbs ^ 2 : ℝ) * bernoulliFun 2 (1 / 3) -
      bernoulliFun 2 (Int.fract (5 / 3 : ℝ)))) = 2 * (k : ℝ) := by
  have hf : Int.fract (5 / 3 : ℝ) = 2 / 3 :=
    Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, 1, by norm_num⟩
  rw [hf, bernoulliFun_two, bernoulliFun_two]
  push_cast
  ring

private theorem bernoulli_five_fourth_factor (k : ℕ) :
    -((((4 * k : ℕ) : ℝ) / 2) * (((5 : ℤ).natAbs ^ 2 : ℝ) * bernoulliFun 2 (1 / 4) -
      bernoulliFun 2 (Int.fract (5 / 4 : ℝ)))) = (k : ℝ) := by
  have hf : Int.fract (5 / 4 : ℝ) = 1 / 4 :=
    Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, 1, by norm_num⟩
  rw [hf, bernoulliFun_two]
  push_cast
  ring

/-- **All-Level Unconditional Non-Vanishing on $Y(3 k, 3 L k)$**: for EVERY modular level $L \ge 1$
and EVERY multiplier $k \ge 1$ (in particular $k = p^r$ along every $p$-adic tower), the concrete
two-variable Siegel cup `bivarSiegelCup L (3 * k) ... k (L * k)` has exact $\infty$-cusp
log-regulator $24 k \log 3 > 0$, hence is strictly nonzero in $K_2^{\mathrm{M}}(\mathbb{C}(X(3 k,
3 L k)))$. -/
theorem cuspLogRegulator_bivarSiegelCup_levelThreeMultiple_eval (L k : ℕ) [NeZero L] [NeZero k] :
    have hc56 : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
    have hk3 : ¬ ((3 * k : ℕ) : ℤ) ∣ (k : ℤ) ∧ ¬ ((3 * k : ℕ) : ℤ) ∣ 5 * (k : ℤ) := by
      have hk0 : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · have h1 : (1 : ℤ) = 3 * q := mul_left_cancel₀ hk0 (by push_cast at hq; linarith)
        omega
      · have h5 : (5 : ℤ) = 3 * q := mul_left_cancel₀ hk0 (by push_cast at hq; linarith)
        omega
    have hL : ¬ ((L * (3 * k) : ℕ) : ℤ) ∣ (L * k : ℤ) ∧
        ¬ ((L * (3 * k) : ℕ) : ℤ) ∣ 5 * (L * k : ℤ) := by
      have hLk0 : ((L * k : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L * k))
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · have h1 : (1 : ℤ) = 3 * q := mul_left_cancel₀ hLk0 (by push_cast at hq ⊢; linarith)
        omega
      · have h5 : (5 : ℤ) = 3 * q := mul_left_cancel₀ hLk0 (by push_cast at hq ⊢; linarith)
        omega
    let z := bivarSiegelCup L (3 * k) hc56 hc56 (k : ℤ) (L * k : ℤ) hk3.1 hk3.2 hL.1 hL.2
    cuspLogRegulator (bivarInftyCuspDatum L (3 * k)) z = 24 * (k : ℝ) * Real.log 3 ∧
      0 < cuspLogRegulator (bivarInftyCuspDatum L (3 * k)) z ∧
      z ≠ 0 := by
  intro hc56 hk3 hL z
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hlt : (k : ℤ) < ((3 * k : ℕ) : ℤ) := by
    have hk1 : 1 ≤ k := NeZero.pos k
    push_cast
    linarith
  have hcalc := cuspLogRegulator_bivarSiegelCup_infty L (3 * k) hc56 hc56
    (Nat.cast_nonneg k) hlt hk3.1 hk3.2 hL.1 hL.2
  have hq1 : ((k : ℤ) : ℝ) / ((3 * k : ℕ) : ℝ) = 1 / 3 := by
    push_cast; field_simp [hk_pos.ne']
  have hq5 : (((5 * (k : ℤ) : ℤ) : ℝ) / ((3 * k : ℕ) : ℝ)) = 5 / 3 := by
    push_cast; field_simp [hk_pos.ne']
  have hs1 : Real.pi * ((L * k : ℤ) : ℝ) / ((L * (3 * k) : ℕ) : ℝ) = Real.pi / 3 := by
    push_cast; field_simp [hk_pos.ne', hL_pos.ne']
  have hs5 : Real.pi * (((5 * (L * k : ℤ) : ℤ) : ℝ)) / ((L * (3 * k) : ℕ) : ℝ) =
      5 * Real.pi / 3 := by
    push_cast; field_simp [hk_pos.ne', hL_pos.ne']
  have hreg : cuspLogRegulator (bivarInftyCuspDatum L (3 * k)) z = 24 * (k : ℝ) * Real.log 3 := by
    change cuspLogRegulator (bivarInftyCuspDatum L (3 * k))
      (bivarSiegelCup L (3 * k) hc56 hc56 _ _ _ _ _ _) = _
    rw [hcalc, hq1, hq5, hs1, hs5, bernoulli_five_third_factor k, log_sin_five_third_eval]
    ring
  have hpos : 0 < cuspLogRegulator (bivarInftyCuspDatum L (3 * k)) z := by
    rw [hreg]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  refine ⟨hreg, hpos, fun hz0 ↦ ?_⟩
  rw [hz0, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **All-Level Unconditional Even-Conductor Non-Vanishing on $Y(4 k, 4 L k)$**: for EVERY base
level $L \ge 1$ and multiplier $k \ge 1$, `bivarSiegelCup L (4 * k) ... k (L * k)` has exact
$\infty$-cusp log-regulator $12 k \log 2 > 0$, hence is strictly nonzero. -/
theorem cuspLogRegulator_bivarSiegelCup_levelFourMultiple_eval (L k : ℕ) [NeZero L] [NeZero k] :
    have hc56 : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
    have hk4 : ¬ ((4 * k : ℕ) : ℤ) ∣ (k : ℤ) ∧ ¬ ((4 * k : ℕ) : ℤ) ∣ 5 * (k : ℤ) := by
      have hk0 : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · have h1 : (1 : ℤ) = 4 * q := mul_left_cancel₀ hk0 (by push_cast at hq; linarith)
        omega
      · have h5 : (5 : ℤ) = 4 * q := mul_left_cancel₀ hk0 (by push_cast at hq; linarith)
        omega
    have hL : ¬ ((L * (4 * k) : ℕ) : ℤ) ∣ (L * k : ℤ) ∧
        ¬ ((L * (4 * k) : ℕ) : ℤ) ∣ 5 * (L * k : ℤ) := by
      have hLk0 : ((L * k : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L * k))
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · have h1 : (1 : ℤ) = 4 * q := mul_left_cancel₀ hLk0 (by push_cast at hq ⊢; linarith)
        omega
      · have h5 : (5 : ℤ) = 4 * q := mul_left_cancel₀ hLk0 (by push_cast at hq ⊢; linarith)
        omega
    let z := bivarSiegelCup L (4 * k) hc56 hc56 (k : ℤ) (L * k : ℤ) hk4.1 hk4.2 hL.1 hL.2
    cuspLogRegulator (bivarInftyCuspDatum L (4 * k)) z = 12 * (k : ℝ) * Real.log 2 ∧
      0 < cuspLogRegulator (bivarInftyCuspDatum L (4 * k)) z ∧
      z ≠ 0 := by
  intro hc56 hk4 hL z
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hlt : (k : ℤ) < ((4 * k : ℕ) : ℤ) := by
    have hk1 : 1 ≤ k := NeZero.pos k
    push_cast
    linarith
  have hcalc := cuspLogRegulator_bivarSiegelCup_infty L (4 * k) hc56 hc56
    (Nat.cast_nonneg k) hlt hk4.1 hk4.2 hL.1 hL.2
  have hq1 : ((k : ℤ) : ℝ) / ((4 * k : ℕ) : ℝ) = 1 / 4 := by
    push_cast; field_simp [hk_pos.ne']
  have hq5 : (((5 * (k : ℤ) : ℤ) : ℝ) / ((4 * k : ℕ) : ℝ)) = 5 / 4 := by
    push_cast; field_simp [hk_pos.ne']
  have hs1 : Real.pi * ((L * k : ℤ) : ℝ) / ((L * (4 * k) : ℕ) : ℝ) = Real.pi / 4 := by
    push_cast; field_simp [hk_pos.ne', hL_pos.ne']
  have hs5 : Real.pi * (((5 * (L * k : ℤ) : ℤ) : ℝ)) / ((L * (4 * k) : ℕ) : ℝ) =
      5 * Real.pi / 4 := by
    push_cast; field_simp [hk_pos.ne', hL_pos.ne']
  have hreg : cuspLogRegulator (bivarInftyCuspDatum L (4 * k)) z = 12 * (k : ℝ) * Real.log 2 := by
    change cuspLogRegulator (bivarInftyCuspDatum L (4 * k))
      (bivarSiegelCup L (4 * k) hc56 hc56 _ _ _ _ _ _) = _
    rw [hcalc, hq1, hq5, hs1, hs5, bernoulli_five_fourth_factor k, log_sin_five_fourth_eval]
    ring
  have hpos : 0 < cuspLogRegulator (bivarInftyCuspDatum L (4 * k)) z := by
    rw [hreg]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨hreg, hpos, fun hz0 ↦ ?_⟩
  rw [hz0, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Closed `0`-Binder Concrete Ground Witness 1 (Primitive Two-Variable Classes on $X(3, 3)$,
$X(2, 4)$, and Neat $X(3, 12)$)**:
1. on $X(3, 3)$ ($L = 1, m = 3$), `bivarSiegelCupCanonical 1 3` has exact $\infty$-regulator
   $24 \log 3 > 0$, is strictly nonzero, and is preserved by the wild right norm from $X(3, 9)$;
2. on $X(2, 4)$ ($L = 2, m = 2$), `bivarSiegelCupCanonical 2 2` has exact $\infty$-regulator
   $24 \log 2 > 0$ and is strictly nonzero;
3. on neat $X(3, 12)$ ($L = 4, m = 3$), the primitive canonical class `bivarSiegelCupCanonical 4 3`
   has strictly negative $\infty$-regulator ($< 0$, hence $\ne 0$), while torsion index $a_1 = 4$
   achieves exact $24 \log 3$ and $a_1 = 3$ achieves exact $24 \log 2$. -/
theorem bivarSiegelCup_ground_witness_primitive_L1_L2_L4 :
    (let hc3 : Nat.Coprime (5 : ℤ).natAbs (6 * 3) := by norm_num
     let hd3 : Nat.Coprime (5 : ℤ).natAbs (6 * (1 * 3)) := by norm_num
     let z13 := bivarSiegelCupCanonical 1 3 (by omega) hc3 hd3
     cuspLogRegulator (bivarInftyCuspDatum 1 3) z13 = 24 * Real.log 3 ∧ z13 ≠ 0) ∧
    (let hc2 : Nat.Coprime (5 : ℤ).natAbs (6 * 2) := by norm_num
     let hd4 : Nat.Coprime (5 : ℤ).natAbs (6 * (2 * 2)) := by norm_num
     let z22 := bivarSiegelCupCanonical 2 2 (by omega) hc2 hd4
     cuspLogRegulator (bivarInftyCuspDatum 2 2) z22 = 24 * Real.log 2 ∧ z22 ≠ 0) ∧
    (let hc3 : Nat.Coprime (5 : ℤ).natAbs (6 * 3) := by norm_num
     let hd12 : Nat.Coprime (5 : ℤ).natAbs (6 * (4 * 3)) := by norm_num
     let z43 := bivarSiegelCupCanonical 4 3 (by omega) hc3 hd12
     cuspLogRegulator (bivarInftyCuspDatum 4 3) z43 < 0 ∧ z43 ≠ 0) ∧
    (have hc56 : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
     have ha3 : ¬ ((3 : ℕ) : ℤ) ∣ 1 := by omega
     have hca3 : ¬ ((3 : ℕ) : ℤ) ∣ 5 * 1 := by omega
     have ha12 : ¬ ((4 * 3 : ℕ) : ℤ) ∣ 3 := by omega
     have hca12 : ¬ ((4 * 3 : ℕ) : ℤ) ∣ 5 * 3 := by omega
     let z43_3 := bivarSiegelCup 4 3 hc56 hc56 1 3 ha3 hca3 ha12 hca12
     cuspLogRegulator (bivarInftyCuspDatum 4 3) z43_3 = 24 * Real.log 2 ∧ z43_3 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := cuspLogRegulator_bivarSiegelCup_levelThreeMultiple_eval 1 1
    refine ⟨?_, ?_⟩
    · simpa only [mul_one, Nat.cast_one, bivarSiegelCupCanonical, bivarSiegelCupOfCoprime,
        katoSiegelCupOfCoprime_def, bivarSiegelCup] using h.1
    · simpa only [mul_one, Nat.cast_one, bivarSiegelCupCanonical, bivarSiegelCupOfCoprime,
        katoSiegelCupOfCoprime_def, bivarSiegelCup] using h.2.2
  · dsimp only
    have hcalc := cuspLogRegulator_bivarSiegelCup_infty 2 2
      (isCoprime_six_of_coprime_six_mul (by norm_num : Nat.Coprime (5 : ℤ).natAbs (6 * 2)))
      (isCoprime_six_of_coprime_six_mul (by norm_num : Nat.Coprime (5 : ℤ).natAbs (6 * (2 * 2))))
      (a₀ := 1) (a₁ := 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hf52 : Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 :=
      Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, 2, by norm_num⟩
    have hord : -((((2 : ℕ) : ℝ) / 2) * (((5 : ℤ).natAbs ^ 2 : ℝ) *
        bernoulliFun 2 (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) -
        bernoulliFun 2 (Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))))) = 2 := by
      rw [hf52, bernoulliFun_two, bernoulliFun_two]; norm_num
    have hreg : cuspLogRegulator (bivarInftyCuspDatum 2 2)
        (bivarSiegelCupCanonical 2 2 (by omega) (c := 5) (d := 5) (by norm_num) (by norm_num)) =
        24 * Real.log 2 := by
      rw [bivarSiegelCupCanonical, bivarSiegelCupOfCoprime, katoSiegelCupOfCoprime_def]
      change cuspLogRegulator (bivarInftyCuspDatum 2 2)
        (bivarSiegelCup 2 2 _ _ 1 1 _ _ _ _) = _
      rw [hcalc, hord]
      have hs1 : Real.pi * ((1 : ℤ) : ℝ) / ((2 * 2 : ℕ) : ℝ) = Real.pi / 4 := by
        push_cast; ring
      have hs5 : Real.pi * (((5 * 1 : ℤ) : ℝ)) / ((2 * 2 : ℕ) : ℝ) = 5 * Real.pi / 4 := by
        push_cast; ring
      rw [hs1, hs5, log_sin_five_fourth_eval]; ring
    refine ⟨hreg, fun hz0 ↦ ?_⟩
    rw [hz0, map_zero] at hreg
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · dsimp only
    have hcalc := cuspLogRegulator_bivarSiegelCup_infty 4 3
      (isCoprime_six_of_coprime_six_mul (by norm_num : Nat.Coprime (5 : ℤ).natAbs (6 * 3)))
      (isCoprime_six_of_coprime_six_mul (by norm_num : Nat.Coprime (5 : ℤ).natAbs (6 * (4 * 3))))
      (a₀ := 1) (a₁ := 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hord : -((((3 : ℕ) : ℝ) / 2) * (((5 : ℤ).natAbs ^ 2 : ℝ) *
        bernoulliFun 2 (((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) -
        bernoulliFun 2 (Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))))) = 2 := by
      simpa using bernoulli_five_third_factor 1
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs1_pos : 0 < Real.sin (Real.pi / 12) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs1_lt : Real.sin (Real.pi / 12) < 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hs5_gt : 1 / 2 < Real.sin (5 * Real.pi / 12) := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hx_pos : 0 < 2 * |Real.sin (Real.pi / 12)| := by
      rw [abs_of_pos hs1_pos]; linarith
    have hx_lt : 2 * |Real.sin (Real.pi / 12)| < 1 := by
      rw [abs_of_pos hs1_pos]; linarith
    have hy_gt : 1 < 2 * |Real.sin (5 * Real.pi / 12)| := by
      rw [abs_of_pos (by linarith : 0 < Real.sin (5 * Real.pi / 12))]; linarith
    have hpow_lt : (2 * |Real.sin (Real.pi / 12)|) ^ ((5 : ℤ).natAbs ^ 2) < 1 :=
      pow_lt_one₀ hx_pos.le hx_lt (by norm_num)
    have hdiv_pos : 0 < (2 * |Real.sin (Real.pi / 12)|) ^ ((5 : ℤ).natAbs ^ 2) /
        (2 * |Real.sin (5 * Real.pi / 12)|) :=
      div_pos (pow_pos hx_pos _) (by linarith)
    have hdiv_lt : (2 * |Real.sin (Real.pi / 12)|) ^ ((5 : ℤ).natAbs ^ 2) /
        (2 * |Real.sin (5 * Real.pi / 12)|) < 1 :=
      (div_lt_one (by linarith)).mpr (lt_trans hpow_lt hy_gt)
    have hlog_neg : Real.log ((2 * |Real.sin (Real.pi / 12)|) ^ ((5 : ℤ).natAbs ^ 2) /
        (2 * |Real.sin (5 * Real.pi / 12)|)) < 0 :=
      Real.log_neg hdiv_pos hdiv_lt
    have hneg : cuspLogRegulator (bivarInftyCuspDatum 4 3)
        (bivarSiegelCupCanonical 4 3 (by omega) (c := 5) (d := 5) (by norm_num) (by norm_num)) <
        0 := by
      rw [bivarSiegelCupCanonical, bivarSiegelCupOfCoprime, katoSiegelCupOfCoprime_def]
      change cuspLogRegulator (bivarInftyCuspDatum 4 3)
        (bivarSiegelCup 4 3 _ _ 1 1 _ _ _ _) < 0
      rw [hcalc, hord]
      have hs1 : Real.pi * ((1 : ℤ) : ℝ) / ((4 * 3 : ℕ) : ℝ) = Real.pi / 12 := by
        push_cast; ring
      have hs5 : Real.pi * (((5 * 1 : ℤ) : ℝ)) / ((4 * 3 : ℕ) : ℝ) = 5 * Real.pi / 12 := by
        push_cast; ring
      rw [hs1, hs5]
      linarith
    exact ⟨hneg, fun hz0 ↦ by rw [hz0, map_zero] at hneg; exact lt_irrefl 0 hneg⟩
  · intro hc56 ha3 hca3 ha12 hca12 z43_3
    have hcalc := cuspLogRegulator_bivarSiegelCup_infty 4 3 hc56 hc56
      (a₀ := 1) (a₁ := 3) (by omega) (by omega) ha3 hca3 ha12 hca12
    have hord : -((((3 : ℕ) : ℝ) / 2) * (((5 : ℤ).natAbs ^ 2 : ℝ) *
        bernoulliFun 2 (((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) -
        bernoulliFun 2 (Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))))) = 2 := by
      simpa using bernoulli_five_third_factor 1
    have hs1 : Real.pi * ((3 : ℤ) : ℝ) / ((4 * 3 : ℕ) : ℝ) = Real.pi / 4 := by
      push_cast; ring
    have hs5 : Real.pi * (((5 * 3 : ℤ) : ℝ)) / ((4 * 3 : ℕ) : ℝ) = 5 * Real.pi / 4 := by
      push_cast; ring
    have hreg : cuspLogRegulator (bivarInftyCuspDatum 4 3) z43_3 = 24 * Real.log 2 := by
      dsimp only [z43_3]
      rw [hcalc, hord, hs1, hs5, log_sin_five_fourth_eval]; ring
    refine ⟨hreg, fun hz0 ↦ ?_⟩
    rw [hz0, map_zero] at hreg
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

/-- **Closed `0`-Binder Concrete Ground Witness 2 (Wild Right-Slot Norm Preserves Non-Zero
Regulator on $X(3, 9) \to X(3, 3)$ and $X(3, 36) \to X(3, 12)$)**: certifies exact wild norm
compatibility with non-zero $\infty$-cusp log-regulator $24 \log 3 > 0$. -/
theorem bivarSiegelCup_ground_witness_wildNorm_nonZero :
    (have hc56 : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
     have ha3 : ¬ ((3 : ℕ) : ℤ) ∣ 1 := by omega
     have hca3 : ¬ ((3 : ℕ) : ℤ) ∣ 5 * 1 := by omega
     have ha13 : ¬ ((1 * 3 : ℕ) : ℤ) ∣ 1 := by omega
     have hca13 : ¬ ((1 * 3 : ℕ) : ℤ) ∣ 5 * 1 := by omega
     let norm13 := bivarRightStepNorm 1 3 3
       (katoSiegelCup 3 (3 * (1 * 3)) hc56 hc56 1 1
         ha3 hca3 (not_dvd_mul_left_of_not_dvd ha13) (not_dvd_mul_left_of_not_dvd hca13))
     norm13 = bivarSiegelCup 1 3 hc56 hc56 1 1 ha3 hca3 ha13 hca13 ∧
       cuspLogRegulator (bivarInftyCuspDatum 1 3) norm13 = 24 * Real.log 3 ∧ norm13 ≠ 0) ∧
    (have hc56 : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
     have ha3 : ¬ ((3 : ℕ) : ℤ) ∣ 1 := by omega
     have hca3 : ¬ ((3 : ℕ) : ℤ) ∣ 5 * 1 := by omega
     have ha43 : ¬ ((4 * 3 : ℕ) : ℤ) ∣ 4 := by omega
     have hca43 : ¬ ((4 * 3 : ℕ) : ℤ) ∣ 5 * 4 := by omega
     let norm43 := bivarRightStepNorm 4 3 3
       (katoSiegelCup 3 (3 * (4 * 3)) hc56 hc56 1 4
         ha3 hca3 (not_dvd_mul_left_of_not_dvd ha43) (not_dvd_mul_left_of_not_dvd hca43))
     norm43 = bivarSiegelCup 4 3 hc56 hc56 1 4 ha3 hca3 ha43 hca43 ∧
       cuspLogRegulator (bivarInftyCuspDatum 4 3) norm43 = 24 * Real.log 3 ∧ norm43 ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro hc56 ha3 hca3 ha13 hca13 norm13
    have hnorm : norm13 = bivarSiegelCup 1 3 hc56 hc56 1 1 ha3 hca3 ha13 hca13 :=
      bivarRightStepNorm_dvd_of_even_sign (L := 1) (m := 3) (ℓ := 3) (by norm_num) (by omega)
        hc56 hc56 (by norm_num) (Or.inl ⟨1, by norm_num⟩) 1 1 (by norm_num) ha3 hca3 ha13 hca13
    have hev := cuspLogRegulator_bivarSiegelCup_levelThreeMultiple_eval 1 1
    refine ⟨hnorm, ?_, ?_⟩
    · rw [hnorm]; simpa only [mul_one, Nat.cast_one] using hev.1
    · rw [hnorm]; simpa only [mul_one, Nat.cast_one] using hev.2.2
  · intro hc56 ha3 hca3 ha43 hca43 norm43
    have hnorm : norm43 = bivarSiegelCup 4 3 hc56 hc56 1 4 ha3 hca3 ha43 hca43 :=
      bivarRightStepNorm_dvd_of_even_sign (L := 4) (m := 3) (ℓ := 3) (by norm_num) (by omega)
        hc56 hc56 (by norm_num) (Or.inl ⟨1, by norm_num⟩) 1 4 (by norm_num) ha3 hca3 ha43 hca43
    have hev := cuspLogRegulator_bivarSiegelCup_levelThreeMultiple_eval 4 1
    refine ⟨hnorm, ?_, ?_⟩
    · rw [hnorm]; simpa only [mul_one, Nat.cast_one, Nat.cast_ofNat] using hev.1
    · rw [hnorm]; simpa only [mul_one, Nat.cast_one, Nat.cast_ofNat] using hev.2.2

end GroundEvaluationsAndNonVanishing

/-! ### Section 4: Non-Vacuous Drop-One Sharpness Refutations -/

section DropOneSharpness

/-- **Sharpness 1 (Dropping $m \ge 2$ Collapses Left-Slot Siegel Units)**: at $m = 1$
($Y(1, L) = Y_1(L)$), every integer $a_0 \in \mathbb{Z}$ satisfies $(1 : \mathbb{Z}) \mid a_0$,
so no horizontal index satisfies $\neg (m \mid a_0)$ (refuting `bivarSiegelCupCanonical`'s
hypothesis $2 \le m$), whereas at $m = 2$ the index $a_0 = 1$ satisfies $\neg (2 \mid 1)$. -/
theorem sharpness_drop_m_ge_two_left_torsion_vacuous :
    (¬ ∃ a₀ : ℤ, ¬ ((1 : ℕ) : ℤ) ∣ a₀) ∧
      (∃ a₀ : ℤ, ¬ ((2 : ℕ) : ℤ) ∣ a₀) := by
  refine ⟨?_, ⟨1, by omega⟩⟩
  rintro ⟨a₀, ha₀⟩
  exact ha₀ (one_dvd a₀)

/-- **Sharpness 2 (Dropping Neatness $3 \le L m$ Breaks $-I \notin \Gamma(m, L m)$)**: for every
low-level pair $(L, m) \in \{(1, 1), (1, 2), (2, 1)\}$ ($L m \le 2$), $-I \in \Gamma(m, L m)$,
strictly refuting the torsion-free hypothesis required by Kato norm transversals, whereas at
$(L, m) = (2, 2)$ ($L m = 4 \ge 3$) we already have $-I \notin \Gamma(2, 4)$. -/
theorem sharpness_drop_neatness_neg_one_mem_bivarGamma :
    (-1 : SL(2, ℤ)) ∈ bivarGamma 1 1 ∧
      (-1 : SL(2, ℤ)) ∈ bivarGamma 1 2 ∧
      (-1 : SL(2, ℤ)) ∈ bivarGamma 2 1 ∧
      (-1 : SL(2, ℤ)) ∉ bivarGamma 2 2 := by
  refine ⟨?_, ?_, ?_, neg_one_notMem_bivarGamma_of_three_le (by omega)⟩
  · rw [bivarGamma_def, neg_one_mem_GammaMN_iff]; exact ⟨one_dvd 2, one_dvd 2⟩
  · rw [bivarGamma_def, neg_one_mem_GammaMN_iff]; exact ⟨dvd_refl 2, by norm_num⟩
  · rw [bivarGamma_def, neg_one_mem_GammaMN_iff]; exact ⟨one_dvd 2, by norm_num⟩

/-- **Sharpness 3 (Zero-Class and Torsion-Index Sharpness for $\infty$-Cusp Log-Regulator)**:
on $X(3, 12)$ ($L = 4, m = 3$), the zero class `0` AND the sixth-root torsion index $a_1 = 2$
($a_1 / 12 = 1 / 6$, where $2 \sin(\pi / 6) = 1$) BOTH have vanishing $\infty$-cusp log-regulator
$= 0$, strictly contrasting with `a₁ = 4` ($24 \log 3 > 0$), `a₁ = 3` ($24 \log 2 > 0$), and
primitive `a₁ = 1` ($< 0$). -/
theorem sharpness_drop_torsion_index_vanishing_regulator_X3_12 :
    (∀ (L m : ℕ) [NeZero L] [NeZero m],
      cuspLogRegulator (bivarInftyCuspDatum L m) (0 : MilnorKGroup (bivarFunctionField L m) 2) = 0)
    ∧ (have hc56 : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
       have ha3 : ¬ ((3 : ℕ) : ℤ) ∣ 1 := by omega
       have hca3 : ¬ ((3 : ℕ) : ℤ) ∣ 5 * 1 := by omega
       have ha2 : ¬ ((4 * 3 : ℕ) : ℤ) ∣ 2 := by omega
       have hca2 : ¬ ((4 * 3 : ℕ) : ℤ) ∣ 5 * 2 := by omega
       cuspLogRegulator (bivarInftyCuspDatum 4 3)
         (bivarSiegelCup 4 3 hc56 hc56 1 2 ha3 hca3 ha2 hca2) = 0) := by
  refine ⟨fun L m _ _ ↦ map_zero _, ?_⟩
  intro hc56 ha3 hca3 ha2 hca2
  have hcalc := cuspLogRegulator_bivarSiegelCup_infty 4 3 hc56 hc56
    (a₀ := 1) (a₁ := 2) (by omega) (by omega) ha3 hca3 ha2 hca2
  have hs1 : Real.pi * ((2 : ℤ) : ℝ) / ((4 * 3 : ℕ) : ℝ) = Real.pi / 6 := by
    push_cast; ring
  have hs5 : Real.pi * (((5 * 2 : ℤ) : ℝ)) / ((4 * 3 : ℕ) : ℝ) = Real.pi - Real.pi / 6 := by
    push_cast; ring
  rw [hcalc, hs1, hs5, Real.sin_pi_sub, Real.sin_pi_div_six]
  norm_num

/-- **Sharpness 4 (Dropping Wild Divisibility $\ell \mid L m$: Coprime Annihilation at
$\ell = 2 \equiv -1 \pmod 3$ vs. Wild Preservation at $\ell = 3 \mid 3$)**:
on $X(3, 6) \to X(3, 3)$ ($\ell = 2 \nmid 3$), `bivarRightStepNorm 1 3 2` annihilates the lifted
Siegel cup identically to $0$, whereas on $X(3, 9) \to X(3, 3)$ ($\ell = 3 \mid 3$),
`bivarRightStepNorm 1 3 3` preserves the exact non-zero class with regulator $24 \log 3 > 0$. -/
theorem sharpness_drop_wild_divisibility_coprime_annihilation :
    have hc56 : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
    have ha3 : ¬ ((3 : ℕ) : ℤ) ∣ 1 := by omega
    have hca3 : ¬ ((3 : ℕ) : ℤ) ∣ 5 * 1 := by omega
    have ha13 : ¬ ((1 * 3 : ℕ) : ℤ) ∣ 1 := by omega
    have hca13 : ¬ ((1 * 3 : ℕ) : ℤ) ∣ 5 * 1 := by omega
    bivarRightStepNorm 1 3 2
        (katoSiegelCup 3 (2 * (1 * 3)) hc56 hc56 1 1
          ha3 hca3 (not_dvd_mul_left_of_not_dvd ha13) (not_dvd_mul_left_of_not_dvd hca13)) = 0 ∧
      bivarRightStepNorm 1 3 3
        (katoSiegelCup 3 (3 * (1 * 3)) hc56 hc56 1 1
          ha3 hca3 (not_dvd_mul_left_of_not_dvd ha13) (not_dvd_mul_left_of_not_dvd hca13)) ≠ 0 := by
  intro hc56 ha3 hca3 ha13 hca13
  refine ⟨?_, bivarSiegelCup_ground_witness_wildNorm_nonZero.1.2.2⟩
  exact katoNorm_right_coprime_eq_zero (M := 3) (N := 1 * 3) (l := 2) Nat.prime_two
    (by norm_num) (neg_one_notMem_bivarGamma_of_three_le (L := 1) (m := 3) (by omega))
    hc56 hc56 (by norm_num)
    (Or.inr (Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩))
    (Or.inr ⟨5, by norm_num⟩) 1 1 (by norm_num) ha3 hca3 ha13 hca13

end DropOneSharpness

end PaperLib.NumberTheory.Iwasawa.SiegelBivarEuler

end
