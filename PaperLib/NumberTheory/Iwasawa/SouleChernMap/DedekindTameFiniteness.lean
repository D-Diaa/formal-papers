module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.InverseLimitSymbol
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.TameBoundaryLocalization
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwistDescent
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Tame.PadicCharacter
public import TauCeti.NumberTheory.LocalField.UnitsDecomposition
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Topology.Compactness.Compact
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.IsGaloisGroup.Dedekind

/-!
# Local Tame-Kernel Divisibility and Unconditional $\ell$-Adic Inflation Injectivity

Building on `Iwasawa.CyclotomicTwistDescent` and
`Iwasawa.SouleChernMap`, this module establishes under standard Lean axioms
alone (`propext`, `Classical.choice`, `Quot.sound`) two unconditional $K$-theoretic and
cohomological pillars over Dedekind domains, nonarchimedean local fields, and number fields without
importing `SouleEtaleChern`:

1. **Moore–Tate prime-to-$p_K$ local tame-kernel divisibility & Galois-symbol vanishing**:
   over any nonarchimedean local field $K$ and any odd integer $m$ invertible in $\mathcal{O}_K$,
   Teichmüller unit splitting, principal-unit $m$-th power surjectivity, and cyclic residue-unit
   Steinberg $2$-torsion prove that every element of $\ker(\partial_{\mathcal{O}_K} :
   K_2^{\mathrm{M}}(K) \to \kappa_K^\times)$ is $m$-divisible in $K_2^{\mathrm{M}}(K)$, hence killed
   by the mod-$\ell^n$ and $\ell$-adic Galois symbols for every odd prime $\ell$ coprime to
   $\mathrm{char}(\kappa_K)$. Comparing `placeTameHom` with `tameHom` on adic completions shows that
   every element of $K_2^{\mathrm{tame}}(\mathcal{O}_F, F, S)$ ($S \supseteq S_\ell$, $\ell \ne 2$)
   has vanishing local mod-$\ell^n$ and $\ell$-adic Galois symbols outside $S$.
2. **Tame Frobenius weight separation, unconditional $\ell$-adic $H^2$ inflation injectivity
   ($r \ne 1$), and weight-$1$ sharpness**: on `sSup (unramifiedGenSet F S)`, wild-inertia pro-$p_v$
   vanishing and Iwasawa's tame Frobenius relation prove unconditional injectivity of
   `sSupToAbsPadicLineH2` ($H^2(G_{F, S}, \mathbb{Z}_\ell(r)) \to H^2(G_F, \mathbb{Z}_\ell(r))$) and
   `sSupEnlargePadicLineH2` ($S_\ell \subseteq S_1 \subseteq S_2$) for all $r \ne 1$, contrasted
   with surjective weight-$1$ tame inertia homomorphisms at $r = 1$.
-/

public section

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
open MilnorKTheory TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.InverseLimitSymbol
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol
open PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
open PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
open scoped PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport NumberField Topology
  AdicCompletionExtension TensorProduct WithZero

namespace PaperLib.NumberTheory.Iwasawa.DedekindTameFiniteness

attribute [local instance]
  PadicTateLine.instAddCommGroup
  PadicTateLine.instSMulPadicInt
  PadicTateLine.instModulePadicInt
  PadicTateLine.instTopologicalSpace
  PadicTateLine.instT2Space
  PadicTateLine.instCompactSpace
  PadicTateLine.instIsTopologicalAddGroup
  PadicTateLine.instContinuousSMulPadicInt
  PadicTateLine.instSMulG
  PadicTateLine.instDistribMulActionG
  PadicTateLine.instSMulCommClassGPadicInt
  PadicTateLine.instContinuousSMulG
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.locallyCompactSpace_absoluteGaloisGroup
  instAddCommGroupKummerTensorSquare
  instTopologicalSpaceKummerTensorSquare
  instDistribMulActionKummerTensorSquare
  isDVRValSubring

universe u

/-! ### 1. Moore–Tate Local Tame-Kernel Divisibility and Adic-Completion Tame Comparison -/

section LocalTameKernel

private lemma symbol₂_pow_left_eq_nsmul {F : Type*} [Field F] (a b : Fˣ) (m : ℕ) :
    symbol₂ (a ^ m) b = m • symbol₂ a b :=
  Multiplicative.ofAdd.injective <| by
    rw [ofAdd_nsmul]
    exact isSteinbergSymbol_ofAdd_symbol₂.map_pow_left a b m

private lemma symbol₂_pow_right_eq_nsmul {F : Type*} [Field F] (a b : Fˣ) (m : ℕ) :
    symbol₂ a (b ^ m) = m • symbol₂ a b :=
  Multiplicative.ofAdd.injective <| by
    rw [ofAdd_nsmul]
    exact isSteinbergSymbol_ofAdd_symbol₂.map_pow_right a b m

private lemma symbol₂_zpow_left_eq_zsmul {F : Type*} [Field F] (a b : Fˣ) (k : ℤ) :
    symbol₂ (a ^ k) b = k • symbol₂ a b :=
  Multiplicative.ofAdd.injective <| by
    rw [ofAdd_zsmul]
    exact isSteinbergSymbol_ofAdd_symbol₂.map_zpow_left a b k

private lemma symbol₂_zpow_right_eq_zsmul {F : Type*} [Field F] (a b : Fˣ) (k : ℤ) :
    symbol₂ a (b ^ k) = k • symbol₂ a b :=
  Multiplicative.ofAdd.injective <| by
    rw [ofAdd_zsmul]
    exact isSteinbergSymbol_ofAdd_symbol₂.map_zpow_right a b k

private lemma exists_nsmul_eq_of_two_nsmul_eq_zero {A : Type*} [AddCommGroup A] {x : A}
    (h2 : 2 • x = 0) {m : ℕ} (hodd : Odd m) :
    ∃ w : A, m • w = x := by
  rcases hodd with ⟨k, rfl⟩
  refine ⟨x, ?_⟩
  rw [add_nsmul, one_nsmul, mul_nsmul, h2, smul_zero, zero_add]

private lemma exists_nsmul_eq_symbol₂_principalUnit_left {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} (hm : IsUnit (m : 𝒪[K]))
    {v : Kˣ} (hv : v ∈ TauCeti.unitFiltration K 1) (b : Kˣ) :
    ∃ w : MilnorKGroup K 2, m • w = symbol₂ v b := by
  have hmem : v ∈ (TauCeti.unitFiltration K 1).map (powMonoidHom m) := by
    rw [TauCeti.map_powMonoidHom_unitFiltration_succ_of_isUnit hm 0]
    exact hv
  rcases hmem with ⟨v₀, _, hv₀⟩
  exact ⟨symbol₂ v₀ b,
    (symbol₂_pow_left_eq_nsmul v₀ b m).symm.trans (congrArg (fun x ↦ symbol₂ x b) hv₀)⟩

private lemma exists_nsmul_eq_symbol₂_principalUnit_right {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} (hm : IsUnit (m : 𝒪[K]))
    (a : Kˣ) {v : Kˣ} (hv : v ∈ TauCeti.unitFiltration K 1) :
    ∃ w : MilnorKGroup K 2, m • w = symbol₂ a v := by
  obtain ⟨w, hw⟩ := exists_nsmul_eq_symbol₂_principalUnit_left hm hv a
  refine ⟨-w, ?_⟩
  rw [smul_neg, hw, ← symbol₂_symm]

private def localTeichmullerFieldHom (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : 𝓀[K]ˣ →* Kˣ :=
  (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K)).comp (TauCeti.teichmuller 𝒪[K])

private lemma exists_nsmul_eq_symbol₂_teichmuller {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} (hodd : Odd m)
    (α β : 𝓀[K]ˣ) :
    ∃ w : MilnorKGroup K 2,
      m • w = symbol₂ (localTeichmullerFieldHom K α) (localTeichmullerFieldHom K β) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := 𝓀[K]ˣ)
  obtain ⟨k₁, rfl⟩ := hg α
  obtain ⟨k₂, rfl⟩ := hg β
  have hsym : symbol₂ (localTeichmullerFieldHom K (g ^ k₁))
      (localTeichmullerFieldHom K (g ^ k₂)) =
      (k₁ * k₂) • symbol₂ (localTeichmullerFieldHom K g) (localTeichmullerFieldHom K g) := by
    rw [map_zpow, map_zpow, symbol₂_zpow_left_eq_zsmul, symbol₂_zpow_right_eq_zsmul, smul_smul]
  refine exists_nsmul_eq_of_two_nsmul_eq_zero ?_ hodd
  rw [hsym, smul_comm, two_nsmul_symbol₂_self, smul_zero]

private lemma localUnit_eq_teichmuller_mul_principal {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (u : 𝒪[K]ˣ) :
    ∃ (α : 𝓀[K]ˣ) (v : Kˣ), v ∈ TauCeti.unitFiltration K 1 ∧
      Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u = localTeichmullerFieldHom K α * v := by
  let α : 𝓀[K]ˣ := Units.map (IsLocalRing.residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u
  let w : 𝒪[K]ˣ := u * (TauCeti.teichmuller 𝒪[K] α)⁻¹
  have hw_res : IsLocalRing.residue 𝒪[K] ((w : 𝒪[K]) - 1) = 0 := by
    rw [map_sub, map_one]
    change IsLocalRing.residue 𝒪[K] ((u : 𝒪[K]) * ((TauCeti.teichmuller 𝒪[K] α)⁻¹ : 𝒪[K]ˣ)) - 1 = 0
    have hinv_res : IsLocalRing.residue 𝒪[K] (((TauCeti.teichmuller 𝒪[K] α)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) =
        (α⁻¹ : 𝓀[K]ˣ) := by
      have hmul : IsLocalRing.residue 𝒪[K] (TauCeti.teichmuller 𝒪[K] α : 𝒪[K]) *
          IsLocalRing.residue 𝒪[K] (((TauCeti.teichmuller 𝒪[K] α)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [TauCeti.residue_teichmuller 𝒪[K] α] at hmul
      exact mul_left_cancel₀ α.ne_zero (hmul.trans (Units.mul_inv α).symm)
    rw [map_mul, hinv_res]
    change (α : 𝓀[K]) * (α⁻¹ : 𝓀[K]ˣ) - 1 = 0
    rw [Units.mul_inv, sub_self]
  have hw_mem : (w : 𝒪[K]) - 1 ∈ 𝓂[K] ^ 1 := by
    rw [pow_one]
    exact (IsLocalRing.residue_eq_zero_iff _).mp hw_res
  let v : Kˣ := Units.map (Subring.subtype 𝒪[K]).toMonoidHom w
  have hv_fil : v ∈ TauCeti.unitFiltration K 1 :=
    (TauCeti.mem_unitFiltration_succ_congr 0 w).mpr hw_mem
  refine ⟨α, v, hv_fil, Units.ext ?_⟩
  change (u : K) = (TauCeti.teichmuller 𝒪[K] α : K) * (w : K)
  have hmul_int : TauCeti.teichmuller 𝒪[K] α * w = u := by
    dsimp only [w]
    rw [mul_comm u, mul_inv_cancel_left]
  exact (congrArg (fun z : 𝒪[K]ˣ ↦ ((z : 𝒪[K]) : K)) hmul_int).symm

private lemma exists_teichmuller_decomp_of_symbol₂ {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (hπ : algebraMap 𝒪[K] K ϖ ≠ 0) {m : ℕ} (hodd : Odd m) (hm : IsUnit (m : 𝒪[K]))
    (a b : Kˣ) :
    ∃ (γ : 𝓀[K]ˣ) (w : MilnorKGroup K 2),
      symbol₂ a b =
        symbol₂ (localTeichmullerFieldHom K γ) (Units.mk0 (algebraMap 𝒪[K] K ϖ) hπ) + m • w := by
  let π : Kˣ := Units.mk0 (algebraMap 𝒪[K] K ϖ) hπ
  obtain ⟨k₁, u₁, ha_smul⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ a.ne_zero
  obtain ⟨k₂, u₂, hb_smul⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ b.ne_zero
  obtain ⟨α₁, v₁, hv₁, hu₁⟩ := localUnit_eq_teichmuller_mul_principal u₁
  obtain ⟨α₂, v₂, hv₂, hu₂⟩ := localUnit_eq_teichmuller_mul_principal u₂
  have ha_eq : a = localTeichmullerFieldHom K α₁ * v₁ * π ^ k₁ := by
    have ha0 : a = Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u₁ * π ^ k₁ :=
      Units.ext (by simpa [π, Units.smul_def, Algebra.smul_def] using ha_smul)
    rw [ha0, hu₁]
  have hb_eq : b = localTeichmullerFieldHom K α₂ * v₂ * π ^ k₂ := by
    have hb0 : b = Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u₂ * π ^ k₂ :=
      Units.ext (by simpa [π, Units.smul_def, Algebra.smul_def] using hb_smul)
    rw [hb0, hu₂]
  let t₁ := localTeichmullerFieldHom K α₁
  let t₂ := localTeichmullerFieldHom K α₂
  obtain ⟨w_tt, hw_tt⟩ := exists_nsmul_eq_symbol₂_teichmuller hodd α₁ α₂
  obtain ⟨w_tv, hw_tv⟩ := exists_nsmul_eq_symbol₂_principalUnit_right hm t₁ hv₂
  obtain ⟨w_vb, hw_vb⟩ := exists_nsmul_eq_symbol₂_principalUnit_left hm hv₁ b
  obtain ⟨w_pv, hw_pv⟩ := exists_nsmul_eq_symbol₂_principalUnit_right hm (π ^ k₁) hv₂
  obtain ⟨w_pp, hw_pp⟩ := exists_nsmul_eq_of_two_nsmul_eq_zero (x := symbol₂ (π ^ k₁) (π ^ k₂))
    (by
      rw [symbol₂_zpow_left_eq_zsmul, symbol₂_zpow_right_eq_zsmul, smul_smul, smul_comm,
        two_nsmul_symbol₂_self, smul_zero]) hodd
  have hmul_l : ∀ x₁ x₂ y : Kˣ, symbol₂ (x₁ * x₂) y = symbol₂ x₁ y + symbol₂ x₂ y :=
    fun x₁ x₂ y ↦ Multiplicative.ofAdd.injective
      ((isSteinbergSymbol_ofAdd_symbol₂.map_mul_left x₁ x₂ y).trans (ofAdd_add _ _).symm)
  have hmul_r : ∀ x y₁ y₂ : Kˣ, symbol₂ x (y₁ * y₂) = symbol₂ x y₁ + symbol₂ x y₂ :=
    fun x y₁ y₂ ↦ Multiplicative.ofAdd.injective
      ((isSteinbergSymbol_ofAdd_symbol₂.map_mul_right x y₁ y₂).trans (ofAdd_add _ _).symm)
  have hexp : symbol₂ a b =
      symbol₂ t₁ t₂ + symbol₂ t₁ v₂ + symbol₂ t₁ (π ^ k₂) + symbol₂ v₁ b +
        (symbol₂ (π ^ k₁) t₂ + symbol₂ (π ^ k₁) v₂ + symbol₂ (π ^ k₁) (π ^ k₂)) := by
    conv_lhs => rw [ha_eq]
    rw [hmul_l (t₁ * v₁) (π ^ k₁) b, hmul_l t₁ v₁ b]
    conv_lhs =>
      arg 1
      arg 1
      rw [hb_eq, hmul_r t₁ (t₂ * v₂) (π ^ k₂), hmul_r t₁ t₂ v₂]
    conv_lhs =>
      arg 2
      rw [hb_eq, hmul_r (π ^ k₁) (t₂ * v₂) (π ^ k₂), hmul_r (π ^ k₁) t₂ v₂]
  have hmain_term : symbol₂ t₁ (π ^ k₂) + symbol₂ (π ^ k₁) t₂ =
      symbol₂ (localTeichmullerFieldHom K (α₁ ^ k₂ * α₂ ^ (-k₁))) π := by
    calc symbol₂ t₁ (π ^ k₂) + symbol₂ (π ^ k₁) t₂
      _ = k₂ • symbol₂ t₁ π + (-k₁) • symbol₂ t₂ π := by
          rw [symbol₂_zpow_right_eq_zsmul, symbol₂_symm (π ^ k₁) t₂,
            symbol₂_zpow_right_eq_zsmul, neg_zsmul]
      _ = symbol₂ (t₁ ^ k₂) π + symbol₂ (t₂ ^ (-k₁)) π := by
          rw [symbol₂_zpow_left_eq_zsmul, symbol₂_zpow_left_eq_zsmul]
      _ = symbol₂ (localTeichmullerFieldHom K (α₁ ^ k₂ * α₂ ^ (-k₁))) π := by
          rw [← hmul_l, map_mul, map_zpow, map_zpow]
  refine ⟨α₁ ^ k₂ * α₂ ^ (-k₁), w_tt + w_tv + w_vb + w_pv + w_pp, ?_⟩
  rw [hexp, ← hw_tt, ← hw_tv, ← hw_vb, ← hw_pv, ← hw_pp, smul_add, smul_add, smul_add, smul_add]
  have hrearr : m • w_tt + m • w_tv + symbol₂ t₁ (π ^ k₂) + m • w_vb +
      (symbol₂ (π ^ k₁) t₂ + m • w_pv + m • w_pp) =
      (symbol₂ t₁ (π ^ k₂) + symbol₂ (π ^ k₁) t₂) +
        (m • w_tt + m • w_tv + m • w_vb + m • w_pv + m • w_pp) := by
    abel
  rw [hrearr, hmain_term]

private lemma exists_teichmuller_decomp_milnorK2 {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (hπ : algebraMap 𝒪[K] K ϖ ≠ 0) {m : ℕ} (hodd : Odd m) (hm : IsUnit (m : 𝒪[K]))
    (z : MilnorKGroup K 2) :
    ∃ (γ : 𝓀[K]ˣ) (w : MilnorKGroup K 2),
      z = symbol₂ (localTeichmullerFieldHom K γ) (Units.mk0 (algebraMap 𝒪[K] K ϖ) hπ) + m • w := by
  let π : Kˣ := Units.mk0 (algebraMap 𝒪[K] K ϖ) hπ
  have hmul_l : ∀ x₁ x₂ y : Kˣ, symbol₂ (x₁ * x₂) y = symbol₂ x₁ y + symbol₂ x₂ y :=
    fun x₁ x₂ y ↦ Multiplicative.ofAdd.injective
      ((isSteinbergSymbol_ofAdd_symbol₂.map_mul_left x₁ x₂ y).trans (ofAdd_add _ _).symm)
  have hmem : z ∈ AddSubgroup.closure (Set.range fun p : Kˣ × Kˣ ↦ symbol₂ p.1 p.2) := by
    rw [span_symbol₂_eq_top]
    trivial
  induction hmem using AddSubgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨⟨a, b⟩, rfl⟩
    exact exists_teichmuller_decomp_of_symbol₂ hϖ hπ hodd hm a b
  | zero =>
    refine ⟨1, 0, ?_⟩
    have h1 : symbol₂ (1 : Kˣ) π = 0 :=
      Multiplicative.ofAdd.injective (isSteinbergSymbol_ofAdd_symbol₂.map_one_left π)
    rw [map_one, h1, smul_zero, add_zero]
  | add _ _ _ _ ihx ihy =>
    rcases ihx with ⟨γ₁, w₁, hx⟩
    rcases ihy with ⟨γ₂, w₂, hy⟩
    refine ⟨γ₁ * γ₂, w₁ + w₂, ?_⟩
    rw [hx, hy, map_mul, hmul_l, smul_add]
    abel
  | neg _ _ ih =>
    rcases ih with ⟨γ, w, hx⟩
    refine ⟨γ⁻¹, -w, ?_⟩
    have hinv : symbol₂ (localTeichmullerFieldHom K γ⁻¹) π =
        -symbol₂ (localTeichmullerFieldHom K γ) π :=
      Multiplicative.ofAdd.injective <| by
        rw [map_inv, isSteinbergSymbol_ofAdd_symbol₂.map_inv_left, ofAdd_neg]
    rw [hx, hinv, smul_neg]
    abel

/-- **Moore–Tate Local Tame-Kernel Divisibility**: over any nonarchimedean local field `K` and any
odd integer `m` invertible in `𝒪[K]`, every `z ∈ MilnorKGroup K 2` in the kernel of the Bass–Tate
tame residue homomorphism `MilnorKTheory.tameHom 𝒪[K] K` is `m`-divisible in `MilnorKGroup K 2`. -/
theorem exists_nsmul_eq_of_tameHom_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} (hodd : Odd m)
    (hm : IsUnit (m : 𝒪[K])) {z : MilnorKGroup K 2}
    (hz : MilnorKTheory.tameHom 𝒪[K] K (Multiplicative.ofAdd z) = 1) :
    ∃ w : MilnorKGroup K 2, m • w = z := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπ : algebraMap 𝒪[K] K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪[K] K) (IsFractionRing.injective 𝒪[K] K)).mpr hϖ.ne_zero
  let π : Kˣ := Units.mk0 (algebraMap 𝒪[K] K ϖ) hπ
  obtain ⟨γ, w₀, hz_eq⟩ := exists_teichmuller_decomp_milnorK2 hϖ hπ hodd hm z
  have htame_teich : MilnorKTheory.tameHom 𝒪[K] K
      (Multiplicative.ofAdd (symbol₂ (localTeichmullerFieldHom K γ) π)) = γ := by
    dsimp only [localTeichmullerFieldHom, MonoidHom.comp_apply, π]
    rw [MilnorKTheory.tameHom_unit_irreducible 𝒪[K] K (TauCeti.teichmuller 𝒪[K] γ) hϖ hπ]
    exact Units.ext (TauCeti.residue_teichmuller 𝒪[K] γ)
  have htame_sum : γ * (MilnorKTheory.tameHom 𝒪[K] K (Multiplicative.ofAdd w₀)) ^ m = 1 := by
    rw [← htame_teich, ← map_pow, ← ofAdd_nsmul, ← map_mul, ← ofAdd_add, ← hz_eq]
    exact hz
  let η : 𝓀[K]ˣ := (MilnorKTheory.tameHom 𝒪[K] K (Multiplicative.ofAdd w₀))⁻¹
  have hγ_pow : γ = η ^ m := by
    have hmul_eq : γ * η⁻¹ ^ m = 1 := by
      dsimp only [η]
      rwa [inv_inv]
    have hinv_pow : η⁻¹ ^ m = (η ^ m)⁻¹ := inv_pow η m
    rw [hinv_pow] at hmul_eq
    exact mul_inv_eq_one.mp hmul_eq
  refine ⟨symbol₂ (localTeichmullerFieldHom K η) π + w₀, ?_⟩
  rw [smul_add, ← symbol₂_pow_left_eq_nsmul, ← map_pow, ← hγ_pow, ← hz_eq]

private lemma isUnit_prime_pow_integer_of_coprime_ringChar {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) (n : ℕ) :
    IsUnit ((ℓ ^ n : ℕ) : 𝒪[K]) := by
  rw [Nat.cast_pow]
  refine IsUnit.pow n ?_
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
  intro h0
  have hdvd : ringChar 𝓀[K] ∣ ℓ :=
    (CharP.cast_eq_zero_iff 𝓀[K] (ringChar 𝓀[K]) ℓ).mp h0
  have heq : ringChar 𝓀[K] = ℓ :=
    (Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar 𝓀[K]) hℓ.out).mp hdvd
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨ℓ, hℓ.out, dvd_rfl, heq ▸ dvd_rfl⟩ hcop

/-- **Local Mod-`ℓⁿ` Galois Symbol Vanishing on the Tame Kernel**: over any nonarchimedean local
field `K` and odd prime `ℓ ≠ 2` coprime to `ringChar 𝓀[K]`, every `z ∈ ker(tameHom 𝒪[K] K)` is
annihilated by `galoisSymbolUnmod K (ℓ ^ n) _` at every finite level `n : ℕ`. -/
theorem galoisSymbolUnmod_eq_zero_of_tameHom_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hcop : ℓ.Coprime (ringChar 𝓀[K])) (n : ℕ)
    (hmK : IsUnit ((ℓ ^ n : ℕ) : K)) {z : MilnorKGroup K 2}
    (hz : MilnorKTheory.tameHom 𝒪[K] K (Multiplicative.ofAdd z) = 1) :
    galoisSymbolUnmod K (ℓ ^ n) hmK z = 0 := by
  have hodd : Odd (ℓ ^ n) := (hℓ.out.odd_of_ne_two hℓ2).pow
  have hmO : IsUnit ((ℓ ^ n : ℕ) : 𝒪[K]) :=
    isUnit_prime_pow_integer_of_coprime_ringChar hcop n
  obtain ⟨w, rfl⟩ := exists_nsmul_eq_of_tameHom_eq_one hodd hmO hz
  rw [map_nsmul, nsmul_cohom_kummerTensorSquare_eq_zero]

/-- **Local `ℓ`-Adic Tate Symbol Vanishing on the Tame Kernel**: over any nonarchimedean local
field `K` and odd prime `ℓ ≠ 2` coprime to `ringChar 𝓀[K]`, every `z ∈ ker(tameHom 𝒪[K] K)` is
annihilated by `pAdicTateSymbol K ℓ _`. -/
theorem pAdicTateSymbol_eq_zero_of_tameHom_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hcop : ℓ.Coprime (ringChar 𝓀[K])) (hℓK : IsUnit (ℓ : K))
    {z : MilnorKGroup K 2}
    (hz : MilnorKTheory.tameHom 𝒪[K] K (Multiplicative.ofAdd z) = 1) :
    pAdicTateSymbol K ℓ hℓK z = 0 := by
  have hodd : Odd ℓ := hℓ.out.odd_of_ne_two hℓ2
  refine pPrimaryDivisibleSubgroup_le_ker_pAdicTateSymbol K ℓ hℓK
    ((mem_pPrimaryDivisibleSubgroup_iff K).mpr fun n _ ↦ ?_)
  have hmO : IsUnit ((ℓ ^ n : ℕ) : 𝒪[K]) :=
    isUnit_prime_pow_integer_of_coprime_ringChar hcop n
  obtain ⟨w, hw⟩ := exists_nsmul_eq_of_tameHom_eq_one (hodd.pow (n := n)) hmO hz
  exact ⟨w, hw⟩

private def primeComplFieldUnit {R : Type*} [CommRing R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) {r : R} (hr : r ∉ v.asIdeal) : Fˣ :=
  Units.mk0 (algebraMap R F r)
    ((map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
      fun h0 ↦ hr (h0 ▸ v.asIdeal.zero_mem))

private lemma exists_unit_decomp_at_prime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) {ϖ : R} (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ))
    (hϖF : algebraMap R F ϖ ≠ 0) (a : Fˣ) :
    ∃ (r s : R) (hr : r ∉ v.asIdeal) (hs : s ∉ v.asIdeal) (k : ℤ),
      a = primeComplFieldUnit F v hr * (primeComplFieldUnit F v hs)⁻¹ *
        Units.mk0 (algebraMap R F ϖ) hϖF ^ k := by
  let Av := v.valuationSubringAtPrime F
  have hϖ_irr : Irreducible (algebraMap R Av ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    apply le_antisymm
    · intro x hx
      obtain ⟨⟨r, s⟩, hxs⟩ := IsLocalization.surj v.asIdeal.primeCompl x
      have hr_mem : r ∈ v.asIdeal := by
        rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal, ← hxs]
        exact Ideal.mul_mem_right _ _ hx
      rw [Ideal.mem_span_singleton]
      obtain ⟨us, hus⟩ : IsUnit (algebraMap R Av s) := IsLocalization.map_units Av s
      by_cases hr0 : r = 0
      · subst hr0
        have hx0 : x * (us : Av) = 0 := by
          rw [hus]
          simpa using hxs
        exact ⟨0, by simpa using congrArg (· * (↑us⁻¹ : Av)) hx0⟩
      · have hr_le : v.intValuation r ≤ v.intValuation ϖ :=
          hϖ ▸ (v.intValuation_le_pow_iff_mem r 1).mpr (by simpa using hr_mem)
        let qF : F := algebraMap R F r / algebraMap R F ϖ
        have hq_mem : qF ∈ Av := by
          change qF ∈ v.valuationSubringAtPrime F
          rw [v.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
            map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]
          exact div_le_one_of_le₀ hr_le zero_le
        let q : Av := ⟨qF, hq_mem⟩
        have hr_eq : algebraMap R Av r = algebraMap R Av ϖ * q :=
          Subtype.ext (mul_div_cancel₀ (algebraMap R F r) hϖF).symm
        refine ⟨q * ↑us⁻¹, mul_right_cancel₀ us.ne_zero ?_⟩
        rw [hus, hxs, hr_eq, mul_assoc, mul_assoc, ← hus]
        change algebraMap R Av ϖ * q = algebraMap R Av ϖ * (q * ((↑us⁻¹ : Av) * ↑us))
        rw [Units.inv_mul, mul_one]
    · rw [Ideal.span_singleton_le_iff_mem,
        IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal,
        ← v.intValuation_lt_one_iff_mem, hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
  obtain ⟨k, u, ha_smul⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ_irr a.ne_zero
  obtain ⟨⟨r, s⟩, hus⟩ := IsLocalization.surj v.asIdeal.primeCompl (u : Av)
  have hs_not : (s : R) ∉ v.asIdeal := s.2
  have hr_not : r ∉ v.asIdeal := fun hr_in ↦ by
    have hmem_max : algebraMap R Av r ∈ IsLocalRing.maximalIdeal Av :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal r).mpr hr_in
    rw [← hus] at hmem_max
    have hu_mem : (u : Av) * algebraMap R Av s ∈ IsLocalRing.maximalIdeal Av := hmem_max
    have hs_mem : algebraMap R Av s ∈ IsLocalRing.maximalIdeal Av := by
      have hm := Ideal.mul_mem_left (IsLocalRing.maximalIdeal Av) (↑u⁻¹ : Av) hu_mem
      rwa [← mul_assoc, Units.inv_mul, one_mul] at hm
    exact hs_not ((IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal s).mp hs_mem)
  have hsF : algebraMap R F (s : R) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
      fun h0 ↦ hs_not (h0 ▸ v.asIdeal.zero_mem)
  have husF : (u : F) * algebraMap R F (s : R) = algebraMap R F r :=
    congrArg Subtype.val hus
  refine ⟨r, s, hr_not, hs_not, k, Units.ext ?_⟩
  simp only [primeComplFieldUnit, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
    Units.val_zpow_eq_zpow_val]
  have hu_div : (u : F) = algebraMap R F r * (algebraMap R F (s : R))⁻¹ := by
    rw [← husF, mul_inv_cancel_right₀ hsF]
  have hcoe_ϖ : ((algebraMap R Av ϖ : Av) : F) = algebraMap R F ϖ :=
    (IsScalarTower.algebraMap_apply R Av F ϖ).symm
  have ha_val : (a : F) = (u : F) * algebraMap R F ϖ ^ k := by
    simpa [Units.smul_def, Algebra.smul_def, hcoe_ϖ] using ha_smul
  rw [ha_val, hu_div]

/-- **Compatibility of `placeTameHom` with `MilnorKTheory.tameHom` on Adic Completions**:
for any Dedekind domain `R` with fraction field `F`, height-one prime `v` with finite residue
field `R ⧸ v.asIdeal`, and `z : MilnorKGroup F 2`, the local Bass–Tate tame residue of
`MilnorKGroup.map 2 (algebraMap F (v.adicCompletion F)) z` equals the image of
`placeTameHom R F v z` under `v.residueFieldEquivAdicCompletion`. -/
theorem tameHom_adicCompletion_eq_placeTameHom (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] (z : MilnorKGroup F 2) :
    MilnorKTheory.tameHom 𝒪[v.adicCompletion F] (v.adicCompletion F)
        (Multiplicative.ofAdd (MilnorKGroup.map 2 (algebraMap F (v.adicCompletion F)) z)) =
      Units.mapEquiv (v.residueFieldEquivAdicCompletion (K := F)).toMulEquiv
        (Additive.toMul (placeTameHom R F v z)) := by
  let Kv := v.adicCompletion F
  let resMap : (R ⧸ v.asIdeal)ˣ →* 𝓀[Kv]ˣ :=
    (Units.mapEquiv (v.residueFieldEquivAdicCompletion (K := F)).toMulEquiv).toMonoidHom
  let lhsHom : MilnorKGroup F 2 →+ Additive 𝓀[Kv]ˣ :=
    { toFun z' := Additive.ofMul
        (MilnorKTheory.tameHom 𝒪[Kv] Kv
          (Multiplicative.ofAdd (MilnorKGroup.map 2 (algebraMap F Kv) z')))
      map_zero' := by rw [map_zero, ofAdd_zero, map_one, ofMul_one]
      map_add' x y := by rw [map_add, ofAdd_add, map_mul, ofMul_mul] }
  let rhsHom : MilnorKGroup F 2 →+ Additive 𝓀[Kv]ˣ :=
    { toFun z' := Additive.ofMul (resMap (Additive.toMul (placeTameHom R F v z')))
      map_zero' := by rw [map_zero, toMul_zero, map_one, ofMul_one]
      map_add' x y := by rw [map_add, toMul_add, map_mul, ofMul_mul] }
  suffices hEq : lhsHom = rhsHom from
    congrArg Additive.toMul (DFunLike.congr_fun hEq z)
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  have hϖ0 : ϖ ≠ 0 := fun h0 ↦
    WithZero.coe_ne_zero ((Valuation.map_zero v.intValuation ▸ h0 ▸ hϖ).symm)
  have hϖF : algebraMap R F ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hϖ0
  let πF : Fˣ := Units.mk0 (algebraMap R F ϖ) hϖF
  let πKv : Kvˣ := Units.map (algebraMap F Kv : F →* Kv) πF
  have hπKv_unif : TauCeti.IsUniformizer Kv πKv := by
    rw [v.isUniformizer_iff_valued_eq_exp_neg_one (K := F)]
    exact (v.valuedAdicCompletion_eq_valuation' (algebraMap R F ϖ)).trans
      ((v.valuation_of_algebraMap ϖ).trans hϖ)
  obtain ⟨ϖKv, hϖKv_irr, hϖKv_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible Kv πKv).mp
    hπKv_unif
  have hϖKv_ne : algebraMap 𝒪[Kv] Kv ϖKv ≠ 0 := fun h0 ↦ πKv.ne_zero (hϖKv_coe.symm.trans h0)
  have hπKv_eq : πKv = Units.mk0 (algebraMap 𝒪[Kv] Kv ϖKv) hϖKv_ne :=
    Units.ext hϖKv_coe.symm
  have hunit_eq : ∀ {r : R} (hr : r ∉ v.asIdeal),
      ∃ uKv : 𝒪[Kv]ˣ,
        Units.map (algebraMap F Kv : F →* Kv) (primeComplFieldUnit F v hr) =
          Units.map (algebraMap 𝒪[Kv] Kv : 𝒪[Kv] →* Kv) uKv ∧
        Units.map (IsLocalRing.residue 𝒪[Kv] : 𝒪[Kv] →* 𝓀[Kv]) uKv =
          resMap (placeResidueUnit R v hr) := fun {r} hr ↦ by
    let rInt : 𝒪[Kv] := ⟨algebraMap R Kv r, v.algebraMap_mem_integer_adicCompletion (K := F) r⟩
    have hr_val : v.valuation F (algebraMap R F r) = 1 := by
      rw [v.valuation_of_algebraMap]
      exact v.intValuation_eq_one_iff.mpr hr
    have hr_isUnit : IsUnit rInt :=
      (TauCeti.isUnit_integer_adicCompletion_iff_valuation_eq_one R v
        (IsScalarTower.algebraMap_apply R F Kv r)).mpr hr_val
    refine ⟨hr_isUnit.unit, Units.ext ?_, Units.ext ?_⟩
    · change algebraMap F Kv (algebraMap R F r) = ((hr_isUnit.unit : 𝒪[Kv]) : Kv)
      rw [hr_isUnit.unit_spec]
      exact (IsScalarTower.algebraMap_apply R F Kv r).symm
    · change IsLocalRing.residue 𝒪[Kv] (hr_isUnit.unit : 𝒪[Kv]) =
        v.residueFieldEquivAdicCompletion (K := F) (Ideal.Quotient.mk v.asIdeal r)
      rw [hr_isUnit.unit_spec, v.residueFieldEquivAdicCompletion_apply_mk (K := F) r]
  have hgen_ur : ∀ {r₁ r₂ : R} (hr₁ : r₁ ∉ v.asIdeal) (hr₂ : r₂ ∉ v.asIdeal),
      lhsHom (symbol₂ (primeComplFieldUnit F v hr₁) (primeComplFieldUnit F v hr₂)) =
        rhsHom (symbol₂ (primeComplFieldUnit F v hr₁) (primeComplFieldUnit F v hr₂)) :=
    fun {r₁ r₂} hr₁ hr₂ ↦ by
      obtain ⟨u₁, hu₁, _⟩ := hunit_eq hr₁
      obtain ⟨u₂, hu₂, _⟩ := hunit_eq hr₂
      have hv₁ : v.valuation F (primeComplFieldUnit F v hr₁ : F) = 1 :=
        (v.valuation_of_algebraMap r₁).trans (v.intValuation_eq_one_iff.mpr hr₁)
      have hv₂ : v.valuation F (primeComplFieldUnit F v hr₂ : F) = 1 :=
        (v.valuation_of_algebraMap r₂).trans (v.intValuation_eq_one_iff.mpr hr₂)
      apply Additive.toMul.injective
      dsimp only [lhsHom, rhsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul]
      rw [MilnorKGroup.map_symbol₂, hu₁, hu₂, MilnorKTheory.tameHom_units_map,
        placeTameHom_symbol₂_of_valuation_eq_one R F v hv₁ hv₂, toMul_zero, map_one]
  have hgen_up : ∀ {r : R} (hr : r ∉ v.asIdeal),
      lhsHom (symbol₂ (primeComplFieldUnit F v hr) πF) =
        rhsHom (symbol₂ (primeComplFieldUnit F v hr) πF) := fun {r} hr ↦ by
    obtain ⟨u, hu, hres⟩ := hunit_eq hr
    apply Additive.toMul.injective
    dsimp only [lhsHom, rhsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul]
    rw [MilnorKGroup.map_symbol₂]
    change MilnorKTheory.tameHom 𝒪[Kv] Kv (Multiplicative.ofAdd
        (symbol₂ (Units.map (algebraMap F Kv : F →* Kv) (primeComplFieldUnit F v hr)) πKv)) = _
    rw [hu, hπKv_eq, MilnorKTheory.tameHom_unit_irreducible 𝒪[Kv] Kv u hϖKv_irr hϖKv_ne,
      show primeComplFieldUnit F v hr = Units.mk0 (algebraMap R F r) _ from rfl,
      (placeTameHom_unit_uniformizer R F v hr hϖ).1, toMul_ofMul, hres]
  have hgen_pp : lhsHom (symbol₂ πF πF) = rhsHom (symbol₂ πF πF) := by
    have h1_not : (1 : R) ∉ v.asIdeal := v.isPrime.one_notMem
    apply Additive.toMul.injective
    dsimp only [lhsHom, rhsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul]
    rw [MilnorKGroup.map_symbol₂]
    change MilnorKTheory.tameHom 𝒪[Kv] Kv (Multiplicative.ofAdd (symbol₂ πKv πKv)) = _
    rw [hπKv_eq, MilnorKTheory.tameHom_ofAdd_symbol₂,
      TauCeti.tameSymbol_irreducible_self 𝒪[Kv] Kv hϖKv_irr hϖKv_ne,
      (placeTameHom_unit_uniformizer R F v h1_not hϖ).2.2, toMul_ofMul]
    exact Units.ext (by simp [resMap])
  have hmul_l : ∀ x₁ x₂ y : Fˣ, symbol₂ (x₁ * x₂) y = symbol₂ x₁ y + symbol₂ x₂ y :=
    fun x₁ x₂ y ↦ Multiplicative.ofAdd.injective
      ((isSteinbergSymbol_ofAdd_symbol₂.map_mul_left x₁ x₂ y).trans (ofAdd_add _ _).symm)
  have hmul_r : ∀ x y₁ y₂ : Fˣ, symbol₂ x (y₁ * y₂) = symbol₂ x y₁ + symbol₂ x y₂ :=
    fun x y₁ y₂ ↦ Multiplicative.ofAdd.injective
      ((isSteinbergSymbol_ofAdd_symbol₂.map_mul_right x y₁ y₂).trans (ofAdd_add _ _).symm)
  have hinv_l : ∀ x y : Fˣ, symbol₂ x⁻¹ y = -symbol₂ x y := fun x y ↦
    Multiplicative.ofAdd.injective ((isSteinbergSymbol_ofAdd_symbol₂.map_inv_left x y).trans
      (ofAdd_neg _).symm)
  have hinv_r : ∀ x y : Fˣ, symbol₂ x y⁻¹ = -symbol₂ x y := fun x y ↦
    Multiplicative.ofAdd.injective ((isSteinbergSymbol_ofAdd_symbol₂.map_inv_right x y).trans
      (ofAdd_neg _).symm)
  have hgen_pu : ∀ {r : R} (hr : r ∉ v.asIdeal),
      lhsHom (symbol₂ πF (primeComplFieldUnit F v hr)) =
        rhsHom (symbol₂ πF (primeComplFieldUnit F v hr)) := fun {r} hr ↦ by
    rw [symbol₂_symm πF, map_neg, map_neg, hgen_up hr]
  have hright_π : ∀ b : Fˣ, lhsHom (symbol₂ πF b) = rhsHom (symbol₂ πF b) := fun b ↦ by
    obtain ⟨r, s, hr, hs, k, hb⟩ := exists_unit_decomp_at_prime v hϖ hϖF b
    rw [hb, hmul_r, hmul_r, hinv_r, symbol₂_zpow_right_eq_zsmul, map_add, map_add, map_neg,
      map_zsmul, map_add, map_add, map_neg, map_zsmul, hgen_pu hr, hgen_pu hs, hgen_pp]
  have hright_u : ∀ {r : R} (hr : r ∉ v.asIdeal) (b : Fˣ),
      lhsHom (symbol₂ (primeComplFieldUnit F v hr) b) =
        rhsHom (symbol₂ (primeComplFieldUnit F v hr) b) := fun {r} hr b ↦ by
    obtain ⟨r₂, s₂, hr₂, hs₂, k, hb⟩ := exists_unit_decomp_at_prime v hϖ hϖF b
    rw [hb, hmul_r, hmul_r, hinv_r, symbol₂_zpow_right_eq_zsmul, map_add, map_add, map_neg,
      map_zsmul, map_add, map_add, map_neg, map_zsmul, hgen_ur hr hr₂, hgen_ur hr hs₂, hgen_up hr]
  refine hom_ext_symbol₂ fun a b ↦ ?_
  obtain ⟨r₁, s₁, hr₁, hs₁, k₁, ha⟩ := exists_unit_decomp_at_prime v hϖ hϖF a
  rw [ha, hmul_l, hmul_l, hinv_l, symbol₂_zpow_left_eq_zsmul, map_add, map_add, map_neg, map_zsmul,
    map_add, map_add, map_neg, map_zsmul, hright_u hr₁ b, hright_u hs₁ b, hright_π b]

/-- For every prime `v ∉ primeDivisorsSet F ℓ` of a number field `F`, `ℓ` is coprime to the
residue characteristic `ringChar 𝓀[v.adicCompletion F]`. -/
theorem coprime_ringChar_adicCompletion_of_notMem {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primeDivisorsSet F ℓ) :
    ℓ.Coprime (ringChar 𝓀[v.adicCompletion F]) := by
  have hnot_dvd : ¬ (ringChar 𝓀[v.adicCompletion F] ∣ ℓ) := by
    rw [v.ringChar_residueField_adicCompletion_dvd_iff (K := F)]
    exact fun hmem ↦ hv (mem_primeDivisorsSet_iff.mpr hmem)
  exact hℓ.out.coprime_iff_not_dvd.mpr fun hdvd ↦ hnot_dvd <|
    ((Nat.prime_dvd_prime_iff_eq hℓ.out
      (CharP.prime_ringChar 𝓀[v.adicCompletion F])).mp hdvd) ▸ dvd_rfl

/-- **Global-to-Local Mod-`ℓⁿ` Galois Symbol Vanishing Outside `S`**: over any number field `F`,
odd prime `ℓ ≠ 2`, set `S ⊇ primeDivisorsSet F ℓ`, element `z ∈ tameKernel (𝓞 F) F S`, and finite
place `v ∉ S`, the local image of `z` in `MilnorKGroup (v.adicCompletion F) 2` has vanishing
mod-`ℓⁿ` Galois symbol at every level `n : ℕ`. -/
theorem local_galoisSymbolUnmod_eq_zero_of_mem_tameKernel {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    {z : MilnorKGroup F 2} (hz : z ∈ tameKernel (𝓞 F) F S)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (n : ℕ)
    (hmKv : IsUnit ((ℓ ^ n : ℕ) : v.adicCompletion F)) :
    galoisSymbolUnmod (v.adicCompletion F) (ℓ ^ n) hmKv
      (MilnorKGroup.map 2 (algebraMap F (v.adicCompletion F)) z) = 0 := by
  have _ : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hcop : ℓ.Coprime (ringChar 𝓀[v.adicCompletion F]) :=
    coprime_ringChar_adicCompletion_of_notMem (fun hm ↦ hv (hSℓ hm))
  have htame0 : placeTameHom (𝓞 F) F v z = 0 := (mem_tameKernel_iff.mp hz) v hv
  have hloc_tame : MilnorKTheory.tameHom 𝒪[v.adicCompletion F] (v.adicCompletion F)
      (Multiplicative.ofAdd (MilnorKGroup.map 2 (algebraMap F (v.adicCompletion F)) z)) = 1 := by
    rw [tameHom_adicCompletion_eq_placeTameHom (𝓞 F) F v z, htame0, toMul_zero, map_one]
  exact galoisSymbolUnmod_eq_zero_of_tameHom_eq_one ℓ hℓ2 hcop n hmKv hloc_tame

/-- **Global-to-Local `ℓ`-Adic Tate Symbol Vanishing Outside `S`**: over any number field `F`, odd
prime `ℓ ≠ 2`, set `S ⊇ primeDivisorsSet F ℓ`, element `z ∈ tameKernel (𝓞 F) F S`, and finite
place `v ∉ S`, the local image of `z` in `MilnorKGroup (v.adicCompletion F) 2` has vanishing
`ℓ`-adic Tate symbol. -/
theorem local_pAdicTateSymbol_eq_zero_of_mem_tameKernel {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    {z : MilnorKGroup F 2} (hz : z ∈ tameKernel (𝓞 F) F S)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    (hℓKv : IsUnit (ℓ : v.adicCompletion F)) :
    pAdicTateSymbol (v.adicCompletion F) ℓ hℓKv
      (MilnorKGroup.map 2 (algebraMap F (v.adicCompletion F)) z) = 0 := by
  have _ : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hcop : ℓ.Coprime (ringChar 𝓀[v.adicCompletion F]) :=
    coprime_ringChar_adicCompletion_of_notMem (fun hm ↦ hv (hSℓ hm))
  have htame0 : placeTameHom (𝓞 F) F v z = 0 := (mem_tameKernel_iff.mp hz) v hv
  have hloc_tame : MilnorKTheory.tameHom 𝒪[v.adicCompletion F] (v.adicCompletion F)
      (Multiplicative.ofAdd (MilnorKGroup.map 2 (algebraMap F (v.adicCompletion F)) z)) = 1 := by
    rw [tameHom_adicCompletion_eq_placeTameHom (𝓞 F) F v z, htame0, toMul_zero, map_one]
  exact pAdicTateSymbol_eq_zero_of_tameHom_eq_one ℓ hℓ2 hcop hℓKv hloc_tame

end LocalTameKernel

/-! ### 2. Tame Frobenius Weight Separation and Unconditional `ℓ`-Adic `H²` Inflation Injectivity -/

section PadicInflation

/-- **Frobenius Eigenvalue Separation in `ℤ_[ℓ]`**: for any nonarchimedean local field `K`, prime
`ℓ` coprime to `ringChar 𝓀[K]`, arithmetic Frobenius lift `σ ∈ G_K`, and integer weight `r ≠ 1`,
`localCyclotomicCharacter ℓ K σ ^ r` never equals `Nat.card 𝓀[K]` in `ℤ_[ℓ]`. -/
theorem frobenius_cyclotomic_zpow_ne_card_of_ne_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobeniusLift K σ) {r : ℤ} (hr : r ≠ 1) :
    ((localCyclotomicCharacter ℓ K σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ≠ (Nat.card 𝓀[K] : ℤ_[ℓ]) := by
  intro heq
  let u : ℤ_[ℓ]ˣ := localCyclotomicCharacter ℓ K σ
  have hfrob : (u : ℤ_[ℓ]) = (Nat.card 𝓀[K] : ℤ_[ℓ]) :=
    hσ.coe_localCyclotomicCharacter ℓ hcop
  have hu_eq : u ^ r = u := Units.ext (heq.trans hfrob.symm)
  have hu_sub : u ^ (r - 1) = 1 := by
    rw [zpow_sub, zpow_one, hu_eq, mul_inv_cancel]
  have hcard_gt : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hne0 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · lift -(r - 1) to ℕ using (by omega : 0 ≤ -(r - 1)) with k hk
    have hk_pos : 0 < k := by omega
    have hpow1 : u ^ (k : ℤ) = 1 := by
      have hk_eq : r - 1 = -(k : ℤ) := by omega
      rwa [hk_eq, zpow_neg, inv_eq_one] at hu_sub
    have hval1 : (Nat.card 𝓀[K] : ℤ_[ℓ]) ^ k = 1 := by
      have hc := congrArg (fun x : ℤ_[ℓ]ˣ ↦ (x : ℤ_[ℓ])) hpow1
      rwa [zpow_natCast, Units.val_pow_eq_pow_val, hfrob, Units.val_one] at hc
    have hnat1 : Nat.card 𝓀[K] ^ k = 1 := by exact_mod_cast hval1
    exact absurd hnat1 (one_lt_pow₀ hcard_gt hk_pos.ne').ne'
  · lift r - 1 to ℕ using hpos.le with k
    have hk_pos : 0 < k := by omega
    have hval1 : (Nat.card 𝓀[K] : ℤ_[ℓ]) ^ k = 1 := by
      have hc := congrArg (fun x : ℤ_[ℓ]ˣ ↦ (x : ℤ_[ℓ])) hu_sub
      rwa [zpow_natCast, Units.val_pow_eq_pow_val, hfrob, Units.val_one] at hc
    have hnat1 : Nat.card 𝓀[K] ^ k = 1 := by exact_mod_cast hval1
    exact absurd hnat1 (one_lt_pow₀ hcard_gt hk_pos.ne').ne'

/-- **Wild-Inertia Pro-`p_v` Vanishing into `ℤ_[ℓ]`**: for `ℓ` coprime to `ringChar 𝓀[K]`, every
continuous homomorphism `ψ : inertiaSubgroup K → ℤ_[ℓ]` vanishes on `wildInertiaSubgroup K`. -/
theorem wildInertia_hom_padicInt_eq_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) {ψ : inertiaSubgroup K → ℤ_[ℓ]} (hcont : Continuous ψ)
    (hmul : ∀ x y : inertiaSubgroup K, ψ (x * y) = ψ x + ψ y)
    {w : Field.absoluteGaloisGroup K} (hw : w ∈ wildInertiaSubgroup K) :
    ψ ⟨w, wildInertiaSubgroup_le_inertiaSubgroup K hw⟩ = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_zero]
  let p := ringChar 𝓀[K]
  have _ : CharP 𝓀[K] p := ringChar.charP 𝓀[K]
  have hproP : IsProP p (wildInertiaSubgroup K) := isProP_wildInertiaSubgroup K p
  let incl : wildInertiaSubgroup K →* inertiaSubgroup K :=
    Subgroup.inclusion (wildInertiaSubgroup_le_inertiaSubgroup K)
  have hincl_cont : Continuous incl :=
    continuous_subtype_val.subtype_mk fun x ↦ wildInertiaSubgroup_le_inertiaSubgroup K x.2
  have hψ1 : ψ 1 = 0 := by
    have h11 := hmul 1 1
    rw [mul_one] at h11
    exact add_left_cancel (h11.symm.trans (add_zero (ψ 1)).symm)
  let fn : wildInertiaSubgroup K →* Multiplicative (ZMod (ℓ ^ n)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (PadicInt.toZModPow n (ψ (incl x)))
      map_one' := by rw [map_one, hψ1, map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [map_mul, hmul, map_add, ofAdd_add] }
  have hfn_cont : Continuous fn :=
    (continuous_of_discreteTopology (f := (Multiplicative.ofAdd : ZMod (ℓ ^ n) → _))).comp
      ((PadicInt.continuous_toZModPow n).comp (hcont.comp hincl_cont))
  have hker_open : IsOpen (fn.ker : Set (wildInertiaSubgroup K)) :=
    (isOpen_discrete ({(1 : Multiplicative (ZMod (ℓ ^ n)))} : Set _)).preimage hfn_cont
  have hp_rng : IsPGroup p fn.range := hproP.isPGroup_range fn hker_open
  have hℓ_rng : IsPGroup ℓ fn.range :=
    (ZModModule.isPGroup_multiplicative (n := ℓ ^ n) (G := ZMod (ℓ ^ n))).of_pow.to_subgroup
      fn.range
  have instSubRng : Subsingleton fn.range := hℓ_rng.subsingleton_of_coprime hp_rng hcop
  have h1 : fn ⟨w, hw⟩ = 1 :=
    congrArg Subtype.val (instSubRng.elim (fn.rangeRestrict ⟨w, hw⟩) 1)
  exact Multiplicative.ofAdd.injective h1

/-- **Tame Frobenius Weight Vanishing on Local Inertia**: for `ℓ` coprime to `ringChar 𝓀[K]` and
weight `r ≠ 1`, any continuous homomorphism `ψ : inertiaSubgroup K → ℤ_[ℓ]` satisfying twisted
conjugation equivariance vanishes identically on `inertiaSubgroup K`. -/
theorem inertia_hom_padicInt_eq_zero_of_frobenius_weight {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) {r : ℤ} (hr : r ≠ 1)
    {ψ : inertiaSubgroup K → ℤ_[ℓ]} (hcont : Continuous ψ)
    (hmul : ∀ x y : inertiaSubgroup K, ψ (x * y) = ψ x + ψ y)
    (hequiv : ∀ (g : Field.absoluteGaloisGroup K) (τ : inertiaSubgroup K),
      ψ ⟨g * τ.1 * g⁻¹, (inertiaSubgroup_normal K).conj_mem τ.1 τ.2 g⟩ =
        ((localCyclotomicCharacter ℓ K g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ψ τ)
    (τ : inertiaSubgroup K) :
    ψ τ = 0 := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift K
  let q : ℕ := Nat.card 𝓀[K]
  let τ_conj : inertiaSubgroup K :=
    ⟨σ * τ.1 * σ⁻¹, (inertiaSubgroup_normal K).conj_mem τ.1 τ.2 σ⟩
  let w_elt : Field.absoluteGaloisGroup K := (σ * τ.1 * σ⁻¹) * (τ.1 ^ q)⁻¹
  have hw_wild : w_elt ∈ wildInertiaSubgroup K := by
    rw [← toTameQuotient_eq_one_iff]
    dsimp only [w_elt]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow,
      hσ.toTameQuotient_mul_toTameQuotient_mul_inv τ.2, mul_inv_cancel]
  have hψ1 : ψ 1 = 0 := by
    have h11 := hmul 1 1
    rw [mul_one] at h11
    exact add_left_cancel (h11.symm.trans (add_zero (ψ 1)).symm)
  have hψ_pow : ∀ k : ℕ, ψ (τ ^ k) = (k : ℤ_[ℓ]) * ψ τ := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, hψ1, Nat.cast_zero, zero_mul]
    | succ m ih => rw [pow_succ, hmul, ih, Nat.cast_succ, add_mul, one_mul]
  let w_in : inertiaSubgroup K := ⟨w_elt, wildInertiaSubgroup_le_inertiaSubgroup K hw_wild⟩
  have hw_prod : w_in * (τ ^ q) = τ_conj := by
    ext1
    change (σ * τ.1 * σ⁻¹) * (τ.1 ^ q)⁻¹ * (τ.1 ^ q) = σ * τ.1 * σ⁻¹
    exact inv_mul_cancel_right (σ * τ.1 * σ⁻¹) (τ.1 ^ q)
  have hψ_w : ψ w_in = 0 := wildInertia_hom_padicInt_eq_zero ℓ hcop hcont hmul hw_wild
  have hconj_eq_q : ψ τ_conj = (q : ℤ_[ℓ]) * ψ τ := by
    rw [← hw_prod, hmul, hψ_w, zero_add, hψ_pow q]
  have hconj_eq_r : ψ τ_conj = ((localCyclotomicCharacter ℓ K σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ψ τ :=
    hequiv σ τ
  have hdiff :
      (((localCyclotomicCharacter ℓ K σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - (q : ℤ_[ℓ])) * ψ τ = 0 := by
    rw [sub_mul, ← hconj_eq_r, ← hconj_eq_q, sub_self]
  have hne : ((localCyclotomicCharacter ℓ K σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - (q : ℤ_[ℓ]) ≠ 0 :=
    sub_ne_zero.mpr (frobenius_cyclotomic_zpow_ne_card_of_ne_one ℓ hcop hσ hr)
  exact (mul_eq_zero.mp hdiff).resolve_left hne

/-- Continuous surjective Galois restriction from `Field.absoluteGaloisGroup F` to
`Gal(↥(sSup (unramifiedGenSet F S))/F)`. -/
@[expose]
def sSupMk (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Field.absoluteGaloisGroup F →ₜ* Gal(↥(sSup (unramifiedGenSet F S))/F) :=
  ⟨(AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F S))).comp
      (show Field.absoluteGaloisGroup F →* Gal(AlgebraicClosure F/F) from MonoidHom.id _),
    InfiniteGalois.restrictNormalHom_continuous (sSup (unramifiedGenSet F S))⟩

/-- Evaluation of `sSupMk F S` as `AlgEquiv.restrictNormalHom`. -/
theorem sSupMk_apply (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (σ : Field.absoluteGaloisGroup F) :
    sSupMk F S σ =
      AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F S)) (σ : Gal(AlgebraicClosure F/F)) :=
  by rfl

/-- Surjectivity of `sSupMk F S`. -/
theorem surjective_sSupMk (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Surjective (sSupMk F S) :=
  AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)

/-- Compatibility of `sSupCyclotomicChar` with `sSupMk`. -/
@[scoped simp]
theorem sSupCyclotomicChar_mk (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    (σ : Field.absoluteGaloisGroup F) :
    sSupCyclotomicChar ℓ F S hSℓ (sSupMk F S σ) = localCyclotomicCharacter ℓ F σ :=
  sSupCyclotomicChar_restrictNormal ℓ F S hSℓ σ

private lemma restrictNormalHom_eq_one_iff_mem_fixing_dtf {F E : Type*} [Field F] [Field E]
    [Algebra F E] (M : IntermediateField F E) [Normal F M] (σ : Gal(E/F)) :
    AlgEquiv.restrictNormalHom M σ = 1 ↔ σ ∈ M.fixingSubgroup := by
  refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun h ↦ AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
  · have hc := AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩
    rw [show σ.restrictNormal M = 1 from h] at hc
    exact hc.symm
  · exact (AlgEquiv.restrictNormal_commutes σ M x).trans (h x)

private lemma isQuotientMap_of_surjective_continuous_compact_dtf {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y}
    (hsurj : Surjective f) (hf : Continuous f) : Topology.IsQuotientMap f := by
  rw [Topology.isQuotientMap_iff, Topology.isCoinducing_iff]
  refine ⟨fun s ↦ ⟨fun hpre ↦ ?_, fun hs ↦ hs.preimage hf⟩, hsurj⟩
  rw [← isClosed_compl_iff] at hpre ⊢
  rw [← Set.image_preimage_eq sᶜ hsurj]
  exact (hpre.isCompact.image hf).isClosed

private lemma exists_algLift_adicMap_dtf {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ g : AlgebraicClosure K →+* AlgebraicClosure L,
      g.comp (algebraMap K (AlgebraicClosure K)) = (algebraMap L (AlgebraicClosure L)).comp f ∧
      ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) σ (g x) =
          g (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
            (Field.absoluteGaloisGroup.map f σ) x) := by
  let _ : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  refine ⟨g.toRingHom, RingHom.ext fun c ↦ g.commutes c, fun σ x ↦ ?_⟩
  have hmap : Field.absoluteGaloisGroup.map f = Field.absoluteGaloisGroup.mapOfAlgebra K L := rfl
  rw [hmap]
  let σL : Gal(AlgebraicClosure L/L) := σ
  exact ((σL.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x).symm

private lemma isUnramifiedIn_iff_inertia_map_mem_fixing_dtf {F : Type u} [Field F] [NumberField F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]
    (v : HeightOneSpectrum (𝓞 F)) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal ↔
      ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F),
        (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ :
          Gal(AlgebraicClosure F/F)) ∈ E.fixingSubgroup := by
  have _ : NumberField E := NumberField.of_module_finite F E
  let Kv := v.adicCompletion F
  obtain ⟨gRing, hg_comm, hg_gal⟩ := exists_algLift_adicMap_dtf (algebraMap F Kv)
  let algLift : AlgebraicClosure F →ₐ[F] AlgebraicClosure Kv :=
    { gRing with
      commutes' := fun c ↦
        (RingHom.congr_fun hg_comm c).trans
          (IsScalarTower.algebraMap_apply F Kv (AlgebraicClosure Kv) c).symm }
  let φ : E →ₐ[F] AlgebraicClosure Kv := algLift.comp E.val
  obtain ⟨w, hw_lies, ψ, hψ_eq⟩ := TauCeti.exists_algHom_adicCompletion_eq E v φ
  have _ : w.asIdeal.LiesOver v.asIdeal := hw_lies
  let Ew := w.adicCompletion E
  let Lloc : IntermediateField Kv (AlgebraicClosure Kv) := ψ.fieldRange
  have _ : Module.Finite Kv Lloc := Module.Finite.equiv ψ.equivFieldRange.toLinearEquiv
  let _ : NormedField Lloc :=
    TauCeti.finiteIntermediateFieldNormedField Kv (AlgebraicClosure Kv) Lloc
  let _ : ValuativeRel Lloc :=
    TauCeti.finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) Lloc
  let _ : TopologicalSpace Lloc :=
    TauCeti.finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) Lloc
  have _ : IsNonarchimedeanLocalField Lloc :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) Lloc
  have _ : ValuativeExtension Kv Lloc :=
    TauCeti.finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) Lloc
  have _ : CharZero Kv :=
    ⟨fun a b h ↦ Nat.cast_injective (R := F) ((algebraMap F Kv).injective <| by
      rw [map_natCast, map_natCast]
      exact h)⟩
  have _ : Algebra.IsSeparable Kv Lloc := inferInstance
  have hfix_iff : ∀ σ : Field.absoluteGaloisGroup Kv,
      (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ : Gal(AlgebraicClosure F/F)) ∈
        E.fixingSubgroup ↔ σ ∈ Lloc.fixingSubgroup := fun σ ↦ by
    let σK : Gal(AlgebraicClosure Kv/Kv) := σ
    let σF : Gal(AlgebraicClosure F/F) := Field.absoluteGaloisGroup.map (algebraMap F Kv) σ
    refine ⟨fun hσE y ↦ ?_, fun hσL x ↦ ?_⟩
    · obtain ⟨z, hz⟩ := y.2
      change σK y.1 = y.1
      rw [← hz]
      classical
      let ψ' : Ew →ₐ[Kv] AlgebraicClosure Kv := σK.toAlgHom.comp ψ
      let wSub : {w' : HeightOneSpectrum (𝓞 E) // w'.asIdeal.LiesOver v.asIdeal} := ⟨w, hw_lies⟩
      have _ : Algebra.IsIntegral (𝓞 F) (𝓞 E) := Algebra.IsIntegral.tower_top ℤ
      have _ : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
      let evW : (Kv ⊗[F] E) →ₐ[Kv] Ew :=
        (Pi.evalAlgHom _ (fun w' : {w' : HeightOneSpectrum (𝓞 E) //
          w'.asIdeal.LiesOver v.asIdeal} ↦ w'.1.adicCompletion E) wSub).comp
          (v.adicCompletionSemilocalHom F (𝓞 E) E)
      obtain ⟨uTen, huTen⟩ := v.adicCompletionSemilocalHom_surjective (K := F) (B := 𝓞 E) (L := E)
        (Function.update (0 : ∀ w' : {w' : HeightOneSpectrum (𝓞 E) //
          w'.asIdeal.LiesOver v.asIdeal}, w'.1.adicCompletion E) wSub z)
      have hev_u : evW uTen = z := by
        change v.adicCompletionSemilocalHom F (𝓞 E) E uTen wSub = z
        rw [huTen, Function.update_self]
      have hcomp_eq : ψ.comp evW = ψ'.comp evW := by
        apply Algebra.TensorProduct.ext
        · ext
        · ext e
          change ψ (v.adicCompletionSemilocalHom F (𝓞 E) E (1 ⊗ₜ[F] e) wSub) =
            σK (ψ (v.adicCompletionSemilocalHom F (𝓞 E) E (1 ⊗ₜ[F] e) wSub))
          rw [v.adicCompletionSemilocalHom_tmul, map_one, one_mul, (hψ_eq e).symm]
          have hcomm : σK (algLift e.1) = algLift (σF e.1) := hg_gal σ e.1
          have hσEe : σF e.1 = e.1 := hσE e
          change φ e = σK (algLift e.1)
          rw [hcomm, hσEe]
          rfl
      have hz_eq := AlgHom.congr_fun hcomp_eq uTen
      change ψ (evW uTen) = σK (ψ (evW uTen)) at hz_eq
      rw [hev_u] at hz_eq
      exact hz_eq.symm
    · change σF x.1 = x.1
      have hψx : ψ (algebraMap E Ew x) = algLift x.1 := (hψ_eq x).symm
      have hfix_ψ : σK (ψ (algebraMap E Ew x)) = ψ (algebraMap E Ew x) :=
        hσL ⟨ψ (algebraMap E Ew x), ⟨algebraMap E Ew x, rfl⟩⟩
      rw [hψx] at hfix_ψ
      exact algLift.injective ((hg_gal σ x.1).symm.trans hfix_ψ)
  have hur_loc_iff : IsUnramified Kv Lloc ↔
      TauCeti.inertiaSubgroup Kv ≤ Lloc.fixingSubgroup :=
    (TauCeti.inertiaSubgroup_le_fixingSubgroup_iff Lloc).symm
  have hur_ew_iff : IsUnramified Kv Ew ↔ IsUnramified Kv Lloc := by
    let eqvL : Ew ≃ₐ[Kv] Lloc := ψ.equivFieldRange
    rw [TauCeti.isUnramified_iff_inertiaDegree_eq_finrank,
      TauCeti.isUnramified_iff_inertiaDegree_eq_finrank,
      TauCeti.inertiaDegree_eq_of_algEquiv Kv Ew Lloc eqvL,
      eqvL.toLinearEquiv.finrank_eq]
  have _ : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
  have _ : Algebra.IsIntegral (𝓞 F) (𝓞 E) := Algebra.IsIntegral.of_finite (𝓞 F) (𝓞 E)
  have hgoal_rhs : (∀ σ ∈ TauCeti.inertiaSubgroup Kv,
      (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ : Gal(AlgebraicClosure F/F)) ∈
        E.fixingSubgroup) ↔ TauCeti.inertiaSubgroup Kv ≤ Lloc.fixingSubgroup :=
    forall_congr' fun σ ↦ imp_congr_right fun _ ↦ hfix_iff σ
  rw [hgoal_rhs, ← hur_loc_iff, ← hur_ew_iff,
    TauCeti.isUnramified_iff_ramificationIndex_eq_one, ramificationIndex_adicCompletion v w,
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  refine ⟨fun hIn ↦ hIn w.asIdeal hw_lies, fun hw_ur Q _ hQ_lies ↦ ?_⟩
  have _ : Q.LiesOver v.asIdeal := hQ_lies
  let _ : MulSemiringAction Gal(E/F) (𝓞 E) :=
    IsIntegralClosure.MulSemiringAction (𝓞 F) F E (𝓞 E)
  have _ : IsGaloisGroup Gal(E/F) (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing Gal(E/F) (𝓞 F) (𝓞 E) F E
  rw [← Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q Gal(E/F)]
  exact hw_ur

private lemma sSupMk_inertia_eq_one {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    {σ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hσ : σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F)) :
    sSupMk F S (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ) = 1 := by
  let σG : Gal(AlgebraicClosure F/F) :=
    Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ
  change AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F S)) σG = 1
  rw [restrictNormalHom_eq_one_iff_mem_fixing_dtf]
  have heq : sSup (unramifiedGenSet F S) = ⨆ E : unramifiedGenSet F S, E.1 :=
    sSup_eq_iSup' (unramifiedGenSet F S)
  rw [heq, IntermediateField.fixingSubgroup_iSup, Subgroup.mem_iInf]
  intro E
  rcases mem_unramifiedGenSet_iff.mp E.2 with ⟨hfinE, hgalE, hurE⟩
  have _ : FiniteDimensional F E.1 := hfinE
  have _ : IsGalois F E.1 := hgalE
  exact (isUnramifiedIn_iff_inertia_map_mem_fixing_dtf E.1 v).mp (hurE v hv) σ hσ

/-- Continuous surjective Galois restriction across `S₁ ⊆ S₂` on `sSup (unramifiedGenSet F ·)`. -/
@[expose]
def sSupPlaceMonoHom {F : Type u} [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    Gal(↥(sSup (unramifiedGenSet F S₂))/F) →ₜ* Gal(↥(sSup (unramifiedGenSet F S₁))/F) :=
  let M₁ := sSup (unramifiedGenSet F S₁)
  let M₂ := sSup (unramifiedGenSet F S₂)
  have _ : Normal F (AlgebraicClosure F) := IsAlgClosure.normal F (AlgebraicClosure F)
  have hmono : M₁ ≤ M₂ :=
    sSup_le_sSup fun _ hE ↦
      let ⟨hf, hg, hu⟩ := mem_unramifiedGenSet_iff.mp hE
      mem_unramifiedGenSet_iff.mpr ⟨hf, hg, fun v hv₂ ↦ hu v (fun hv₁ ↦ hv₂ (hS hv₁))⟩
  let qMap : (Gal(AlgebraicClosure F/F) ⧸ M₂.fixingSubgroup) →ₜ*
      (Gal(AlgebraicClosure F/F) ⧸ M₁.fixingSubgroup) :=
    ⟨QuotientGroup.map M₂.fixingSubgroup M₁.fixingSubgroup (.id _)
        (fun _ hg ↦ IntermediateField.fixingSubgroup_antitone hmono hg),
      (QuotientGroup.isQuotientMap_mk M₂.fixingSubgroup).continuous_iff.mpr
        (QuotientGroup.continuous_mk (N := M₁.fixingSubgroup))⟩
  ((ContinuousMonoidHom.mk (quotientFixingSubgroupEquiv F (AlgebraicClosure F) M₁).toMonoidHom
      (quotientFixingSubgroupEquiv F (AlgebraicClosure F) M₁).continuous_toFun).comp qMap).comp
    ⟨(quotientFixingSubgroupEquiv F (AlgebraicClosure F) M₂).symm.toMonoidHom,
      (quotientFixingSubgroupEquiv F (AlgebraicClosure F) M₂).continuous_invFun⟩

/-- Compatibility of `sSupPlaceMonoHom` with `sSupMk`. -/
@[scoped simp]
theorem sSupPlaceMonoHom_mk {F : Type u} [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) (σ : Field.absoluteGaloisGroup F) :
    sSupPlaceMonoHom hS (sSupMk F S₂ σ) = sSupMk F S₁ σ := by
  have _ : Normal F (AlgebraicClosure F) := IsAlgClosure.normal F (AlgebraicClosure F)
  let σG : Gal(AlgebraicClosure F/F) := σ
  have hmono : sSup (unramifiedGenSet F S₁) ≤ sSup (unramifiedGenSet F S₂) :=
    sSup_le_sSup fun _ hE ↦
      let ⟨hf, hg, hu⟩ := mem_unramifiedGenSet_iff.mp hE
      mem_unramifiedGenSet_iff.mpr ⟨hf, hg, fun v hv₂ ↦ hu v (fun hv₁ ↦ hv₂ (hS hv₁))⟩
  change (quotientFixingSubgroupEquiv F (AlgebraicClosure F) (sSup (unramifiedGenSet F S₁)))
      (QuotientGroup.map (sSup (unramifiedGenSet F S₂)).fixingSubgroup
        (sSup (unramifiedGenSet F S₁)).fixingSubgroup (.id _)
        (fun _ hg ↦ IntermediateField.fixingSubgroup_antitone hmono hg)
        ((quotientFixingSubgroupEquiv F (AlgebraicClosure F) (sSup (unramifiedGenSet F S₂))).symm
          (AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F S₂)) σG))) =
    AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F S₁)) σG
  rw [quotientFixingSubgroupEquiv_symm_restrictNormalHom σG]
  exact quotientFixingSubgroupEquiv_mk σG

/-- Surjectivity of `sSupPlaceMonoHom`. -/
theorem surjective_sSupPlaceMonoHom {F : Type u} [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    Surjective (sSupPlaceMonoHom hS) := fun g₁ ↦ by
  obtain ⟨σ, rfl⟩ := surjective_sSupMk F S₁ g₁
  exact ⟨sSupMk F S₂ σ, sSupPlaceMonoHom_mk hS σ⟩

/-- Compatibility of `sSupCyclotomicChar` with `sSupPlaceMonoHom`. -/
theorem sSupCyclotomicChar_placeMonoHom {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primeDivisorsSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (g : Gal(↥(sSup (unramifiedGenSet F S₂))/F)) :
    sSupCyclotomicChar ℓ F S₁ hS₁ℓ (sSupPlaceMonoHom hS g) =
      sSupCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS) g := by
  obtain ⟨σ, rfl⟩ := surjective_sSupMk F S₂ g
  rw [sSupPlaceMonoHom_mk, sSupCyclotomicChar_mk, sSupCyclotomicChar_mk]

private def padicLineCoeffIdDtf {ℓ : ℕ} [Fact ℓ.Prime] {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    PadicTateLine χ₁ r →+ PadicTateLine χ₂ r where
  toFun x := ⟨x.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma continuous_padicLineCoeffIdDtf {ℓ : ℕ} [Fact ℓ.Prime] {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Continuous (padicLineCoeffIdDtf χ₁ χ₂ r) :=
  (PadicTateLine.isInducing_val χ₂ r).continuous_iff.mpr
    (PadicTateLine.isInducing_val χ₁ r).continuous

/-- Canonical `ℓ`-adic degree-`2` inflation map from `Gal(↥(sSup (unramifiedGenSet F S))/F)` to
`Field.absoluteGaloisGroup F` on `PadicTateLine` at any integer weight `r : ℤ`. -/
def sSupToAbsPadicLineH2 (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S) (r : ℤ) :
    H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
        (PadicTateLine (sSupCyclotomicChar ℓ F S hSℓ) r) →+
      H2 (Field.absoluteGaloisGroup F)
        (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) r) :=
  let χS := sSupCyclotomicChar ℓ F S hSℓ
  let χF := continuousLocalCyclotomicCharacter ℓ F
  explicitMap2 _ (PadicTateLine χS r) (Field.absoluteGaloisGroup F) (PadicTateLine χF r)
    (sSupMk F S) (padicLineCoeffIdDtf χS χF r) (continuous_padicLineCoeffIdDtf χS χF r)
    fun σ x ↦ by
      apply PadicTateLine.ext
      change ((charPow χS r (sSupMk F S σ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val =
        ((charPow χF r σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val
      rw [charPow_apply, charPow_apply, sSupCyclotomicChar_mk,
        continuousLocalCyclotomicCharacter_apply]

/-- Cocycle-level evaluation of `sSupToAbsPadicLineH2`. -/
theorem exists_rep_sSupToAbsPadicLineH2_mk (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S) (r : ℤ)
    (c : Z2 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F S hSℓ) r)) :
    ∃ c' : Z2 (Field.absoluteGaloisGroup F)
        (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) r),
      sSupToAbsPadicLineH2 ℓ hSℓ r (c : H2 _ _) = (c' : H2 _ _) ∧
      ∀ σ₁ σ₂ : Field.absoluteGaloisGroup F,
        (c'.1 (σ₁, σ₂)).val = (c.1 (sSupMk F S σ₁, sSupMk F S σ₂)).val := by
  dsimp only [sSupToAbsPadicLineH2]
  rw [explicitMap2_mk]
  refine ⟨_, rfl, fun σ₁ σ₂ ↦ ?_⟩
  rw [cocyclesMap2_apply]
  rfl

/-- Canonical `ℓ`-adic degree-`2` inflation homomorphism along `S₁ ⊆ S₂` on `PadicTateLine`. -/
def sSupEnlargePadicLineH2 (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primeDivisorsSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (r : ℤ) :
    H2 Gal(↥(sSup (unramifiedGenSet F S₁))/F)
        (PadicTateLine (sSupCyclotomicChar ℓ F S₁ hS₁ℓ) r) →+
      H2 Gal(↥(sSup (unramifiedGenSet F S₂))/F)
        (PadicTateLine (sSupCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)) r) :=
  let χ₁ := sSupCyclotomicChar ℓ F S₁ hS₁ℓ
  let χ₂ := sSupCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)
  explicitMap2 _ (PadicTateLine χ₁ r) _ (PadicTateLine χ₂ r)
    (sSupPlaceMonoHom hS) (padicLineCoeffIdDtf χ₁ χ₂ r)
    (continuous_padicLineCoeffIdDtf χ₁ χ₂ r) fun g x ↦ by
      apply PadicTateLine.ext
      change ((charPow χ₁ r (sSupPlaceMonoHom hS g) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val =
        ((charPow χ₂ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val
      rw [charPow_apply, charPow_apply, sSupCyclotomicChar_placeMonoHom]

/-- Cocycle-level evaluation of `sSupEnlargePadicLineH2`. -/
theorem exists_rep_sSupEnlargePadicLineH2_mk (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primeDivisorsSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (r : ℤ)
    (c : Z2 Gal(↥(sSup (unramifiedGenSet F S₁))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F S₁ hS₁ℓ) r)) :
    ∃ c' : Z2 Gal(↥(sSup (unramifiedGenSet F S₂))/F)
        (PadicTateLine (sSupCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)) r),
      sSupEnlargePadicLineH2 ℓ hS₁ℓ hS r (c : H2 _ _) = (c' : H2 _ _) ∧
      ∀ g₁ g₂ : Gal(↥(sSup (unramifiedGenSet F S₂))/F),
        (c'.1 (g₁, g₂)).val =
          (c.1 (sSupPlaceMonoHom hS g₁, sSupPlaceMonoHom hS g₂)).val := by
  dsimp only [sSupEnlargePadicLineH2]
  rw [explicitMap2_mk]
  refine ⟨_, rfl, fun g₁ g₂ ↦ ?_⟩
  rw [cocyclesMap2_apply]
  rfl

/-- Functorial factorization `sSupToAbsPadicLineH2 ∘ sSupEnlargePadicLineH2 = sSupToAbsPadicLineH2`.
-/
theorem sSupToAbsPadicLineH2_comp_enlarge (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primeDivisorsSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (r : ℤ) :
    (sSupToAbsPadicLineH2 ℓ (hS₁ℓ.trans hS) r).comp (sSupEnlargePadicLineH2 ℓ hS₁ℓ hS r) =
      sSupToAbsPadicLineH2 ℓ hS₁ℓ r := by
  refine AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦ ?_
  rw [AddMonoidHom.comp_apply]
  dsimp only [sSupToAbsPadicLineH2, sSupEnlargePadicLineH2]
  rw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨σ₁, σ₂⟩ ↦ ?_))
  rw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply,
    sSupPlaceMonoHom_mk, sSupPlaceMonoHom_mk]
  rfl

/-- **Unconditional Injectivity of `ℓ`-Adic `H²` Inflation into Absolute Galois Cohomology for All
Weights `r ≠ 1`**: for every prime `ℓ`, number field `F : Type u`, set `S ⊇ primeDivisorsSet F ℓ`,
and integer `r ≠ 1`, `sSupToAbsPadicLineH2 ℓ hSℓ r` is injective. -/
theorem injective_sSupToAbsPadicLineH2_of_ne_one (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primeDivisorsSet F ℓ ⊆ S) {r : ℤ} (hr : r ≠ 1) :
    Injective (sSupToAbsPadicLineH2 ℓ hSℓ r) := by
  let GS := Gal(↥(sSup (unramifiedGenSet F S))/F)
  let GF := Field.absoluteGaloisGroup F
  let MS := PadicTateLine (sSupCyclotomicChar ℓ F S hSℓ) r
  let MF := PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) r
  let π := sSupMk F S
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    let bconst : GS → MS := fun _ ↦ c.1 (1, 1)
    have hb_mem : d1 GS MS bconst ∈ B2 GS MS := mem_B2_iff.mpr ⟨bconst, continuous_const, rfl⟩
    let c₀ : Z2 GS MS := c - ⟨d1 GS MS bconst, B2_le_Z2 GS MS hb_mem⟩
    have hc_eq_c₀ : (c : H2 GS MS) = (c₀ : H2 GS MS) := by
      rw [H2pi_eq_iff]
      have hsub : (c : GS × GS → MS) - (c₀ : GS × GS → MS) = d1 GS MS bconst := by
        funext p
        apply PadicTateLine.ext
        change (c.1 p).val - ((c.1 p).val - (d1 GS MS bconst p).val) = (d1 GS MS bconst p).val
        ring
      rw [hsub]
      exact hb_mem
    have hc₀_one_fst : ∀ y : GS, c₀.1 (1, y) = 0 := fun y ↦ by
      change c.1 (1, y) - d1 GS MS bconst (1, y) = 0
      rw [map_one_fst_of_mem_Z2 c.2 y, d1_apply]
      dsimp only [bconst]
      rw [one_smul, sub_add_cancel, sub_self]
    have hc₀_one_snd : ∀ y : GS, c₀.1 (y, 1) = 0 := fun y ↦ by
      change c.1 (y, 1) - d1 GS MS bconst (y, 1) = 0
      rw [map_one_snd_of_mem_Z2 c.2 y, d1_apply]
      dsimp only [bconst]
      rw [sub_add_cancel, sub_self]
    have hx₀ : sSupToAbsPadicLineH2 ℓ hSℓ r (c₀ : H2 GS MS) = 0 := by
      rwa [← hc_eq_c₀]
    dsimp only [sSupToAbsPadicLineH2] at hx₀
    rw [explicitMap2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at hx₀
    obtain ⟨u, hu_cont, hu_cob⟩ := hx₀
    have hu_eq : ∀ g h : GF, g • u h - u (g * h) + u g = ⟨(c₀.1 (π g, π h)).val⟩ := fun g h ↦
      (hu_cob g h).trans <| by
        rw [cocyclesMap2_apply]
        rfl
    have hu_one : u 1 = 0 := by
      have h11 := hu_eq 1 1
      rw [one_smul, mul_one, sub_self, zero_add, map_one, hc₀_one_fst 1] at h11
      exact h11
    have hsmul_ker : ∀ {η : GF}, π η = 1 → ∀ m : MF, η • m = m := fun {η} hη m ↦ by
      apply PadicTateLine.ext
      change ((charPow (continuousLocalCyclotomicCharacter ℓ F) r η : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * m.val =
        m.val
      rw [charPow_apply, continuousLocalCyclotomicCharacter_apply,
        ← sSupCyclotomicChar_mk ℓ F S hSℓ, hη, map_one, one_zpow, Units.val_one, one_mul]
    have hu_mul_right : ∀ (g : GF) {η : GF}, π η = 1 → u (g * η) = u g + g • u η :=
      fun g {η} hη ↦ by
        have h := hu_eq g η
        rw [hη, hc₀_one_snd (π g)] at h
        have hv : (g • u η).val - (u (g * η)).val + (u g).val = 0 :=
          congrArg PadicTateLine.val h
        apply PadicTateLine.ext
        rw [PadicTateLine.val_add]
        linear_combination -hv
    have hu_ker_add : ∀ {η₁ η₂ : GF}, π η₁ = 1 → π η₂ = 1 → u (η₁ * η₂) = u η₁ + u η₂ :=
      fun {η₁ η₂} h₁ h₂ ↦ (hu_mul_right η₁ h₂).trans (by rw [hsmul_ker h₁])
    have hu_mul_left : ∀ {η : GF} (g : GF), π η = 1 → u (η * g) = u g + u η := fun {η} g hη ↦ by
      have h := hu_eq η g
      rw [hη, hc₀_one_fst (π g), hsmul_ker hη (u g)] at h
      have hv : (u g).val - (u (η * g)).val + (u η).val = 0 := congrArg PadicTateLine.val h
      apply PadicTateLine.ext
      rw [PadicTateLine.val_add]
      linear_combination -hv
    have hu_conj : ∀ (g : GF) {η : GF}, π η = 1 → u (g * η * g⁻¹) = g • u η := fun g {η} hη ↦ by
      have hconj_ker : π (g * η * g⁻¹) = 1 := by
        rw [map_mul, map_mul, hη, mul_one, map_inv, mul_inv_cancel]
      have h1 : u ((g * η * g⁻¹) * g) = u g + u (g * η * g⁻¹) := hu_mul_left g hconj_ker
      rw [inv_mul_cancel_right] at h1
      have h2 : u (g * η) = u g + g • u η := hu_mul_right g hη
      exact add_left_cancel (h1.symm.trans h2)
    have _ : IsGalois F (AlgebraicClosure F) :=
      { to_isSeparable := Algebra.IsSeparable.of_integral F _
        to_normal := { splits' := fun _ ↦ IsAlgClosed.splits _ } }
    let FS := sSup (unramifiedGenSet F S)
    have hnorm_FS_fix : FS.fixingSubgroup.Normal :=
      (InfiniteGalois.normal_iff_isGalois FS).mpr (isGalois_sSup_unramifiedGenSet F S)
    have hmem_fix_iff : ∀ g : Gal(AlgebraicClosure F/F),
        g ∈ FS.fixingSubgroup ↔ π (g : GF) = 1 := fun g ↦
      (restrictNormalHom_eq_one_iff_mem_fixing_dtf FS g).symm
    let K₀ : Subgroup Gal(AlgebraicClosure F/F) :=
      { carrier := {g : Gal(AlgebraicClosure F/F) | g ∈ FS.fixingSubgroup ∧ u (g : GF) = 0}
        one_mem' := ⟨FS.fixingSubgroup.one_mem, hu_one⟩
        mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦
          ⟨FS.fixingSubgroup.mul_mem hg₁.1 hg₂.1, by
            have hm := hu_ker_add ((hmem_fix_iff g₁).mp hg₁.1) ((hmem_fix_iff g₂).mp hg₂.1)
            rw [hg₁.2, hg₂.2, add_zero] at hm
            exact hm⟩
        inv_mem' := fun {g} hg ↦
          ⟨FS.fixingSubgroup.inv_mem hg.1, by
            have hinv_fix : g⁻¹ ∈ FS.fixingSubgroup := FS.fixingSubgroup.inv_mem hg.1
            let gF : GF := g
            let gInvF : GF := (g⁻¹ : Gal(AlgebraicClosure F/F))
            have hm : u (gInvF * gF) = u gInvF + u gF :=
              hu_ker_add ((hmem_fix_iff g⁻¹).mp hinv_fix) ((hmem_fix_iff g).mp hg.1)
            have hprod : gInvF * gF = (1 : GF) := inv_mul_cancel gF
            have hg0 : u gF = 0 := hg.2
            rw [hprod, hu_one, hg0, add_zero] at hm
            exact hm.symm⟩ }
    have hK₀_norm : K₀.Normal :=
      ⟨fun η hη g ↦
        ⟨hnorm_FS_fix.conj_mem η hη.1 g, by
          let gF : GF := g
          let ηF : GF := η
          have hc : u (gF * ηF * gF⁻¹) = gF • u ηF := hu_conj gF ((hmem_fix_iff η).mp hη.1)
          have hη0 : u ηF = 0 := hη.2
          rw [hη0, smul_zero] at hc
          exact hc⟩⟩
    have hK₀_closed : IsClosed (K₀ : Set Gal(AlgebraicClosure F/F)) :=
      (InfiniteGalois.fixingSubgroup_isClosed FS).inter
        ((isClosed_singleton (x := (0 : MF))).preimage hu_cont)
    have hinertia_K₀ : ∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ S →
        ∀ τ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F),
          (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ :
            Gal(AlgebraicClosure F/F)) ∈ K₀ := by
      intro v hv τ₀ hτ₀
      let Kv := v.adicCompletion F
      let ιv := Field.absoluteGaloisGroup.map (algebraMap F Kv)
      have hcop : ℓ.Coprime (ringChar 𝓀[Kv]) :=
        coprime_ringChar_adicCompletion_of_notMem (fun hm ↦ hv (hSℓ hm))
      have hker_in : ∀ τ : TauCeti.inertiaSubgroup Kv, π (ιv τ.1) = 1 :=
        fun τ ↦ sSupMk_inertia_eq_one hv τ.2
      let ψv : TauCeti.inertiaSubgroup Kv → ℤ_[ℓ] := fun τ ↦ (u (ιv τ.1)).val
      have hψv_cont : Continuous ψv :=
        (PadicTateLine.isInducing_val _ r).continuous.comp
          (hu_cont.comp (ιv.continuous.comp continuous_subtype_val))
      have hψv_mul : ∀ x y : TauCeti.inertiaSubgroup Kv, ψv (x * y) = ψv x + ψv y := fun x y ↦ by
        change (u (ιv (x.1 * y.1))).val = (u (ιv x.1)).val + (u (ιv y.1)).val
        rw [map_mul, hu_ker_add (hker_in x) (hker_in y), PadicTateLine.val_add]
      have hψv_equiv : ∀ (g : Field.absoluteGaloisGroup Kv) (τ : TauCeti.inertiaSubgroup Kv),
          ψv ⟨g * τ.1 * g⁻¹, (TauCeti.inertiaSubgroup_normal Kv).conj_mem τ.1 τ.2 g⟩ =
            ((localCyclotomicCharacter ℓ Kv g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ψv τ := fun g τ ↦ by
        change (u (ιv (g * τ.1 * g⁻¹))).val = _
        rw [map_mul, map_mul, map_inv, hu_conj (ιv g) (hker_in τ)]
        change ((charPow (continuousLocalCyclotomicCharacter ℓ F) r (ιv g) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
          (u (ιv τ.1)).val = _
        rw [charPow_apply, continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_map]
      have hψv_zero : ψv ⟨τ₀, hτ₀⟩ = 0 :=
        inertia_hom_padicInt_eq_zero_of_frobenius_weight ℓ hcop hr hψv_cont hψv_mul hψv_equiv
          ⟨τ₀, hτ₀⟩
      exact ⟨(hmem_fix_iff (ιv τ₀)).mpr (sSupMk_inertia_eq_one hv hτ₀),
        PadicTateLine.ext hψv_zero⟩
    let K₀Closed : ClosedSubgroup Gal(AlgebraicClosure F/F) := ⟨K₀, hK₀_closed⟩
    let L : IntermediateField F (AlgebraicClosure F) := IntermediateField.fixedField K₀
    have hL_fix : L.fixingSubgroup = K₀ := InfiniteGalois.fixingSubgroup_fixedField K₀Closed
    have hnormL : L.fixingSubgroup.Normal := by
      rw [hL_fix]
      exact hK₀_norm
    have _ : IsGalois F L := (InfiniteGalois.normal_iff_isGalois L).mp hnormL
    have hL_le_FS : L ≤ FS := by
      intro α hα
      let Eα : IntermediateField F (AlgebraicClosure F) :=
        L ⊓ (FiniteGaloisIntermediateField.adjoin F {α}).toIntermediateField
      have _ : FiniteDimensional F Eα := inferInstance
      have _ : IsGalois F Eα := inferInstance
      have hEα_le_L : Eα ≤ L := inf_le_left
      have hur_Eα : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
          Algebra.IsUnramifiedIn (𝓞 Eα) v.asIdeal := fun v hv ↦ by
        rw [isUnramifiedIn_iff_inertia_map_mem_fixing_dtf Eα v]
        intro τ hτ
        have hmem_K₀ : (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ :
            Gal(AlgebraicClosure F/F)) ∈ L.fixingSubgroup := by
          rw [hL_fix]
          exact hinertia_K₀ v hv τ hτ
        exact IntermediateField.fixingSubgroup_antitone hEα_le_L hmem_K₀
      have hEα_le_FS : Eα ≤ FS :=
        le_sSup (mem_unramifiedGenSet_iff.mpr ⟨inferInstance, inferInstance, hur_Eα⟩)
      exact hEα_le_FS ⟨hα, FiniteGaloisIntermediateField.subset_adjoin F {α} rfl⟩
    have hu_ker_zero : ∀ {η : GF}, π η = 1 → u η = 0 := fun {η} hη ↦ by
      have hmem_FS : (η : Gal(AlgebraicClosure F/F)) ∈ FS.fixingSubgroup :=
        (hmem_fix_iff η).mpr hη
      have hmem_L : (η : Gal(AlgebraicClosure F/F)) ∈ L.fixingSubgroup :=
        IntermediateField.fixingSubgroup_antitone hL_le_FS hmem_FS
      rw [hL_fix] at hmem_L
      exact hmem_L.2
    have hu_const_fibers : ∀ {g₁ g₂ : GF}, π g₁ = π g₂ → u g₁ = u g₂ := fun {g₁ g₂} hπ ↦ by
      have hker : π (g₁⁻¹ * g₂) = 1 := by rw [map_mul, map_inv, hπ, inv_mul_cancel]
      have hm := hu_mul_right g₁ hker
      rw [mul_inv_cancel_left, hu_ker_zero hker, smul_zero, add_zero] at hm
      exact hm.symm
    let sec : GS → GF := fun y ↦ Classical.choose (surjective_sSupMk F S y)
    have hsec : ∀ y : GS, π (sec y) = y :=
      fun y ↦ Classical.choose_spec (surjective_sSupMk F S y)
    let uBar : GS → MS := fun y ↦ ⟨(u (sec y)).val⟩
    have huBar_mk : ∀ g : GF, uBar (π g) = ⟨(u g).val⟩ := fun g ↦ by
      apply PadicTateLine.ext
      change (u (sec (π g))).val = (u g).val
      exact congrArg PadicTateLine.val (hu_const_fibers (hsec (π g)))
    have _ : CompactSpace GF := inferInstanceAs (CompactSpace Gal(AlgebraicClosure F/F))
    have _ : T2Space GS := krullTopology_t2
    have hquot : Topology.IsQuotientMap π :=
      isQuotientMap_of_surjective_continuous_compact_dtf (surjective_sSupMk F S) π.continuous
    have huBar_cont : Continuous uBar := by
      rw [hquot.continuous_iff]
      have hcomp_eq : uBar ∘ π = fun g : GF ↦ (⟨(u g).val⟩ : MS) := funext huBar_mk
      rw [hcomp_eq]
      exact (PadicTateLine.isInducing_val _ r).continuous_iff.mpr
        ((PadicTateLine.isInducing_val
          (continuousLocalCyclotomicCharacter ℓ F) r).continuous.comp hu_cont)
    rw [hc_eq_c₀, H2pi_eq_zero_iff, mem_B2_iff']
    refine ⟨uBar, huBar_cont, fun y₁ y₂ ↦ ?_⟩
    obtain ⟨g₁, rfl⟩ := surjective_sSupMk F S y₁
    obtain ⟨g₂, rfl⟩ := surjective_sSupMk F S y₂
    apply PadicTateLine.ext
    have hcob := congrArg PadicTateLine.val (hu_eq g₁ g₂)
    rw [← map_mul π g₁ g₂, huBar_mk g₁, huBar_mk g₂, huBar_mk (g₁ * g₂)]
    change ((charPow (sSupCyclotomicChar ℓ F S hSℓ) r (π g₁) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
        (u g₂).val - (u (g₁ * g₂)).val + (u g₁).val = (c₀.1 (π g₁, π g₂)).val
    rw [charPow_apply, sSupCyclotomicChar_mk, ← continuousLocalCyclotomicCharacter_apply,
      ← charPow_apply]
    exact hcob

/-- **Unconditional Injectivity of `ℓ`-Adic `H²` Inflation Along `S₁ ⊆ S₂` (`r ≠ 1`)**. -/
theorem injective_sSupEnlargePadicLineH2_of_ne_one (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primeDivisorsSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {r : ℤ} (hr : r ≠ 1) :
    Injective (sSupEnlargePadicLineH2 ℓ hS₁ℓ hS r) := by
  refine Function.Injective.of_comp (f := sSupToAbsPadicLineH2 ℓ (hS₁ℓ.trans hS) r) ?_
  change Injective
    ((sSupToAbsPadicLineH2 ℓ (hS₁ℓ.trans hS) r).comp (sSupEnlargePadicLineH2 ℓ hS₁ℓ hS r))
  rw [sSupToAbsPadicLineH2_comp_enlarge]
  exact injective_sSupToAbsPadicLineH2_of_ne_one ℓ hS₁ℓ hr

/-- **Finiteness Descent Along `S`-Enlargement (`r ≠ 1`)**: if `H²(G_{F, S₂}, ℤ_ℓ(r))` is finite
for `S₂ ⊇ S₁ ⊇ primeDivisorsSet F ℓ` and `r ≠ 1`, then `H²(G_{F, S₁}, ℤ_ℓ(r))` is finite. -/
theorem finite_sSupPadicLineH2_of_enlarge_of_ne_one (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primeDivisorsSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {r : ℤ} (hr : r ≠ 1)
    (hfin : Finite (H2 Gal(↥(sSup (unramifiedGenSet F S₂))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)) r))) :
    Finite (H2 Gal(↥(sSup (unramifiedGenSet F S₁))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F S₁ hS₁ℓ) r)) :=
  @Finite.of_injective _ _ hfin (sSupEnlargePadicLineH2 ℓ hS₁ℓ hS r)
    (injective_sSupEnlargePadicLineH2_of_ne_one ℓ hS₁ℓ hS hr)

/-- **Weight `r = 1` Sharpness via the `ℓ`-Adic Tame Character**: at every finite prime
`v ∉ primeDivisorsSet F ℓ`, `F_v` admits a surjective continuous weight-`1` Frobenius-equivariant
homomorphism `inertiaSubgroup (v.adicCompletion F) → ℤ_[ℓ]`. -/
theorem exists_surjective_globalPlace_inertia_hom_of_weight_one (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primeDivisorsSet F ℓ) :
    ∃ ψ : TauCeti.inertiaSubgroup (v.adicCompletion F) → ℤ_[ℓ],
      Continuous ψ ∧
      (∀ x y : TauCeti.inertiaSubgroup (v.adicCompletion F), ψ (x * y) = ψ x + ψ y) ∧
      (∀ (g : Field.absoluteGaloisGroup (v.adicCompletion F))
          (τ : TauCeti.inertiaSubgroup (v.adicCompletion F)),
        ψ ⟨g * τ.1 * g⁻¹,
            (TauCeti.inertiaSubgroup_normal (v.adicCompletion F)).conj_mem τ.1 τ.2 g⟩ =
          ((localCyclotomicCharacter ℓ (v.adicCompletion F) g ^ (1 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
            ψ τ) ∧
      Surjective ψ ∧
      ∃ τ : TauCeti.inertiaSubgroup (v.adicCompletion F), ψ τ ≠ 0 := by
  let K := v.adicCompletion F
  have hcop : ℓ.Coprime (ringChar 𝓀[K]) := coprime_ringChar_adicCompletion_of_notMem hv
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have _ : ∀ n : ℕ, HasEnoughRootsOfUnity (AlgebraicClosure K) (ℓ ^ n) :=
    fun n ↦ hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K (hcop.pow_left n)
  obtain ⟨eLin⟩ := TauCeti.PadicTateTwist.nonempty_linearEquiv ℓ (AlgebraicClosure K)
  have he_symm_cont : Continuous eLin.symm := by
    have hfun : (eLin.symm : ℤ_[ℓ] → TauCeti.PadicTateTwist ℓ (AlgebraicClosure K)) =
        fun a : ℤ_[ℓ] ↦ a • eLin.symm 1 :=
      funext fun a ↦ by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hfun]
    exact continuous_id.smul continuous_const
  let eHomeo := he_symm_cont.homeoOfEquivCompactToT2 (f := eLin.symm.toEquiv)
  have he_cont : Continuous (eLin : TauCeti.PadicTateTwist ℓ (AlgebraicClosure K) → ℤ_[ℓ]) :=
    eHomeo.continuous_invFun
  let tChar := TauCeti.inertiaPadicTameCharacter K hcop
  let ψ : TauCeti.inertiaSubgroup K → ℤ_[ℓ] := fun τ ↦ eLin (Multiplicative.toAdd (tChar τ))
  have hψ_cont : Continuous ψ := he_cont.comp (continuous_toAdd.comp tChar.continuous)
  have hψ_mul : ∀ x y : TauCeti.inertiaSubgroup K, ψ (x * y) = ψ x + ψ y := fun x y ↦ by
    dsimp only [ψ]
    rw [map_mul, toAdd_mul, map_add]
  have hψ_equiv : ∀ (g : Field.absoluteGaloisGroup K) (τ : TauCeti.inertiaSubgroup K),
      ψ ⟨g * τ.1 * g⁻¹, (TauCeti.inertiaSubgroup_normal K).conj_mem τ.1 τ.2 g⟩ =
        ((localCyclotomicCharacter ℓ K g ^ (1 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ψ τ := fun g τ ↦ by
    let gGal : Gal(AlgebraicClosure K/K) := g
    let τGal : Gal(AlgebraicClosure K/K) := τ.1
    have hτGal : τGal ∈ TauCeti.inertiaSubgroup K := τ.2
    have hconj := TauCeti.inertiaPadicTameCharacter_conj (K := K) (hℓ := hcop) gGal hτGal
    have hsub_eq :
        (⟨g * τ.1 * g⁻¹, (TauCeti.inertiaSubgroup_normal K).conj_mem τ.1 τ.2 g⟩ :
          TauCeti.inertiaSubgroup K) =
        ⟨gGal * τGal * gGal⁻¹, (TauCeti.inertiaSubgroup_normal K).conj_mem τGal hτGal gGal⟩ :=
      Subtype.ext rfl
    have hτ_eq : τ = ⟨τGal, hτGal⟩ := Subtype.ext rfl
    dsimp only [ψ, tChar]
    rw [hsub_eq, hconj, ← hτ_eq, toAdd_ofAdd,
      TauCeti.PadicTateTwist.galoisRepresentation_apply_eq_smul,
      eLin.map_smul, smul_eq_mul, zpow_one, localCyclotomicCharacter_apply]
  have hψ_surj : Surjective ψ :=
    eLin.surjective.comp (Multiplicative.toAdd.surjective.comp
      (TauCeti.inertiaPadicTameCharacter_surjective K hcop))
  obtain ⟨τ₁, hτ₁⟩ := hψ_surj (1 : ℤ_[ℓ])
  exact ⟨ψ, hψ_cont, hψ_mul, hψ_equiv, hψ_surj, τ₁, hτ₁ ▸ one_ne_zero⟩

end PadicInflation

end PaperLib.NumberTheory.Iwasawa.DedekindTameFiniteness
