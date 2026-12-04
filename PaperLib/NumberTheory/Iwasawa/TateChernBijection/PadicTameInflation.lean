/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Tame.PadicCharacter
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Topology.Compactness.Compact
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.IsGaloisGroup.Dedekind
import TauCeti.RingTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Tame Frobenius Weight Separation and Unconditional $\ell$-Adic $H^2$ Inflation Injectivity

For an algebraic number field $F$, a rational prime $\ell$, and a set of height-one primes
$S \supseteq S_\ell$ of $\mathcal{O}_F$, finite-level mod-$\ell^n$ Galois cohomology inflation
$H^2(G_{F, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(2)) \to H^2(G_F, (\mathbb{Z}/\ell^n\mathbb{Z})(2))$
fails to be injective whenever local residue cardinalities satisfy $q_v \equiv 1 \pmod{\ell}$ or
the $S$-class group of $F(\mu_{\ell^n})$ carries nontrivial $\ell$-torsion, while the naive map into
$\varprojlim_n H^2(G_F, (\mathbb{Z}/\ell^n\mathbb{Z})(2))$ encounters Jannsen's derived-limit term
${\varprojlim}^1_n H^1(G_F, (\mathbb{Z}/\ell^n\mathbb{Z})(2))$. Working directly in continuous
$\ell$-adic Galois cohomology on `PadicTateLine`, this module proves unconditionally from standard
Lean axioms alone:

1. **Wild-inertia pro-$p_v$ vanishing & Iwasawa tame Frobenius weight separation**: for any
   nonarchimedean local field $K$, prime $\ell$ coprime to $\mathrm{char}(\kappa_K)$, arithmetic
   Frobenius lift $\sigma \in G_K$, and integer weight $r \ne 1$, the twisted Frobenius eigenvalue
   $\chi_{\mathrm{cyc}, \ell}(\sigma)^r$ never equals $\#\kappa_K$ in torsion-free
   $\mathbb{Z}_\ell$.
   Every continuous homomorphism $\psi : I_K \to \mathbb{Z}_\ell$ vanishes on wild inertia $P_K$,
   and if $\psi(g \tau g^{-1}) = \chi_{\mathrm{cyc}, \ell}(g)^r \psi(\tau)$ with $r \ne 1$, then
   $\psi = 0$ identically on $I_K$ via Iwasawa's tame relation
   $\sigma \tau \sigma^{-1} \equiv \tau^q \pmod{P_K}$.
2. **Unconditional $\ell$-adic $H^2$ inflation injectivity for all weights $r \ne 1$**: for every
   prime $\ell$, every universe-polymorphic number field `F : Type*`, every
   $S_\ell \subseteq S_1 \subseteq S_2$, and every integer $r \ne 1$, both inflation homomorphisms
   `sRamifiedToAbsPadicLineH2`
   ($H^2(G_{F, S}, \mathbb{Z}_\ell(r)) \to H^2(G_F, \mathbb{Z}_\ell(r))$)
   and `sRamifiedEnlargePadicLineH2`
   ($H^2(G_{F, S_1}, \mathbb{Z}_\ell(r)) \to H^2(G_{F, S_2}, \mathbb{Z}_\ell(r))$) are
   unconditionally injective, transferring finiteness and Lagrange `Nat.card` divisibility from
   $S_2$ down to $S_1$.
3. **Weight $r = 1$ sharpness**: at weight $r = 1$, `TauCeti.inertiaPadicTameCharacter` furnishes a
   surjective continuous weight-$1$ Frobenius-equivariant homomorphism
   $I_K \twoheadrightarrow \mathbb{Z}_\ell$ whenever $\ell \nmid \mathrm{char}(\kappa_K)$, proving
   that the weight hypothesis $r \ne 1$ is sharp.

## Main declarations

* `Iwasawa.TateChernBijection.frobenius_cyclotomic_zpow_ne_card_of_ne_one`,
  `Iwasawa.TateChernBijection.wildInertia_hom_padicInt_eq_zero`,
  `Iwasawa.TateChernBijection.inertia_hom_padicInt_eq_zero_of_frobenius_weight`.
* `Iwasawa.TateChernBijection.sPrimesAboveSet`,
  `Iwasawa.TateChernBijection.sRamifiedMaximalField`,
  `Iwasawa.TateChernBijection.sRamifiedGaloisGroup`,
  `Iwasawa.TateChernBijection.sRamifiedCyclotomicChar`,
  `Iwasawa.TateChernBijection.sRamifiedPlaceMonoHom`,
  `Iwasawa.TateChernBijection.sRamifiedToAbsPadicLineH2`,
  `Iwasawa.TateChernBijection.sRamifiedEnlargePadicLineH2`,
  `Iwasawa.TateChernBijection.injective_sRamifiedToAbsPadicLineH2_of_ne_one`,
  `Iwasawa.TateChernBijection.injective_sRamifiedEnlargePadicLineH2_of_ne_one`,
  `Iwasawa.TateChernBijection.finite_sRamifiedPadicLineH2_of_enlarge_of_ne_one`,
  `Iwasawa.TateChernBijection.dvd_natCard_sRamifiedPadicLineH2_of_enlarge_of_ne_one`.
* `Iwasawa.TateChernBijection.frobenius_cyclotomic_zpow_one_eq_card`,
  `Iwasawa.TateChernBijection.exists_surjective_inertia_hom_padicInt_of_weight_one`,
  `Iwasawa.TateChernBijection.exists_surjective_globalPlace_inertia_hom_of_weight_one`.

## References

* K. Iwasawa, *On Galois groups of local fields*, Trans. Amer. Math. Soc. **80** (1955), 448--469.
* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257--274.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251--295.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207--245.
-/

public section

open PaperLib.NumberTheory.Iwasawa

noncomputable section

open PaperLib

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open scoped NumberField Topology AdicCompletionExtension TensorProduct

namespace PaperLib.Iwasawa.TateChernBijection

section ScopedPadicTateLineInstances

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)

/-- Scoped additive group structure on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instAddCommGroupPadicTateLine : AddCommGroup (PadicTateLine χ r) :=
  PadicTateLine.instAddCommGroup χ r

/-- Scoped `ℤ_[ℓ]`-scalar multiplication on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instSMulPadicIntPadicTateLine : SMul ℤ_[ℓ] (PadicTateLine χ r) :=
  PadicTateLine.instSMulPadicInt χ r

/-- Scoped `ℤ_[ℓ]`-module structure on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instModulePadicIntPadicTateLine : Module ℤ_[ℓ] (PadicTateLine χ r) :=
  PadicTateLine.instModulePadicInt χ r

/-- Scoped pro-`ℓ` topology on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instTopologicalSpacePadicTateLine : TopologicalSpace (PadicTateLine χ r) :=
  PadicTateLine.instTopologicalSpace χ r

/-- Scoped Hausdorff separation on `PadicTateLine χ r`. -/
scoped instance instT2SpacePadicTateLine : T2Space (PadicTateLine χ r) :=
  PadicTateLine.instT2Space χ r

/-- Scoped profinite compactness on `PadicTateLine χ r`. -/
scoped instance instCompactSpacePadicTateLine : CompactSpace (PadicTateLine χ r) :=
  PadicTateLine.instCompactSpace χ r

/-- Scoped topological additive group structure on `PadicTateLine χ r`. -/
scoped instance instIsTopologicalAddGroupPadicTateLine :
    IsTopologicalAddGroup (PadicTateLine χ r) :=
  PadicTateLine.instIsTopologicalAddGroup χ r

/-- Scoped joint continuity of `ℤ_[ℓ]`-scalar multiplication on `PadicTateLine χ r`. -/
scoped instance instContinuousSMulPadicIntPadicTateLine :
    ContinuousSMul ℤ_[ℓ] (PadicTateLine χ r) :=
  PadicTateLine.instContinuousSMulPadicInt χ r

/-- Scoped twisted `G`-action on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instSMulGPadicTateLine : SMul G (PadicTateLine χ r) :=
  PadicTateLine.instSMulG χ r

/-- Scoped distributive `G`-action on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instDistribMulActionGPadicTateLine : DistribMulAction G (PadicTateLine χ r) :=
  PadicTateLine.instDistribMulActionG χ r

/-- Scoped commutativity of the `G`-action and `ℤ_[ℓ]`-scalars on `PadicTateLine χ r`. -/
scoped instance instSMulCommClassGPadicIntPadicTateLine :
    SMulCommClass G ℤ_[ℓ] (PadicTateLine χ r) :=
  PadicTateLine.instSMulCommClassGPadicInt χ r

/-- Scoped joint continuity of the `G`-action on `PadicTateLine χ r`. -/
scoped instance instContinuousSMulGPadicTateLine : ContinuousSMul G (PadicTateLine χ r) :=
  PadicTateLine.instContinuousSMulG χ r

end ScopedPadicTateLineInstances

/-! ### 1. Wild-Inertia Pro-$p_v$ Triviality and Tame Frobenius Weight Vanishing -/

section LocalTameFrobeniusWeight

/-- **Frobenius eigenvalue separation in $\mathbb{Z}_\ell$**
(`\label{prop:tcb_frobenius_weight_vanishing}`): for any nonarchimedean local field $K$, prime
$\ell$ coprime to $\mathrm{char}(\kappa_K)$, arithmetic Frobenius lift $\sigma \in G_K$, and
integer weight $r \ne 1$, the twisted Frobenius eigenvalue $\chi_{\mathrm{cyc}, \ell}(\sigma)^r$
never equals $\#\kappa_K$ in $\mathbb{Z}_\ell$. -/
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

/-- **Wild-inertia pro-$p_v$ vanishing into $\mathbb{Z}_\ell$**
(`\label{prop:tcb_frobenius_weight_vanishing}`): for any prime $\ell$ coprime to
$\mathrm{char}(\kappa_K)$, every continuous homomorphism $\psi : I_K \to \mathbb{Z}_\ell$ vanishes
on the wild inertia subgroup $P_K \le I_K$. -/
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
  have instCharP : CharP 𝓀[K] p := ringChar.charP 𝓀[K]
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

/-- **Tame Frobenius weight vanishing on local inertia**
(`\label{prop:tcb_frobenius_weight_vanishing}`): if $\ell$ is coprime to $\mathrm{char}(\kappa_K)$
and $\psi : I_K \to \mathbb{Z}_\ell$ is a continuous homomorphism satisfying
$\psi(g \tau g^{-1}) = \chi_{\mathrm{cyc}, \ell}(g)^r \psi(\tau)$ for all $g \in G_K$,
$\tau \in I_K$ and some integer weight $r \ne 1$, then $\psi = 0$ identically on $I_K$. -/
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
  have hψ_pow : ∀ k : ℕ, ψ (τ ^ k) = (k : ℤ_[ℓ]) * ψ τ := by
    intro k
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

end LocalTameFrobeniusWeight

/-! ### 2. $S$-Ramified Galois Groups and Unconditional $\ell$-Adic $H^2$ Inflation Injectivity -/

section GlobalPadicInflationInjectivity

private theorem isUnramifiedIn_of_radical_unit {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {m : ℕ} (hm : m ≠ 0) {x : L} {u : (𝓞 K)ˣ}
    (hx : x ^ m = algebraMap K L (u : K)) (hadj : Algebra.adjoin K {x} = ⊤)
    {p : Ideal (𝓞 K)} (hpm : (m : 𝓞 K) ∉ p) : Algebra.IsUnramifiedIn (𝓞 L) p := by
  let xO : 𝓞 L := ⟨x, (IsIntegral.pow_iff (Nat.pos_of_ne_zero hm)).mp
    (hx ▸ (u : 𝓞 K).isIntegral_coe.map (Algebra.ofId K L))⟩
  have hxO_pow : xO ^ m = algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K) := RingOfIntegers.ext hx
  have hdiff_mul := natCast_mul_mem_differentIdeal_of_pow_eq (A := 𝓞 K) (K := K) (L := L)
    (B := 𝓞 L) (x := xO) hadj hxO_pow
  have hdiff_m : (m : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    have hprod := Ideal.mul_mem_right (algebraMap (𝓞 K) (𝓞 L) ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) _ hdiff_mul
    rwa [mul_assoc, ← map_mul, Units.mul_inv u, map_one, mul_one] at hprod
  intro Q hQp hQlies
  have instQp : Q.IsPrime := hQp
  have instQl : Q.LiesOver p := hQlies
  by_contra hQram
  have hm_Q : (m : 𝓞 L) ∈ Q := Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQram) hdiff_m
  exact hpm (instQl.over ▸ Ideal.mem_comap.mpr (by simpa using hm_Q))

private theorem adjoin_coe_eq_top_of_adjoin_simple {K L : Type*} [Field K] [Field L] [Algebra K L]
    (z : L) [Algebra.IsAlgebraic K (IntermediateField.adjoin K {z})] :
    Algebra.adjoin K {(⟨z, IntermediateField.mem_adjoin_simple_self K z⟩ :
      IntermediateField.adjoin K {z})} = ⊤ := by
  let E := IntermediateField.adjoin K {z}
  let zE : E := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  have hfield : IntermediateField.adjoin K {zE} = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hxmap : x.1 ∈ (IntermediateField.adjoin K {zE}).map E.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact x.2
    rcases hxmap with ⟨m, hm, hmx⟩
    exact (Subtype.ext hmx : m = x) ▸ hm
  exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic zE)).symm.trans
      (congrArg IntermediateField.toSubalgebra hfield)

/-- The set $S_\ell$ of height-one prime ideals of $\mathcal{O}_F$ dividing $\ell$
(`\label{def:tcb_s_ramified_galois}`). -/
@[expose] def sPrimesAboveSet (F : Type*) [Field F] (ℓ : ℕ) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v : HeightOneSpectrum (𝓞 F) | (ℓ : 𝓞 F) ∈ v.asIdeal}

/-- Membership in `sPrimesAboveSet F ℓ`. -/
@[scoped simp]
theorem mem_sPrimesAboveSet_iff {F : Type*} [Field F] {ℓ : ℕ} {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ sPrimesAboveSet F ℓ ↔ (ℓ : 𝓞 F) ∈ v.asIdeal := Iff.rfl

/-- For every nonzero natural number $\ell$, `sPrimesAboveSet F ℓ` is finite. -/
theorem finite_sPrimesAboveSet (F : Type*) [Field F] [NumberField F] {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (sPrimesAboveSet F ℓ).Finite :=
  (Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 F)})
    (by simpa [Ideal.span_singleton_eq_bot] using hℓ)).subset fun v hv ↦
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)

/-- The maximal algebraic subextension $F_S \subseteq \overline{F}$ unramified outside $S$
(`\label{def:tcb_s_ramified_galois}`). -/
@[expose] def sRamifiedMaximalField (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : IntermediateField F (AlgebraicClosure F) :=
  sSup {E : IntermediateField F (AlgebraicClosure F) |
    FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

/-- Normality of `sRamifiedMaximalField F S` over `F`. -/
theorem normal_sRamifiedMaximalField (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Normal F (sRamifiedMaximalField F S) := by
  let genSet : Set (IntermediateField F (AlgebraicClosure F)) :=
    {E | FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}
  have instNormGen (E : genSet) : Normal F E.1 := E.2.2.1.to_normal
  rw [show sRamifiedMaximalField F S = ⨆ E : genSet, E.1 from sSup_eq_iSup' genSet]
  exact IntermediateField.normal_iSup F (AlgebraicClosure F) (fun E : genSet ↦ E.1)

/-- Normality instance on `sRamifiedMaximalField F S`. -/
scoped instance instNormalSRamifiedMaximalField (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Normal F (sRamifiedMaximalField F S) :=
  normal_sRamifiedMaximalField F S

/-- Galois property of `sRamifiedMaximalField F S` over a number field `F`. -/
theorem isGalois_sRamifiedMaximalField (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : IsGalois F (sRamifiedMaximalField F S) :=
  { to_isSeparable := Algebra.IsSeparable.of_integral F _
    to_normal := normal_sRamifiedMaximalField F S }

/-- Galois instance on `sRamifiedMaximalField F S`. -/
scoped instance instIsGaloisSRamifiedMaximalField (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : IsGalois F (sRamifiedMaximalField F S) :=
  isGalois_sRamifiedMaximalField F S

/-- Normality of the fixing subgroup of `sRamifiedMaximalField F S`. -/
theorem normal_fixingSubgroup_sRamified (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (sRamifiedMaximalField F S).fixingSubgroup.Normal :=
  (InfiniteGalois.normal_iff_isGalois (sRamifiedMaximalField F S)).mpr inferInstance

/-- Normality instance on `(sRamifiedMaximalField F S).fixingSubgroup`. -/
scoped instance instNormalFixingSubgroupSRamified (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (sRamifiedMaximalField F S).fixingSubgroup.Normal :=
  normal_fixingSubgroup_sRamified F S

/-- The $S$-ramified Galois group $G_{F, S} := \mathrm{Gal}(F_S / F)$ with its Krull topology
(`\label{def:tcb_s_ramified_galois}`). -/
abbrev sRamifiedGaloisGroup (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Type _ :=
  Gal(↥(sRamifiedMaximalField F S)/F)

/-- Continuous surjective restriction $\mathrm{Gal}(\overline{F}/F) \to_{\mathrm{t}*} G_{F, S}$
(`\label{def:tcb_s_ramified_galois}`). -/
@[expose] def sRamifiedMk (F : Type*) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Field.absoluteGaloisGroup F →ₜ* sRamifiedGaloisGroup F S :=
  ⟨(AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S)).comp
      (show Field.absoluteGaloisGroup F →* Gal(AlgebraicClosure F/F) from MonoidHom.id _),
    InfiniteGalois.restrictNormalHom_continuous (sRamifiedMaximalField F S)⟩

/-- Evaluation of `sRamifiedMk` as `AlgEquiv.restrictNormalHom`. -/
theorem sRamifiedMk_apply (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (σ : Field.absoluteGaloisGroup F) :
    sRamifiedMk F S σ =
      AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S) (σ : Gal(AlgebraicClosure F/F)) :=
  rfl

/-- `sRamifiedMk F S` is surjective. -/
theorem surjective_sRamifiedMk (F : Type*) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Surjective (sRamifiedMk F S) :=
  AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)

/-- Any $\ell^n$-th root of unity in $\overline{F}$ belongs to `sRamifiedMaximalField F S` whenever
`sPrimesAboveSet F ℓ ⊆ S`. -/
theorem rootOfUnity_mem_sRamifiedMaximalField {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : sPrimesAboveSet F ℓ ⊆ S) (n : ℕ) {t : AlgebraicClosure F} (ht : t ^ ℓ ^ n = 1) :
    t ∈ sRamifiedMaximalField F S := by
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have hln_ne : ℓ ^ n ≠ 0 := hln_pos.ne'
  have instNeZeroPow : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ n)
  let E₁ : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζ}
  have hfin₁ : FiniteDimensional F E₁ :=
    IntermediateField.adjoin.finiteDimensional (hζ.isIntegral hln_pos).tower_top
  have instNF₁ : NumberField E₁ := NumberField.of_module_finite F E₁
  have hmap₁ : ∀ τ : Gal(AlgebraicClosure F/F), E₁.map τ.toAlgHom ≤ E₁ := fun τ ↦ by
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
      Set.singleton_subset_iff]
    have hpow : (τ ζ) ^ ℓ ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
      (rootsOfUnity.mkOfPowEq (τ ζ) hpow).2
    rw [show τ.toAlgHom ζ = ζ ^ i by simpa using congrArg Units.val hi.symm]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F ζ) i
  have hgal₁ : IsGalois F E₁ := (InfiniteGalois.normal_iff_isGalois E₁).mp ⟨fun σ hσ τ ⟨x, hx⟩ ↦ by
    have h1 : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hmap₁ τ⁻¹ ⟨x, hx, rfl⟩⟩
    change τ (σ (τ⁻¹ x)) = x
    rw [h1]
    exact τ.apply_symm_apply x⟩
  have hur₁ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 E₁) v.asIdeal := fun v hvS ↦
    isUnramifiedIn_of_radical_unit hln_ne
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : E₁)) (u := 1)
      (Subtype.ext (by simpa using hζ.pow_eq_one)) (adjoin_coe_eq_top_of_adjoin_simple ζ)
      (by
        rw [Nat.cast_pow]
        exact fun hpow ↦ hvS (hSℓ (v.isPrime.mem_of_pow_mem n hpow)))
  obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
    (rootsOfUnity.mkOfPowEq t ht).2
  rw [show t = ζ ^ i by simpa using congrArg Units.val hi.symm]
  exact le_sSup (s := {E : IntermediateField F (AlgebraicClosure F) |
      FiniteDimensional F E ∧ IsGalois F E ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal})
    ⟨hfin₁, hgal₁, hur₁⟩ (pow_mem (IntermediateField.mem_adjoin_simple_self F ζ) i)

/-- Fixing subgroup of `sRamifiedMaximalField F S` lies in the kernel of
`localCyclotomicCharacter ℓ F` whenever `sPrimesAboveSet F ℓ ⊆ S`. -/
theorem fixingSubgroup_le_ker_sRamified {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : sPrimesAboveSet F ℓ ⊆ S) {σ : Field.absoluteGaloisGroup F}
    (hσ : (σ : Gal(AlgebraicClosure F/F)) ∈ (sRamifiedMaximalField F S).fixingSubgroup) :
    localCyclotomicCharacter ℓ F σ = 1 := by
  rw [localCyclotomicCharacter_apply, cyclotomicCharacter_eq_one_iff]
  exact fun n t ht ↦ hσ ⟨t, rootOfUnity_mem_sRamifiedMaximalField hSℓ n ht⟩

/-- The $\ell$-adic cyclotomic character $\chi_{\mathrm{cyc}, \ell} : G_{F, S} \to_{\mathrm{t}*}
\mathbb{Z}_\ell^\times$ on `sRamifiedGaloisGroup F S` when `sPrimesAboveSet F ℓ ⊆ S`
(`\label{def:tcb_s_ramified_galois}`). -/
@[expose] def sRamifiedCyclotomicChar (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : sPrimesAboveSet F ℓ ⊆ S) : sRamifiedGaloisGroup F S →ₜ* ℤ_[ℓ]ˣ :=
  let M := sRamifiedMaximalField F S
  let χGal : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ := (localCyclotomicCharacter ℓ F).comp
    (show Gal(AlgebraicClosure F/F) →* Field.absoluteGaloisGroup F from MonoidHom.id _)
  let qBar : Gal(AlgebraicClosure F/F) ⧸ M.fixingSubgroup →* ℤ_[ℓ]ˣ :=
    QuotientGroup.lift M.fixingSubgroup χGal fun _ hσ ↦ fixingSubgroup_le_ker_sRamified hSℓ hσ
  let qEquiv := quotientFixingSubgroupEquiv F (AlgebraicClosure F) M
  ContinuousMonoidHom.comp
    ⟨qBar, (QuotientGroup.isQuotientMap_mk M.fixingSubgroup).continuous_iff.mpr
      (localCyclotomicCharacter_continuous ℓ F)⟩
    ⟨qEquiv.symm.toMonoidHom, qEquiv.continuous_invFun⟩

/-- Compatibility of `sRamifiedCyclotomicChar` with `sRamifiedMk`. -/
@[scoped simp]
theorem sRamifiedCyclotomicChar_mk (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : sPrimesAboveSet F ℓ ⊆ S) (σ : Field.absoluteGaloisGroup F) :
    sRamifiedCyclotomicChar ℓ F S hSℓ (sRamifiedMk F S σ) = localCyclotomicCharacter ℓ F σ := by
  let M := sRamifiedMaximalField F S
  let σG : Gal(AlgebraicClosure F/F) := σ
  let χGal : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ := (localCyclotomicCharacter ℓ F).comp
    (show Gal(AlgebraicClosure F/F) →* Field.absoluteGaloisGroup F from MonoidHom.id _)
  rw [sRamifiedMk_apply]
  change QuotientGroup.lift M.fixingSubgroup χGal
      (fun τ hτ ↦ fixingSubgroup_le_ker_sRamified hSℓ (σ := τ) hτ)
      ((quotientFixingSubgroupEquiv F (AlgebraicClosure F) M).symm
        (AlgEquiv.restrictNormalHom M σG)) = localCyclotomicCharacter ℓ F σ
  rw [quotientFixingSubgroupEquiv_symm_restrictNormalHom σG]
  rfl

private lemma restrictNormalHom_eq_one_iff_mem_fixing {F E : Type*} [Field F] [Field E]
    [Algebra F E] (M : IntermediateField F E) [Normal F M] (σ : Gal(E/F)) :
    AlgEquiv.restrictNormalHom M σ = 1 ↔ σ ∈ M.fixingSubgroup := by
  refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun h ↦ AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
  · have hc := AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩
    rw [show σ.restrictNormal M = 1 from h] at hc
    exact hc.symm
  · exact (AlgEquiv.restrictNormal_commutes σ M x).trans (h x)

private lemma isQuotientMap_of_surjective_continuous_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y}
    (hsurj : Surjective f) (hf : Continuous f) : Topology.IsQuotientMap f := by
  rw [Topology.isQuotientMap_iff, Topology.isCoinducing_iff]
  refine ⟨fun s ↦ ⟨fun hpre ↦ ?_, fun hs ↦ hs.preimage hf⟩, hsurj⟩
  rw [← isClosed_compl_iff] at hpre ⊢
  rw [← Set.image_preimage_eq sᶜ hsurj]
  exact (hpre.isCompact.image hf).isClosed

/-- Existence of an algebraic-closure embedding extending the adic completion embedding
for a height-one prime of a number field. -/
lemma exists_algLift_adicMap {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ g : AlgebraicClosure K →+* AlgebraicClosure L,
      g.comp (algebraMap K (AlgebraicClosure K)) = (algebraMap L (AlgebraicClosure L)).comp f ∧
      ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) σ (g x) =
          g (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
            (Field.absoluteGaloisGroup.map f σ) x) := by
  let instAlgKL : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let instAlgBar : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  have instTower : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  refine ⟨g.toRingHom, RingHom.ext fun c ↦ g.commutes c, fun σ x ↦ ?_⟩
  have hmap : Field.absoluteGaloisGroup.map f = Field.absoluteGaloisGroup.mapOfAlgebra K L := rfl
  rw [hmap]
  let σL : Gal(AlgebraicClosure L/L) := σ
  exact ((σL.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x).symm

/-- For every finite prime $v \notin S_\ell$, $\ell$ is coprime to the residue characteristic of
the completion $F_v$. -/
theorem coprime_ringChar_adicCompletion_of_notMem {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ sPrimesAboveSet F ℓ) :
    ℓ.Coprime (ringChar 𝓀[v.adicCompletion F]) := by
  have hne_quot : (ℓ : 𝓞 F ⧸ v.asIdeal) ≠ 0 := by
    change Ideal.Quotient.mk v.asIdeal (ℓ : 𝓞 F) ≠ 0
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hne_res : (ℓ : 𝓀[v.adicCompletion F]) ≠ 0 := by
    rw [← map_natCast (v.residueFieldEquivAdicCompletion (K := F)) ℓ]
    exact (v.residueFieldEquivAdicCompletion (K := F)).map_ne_zero_iff.mpr hne_quot
  have hnot_dvd : ¬ (ringChar 𝓀[v.adicCompletion F] ∣ ℓ) := by
    rwa [← CharP.cast_eq_zero_iff 𝓀[v.adicCompletion F] (ringChar 𝓀[v.adicCompletion F]) ℓ]
  exact hℓ.out.coprime_iff_not_dvd.mpr fun hdvd ↦ hnot_dvd <|
    ((Nat.prime_dvd_prime_iff_eq hℓ.out
      (CharP.prime_ringChar 𝓀[v.adicCompletion F])).mp hdvd) ▸ dvd_rfl

/-- A prime of a number field is unramified in a finite Galois intermediate field if and only
if the image of local inertia lands inside its fixing subgroup. -/
lemma isUnramifiedIn_iff_inertia_map_mem_fixing {F : Type*} [Field F] [NumberField F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]
    (v : HeightOneSpectrum (𝓞 F)) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal ↔
      ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F),
        (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ :
          Gal(AlgebraicClosure F/F)) ∈ E.fixingSubgroup := by
  let instNFE : NumberField E := NumberField.of_module_finite F E
  let Kv := v.adicCompletion F
  obtain ⟨gRing, hg_comm, hg_gal⟩ := exists_algLift_adicMap (algebraMap F Kv)
  let algLift : AlgebraicClosure F →ₐ[F] AlgebraicClosure Kv :=
    { gRing with
      commutes' := fun c ↦
        (RingHom.congr_fun hg_comm c).trans
          (IsScalarTower.algebraMap_apply F Kv (AlgebraicClosure Kv) c).symm }
  let φ : E →ₐ[F] AlgebraicClosure Kv := algLift.comp E.val
  obtain ⟨w, hw_lies, ψ, hψ_eq⟩ := TauCeti.exists_algHom_adicCompletion_eq E v φ
  let instLiesW : w.asIdeal.LiesOver v.asIdeal := hw_lies
  let Ew := w.adicCompletion E
  let Lloc : IntermediateField Kv (AlgebraicClosure Kv) := ψ.fieldRange
  have instFinL : Module.Finite Kv Lloc := Module.Finite.equiv ψ.equivFieldRange.toLinearEquiv
  let instNormL : NormedField Lloc :=
    TauCeti.finiteIntermediateFieldNormedField Kv (AlgebraicClosure Kv) Lloc
  let instValL : ValuativeRel Lloc :=
    TauCeti.finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) Lloc
  let instTopL : TopologicalSpace Lloc :=
    TauCeti.finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) Lloc
  have instLocL : IsNonarchimedeanLocalField Lloc :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) Lloc
  have instValExtL : ValuativeExtension Kv Lloc :=
    TauCeti.finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) Lloc
  have instCharZeroKv : CharZero Kv :=
    ⟨fun a b h ↦ Nat.cast_injective (R := F) ((algebraMap F Kv).injective <| by
      rw [map_natCast, map_natCast]
      exact h)⟩
  have instSepL : Algebra.IsSeparable Kv Lloc := inferInstance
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
  have instFinOE : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
  have hur_prime_iff : ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 F) Q ↔ Q.ramificationIdx (𝓞 F) = 1 := by
    intro Q instQp hQl
    have instMaxV : v.asIdeal.IsMaximal := v.isMaximal
    have instMaxQ : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal
    let instFieldV : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let instFieldQ : Field (𝓞 E ⧸ Q) := Ideal.Quotient.field Q
    let instAlgVQ : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
      Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQl.over)
    have instTowVQ : IsScalarTower (𝓞 F) (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have instIntOQ : Algebra.IsIntegral (𝓞 F) (𝓞 E ⧸ Q) :=
      ⟨fun y ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact (Algebra.IsIntegral.isIntegral (R := 𝓞 F) x).map
          (IsScalarTower.toAlgHom (𝓞 F) (𝓞 E) (𝓞 E ⧸ Q))⟩
    have instIntVQ : Algebra.IsIntegral (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
      Algebra.IsIntegral.tower_top (𝓞 F)
    have hsep : Algebra.IsSeparable (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := inferInstance
    rw [Ideal.isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_quotient v.asIdeal Q]
    exact and_iff_left hsep
  have hur_at_w : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal ↔ IsUnramified Kv Ew := by
    rw [hur_prime_iff w.asIdeal, TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      ramificationIndex_adicCompletion v w]
  have hgoal_rhs : (∀ σ ∈ TauCeti.inertiaSubgroup Kv,
      (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ : Gal(AlgebraicClosure F/F)) ∈
        E.fixingSubgroup) ↔ TauCeti.inertiaSubgroup Kv ≤ Lloc.fixingSubgroup :=
    forall_congr' fun σ ↦ imp_congr_right fun _ ↦ hfix_iff σ
  rw [hgoal_rhs, ← hur_loc_iff, ← hur_ew_iff, ← hur_at_w]
  refine ⟨fun hIn ↦ hIn w.asIdeal w.isPrime hw_lies, fun hw_ur Q hQ_prime hQ_lies ↦ ?_⟩
  have instQPrime : Q.IsPrime := hQ_prime
  have instQLies : Q.LiesOver v.asIdeal := hQ_lies
  let instActOE : MulSemiringAction Gal(E/F) (𝓞 E) :=
    IsIntegralClosure.MulSemiringAction (𝓞 F) F E (𝓞 E)
  have instGalOE : IsGaloisGroup Gal(E/F) (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing Gal(E/F) (𝓞 F) (𝓞 E) F E
  rw [hur_prime_iff Q, ← Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q Gal(E/F),
    ← hur_prime_iff w.asIdeal]
  exact hw_ur

private lemma sRamifiedMk_inertia_eq_one {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    {σ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hσ : σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F)) :
    sRamifiedMk F S (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ) = 1 := by
  let σG : Gal(AlgebraicClosure F/F) :=
    Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ
  change AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S) σG = 1
  rw [restrictNormalHom_eq_one_iff_mem_fixing]
  let genSet : Set (IntermediateField F (AlgebraicClosure F)) :=
    {E | FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w ∉ S → Algebra.IsUnramifiedIn (𝓞 E) w.asIdeal}
  have heq : sRamifiedMaximalField F S = ⨆ E : genSet, E.1 := sSup_eq_iSup' genSet
  rw [heq, IntermediateField.fixingSubgroup_iSup, Subgroup.mem_iInf]
  intro E
  have instFinE : FiniteDimensional F E.1 := E.2.1
  have instGalE : IsGalois F E.1 := E.2.2.1
  exact (isUnramifiedIn_iff_inertia_map_mem_fixing E.1 v).mp (E.2.2.2 v hv) σ hσ

private def sRamifiedPlaceMonoHomSub {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    {res : sRamifiedGaloisGroup F S₂ →ₜ* sRamifiedGaloisGroup F S₁ //
      ∀ σ : Field.absoluteGaloisGroup F,
        res (sRamifiedMk F S₂ σ) = sRamifiedMk F S₁ σ} := by
  let M₁ := sRamifiedMaximalField F S₁
  let M₂ := sRamifiedMaximalField F S₂
  have hmono : M₁ ≤ M₂ :=
    sSup_le_sSup fun _ ⟨hfin, hgal, hur⟩ ↦
      ⟨hfin, hgal, fun v hv₂ ↦ hur v (fun hv₁ ↦ hv₂ (hS hv₁))⟩
  let inc : M₁ →ₐ[F] M₂ := IntermediateField.inclusion hmono
  let instAlgM : Algebra M₁ M₂ := inc.toRingHom.toAlgebra
  have instTowM : IsScalarTower F M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hnorm_fix : inc.fieldRange.fixingSubgroup.Normal := by
    refine ⟨?_⟩
    rintro σ hσ τ ⟨_, ⟨z, rfl⟩⟩
    have hz : ((τ⁻¹ : Gal(M₂/F)) (inc z)).1 ∈ M₁ := by
      obtain ⟨σ₀, hσ₀⟩ := surjective_sRamifiedMk F S₂ τ⁻¹
      let σ₀G : Gal(AlgebraicClosure F/F) := σ₀
      have hcomm : ((AlgEquiv.restrictNormalHom M₂ σ₀G) (inc z)).1 = σ₀G (inc z).1 :=
        AlgEquiv.restrictNormal_commutes σ₀G M₂ (inc z)
      have hmk : AlgEquiv.restrictNormalHom M₂ σ₀G = τ⁻¹ := hσ₀
      rw [hmk] at hcomm
      rw [hcomm]
      have hcomm₁ : ((AlgEquiv.restrictNormalHom M₁ σ₀G) z).1 = σ₀G z.1 :=
        AlgEquiv.restrictNormal_commutes σ₀G M₁ z
      exact hcomm₁ ▸ ((AlgEquiv.restrictNormalHom M₁ σ₀G) z).2
    have hfix_z : σ ((τ⁻¹ : Gal(M₂/F)) (inc z)) = (τ⁻¹ : Gal(M₂/F)) (inc z) :=
      hσ ⟨(τ⁻¹ : Gal(M₂/F)) (inc z), ⟨⟨_, hz⟩, rfl⟩⟩
    change τ (σ ((τ⁻¹ : Gal(M₂/F)) (inc z))) = inc z
    rw [hfix_z]
    exact τ.apply_symm_apply (inc z)
  have instGalRange : IsGalois F inc.fieldRange :=
    (InfiniteGalois.normal_iff_isGalois inc.fieldRange).mp hnorm_fix
  let eqvRange : M₁ ≃ₐ[F] inc.fieldRange := inc.equivFieldRange
  let conjEquiv : Gal(↥inc.fieldRange/F) ≃* Gal(M₁/F) :=
    { toFun := fun g ↦ eqvRange.trans (g.trans eqvRange.symm)
      invFun := fun h ↦ eqvRange.symm.trans (h.trans eqvRange)
      left_inv := fun g ↦ AlgEquiv.ext fun x ↦ by simp
      right_inv := fun h ↦ AlgEquiv.ext fun x ↦ by simp
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun x ↦ by
        change eqvRange.symm (g₁ (g₂ (eqvRange x))) =
          eqvRange.symm (g₁ (eqvRange (eqvRange.symm (g₂ (eqvRange x)))))
        rw [AlgEquiv.apply_symm_apply] }
  let hom : Gal(M₂/F) →* Gal(M₁/F) :=
    conjEquiv.toMonoidHom.comp (AlgEquiv.restrictNormalHom inc.fieldRange)
  have hmk_eq : ∀ σ : Field.absoluteGaloisGroup F,
      hom (sRamifiedMk F S₂ σ) = sRamifiedMk F S₁ σ := fun σ ↦ by
    let σG : Gal(AlgebraicClosure F/F) := σ
    ext x
    have h1 : ((AlgEquiv.restrictNormalHom M₂ σG) (inc x)).1 = σG x.1 :=
      AlgEquiv.restrictNormal_commutes σG M₂ (inc x)
    have h2 := AlgEquiv.restrictNormal_commutes (sRamifiedMk F S₂ σ) inc.fieldRange (eqvRange x)
    have h3 : ((AlgEquiv.restrictNormalHom M₁ σG) x).1 = σG x.1 :=
      AlgEquiv.restrictNormal_commutes σG M₁ x
    change (eqvRange.symm (AlgEquiv.restrictNormalHom inc.fieldRange
      (sRamifiedMk F S₂ σ) (eqvRange x))).1 =
      ((AlgEquiv.restrictNormalHom M₁ σG) x).1
    have heqv_coe : ∀ y : inc.fieldRange, (eqvRange.symm y).1 = y.1.1 := fun y ↦
      congrArg Subtype.val (congrArg Subtype.val (eqvRange.apply_symm_apply y))
    rw [heqv_coe]
    have h2_val : ((AlgEquiv.restrictNormalHom inc.fieldRange
        (sRamifiedMk F S₂ σ) (eqvRange x)).1 : M₂).1 =
        ((sRamifiedMk F S₂ σ) (inc x)).1 := congrArg Subtype.val h2
    exact h2_val.trans (h1.trans h3.symm)
  have hcomp_mk : hom.comp (sRamifiedMk F S₂).toMonoidHom =
      (sRamifiedMk F S₁).toMonoidHom := MonoidHom.ext hmk_eq
  have instGalBar : IsGalois F (AlgebraicClosure F) :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F _
      to_normal := { splits' := fun _ ↦ IsAlgClosed.splits _ } }
  have instCompGF : CompactSpace (Field.absoluteGaloisGroup F) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure F/F))
  have instT2GS₂ : T2Space (sRamifiedGaloisGroup F S₂) := krullTopology_t2
  have hquot : Topology.IsQuotientMap (sRamifiedMk F S₂) :=
    isQuotientMap_of_surjective_continuous_compact (surjective_sRamifiedMk F S₂)
      (sRamifiedMk F S₂).continuous
  have hcont : Continuous hom := by
    rw [hquot.continuous_iff]
    change Continuous (hom.comp (sRamifiedMk F S₂).toMonoidHom)
    rw [hcomp_mk]
    exact (sRamifiedMk F S₁).continuous
  exact ⟨⟨hom, hcont⟩, hmk_eq⟩

/-- Continuous surjective Galois restriction homomorphism
`sRamifiedGaloisGroup F S₂ →ₜ* sRamifiedGaloisGroup F S₁` for $S_1 \subseteq S_2$
(`\label{thm:tcb_padic_h2_inflation_injective}`). -/
def sRamifiedPlaceMonoHom {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    sRamifiedGaloisGroup F S₂ →ₜ* sRamifiedGaloisGroup F S₁ :=
  (sRamifiedPlaceMonoHomSub hS).1

/-- Compatibility of `sRamifiedPlaceMonoHom` with `sRamifiedMk`. -/
@[scoped simp]
theorem sRamifiedPlaceMonoHom_mk {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) (σ : Field.absoluteGaloisGroup F) :
    sRamifiedPlaceMonoHom hS (sRamifiedMk F S₂ σ) = sRamifiedMk F S₁ σ :=
  (sRamifiedPlaceMonoHomSub hS).2 σ

/-- Surjectivity of `sRamifiedPlaceMonoHom`. -/
theorem surjective_sRamifiedPlaceMonoHom {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    Surjective (sRamifiedPlaceMonoHom hS) := fun g₁ ↦ by
  obtain ⟨σ, rfl⟩ := surjective_sRamifiedMk F S₁ g₁
  exact ⟨sRamifiedMk F S₂ σ, sRamifiedPlaceMonoHom_mk hS σ⟩

/-- Compatibility of `sRamifiedCyclotomicChar` with `sRamifiedPlaceMonoHom`. -/
theorem sRamifiedCyclotomicChar_placeMonoHom {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : sPrimesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (g : sRamifiedGaloisGroup F S₂) :
    sRamifiedCyclotomicChar ℓ F S₁ hS₁ℓ (sRamifiedPlaceMonoHom hS g) =
      sRamifiedCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS) g := by
  obtain ⟨σ, rfl⟩ := surjective_sRamifiedMk F S₂ g
  rw [sRamifiedPlaceMonoHom_mk, sRamifiedCyclotomicChar_mk, sRamifiedCyclotomicChar_mk]

private def padicLineCoeffId {ℓ : ℕ} [Fact ℓ.Prime] {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    PadicTateLine χ₁ r →+ PadicTateLine χ₂ r where
  toFun x := ⟨x.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma continuous_padicLineCoeffId {ℓ : ℕ} [Fact ℓ.Prime] {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Continuous (padicLineCoeffId χ₁ χ₂ r) :=
  (PadicTateLine.isInducing_val χ₂ r).continuous_iff.mpr
    (PadicTateLine.isInducing_val χ₁ r).continuous

/-- Canonical $\ell$-adic degree-$2$ inflation homomorphism from $G_{F, S}$ to the absolute Galois
group $G_F$ on `PadicTateLine` at any integer weight $r \in \mathbb{Z}$
(`\label{thm:tcb_padic_h2_inflation_injective}`). -/
def sRamifiedToAbsPadicLineH2 (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : sPrimesAboveSet F ℓ ⊆ S) (r : ℤ) :
    H2 (sRamifiedGaloisGroup F S) (PadicTateLine (sRamifiedCyclotomicChar ℓ F S hSℓ) r) →+
      H2 (Field.absoluteGaloisGroup F)
        (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) r) :=
  let χS := sRamifiedCyclotomicChar ℓ F S hSℓ
  let χF := continuousLocalCyclotomicCharacter ℓ F
  explicitMap2 (sRamifiedGaloisGroup F S) (PadicTateLine χS r)
    (Field.absoluteGaloisGroup F) (PadicTateLine χF r) (sRamifiedMk F S)
    (padicLineCoeffId χS χF r) (continuous_padicLineCoeffId χS χF r) fun σ x ↦ by
      apply PadicTateLine.ext
      change ((charPow χS r (sRamifiedMk F S σ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val =
        ((charPow χF r σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val
      rw [charPow_apply, charPow_apply, sRamifiedCyclotomicChar_mk,
        continuousLocalCyclotomicCharacter_apply]

/-- Canonical $\ell$-adic degree-$2$ inflation homomorphism along a place-set enlargement
$S_\ell \subseteq S_1 \subseteq S_2$ on `PadicTateLine` at any weight $r \in \mathbb{Z}$
(`\label{thm:tcb_padic_h2_inflation_injective}`). -/
def sRamifiedEnlargePadicLineH2 (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : sPrimesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (r : ℤ) :
    H2 (sRamifiedGaloisGroup F S₁) (PadicTateLine (sRamifiedCyclotomicChar ℓ F S₁ hS₁ℓ) r) →+
      H2 (sRamifiedGaloisGroup F S₂)
        (PadicTateLine (sRamifiedCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)) r) :=
  let χ₁ := sRamifiedCyclotomicChar ℓ F S₁ hS₁ℓ
  let χ₂ := sRamifiedCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)
  explicitMap2 (sRamifiedGaloisGroup F S₁) (PadicTateLine χ₁ r)
    (sRamifiedGaloisGroup F S₂) (PadicTateLine χ₂ r)
    (sRamifiedPlaceMonoHom hS) (padicLineCoeffId χ₁ χ₂ r)
    (continuous_padicLineCoeffId χ₁ χ₂ r) fun g x ↦ by
      apply PadicTateLine.ext
      change ((charPow χ₁ r (sRamifiedPlaceMonoHom hS g) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val =
        ((charPow χ₂ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val
      rw [charPow_apply, charPow_apply, sRamifiedCyclotomicChar_placeMonoHom]

/-- Functorial factorization `inf_{S₁, abs} = inf_{S₂, abs} ∘ inf_{S₁, S₂}`. -/
theorem sRamifiedToAbsPadicLineH2_comp_enlarge (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : sPrimesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (r : ℤ) :
    (sRamifiedToAbsPadicLineH2 ℓ (hS₁ℓ.trans hS) r).comp
        (sRamifiedEnlargePadicLineH2 ℓ hS₁ℓ hS r) =
      sRamifiedToAbsPadicLineH2 ℓ hS₁ℓ r := by
  refine AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦ ?_
  rw [AddMonoidHom.comp_apply]
  dsimp only [sRamifiedToAbsPadicLineH2, sRamifiedEnlargePadicLineH2]
  rw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨σ₁, σ₂⟩ ↦ ?_))
  rw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply,
    sRamifiedPlaceMonoHom_mk, sRamifiedPlaceMonoHom_mk]
  rfl

/-- **Unconditional injectivity of $\ell$-adic $H^2$ inflation into absolute Galois cohomology for
all weights $r \ne 1$** (`\label{thm:tcb_padic_h2_inflation_injective}`): for every prime $\ell$,
every universe-polymorphic number field `F`, every set $S \supseteq S_\ell$, and every integer
$r \ne 1$, `sRamifiedToAbsPadicLineH2 ℓ hSℓ r` is injective. -/
theorem injective_sRamifiedToAbsPadicLineH2_of_ne_one (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : sPrimesAboveSet F ℓ ⊆ S) {r : ℤ} (hr : r ≠ 1) :
    Injective (sRamifiedToAbsPadicLineH2 ℓ hSℓ r) := by
  let GS := sRamifiedGaloisGroup F S
  let GF := Field.absoluteGaloisGroup F
  let MS := PadicTateLine (sRamifiedCyclotomicChar ℓ F S hSℓ) r
  let MF := PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) r
  let π := sRamifiedMk F S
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
    have hx₀ : sRamifiedToAbsPadicLineH2 ℓ hSℓ r (c₀ : H2 GS MS) = 0 := by
      rwa [← hc_eq_c₀]
    dsimp only [sRamifiedToAbsPadicLineH2] at hx₀
    rw [explicitMap2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at hx₀
    obtain ⟨u, hu_cont, hu_cob⟩ := hx₀
    have hu_eq : ∀ g h : GF, g • u h - u (g * h) + u g = ⟨(c₀.1 (π g, π h)).val⟩ := fun g h ↦ by
      refine (hu_cob g h).trans ?_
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
        ← sRamifiedCyclotomicChar_mk ℓ F S hSℓ, hη, map_one, one_zpow, Units.val_one, one_mul]
    have hu_mul_right : ∀ (g : GF) {η : GF}, π η = 1 → u (g * η) = u g + g • u η :=
      fun g {η} hη ↦ by
        have h := hu_eq g η
        rw [hη, hc₀_one_snd (π g)] at h
        have hval : (g • u η - u (g * η) + u g).val = 0 := congrArg PadicTateLine.val h
        apply PadicTateLine.ext
        rw [PadicTateLine.val_add]
        have hv : (g • u η).val - (u (g * η)).val + (u g).val = 0 := hval
        linear_combination -hv
    have hu_ker_add : ∀ {η₁ η₂ : GF}, π η₁ = 1 → π η₂ = 1 → u (η₁ * η₂) = u η₁ + u η₂ :=
      fun {η₁ η₂} h₁ h₂ ↦ (hu_mul_right η₁ h₂).trans (by rw [hsmul_ker h₁])
    have hu_mul_left : ∀ {η : GF} (g : GF), π η = 1 → u (η * g) = u g + u η := fun {η} g hη ↦ by
      have h := hu_eq η g
      rw [hη, hc₀_one_fst (π g), hsmul_ker hη (u g)] at h
      have hval : (u g - u (η * g) + u η).val = 0 := congrArg PadicTateLine.val h
      apply PadicTateLine.ext
      rw [PadicTateLine.val_add]
      have hv : (u g).val - (u (η * g)).val + (u η).val = 0 := hval
      linear_combination -hv
    have hu_conj : ∀ (g : GF) {η : GF}, π η = 1 → u (g * η * g⁻¹) = g • u η := fun g {η} hη ↦ by
      have hconj_ker : π (g * η * g⁻¹) = 1 := by
        rw [map_mul, map_mul, hη, mul_one, map_inv, mul_inv_cancel]
      have h1 : u ((g * η * g⁻¹) * g) = u g + u (g * η * g⁻¹) := hu_mul_left g hconj_ker
      rw [inv_mul_cancel_right] at h1
      have h2 : u (g * η) = u g + g • u η := hu_mul_right g hη
      exact add_left_cancel (h1.symm.trans h2)
    have instGalBar : IsGalois F (AlgebraicClosure F) :=
      { to_isSeparable := Algebra.IsSeparable.of_integral F _
        to_normal := { splits' := fun _ ↦ IsAlgClosed.splits _ } }
    let FS := sRamifiedMaximalField F S
    have hmem_fix_iff : ∀ g : Gal(AlgebraicClosure F/F),
        g ∈ FS.fixingSubgroup ↔ π (g : GF) = 1 := fun g ↦
      (restrictNormalHom_eq_one_iff_mem_fixing FS g).symm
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
        ⟨(normal_fixingSubgroup_sRamified F S).conj_mem η hη.1 g, by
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
        fun τ ↦ sRamifiedMk_inertia_eq_one hv τ.2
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
      exact ⟨(hmem_fix_iff (ιv τ₀)).mpr (sRamifiedMk_inertia_eq_one hv hτ₀),
        PadicTateLine.ext hψv_zero⟩
    let K₀Closed : ClosedSubgroup Gal(AlgebraicClosure F/F) := ⟨K₀, hK₀_closed⟩
    let L : IntermediateField F (AlgebraicClosure F) := IntermediateField.fixedField K₀
    have hL_fix : L.fixingSubgroup = K₀ := InfiniteGalois.fixingSubgroup_fixedField K₀Closed
    have instGalL : IsGalois F L := (InfiniteGalois.normal_iff_isGalois L).mp (hL_fix ▸ hK₀_norm)
    have hL_le_FS : L ≤ FS := by
      intro α hα
      let Eα : IntermediateField F (AlgebraicClosure F) :=
        L ⊓ (FiniteGaloisIntermediateField.adjoin F {α}).toIntermediateField
      have instFinEα : FiniteDimensional F Eα := inferInstance
      have instGalEα : IsGalois F Eα := inferInstance
      have hEα_le_L : Eα ≤ L := inf_le_left
      have hur_Eα : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
          Algebra.IsUnramifiedIn (𝓞 Eα) v.asIdeal := fun v hv ↦ by
        rw [isUnramifiedIn_iff_inertia_map_mem_fixing Eα v]
        intro τ hτ
        have hmem_K₀ : (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ :
            Gal(AlgebraicClosure F/F)) ∈ L.fixingSubgroup :=
          hL_fix ▸ hinertia_K₀ v hv τ hτ
        exact IntermediateField.fixingSubgroup_antitone hEα_le_L hmem_K₀
      have hEα_le_FS : Eα ≤ FS := le_sSup ⟨inferInstance, inferInstance, hur_Eα⟩
      exact hEα_le_FS ⟨hα, FiniteGaloisIntermediateField.subset_adjoin F {α} rfl⟩
    have hu_ker_zero : ∀ {η : GF}, π η = 1 → u η = 0 := fun {η} hη ↦ by
      have hmem_FS : (η : Gal(AlgebraicClosure F/F)) ∈ FS.fixingSubgroup :=
        (hmem_fix_iff η).mpr hη
      have hmem_K₀ : (η : Gal(AlgebraicClosure F/F)) ∈ K₀ :=
        hL_fix ▸ IntermediateField.fixingSubgroup_antitone hL_le_FS hmem_FS
      exact hmem_K₀.2
    have hu_const_fibers : ∀ {g₁ g₂ : GF}, π g₁ = π g₂ → u g₁ = u g₂ := fun {g₁ g₂} hπ ↦ by
      have hker : π (g₁⁻¹ * g₂) = 1 := by rw [map_mul, map_inv, hπ, inv_mul_cancel]
      have hm := hu_mul_right g₁ hker
      rw [mul_inv_cancel_left, hu_ker_zero hker, smul_zero, add_zero] at hm
      exact hm.symm
    let sec : GS → GF := fun y ↦ Classical.choose (surjective_sRamifiedMk F S y)
    have hsec : ∀ y : GS, π (sec y) = y :=
      fun y ↦ Classical.choose_spec (surjective_sRamifiedMk F S y)
    let uBar : GS → MS := fun y ↦ ⟨(u (sec y)).val⟩
    have huBar_mk : ∀ g : GF, uBar (π g) = ⟨(u g).val⟩ := fun g ↦ by
      apply PadicTateLine.ext
      change (u (sec (π g))).val = (u g).val
      exact congrArg PadicTateLine.val (hu_const_fibers (hsec (π g)))
    have instCompGF : CompactSpace GF := inferInstanceAs (CompactSpace Gal(AlgebraicClosure F/F))
    have instT2GS : T2Space GS := krullTopology_t2
    have hquot : Topology.IsQuotientMap π :=
      isQuotientMap_of_surjective_continuous_compact (surjective_sRamifiedMk F S) π.continuous
    have huBar_cont : Continuous uBar := by
      rw [hquot.continuous_iff]
      have hcomp_eq : uBar ∘ π = fun g : GF ↦ (⟨(u g).val⟩ : MS) := funext huBar_mk
      rw [hcomp_eq]
      exact (PadicTateLine.isInducing_val _ r).continuous_iff.mpr
        ((PadicTateLine.isInducing_val
          (continuousLocalCyclotomicCharacter ℓ F) r).continuous.comp hu_cont)
    rw [hc_eq_c₀, H2pi_eq_zero_iff, mem_B2_iff']
    refine ⟨uBar, huBar_cont, fun y₁ y₂ ↦ ?_⟩
    obtain ⟨g₁, rfl⟩ := surjective_sRamifiedMk F S y₁
    obtain ⟨g₂, rfl⟩ := surjective_sRamifiedMk F S y₂
    apply PadicTateLine.ext
    have hcob := congrArg PadicTateLine.val (hu_eq g₁ g₂)
    rw [← map_mul π g₁ g₂, huBar_mk g₁, huBar_mk g₂, huBar_mk (g₁ * g₂)]
    change ((charPow (sRamifiedCyclotomicChar ℓ F S hSℓ) r (π g₁) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
        (u g₂).val - (u (g₁ * g₂)).val + (u g₁).val = (c₀.1 (π g₁, π g₂)).val
    rw [charPow_apply, sRamifiedCyclotomicChar_mk, ← continuousLocalCyclotomicCharacter_apply,
      ← charPow_apply]
    exact hcob

/-- **Unconditional injectivity of $\ell$-adic $H^2$ inflation along $S_\ell \subseteq S_1
\subseteq S_2$ for all weights $r \ne 1$** (`\label{thm:tcb_padic_h2_inflation_injective}`): for
every prime $\ell$, every universe-polymorphic number field `F`, every
$S_\ell \subseteq S_1 \subseteq S_2$, and every integer $r \ne 1$,
`sRamifiedEnlargePadicLineH2 ℓ hS₁ℓ hS r` is injective. -/
theorem injective_sRamifiedEnlargePadicLineH2_of_ne_one (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : sPrimesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {r : ℤ} (hr : r ≠ 1) :
    Injective (sRamifiedEnlargePadicLineH2 ℓ hS₁ℓ hS r) := by
  refine Function.Injective.of_comp (f := sRamifiedToAbsPadicLineH2 ℓ (hS₁ℓ.trans hS) r) ?_
  change Injective
    ((sRamifiedToAbsPadicLineH2 ℓ (hS₁ℓ.trans hS) r).comp
      (sRamifiedEnlargePadicLineH2 ℓ hS₁ℓ hS r))
  rw [sRamifiedToAbsPadicLineH2_comp_enlarge]
  exact injective_sRamifiedToAbsPadicLineH2_of_ne_one ℓ hS₁ℓ hr

/-- **Finiteness descent along $S$-enlargement ($r \ne 1$)**
(`\label{thm:tcb_padic_h2_inflation_injective}`): if $H^2(G_{F, S_2}, \mathbb{Z}_\ell(r))$ is
finite for some $S_2 \supseteq S_1 \supseteq S_\ell$ with $r \ne 1$, then
$H^2(G_{F, S_1}, \mathbb{Z}_\ell(r))$ is unconditionally finite. -/
theorem finite_sRamifiedPadicLineH2_of_enlarge_of_ne_one (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : sPrimesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {r : ℤ} (hr : r ≠ 1)
    (hfin : Finite (H2 (sRamifiedGaloisGroup F S₂)
      (PadicTateLine (sRamifiedCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)) r))) :
    Finite (H2 (sRamifiedGaloisGroup F S₁)
      (PadicTateLine (sRamifiedCyclotomicChar ℓ F S₁ hS₁ℓ) r)) :=
  @Finite.of_injective _ _ hfin (sRamifiedEnlargePadicLineH2 ℓ hS₁ℓ hS r)
    (injective_sRamifiedEnlargePadicLineH2_of_ne_one ℓ hS₁ℓ hS hr)

/-- **Exact Lagrange cardinality divisibility along $S$-enlargement ($r \ne 1$)**
(`\label{thm:tcb_padic_h2_inflation_injective}`): whenever $r \ne 1$,
`#H^2(G_{F, S₁}, ℤ_ℓ(r))` divides `#H^2(G_{F, S₂}, ℤ_ℓ(r))`. -/
theorem dvd_natCard_sRamifiedPadicLineH2_of_enlarge_of_ne_one (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : sPrimesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {r : ℤ} (hr : r ≠ 1) :
    Nat.card (H2 (sRamifiedGaloisGroup F S₁)
      (PadicTateLine (sRamifiedCyclotomicChar ℓ F S₁ hS₁ℓ) r)) ∣
    Nat.card (H2 (sRamifiedGaloisGroup F S₂)
      (PadicTateLine (sRamifiedCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)) r)) := by
  let f := sRamifiedEnlargePadicLineH2 ℓ hS₁ℓ hS r
  have hinj : Injective f := injective_sRamifiedEnlargePadicLineH2_of_ne_one ℓ hS₁ℓ hS hr
  let eRng := Equiv.ofBijective f.rangeRestrict
    ⟨fun a b h ↦ hinj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hcard_eq : Nat.card (H2 (sRamifiedGaloisGroup F S₁)
      (PadicTateLine (sRamifiedCyclotomicChar ℓ F S₁ hS₁ℓ) r)) =
      Nat.card f.range :=
    Nat.card_congr eRng
  rw [hcard_eq]
  exact ⟨f.range.index, (AddSubgroup.card_mul_index f.range).symm⟩

end GlobalPadicInflationInjectivity

/-! ### 3. Weight $r = 1$ Sharpness via the $\ell$-Adic Tame Character -/

section WeightOneSharpness

/-- At weight $r = 1$, the Frobenius eigenvalue $\chi_{\mathrm{cyc}, \ell}(\sigma)^1$ coincides with
$\#\kappa_K$ in $\mathbb{Z}_\ell$, so the difference factor in Section 1 vanishes identically
(`\label{prop:tcb_weight_one_sharpness}`). -/
theorem frobenius_cyclotomic_zpow_one_eq_card {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobeniusLift K σ) :
    ((localCyclotomicCharacter ℓ K σ ^ (1 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (Nat.card 𝓀[K] : ℤ_[ℓ]) := by
  rw [zpow_one]
  exact hσ.coe_localCyclotomicCharacter ℓ hcop

/-- **Sharpness of `r ≠ 1` in `inertia_hom_padicInt_eq_zero_of_frobenius_weight`**
(`\label{prop:tcb_weight_one_sharpness}`): for every nonarchimedean local field $K$ and every prime
$\ell$ coprime to $\mathrm{char}(\kappa_K)$, at weight $r = 1$ there exists a **surjective** (hence
nonzero) continuous homomorphism $\psi : I_K \twoheadrightarrow \mathbb{Z}_\ell$ satisfying exact
weight-$1$ Frobenius equivariance
$\psi(g \tau g^{-1}) = \chi_{\mathrm{cyc}, \ell}(g)^1 \psi(\tau)$ for all $g \in G_K$,
$\tau \in I_K$. -/
theorem exists_surjective_inertia_hom_padicInt_of_weight_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) :
    ∃ ψ : TauCeti.inertiaSubgroup K → ℤ_[ℓ],
      Continuous ψ ∧
      (∀ x y : TauCeti.inertiaSubgroup K, ψ (x * y) = ψ x + ψ y) ∧
      (∀ (g : Field.absoluteGaloisGroup K) (τ : TauCeti.inertiaSubgroup K),
        ψ ⟨g * τ.1 * g⁻¹, (TauCeti.inertiaSubgroup_normal K).conj_mem τ.1 τ.2 g⟩ =
          ((localCyclotomicCharacter ℓ K g ^ (1 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ψ τ) ∧
      Surjective ψ ∧
      ∃ τ : TauCeti.inertiaSubgroup K, ψ τ ≠ 0 := by
  have instNeZeroL : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have instRootsPow : ∀ n : ℕ, HasEnoughRootsOfUnity (AlgebraicClosure K) (ℓ ^ n) :=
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
  have hψ_cont : Continuous ψ :=
    he_cont.comp (continuous_toAdd.comp tChar.continuous)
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

/-- **Global-place instantiation of weight-$1$ sharpness**
(`\label{prop:tcb_weight_one_sharpness}`): at every finite prime $v \notin S_\ell$ of any number
field $F$, the completion $F_v$ admits a surjective continuous weight-$1$ Frobenius-equivariant
inertia homomorphism $I_{F_v} \twoheadrightarrow \mathbb{Z}_\ell$. -/
theorem exists_surjective_globalPlace_inertia_hom_of_weight_one (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ sPrimesAboveSet F ℓ) :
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
      ∃ τ : TauCeti.inertiaSubgroup (v.adicCompletion F), ψ τ ≠ 0 :=
  exists_surjective_inertia_hom_padicInt_of_weight_one ℓ
    (coprime_ringChar_adicCompletion_of_notMem hv)

end WeightOneSharpness

end PaperLib.Iwasawa.TateChernBijection
end
