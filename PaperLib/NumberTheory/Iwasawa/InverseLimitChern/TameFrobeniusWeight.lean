module

public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Tame.PadicCharacter
public import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
public import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup

import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.NumberTheory.LocalField.UnitsDecomposition
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# Local Tame Inertia Frobenius Weights and Non-Resonance in $\mathbb{Z}_\ell$

Following J. Tate (*Invent. Math.* **36** (1976), 257–274, §2–3) and C. Soulé (*Invent. Math.*
**55** (1979), 251–295, §III), this module establishes the local arithmetic engine underlying
unconditional $\ell$-adic inflation injectivity on degree-two continuous Tate-twist Galois
cohomology:

1. **Residue-cardinality non-resonance in $\mathbb{Z}_\ell$**: for every prime $\ell$, every
   integer $q \ge 2$, every unit $u \in \mathbb{Z}_\ell^\times$ with $(u : \mathbb{Z}_\ell) = q$,
   and every weight $i \in \mathbb{Z}$ with $i \neq 1$ (in particular $i = 2$, where $q \neq q^2$
   in $\mathbb{Z}_\ell$), one has $u^i \neq q$ and $u^i - q \neq 0$ in the integral domain
   $\mathbb{Z}_\ell$, even when $\ell^k \mid q - 1$ so that $q^2 - q \equiv 0 \pmod{\ell^k}$ at
   finite level.
2. **Wild inertia pro-$p$ vanishing and the Iwasawa Frobenius relation**: over any nonarchimedean
   local field $K$ with $\gcd(\ell, \mathrm{char}\,\kappa(K)) = 1$, every continuous homomorphism
   $c : I_K \to \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ vanishes on the pro-$p$ wild inertia
   subgroup $P_K$ and satisfies $c(\varphi \tau \varphi^{-1}) = |\kappa(K)| \cdot c(\tau)$
   additively for every arithmetic Frobenius lift $\varphi \in G_K$, while
   $\chi_{\mathrm{cyc}, \ell}(\varphi) = |\kappa(K)|$ in $\mathbb{Z}_\ell$. Consequently, every
   continuous $G_K$-equivariant homomorphism $I_K \to \mathbb{Z}_\ell(i)$ is trivial whenever
   $i \neq 1$.
3. **Symmetric local-to-global inertia characterization of $S$-unramified Galois extensions**:
   for a finite Galois extension $E / F$ inside $\overline{F}$ and a finite place $v$ of $F$,
   $\mathcal{O}_E$ is unramified over $v$ if and only if local inertia $I_{F_v}$ maps into the
   fixing subgroup of $E$ along any $F$-intertwined Galois homomorphism $G_{F_v} \to G_F$.
   Consequently, local inertia at every $v \notin S$ maps into the fixing subgroup of the maximal
   $S$-ramified extension, and conversely any finite Galois extension fixed by all local inertia
   outside $S$ lies in the maximal $S$-ramified extension.
4. **Concrete zero-axiom specializations and weight-$1$ sharpness**: explicit $\ell = 3$ local
   producers over $\mathbb{Q}_5$ ($5 \not\equiv 1 \pmod 3$) and $\mathbb{Q}_7$
   ($7 \equiv 1 \pmod 3$, where finite-level mod-$3$ vanishing fails since
   $7^2 - 7 = 42 \equiv 0 \pmod 3$, yet $49 \neq 7$ in $\mathbb{Z}_3$), together with an explicit
   surjective continuous $G_K$-equivariant homomorphism
   $I_K \twoheadrightarrow \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ at weight $i = 1$ proving
   strict sharpness of $i \neq 1$.

## Main declarations

* `Iwasawa.InverseLimitChern.padicInt_unit_zpow_ne_natCast_of_gt_one`,
  `Iwasawa.InverseLimitChern.padicInt_unit_zpow_sub_ne_zero_of_gt_one`,
  `Iwasawa.InverseLimitChern.padicInt_natCast_ne_sq_of_gt_one`,
  `Iwasawa.InverseLimitChern.localResidueCard_gt_one`.
* `Iwasawa.InverseLimitChern.continuousMulHom_wildInertia_eq_one`,
  `Iwasawa.InverseLimitChern.continuousMulHom_inertia_conj_arithFrobenius`,
  `Iwasawa.InverseLimitChern.localCyclotomicCharacter_arithFrobeniusLift`,
  `Iwasawa.InverseLimitChern.inertia_twistedHom_eq_one_of_ne_one`,
  `Iwasawa.InverseLimitChern.inertia_twistedHom_eq_one_two`.
* `Iwasawa.InverseLimitChern.sRamifiedFieldSet`,
  `Iwasawa.InverseLimitChern.sRamifiedMaximalField`,
  `Iwasawa.InverseLimitChern.coprime_ringChar_adicCompletion_of_notMem`,
  `Iwasawa.InverseLimitChern.forall_intertwined_inertia_mem_fixingSubgroup_iff_isUnramifiedIn`,
  `Iwasawa.InverseLimitChern.forall_map_inertia_mem_fixingSubgroup_iff_isUnramifiedIn`,
  `Iwasawa.InverseLimitChern.mapOfAlgebra_inertia_mem_fixingSubgroup_of_eq_sSup`,
  `Iwasawa.InverseLimitChern.map_inertia_mem_fixingSubgroup_of_eq_sSup`,
  `Iwasawa.InverseLimitChern.le_of_forall_inertia_le_of_eq_sSup`,
  `Iwasawa.InverseLimitChern.instNormalSSupSRamifiedFieldSet`,
  `Iwasawa.InverseLimitChern.instNormalSRamifiedMaximalField`,
  `Iwasawa.InverseLimitChern.instIsGaloisSRamifiedMaximalField`,
  `Iwasawa.InverseLimitChern.instNormalFixingSubgroupSRamifiedMaximalField`,
  `Iwasawa.InverseLimitChern.sRamifiedGaloisGroup`,
  `Iwasawa.InverseLimitChern.sRamifiedMk`,
  `Iwasawa.InverseLimitChern.sRamifiedMk_apply`,
  `Iwasawa.InverseLimitChern.sUnitKummer_mem_of_eq_sSup`,
  `Iwasawa.InverseLimitChern.sRamifiedCyclotomicChar`,
  `Iwasawa.InverseLimitChern.sRamifiedCyclotomicChar_mk`.
* `Iwasawa.InverseLimitChern.exists_surjective_weight_one_inertiaHom`,
  `Iwasawa.InverseLimitChern.padicFive_three_tame_inertia_vanishing`,
  `Iwasawa.InverseLimitChern.padicSeven_three_split_inertia_vanishing`.
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField TauCeti ValuativeRel
open scoped AdicCompletionExtension NumberField Polynomial Topology

namespace PaperLib.NumberTheory.Iwasawa.InverseLimitChern

/-! ### 1. Residue-Cardinality Powers and Weight Non-Resonance in $\mathbb{Z}_\ell$ -/

section PadicWeightNonResonance

/-- For any prime $\ell$, integer $q > 1$, unit $u \in \mathbb{Z}_\ell^\times$ with
$(u : \mathbb{Z}_\ell) = q$, and integer weight $i \neq 1$, the $i$-th power $u^i$ differs from
$q$ in $\mathbb{Z}_\ell$ (`\label{lem:ilc-tfw-padic-nonresonance}`). -/
theorem padicInt_unit_zpow_ne_natCast_of_gt_one {ℓ : ℕ} [Fact ℓ.Prime] {q : ℕ} (hq : 1 < q)
    {u : ℤ_[ℓ]ˣ} (hu : (u : ℤ_[ℓ]) = (q : ℤ_[ℓ])) {i : ℤ} (hi : i ≠ 1) :
    ((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ≠ (q : ℤ_[ℓ]) := by
  intro hEq
  have hu_eq : u ^ i = u := Units.ext (hEq.trans hu.symm)
  have hsub_one : u ^ (i - 1) = 1 := by
    rw [zpow_sub, zpow_one, hu_eq, mul_inv_cancel]
  let k : ℕ := (i - 1).natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr (sub_ne_zero.mpr hi)
  have huk_one : u ^ k = 1 := by
    rcases Int.natAbs_eq (i - 1) with hpos | hneg
    · rw [← zpow_natCast, ← hpos]
      exact hsub_one
    · have hinv : (u ^ k)⁻¹ = 1 := by
        rw [← zpow_natCast, ← zpow_neg, ← hneg]
        exact hsub_one
      exact inv_eq_one.mp hinv
  have hval_pow : (u : ℤ_[ℓ]) ^ k = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val huk_one
  rw [hu] at hval_pow
  have hnat_eq : q ^ k = 1 := by
    apply Nat.cast_injective (R := ℤ_[ℓ])
    simpa only [Nat.cast_pow, Nat.cast_one] using hval_pow
  exact (ne_of_gt (one_lt_pow₀ hq hk_pos.ne')) hnat_eq

/-- Difference form of `padicInt_unit_zpow_ne_natCast_of_gt_one`: $u^i - q \neq 0$ in
$\mathbb{Z}_\ell$ whenever $q > 1$, $(u : \mathbb{Z}_\ell) = q$, and $i \neq 1$
(`\label{lem:ilc-tfw-padic-nonresonance}`). -/
theorem padicInt_unit_zpow_sub_ne_zero_of_gt_one {ℓ : ℕ} [Fact ℓ.Prime] {q : ℕ} (hq : 1 < q)
    {u : ℤ_[ℓ]ˣ} (hu : (u : ℤ_[ℓ]) = (q : ℤ_[ℓ])) {i : ℤ} (hi : i ≠ 1) :
    ((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - (q : ℤ_[ℓ]) ≠ 0 :=
  sub_ne_zero.mpr (padicInt_unit_zpow_ne_natCast_of_gt_one hq hu hi)

/-- Weight-$2$ specialization $q \neq q^2$ and $q^2 - q \neq 0$ in $\mathbb{Z}_\ell$ for every
integer $q > 1$ (`\label{lem:ilc-tfw-padic-nonresonance}`). -/
theorem padicInt_natCast_ne_sq_of_gt_one (ℓ : ℕ) [Fact ℓ.Prime] {q : ℕ} (hq : 1 < q) :
    (q : ℤ_[ℓ]) ≠ (q : ℤ_[ℓ]) ^ 2 ∧ (q : ℤ_[ℓ]) ^ 2 - (q : ℤ_[ℓ]) ≠ 0 := by
  have hlt : q < q ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_left (Nat.zero_lt_of_lt hq) hq
  have hne : (q : ℤ_[ℓ]) ≠ (q : ℤ_[ℓ]) ^ 2 := fun hEq ↦ by
    have hnat : q = q ^ 2 := by
      apply Nat.cast_injective (R := ℤ_[ℓ])
      simpa only [Nat.cast_pow] using hEq
    exact hlt.ne hnat
  exact ⟨hne, sub_ne_zero.mpr hne.symm⟩

/-- Every nonarchimedean local field $K$ has residue-field cardinality $|\kappa(K)| > 1$
(`\label{lem:ilc-tfw-padic-nonresonance}`). -/
theorem localResidueCard_gt_one (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    1 < Nat.card 𝓀[K] :=
  Finite.one_lt_card

end PadicWeightNonResonance

/-! ### 2. Wild Inertia Pro-$p$ Vanishing and the Tame Iwasawa Frobenius Relation -/

section LocalInertiaVanishing

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Over a nonarchimedean local field $K$, any continuous homomorphism from `inertiaSubgroup K` to
`Multiplicative ℤ_[ℓ]` is trivial on `wildInertiaSubgroup K` when
$\gcd(\ell, \mathrm{char}\,\kappa(K)) = 1$ (`\label{thm:ilc-tfw-local-inertia-vanishing}`). -/
theorem continuousMulHom_wildInertia_eq_one {ℓ : ℕ} [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) (c : inertiaSubgroup K →* Multiplicative ℤ_[ℓ])
    (hc : Continuous c) {σ : Field.absoluteGaloisGroup K} (hσI : σ ∈ inertiaSubgroup K)
    (hσW : σ ∈ wildInertiaSubgroup K) :
    c ⟨σ, hσI⟩ = 1 := by
  let p : ℕ := ringChar 𝓀[K]
  have hCharP : CharP 𝓀[K] p := ringChar.charP 𝓀[K]
  have hProP : IsProP p (wildInertiaSubgroup K) := isProP_wildInertiaSubgroup K p
  let inc : wildInertiaSubgroup K →* inertiaSubgroup K :=
    Subgroup.inclusion (wildInertiaSubgroup_le_inertiaSubgroup K)
  have hinc_cont : Continuous inc := continuous_inclusion (wildInertiaSubgroup_le_inertiaSubgroup K)
  refine Multiplicative.toAdd.injective (PadicInt.ext_of_toZModPow.mp fun n ↦ ?_)
  let toMod : Multiplicative ℤ_[ℓ] →* Multiplicative (ZMod (ℓ ^ n)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).toZModPow n)
      map_one' := by
        change Multiplicative.ofAdd ((0 : ℤ_[ℓ]).toZModPow n) = 1
        rw [map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd ((Multiplicative.toAdd x + Multiplicative.toAdd y).toZModPow n)
          = _
        rw [map_add, ofAdd_add] }
  have htoMod_cont : Continuous toMod :=
    continuous_ofAdd.comp ((PadicInt.continuous_toZModPow n).comp continuous_toAdd)
  let gn : wildInertiaSubgroup K →* Multiplicative (ZMod (ℓ ^ n)) :=
    toMod.comp (c.comp inc)
  have hgn_cont : Continuous gn := htoMod_cont.comp (hc.comp hinc_cont)
  have hker_open : IsOpen (gn.ker : Set (wildInertiaSubgroup K)) :=
    (isOpen_discrete ({1} : Set (Multiplicative (ZMod (ℓ ^ n))))).preimage hgn_cont
  have hp_range : IsPGroup p gn.range := hProP.isPGroup_range gn hker_open
  have hl_amb : IsPGroup ℓ (Multiplicative (ZMod (ℓ ^ n))) :=
    (ZModModule.isPGroup_multiplicative (n := ℓ ^ n) (G := ZMod (ℓ ^ n))).of_pow
  have hl_range : IsPGroup ℓ gn.range := hl_amb.to_subgroup gn.range
  have hSubRange : Subsingleton gn.range := hl_range.subsingleton_of_coprime hp_range hcop
  have hgn_one : gn ⟨σ, hσW⟩ = 1 :=
    congrArg Subtype.val (Subsingleton.elim (⟨gn ⟨σ, hσW⟩, ⟨⟨σ, hσW⟩, rfl⟩⟩ : gn.range) 1)
  have hmod_zero : (Multiplicative.toAdd (c ⟨σ, hσI⟩)).toZModPow n = 0 :=
    Multiplicative.ofAdd.injective hgn_one
  simpa only [toAdd_one, map_zero] using hmod_zero

/-- **Iwasawa relation on $\mathbb{Z}_\ell$-valued inertia characters**: if $\gcd(\ell, p) = 1$,
every continuous homomorphism $c : I_K \to \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ transforms
under conjugation by an arithmetic Frobenius lift $\varphi \in G_K$ as multiplication by
$|\kappa(K)|$ in $\mathbb{Z}_\ell$ (`\label{thm:ilc-tfw-local-inertia-vanishing}`). -/
theorem continuousMulHom_inertia_conj_arithFrobenius {ℓ : ℕ} [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) (c : inertiaSubgroup K →* Multiplicative ℤ_[ℓ])
    (hc : Continuous c) {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
    (τ : inertiaSubgroup K) :
    Multiplicative.toAdd (c ⟨φ * τ.1 * φ⁻¹, (inertiaSubgroup_normal K).conj_mem τ.1 τ.2 φ⟩) =
      (Nat.card 𝓀[K] : ℤ_[ℓ]) * Multiplicative.toAdd (c τ) := by
  let q : ℕ := Nat.card 𝓀[K]
  let τ_conj : inertiaSubgroup K :=
    ⟨φ * τ.1 * φ⁻¹, (inertiaSubgroup_normal K).conj_mem τ.1 τ.2 φ⟩
  have htame : toTameQuotient K τ_conj.1 = toTameQuotient K (τ.1 ^ q) := by
    change toTameQuotient K (φ * τ.1 * φ⁻¹) = toTameQuotient K (τ.1 ^ q)
    rw [map_mul, map_mul, map_inv, map_pow]
    exact hφ.toTameQuotient_mul_toTameQuotient_mul_inv τ.2
  have hdiff_wild : τ_conj.1 * (τ.1 ^ q)⁻¹ ∈ wildInertiaSubgroup K := by
    rw [← toTameQuotient_eq_one_iff, map_mul, map_inv, htame, mul_inv_cancel]
  have hdiff_in : τ_conj.1 * (τ.1 ^ q)⁻¹ ∈ inertiaSubgroup K :=
    (wildInertiaSubgroup_le_inertiaSubgroup K) hdiff_wild
  have hc_one : c ⟨τ_conj.1 * (τ.1 ^ q)⁻¹, hdiff_in⟩ = 1 :=
    continuousMulHom_wildInertia_eq_one hcop c hc hdiff_in hdiff_wild
  have hsub_eq : (⟨τ_conj.1 * (τ.1 ^ q)⁻¹, hdiff_in⟩ : inertiaSubgroup K) =
      τ_conj * (τ ^ q)⁻¹ := Subtype.ext rfl
  rw [hsub_eq, map_mul, map_inv, map_pow] at hc_one
  have hval_eq : Multiplicative.toAdd (c τ_conj) - Multiplicative.toAdd ((c τ) ^ q) = 0 := by
    simpa only [toAdd_mul, toAdd_inv, toAdd_one, sub_eq_add_neg] using
      congrArg Multiplicative.toAdd hc_one
  have hpow_smul : Multiplicative.toAdd ((c τ) ^ q) =
      (q : ℤ_[ℓ]) * Multiplicative.toAdd (c τ) := by
    rw [toAdd_pow, nsmul_eq_mul]
  exact sub_eq_zero.mp (hpow_smul ▸ hval_eq)

/-- On any arithmetic Frobenius lift $\varphi \in G_K$, the $\ell$-adic cyclotomic character away
from $\mathrm{char}\,\kappa(K)$ evaluates to $|\kappa(K)| \in \mathbb{Z}_\ell$, and its square
differs from $|\kappa(K)|$ (`\label{thm:ilc-tfw-local-inertia-vanishing}`). -/
theorem localCyclotomicCharacter_arithFrobeniusLift {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) {φ : Field.absoluteGaloisGroup K}
    (hφ : IsArithFrobeniusLift K φ) :
    ((localCyclotomicCharacter ℓ K φ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (Nat.card 𝓀[K] : ℤ_[ℓ]) ∧
      ((localCyclotomicCharacter ℓ K φ ^ (2 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ≠ (Nat.card 𝓀[K] : ℤ_[ℓ]) := by
  have hEnough : ∀ m : ℕ, HasEnoughRootsOfUnity (AlgebraicClosure K) (ℓ ^ m) := fun m ↦
    hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K (hcop.pow_left m)
  have heq : ((localCyclotomicCharacter ℓ K φ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (Nat.card 𝓀[K] : ℤ_[ℓ]) := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have hln_ne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
    have hNeZeroLn : NeZero (ℓ ^ n) := ⟨hln_ne⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (ℓ ^ n)
    let cMod : ZMod (ℓ ^ n) := ((localCyclotomicCharacter ℓ K φ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n
    let qMod : ZMod (ℓ ^ n) := (Nat.card 𝓀[K] : ZMod (ℓ ^ n))
    have hc_eq : cMod =
        ((cyclotomicCharacter (AlgebraicClosure K) ℓ φ.toRingEquiv : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]).toZModPow n := by
      dsimp only [cMod]
      rw [localCyclotomicCharacter_apply]
    have hφ_cyc : DFunLike.coe (F := Gal(AlgebraicClosure K/K)) φ ζ = ζ ^ cMod.val := by
      rw [hc_eq]
      exact cyclotomicCharacter.spec ℓ φ.toRingEquiv ζ hζ.pow_eq_one
    have hφ_frob : DFunLike.coe (F := Gal(AlgebraicClosure K/K)) φ ζ = ζ ^ Nat.card 𝓀[K] :=
      hφ.apply_of_pow_eq_one (hcop.pow_left n) hζ.pow_eq_one
    have hpow_eq : ζ ^ cMod.val = ζ ^ qMod.val := by
      rw [← hφ_cyc, hφ_frob, pow_eq_pow_mod (Nat.card 𝓀[K]) hζ.pow_eq_one]
      have hq_val : qMod.val = Nat.card 𝓀[K] % ℓ ^ n := ZMod.val_natCast (n := ℓ ^ n) _
      rw [hq_val]
    have hval_eq : cMod.val = qMod.val := hζ.pow_inj (ZMod.val_lt cMod) (ZMod.val_lt qMod) hpow_eq
    simpa only [cMod, qMod, map_natCast] using ZMod.val_injective (ℓ ^ n) hval_eq
  exact ⟨heq, padicInt_unit_zpow_ne_natCast_of_gt_one (localResidueCard_gt_one K) heq (by omega)⟩

/-- **Main Local Tame-Inertia Vanishing Theorem**: for any nonarchimedean local field $K$, prime
$\ell$ coprime to $\mathrm{char}\,\kappa(K)$, and integer weight $i \neq 1$, every continuous
homomorphism $c : I_K \to \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ satisfying
$c(g \tau g^{-1}) = \chi_{\mathrm{cyc}, \ell}(g)^i \cdot c(\tau)$ additively is trivial on $I_K$
(`\label{thm:ilc-tfw-local-inertia-vanishing}`). -/
theorem inertia_twistedHom_eq_one_of_ne_one {ℓ : ℕ} [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) {i : ℤ} (hi : i ≠ 1)
    (c : inertiaSubgroup K →* Multiplicative ℤ_[ℓ]) (hc : Continuous c)
    (hequiv : ∀ (g : Field.absoluteGaloisGroup K) (τ : inertiaSubgroup K),
      Multiplicative.toAdd (c ⟨g * τ.1 * g⁻¹, (inertiaSubgroup_normal K).conj_mem τ.1 τ.2 g⟩) =
        ((localCyclotomicCharacter ℓ K g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * Multiplicative.toAdd (c τ))
    (τ : inertiaSubgroup K) :
    c τ = 1 := by
  obtain ⟨φ, hφ⟩ := exists_isArithFrobeniusLift K
  have hfrob_rel := continuousMulHom_inertia_conj_arithFrobenius hcop c hc hφ τ
  have hequiv_φ := hequiv φ τ
  have hsub_mul :
      (((localCyclotomicCharacter ℓ K φ ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - (Nat.card 𝓀[K] : ℤ_[ℓ])) *
        Multiplicative.toAdd (c τ) = 0 := by
    rw [sub_mul, ← hequiv_φ, hfrob_rel, sub_self]
  have hcyc_φ := (localCyclotomicCharacter_arithFrobeniusLift hcop hφ).1
  have hfactor_ne :
      ((localCyclotomicCharacter ℓ K φ ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - (Nat.card 𝓀[K] : ℤ_[ℓ]) ≠ 0 :=
    padicInt_unit_zpow_sub_ne_zero_of_gt_one (localResidueCard_gt_one K) hcyc_φ hi
  have hval_zero : Multiplicative.toAdd (c τ) = 0 :=
    (mul_eq_zero.mp hsub_mul).resolve_left hfactor_ne
  exact Multiplicative.toAdd.injective (hval_zero.trans toAdd_one.symm)

/-- Weight-$2$ specialization of `inertia_twistedHom_eq_one_of_ne_one` ($q_v \neq q_v^2$ in
$\mathbb{Z}_\ell$) (`\label{thm:ilc-tfw-local-inertia-vanishing}`). -/
theorem inertia_twistedHom_eq_one_two {ℓ : ℕ} [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) (c : inertiaSubgroup K →* Multiplicative ℤ_[ℓ])
    (hc : Continuous c)
    (hequiv : ∀ (g : Field.absoluteGaloisGroup K) (τ : inertiaSubgroup K),
      Multiplicative.toAdd (c ⟨g * τ.1 * g⁻¹, (inertiaSubgroup_normal K).conj_mem τ.1 τ.2 g⟩) =
        ((localCyclotomicCharacter ℓ K g ^ (2 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
          Multiplicative.toAdd (c τ))
    (τ : inertiaSubgroup K) :
    c τ = 1 :=
  inertia_twistedHom_eq_one_of_ne_one hcop (by omega) c hc hequiv τ

end LocalInertiaVanishing

/-! ### 3. Local-to-Global Inertia Inclusion and $S$-Unramified Characterization -/

section LocalGlobalInertiaCriterion

universe u

/-- The generating family of finite Galois subextensions of $\overline{F} / F$ unramified at all
height-one primes outside $S$ (`\label{thm:ilc-tfw-local-global-inertia}`). -/
@[expose]
def sRamifiedFieldSet (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Set (IntermediateField F (AlgebraicClosure F)) :=
  {E : IntermediateField F (AlgebraicClosure F) |
    FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

/-- Exposed supremum subfield for the maximal algebraic extension of $F$ unramified outside $S$,
definitionally equal to `Iwasawa.unramifiedOutsideMaximalField F S` inside `SouleEtaleChern`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
@[expose]
def sRamifiedMaximalField (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    IntermediateField F (AlgebraicClosure F) :=
  sSup (sRamifiedFieldSet F S)

/-- Whenever `primesAboveSet F ℓ ⊆ S` and $v \notin S$, $\ell$ is coprime to the residue
characteristic of the completion `v.adicCompletion F`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
theorem coprime_ringChar_adicCompletion_of_notMem {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S) {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    ℓ.Coprime (ringChar 𝓀[v.adicCompletion F]) := by
  have hnot_mem : (ℓ : 𝓞 F) ∉ v.asIdeal :=
    fun hm ↦ hv (hSℓ (Iwasawa.mem_primesAboveSet_iff.mpr hm))
  have hnot_dvd : ¬ ringChar 𝓀[v.adicCompletion F] ∣ ℓ :=
    mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hnot_mem
  have hp_char : (ringChar 𝓀[v.adicCompletion F]).Prime :=
    CharP.prime_ringChar 𝓀[v.adicCompletion F]
  exact ((Nat.coprime_primes hℓ.out hp_char).mpr fun heq ↦ hnot_dvd (heq ▸ dvd_rfl))

/-- **Symmetric local-inertia criterion for unramifiedness of a finite Galois number-field
extension**: for a finite Galois subextension $E \subseteq \overline{F}$ over a number field $F$,
a finite place $v$ of $F$, an $F$-embedding $j : \overline{F} \to_F \overline{F_v}$, and any map
$\Phi : G_{F_v} \to G_F$ intertwined by $j$, $\mathcal{O}_E$ is unramified over $v$ if and only if
$\Phi$ carries `inertiaSubgroup (v.adicCompletion F)` into `E.fixingSubgroup`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
theorem forall_intertwined_inertia_mem_fixingSubgroup_iff_isUnramifiedIn
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F))
    (Φ : Field.absoluteGaloisGroup (v.adicCompletion F) → Field.absoluteGaloisGroup F)
    (hΦ : ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion F)) (x : AlgebraicClosure F),
      j (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) (Φ τ) x) =
        DFunLike.coe (F := Gal(AlgebraicClosure (v.adicCompletion F)/(v.adicCompletion F))) τ (j x))
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E] :
    (∀ τ ∈ inertiaSubgroup (v.adicCompletion F),
      (Φ τ : Gal(AlgebraicClosure F/F)) ∈ E.fixingSubgroup) ↔
      Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  classical
  let hFinQuotF : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let Kv := v.adicCompletion F
  have hNumFieldE : NumberField E := NumberField.of_module_finite F E
  let ι₁ : E →ₐ[F] AlgebraicClosure Kv := j.comp E.val
  have hmem_range_of_algHom : ∀ (ι₂ : E →ₐ[F] AlgebraicClosure Kv) (x : E),
      ι₂ x ∈ ι₁.fieldRange := by
    intro ι₂ x
    let P : F[X] := minpoly F x
    have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable F x
    have hP_ne : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
    have hPE_ne : P.map (algebraMap F E) ≠ 0 := Polynomial.map_ne_zero hP_ne
    have hPK_ne : P.map (algebraMap F (AlgebraicClosure Kv)) ≠ 0 := Polynomial.map_ne_zero hP_ne
    have hsplit : (P.map (algebraMap F E)).Splits := Normal.splits inferInstance x
    have hnodup_E : (P.map (algebraMap F E)).roots.Nodup :=
      Polynomial.nodup_roots hP_sep.map
    have hnodup_K : (P.map (algebraMap F (AlgebraicClosure Kv))).roots.Nodup :=
      Polynomial.nodup_roots hP_sep.map
    let S_E : Finset E := ⟨(P.map (algebraMap F E)).roots, hnodup_E⟩
    let S_K : Finset (AlgebraicClosure Kv) := ⟨(P.map (algebraMap F (AlgebraicClosure Kv))).roots,
      hnodup_K⟩
    have hmap_sub : S_E.image ι₁ ⊆ S_K := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      have hu_root : Polynomial.aeval u P = 0 := by
        have hr := (Polynomial.mem_roots hPE_ne).mp (Finset.mem_mk.mp hu)
        rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hr
      refine Finset.mem_mk.mpr ((Polynomial.mem_roots hPK_ne).mpr ?_)
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply,
        hu_root, map_zero]
    have hcard_SE : S_E.card = P.natDegree :=
      (Polynomial.splits_iff_card_roots.mp hsplit).trans (Polynomial.natDegree_map _)
    have hcard_img : (S_E.image ι₁).card = P.natDegree :=
      (Finset.card_image_of_injective S_E ι₁.injective).trans hcard_SE
    have hcard_SK_le : S_K.card ≤ P.natDegree :=
      (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
    have himg_eq : S_E.image ι₁ = S_K :=
      Finset.eq_of_subset_of_card_le hmap_sub (hcard_SK_le.trans_eq hcard_img.symm)
    have hι₂_in : ι₂ x ∈ S_K := by
      refine Finset.mem_mk.mpr ((Polynomial.mem_roots hPK_ne).mpr ?_)
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply,
        minpoly.aeval F x, map_zero]
    rw [← himg_eq] at hι₂_in
    rcases Finset.mem_image.mp hι₂_in with ⟨u, _, hu_eq⟩
    exact ⟨u, hu_eq⟩
  have hlocal_equiv : ∀ (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal]
      [Finite (𝓞 E ⧸ w.asIdeal)],
      (∀ τ ∈ inertiaSubgroup Kv, (Φ τ : Gal(AlgebraicClosure F/F)) ∈ E.fixingSubgroup) ↔
        TauCeti.IsUnramified Kv (w.adicCompletion E) := by
    intro w _ _
    let κ : w.adicCompletion E →ₐ[Kv] AlgebraicClosure Kv := IsAlgClosed.lift
    let L₀ : IntermediateField Kv (AlgebraicClosure Kv) := κ.fieldRange
    let eL₀ : w.adicCompletion E ≃ₐ[Kv] L₀ := κ.equivFieldRange
    have hFinComp : FiniteDimensional Kv (w.adicCompletion E) := inferInstance
    have hFinL₀ : FiniteDimensional Kv L₀ := Module.Finite.equiv eL₀.toLinearEquiv
    let instValL₀ := finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) L₀
    let instTopL₀ := finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) L₀
    have instLocL₀ := finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) L₀
    have instExtL₀ := finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) L₀
    have instSepL₀ : Algebra.IsSeparable Kv L₀ := Algebra.IsSeparable.of_integral Kv L₀
    let ι₂ : E →ₐ[F] AlgebraicClosure Kv :=
      (κ.restrictScalars F).comp (IsScalarTower.toAlgHom F E (w.adicCompletion E))
    let ι₂_sub : E →ₐ[F] ι₁.fieldRange :=
      ι₂.codRestrict ι₁.fieldRange.toSubalgebra fun x ↦ hmem_range_of_algHom ι₂ x
    let σ₀_hom : E →ₐ[F] E := ι₁.equivFieldRange.symm.toAlgHom.comp ι₂_sub
    have hσ₀_inj : Function.Injective σ₀_hom.toLinearMap := σ₀_hom.injective
    have hσ₀_surj : Function.Surjective σ₀_hom :=
      LinearMap.injective_iff_surjective.mp hσ₀_inj
    have hrange_eq : Set.range ι₂ = Set.range ι₁ := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact hmem_range_of_algHom ι₂ x
      · rintro ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := hσ₀_surj y
        refine ⟨x, ?_⟩
        have h1 : ι₁.equivFieldRange (σ₀_hom x) = ι₁.equivFieldRange y :=
          congrArg ι₁.equivFieldRange hx
        have h2 : ι₁.equivFieldRange (σ₀_hom x) = ι₂_sub x :=
          ι₁.equivFieldRange.apply_symm_apply (ι₂_sub x)
        exact congrArg Subtype.val (h2.symm.trans h1)
    have hadjoin_L₀ : IntermediateField.adjoin Kv (Set.range ι₁) = L₀ := by
      rw [← hrange_eq]
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨x, rfl⟩
        exact ⟨algebraMap E (w.adicCompletion E) x, rfl⟩
      · intro z hz
        obtain ⟨y, rfl⟩ := hz
        have hGalComp : IsGalois Kv (w.adicCompletion E) := v.isGalois_adicCompletion (w := w)
        let M₀ : IntermediateField Kv (w.adicCompletion E) :=
          IntermediateField.adjoin Kv (Set.range (algebraMap E (w.adicCompletion E)))
        have hfix_bot : M₀.fixingSubgroup = ⊥ := by
          rw [Subgroup.eq_bot_iff_forall]
          intro g hg
          obtain ⟨σ, hσ⟩ := v.decompositionHom_surjective (w := w) g
          have hσ_one : (σ : E ≃ₐ[F] E) = 1 := by
            refine AlgEquiv.ext fun u ↦ ?_
            apply (algebraMap E (w.adicCompletion E)).injective
            rw [AlgEquiv.one_apply, ← v.decompositionHom_algebraMap σ u, hσ]
            exact hg ⟨algebraMap E (w.adicCompletion E) u,
              IntermediateField.subset_adjoin Kv _ ⟨u, rfl⟩⟩
          have hσ_sub : σ = 1 := Subtype.ext hσ_one
          rw [← hσ, hσ_sub, map_one]
        have hM₀_top : M₀ = ⊤ := by
          rw [← IntermediateField.fixedField_fixingSubgroup M₀, hfix_bot,
            IntermediateField.fixedField_bot]
        have hy_M₀ : y ∈ M₀ := hM₀_top ▸ IntermediateField.mem_top
        have hmap_le : M₀.map κ ≤ IntermediateField.adjoin Kv (Set.range ι₂) := by
          rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
          rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          exact IntermediateField.subset_adjoin Kv (Set.range ι₂) ⟨x, rfl⟩
        exact hmap_le ⟨y, hy_M₀, rfl⟩
    have hfix_iff : (∀ τ ∈ inertiaSubgroup Kv,
        (Φ τ : Gal(AlgebraicClosure F/F)) ∈ E.fixingSubgroup) ↔
        inertiaSubgroup Kv ≤ L₀.fixingSubgroup := by
      constructor
      · intro h τ hτ
        let τG : Gal(AlgebraicClosure Kv/Kv) := τ
        have hsub : Set.range ι₁ ⊆
            (IntermediateField.fixedField (Subgroup.zpowers τG) :
              Set (AlgebraicClosure Kv)) := by
          rintro _ ⟨x, rfl⟩
          rw [SetLike.mem_coe, IntermediateField.mem_fixedField_zpowers_iff]
          have hcomm := hΦ τ (x : AlgebraicClosure F)
          have hx_fix : DFunLike.coe (F := Gal(AlgebraicClosure F/F)) (Φ τ)
              (x : AlgebraicClosure F) = (x : AlgebraicClosure F) := h τ hτ x
          change τG (j (x : AlgebraicClosure F)) = j (x : AlgebraicClosure F)
          exact hcomm.symm.trans (congrArg j hx_fix)
        have hL₀_le : L₀ ≤ IntermediateField.fixedField (Subgroup.zpowers τG) := by
          rw [← hadjoin_L₀, IntermediateField.adjoin_le_iff]
          exact hsub
        intro z
        exact (IntermediateField.mem_fixedField_zpowers_iff τG z.1).mp (hL₀_le z.2)
      · intro hle τ hτ x
        have hι₁_mem : ι₁ x ∈ L₀ := by
          rw [← hadjoin_L₀]
          exact IntermediateField.subset_adjoin Kv (Set.range ι₁) ⟨x, rfl⟩
        have hτ_fix : DFunLike.coe (F := Gal(AlgebraicClosure Kv/Kv)) τ (ι₁ x) = ι₁ x :=
          hle hτ ⟨ι₁ x, hι₁_mem⟩
        exact j.injective ((hΦ τ (x : AlgebraicClosure F)).trans hτ_fix)
    have hunr_iff : TauCeti.IsUnramified Kv L₀ ↔ TauCeti.IsUnramified Kv (w.adicCompletion E) :=
      ⟨fun _ ↦ TauCeti.IsUnramified.of_algEquiv eL₀.symm,
        fun _ ↦ TauCeti.IsUnramified.of_algEquiv eL₀⟩
    exact hfix_iff.trans ((inertiaSubgroup_le_fixingSubgroup_iff L₀).trans hunr_iff)
  obtain ⟨P₀, -, hP₀_prime, hP₀_over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal
    (⊥ : Ideal (𝓞 E)) (by simp [Ideal.comap_bot_of_injective (algebraMap (𝓞 F) (𝓞 E))
      (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))])
  have instPrimeP₀ : P₀.IsPrime := hP₀_prime
  have instOverP₀ : P₀.LiesOver v.asIdeal := ⟨hP₀_over.symm⟩
  let w₀ : HeightOneSpectrum (𝓞 E) :=
    ⟨P₀, hP₀_prime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P₀⟩
  have instOverW₀ : w₀.asIdeal.LiesOver v.asIdeal := ⟨hP₀_over.symm⟩
  constructor
  · intro hinert
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro Q hQprime hQover
    have instPrimeQ : Q.IsPrime := hQprime
    have instOverQ : Q.LiesOver v.asIdeal := hQover
    let w : HeightOneSpectrum (𝓞 E) :=
      ⟨Q, hQprime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    have instOverW : w.asIdeal.LiesOver v.asIdeal := hQover
    let instFinW : Finite (𝓞 E ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
    have hunr_w : TauCeti.IsUnramified Kv (w.adicCompletion E) :=
      (hlocal_equiv w).mp hinert
    rw [TauCeti.isUnramified_iff_ramificationIndex_eq_one] at hunr_w
    have hram := v.ramificationIndex_adicCompletion (K := F) (L := E) w
    rwa [hunr_w, eq_comm] at hram
  · intro hur
    let instFinW₀ : Finite (𝓞 E ⧸ w₀.asIdeal) :=
      Ideal.finiteQuotientOfFreeOfNeBot w₀.asIdeal w₀.ne_bot
    have instUnrW₀ : Algebra.IsUnramifiedAt (𝓞 F) w₀.asIdeal :=
      hur w₀.asIdeal w₀.isPrime inferInstance
    have hunr_w₀ : TauCeti.IsUnramified Kv (w₀.adicCompletion E) :=
      v.isUnramified_adicCompletion_of_isUnramifiedAt w₀
    exact (hlocal_equiv w₀).mpr hunr_w₀

/-- Specialization of `forall_intertwined_inertia_mem_fixingSubgroup_iff_isUnramifiedIn` to
`Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F))`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
theorem forall_map_inertia_mem_fixingSubgroup_iff_isUnramifiedIn
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E] :
    (∀ τ ∈ inertiaSubgroup (v.adicCompletion F),
      (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ :
        Gal(AlgebraicClosure F/F)) ∈ E.fixingSubgroup) ↔
      Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  let f : F →+* v.adicCompletion F := algebraMap F (v.adicCompletion F)
  have hex : ∃ j : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F),
      ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion F)) (x : AlgebraicClosure F),
        j (DFunLike.coe (F := Gal(AlgebraicClosure F/F))
          (Field.absoluteGaloisGroup.map f τ) x) =
          DFunLike.coe (F := Gal(AlgebraicClosure (v.adicCompletion F)/(v.adicCompletion F)))
            τ (j x) := by
    let jRing : AlgebraicClosure F →+* AlgebraicClosure (v.adicCompletion F) := by
      let instAlgF : Algebra F (v.adicCompletion F) := f.toAlgebra
      exact (IsAlgClosed.lift :
        AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F)).toRingHom
    have hj_comm : ∀ c : F,
        jRing (algebraMap F (AlgebraicClosure F) c) =
          algebraMap F (AlgebraicClosure (v.adicCompletion F)) c := by
      intro c
      let instAlgF : Algebra F (v.adicCompletion F) := f.toAlgebra
      have hc := (IsAlgClosed.lift :
        AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F)).commutes c
      exact hc
    refine ⟨{ jRing with commutes' := hj_comm }, fun τ x ↦ ?_⟩
    let instAlgF : Algebra F (v.adicCompletion F) := f.toAlgebra
    let g : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F) := IsAlgClosed.lift
    let instAlgClos : Algebra (AlgebraicClosure F) (AlgebraicClosure (v.adicCompletion F)) :=
      g.toAlgebra
    exact absoluteGaloisGroup_mapOfAlgebra_commutes F (v.adicCompletion F) τ x
  obtain ⟨j, hj⟩ := hex
  exact forall_intertwined_inertia_mem_fixingSubgroup_iff_isUnramifiedIn v j
    (Field.absoluteGaloisGroup.map f) hj E

/-- For every finite place $v \notin S$, any $M = \sup (\mathrm{sRamifiedFieldSet}\ F\ S)$, and
any $F$-compatible algebra $\overline{F} \to \overline{F_v}$, `mapOfAlgebra` sends
`inertiaSubgroup (v.adicCompletion F)` into `M.fixingSubgroup`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
theorem mapOfAlgebra_inertia_mem_fixingSubgroup_of_eq_sSup
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M = sSup (sRamifiedFieldSet F S))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    [Algebra (AlgebraicClosure F) (AlgebraicClosure (v.adicCompletion F))]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure (v.adicCompletion F))]
    {τ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hτ : τ ∈ inertiaSubgroup (v.adicCompletion F)) :
    (Field.absoluteGaloisGroup.mapOfAlgebra F (v.adicCompletion F) τ :
      Gal(AlgebraicClosure F/F)) ∈ M.fixingSubgroup := by
  rw [hM, sSup_eq_iSup', IntermediateField.fixingSubgroup_iSup]
  refine Subgroup.mem_iInf.mpr fun E ↦ ?_
  have instFinE : FiniteDimensional F E.1 := E.2.1
  have instGalE : IsGalois F E.1 := E.2.2.1
  exact (forall_intertwined_inertia_mem_fixingSubgroup_iff_isUnramifiedIn v
    (IsScalarTower.toAlgHom F (AlgebraicClosure F) (AlgebraicClosure (v.adicCompletion F)))
    (Field.absoluteGaloisGroup.mapOfAlgebra F (v.adicCompletion F))
    (fun σ x ↦ absoluteGaloisGroup_mapOfAlgebra_commutes F (v.adicCompletion F) σ x)
    E.1).mpr (E.2.2.2 v hv) τ hτ

/-- Specialization of `mapOfAlgebra_inertia_mem_fixingSubgroup_of_eq_sSup` to
`Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F))`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
theorem map_inertia_mem_fixingSubgroup_of_eq_sSup
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M = sSup (sRamifiedFieldSet F S))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    {τ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hτ : τ ∈ inertiaSubgroup (v.adicCompletion F)) :
    (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ :
      Gal(AlgebraicClosure F/F)) ∈ M.fixingSubgroup := by
  rw [hM, sSup_eq_iSup', IntermediateField.fixingSubgroup_iSup]
  refine Subgroup.mem_iInf.mpr fun E ↦ ?_
  have instFinE : FiniteDimensional F E.1 := E.2.1
  have instGalE : IsGalois F E.1 := E.2.2.1
  exact (forall_map_inertia_mem_fixingSubgroup_iff_isUnramifiedIn v E.1).mpr (E.2.2.2 v hv) τ hτ

/-- Converse global criterion: if a finite Galois subextension $E \subseteq \overline{F}$ has its
fixing subgroup containing the image of `inertiaSubgroup (v.adicCompletion F)` at every
$v \notin S$, then $E \le M$ whenever $M = \sup (\mathrm{sRamifiedFieldSet}\ F\ S)$
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
theorem le_of_forall_inertia_le_of_eq_sSup
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M = sSup (sRamifiedFieldSet F S))
    (E : IntermediateField F (AlgebraicClosure F)) [hfin : FiniteDimensional F E]
    [hgal : IsGalois F E]
    (h : ∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ S →
      ∀ τ ∈ inertiaSubgroup (v.adicCompletion F),
        (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ :
          Gal(AlgebraicClosure F/F)) ∈ E.fixingSubgroup) :
    E ≤ M := by
  rw [hM]
  exact le_sSup ⟨hfin, hgal, fun v hv ↦
    (forall_map_inertia_mem_fixingSubgroup_iff_isUnramifiedIn v E).mp (h v hv)⟩

/-- Normality of `sSup (sRamifiedFieldSet F S)` (and hence `sRamifiedMaximalField F S`) over $F$
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
scoped instance instNormalSSupSRamifiedFieldSet (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Normal F ↥(sSup (sRamifiedFieldSet F S)) := by
  have heq : sSup (sRamifiedFieldSet F S) = ⨆ E : sRamifiedFieldSet F S, E.1 :=
    sSup_eq_iSup' (sRamifiedFieldSet F S)
  have instNormE (E : sRamifiedFieldSet F S) : Normal F E.1 := E.2.2.1.to_normal
  rw [heq]
  exact IntermediateField.normal_iSup F (AlgebraicClosure F) (fun E : sRamifiedFieldSet F S ↦ E.1)

/-- Normality of `sRamifiedMaximalField F S` over $F$
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
scoped instance instNormalSRamifiedMaximalField (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Normal F ↥(sRamifiedMaximalField F S) :=
  instNormalSSupSRamifiedFieldSet F S

/-- Galois property of `sRamifiedMaximalField F S` over any number field $F$
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
scoped instance instIsGaloisSRamifiedMaximalField (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsGalois F ↥(sRamifiedMaximalField F S) where
  to_isSeparable := Algebra.IsSeparable.of_integral F _
  to_normal := inferInstance

/-- Exposed Galois group $\mathrm{Gal}(M / F)$ of `sRamifiedMaximalField F S`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
abbrev sRamifiedGaloisGroup (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) : Type u :=
  Gal(↥(sRamifiedMaximalField F S)/F)

/-- Continuous quotient homomorphism `Field.absoluteGaloisGroup F →ₜ* sRamifiedGaloisGroup F S`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
@[expose]
def sRamifiedMk (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Field.absoluteGaloisGroup F →ₜ* sRamifiedGaloisGroup F S :=
  ⟨{ toFun := fun σ ↦
        AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S) (σ : Gal(AlgebraicClosure F/F))
     map_one' := map_one (AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S))
     map_mul' := fun σ τ ↦ map_mul (AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S))
        (σ : Gal(AlgebraicClosure F/F)) (τ : Gal(AlgebraicClosure F/F)) },
    InfiniteGalois.restrictNormalHom_continuous (sRamifiedMaximalField F S)⟩

/-- Evaluation of `sRamifiedMk` via `AlgEquiv.restrictNormalHom`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
@[scoped simp]
theorem sRamifiedMk_apply (F : Type u) [Field F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (σ : Field.absoluteGaloisGroup F) :
    sRamifiedMk F S σ =
      AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S) (σ : Gal(AlgebraicClosure F/F)) := by
  unfold sRamifiedMk
  rfl

/-- Any $\ell^n$-th root $\alpha \in \overline{F}$ of an $S$-unit $u \in S.\mathrm{unit}\ F$ lies
in $M$ whenever $M = \sup (\mathrm{sRamifiedFieldSet}\ F\ S)$ and $S_\ell \subseteq S$
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
theorem sUnitKummer_mem_of_eq_sSup {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M = sSup (sRamifiedFieldSet F S))
    (n : ℕ) (u : S.unit F) {α : AlgebraicClosure F}
    (hα : α ^ ℓ ^ n = algebraMap F (AlgebraicClosure F) ((u : Fˣ) : F)) :
    α ∈ M := by
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have hln_ne : ℓ ^ n ≠ 0 := hln_pos.ne'
  have instNeZeroLn : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ n)
  let E₁ : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζ}
  let Eα : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {α}
  let E₂ : IntermediateField F (AlgebraicClosure F) := E₁ ⊔ Eα
  have hζ_int : IsIntegral F ζ := (hζ.isIntegral hln_pos).tower_top
  have hα_int : IsIntegral F α :=
    (IsIntegral.pow_iff hln_pos).mp (hα ▸ isIntegral_algebraMap)
  have instFinE₁ : FiniteDimensional F E₁ := IntermediateField.adjoin.finiteDimensional hζ_int
  have instFinEα : FiniteDimensional F Eα := IntermediateField.adjoin.finiteDimensional hα_int
  have instFinE₂ : FiniteDimensional F E₂ := inferInstance
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hln_ne] at hα
    exact (Units.ne_zero (u : Fˣ)) ((algebraMap F (AlgebraicClosure F)).injective
      (by simpa using hα.symm))
  have hmap_E₂ : ∀ τ : Gal(AlgebraicClosure F/F), E₂.map τ.toAlgHom ≤ E₂ := by
    intro τ
    change (E₁ ⊔ Eα).map τ.toAlgHom ≤ E₂
    rw [IntermediateField.map_sup]
    refine sup_le ?_ ?_
    · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      have hpow : (τ ζ) ^ ℓ ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      obtain ⟨k, _, hk⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
        (rootsOfUnity.mkOfPowEq (τ ζ) hpow).2
      rw [show τ.toAlgHom ζ = ζ ^ k by simpa using congrArg Units.val hk.symm]
      exact pow_mem (le_sup_left (a := E₁) (b := Eα)
        (IntermediateField.mem_adjoin_simple_self F ζ)) k
    · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      have hτpow : (τ α) ^ ℓ ^ n = α ^ ℓ ^ n := by rw [← map_pow, hα, AlgEquiv.commutes]
      have hpow : (τ α / α) ^ ℓ ^ n = 1 := by rw [div_pow, hτpow, div_self (pow_ne_zero _ hα_ne)]
      obtain ⟨k, _, hk⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
        (rootsOfUnity.mkOfPowEq (τ α / α) hpow).2
      have hmul : τ.toAlgHom α = ζ ^ k * α :=
        (div_eq_iff hα_ne).mp (by simpa using congrArg Units.val hk.symm)
      rw [hmul]
      exact mul_mem
        (pow_mem (le_sup_left (a := E₁) (b := Eα) (IntermediateField.mem_adjoin_simple_self F ζ)) k)
        (le_sup_right (a := E₁) (b := Eα) (IntermediateField.mem_adjoin_simple_self F α))
  have hnorm_E₂ : E₂.fixingSubgroup.Normal := by
    refine ⟨fun σ hσ τ ⟨x, hx⟩ ↦ ?_⟩
    have hτinv : τ⁻¹ x ∈ E₂ := hmap_E₂ τ⁻¹ ⟨x, hx, rfl⟩
    have hfix : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hτinv⟩
    change τ (σ (τ⁻¹ x)) = x
    rw [hfix]
    change (τ * τ⁻¹) x = x
    rw [mul_inv_cancel, AlgEquiv.one_apply]
  have instGalE₂ : IsGalois F E₂ := (InfiniteGalois.normal_iff_isGalois E₂).mp hnorm_E₂
  have hE₂_le : E₂ ≤ M := by
    refine le_of_forall_inertia_le_of_eq_sSup hM E₂ fun v hv τ hτ ↦ ?_
    let Kv := v.adicCompletion F
    let f : F →+* Kv := algebraMap F Kv
    let instAlgFKv : Algebra F Kv := f.toAlgebra
    let jAlg : AlgebraicClosure F →ₐ[F] AlgebraicClosure Kv := IsAlgClosed.lift
    let instAlgClosKv : Algebra (AlgebraicClosure F) (AlgebraicClosure Kv) := jAlg.toAlgebra
    have hcomm : ∀ y : AlgebraicClosure F,
        jAlg (DFunLike.coe (F := Gal(AlgebraicClosure F/F))
          (Field.absoluteGaloisGroup.map f τ) y) =
        DFunLike.coe (F := Gal(AlgebraicClosure Kv/Kv)) τ (jAlg y) :=
      fun y ↦ absoluteGaloisGroup_mapOfAlgebra_commutes F Kv τ y
    have hcop : ℓ.Coprime (ringChar 𝓀[Kv]) := coprime_ringChar_adicCompletion_of_notMem hSℓ hv
    have hp_ndvd : ¬ ringChar 𝓀[Kv] ∣ ℓ ^ n :=
      (CharP.prime_ringChar 𝓀[Kv]).coprime_iff_not_dvd.mp (hcop.pow_left n).symm
    let uKv : Kvˣ := Units.map f.toMonoidHom (u : Fˣ)
    have huKv_mem : uKv ∈ unitFiltration Kv 0 := by
      rw [unitFiltration_zero, Valuation.mem_unitGroup_iff]
      let xKv : Kv := ((u : Fˣ) : v.adicCompletion F)
      change ValuativeRel.valuation Kv xKv = 1
      have hVal_one : Valued.v xKv = 1 :=
        (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v ((u : Fˣ) : F)).trans
          (Set.unit_valuation_eq_one S F u hv)
      have hEquiv := ValuativeRel.isEquiv (ValuativeRel.valuation Kv) Valued.v
      have hle1 : ValuativeRel.valuation Kv xKv ≤ ValuativeRel.valuation Kv 1 :=
        (hEquiv xKv 1).mpr (by rw [hVal_one, map_one])
      have hle2 : ValuativeRel.valuation Kv 1 ≤ ValuativeRel.valuation Kv xKv :=
        (hEquiv 1 xKv).mpr (by rw [hVal_one, map_one])
      exact le_antisymm (by simpa using hle1) (by simpa using hle2)
    have hjζ_pow : (jAlg ζ) ^ ℓ ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    have hjα_pow : (jAlg α) ^ ℓ ^ n = algebraMap Kv (AlgebraicClosure Kv) uKv := by
      rw [← map_pow, hα, jAlg.commutes]
      rfl
    have hjζ_ur : jAlg ζ ∈ maximalUnramifiedExtension Kv (AlgebraicClosure Kv) :=
      mem_maximalUnramifiedExtension_of_pow_eq_one hp_ndvd hjζ_pow
    have hjα_ur : jAlg α ∈ maximalUnramifiedExtension Kv (AlgebraicClosure Kv) :=
      mem_maximalUnramifiedExtension_of_pow_eq hp_ndvd huKv_mem hjα_pow
    have hfix_ζ : DFunLike.coe (F := Gal(AlgebraicClosure F/F))
        (Field.absoluteGaloisGroup.map f τ) ζ = ζ :=
      jAlg.injective ((hcomm ζ).trans (mem_inertiaSubgroup_iff.mp hτ _ hjζ_ur))
    have hfix_α : DFunLike.coe (F := Gal(AlgebraicClosure F/F))
        (Field.absoluteGaloisGroup.map f τ) α = α :=
      jAlg.injective ((hcomm α).trans (mem_inertiaSubgroup_iff.mp hτ _ hjα_ur))
    let σF : Gal(AlgebraicClosure F/F) := Field.absoluteGaloisGroup.map f τ
    have hle_fix : E₂ ≤ IntermediateField.fixedField (Subgroup.zpowers σF) := by
      refine sup_le ?_ ?_
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
          IntermediateField.mem_fixedField_zpowers_iff]
        exact hfix_ζ
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
          IntermediateField.mem_fixedField_zpowers_iff]
        exact hfix_α
    intro z
    exact (IntermediateField.mem_fixedField_zpowers_iff σF z.1).mp (hle_fix z.2)
  exact hE₂_le (le_sup_right (a := E₁) (b := Eα) (IntermediateField.mem_adjoin_simple_self F α))

/-- Normality of the fixing subgroup of `sRamifiedMaximalField F S` in `Gal(AlgebraicClosure F/F)`
(`\label{thm:ilc-tfw-local-global-inertia}`). -/
scoped instance instNormalFixingSubgroupSRamifiedMaximalField (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (sRamifiedMaximalField F S).fixingSubgroup.Normal :=
  (InfiniteGalois.normal_iff_isGalois (sRamifiedMaximalField F S)).mpr inferInstance

/-- Continuous $\ell$-adic cyclotomic character on `sRamifiedGaloisGroup F S` when
$S_\ell \subseteq S$ (`\label{thm:ilc-tfw-local-global-inertia}`). -/
@[expose]
def sRamifiedCyclotomicChar (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S) :
    sRamifiedGaloisGroup F S →ₜ* ℤ_[ℓ]ˣ :=
  let M := sRamifiedMaximalField F S
  let galHom : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ :=
    { toFun := fun σ ↦ localCyclotomicCharacter ℓ F (σ : Field.absoluteGaloisGroup F)
      map_one' := map_one (localCyclotomicCharacter ℓ F)
      map_mul' := fun σ τ ↦ map_mul (localCyclotomicCharacter ℓ F)
        (σ : Field.absoluteGaloisGroup F) (τ : Field.absoluteGaloisGroup F) }
  have hker : M.fixingSubgroup ≤ galHom.ker := by
    intro σ hσ
    let σF : Field.absoluteGaloisGroup F := σ
    change localCyclotomicCharacter ℓ F σF = 1
    rw [localCyclotomicCharacter_apply, cyclotomicCharacter_eq_one_iff]
    intro n t ht
    exact hσ ⟨t, sUnitKummer_mem_of_eq_sSup hSℓ rfl n 1 (by simpa using ht)⟩
  let qBar : Gal(AlgebraicClosure F/F) ⧸ M.fixingSubgroup →* ℤ_[ℓ]ˣ :=
    QuotientGroup.lift M.fixingSubgroup galHom hker
  have hcont_gal : Continuous (fun σ : Gal(AlgebraicClosure F/F) ↦
      localCyclotomicCharacter ℓ F (σ : Field.absoluteGaloisGroup F)) :=
    localCyclotomicCharacter_continuous ℓ F
  have hcont : Continuous qBar :=
    (QuotientGroup.isQuotientMap_mk M.fixingSubgroup).continuous_iff.mpr hcont_gal
  let qEquiv := quotientFixingSubgroupEquiv F (AlgebraicClosure F) M
  ContinuousMonoidHom.comp ⟨qBar, hcont⟩ ⟨qEquiv.symm.toMonoidHom, qEquiv.continuous_invFun⟩

/-- Compatibility `sRamifiedCyclotomicChar ℓ F S hSℓ (sRamifiedMk F S σ) =
localCyclotomicCharacter ℓ F σ` (`\label{thm:ilc-tfw-local-global-inertia}`). -/
theorem sRamifiedCyclotomicChar_mk (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    (σ : Field.absoluteGaloisGroup F) :
    sRamifiedCyclotomicChar ℓ F S hSℓ (sRamifiedMk F S σ) = localCyclotomicCharacter ℓ F σ := by
  let M := sRamifiedMaximalField F S
  let σG : Gal(AlgebraicClosure F/F) := σ
  let galHom : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ :=
    { toFun := fun τ ↦ localCyclotomicCharacter ℓ F (τ : Field.absoluteGaloisGroup F)
      map_one' := map_one (localCyclotomicCharacter ℓ F)
      map_mul' := fun τ₁ τ₂ ↦ map_mul (localCyclotomicCharacter ℓ F)
        (τ₁ : Field.absoluteGaloisGroup F) (τ₂ : Field.absoluteGaloisGroup F) }
  have hker : M.fixingSubgroup ≤ galHom.ker := by
    intro τ hτ
    let τF : Field.absoluteGaloisGroup F := τ
    change localCyclotomicCharacter ℓ F τF = 1
    rw [localCyclotomicCharacter_apply, cyclotomicCharacter_eq_one_iff]
    intro n t ht
    exact hτ ⟨t, sUnitKummer_mem_of_eq_sSup hSℓ rfl n 1 (by simpa using ht)⟩
  have hsymm : (quotientFixingSubgroupEquiv F (AlgebraicClosure F) M).symm
      (AlgEquiv.restrictNormalHom M σG) = (σG : Gal(AlgebraicClosure F/F) ⧸ M.fixingSubgroup) :=
    quotientFixingSubgroupEquiv_symm_restrictNormalHom σG
  rw [sRamifiedMk_apply]
  change QuotientGroup.lift M.fixingSubgroup galHom hker
      ((quotientFixingSubgroupEquiv F (AlgebraicClosure F) M).symm
        (AlgEquiv.restrictNormalHom M σG)) = localCyclotomicCharacter ℓ F σ
  rw [hsymm, QuotientGroup.lift_mk']
  rfl

end LocalGlobalInertiaCriterion

/-! ### 4. Weight-$1$ Sharpness and Concrete Local Producers ($\mathbb{Q}_5, \mathbb{Q}_7$) -/

section ConcreteExamplesAndSharpness

/-- **Sharpness at weight $i = 1$**: over every nonarchimedean local field $K$ and prime $\ell$
coprime to $\mathrm{char}\,\kappa(K)$, there exists a continuous **surjective** (hence non-trivial)
homomorphism $c : I_K \to \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ satisfying
$c(g \tau g^{-1}) = \chi_{\mathrm{cyc}, \ell}(g)^1 \cdot c(\tau)$ additively for all $g \in G_K$
and $\tau \in I_K$, demonstrating that $i \neq 1$ in `inertia_twistedHom_eq_one_of_ne_one` cannot
be omitted (`\label{thm:ilc-tfw-sharpness-and-examples}`). -/
theorem exists_surjective_weight_one_inertiaHom (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (ringChar 𝓀[K])) :
    ∃ c : inertiaSubgroup K →* Multiplicative ℤ_[ℓ],
      Continuous c ∧ Function.Surjective c ∧ c ≠ 1 ∧
        ∀ (g : Field.absoluteGaloisGroup K) (τ : inertiaSubgroup K),
          Multiplicative.toAdd
              (c ⟨g * τ.1 * g⁻¹, (inertiaSubgroup_normal K).conj_mem τ.1 τ.2 g⟩) =
            ((localCyclotomicCharacter ℓ K g ^ (1 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
              Multiplicative.toAdd (c τ) := by
  have instEnough : ∀ n : ℕ, HasEnoughRootsOfUnity (AlgebraicClosure K) (ℓ ^ n) := fun n ↦
    hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K (hcop.pow_left n)
  obtain ⟨eLin⟩ := TauCeti.PadicTateTwist.nonempty_linearEquiv ℓ (AlgebraicClosure K)
  have he_symm_cont : Continuous eLin.symm := by
    have hfun : ⇑eLin.symm = fun a : ℤ_[ℓ] ↦ a • eLin.symm 1 :=
      funext fun a ↦ by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hfun]
    exact continuous_id.smul continuous_const
  let eHomeo := he_symm_cont.homeoOfEquivCompactToT2 (f := eLin.symm.toEquiv)
  have he_cont : Continuous eLin := eHomeo.symm.continuous
  let eMul :
      Multiplicative (TauCeti.PadicTateTwist ℓ (AlgebraicClosure K)) →* Multiplicative ℤ_[ℓ] :=
    { toFun := fun x ↦ Multiplicative.ofAdd (eLin (Multiplicative.toAdd x))
      map_one' := by
        change Multiplicative.ofAdd (eLin 0) = 1
        rw [map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (eLin (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add, ofAdd_add] }
  have heMul_cont : Continuous eMul :=
    continuous_ofAdd.comp (he_cont.comp continuous_toAdd)
  let c : inertiaSubgroup K →* Multiplicative ℤ_[ℓ] :=
    eMul.comp (inertiaPadicTameCharacter K hcop).toMonoidHom
  have hc_cont : Continuous c := heMul_cont.comp (inertiaPadicTameCharacter K hcop).continuous
  have hc_surj : Function.Surjective c := fun y ↦ by
    obtain ⟨σ, hσ⟩ := inertiaPadicTameCharacter_surjective K hcop
      (Multiplicative.ofAdd (eLin.symm (Multiplicative.toAdd y)))
    refine ⟨σ, ?_⟩
    change Multiplicative.ofAdd (eLin (Multiplicative.toAdd (inertiaPadicTameCharacter K hcop σ)))
      = y
    rw [hσ, toAdd_ofAdd, eLin.apply_symm_apply, ofAdd_toAdd]
  have hc_ne : c ≠ 1 := by
    intro hc1
    obtain ⟨σ, hσ⟩ := hc_surj (Multiplicative.ofAdd (1 : ℤ_[ℓ]))
    rw [hc1, MonoidHom.one_apply] at hσ
    exact one_ne_zero (Multiplicative.ofAdd.injective hσ.symm)
  refine ⟨c, hc_cont, hc_surj, hc_ne, fun g τ ↦ ?_⟩
  let gG : Gal(AlgebraicClosure K/K) := g
  have hconj :
      inertiaPadicTameCharacter K hcop
          ⟨g * τ.1 * g⁻¹, (inertiaSubgroup_normal K).conj_mem τ.1 τ.2 g⟩ =
        .ofAdd (TauCeti.PadicTateTwist.galoisRepresentation gG
          (inertiaPadicTameCharacter K hcop τ).toAdd) :=
    inertiaPadicTameCharacter_conj (hℓ := hcop) gG τ.2
  change eLin (Multiplicative.toAdd (inertiaPadicTameCharacter K hcop
      ⟨g * τ.1 * g⁻¹, (inertiaSubgroup_normal K).conj_mem τ.1 τ.2 g⟩)) =
    ((localCyclotomicCharacter ℓ K g ^ (1 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
      eLin (Multiplicative.toAdd (inertiaPadicTameCharacter K hcop τ))
  rw [hconj, toAdd_ofAdd, TauCeti.PadicTateTwist.galoisRepresentation_apply_eq_smul,
    eLin.map_smul, smul_eq_mul, zpow_one, localCyclotomicCharacter_apply]

/-- **Concrete Producer 1 ($\mathbb{Q}_5$ at $\ell = 3$, inert prime $5 \equiv 2 \pmod 3$)**:
verifies $\gcd(3, \mathrm{char}\,\kappa(\mathbb{Q}_5)) = 1$, $|\kappa(\mathbb{Q}_5)| = 5$,
$5 \neq 25$ in $\mathbb{Z}_3$, triviality of all weight-$2$ continuous
$G_{\mathbb{Q}_5}$-equivariant inertia homomorphisms, and existence of a surjective weight-$1$
inertia homomorphism (`\label{thm:ilc-tfw-sharpness-and-examples}`). -/
theorem padicFive_three_tame_inertia_vanishing :
    let hPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let hPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nat.Coprime 3 (ringChar 𝓀[ℚ_[5]]) ∧
      Nat.card 𝓀[ℚ_[5]] = 5 ∧
      ((5 : ℕ) : ℤ_[3]) ≠ ((5 : ℕ) : ℤ_[3]) ^ 2 ∧
      (∀ (c : inertiaSubgroup ℚ_[5] →* Multiplicative ℤ_[3]), Continuous c →
        (∀ (g : Field.absoluteGaloisGroup ℚ_[5]) (τ : inertiaSubgroup ℚ_[5]),
          Multiplicative.toAdd
              (c ⟨g * τ.1 * g⁻¹, (inertiaSubgroup_normal ℚ_[5]).conj_mem τ.1 τ.2 g⟩) =
            ((localCyclotomicCharacter 3 ℚ_[5] g ^ (2 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) *
              Multiplicative.toAdd (c τ)) →
        ∀ τ : inertiaSubgroup ℚ_[5], c τ = 1) ∧
      ∃ c₁ : inertiaSubgroup ℚ_[5] →* Multiplicative ℤ_[3],
        Continuous c₁ ∧ Function.Surjective c₁ := by
  let hPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let hPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Nat.card 𝓀[ℚ_[5]] = 5 := Padic.natCard_residueField 5
  have hchar_card : ringChar 𝓀[ℚ_[5]] ∣ Nat.card 𝓀[ℚ_[5]] := by
    let instFin5 := Fintype.ofFinite 𝓀[ℚ_[5]]
    obtain ⟨d, -, hpow⟩ := FiniteField.card 𝓀[ℚ_[5]] (ringChar 𝓀[ℚ_[5]])
    rw [Nat.card_eq_fintype_card, hpow]
    exact dvd_pow_self _ d.ne_zero
  rw [hcard] at hchar_card
  have hchar_eq : ringChar 𝓀[ℚ_[5]] = 5 :=
    ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar 𝓀[ℚ_[5]]) (by decide)).mp hchar_card)
  have hcop : Nat.Coprime 3 (ringChar 𝓀[ℚ_[5]]) := by
    rw [hchar_eq]
    decide
  obtain ⟨c₁, hc₁_cont, hc₁_surj, -, -⟩ := exists_surjective_weight_one_inertiaHom ℚ_[5] hcop
  exact ⟨hcop, hcard, (padicInt_natCast_ne_sq_of_gt_one 3 (q := 5) (by decide)).1,
    fun c hc heq τ ↦ inertia_twistedHom_eq_one_two hcop c hc heq τ,
    ⟨c₁, hc₁_cont, hc₁_surj⟩⟩

/-- **Concrete Producer 2 ($\mathbb{Q}_7$ at $\ell = 3$, split prime $7 \equiv 1 \pmod 3$)**:
at finite mod-$3$ level, $7^2 - 7 = 42 \equiv 0 \pmod 3$ vanishes in `ZMod 3`, obstructing
finite-level mod-$3$ inflation injectivity, whereas in $\mathbb{Z}_3$, $7^2 - 7 = 42 \neq 0$,
yielding unconditional $\mathbb{Z}_3(2)$-equivariant inertia vanishing over $\mathbb{Q}_7$
(`\label{thm:ilc-tfw-sharpness-and-examples}`). -/
theorem padicSeven_three_split_inertia_vanishing :
    let hPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let hPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
    (((7 : ℕ) : ZMod 3) ^ 2 - ((7 : ℕ) : ZMod 3) = 0) ∧
      (((7 : ℕ) : ℤ_[3]) ^ 2 - ((7 : ℕ) : ℤ_[3]) ≠ 0) ∧
      Nat.Coprime 3 (ringChar 𝓀[ℚ_[7]]) ∧
      (∀ (c : inertiaSubgroup ℚ_[7] →* Multiplicative ℤ_[3]), Continuous c →
        (∀ (g : Field.absoluteGaloisGroup ℚ_[7]) (τ : inertiaSubgroup ℚ_[7]),
          Multiplicative.toAdd
              (c ⟨g * τ.1 * g⁻¹, (inertiaSubgroup_normal ℚ_[7]).conj_mem τ.1 τ.2 g⟩) =
            ((localCyclotomicCharacter 3 ℚ_[7] g ^ (2 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) *
              Multiplicative.toAdd (c τ)) →
        ∀ τ : inertiaSubgroup ℚ_[7], c τ = 1) := by
  let hPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let hPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : Nat.card 𝓀[ℚ_[7]] = 7 := Padic.natCard_residueField 7
  have hchar_card : ringChar 𝓀[ℚ_[7]] ∣ Nat.card 𝓀[ℚ_[7]] := by
    let instFin7 := Fintype.ofFinite 𝓀[ℚ_[7]]
    obtain ⟨d, -, hpow⟩ := FiniteField.card 𝓀[ℚ_[7]] (ringChar 𝓀[ℚ_[7]])
    rw [Nat.card_eq_fintype_card, hpow]
    exact dvd_pow_self _ d.ne_zero
  rw [hcard] at hchar_card
  have hchar_eq : ringChar 𝓀[ℚ_[7]] = 7 :=
    ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar 𝓀[ℚ_[7]]) (by decide)).mp hchar_card)
  have hcop : Nat.Coprime 3 (ringChar 𝓀[ℚ_[7]]) := by
    rw [hchar_eq]
    decide
  exact ⟨by decide, (padicInt_natCast_ne_sq_of_gt_one 3 (q := 7) (by decide)).2, hcop,
    fun c hc heq τ ↦ inertia_twistedHom_eq_one_two hcop c hc heq τ⟩

end ConcreteExamplesAndSharpness

end PaperLib.NumberTheory.Iwasawa.InverseLimitChern
