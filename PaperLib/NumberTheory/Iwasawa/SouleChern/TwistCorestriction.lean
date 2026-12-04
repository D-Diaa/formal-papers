/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernStability.TwistPeriodicityChern
public import PaperLib.NumberTheory.Iwasawa.SouleChern.AdamsNewtonPoly
public import PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower

/-!
# Cyclotomic Twist-Corestriction, Periodicity, and Adams–Newton Cokernel Descent

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0`
megatheorems) the cyclotomic twisting,
corestriction, Euler-totient periodicity, coprime-index subgroup/scalar transfer, and modular Adams
projector infrastructure on minimal-locus Galois cohomology for cyclotomic étale Chern characters:

1. **Equivariant Identification Between `ModPowTateTwist` and `ZModTwist`**:
   constructs `modPowEquivSouleZModTwist`, `modPowH2EquivSouleZModTwist`, and
   `minLocusModPowH2EquivZMod`, linking `PadicNakayamaTower.MinLocusModPowH2` directly to
   `TateTwistSurj`.
2. **Cyclotomic Kernel Subgroups and Level-$1$ Surjective Twisting-Corestriction**:
   defines `minLocusCycKer F₀ r m`, proves openness, finite index, and prime-to-$r$ index at
   $m = 1$, and constructs `minLocusTwistCorH2 F₀ r m u w` from weight $u$ (in particular $u = 2$)
   over `minLocusCycKer F₀ r m` to weight $w$ on $G_{F_0, S_r}$, proving unconditional surjectivity
   at $m = 1$ (`surjective_minLocusTwistCorH2_one`) and restriction injectivity.
3. **Soulé Cyclotomic Periodicity and Canonical Reduced Weight (`reducedWeight r w ∈ [2, r]`)**:
   proves invariance of factorial cokernel range hypotheses across `souleShiftEquiv`, constructs
   `minLocusReducedEquiv` at level $m = 1$ ($r \ne 2$), and proves automatic surjectivity onto
   `MinLocusModPowH2 F₀ r w 1` from any map hitting `(reducedWeight r w - 1)!`-multiples at the
   canonical reduced weight.
4. **Coprime-Index Rescaling and Adams–Lagrange Eigenspace Isolation**:
   transfers `HasFactorialCoker` across prime-to-$r$ subgroup indices and prime-to-$r$ scalar
   multiples on `MinLocusPadicH2 F₀ r w`, and applies `lagrangeProj_eigen` to isolate weight-$i$
   eigenspaces on modular K-groups.
-/

public noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.RepresentationChernControl
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.TwistPeriodicityChern
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChern.AdamsNewtonPoly
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower
open PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj
open scoped BigOperators NumberField Topology
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama

open PaperLib

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.TwistCorestriction

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instModulePadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG
  PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj.instNormalModPowCharKer
  PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj.instFiniteIndexModPowCharKer

universe u

/-! ### 1. Equivariant Identification Between `ModPowTateTwist` and `ZModTwist` -/

private theorem charPow_eq_zpowContinuousChar {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) :
    charPow χ w = zpowContinuousChar χ w :=
  ContinuousMonoidHom.ext fun g ↦ by rw [charPow_apply, zpowContinuousChar_apply]

/-- Equivariant additive isomorphism `ModPowTateTwist χ w m ≃+ ZModTwist (zpowContinuousChar χ w) m`
(`\label{def:sc-tcd-zmod-bridge}`). -/
@[expose] def modPowEquivSouleZModTwist {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    ModPowTateTwist χ w m ≃+ ZModTwist (zpowContinuousChar χ w) m where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `G`-equivariance of `modPowEquivSouleZModTwist` (`\label{def:sc-tcd-zmod-bridge}`). -/
@[simp]
theorem modPowEquivSouleZModTwist_smul {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ)
    (g : G) (x : ModPowTateTwist χ w m) :
    modPowEquivSouleZModTwist χ w m (g • x) = g • modPowEquivSouleZModTwist χ w m x := by
  ext1
  change (g • x).val = charScalar (zpowContinuousChar χ w) m g * x.val
  rw [ModPowTateTwist.val_smul, charPow_eq_zpowContinuousChar]

/-- Continuous degree-$2$ cohomology isomorphism between `ModPowTateTwist` and `ZModTwist`
(`\label{def:sc-tcd-zmod-bridge}`). -/
@[expose] def modPowH2EquivSouleZModTwist {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    H2 G (ModPowTateTwist χ w m) ≃+ H2 G (ZModTwist (zpowContinuousChar χ w) m) :=
  explicitCoeff2Equiv G (ModPowTateTwist χ w m) (modPowEquivSouleZModTwist χ w m)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (modPowEquivSouleZModTwist_smul χ w m)

/-- Minimal-locus specialization of `modPowH2EquivSouleZModTwist`
(`\label{def:sc-tcd-zmod-bridge}`). -/
@[expose] def minLocusModPowH2EquivZMod (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) :
    MinLocusModPowH2 F₀ r w m ≃+
      H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
        (ZModTwist (zpowContinuousChar (minLocusChar F₀ r) w) m) :=
  modPowH2EquivSouleZModTwist (minLocusChar F₀ r) w m

/-! ### 2. Cyclotomic Kernel Subgroups and Level-$1$ Twisting-Corestriction -/

/-- Open normal subgroup $\ker(G_{F_0, S_r} \to (\mathbb{Z}/r^m\mathbb{Z})^\times)$ trivializing
mod-$r^m$ cyclotomic Tate twists (`\label{def:sc-tcd-cycker}`). -/
@[expose]
def minLocusCycKer (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (m : ℕ) :
    Subgroup (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)) :=
  modPowCharKer (minLocusChar F₀ r) m

/-- Openness and prime-to-$r$ index of `minLocusCycKer F₀ r 1`
(`\label{thm:sc-tcd-cor-surj}`). -/
theorem isOpen_and_coprime_index_minLocusCycKer_one (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] :
    IsOpen (minLocusCycKer F₀ r 1 : Set (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))) ∧
      Nat.Coprime (minLocusCycKer F₀ r 1).index r ∧
      IsUnit (((minLocusCycKer F₀ r 1).index : ℕ) : ℤ_[r]) :=
  ⟨isOpen_modPowCharKer (minLocusChar F₀ r) 1,
    (coprime_index_modPowCharKer_one (minLocusChar F₀ r)).1,
    (coprime_index_modPowCharKer_one (minLocusChar F₀ r)).2⟩

/-- Restricted continuous $r$-adic cyclotomic character on `minLocusCycKer F₀ r m`
(`\label{def:sc-tcd-cycker}`). -/
@[expose]
def minLocusKerChar (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (m : ℕ) :
    minLocusCycKer F₀ r m →ₜ* ℤ_[r]ˣ :=
  (minLocusChar F₀ r).comp
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtype_val }

/-- Additive identification `ModPowTateTwist (minLocusKerChar F₀ r m) u m ≃+ ZModTwist`
(`\label{def:sc-tcd-cycker}`). -/
@[expose] def kerModPowEquivZMod (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (u : ℤ) (m : ℕ) :
    ModPowTateTwist (minLocusKerChar F₀ r m) u m ≃+
      ZModTwist (zpowContinuousChar (minLocusChar F₀ r) u) m where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `minLocusCycKer F₀ r m`-equivariance of `kerModPowEquivZMod`
(`\label{def:sc-tcd-cycker}`). -/
theorem kerModPowEquivZMod_smul (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (u : ℤ) (m : ℕ)
    (g : minLocusCycKer F₀ r m) (x : ModPowTateTwist (minLocusKerChar F₀ r m) u m) :
    kerModPowEquivZMod F₀ r u m (g • x) = g • kerModPowEquivZMod F₀ r u m x := by
  refine (?_ : kerModPowEquivZMod F₀ r u m (g • x) = kerModPowEquivZMod F₀ r u m x).trans
    (modPowCharKer_smul_zModTwist (minLocusChar F₀ r) m u g (kerModPowEquivZMod F₀ r u m x)).symm
  ext1
  change (g • x).val = x.val
  rw [ModPowTateTwist.val_smul]
  have hg1 : PadicInt.toZModPow m (minLocusChar F₀ r g.1 : ℤ_[r]) = 1 :=
    (mem_modPowCharKer_iff (minLocusChar F₀ r) m g.1).mp g.2
  have hpow : Units.map (PadicInt.toZModPow m).toMonoidHom (minLocusChar F₀ r g.1 ^ u) = 1 := by
    rw [map_zpow]
    have hu1 : Units.map (PadicInt.toZModPow m).toMonoidHom (minLocusChar F₀ r g.1) = 1 :=
      Units.ext hg1
    rw [hu1, one_zpow]
  have hsc : charScalar (charPow (minLocusKerChar F₀ r m) u) m g = 1 := by
    rw [charScalar_apply, charPow_apply]
    exact congrArg Units.val hpow
  rw [hsc, one_mul]

/-- Degree-$2$ cohomology equivalence identifying `ModPowTateTwist` on `minLocusCycKer F₀ r m` with
`ZModTwist` (`\label{def:sc-tcd-cycker}`). -/
@[expose] def kerModPowH2EquivZMod (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (u : ℤ) (m : ℕ) :
    H2 (minLocusCycKer F₀ r m) (ModPowTateTwist (minLocusKerChar F₀ r m) u m) ≃+
      H2 (minLocusCycKer F₀ r m) (ZModTwist (zpowContinuousChar (minLocusChar F₀ r) u) m) :=
  explicitCoeff2Equiv (minLocusCycKer F₀ r m) (ModPowTateTwist (minLocusKerChar F₀ r m) u m)
    (kerModPowEquivZMod F₀ r u m) continuous_of_discreteTopology continuous_of_discreteTopology
    (kerModPowEquivZMod_smul F₀ r u m)

/-- Soulé's minimal-locus twisting-corestriction homomorphism from weight `u` over
`minLocusCycKer F₀ r m` to weight `w` in `MinLocusModPowH2 F₀ r w m`
(`\label{def:sc-tcd-cycker}`). -/
@[expose] def minLocusTwistCorH2 (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (m : ℕ) (u w : ℤ) :
    H2 (minLocusCycKer F₀ r m) (ModPowTateTwist (minLocusKerChar F₀ r m) u m) →+
      MinLocusModPowH2 F₀ r w m :=
  (minLocusModPowH2EquivZMod F₀ r w m).symm.toAddMonoidHom.comp
    ((souleTwistCorH2 (minLocusChar F₀ r) m u w).comp
      (kerModPowH2EquivZMod F₀ r u m).toAddMonoidHom)

/-- **Unconditional Level-$1$ Surjectivity of `minLocusTwistCorH2`**:
for every number field `F₀`, prime `r`, and integer weights `u, w : ℤ` (in particular reducing
target weight `w = (i : ℤ)` to weight `u = 2`), `minLocusTwistCorH2 F₀ r 1 u w` is surjective onto
`MinLocusModPowH2 F₀ r w 1` (`\label{thm:sc-tcd-cor-surj}`). -/
theorem surjective_minLocusTwistCorH2_one (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (u w : ℤ) :
    Function.Surjective (minLocusTwistCorH2 F₀ r 1 u w) :=
  (minLocusModPowH2EquivZMod F₀ r w 1).symm.surjective.comp
    ((injective_res2_and_surjective_souleTwistCorH2_one (minLocusChar F₀ r) u w).2.comp
      (kerModPowH2EquivZMod F₀ r u 1).surjective)

/-! ### 3. Euler-Totient Periodicity and Canonical Reduced-Weight Surjectivity -/

/-- Factorial-cokernel range invariance across `souleShiftEquiv`: hitting every `M!`-multiple in
`MinLocusModPowH2 F₀ r w m` is equivalent to hitting every `M!`-multiple at the shifted weight
`w + k * ((r - 1) * r ^ (m - 1))` (`\label{thm:sc-tcd-periodicity}`). -/
theorem coker_range_iff_souleShift {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2)
    {m : ℕ} (hm : 1 ≤ m) (w k : ℤ) (M : ℕ) (φ : K →+ MinLocusModPowH2 F₀ r w m) :
    (∀ y : MinLocusModPowH2 F₀ r w m, M.factorial • y ∈ φ.range) ↔
      (∀ z : MinLocusModPowH2 F₀ r (w + k * (((r - 1) * r ^ (m - 1) : ℕ) : ℤ)) m,
        M.factorial • z ∈ ((souleShiftEquiv r hr2 F₀ hm w k).toAddMonoidHom.comp φ).range) := by
  let e : MinLocusModPowH2 F₀ r w m ≃+
      MinLocusModPowH2 F₀ r (w + k * (((r - 1) * r ^ (m - 1) : ℕ) : ℤ)) m :=
    souleShiftEquiv r hr2 F₀ hm w k
  constructor
  · intro h z
    obtain ⟨x, hx⟩ := h (e.symm z)
    exact ⟨x, (congrArg e hx).trans ((map_nsmul e M.factorial (e.symm z)).trans
      (congrArg (M.factorial • ·) (e.apply_symm_apply z)))⟩
  · intro h y
    obtain ⟨x, hx⟩ := h (e y)
    have hx' : e (φ x) = M.factorial • e y := hx
    exact ⟨x, e.injective (hx'.trans (map_nsmul e M.factorial y).symm)⟩

/-- Canonical level-$1$ isomorphism `MinLocusModPowH2 F₀ r w 1 ≃+
MinLocusModPowH2 F₀ r (reducedWeight r w : ℤ) 1` into the prime-reduced window `[2, r]` for `r ≠ 2`
(`\label{thm:sc-tcd-periodicity}`). -/
@[expose] def minLocusReducedEquiv (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (w : ℤ) :
    MinLocusModPowH2 F₀ r w 1 ≃+ MinLocusModPowH2 F₀ r (reducedWeight r w : ℤ) 1 :=
  secondTwistShiftEquiv (minLocusChar F₀ r) (le_refl 1)
    (reducedWeight_bounds_and_dvd hr2 w).2.2

/-- Any homomorphism into `MinLocusModPowH2 F₀ r (reducedWeight r w : ℤ) 1` (`r ≠ 2`) hitting every
`(reducedWeight r w - 1)!`-multiple is surjective and transports along `minLocusReducedEquiv.symm`
to a surjective homomorphism onto `MinLocusModPowH2 F₀ r w 1`
(`\label{thm:sc-tcd-periodicity}`). -/
theorem surjective_minLocusModOne_of_reduced_chern {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (w : ℤ)
    (φ : K →+ MinLocusModPowH2 F₀ r (reducedWeight r w : ℤ) 1)
    (hrange : ∀ y, (reducedWeight r w - 1).factorial • y ∈ φ.range) :
    Function.Surjective φ ∧
      Function.Surjective ((minLocusReducedEquiv F₀ r hr2 w).symm.toAddMonoidHom.comp φ) := by
  have hsurj : Function.Surjective φ :=
    (surjective_and_card_le_of_reduced_chern hr2 (minLocusChar F₀ r) w φ hrange).1
  exact ⟨hsurj, (minLocusReducedEquiv F₀ r hr2 w).symm.surjective.comp hsurj⟩

/-! ### 4. Coprime-Index Rescaling and Adams–Lagrange Eigenspace Projection -/

/-- Source subgroup transfer of `HasFactorialCoker` on `MinLocusPadicH2 F₀ r w`
for any subgroup `K₀ ≤ K` of prime-to-$r$ exponent `q`
(`\label{thm:sc-tcd-coker-transfer}`). -/
theorem hasFactorialCoker_of_coprime_subgroup
    {K : Type} [AddCommGroup K] (K₀ : AddSubgroup K)
    (F₀ : Type) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    {q M : ℕ} (hcop : Nat.Coprime q r) (hexp : ∀ a : K, q • a ∈ K₀)
    (ch : K →+ MinLocusPadicH2 F₀ r w) (hcoker : HasFactorialCoker M ch) :
    HasFactorialCoker M (ch.comp K₀.subtype) :=
  hasFactorialCoker_of_coprime_index r K₀ hcop hexp ch hcoker

/-- Target scalar rescaling on `MinLocusPadicH2 F₀ r w`: if `φ : K →+ MinLocusPadicH2 F₀ r w` hits
`(q * M.factorial) • y` for every `y` with `Nat.Coprime q r` and `2 ≤ M`, then dividing `φ` by the
`ℤ_[r]`-unit `(q : ℤ_[r])` yields a homomorphism `ch` satisfying `q • ch x = φ x` and
`HasFactorialCoker M ch` (`\label{thm:sc-tcd-coker-transfer}`). -/
theorem exists_rescaled_chern_of_coprime_multiple {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    {q M : ℕ} (hcop : Nat.Coprime q r) (hM : 2 ≤ M)
    (φ : K →+ MinLocusPadicH2 F₀ r w)
    (hrange : ∀ y : MinLocusPadicH2 F₀ r w, (q * M.factorial) • y ∈ φ.range) :
    ∃ ch : K →+ MinLocusPadicH2 F₀ r w,
      (∀ x : K, q • ch x = φ x) ∧ HasFactorialCoker M ch := by
  obtain ⟨uq, huq⟩ := isUnit_natCast_padicInt_of_coprime hcop
  let invScalar : ℤ_[r] := ((uq⁻¹ : ℤ_[r]ˣ) : ℤ_[r])
  let ch : K →+ MinLocusPadicH2 F₀ r w :=
    (LinearMap.toAddMonoidHom
      (DistribSMul.toLinearMap ℤ_[r] (MinLocusPadicH2 F₀ r w) invScalar)).comp φ
  have hq_ch : ∀ x : K, q • ch x = φ x := fun x ↦ by
    change q • (invScalar • φ x) = φ x
    rw [← padicNatCast_smul_minLocusPadicH2 F₀ r w (invScalar • φ x) q, ← mul_smul, ← huq,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  refine ⟨ch, hq_ch, ⟨hM, fun y ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hrange y
  refine ⟨x, ?_⟩
  change invScalar • φ x = M.factorial • y
  rw [hx, mul_nsmul', ← padicNatCast_smul_minLocusPadicH2 F₀ r w (M.factorial • y) q,
    ← mul_smul, ← huq, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- **Modular Adams–Lagrange Weight Isolation**:
given an Adams operator `ψ` on a `ZMod (r ^ m)`-module `A` annihilated by
`∏_{w=0}^W (X - k^w)` (`i ≤ W`), and a `ZMod (r ^ m)`-linear map `f : A →ₗ[ZMod (r ^ m)] B`
intertwining `ψ` with `(k ^ i) • id` on `B`, the Lagrange projector `P_i` maps `A` into the
`(k ^ i)`-eigenspace of `ψ` and satisfies
`f (P_i a) = (∏_{w ∈ (range (W + 1)).erase i} (k ^ i - k ^ w)) • f a`
(`\label{thm:sc-tcd-coker-transfer}`). -/
theorem adams_lagrange_intertwine
    {r m : ℕ} {A B : Type}
    [AddCommGroup A] [Module (ZMod (r ^ m)) A]
    [AddCommGroup B] [Module (ZMod (r ^ m)) B]
    (ψ : A →ₗ[ZMod (r ^ m)] A) (k : ZMod (r ^ m)) (W i : ℕ) (hiW : i ≤ W)
    (hann : Polynomial.aeval ψ
      (∏ w ∈ Finset.range (W + 1), (Polynomial.X - Polynomial.C (k ^ w))) = 0)
    (f : A →ₗ[ZMod (r ^ m)] B)
    (hf : ∀ a : A, f (ψ a) = (k ^ i) • f a) :
    let P : A →ₗ[ZMod (r ^ m)] A :=
      Polynomial.aeval ψ
        (∏ w ∈ (Finset.range (W + 1)).erase i, (Polynomial.X - Polynomial.C (k ^ w)))
    (∀ a : A, ψ (P a) = (k ^ i) • P a) ∧
      (∀ a : A, f (P a) = (∏ w ∈ (Finset.range (W + 1)).erase i, (k ^ i - k ^ w)) • f a) := by
  intro P
  have heig := (lagrangeProj_eigen ψ k W i hiW hann).1
  refine ⟨heig, ?_⟩
  have hpoly : ∀ p : Polynomial (ZMod (r ^ m)), ∀ a : A,
      f (Polynomial.aeval ψ p a) = Polynomial.eval (k ^ i) p • f a := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      intro a
      rw [map_add, LinearMap.add_apply, map_add, ihp a, ihq a, Polynomial.eval_add, add_smul]
    | monomial n c =>
      intro a
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Algebra.algebraMap_eq_smul_one, mul_smul]
      change f (c • ((ψ ^ n) a)) = c • ((k ^ i) ^ n • f a)
      rw [map_smul]
      congr 1
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, one_smul]
        rfl
      | succ n ihn =>
        rw [pow_succ', pow_succ']
        change f (ψ ((ψ ^ n) a)) = ((k ^ i) * (k ^ i) ^ n) • f a
        rw [hf, ihn, smul_smul]
  intro a
  dsimp only [P]
  rw [hpoly]
  congr 1
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-! ### 5. Concrete Ground Producers over `ℚ` at `r = 5` -/

/-- Scoped primality instance for `5` (`\label{prop:sc-tcd-ground}`). -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete ground verification over `ℚ` at `r = 5` exercising `minLocusTwistCorH2`,
`surjective_minLocusTwistCorH2_one`, `minLocusReducedEquiv`, and `reducedWeight`
(`\label{prop:sc-tcd-ground}`). -/
theorem ground_cyclotomic_twist_descent :
    Function.Surjective (minLocusTwistCorH2 ℚ 5 1 2 3) ∧
      minLocusReducedEquiv ℚ 5 (by omega : 5 ≠ 2) 6 0 = 0 ∧
      reducedWeight 5 6 = 2 := by
  refine ⟨surjective_minLocusTwistCorH2_one ℚ 5 2 3, map_zero _, ?_⟩
  have ⟨_, _, ⟨k, hk⟩⟩ := reducedWeight_bounds_and_dvd (ℓ := 5) (by omega) 6
  rw [totientPeriod_one] at hk
  omega

end PaperLib.NumberTheory.Iwasawa.SouleChern.TwistCorestriction
