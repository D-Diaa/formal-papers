/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialKaroubi
public import PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist

/-!
# Continuous Galois Mod-$r^m$ Tate-Twist Towers, Periodicity, and Twisting-Corestriction

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0`
megatheorems), depending solely on
`SimplicialKaroubi`, `SouleTwistSurj.TateTwistSurj`, and `TateTwistCohomology.CyclotomicTwist`:

1. **Equivariant Identification Between `ModPowTateTwist` and `ZModTwist` + Level Transitions**:
   proves `modPowEquivSouleZMod` and continuous `H2` equivalence `modPowH2EquivSouleZMod`, defines
   `modPowSecondStep χ w h` (`m ≤ n`), and proves `modPowSecondStep_refl`, `modPowSecondStep_comp`,
   one-step coherence promotion `modPowSecondStep_le_of_step`, and $r^m$-annihilation on
   `H2 G (ModPowTateTwist χ w m)`.
2. **Cyclotomic Kernel Subgroups and Level-$1$ Surjective `ModPowTateTwist` Corestriction**:
   constructs `modPowSouleTwistCorH2 χ m u w` from weight `u` (in particular `u = 2`) over
   `modPowCharKer χ m` to weight `w` on `G`, proving unconditional surjectivity at level `m = 1`
   (`surjective_modPowSouleTwistCorH2_one`) and restriction injectivity for any topological group
   `G`.
3. **Euler-Totient Periodicity `(r - 1) * r ^ (m - 1)` and Prime-Reduced Weight Surjectivity**:
   proves Euler-totient periodicity on `ModPowTateTwist χ w m` and `H2 G (ModPowTateTwist χ w m)`
   (`modPowTwistPeriodH2Equiv`), constructs the canonical reduced weight `cycReducedWeight r w ∈
   [2, r]` (`r ≠ 2`) with `(cycReducedWeight r w - 1)!` coprime to `r`, and proves automatic
   level-$1$ surjectivity onto `H2 G (ModPowTateTwist χ w 1)` from any homomorphism hitting
   `(cycReducedWeight r w - 1)!`-multiples at the reduced weight.
-/

public noncomputable section

open Function TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialKaroubi
open PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj
open scoped BigOperators Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisTwistTower

attribute [local instance]
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulPadicInt
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instModulePadicInt
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG
  PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj.instNormalModPowCharKer
  PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj.instFiniteIndexModPowCharKer

universe u

/-! ### 1. `ModPowTateTwist` $\leftrightarrow$ `ZModTwist` and Level-Transition Functoriality -/

private theorem charPow_eq_zpowChar {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) :
    charPow χ w = zpowContinuousChar χ w :=
  ContinuousMonoidHom.ext fun g ↦ by rw [charPow_apply, zpowContinuousChar_apply]

/-- Equivariant additive isomorphism `ModPowTateTwist χ w m ≃+ ZModTwist (zpowContinuousChar χ w) m`
(`\label{def:sc-gtt-tower}`). -/
@[expose] def modPowEquivSouleZMod {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    ModPowTateTwist χ w m ≃+ ZModTwist (zpowContinuousChar χ w) m where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `G`-equivariance of `modPowEquivSouleZMod` (`\label{def:sc-gtt-tower}`). -/
theorem modPowEquivSouleZMod_smul {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ)
    (g : G) (x : ModPowTateTwist χ w m) :
    modPowEquivSouleZMod χ w m (g • x) = g • modPowEquivSouleZMod χ w m x := by
  ext1
  change (g • x).val = charScalar (zpowContinuousChar χ w) m g * x.val
  rw [ModPowTateTwist.val_smul, charPow_eq_zpowChar]

/-- Continuous degree-$2$ cohomology equivalence between `ModPowTateTwist` and `ZModTwist`
(`\label{def:sc-gtt-tower}`). -/
@[expose] def modPowH2EquivSouleZMod {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    H2 G (ModPowTateTwist χ w m) ≃+ H2 G (ZModTwist (zpowContinuousChar χ w) m) :=
  explicitCoeff2Equiv G (ModPowTateTwist χ w m) (modPowEquivSouleZMod χ w m)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (modPowEquivSouleZMod_smul χ w m)

/-- Every element of `H2 G (ModPowTateTwist χ w m)` is annihilated by `r ^ m`
(`\label{thm:sc-gtt-step}`). -/
theorem pow_nsmul_modPowH2_eq_zero {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ)
    (y : H2 G (ModPowTateTwist χ w m)) :
    (r ^ m) • y = 0 := by
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    rw [← QuotientAddGroup.mk_nsmul]
    have hz : (r ^ m) • z = 0 := by
      refine Subtype.ext (funext fun q ↦ ?_)
      change (r ^ m) • z.1 q = 0
      exact ModPowTateTwist.pow_nsmul_eq_zero χ w m (z.1 q)
    rw [hz, QuotientAddGroup.mk_zero]

/-- Degree-$2$ level transition `H2 G (ModPowTateTwist χ w n) →+ H2 G (ModPowTateTwist χ w m)` for
`m ≤ n` (`\label{def:sc-gtt-tower}`). -/
@[expose] def modPowSecondStep {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ)
    {m n : ℕ} (h : m ≤ n) :
    H2 G (ModPowTateTwist χ w n) →+ H2 G (ModPowTateTwist χ w m) :=
  explicitCoeff2 G (ModPowTateTwist χ w n)
    { toFun := modPowReduce χ w h
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant χ w h }
    continuous_of_discreteTopology

/-- Identity transition `modPowSecondStep χ w (le_refl m) = AddMonoidHom.id _`
(`\label{thm:sc-gtt-step}`). -/
@[simp]
theorem modPowSecondStep_refl {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    modPowSecondStep χ w (le_refl m) = AddMonoidHom.id (H2 G (ModPowTateTwist χ w m)) := by
  have hid : ({ toFun := modPowReduce χ w (le_refl m)
                map_zero' := map_zero _
                map_add' := map_add _
                map_smul' := modPowReduce_equivariant χ w (le_refl m) } :
      ModPowTateTwist χ w m →+[G] ModPowTateTwist χ w m) = DistribMulActionHom.id G :=
    DistribMulActionHom.ext fun x ↦ LinearMap.congr_fun (modPowReduce_self χ w m) x
  have heq : modPowSecondStep χ w (le_refl m) =
      explicitCoeff2 G (ModPowTateTwist χ w m) (DistribMulActionHom.id G) continuous_id := by
    unfold modPowSecondStep
    congr 1
  rw [heq, explicitCoeff2_id]

/-- Composition law `(modPowSecondStep χ w h₁).comp (modPowSecondStep χ w h₂) =
modPowSecondStep χ w (h₁.trans h₂)` (`\label{thm:sc-gtt-step}`). -/
theorem modPowSecondStep_comp {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ)
    {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    (modPowSecondStep χ w h₁).comp (modPowSecondStep χ w h₂) =
      modPowSecondStep χ w (h₁.trans h₂) := by
  let f₁ : ModPowTateTwist χ w m →+[G] ModPowTateTwist χ w k :=
    { toFun := modPowReduce χ w h₁
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant χ w h₁ }
  let f₂ : ModPowTateTwist χ w n →+[G] ModPowTateTwist χ w m :=
    { toFun := modPowReduce χ w h₂
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant χ w h₂ }
  let f₁₂ : ModPowTateTwist χ w n →+[G] ModPowTateTwist χ w k :=
    { toFun := modPowReduce χ w (h₁.trans h₂)
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant χ w (h₁.trans h₂) }
  have hcomp : f₁.comp f₂ = f₁₂ :=
    DistribMulActionHom.ext fun x ↦ LinearMap.congr_fun (modPowReduce_comp_modPowReduce χ w h₁ h₂) x
  change (explicitCoeff2 G _ f₁ continuous_of_discreteTopology).comp
      (explicitCoeff2 G _ f₂ continuous_of_discreteTopology) =
    explicitCoeff2 G _ f₁₂ continuous_of_discreteTopology
  rw [← explicitCoeff2_comp]
  congr 1

/-- Promotion of one-step transition compatibility `m + 1 → m` to arbitrary `m ≤ n`
(`\label{thm:sc-gtt-step}`). -/
theorem modPowSecondStep_le_of_step {K : Type*} [AddCommGroup K] {r : ℕ} [Fact r.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ)
    (chMod : ∀ m : ℕ, K →+ H2 G (ModPowTateTwist χ w m))
    (hstep : ∀ (m : ℕ) (x : K), modPowSecondStep χ w (Nat.le_succ m) (chMod (m + 1) x) = chMod m x)
    {m n : ℕ} (h : m ≤ n) (x : K) :
    modPowSecondStep χ w h (chMod n x) = chMod m x := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [modPowSecondStep_refl, AddMonoidHom.id_apply]
  | succ k hmk ih =>
    have hc := DFunLike.congr_fun (modPowSecondStep_comp χ w hmk (Nat.le_succ k)) (chMod (k + 1) x)
    dsimp only [AddMonoidHom.comp_apply] at hc
    rw [← hc, hstep k x, ih]

/-! ### 2. Cyclotomic Kernel Restriction and Level-$1$ Twisting-Corestriction -/

/-- Restricted continuous $r$-adic character on `modPowCharKer χ m`
(`\label{def:sc-gtt-cor}`). -/
@[expose] def kerRestrictedChar {r : ℕ} [Fact r.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) :
    modPowCharKer χ m →ₜ* ℤ_[r]ˣ :=
  χ.comp
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtype_val }

/-- Additive identification `ModPowTateTwist (kerRestrictedChar χ m) u m ≃+ ZModTwist` on
`modPowCharKer χ m` (`\label{def:sc-gtt-cor}`). -/
@[expose] def kerModPowEquivSouleZMod {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (u : ℤ) (m : ℕ) :
    ModPowTateTwist (kerRestrictedChar χ m) u m ≃+ ZModTwist (zpowContinuousChar χ u) m where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `modPowCharKer χ m`-equivariance of `kerModPowEquivSouleZMod`
(`\label{def:sc-gtt-cor}`). -/
theorem kerModPowEquivSouleZMod_smul {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (u : ℤ) (m : ℕ)
    (g : modPowCharKer χ m) (x : ModPowTateTwist (kerRestrictedChar χ m) u m) :
    kerModPowEquivSouleZMod χ u m (g • x) = g • kerModPowEquivSouleZMod χ u m x := by
  rw [modPowCharKer_smul_zModTwist χ m u g]
  ext1
  change (g • x).val = x.val
  rw [ModPowTateTwist.val_smul]
  have hg1 : PadicInt.toZModPow m (χ g.1 : ℤ_[r]) = 1 :=
    (mem_modPowCharKer_iff χ m g.1).mp g.2
  have hpow : Units.map (PadicInt.toZModPow m).toMonoidHom (χ g.1 ^ u) = 1 := by
    rw [map_zpow]
    have hu1 : Units.map (PadicInt.toZModPow m).toMonoidHom (χ g.1) = 1 := Units.ext hg1
    rw [hu1, one_zpow]
  have hsc : charScalar (charPow (kerRestrictedChar χ m) u) m g = 1 := by
    rw [charScalar_apply, charPow_apply]
    exact congrArg Units.val hpow
  rw [hsc, one_mul]

/-- Soulé's `ModPowTateTwist` degree-$2$ twisting-corestriction homomorphism from weight `u` on
`modPowCharKer χ m` to weight `w` on `G` (`\label{def:sc-gtt-cor}`). -/
@[expose] def modPowSouleTwistCorH2 {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) (u w : ℤ) :
    H2 (modPowCharKer χ m) (ModPowTateTwist (kerRestrictedChar χ m) u m) →+
      H2 G (ModPowTateTwist χ w m) :=
  (modPowH2EquivSouleZMod χ w m).symm.toAddMonoidHom.comp
    ((souleTwistCorH2 χ m u w).comp
      (explicitCoeff2Equiv (modPowCharKer χ m) (ModPowTateTwist (kerRestrictedChar χ m) u m)
        (kerModPowEquivSouleZMod χ u m) continuous_of_discreteTopology
        continuous_of_discreteTopology (kerModPowEquivSouleZMod_smul χ u m)).toAddMonoidHom)

/-- **Unconditional Level-$1$ Surjectivity of `modPowSouleTwistCorH2`**:
at level `m = 1`, `modPowSouleTwistCorH2 χ 1 u w` is surjective onto
`H2 G (ModPowTateTwist χ w 1)` for all integer weights `u, w : ℤ`
(`\label{thm:sc-gtt-cor-surj}`). -/
theorem surjective_modPowSouleTwistCorH2_one {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* ℤ_[r]ˣ) (u w : ℤ) :
    Function.Surjective (modPowSouleTwistCorH2 χ 1 u w) :=
  (modPowH2EquivSouleZMod χ w 1).symm.surjective.comp
    ((injective_res2_and_surjective_souleTwistCorH2_one χ u w).2.comp
      (explicitCoeff2Equiv (modPowCharKer χ 1) (ModPowTateTwist (kerRestrictedChar χ 1) u 1)
        (kerModPowEquivSouleZMod χ u 1) continuous_of_discreteTopology
        continuous_of_discreteTopology (kerModPowEquivSouleZMod_smul χ u 1)).surjective)

/-! ### 3. Euler-Totient Periodicity and Prime-Reduced Weight Surjectivity -/

/-- Euler-totient period `(r - 1) * r ^ (m - 1)` of `(ZMod (r ^ m))ˣ` (`1 ≤ m`)
(`\label{thm:sc-gtt-period}`). -/
@[expose] def cycTotientPeriod (r m : ℕ) : ℕ := (r - 1) * r ^ (m - 1)

private theorem zmod_unit_zpow_eq_of_dvd {r m : ℕ} [hr : Fact r.Prime] (hm : 1 ≤ m) {i j : ℤ}
    (hdvd : ((cycTotientPeriod r m : ℕ) : ℤ) ∣ (j - i)) (u : (ZMod (r ^ m))ˣ) :
    u ^ i = u ^ j := by
  have _ : NeZero (r ^ m) := ⟨pow_ne_zero m hr.out.ne_zero⟩
  have hcard : Fintype.card (ZMod (r ^ m))ˣ = cycTotientPeriod r m := by
    rw [ZMod.card_units_eq_totient (r ^ m), Nat.totient_prime_pow hr.out (by omega : 0 < m),
      cycTotientPeriod, mul_comm]
  have hu_pow : u ^ cycTotientPeriod r m = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  obtain ⟨q, hq⟩ := hdvd
  have hj : j = i + ((cycTotientPeriod r m : ℕ) : ℤ) * q := by omega
  rw [hj, zpow_add, zpow_mul, zpow_natCast, hu_pow, one_zpow, mul_one]

/-- Continuous `H2` twist-periodicity isomorphism `H2 G (ModPowTateTwist χ i m) ≃+
H2 G (ModPowTateTwist χ j m)` whenever `(r - 1) * r ^ (m - 1)` divides `j - i` (`1 ≤ m`)
(`\label{thm:sc-gtt-period}`). -/
@[expose] def modPowTwistPeriodH2Equiv {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ)
    {i j : ℤ} {m : ℕ} (hm : 1 ≤ m) (hdvd : ((cycTotientPeriod r m : ℕ) : ℤ) ∣ (j - i)) :
    H2 G (ModPowTateTwist χ i m) ≃+ H2 G (ModPowTateTwist χ j m) :=
  let e : ModPowTateTwist χ i m ≃+ ModPowTateTwist χ j m :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  explicitCoeff2Equiv G (ModPowTateTwist χ i m) e
    continuous_of_discreteTopology continuous_of_discreteTopology fun g x ↦ by
      ext1
      change (g • x).val = (g • (⟨x.val⟩ : ModPowTateTwist χ j m)).val
      rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul]
      let u0 : (ZMod (r ^ m))ˣ := Units.map (PadicInt.toZModPow m).toMonoidHom (χ g)
      have hi : charScalar (charPow χ i) m g = ((u0 ^ i : (ZMod (r ^ m))ˣ) : ZMod (r ^ m)) := by
        rw [charScalar_apply, charPow_apply]
        exact congrArg Units.val (map_zpow (Units.map (PadicInt.toZModPow m).toMonoidHom) (χ g) i)
      have hj : charScalar (charPow χ j) m g = ((u0 ^ j : (ZMod (r ^ m))ˣ) : ZMod (r ^ m)) := by
        rw [charScalar_apply, charPow_apply]
        exact congrArg Units.val (map_zpow (Units.map (PadicInt.toZModPow m).toMonoidHom) (χ g) j)
      rw [hi, hj, zmod_unit_zpow_eq_of_dvd hm hdvd u0]

/-- Canonical prime-reduced weight representative `((w - 2) mod (r - 1)) + 2 ∈ [2, r]` (`r ≠ 2`)
(`\label{thm:sc-gtt-period}`). -/
@[expose] def cycReducedWeight (r : ℕ) (w : ℤ) : ℕ :=
  ((w - 2) % ((r - 1 : ℕ) : ℤ)).toNat + 2

/-- Interval bounds `2 ≤ cycReducedWeight r w ≤ r` and `(r - 1)`-periodicity for odd primes `r ≠ 2`
(`\label{thm:sc-gtt-period}`). -/
theorem cycReducedWeight_bounds_and_dvd {r : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2) (w : ℤ) :
    2 ≤ cycReducedWeight r w ∧ cycReducedWeight r w ≤ r ∧
      ((cycTotientPeriod r 1 : ℕ) : ℤ) ∣ ((cycReducedWeight r w : ℤ) - w) := by
  have hr3 : 3 ≤ r := by
    have h2 := hr.out.two_le
    omega
  let d : ℤ := ((r - 1 : ℕ) : ℤ)
  have hd_pos : 0 < d := by omega
  have hmod_nn : 0 ≤ (w - 2) % d := Int.emod_nonneg (w - 2) (ne_of_gt hd_pos)
  have hmod_lt : (w - 2) % d < d := Int.emod_lt_of_pos (w - 2) hd_pos
  have hcast : ((cycReducedWeight r w : ℕ) : ℤ) = (w - 2) % d + 2 := by
    dsimp only [cycReducedWeight]
    push_cast
    rw [Int.toNat_of_nonneg hmod_nn]
  refine ⟨Nat.le_add_left 2 _, ?_, ?_⟩
  · have hle_z : ((cycReducedWeight r w : ℕ) : ℤ) ≤ (r : ℤ) := by omega
    exact_mod_cast hle_z
  · have hper : ((cycTotientPeriod r 1 : ℕ) : ℤ) = d := by
      dsimp only [cycTotientPeriod, d]
      rw [Nat.sub_self, pow_zero, mul_one]
    rw [hper]
    refine ⟨-((w - 2) / d), ?_⟩
    rw [hcast, Int.emod_def]
    ring

/-- **Automatic Level-$1$ Surjectivity at Canonical Reduced Weight (`r ≠ 2`)**:
any homomorphism `φ : K →+ H2 G (ModPowTateTwist χ (cycReducedWeight r w : ℤ) 1)` hitting every
`(cycReducedWeight r w - 1)!`-multiple is surjective and induces a surjective homomorphism onto
`H2 G (ModPowTateTwist χ w 1)` (`\label{thm:sc-gtt-period}`). -/
theorem surjective_modOne_of_reduced_coker {K : Type*} [AddCommGroup K]
    {r : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2) {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ)
    (φ : K →+ H2 G (ModPowTateTwist χ (cycReducedWeight r w : ℤ) 1))
    (hrange : ∀ y, (cycReducedWeight r w - 1).factorial • y ∈ φ.range) :
    Function.Surjective φ ∧
      Function.Surjective
        ((modPowTwistPeriodH2Equiv χ (le_refl 1)
          (cycReducedWeight_bounds_and_dvd hr2 w).2.2).symm.toAddMonoidHom.comp φ) := by
  obtain ⟨h2, hle, hdvd⟩ := cycReducedWeight_bounds_and_dvd hr2 w
  let fNat : ℕ := (cycReducedWeight r w - 1).factorial
  have hnot_dvd : ¬ r ∣ fNat := by
    rw [hr.out.dvd_factorial]
    omega
  have hcop : Nat.Coprime fNat r := (hr.out.coprime_iff_not_dvd.mpr hnot_dvd).symm
  have _ : NeZero r := ⟨hr.out.ne_zero⟩
  let uMod : (ZMod r)ˣ := ZMod.unitOfCoprime fNat hcop
  let invF : ℕ := (uMod⁻¹ : (ZMod r)ˣ).val.val
  have hbez : invF * fNat % r = 1 := by
    have h1_mod : 1 % r = 1 := Nat.mod_eq_of_lt hr.out.one_lt
    rw [← h1_mod]
    refine (ZMod.natCast_eq_natCast_iff (invF * fNat) 1 r).mp ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime fNat hcop, Nat.cast_one]
    exact Units.inv_mul uMod
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨x, hx⟩ := hrange y
    refine ⟨invF • x, ?_⟩
    have hkill : r • y = 0 := by
      simpa only [pow_one] using pow_nsmul_modPowH2_eq_zero χ (cycReducedWeight r w : ℤ) 1 y
    rw [map_nsmul, hx, ← mul_nsmul']
    conv_lhs => rw [← Nat.div_add_mod (invF * fNat) r]
    rw [add_nsmul, mul_comm r _, mul_nsmul', hkill, smul_zero, zero_add, hbez, one_nsmul]
  exact ⟨hsurj, (modPowTwistPeriodH2Equiv χ (le_refl 1) hdvd).symm.surjective.comp hsurj⟩

/-! ### 4. Concrete Ground Producers at `r = 5` -/

/-- Scoped primality instance for `5` (`\label{prop:sc-gtt-ground}`). -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete ground verification at `r = 5` on `G = PUnit` exercising `modPowSouleTwistCorH2`,
`surjective_modPowSouleTwistCorH2_one`, `cycReducedWeight`, and `modPowSecondStep_refl`
(`\label{prop:sc-gtt-ground}`). -/
theorem ground_galois_twist_tower :
    Function.Surjective (modPowSouleTwistCorH2 (1 : PUnit →ₜ* ℤ_[5]ˣ) 1 2 3) ∧
      modPowSecondStep (1 : PUnit →ₜ* ℤ_[5]ˣ) 3 (le_refl 2) 0 = 0 ∧
      cycReducedWeight 5 6 = 2 := by
  refine ⟨surjective_modPowSouleTwistCorH2_one (1 : PUnit →ₜ* ℤ_[5]ˣ) 2 3, map_zero _, ?_⟩
  unfold cycReducedWeight
  norm_num

end PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisTwistTower
