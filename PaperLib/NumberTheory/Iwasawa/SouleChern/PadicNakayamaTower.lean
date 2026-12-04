/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent

import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Ring

/-!
# Coherent Mod-$r^m$ Étale Cohomology Towers and $\mathbb{Z}_r$-Nakayama Cokernel Descent

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0`
megatheorems) the minimal-locus $r$-adic
degree-$2$ continuous Galois cohomology tower and Nakayama cokernel infrastructure for
cyclotomic étale Chern characters:

1. **Minimal-Locus Mod-$r^m$ Carriers and Unconditional $\mathbb{Z}_r$-Finite Generation**:
   defines `minLocusChar`, `MinLocusModPowH2 F₀ r w m`, `minLocusProj`, and `minLocusStep`, proving
   finiteness and $r^m$-torsion at every level $m$, exact agreement between `padicSecondProj` and
   `cohomModProj`, exact kernel characterization $\ker(\pi_m) = r^m \cdot H^2$, scalar compatibility
   `padicNatCast_smul_minLocusPadicH2`, and unconditional
   `Module.Finite ℤ_[r] (MinLocusPadicH2 F₀ r w)`.
2. **Coherent Mod-$r^m$ Chern Tower Lifting (`liftChernTower`)**:
   proves functorial identity and composition laws for `minLocusStep`, promotes one-step coherence
   `m + 1 → m` (`IsCoherentChernTower`) to arbitrary `m ≤ n`, and lifts any coherent mod-$r^m$
   homomorphism family `chMod` into `MinLocusPadicH2 F₀ r w` via Tate–Milnor projective-limit
   gluing with exact levelwise projection recovery `minLocusProj ... (liftChernTower ... x) =
   chMod m x`.
3. **All-Prime Mod-$r^m$ Tower Reduction (`finite_and_hasFactorialCoker_of_modPow_tower`)**:
   combines `liftChernTower`, `mem_ker_minLocusProj_iff`, and `nakayama_coker_descent` to
   deduce `Finite (MinLocusPadicH2 F₀ r w)` and `HasFactorialCoker M ch` whenever a finite source
   `K` hits every $M!$-multiple across the mod-$r^m$ cohomology tower.
4. **Unconditional Large-Prime (`M < r`) Level-$1$ Surjectivity (`surjective_of_modOne_coker`)**:
   proves directly from `Mathlib` Nakayama's lemma over `ℤ_[r]` that for any
   finite abelian group `K` and finitely generated `ℤ_[r]`-module `H`, any additive homomorphism
   `ch : K →+ H` whose image spans `H` modulo `r • H` is automatically surjective, specializing to
   level-$1$ mod-$r$ factorial cokernel surjectivity onto `MinLocusPadicH2 F₀ r w` when `2 ≤ M < r`.
-/

public noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.RepresentationChernControl
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj (isUnit_natCast_padicInt_of_coprime)
open scoped BigOperators NumberField Topology
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama

open PaperLib

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower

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
  Iwasawa.CyclotomicTwist.PadicTateLine.instAddCommGroup
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instModulePadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instTopologicalSpace
  Iwasawa.CyclotomicTwist.PadicTateLine.instT2Space
  Iwasawa.CyclotomicTwist.PadicTateLine.instCompactSpace
  Iwasawa.CyclotomicTwist.PadicTateLine.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.PadicTateLine.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulG
  Iwasawa.CyclotomicTwist.PadicTateLine.instDistribMulActionG
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instContinuousSMulG

universe u

/-! ### 1. Minimal-Locus Mod-$r^m$ Cohomology Carriers and $\mathbb{Z}_r$-Finiteness -/

/-- Canonical minimal-locus continuous $r$-adic cyclotomic character on
`unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)` (`\label{def:sc-pnt-carriers}`). -/
@[expose] def minLocusChar (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] :
    unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r) →ₜ* ℤ_[r]ˣ :=
  unramifiedOutsideCyclotomicChar r F₀ (primesAboveSet F₀ r) Set.Subset.rfl

/-- Minimal-locus level-$m$ mod-$r^m$ continuous degree-$2$ Galois cohomology group
$H^2(G_{F_0, S_r}, (\mathbb{Z}/r^m\mathbb{Z})(w))$ (`\label{def:sc-pnt-carriers}`). -/
@[expose] def MinLocusModPowH2 (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime]
    (w : ℤ) (m : ℕ) : Type u :=
  ContCohomology.H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
    (ModPowTateTwist (minLocusChar F₀ r) w m)

/-- Abelian group structure on `MinLocusModPowH2 F₀ r w m`
(`\label{def:sc-pnt-carriers}`). -/
instance instAddCommGroupMinLocusModPowH2 (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) :
    AddCommGroup (MinLocusModPowH2 F₀ r w m) :=
  inferInstanceAs (AddCommGroup
    (ContCohomology.H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
      (ModPowTateTwist (minLocusChar F₀ r) w m)))

/-- Definitional identification `MinLocusModPowH2 F₀ r w 1 = MinLocusModOneH2 F₀ r w`
(`\label{def:sc-pnt-carriers}`). -/
theorem minLocusModPowH2_one_eq (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime]
    (w : ℤ) :
    MinLocusModPowH2 F₀ r w 1 = MinLocusModOneH2 F₀ r w :=
  rfl

/-- Unconditional finiteness of `MinLocusModPowH2 F₀ r w m` at every level `m : ℕ`
(`\label{prop:sc-pnt-finiteness}`). -/
theorem finite_minLocusModPowH2 (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [hr : Fact r.Prime] (w : ℤ) (m : ℕ) :
    Finite (MinLocusModPowH2 F₀ r w m) :=
  (finite_first_and_second_unramifiedOutside r
    (finite_primesAboveSet F₀ hr.out.ne_zero) Set.Subset.rfl w m).2

/-- Every class in `MinLocusModPowH2 F₀ r w m` is annihilated by `r ^ m`
(`\label{prop:sc-pnt-finiteness}`). -/
theorem pow_nsmul_minLocusModPowH2_eq_zero (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) (y : MinLocusModPowH2 F₀ r w m) :
    (r ^ m) • y = 0 :=
  nsmul_pow_secondCohomology_eq_zero (minLocusChar F₀ r) w m y

/-- Unconditional finite generation of `MinLocusPadicH2 F₀ r w` over `ℤ_[r]`
(`\label{prop:sc-pnt-finiteness}`). -/
theorem moduleFinite_minLocusPadicH2 (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) :
    Module.Finite ℤ_[r] (MinLocusPadicH2 F₀ r w) :=
  moduleFinite_h2_of_finite_mod (minLocusChar F₀ r) w
    (finite_and_natCard_modQuot_padicH2_le F₀ r w).1

/-- Compatibility of `ℤ_[r]`-scalar multiplication of natural casts with `nsmul` on
`MinLocusPadicH2 F₀ r w` (`\label{prop:sc-pnt-finiteness}`). -/
theorem padicNatCast_smul_minLocusPadicH2 (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (c : MinLocusPadicH2 F₀ r w) (n : ℕ) :
    (n : ℤ_[r]) • c = n • c :=
  Nat.cast_smul_eq_nsmul ℤ_[r] n c

/-- Level-$m$ reduction homomorphism `MinLocusPadicH2 F₀ r w →+ MinLocusModPowH2 F₀ r w m`
(`\label{def:sc-pnt-carriers}`). -/
@[expose] def minLocusProj (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime]
    (w : ℤ) (m : ℕ) :
    MinLocusPadicH2 F₀ r w →+ MinLocusModPowH2 F₀ r w m :=
  cohomModProj (minLocusChar F₀ r) w m

/-- Level-transition homomorphism `MinLocusModPowH2 F₀ r w n →+ MinLocusModPowH2 F₀ r w m` for
`m ≤ n` (`\label{def:sc-pnt-carriers}`). -/
@[expose] def minLocusStep (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime]
    (w : ℤ) {m n : ℕ} (h : m ≤ n) :
    MinLocusModPowH2 F₀ r w n →+ MinLocusModPowH2 F₀ r w m :=
  explicitCoeff2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
    (ModPowTateTwist (minLocusChar F₀ r) w n)
    { toFun := modPowReduce (minLocusChar F₀ r) w h
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant (minLocusChar F₀ r) w h }
    continuous_of_discreteTopology

/-- Exact agreement `minLocusProj F₀ r w m = cohomModProj (minLocusChar F₀ r) w m`
(`\label{prop:sc-pnt-finiteness}`). -/
theorem minLocusProj_eq_cohomModProj (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) :
    minLocusProj F₀ r w m = cohomModProj (minLocusChar F₀ r) w m :=
  rfl

/-- Compatibility `(minLocusStep F₀ r w h).comp (minLocusProj F₀ r w n) = minLocusProj F₀ r w m`
(`\label{prop:sc-pnt-finiteness}`). -/
theorem minLocusStep_comp_proj (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) {m n : ℕ} (h : m ≤ n) :
    (minLocusStep F₀ r w h).comp (minLocusProj F₀ r w n) = minLocusProj F₀ r w m := by
  let χ := minLocusChar F₀ r
  let G := unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)
  let redHom : ModPowTateTwist χ w n →+[G] ModPowTateTwist χ w m :=
    { toFun := modPowReduce χ w h
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant χ w h }
  change (explicitCoeff2 G (ModPowTateTwist χ w n) redHom continuous_of_discreteTopology).comp
    (explicitCoeff2 G (PadicTateTwist χ w) (padicTwistProj χ w n)
      (continuous_padicTwistProj χ w n)) =
    explicitCoeff2 G (PadicTateTwist χ w) (padicTwistProj χ w m)
      (continuous_padicTwistProj χ w m)
  rw [← explicitCoeff2_comp]
  have hhom : redHom.comp (padicTwistProj χ w n) = padicTwistProj χ w m :=
    DistribMulActionHom.ext fun x ↦ ModPowTateTwist.ext
      (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) x.val)
  congr 1

/-- Exact kernel characterization for `minLocusProj F₀ r w m`: a class in `MinLocusPadicH2 F₀ r w`
maps to `0` at level `m` iff it is an `(r ^ m)`-multiple
(`\label{prop:sc-pnt-finiteness}`). -/
theorem mem_ker_minLocusProj_iff (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) (c : MinLocusPadicH2 F₀ r w) :
    c ∈ (minLocusProj F₀ r w m).ker ↔
      ∃ d : MinLocusPadicH2 F₀ r w, (r ^ m) • d = c := by
  refine (mem_ker_cohomModProj_iff (minLocusChar F₀ r) w m c).trans ⟨?_, ?_⟩
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [← padicNatCast_smul_minLocusPadicH2 F₀ r w d (r ^ m), Nat.cast_pow]
    exact hd
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    exact (congrArg (· • d) (Nat.cast_pow r m).symm).trans
      ((padicNatCast_smul_minLocusPadicH2 F₀ r w d (r ^ m)).trans hd)

/-! ### 2. Coherent Mod-$r^m$ Chern Towers and Projective-Limit Gluing -/

/-- Reflexivity `minLocusStep F₀ r w (le_refl m) = AddMonoidHom.id _`
(`\label{thm:sc-pnt-tower-lift}`). -/
@[simp]
theorem minLocusStep_refl (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) :
    minLocusStep F₀ r w (le_refl m) = AddMonoidHom.id (MinLocusModPowH2 F₀ r w m) := by
  let χ := minLocusChar F₀ r
  let G := unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)
  have hid : ({ toFun := modPowReduce χ w (le_refl m)
                map_zero' := map_zero _
                map_add' := map_add _
                map_smul' := modPowReduce_equivariant χ w (le_refl m) } :
      ModPowTateTwist χ w m →+[G] ModPowTateTwist χ w m) = DistribMulActionHom.id G :=
    DistribMulActionHom.ext fun x ↦ LinearMap.congr_fun (modPowReduce_self χ w m) x
  change explicitCoeff2 G (ModPowTateTwist χ w m) _ continuous_of_discreteTopology =
    AddMonoidHom.id _
  have heq : explicitCoeff2 G (ModPowTateTwist χ w m)
      { toFun := modPowReduce χ w (le_refl m)
        map_zero' := map_zero _
        map_add' := map_add _
        map_smul' := modPowReduce_equivariant χ w (le_refl m) }
      continuous_of_discreteTopology =
      explicitCoeff2 G (ModPowTateTwist χ w m) (DistribMulActionHom.id G) continuous_id := by
    congr 1
  rw [heq, explicitCoeff2_id]

/-- Transitivity `(minLocusStep F₀ r w h₁).comp (minLocusStep F₀ r w h₂) =
minLocusStep F₀ r w (h₁.trans h₂)` (`\label{thm:sc-pnt-tower-lift}`). -/
theorem minLocusStep_comp (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    (minLocusStep F₀ r w h₁).comp (minLocusStep F₀ r w h₂) =
      minLocusStep F₀ r w (h₁.trans h₂) := by
  let χ := minLocusChar F₀ r
  let G := unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)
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

/-- One-step tower coherence predicate asserting that `chMod (m + 1)` reduces to `chMod m` along
`minLocusStep F₀ r w (Nat.le_succ m)` (`\label{def:sc-pnt-coherent}`). -/
@[expose] def IsCoherentChernTower {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    (chMod : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w m) : Prop :=
  ∀ (m : ℕ) (x : K),
    minLocusStep F₀ r w (Nat.le_succ m) (chMod (m + 1) x) = chMod m x

/-- Promotion of one-step coherence `IsCoherentChernTower` to arbitrary `m ≤ n`
(`\label{thm:sc-pnt-tower-lift}`). -/
theorem minLocusStep_le_of_coherent {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    {chMod : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w m}
    (hcoh : IsCoherentChernTower F₀ r w chMod) {m n : ℕ} (h : m ≤ n) (x : K) :
    minLocusStep F₀ r w h (chMod n x) = chMod m x := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [minLocusStep_refl, AddMonoidHom.id_apply]
  | succ k hmk ih =>
    have hcomp := DFunLike.congr_fun (minLocusStep_comp F₀ r w hmk (Nat.le_succ k))
      (chMod (k + 1) x)
    dsimp only [AddMonoidHom.comp_apply] at hcomp
    rw [← hcomp, hcoh k x, ih]



private def minLocusLimSubgroup (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) :
    AddSubgroup (∀ m : ℕ, MinLocusModPowH2 F₀ r w m) where
  carrier := {f | ∀ ⦃m n : ℕ⦄ (h : m ≤ n), minLocusStep F₀ r w h (f n) = f m}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy m n h := by rw [Pi.add_apply, Pi.add_apply, map_add, hx h, hy h]
  neg_mem' hx m n h := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hx h]

private def minLocusToLim (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) :
    MinLocusPadicH2 F₀ r w →+ minLocusLimSubgroup F₀ r w where
  toFun c := ⟨fun m ↦ minLocusProj F₀ r w m c, fun _ _ h ↦
    DFunLike.congr_fun (minLocusStep_comp_proj F₀ r w h) c⟩
  map_zero' := Subtype.ext (funext fun m ↦ map_zero (minLocusProj F₀ r w m))
  map_add' a b := Subtype.ext (funext fun m ↦ map_add (minLocusProj F₀ r w m) a b)

private theorem finite_z1_modPow_of_finite_h1_aux {r : ℕ} [Fact r.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ)
    (hfin : Finite (H1 G (ModPowTateTwist χ w m))) :
    Finite (Z1 G (ModPowTateTwist χ w m)) := by
  have _ : Finite (H1 G (ModPowTateTwist χ w m)) := hfin
  let M := ModPowTateTwist χ w m
  have hd0_mem : ∀ a : M, d0 G M a ∈ Z1 G M := fun a ↦
    mem_Z1_iff.mpr
      ⟨((continuous_id.smul continuous_const).sub continuous_const).congr
          fun g ↦ (d0_apply a g).symm,
        d1_apply_eq_zero_iff.mp (funext fun ⟨g, h⟩ ↦ by
          simp only [d1_apply, d0_apply, Pi.zero_apply, smul_sub, mul_smul]
          abel)⟩
  let cover : H1 G M × M → Z1 G M := fun p ↦
    Quotient.out p.1 + ⟨d0 G M p.2, hd0_mem p.2⟩
  refine Finite.of_surjective cover fun z ↦ ?_
  let q : H1 G M := z
  have hq : ((Quotient.out q : Z1 G M) : H1 G M) = (z : H1 G M) := Quotient.out_eq q
  have hdiff : (z - Quotient.out q : Z1 G M).1 ∈ B1 G M := H1pi_eq_iff.mp hq.symm
  obtain ⟨a, ha⟩ := mem_B1_iff.mp hdiff
  refine ⟨(q, a), Subtype.ext (funext fun g ↦ ?_)⟩
  change (Quotient.out q).1 g + d0 G M a g = z.1 g
  rw [d0_apply, ha g]
  change (Quotient.out q).1 g + (z.1 g - (Quotient.out q).1 g) = z.1 g
  abel

private theorem padic_glue_continuous_and_proj_aux {r : ℕ} [Fact r.Prime] {X : Type*}
    [TopologicalSpace X] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ)
    (F : ∀ m : ℕ, X → ModPowTateTwist χ w m)
    (hcont : ∀ m : ℕ, Continuous (F m))
    (hstep : ∀ (m : ℕ) (x : X), modPowReduce χ w (Nat.le_succ m) (F (m + 1) x) = F m x) :
    ∃ f : X → PadicTateTwist χ w, Continuous f ∧
      ∀ (m : ℕ) (x : X), padicTwistProj χ w m (f x) = F m x := by
  have hle : ∀ {m n : ℕ} (h : m ≤ n) (x : X), modPowReduce χ w h (F n x) = F m x := by
    intro m n h x
    induction n, h using Nat.le_induction with
    | base => exact LinearMap.congr_fun (modPowReduce_self χ w m) (F m x)
    | succ k hmk ih =>
      rw [← modPowReduce_comp_modPowReduce χ w hmk (Nat.le_succ k), LinearMap.comp_apply,
        hstep k x, ih]
  let fam : X → modPowInverseLimitSubmodule χ w := fun x ↦ ⟨fun m ↦ F m x, fun _ _ h ↦ hle h x⟩
  have hfam_cont : Continuous fam := (continuous_pi hcont).subtype_mk _
  let lineFn : X → PadicTateLine χ w := fun x ↦ (padicToInverseLimitHomeomorph χ w).symm (fam x)
  have hline_cont : Continuous lineFn :=
    (padicToInverseLimitHomeomorph χ w).symm.continuous.comp hfam_cont
  let f : X → PadicTateTwist χ w := fun x ↦ ⟨(lineFn x).val⟩
  have hf_cont : Continuous f :=
    (PadicTateTwist.isInducing_val χ w).continuous_iff.mpr
      ((PadicTateLine.isInducing_val χ w).continuous.comp hline_cont)
  refine ⟨f, hf_cont, fun m x ↦ ?_⟩
  have hproj := congrArg (fun u : modPowInverseLimitSubmodule χ w ↦ u.1 m)
    ((padicToInverseLimitEquiv χ w).apply_symm_apply (fam x))
  exact ModPowTateTwist.ext (congrArg ModPowTateTwist.val hproj)

private theorem minLocusToLim_injective (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [hr : Fact r.Prime] (w : ℤ) :
    Function.Injective (minLocusToLim F₀ r w) := by
  classical
  let G := unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)
  let χ := minLocusChar F₀ r
  have hfin : ∀ m : ℕ, Finite (H1 G (ModPowTateTwist χ w m)) :=
    fun m ↦ (finite_first_and_second_unramifiedOutside r
      (finite_primesAboveSet F₀ hr.out.ne_zero) Set.Subset.rfl w m).1
  refine (injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_
  let cH : H2 G (PadicTateTwist χ w) := c
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective cH
  change cH = 0
  rw [← hz]
  let zMod (m : ℕ) : G × G → ModPowTateTwist χ w m := padicTwistProj χ w m ∘ z.1
  let Fib (m : ℕ) : Type u :=
    {b : G → ModPowTateTwist χ w m // Continuous b ∧ d1 G (ModPowTateTwist χ w m) b = zMod m}
  have hFibNonempty : ∀ m : ℕ, Nonempty (Fib m) := fun m ↦ by
    have hm0 : minLocusProj F₀ r w m (z : H2 G (PadicTateTwist χ w)) = 0 := by
      have hm_c : minLocusProj F₀ r w m c = 0 :=
        congrArg (fun u : minLocusLimSubgroup F₀ r w ↦ u.1 m) hc
      exact (congrArg (minLocusProj F₀ r w m) hz).trans hm_c
    change explicitCoeff2 G (PadicTateTwist χ w) (padicTwistProj χ w m)
      (continuous_padicTwistProj χ w m) (z : H2 G (PadicTateTwist χ w)) = 0 at hm0
    rw [explicitCoeff2_mk, H2pi_eq_zero_iff, mem_B2_iff] at hm0
    obtain ⟨b, hb_cont, hb_d1⟩ := hm0
    refine ⟨⟨b, hb_cont, hb_d1.trans ?_⟩⟩
    funext ⟨g, h⟩
    exact cocyclesMap2_apply G (PadicTateTwist χ w) G (ModPowTateTwist χ w m)
      (ContinuousMonoidHom.id G) (padicTwistProj χ w m).toAddMonoidHom
      (continuous_padicTwistProj χ w m) (fun g' x ↦ map_smul (padicTwistProj χ w m) g' x) z g h
  have hFibFin : ∀ m : ℕ, Finite (Fib m) := fun m ↦ by
    have _ : Finite (Z1 G (ModPowTateTwist χ w m)) :=
      finite_z1_modPow_of_finite_h1_aux χ w m (hfin m)
    let b₀ : Fib m := Classical.choice (hFibNonempty m)
    let act : Z1 G (ModPowTateTwist χ w m) → Fib m := fun u ↦
      ⟨b₀.1 + u.1, b₀.2.1.add (mem_Z1_iff.mp u.2).1, funext fun ⟨g, h⟩ ↦ by
        have hu0 : d1 G (ModPowTateTwist χ w m) u.1 (g, h) = 0 :=
          congrFun (d1_apply_eq_zero_iff.mpr (mem_Z1_iff.mp u.2).2) (g, h)
        have hadd : d1 G (ModPowTateTwist χ w m) (b₀.1 + u.1) (g, h) =
            d1 G (ModPowTateTwist χ w m) b₀.1 (g, h) +
              d1 G (ModPowTateTwist χ w m) u.1 (g, h) := by
          simp only [d1_apply, Pi.add_apply, smul_add]
          abel
        rw [hadd, hu0, add_zero, b₀.2.2]⟩
    refine Finite.of_surjective act fun b ↦ ?_
    have hu_mem : b.1 - b₀.1 ∈ Z1 G (ModPowTateTwist χ w m) :=
      mem_Z1_iff.mpr ⟨b.2.1.sub b₀.2.1, d1_apply_eq_zero_iff.mp (funext fun ⟨g, h⟩ ↦ by
        have hsub : d1 G (ModPowTateTwist χ w m) (b.1 - b₀.1) (g, h) =
            d1 G (ModPowTateTwist χ w m) b.1 (g, h) -
              d1 G (ModPowTateTwist χ w m) b₀.1 (g, h) := by
          simp only [d1_apply, Pi.sub_apply, smul_sub]
          abel
        rw [hsub, b.2.2, b₀.2.2, sub_self]
        rfl)⟩
    exact ⟨⟨b.1 - b₀.1, hu_mem⟩, Subtype.ext (funext fun g ↦ add_sub_cancel (b₀.1 g) (b.1 g))⟩
  let stepFib (m : ℕ) (b : Fib (m + 1)) : Fib m :=
    ⟨modPowReduce χ w (Nat.le_succ m) ∘ b.1,
      continuous_of_discreteTopology.comp b.2.1,
      funext fun ⟨g, h⟩ ↦ by
        have hm_d1 := map_d1_apply (modPowReduce χ w (Nat.le_succ m)).toAddMonoidHom
          (modPowReduce_equivariant χ w (Nat.le_succ m)) b.1 g h
        refine hm_d1.symm.trans ?_
        change modPowReduce χ w (Nat.le_succ m) (d1 G _ b.1 (g, h)) = zMod m (g, h)
        rw [b.2.2]
        exact ModPowTateTwist.ext
          (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m))
            (z.1 (g, h)).val)⟩
  let _ : ∀ m : ℕ, TopologicalSpace (Fib m) := fun _ ↦ ⊥
  have _ : ∀ m : ℕ, DiscreteTopology (Fib m) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ m : ℕ, T2Space (Fib m) := fun _ ↦ inferInstance
  have _ : ∀ m : ℕ, CompactSpace (Fib m) := fun m ↦ by
    have _ := hFibFin m
    exact inferInstance
  let X := ∀ m : ℕ, Fib m
  let t : ℕ → Set X := fun N ↦ {x : X | ∀ m < N, stepFib m (x (m + 1)) = x m}
  have ht_anti : ∀ N : ℕ, t (N + 1) ⊆ t N := fun N x hx m hm ↦ hx m (Nat.lt_succ_of_lt hm)
  have ht_zero : IsCompact (t 0) := by
    have h0 : t 0 = Set.univ := Set.eq_univ_of_forall fun _ _ hm ↦ False.elim (Nat.not_lt_zero _ hm)
    rw [h0]
    exact isCompact_univ
  have ht_closed : ∀ N : ℕ, IsClosed (t N) := fun N ↦ by
    have heq : t N = ⋂ m : Fin N, {x : X | stepFib m.1 (x (m.1 + 1)) = x m.1} := by
      ext x
      simp [t, Fin.forall_iff]
    rw [heq]
    exact isClosed_iInter fun m ↦ isClosed_eq
      ((continuous_of_discreteTopology (f := stepFib m.1)).comp (continuous_apply (m.1 + 1)))
      (continuous_apply m.1)
  have ht_ext : ∀ (N : ℕ) (y : Fib N), ∃ x : X, x N = y ∧ x ∈ t N := fun N ↦ by
    induction N with
    | zero =>
      intro y
      refine ⟨fun m ↦ if hm : m = 0 then hm ▸ y else Classical.choice (hFibNonempty m),
        by simp, fun _ hm ↦ False.elim (Nat.not_lt_zero _ hm)⟩
    | succ N ih =>
      intro y
      obtain ⟨x₀, hx₀N, hx₀t⟩ := ih (stepFib N y)
      let x : X := fun m ↦ if hm : m = N + 1 then hm ▸ y else x₀ m
      refine ⟨x, by simp [x], fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | hmeq
      · have hm1 : m + 1 ≠ N + 1 := by omega
        have hm0 : m ≠ N + 1 := by omega
        simp only [x, hm1, hm0, ↓reduceDIte]
        exact hx₀t m hlt
      · subst hmeq
        have hm0 : m ≠ m + 1 := by omega
        simp only [x, hm0, ↓reduceDIte, hx₀N]
  have ht_nonempty : ∀ N : ℕ, (t N).Nonempty := fun N ↦ by
    obtain ⟨x, _, hxt⟩ := ht_ext N (Classical.choice (hFibNonempty N))
    exact ⟨x, hxt⟩
  obtain ⟨xLim, hxLim⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t ht_anti ht_nonempty
      ht_zero ht_closed
  have hx_compat : ∀ m : ℕ, stepFib m (xLim (m + 1)) = xLim m := fun m ↦
    (Set.mem_iInter.mp hxLim (m + 1)) m (Nat.lt_succ_self m)
  obtain ⟨bPadic, hb_cont, hb_proj⟩ := padic_glue_continuous_and_proj_aux χ w
    (fun m ↦ (xLim m).1) (fun m ↦ (xLim m).2.1)
    (fun m g ↦ congrFun (congrArg Subtype.val (hx_compat m)) g)
  rw [H2pi_eq_zero_iff, mem_B2_iff]
  refine ⟨bPadic, hb_cont, funext fun ⟨g, h⟩ ↦ PadicTateTwist.ext ?_⟩
  refine PadicInt.ext_of_toZModPow.mp fun m ↦ ?_
  have hd1 := map_d1_apply (padicTwistProj χ w m).toAddMonoidHom
    (fun g' a ↦ map_smul (padicTwistProj χ w m) g' a) bPadic g h
  have hfn : (fun x ↦ (padicTwistProj χ w m).toAddMonoidHom (bPadic x)) = (xLim m).1 :=
    funext (hb_proj m)
  rw [hfn, (xLim m).2.2] at hd1
  exact congrArg ModPowTateTwist.val hd1

private theorem minLocusToLim_surjective (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) :
    Function.Surjective (minLocusToLim F₀ r w) := fun f ↦ by
  classical
  let G := unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)
  let χ := minLocusChar F₀ r
  choose zInit hzInit using fun m : ℕ ↦ QuotientAddGroup.mk_surjective (f.1 m)
  have hrec : ∀ m : ℕ, ∀ u : Z2 G (ModPowTateTwist χ w m),
      (u : H2 G (ModPowTateTwist χ w m)) = f.1 m →
      ∃ uNext : Z2 G (ModPowTateTwist χ w (m + 1)),
        (uNext : H2 G (ModPowTateTwist χ w (m + 1))) = f.1 (m + 1) ∧
        ∀ p : G × G, modPowReduce χ w (Nat.le_succ m) (uNext.1 p) = u.1 p := by
    intro m u hu
    let redStepHom : ModPowTateTwist χ w (m + 1) →+[G] ModPowTateTwist χ w m :=
      { toFun := modPowReduce χ w (Nat.le_succ m)
        map_zero' := map_zero _
        map_add' := map_add _
        map_smul' := modPowReduce_equivariant χ w (Nat.le_succ m) }
    have hstep_eq : explicitCoeff2 G (ModPowTateTwist χ w (m + 1)) redStepHom
        continuous_of_discreteTopology (zInit (m + 1) : H2 G (ModPowTateTwist χ w (m + 1))) =
        (u : H2 G (ModPowTateTwist χ w m)) :=
      (congrArg (minLocusStep F₀ r w (Nat.le_succ m)) (hzInit (m + 1))).trans
        ((f.2 (Nat.le_succ m)).trans hu.symm)
    rw [explicitCoeff2_mk, H2pi_eq_iff, mem_B2_iff] at hstep_eq
    obtain ⟨c, hc_cont, hc_d1⟩ := hstep_eq
    let sec := surjInv (modPowReduce_surjective χ w (Nat.le_succ m))
    let cLift : G → ModPowTateTwist χ w (m + 1) := sec ∘ c
    have hcLift_cont : Continuous cLift := continuous_of_discreteTopology.comp hc_cont
    let cob : Z2 G (ModPowTateTwist χ w (m + 1)) :=
      ⟨d1 G (ModPowTateTwist χ w (m + 1)) cLift,
        B2_le_Z2 G _ (mem_B2_iff.mpr ⟨cLift, hcLift_cont, rfl⟩)⟩
    have hcob_zero : (cob : H2 G (ModPowTateTwist χ w (m + 1))) = 0 :=
      H2pi_eq_zero_iff.mpr (mem_B2_iff.mpr ⟨cLift, hcLift_cont, rfl⟩)
    refine ⟨zInit (m + 1) - cob, by rw [QuotientAddGroup.mk_sub, hcob_zero, sub_zero, hzInit],
      fun ⟨g, h⟩ ↦ ?_⟩
    change modPowReduce χ w (Nat.le_succ m)
      ((zInit (m + 1)).1 (g, h) - d1 G _ cLift (g, h)) = u.1 (g, h)
    rw [map_sub]
    have hmap_d1 := map_d1_apply (modPowReduce χ w (Nat.le_succ m)).toAddMonoidHom
      (modPowReduce_equivariant χ w (Nat.le_succ m)) cLift g h
    have hsec : (fun x ↦ (modPowReduce χ w (Nat.le_succ m)).toAddMonoidHom (cLift x)) = c :=
      funext fun x ↦ surjInv_eq (modPowReduce_surjective χ w (Nat.le_succ m)) (c x)
    rw [hsec] at hmap_d1
    have hmap_d1' : modPowReduce χ w (Nat.le_succ m)
        (d1 G (ModPowTateTwist χ w (m + 1)) cLift (g, h)) =
        d1 G (ModPowTateTwist χ w m) c (g, h) := hmap_d1
    rw [hmap_d1']
    have hd1_val := congrFun hc_d1 (g, h)
    have hcoc_val : (cocyclesMap2 G (ModPowTateTwist χ w (m + 1)) G (ModPowTateTwist χ w m)
        (ContinuousMonoidHom.id G) redStepHom.toAddMonoidHom
        continuous_of_discreteTopology
        (fun g' x ↦ map_smul redStepHom g' x)
        (zInit (m + 1))).1 (g, h) =
        modPowReduce χ w (Nat.le_succ m) ((zInit (m + 1)).1 (g, h)) :=
      cocyclesMap2_apply G (ModPowTateTwist χ w (m + 1)) G (ModPowTateTwist χ w m)
        (ContinuousMonoidHom.id G) redStepHom.toAddMonoidHom
        continuous_of_discreteTopology
        (fun g' x ↦ map_smul redStepHom g' x) (zInit (m + 1)) g h
    change modPowReduce χ w (Nat.le_succ m) ((zInit (m + 1)).1 (g, h)) - d1 G _ c (g, h) =
      u.1 (g, h)
    have hd1_sub : d1 G _ c (g, h) =
        modPowReduce χ w (Nat.le_succ m) ((zInit (m + 1)).1 (g, h)) - u.1 (g, h) :=
      hd1_val.trans (congrArg (· - u.1 (g, h)) hcoc_val)
    rw [hd1_sub]
    abel
  choose nextFn hnext_cls hnext_eq using hrec
  let wSeq : ∀ m : ℕ, {u : Z2 G (ModPowTateTwist χ w m) // (u : H2 _ _) = f.1 m} :=
    Nat.rec ⟨zInit 0, hzInit 0⟩ (fun m prev ↦ ⟨nextFn m prev.1 prev.2, hnext_cls m prev.1 prev.2⟩)
  obtain ⟨zPadicFn, hz_cont, hz_proj⟩ := padic_glue_continuous_and_proj_aux χ w
    (fun m ↦ (wSeq m).1.1) (fun m ↦ (mem_Z2_iff.mp (wSeq m).1.2).1)
    (fun m p ↦ hnext_eq m (wSeq m).1 (wSeq m).2 p)
  have hz_coc : zPadicFn ∈ Z2 G (PadicTateTwist χ w) := by
    refine mem_Z2_iff.mpr ⟨hz_cont, d2_apply_eq_zero_iff.mp (funext fun ⟨g, h, l⟩ ↦ ?_)⟩
    refine PadicTateTwist.ext (PadicInt.ext_of_toZModPow.mp fun m ↦ ?_)
    have hm_coc := congrFun (d2_apply_eq_zero_iff.mpr (mem_Z2_iff.mp (wSeq m).1.2).2) (g, h, l)
    have hproj_d2 : PadicInt.toZModPow m
        (d2 G (PadicTateTwist χ w) zPadicFn (g, h, l)).val =
        (d2 G (ModPowTateTwist χ w m) (wSeq m).1.1 (g, h, l)).val := by
      simp only [d2_apply, PadicTateTwist.val_sub, PadicTateTwist.val_add, map_sub, map_add]
      have h1 := hz_proj m (h, l)
      have h2 := congrArg ModPowTateTwist.val (hz_proj m (g * h, l))
      have h3 := congrArg ModPowTateTwist.val (hz_proj m (g, h * l))
      have h4 := congrArg ModPowTateTwist.val (hz_proj m (g, h))
      rw [val_padicTwistProj] at h2 h3 h4
      have hsm := congrArg ModPowTateTwist.val
        (map_smul (padicTwistProj χ w m) g (zPadicFn (h, l)))
      rw [val_padicTwistProj, h1] at hsm
      change PadicInt.toZModPow m (g • zPadicFn (h, l)).val -
        PadicInt.toZModPow m (zPadicFn (g * h, l)).val +
        PadicInt.toZModPow m (zPadicFn (g, h * l)).val -
        PadicInt.toZModPow m (zPadicFn (g, h)).val = _
      rw [hsm, h2, h3, h4]
      rfl
    rw [hproj_d2, hm_coc]
    exact (map_zero (PadicInt.toZModPow m)).symm
  let cPadic : H2 G (PadicTateTwist χ w) := (⟨zPadicFn, hz_coc⟩ : Z2 G (PadicTateTwist χ w))
  refine ⟨cPadic, Subtype.ext (funext fun m ↦ ?_)⟩
  change minLocusProj F₀ r w m cPadic = f.1 m
  change explicitCoeff2 G (PadicTateTwist χ w) (padicTwistProj χ w m)
    (continuous_padicTwistProj χ w m) cPadic = f.1 m
  dsimp only [cPadic]
  rw [explicitCoeff2_mk, ← (wSeq m).2]
  refine congrArg (QuotientAddGroup.mk' _) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
  exact (cocyclesMap2_apply G (PadicTateTwist χ w) G (ModPowTateTwist χ w m)
    (ContinuousMonoidHom.id G) (padicTwistProj χ w m).toAddMonoidHom
    (continuous_padicTwistProj χ w m)
    (fun g' x ↦ map_smul (padicTwistProj χ w m) g' x) ⟨zPadicFn, hz_coc⟩ g h).trans
    (hz_proj m (g, h))

private def minLocusLimEquiv (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) :
    MinLocusPadicH2 F₀ r w ≃+ minLocusLimSubgroup F₀ r w :=
  AddEquiv.ofBijective (minLocusToLim F₀ r w)
    ⟨minLocusToLim_injective F₀ r w, minLocusToLim_surjective F₀ r w⟩

/-- Canonical $r$-adic Chern homomorphism `K →+ MinLocusPadicH2 F₀ r w` glued from a coherent
mod-$r^m$ tower `chMod` via `minLocusLimEquiv`
(`\label{thm:sc-pnt-tower-lift}`). -/
def liftChernTower {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    (chMod : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w m)
    (hcoh : IsCoherentChernTower F₀ r w chMod) :
    K →+ MinLocusPadicH2 F₀ r w :=
  (minLocusLimEquiv F₀ r w).symm.toAddMonoidHom.comp
    { toFun := fun x ↦ ⟨fun m ↦ chMod m x,
        fun _ _ h ↦ minLocusStep_le_of_coherent F₀ r w hcoh h x⟩
      map_zero' := Subtype.ext (funext fun m ↦ (chMod m).map_zero)
      map_add' := fun x y ↦ Subtype.ext (funext fun m ↦ (chMod m).map_add x y) }

/-- Projecting `liftChernTower F₀ r w chMod hcoh x` to level `m` recovers `chMod m x`
(`\label{thm:sc-pnt-tower-lift}`). -/
@[simp]
theorem minLocusProj_liftChernTower {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    (chMod : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w m)
    (hcoh : IsCoherentChernTower F₀ r w chMod) (m : ℕ) (x : K) :
    minLocusProj F₀ r w m (liftChernTower F₀ r w chMod hcoh x) = chMod m x := by
  let e := minLocusLimEquiv F₀ r w
  let fam : minLocusLimSubgroup F₀ r w :=
    ⟨fun k ↦ chMod k x, fun _ _ h ↦ minLocusStep_le_of_coherent F₀ r w hcoh h x⟩
  have happ : e (e.symm fam) = fam := e.apply_symm_apply fam
  exact congrArg (fun u : minLocusLimSubgroup F₀ r w ↦ u.1 m) happ

/-! ### 3. All-Prime Nakayama Cokernel Reduction from Mod-$r^m$ Towers -/

/-- Level-$m$ factorial range condition on `chMod m` lifts to the `ℤ_[r]`-Nakayama additive
decomposition `M! • y = liftChernTower ... x + (r ^ m) • z` in `MinLocusPadicH2 F₀ r w`
(`\label{thm:sc-pnt-nakayama-tower}`). -/
theorem exists_padic_decomp_of_modPow_coker {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    (chMod : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w m)
    (hcoh : IsCoherentChernTower F₀ r w chMod) (M m : ℕ) (y : MinLocusPadicH2 F₀ r w)
    (hy : M.factorial • minLocusProj F₀ r w m y ∈ (chMod m).range) :
    ∃ (x : K) (z : MinLocusPadicH2 F₀ r w),
      M.factorial • y = liftChernTower F₀ r w chMod hcoh x + (r ^ m) • z := by
  obtain ⟨x, hx⟩ := hy
  have hker : M.factorial • y - liftChernTower F₀ r w chMod hcoh x ∈
      (minLocusProj F₀ r w m).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, minLocusProj_liftChernTower, hx, sub_self]
  obtain ⟨z, hz⟩ := (mem_ker_minLocusProj_iff F₀ r w m _).mp hker
  refine ⟨x, z, ?_⟩
  rw [hz, add_sub_cancel]

/-- **All-Prime Mod-$r^m$ Tower Synthesis of `HasFactorialCoker`**:
over any base-universe number field `F₀ : Type` and finite abelian group `K : Type`, if a coherent
tower `chMod` hits `M! • y_m` at every finite level `m : ℕ` (`2 ≤ M`), then
`MinLocusPadicH2 F₀ r w` is finite and `liftChernTower F₀ r w chMod hcoh` satisfies
`HasFactorialCoker M` (`\label{thm:sc-pnt-nakayama-tower}`). -/
theorem finite_and_hasFactorialCoker_of_modPow_tower
    {K : Type} [AddCommGroup K] [Finite K]
    (F₀ : Type) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ) {M : ℕ} (hM : 2 ≤ M)
    (chMod : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w m)
    (hcoh : IsCoherentChernTower F₀ r w chMod)
    (hcoker : ∀ (m : ℕ) (y : MinLocusModPowH2 F₀ r w m), M.factorial • y ∈ (chMod m).range) :
    Finite (MinLocusPadicH2 F₀ r w) ∧
      HasFactorialCoker M (liftChernTower F₀ r w chMod hcoh) := by
  have _ : Module.Finite ℤ_[r] (MinLocusPadicH2 F₀ r w) :=
    moduleFinite_minLocusPadicH2 F₀ r w
  exact nakayama_coker_descent r (liftChernTower F₀ r w chMod hcoh) hM fun m y ↦
    exists_padic_decomp_of_modPow_coker F₀ r w chMod hcoh M m y
      (hcoker m (minLocusProj F₀ r w m y))

/-! ### 4. Unconditional `Mathlib` Nakayama Surjectivity at Large Primes (`M < r`) -/

private theorem range_closed_padicSmul_of_finite_source (r : ℕ) [hr : Fact r.Prime]
    {K : Type*} {H : Type*} [AddCommGroup K] [Finite K] [AddCommGroup H] [Module ℤ_[r] H]
    (ch : K →+ H) (a : ℤ_[r]) (x : K) :
    a • ch x ∈ ch.range := by
  let _ : Fintype K := Fintype.ofFinite K
  let N : ℕ := Fintype.card K
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_kill : N • ch x = 0 := by
    rw [← map_nsmul, card_nsmul_eq_zero, map_zero]
  let v : ℕ := padicValNat r N
  let q : ℕ := Nat.divMaxPow N r
  have hN_fac : q * r ^ v = N := Nat.divMaxPow_mul_pow_padicValNat r N
  have hcop : Nat.Coprime q r :=
    Nat.Coprime.symm
      (hr.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hr.out.one_lt hN_pos.ne'))
  obtain ⟨uq, huq⟩ := isUnit_natCast_padicInt_of_coprime hcop
  have hrv_kill : ((r : ℤ_[r]) ^ v) • ch x = 0 := by
    have hq_zero : (q : ℤ_[r]) • (((r : ℤ_[r]) ^ v) • ch x) = 0 := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← mul_nsmul', hN_fac]
      exact hN_kill
    calc ((r : ℤ_[r]) ^ v) • ch x
        = (((uq⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) * (uq : ℤ_[r])) • (((r : ℤ_[r]) ^ v) • ch x) := by
            rw [Units.inv_mul, one_smul]
      _ = ((uq⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) • ((q : ℤ_[r]) • (((r : ℤ_[r]) ^ v) • ch x)) := by
            rw [mul_smul, huq]
      _ = 0 := by rw [hq_zero, smul_zero]
  let k : ℕ := (PadicInt.toZModPow v a).val
  have hmod0 : PadicInt.toZModPow v (a - (k : ℤ_[r])) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hmem : a - (k : ℤ_[r]) ∈ Ideal.span {(r : ℤ_[r]) ^ v} := by
    rwa [← PadicInt.ker_toZModPow v, RingHom.mem_ker]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  have ha_eq : a = (k : ℤ_[r]) + b * (r : ℤ_[r]) ^ v := by
    calc a = (k : ℤ_[r]) + (a - (k : ℤ_[r])) := by ring
      _ = (k : ℤ_[r]) + b * (r : ℤ_[r]) ^ v := by rw [hb, mul_comm]
  refine ⟨k • x, ?_⟩
  rw [ha_eq, add_smul, mul_smul, hrv_kill, smul_zero, add_zero, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- **Unconditional `ℤ_[r]`-Nakayama Surjectivity from Finite Sources**:
if `K` is a finite abelian group, `H` is a finitely generated `ℤ_[r]`-module (not assumed finite a
priori), and `ch : K →+ H` satisfies `H = ch.range + r • H`, then `ch` is surjective and `H` is
finite (`\label{thm:sc-pnt-large-prime}`). -/
theorem surjective_and_finite_of_mod_prime_fg (r : ℕ) [Fact r.Prime]
    {K : Type*} {H : Type*} [AddCommGroup K] [Finite K]
    [AddCommGroup H] [Module ℤ_[r] H] [Module.Finite ℤ_[r] H]
    (ch : K →+ H) (hmod : ∀ y : H, ∃ (x : K) (d : H), y = ch x + r • d) :
    Function.Surjective ch ∧ Finite H := by
  let S : Submodule ℤ_[r] H :=
    { carrier := (ch.range : Set H)
      add_mem' := fun ha hb ↦ ch.range.add_mem ha hb
      zero_mem' := ch.range.zero_mem
      smul_mem' := by
        rintro a _ ⟨x, rfl⟩
        exact range_closed_padicSmul_of_finite_source r ch a x }
  let Q := H ⧸ S
  have hfg : (⊤ : Submodule ℤ_[r] Q).FG := Module.Finite.fg_top
  have hle : (⊤ : Submodule ℤ_[r] Q) ≤ Ideal.span {(r : ℤ_[r])} • ⊤ := by
    intro q _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S q
    obtain ⟨x, d, hy⟩ := hmod y
    have hmk : (Submodule.Quotient.mk y : Q) = (r : ℤ_[r]) • (Submodule.Quotient.mk d : Q) := by
      have hx0 : (Submodule.Quotient.mk (ch x) : Q) = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr ⟨x, rfl⟩
      rw [hy, Submodule.Quotient.mk_add, hx0, zero_add, ← Submodule.Quotient.mk_smul,
        Nat.cast_smul_eq_nsmul]
    rw [hmk]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (r : ℤ_[r])) Submodule.mem_top
  obtain ⟨u, hu_mem, hu_kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {(r : ℤ_[r])}) (⊤ : Submodule ℤ_[r] Q) hfg hle
  have hmax : u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[r] := by
    rwa [PadicInt.maximalIdeal_eq_span_p]
  have hu : IsUnit u := by
    by_contra hnu
    have hu_in : u ∈ IsLocalRing.maximalIdeal ℤ_[r] :=
      not_not.mp (IsLocalRing.notMem_maximalIdeal.mp.mt hnu)
    have h1_in : (1 : ℤ_[r]) ∈ IsLocalRing.maximalIdeal ℤ_[r] := by
      have h1 : (1 : ℤ_[r]) = u - (u - 1) := by ring
      rw [h1]
      exact (IsLocalRing.maximalIdeal ℤ_[r]).sub_mem hu_in hmax
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsMaximal.ne_top inferInstance) h1_in
  have hsurj : Function.Surjective ch := fun y ↦ by
    have hq0 : (Submodule.Quotient.mk y : Q) = 0 :=
      hu.smul_eq_zero.mp (hu_kill (Submodule.Quotient.mk y) Submodule.mem_top)
    exact (Submodule.Quotient.mk_eq_zero S).mp hq0
  exact ⟨hsurj, Finite.of_surjective ch hsurj⟩

/-- **Large-Prime (`2 ≤ M < r`) Level-$1$ Mod-$r$ Surjectivity onto `MinLocusPadicH2`**:
without assuming a higher-level tower, any homomorphism
`ch : K →+ MinLocusPadicH2 F₀ r w` from a finite group `K` whose mod-$r$ reduction hits every
`M!`-multiple (`2 ≤ M < r`) is surjective onto `MinLocusPadicH2 F₀ r w` and satisfies
`HasFactorialCoker M ch` (`\label{thm:sc-pnt-large-prime}`). -/
theorem surjective_of_modOne_coker {K : Type*} [AddCommGroup K] [Finite K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [hr : Fact r.Prime] (w : ℤ)
    {M : ℕ} (hM : 2 ≤ M) (hlt : M < r) (ch : K →+ MinLocusPadicH2 F₀ r w)
    (hmod1 : ∀ y : MinLocusPadicH2 F₀ r w,
      M.factorial • minLocusProj F₀ r w 1 y ∈ ((minLocusProj F₀ r w 1).comp ch).range) :
    Function.Surjective ch ∧ Finite (MinLocusPadicH2 F₀ r w) ∧ HasFactorialCoker M ch := by
  have _ : Module.Finite ℤ_[r] (MinLocusPadicH2 F₀ r w) :=
    moduleFinite_minLocusPadicH2 F₀ r w
  have hnot_dvd : ¬ r ∣ M.factorial := by
    rw [hr.out.dvd_factorial]
    omega
  have hcop : Nat.Coprime M.factorial r :=
    (hr.out.coprime_iff_not_dvd.mpr hnot_dvd).symm
  have _ : NeZero r := ⟨hr.out.ne_zero⟩
  let uMod : (ZMod r)ˣ := ZMod.unitOfCoprime M.factorial hcop
  let invM : ℕ := (uMod⁻¹ : (ZMod r)ˣ).val.val
  have hbez : invM * M.factorial % r = 1 % r := by
    refine (ZMod.natCast_eq_natCast_iff (invM * M.factorial) 1 r).mp ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime M.factorial hcop,
      Nat.cast_one]
    exact Units.inv_mul uMod
  have h1_lt_r : 1 < r := hr.out.one_lt
  have h1_mod : 1 % r = 1 := Nat.mod_eq_of_lt h1_lt_r
  have hmod_span : ∀ y : MinLocusPadicH2 F₀ r w,
      ∃ (x : K) (d : MinLocusPadicH2 F₀ r w), y = ch x + r • d := fun y ↦ by
    obtain ⟨x₀, hx₀⟩ := hmod1 y
    have hkill_r : ∀ z : MinLocusModPowH2 F₀ r w 1, r • z = 0 := fun z ↦ by
      simpa only [pow_one] using pow_nsmul_minLocusModPowH2_eq_zero F₀ r w 1 z
    have hproj_eq : minLocusProj F₀ r w 1 (ch (invM • x₀)) = minLocusProj F₀ r w 1 y := by
      have happ : minLocusProj F₀ r w 1 (ch x₀) = M.factorial • minLocusProj F₀ r w 1 y := hx₀
      rw [map_nsmul, map_nsmul, happ, ← mul_nsmul']
      conv_lhs => rw [← Nat.div_add_mod (invM * M.factorial) r]
      rw [add_nsmul, mul_comm r _, mul_nsmul', hkill_r, smul_zero, zero_add, hbez, h1_mod,
        one_nsmul]
    have hker : y - ch (invM • x₀) ∈ (minLocusProj F₀ r w 1).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hproj_eq, sub_self]
    obtain ⟨d, hd⟩ := (mem_ker_minLocusProj_iff F₀ r w 1 _).mp hker
    rw [pow_one] at hd
    exact ⟨invM • x₀, d, by rw [hd, add_sub_cancel]⟩
  obtain ⟨hsurj, hFin⟩ := surjective_and_finite_of_mod_prime_fg r ch hmod_span
  exact ⟨hsurj, hFin, ⟨hM, fun y ↦ hsurj (M.factorial • y)⟩⟩

/-! ### 5. Concrete Ground Producers over `ℚ` at `r = 3` and `r = 7` -/

/-- Scoped primality instance for `3` (`\label{prop:sc-pnt-ground}`). -/
scoped instance instPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Scoped primality instance for `7` (`\label{prop:sc-pnt-ground}`). -/
scoped instance instPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Zero coherent mod-$3^m$ Chern tower from `PUnit` into `MinLocusModPowH2 ℚ 3 3 m`
(`\label{prop:sc-pnt-ground}`). -/
@[expose] def ratThreeZeroTower (m : ℕ) : PUnit →+ MinLocusModPowH2 ℚ 3 3 m := 0

/-- Coherence of `ratThreeZeroTower` (`\label{prop:sc-pnt-ground}`). -/
theorem coherent_ratThreeZeroTower :
    IsCoherentChernTower ℚ 3 3 ratThreeZeroTower :=
  fun m _ ↦ map_zero (minLocusStep ℚ 3 3 (Nat.le_succ m))

/-- Concrete ground verification over `ℚ` at `r = 3` and `r = 7` exercising `MinLocusModPowH2`,
`moduleFinite_minLocusPadicH2`, `liftChernTower`, and `surjective_and_finite_of_mod_prime_fg`
(`\label{prop:sc-pnt-ground}`). -/
theorem ground_padic_nakayama_tower :
    Module.Finite ℤ_[3] (MinLocusPadicH2 ℚ 3 3) ∧
      liftChernTower ℚ 3 3 ratThreeZeroTower coherent_ratThreeZeroTower PUnit.unit = 0 ∧
      (Function.Surjective (AddMonoidHom.id (ZMod (7 ^ 1))) ∧ Finite (ZMod (7 ^ 1))) := by
  let modRing : ℤ_[7] →+* ZMod (7 ^ 1) := PadicInt.toZModPow 1
  let _ : Module ℤ_[7] (ZMod (7 ^ 1)) := Module.compHom (ZMod (7 ^ 1)) modRing
  have _ : Module.Finite ℤ_[7] (ZMod (7 ^ 1)) := by
    refine ⟨⟨{(1 : ZMod (7 ^ 1))}, eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
    have hz : (z.val : ℤ_[7]) • (1 : ZMod (7 ^ 1)) = z := by
      change PadicInt.toZModPow 1 (z.val : ℤ_[7]) * 1 = z
      rw [mul_one, map_natCast, ZMod.natCast_zmod_val]
    rw [← hz]
    exact Submodule.smul_mem _ (z.val : ℤ_[7]) (Submodule.subset_span (Finset.mem_singleton_self 1))
  exact ⟨moduleFinite_minLocusPadicH2 ℚ 3 3,
    map_zero _,
    surjective_and_finite_of_mod_prime_fg 7 (AddMonoidHom.id (ZMod (7 ^ 1)))
      fun y ↦ ⟨y, 0, by rw [AddMonoidHom.id_apply, smul_zero, add_zero]⟩⟩

end PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower

end
