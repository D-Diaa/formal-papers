module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import PaperLib.NumberTheory.AlgebraicKTheory.ModPrimeTate
public import PaperLib.NumberTheory.AlgebraicKTheory.ProjectiveTateLimit
public import PaperLib.NumberTheory.AlgebraicKTheory.SouleChernTower
public import PaperLib.NumberTheory.AlgebraicKTheory.UniversalLinearChern

/-!
# Cohomological Target Towers, Completed Chern Limits, and Borel–Adams–Factorial Theory

This module bridges finite-level mod-$p^m$ linear Chern cohomology (`TwistedH1`)
with submodule-quotient Tate cohomology (`ModPrimeTate.ModPrimeTateH1`), assembles the target
mod-$p^m$ projective module tower `etaleChernTargetTower`, establishes C. Soulé's regular-twist
vanishing and continuous $p$-adic cohomology comparison (*Invent. Math.* **55** (1979), 251–295),
and develops $\mathbb{Z}_p$-completed linear extensions, Dwyer–Friedlander–Soulé Nakayama
surjectivity (*Trans. Amer. Math. Soc.* **292** (1985), 247–280), Borel equal-rank torsion-kernel
identification, Adams $\psi^k$-eigenspace annihilation, and integral $p$-adic étale Chern characters
under standard Lean axioms.

## Main declarations

1. **Target Mod-$p^m$ Tate $H^1$ Tower and Regular-Twist Comparison**:
   `twistedH1EquivModPrimeTateH1`, `reduceH1_twistedH1EquivModPrimeTateH1`,
   `etaleChernTargetTower`, `restrictInverseLimitH1`, `cyclotomicTowerOfPadic`,
   `padicEtaleComparison`, `padicTateH1_int_torsion_free_of_regularTwist`, and
   `soule_regularTwist_vanishing_and_padic_comparison`.
2. **$\mathbb{Z}_p$-Completed Linear Extensions and Prime-to-$p$ Torsion Vanishing**:
   `completedEtaleMapOfHom`, `completedEtaleMapOfHom_unique`,
   `tmul_eq_zero_of_coprime_nsmul_eq_zero`, and `castTargetLimitEquiv`.
3. **Nakayama Surjectivity, Borel Equal-Rank Isomorphism, Adams Filtering, and Characters**:
   `tensorFreeLatticeEquiv`, `tensorBorelCoprimeTorsionEquiv`,
   `dwyerFriedlanderSoule_surjectivity_lifting`, `borelFreeEtaleLinearEquiv`,
   `borelCompletedEtaleLinearEquiv`, `borel_equalRank_isomorphism_and_torsion_kernel`,
   `elemChernPoly_adamsScale`, `newtonPowerSum_adamsScale`, `etaleChern_adams_annihilation`,
   `EtaleChernCharacter`, `etaleChernCharacterOfLePrime`, and
   `etaleChernCharacter_smallWeight_and_cokernel_bound`.
4. **Concrete Ground Realizations and Sharpness Counterexamples**:
   `intAdditiveEtaleChernCharThree`, `dihedralRegularEtaleChernCharFive`,
   `concrete_etaleChernCharacter_producers_nontrivial`,
   `sharpness_dyadic_prime_two_h0_obstruction`,
   `sharpness_critical_fermat_weights_p3_i2_and_p5_i4`, and
   `sharpness_critical_factorial_weight_p3_i4`.

Corresponds 1-to-1.
-/

@[expose] public noncomputable section

open scoped BigOperators TensorProduct
open scoped NumberTheory.AlgebraicKTheory.ModPrimeTate
open scoped NumberTheory.AlgebraicKTheory.ModPrimeTate.CyclotomicTowerCharacter
open scoped NumberTheory.AlgebraicKTheory.ModPrimeTate.TwistedOneCocycle
open scoped NumberTheory.AlgebraicKTheory.ProjectiveTateLimit
open scoped NumberTheory.AlgebraicKTheory.SouleChernTower
open scoped NumberTheory.AlgebraicKTheory.SouleChernTower.ChernLevelTower
open scoped NumberTheory.AlgebraicKTheory.UniversalLinearChern
open scoped NumberTheory.AlgebraicKTheory.UniversalLinearChern.TwistedOneCocycle
open scoped NumberTheory.AlgebraicKTheory.UniversalLinearChern.KummerCocycleHom

namespace NumberTheory.AlgebraicKTheory.CompletedChernLimit

universe u v w

/-! ### Section 1: Cohomological Target Tower and Soulé's Regular-Twist Comparison -/

section CohomologyTargetTower

private lemma tateAct_val_eq {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (m i : ℕ) (g : G) (x : ZMod (p ^ m)) :
    ModPrimeTate.tateAct χ m i g x =
      ((χ.charMod m g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * x := by
  rw [Units.val_pow_eq_pow_val]
  rfl

/-- Linear map identifying a `UniversalLinearChern.TwistedOneCocycle` with an element of `Z^1`. -/
def ulcCocycleToModPrimeTate {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (m i : ℕ) :
    UniversalLinearChern.TwistedOneCocycle G (χ.charMod m) i →ₗ[ZMod (p ^ m)]
      ModPrimeTate.TwistedCocycleSubmodule χ m i where
  toFun c := ⟨c, by
    rw [ModPrimeTate.mem_twistedCocycleSubmodule]
    intro g h
    rw [tateAct_val_eq]
    exact c.map_mul_twisted g h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `ZMod (p ^ m)`-linear equivalence between cochain and submodule $1$-cocycles. -/
def twistedCocycleEquivModPrimeTate {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (m i : ℕ) :
    UniversalLinearChern.TwistedOneCocycle G (χ.charMod m) i ≃ₗ[ZMod (p ^ m)]
      ModPrimeTate.TwistedCocycleSubmodule χ m i where
  toLinearMap := ulcCocycleToModPrimeTate χ m i
  invFun f := ⟨f.1, fun g h => by
    have hf := f.2 g h
    rw [Units.val_pow_eq_pow_val]
    exact hf⟩
  left_inv _ := UniversalLinearChern.TwistedOneCocycle.ext fun _ => rfl
  right_inv _ := Subtype.ext rfl

/-- Canonical `ZMod (p ^ m)`-linear equivalence identifying `UniversalLinearChern.TwistedH1`
with `ModPrimeTate.ModPrimeTateH1`. -/
def twistedH1EquivModPrimeTateH1 {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (m i : ℕ) :
    UniversalLinearChern.TwistedH1 G (χ.charMod m) i ≃ₗ[ZMod (p ^ m)]
      ModPrimeTate.ModPrimeTateH1 χ m i :=
  Submodule.Quotient.equiv
    (UniversalLinearChern.twistedCoboundarySubmodule G (χ.charMod m) i)
    (ModPrimeTate.TwistedCoboundaryInCocycle χ m i)
    (twistedCocycleEquivModPrimeTate χ m i)
    (by
      ext c
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨d, hd, rfl⟩
        have hd0 : UniversalLinearChern.twistedH1Mk (χ.charMod m) i d =
            UniversalLinearChern.twistedH1Mk (χ.charMod m) i 0 := by
          rw [map_zero]
          exact (Submodule.Quotient.mk_eq_zero _).mpr hd
        have hd' : UniversalLinearChern.IsTwistedCoboundary d := by
          have hsub := (UniversalLinearChern.twistedH1Mk_eq_iff_sub_mem d 0).mp hd0
          rwa [sub_zero] at hsub
        rcases hd' with ⟨a, rfl⟩
        rw [ModPrimeTate.mem_twistedCoboundaryInCocycle]
        refine ⟨a, fun g => ?_⟩
        change UniversalLinearChern.twistedCoboundary (χ.charMod m) i a g =
          ModPrimeTate.tateAct χ m i g a - a
        rw [UniversalLinearChern.twistedCoboundary_apply, tateAct_val_eq]
        ring
      · intro hc
        rw [ModPrimeTate.mem_twistedCoboundaryInCocycle] at hc
        rcases hc with ⟨a, ha⟩
        refine ⟨UniversalLinearChern.twistedCoboundary (χ.charMod m) i a, ?_, ?_⟩
        · rw [← Submodule.Quotient.mk_eq_zero]
          exact UniversalLinearChern.twistedH1Mk_twistedCoboundary (χ.charMod m) i a
        · refine Subtype.ext (funext fun g => ?_)
          change UniversalLinearChern.twistedCoboundary (χ.charMod m) i a g = c.1 g
          rw [ha g, UniversalLinearChern.twistedCoboundary_apply, tateAct_val_eq]
          ring)

@[scoped simp]
theorem twistedH1EquivModPrimeTateH1_mk {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (m i : ℕ)
    (c : UniversalLinearChern.TwistedOneCocycle G (χ.charMod m) i) :
    twistedH1EquivModPrimeTateH1 χ m i (UniversalLinearChern.twistedH1Mk (χ.charMod m) i c) =
      Submodule.Quotient.mk (ulcCocycleToModPrimeTate χ m i c) := rfl

/-- Pointwise equality criterion for `UniversalLinearChern.castTwistedH1` on quotient classes. -/
theorem castTwistedH1_mk_of_eq {G : Type u} [Group G] {p m i : ℕ}
    {χ₁ χ₂ : G →* (ZMod (p ^ m))ˣ} (hEq : χ₁ = χ₂)
    (c₁ : UniversalLinearChern.TwistedOneCocycle G χ₁ i)
    (c₂ : UniversalLinearChern.TwistedOneCocycle G χ₂ i) (hfun : ∀ g : G, c₁ g = c₂ g) :
    UniversalLinearChern.castTwistedH1 hEq (UniversalLinearChern.twistedH1Mk χ₁ i c₁) =
      UniversalLinearChern.twistedH1Mk χ₂ i c₂ := by
  subst hEq
  change UniversalLinearChern.twistedH1Mk χ₁ i c₁ = UniversalLinearChern.twistedH1Mk χ₁ i c₂
  exact congrArg _ (UniversalLinearChern.TwistedOneCocycle.ext hfun)

/-- Intertwining of `twistedH1EquivModPrimeTateH1` with mod-$p^m$ level reduction ($m \le m'$). -/
theorem reduceH1_twistedH1EquivModPrimeTateH1 {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) {m m' : ℕ} (hle : m ≤ m')
    (α : UniversalLinearChern.TwistedH1 G (χ.charMod m') i) :
    ModPrimeTate.reduceH1 χ i hle (twistedH1EquivModPrimeTateH1 χ m' i α) =
      twistedH1EquivModPrimeTateH1 χ m i
        (UniversalLinearChern.castTwistedH1 (χ.compat hle)
          (UniversalLinearChern.reduceTwistedH1 p hle (χ.charMod m') i α)) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  have hcompat : UniversalLinearChern.reduceCyclotomic p hle (χ.charMod m') = χ.charMod m :=
    χ.compat hle
  let π := ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))
  change ModPrimeTate.reduceH1 χ i hle (twistedH1EquivModPrimeTateH1 χ m' i
      (UniversalLinearChern.twistedH1Mk (χ.charMod m') i c)) =
    twistedH1EquivModPrimeTateH1 χ m i (UniversalLinearChern.castTwistedH1 hcompat
      (UniversalLinearChern.reduceTwistedH1 p hle (χ.charMod m') i
        (UniversalLinearChern.twistedH1Mk (χ.charMod m') i c)))
  rw [twistedH1EquivModPrimeTateH1_mk, UniversalLinearChern.reduceTwistedH1_mk]
  let cRed : UniversalLinearChern.TwistedOneCocycle G (χ.charMod m) i :=
    ⟨fun g => π (c g), fun g h => by
      have hcast := congrArg π (c.map_mul_twisted g h)
      rw [π.map_add, π.map_mul, Units.val_pow_eq_pow_val,
        χ.castHom_coe_charMod_pow hle i g, ← Units.val_pow_eq_pow_val] at hcast
      exact hcast⟩
  rw [castTwistedH1_mk_of_eq hcompat (c.reduceLevel hle) cRed (fun _ => rfl),
    twistedH1EquivModPrimeTateH1_mk]
  rfl

/-- Target projective mod-$p^m$ Tate cohomology tower
$(H^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i)))_{m \in \mathbb{N}}$. -/
def etaleChernTargetTower {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) :
    ProjectiveTateLimit.ProjectiveModTower.{u} where
  level m := ModPrimeTate.ModPrimeTateH1 χ m i
  transition {_ _} hle := (ModPrimeTate.reduceH1 χ i hle).toAddMonoidHom
  transition_self m := AddMonoidHom.ext fun z => ModPrimeTate.reduceH1_refl χ i m z
  transition_comp h₁₂ h₂₃ := AddMonoidHom.ext fun z => ModPrimeTate.reduceH1_trans χ i h₁₂ h₂₃ z

@[scoped simp]
theorem etaleChernTargetTower_level {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i m : ℕ) :
    (etaleChernTargetTower χ i).level m = ModPrimeTate.ModPrimeTateH1 χ m i := rfl

theorem etaleChernTargetTower_transition_apply {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) {m m' : ℕ} (hle : m ≤ m')
    (z : ModPrimeTate.ModPrimeTateH1 χ m' i) :
    (etaleChernTargetTower χ i).transition hle z = ModPrimeTate.reduceH1 χ i hle z := rfl

/-- Compatible `ZMod (p ^ m)`-module tower instance on `etaleChernTargetTower χ i`. -/
scoped instance instModPowTowerModuleEtaleTarget {G : Type u} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) :
    ProjectiveTateLimit.ModPowTowerModule p (etaleChernTargetTower χ i) where
  moduleLevel m := inferInstanceAs (Module (ZMod (p ^ m)) (ModPrimeTate.ModPrimeTateH1 χ m i))
  transition_smul hle r z := (ModPrimeTate.reduceH1 χ i hle).map_smulₛₗ r z

/-- Contravariant group-restriction morphism on `etaleChernTargetTower` along `ψ : H →* G`. -/
def restrictTargetTowerHom {G : Type u} {H : Type v} [Group G] [Group H] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) (ψ : H →* G) :
    ProjectiveTateLimit.ProjectiveTowerHom
      (etaleChernTargetTower χ i) (etaleChernTargetTower (χ.comap ψ) i) where
  app m := (ModPrimeTate.restrictH1 χ m i ψ).toAddMonoidHom
  comm_transition {_ _} _ z := by
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ z
    rw [← hf]
    rfl

/-- Levelwise `ZMod (p ^ m)`-linearity of `restrictTargetTowerHom`. -/
theorem isModPowLinear_restrictTargetTowerHom {G : Type u} {H : Type v} [Group G] [Group H]
    {p : ℕ} (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) (ψ : H →* G) :
    (restrictTargetTowerHom χ i ψ).IsModPowLinear p :=
  fun m r z => (ModPrimeTate.restrictH1 χ m i ψ).map_smul r z

/-- Contravariant `ℤ_[p]`-linear group restriction on `InverseLimitElement`. -/
def restrictInverseLimitH1 {G : Type u} {H : Type v} [Group G] [Group H] {p : ℕ} [Fact p.Prime]
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) (ψ : H →* G) :
    ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i) →ₗ[ℤ_[p]]
      ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower (χ.comap ψ) i) :=
  (restrictTargetTowerHom χ i ψ).mapLimitLinear (isModPowLinear_restrictTargetTowerHom χ i ψ)

@[scoped simp]
theorem restrictInverseLimitH1_val {G : Type u} {H : Type v} [Group G] [Group H] {p : ℕ}
    [Fact p.Prime] (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) (ψ : H →* G)
    (z : ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i)) (m : ℕ) :
    (restrictInverseLimitH1 χ i ψ z).val m = ModPrimeTate.restrictH1 χ m i ψ (z.val m) := rfl

/-- Identity functoriality of `restrictInverseLimitH1` at each level `m`. -/
theorem restrictInverseLimitH1_id {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ)
    (z : ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i)) (m : ℕ) :
    (restrictInverseLimitH1 χ i (MonoidHom.id G) z).val m = z.val m := by
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (z.val m)
  rw [restrictInverseLimitH1_val, ← hf]
  rfl

/-- Contravariant composition law for `restrictInverseLimitH1`. -/
theorem restrictInverseLimitH1_comp {G : Type u} {H : Type v} {L : Type w}
    [Group G] [Group H] [Group L] {p : ℕ} [Fact p.Prime]
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) (ψ₁ : H →* G) (ψ₂ : L →* H)
    (z : ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i)) (m : ℕ) :
    (restrictInverseLimitH1 χ i (ψ₁.comp ψ₂) z).val m =
      (restrictInverseLimitH1 (χ.comap ψ₁) i ψ₂ (restrictInverseLimitH1 χ i ψ₁ z)).val m := by
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (z.val m)
  rw [restrictInverseLimitH1_val, restrictInverseLimitH1_val, restrictInverseLimitH1_val, ← hf]
  rfl

/-- Cyclotomic character tower induced by reducing `χ_p : G →* ℤ_[p]ˣ` modulo $p^m$. -/
def cyclotomicTowerOfPadic {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    (χ_p : G →* ℤ_[p]ˣ) : ModPrimeTate.CyclotomicTowerCharacter G p where
  charMod m := (Units.map (PadicInt.toZModPow m).toMonoidHom).comp χ_p
  compat {m m'} hle := MonoidHom.ext fun g => Units.ext (by
    change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))
      (PadicInt.toZModPow m' (χ_p g : ℤ_[p])) = PadicInt.toZModPow m (χ_p g : ℤ_[p])
    rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow m m' hle])

@[scoped simp]
theorem cyclotomicTowerOfPadic_charMod_coe {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    (χ_p : G →* ℤ_[p]ˣ) (m : ℕ) (g : G) :
    ((cyclotomicTowerOfPadic χ_p).charMod m g : ZMod (p ^ m)) =
      PadicInt.toZModPow m (χ_p g : ℤ_[p]) := rfl

/-- Levelwise `ZMod (p ^ m)`-linear isomorphism identifying `ProjectiveTateLimit.ModPowTateH1`
with `ModPrimeTate.ModPrimeTateH1 (cyclotomicTowerOfPadic χ_p)`. -/
def modPowTateH1EquivModPrimeTateH1 {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    (χ_p : G →* ℤ_[p]ˣ) (i m : ℕ) :
    ProjectiveTateLimit.ModPowTateH1 χ_p i m ≃ₗ[ZMod (p ^ m)]
      ModPrimeTate.ModPrimeTateH1 (cyclotomicTowerOfPadic χ_p) m i :=
  let cocycleEquiv : ProjectiveTateLimit.ModPowTwistedCocycle χ_p i m ≃ₗ[ZMod (p ^ m)]
      ModPrimeTate.TwistedCocycleSubmodule (cyclotomicTowerOfPadic χ_p) m i :=
    { toFun := fun c => ⟨c.toFun, fun g h => c.map_mul_twisted g h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨f.1, f.2⟩
      left_inv := fun _ => ProjectiveTateLimit.ModPowTwistedCocycle.ext fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  Submodule.Quotient.equiv
    (ProjectiveTateLimit.ModPowCoboundarySubmodule χ_p i m)
    (ModPrimeTate.TwistedCoboundaryInCocycle (cyclotomicTowerOfPadic χ_p) m i)
    cocycleEquiv
    (by
      ext f
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨c, hc, rfl⟩
        rw [ProjectiveTateLimit.mem_modPowCoboundarySubmodule_iff] at hc
        rw [ModPrimeTate.mem_twistedCoboundaryInCocycle]
        exact hc
      · intro hf
        rw [ModPrimeTate.mem_twistedCoboundaryInCocycle] at hf
        refine ⟨⟨f.1, f.2⟩, ?_, Subtype.ext rfl⟩
        rw [ProjectiveTateLimit.mem_modPowCoboundarySubmodule_iff]
        exact hf)

/-- Canonical `ℤ_[p]`-linear isomorphism between the inverse limits of `modPowTateH1Tower χ_p i`
and `etaleChernTargetTower (cyclotomicTowerOfPadic χ_p) i`. -/
def modPowLimitEquivTargetLimit {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    (χ_p : G →* ℤ_[p]ˣ) (i : ℕ) :
    ProjectiveTateLimit.InverseLimitElement (ProjectiveTateLimit.modPowTateH1Tower χ_p i) ≃ₗ[ℤ_[p]]
      ProjectiveTateLimit.InverseLimitElement
        (etaleChernTargetTower (cyclotomicTowerOfPadic χ_p) i) :=
  let fwdHom : ProjectiveTateLimit.ProjectiveTowerHom
      (ProjectiveTateLimit.modPowTateH1Tower χ_p i)
      (etaleChernTargetTower (cyclotomicTowerOfPadic χ_p) i) :=
    { app := fun m => (modPowTateH1EquivModPrimeTateH1 χ_p i m).toAddMonoidHom
      comm_transition := fun {_ m'} _ x =>
        Submodule.Quotient.induction_on
          (ProjectiveTateLimit.ModPowCoboundarySubmodule χ_p i m') x fun _ => rfl }
  let invHom : ProjectiveTateLimit.ProjectiveTowerHom
      (etaleChernTargetTower (cyclotomicTowerOfPadic χ_p) i)
      (ProjectiveTateLimit.modPowTateH1Tower χ_p i) :=
    { app := fun m => (modPowTateH1EquivModPrimeTateH1 χ_p i m).symm.toAddMonoidHom
      comm_transition := fun {_ _} _ z => by
        obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ z
        rw [← hf]
        rfl }
  LinearEquiv.ofLinearMap
    (fwdHom.mapLimitLinear fun m r x => (modPowTateH1EquivModPrimeTateH1 χ_p i m).map_smul r x)
    (invHom.mapLimitLinear fun m r z =>
      (modPowTateH1EquivModPrimeTateH1 χ_p i m).symm.map_smul r z)
    (LinearMap.ext fun z => ProjectiveTateLimit.InverseLimitElement.ext fun m =>
      (modPowTateH1EquivModPrimeTateH1 χ_p i m).apply_symm_apply (z.val m))
    (LinearMap.ext fun x => ProjectiveTateLimit.InverseLimitElement.ext fun m =>
      (modPowTateH1EquivModPrimeTateH1 χ_p i m).symm_apply_apply (x.val m))

/-- Canonical `ℤ_[p]`-linear continuous cohomology comparison homomorphism into
`InverseLimitElement (etaleChernTargetTower (cyclotomicTowerOfPadic χ_p) i)`. -/
def padicEtaleComparison {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    (χ_p : G →* ℤ_[p]ˣ) (i : ℕ) :
    ProjectiveTateLimit.PadicTateH1 χ_p i →ₗ[ℤ_[p]]
      ProjectiveTateLimit.InverseLimitElement
        (etaleChernTargetTower (cyclotomicTowerOfPadic χ_p) i) :=
  (modPowLimitEquivTargetLimit χ_p i).toLinearMap.comp
    (ProjectiveTateLimit.padicToProjectiveH1 χ_p i)

/-- Identification of `PadicInt.toZMod` with `ZMod.castHom` composed with `PadicInt.toZModPow 1`. -/
theorem toZMod_eq_castHom_pow_one {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    PadicInt.toZMod z =
      ZMod.castHom (dvd_pow_self p (by omega : (1 : ℕ) ≠ 0)) (ZMod p)
        (PadicInt.toZModPow 1 z) := by
  let cast1 : ZMod (p ^ 1) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega : (1 : ℕ) ≠ 0)) (ZMod p)
  have hbij : Function.Bijective cast1 := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨ZMod.ringHom_surjective cast1, by simp [ZMod.card]⟩
  have hker : RingHom.ker (PadicInt.toZMod (p := p)) =
      RingHom.ker (cast1.comp (PadicInt.toZModPow 1)) := by
    ext w
    have h1 : w ∈ RingHom.ker (PadicInt.toZMod (p := p)) ↔
        w ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, PadicInt.ker_toZModPow, pow_one]
    rw [RingHom.mem_ker, RingHom.mem_ker] at h1
    rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply, h1]
    exact ⟨fun hw => by simp [hw], fun hw => hbij.injective (by simpa using hw)⟩
  exact RingHom.congr_fun (ZMod.ringHom_eq_of_ker_eq _ _ hker) z

/-- Soulé's mod-$p$ regular-twist unit condition implies non-vanishing of the residue of
`(χ_p γ : ℤ_[p]) ^ i - 1`. -/
theorem toZMod_sub_one_ne_zero_of_regularTwist {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    (χ_p : G →* ℤ_[p]ˣ) {i : ℕ} {γ : G}
    (hγ : IsUnit ((((cyclotomicTowerOfPadic χ_p).charModOne γ : ZMod p) ^ i) - 1)) :
    PadicInt.toZMod ((χ_p γ : ℤ_[p]) ^ i - 1) ≠ 0 := by
  rw [toZMod_eq_castHom_pow_one, map_sub, map_one, map_sub, map_one]
  have hpow : ZMod.castHom (dvd_pow_self p (by omega : (1 : ℕ) ≠ 0)) (ZMod p)
      (PadicInt.toZModPow 1 ((χ_p γ : ℤ_[p]) ^ i)) =
      (((cyclotomicTowerOfPadic χ_p).charModOne γ : ZMod p) ^ i) := by
    rw [map_pow, ← cyclotomicTowerOfPadic_charMod_coe]
    exact (cyclotomicTowerOfPadic χ_p).castHom_prime_coe_charMod_pow (le_refl 1) i γ
  rw [hpow]
  exact hγ.ne_zero

/-- Under Soulé's regular-twist hypothesis, $H^1(G, \mathbb{Z}_p(i))$ is
$\mathbb{Z}$-torsion-free. -/
theorem padicTateH1_int_torsion_free_of_regularTwist {G : Type u} [Group G] {p : ℕ}
    [hp : Fact p.Prime] (χ_p : G →* ℤ_[p]ˣ) {i : ℕ}
    (hreg : ∃ γ : G, IsUnit ((((cyclotomicTowerOfPadic χ_p).charModOne γ : ZMod p) ^ i) - 1)) :
    ∀ {n : ℕ}, 0 < n → ∀ {x : ProjectiveTateLimit.PadicTateH1 χ_p i}, n • x = 0 → x = 0 := by
  rcases hreg with ⟨γ, hγ⟩
  have hres : ∃ g : G, PadicInt.toZMod ((χ_p g : ℤ_[p]) ^ i - 1) ≠ 0 :=
    ⟨γ, toZMod_sub_one_ne_zero_of_regularTwist χ_p hγ⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn x hnx
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hn
      have hp_gt : 1 < p := hp.out.one_lt
      have hpk : (p : ℤ_[p]) • (k • x) = 0 := by
        rw [Nat.cast_smul_eq_nsmul, ← mul_smul]
        exact hnx
      exact ih k (by nlinarith) hk_pos (ProjectiveTateLimit.padicTateH1_p_torsion_free hres hpk)
    · have hunit : IsUnit (n : ℤ_[p]) := by
        rw [SouleChernTower.isUnit_padicInt_iff_toZMod_ne_zero, map_natCast]
        exact fun h0 => hdvd ((ZMod.natCast_eq_zero_iff n p).mp h0)
      rcases hunit with ⟨u, hu⟩
      have hux : (u : ℤ_[p]) • x = 0 := by
        rw [hu, Nat.cast_smul_eq_nsmul]
        exact hnx
      calc
        x = ((u⁻¹ * u : ℤ_[p]ˣ) : ℤ_[p]) • x := by rw [inv_mul_cancel, Units.val_one, one_smul]
        _ = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((u : ℤ_[p]) • x) := by rw [Units.val_mul, mul_smul]
        _ = 0 := by rw [hux, smul_zero]

/-- **Soulé's Regular-Twist Vanishing and $p$-Adic Cohomology Comparison Theorem**:
When $\bar{\chi}_1(\gamma)$ has order $p - 1$ and $(p - 1) \nmid i$, $H^0 = 0$ for all $m \ge 1$,
Bockstein pushforward on $H^1$ is injective, `padicEtaleComparison` is injective, and
$H^1(G, \mathbb{Z}_p(i))$ is completely $\mathbb{Z}$-torsion-free. -/
theorem soule_regularTwist_vanishing_and_padic_comparison {G : Type u} [Group G] {p : ℕ}
    [hp : Fact p.Prime] (χ_p : G →* ℤ_[p]ˣ) {i : ℕ} {γ : G}
    (hord : orderOf ((cyclotomicTowerOfPadic χ_p).charModOne γ) = p - 1)
    (hi : ¬ (p - 1) ∣ i) :
    (∀ {m : ℕ}, 1 ≤ m →
        ModPrimeTate.TateH0Submodule (cyclotomicTowerOfPadic χ_p) m i = ⊥) ∧
      (∀ (a : ℕ) {b : ℕ}, 1 ≤ b →
        Function.Injective (ModPrimeTate.pushforwardH1 (cyclotomicTowerOfPadic χ_p) i a b)) ∧
      Function.Injective (padicEtaleComparison χ_p i) ∧
      (∀ {n : ℕ}, 0 < n → ∀ {x : ProjectiveTateLimit.PadicTateH1 χ_p i}, n • x = 0 → x = 0) := by
  have hunit : IsUnit ((((cyclotomicTowerOfPadic χ_p).charModOne γ : ZMod p) ^ i) - 1) :=
    ModPrimeTate.isUnit_charModOne_pow_sub_one_of_orderOf (cyclotomicTowerOfPadic χ_p) hord hi
  refine ⟨fun hm => ModPrimeTate.tateH0Submodule_eq_bot_of_regularTwist _ hm ⟨γ, hunit⟩,
    fun a _ hb => ModPrimeTate.pushforwardH1_injective_of_regularTwist _ i a _
      hp.out.ne_zero hb ⟨γ, hunit⟩,
    (modPowLimitEquivTargetLimit χ_p i).injective.comp
      (ProjectiveTateLimit.padicToProjectiveH1_injective
        ⟨γ, toZMod_sub_one_ne_zero_of_regularTwist χ_p hunit⟩),
    padicTateH1_int_torsion_free_of_regularTwist χ_p ⟨γ, hunit⟩⟩

end CohomologyTargetTower

/-! ### Section 2: $\mathbb{Z}_p$-Completed Linear Extensions and Torsion Annihilation -/

section CompletedLinearExtension

/-- Canonical `ℤ_[p]`-linear extension $\mathbb{Z}_p \otimes_{\mathbb{Z}} K \to M$ of
$f : K \to+ M$. -/
def completedEtaleMapOfHom {p : ℕ} [Fact p.Prime] {K : Type u} [AddCommGroup K]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M] (f : K →+ M) :
    TensorProduct ℤ ℤ_[p] K →ₗ[ℤ_[p]] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z =>
        { toFun := fun x => z • f x
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun n x => by rw [RingHom.id_apply, map_zsmul, smul_comm] }
      map_add' := fun z₁ z₂ => LinearMap.ext fun x => add_smul z₁ z₂ (f x)
      map_smul' := fun r z => LinearMap.ext fun x => by
        rw [RingHom.id_apply, LinearMap.smul_apply]
        exact mul_smul r z (f x) }

@[scoped simp]
theorem completedEtaleMapOfHom_tmul {p : ℕ} [Fact p.Prime] {K : Type u} [AddCommGroup K]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M] (f : K →+ M) (z : ℤ_[p]) (x : K) :
    completedEtaleMapOfHom (p := p) f (z ⊗ₜ[ℤ] x) = z • f x := rfl

theorem completedEtaleMapOfHom_one_tmul {p : ℕ} [Fact p.Prime] {K : Type u} [AddCommGroup K]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M] (f : K →+ M) (x : K) :
    completedEtaleMapOfHom (p := p) f ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) = f x :=
  one_smul ℤ_[p] (f x)

/-- Uniqueness of the `ℤ_[p]`-completed map `completedEtaleMapOfHom f`. -/
theorem completedEtaleMapOfHom_unique {p : ℕ} [Fact p.Prime] {K : Type u} [AddCommGroup K]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M] (f : K →+ M)
    {Φ : TensorProduct ℤ ℤ_[p] K →ₗ[ℤ_[p]] M}
    (hΦ : ∀ x : K, Φ ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) = f x) :
    Φ = completedEtaleMapOfHom (p := p) f :=
  TensorProduct.AlgebraTensorModule.ext fun z x => by
    have hz : z ⊗ₜ[ℤ] x = z • ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, Φ.map_smul, (completedEtaleMapOfHom (p := p) f).map_smul, hΦ x,
      completedEtaleMapOfHom_one_tmul]

/-- Prime-to-$p$ torsion elements in $K$ vanish inside $\mathbb{Z}_p \otimes_{\mathbb{Z}} K$. -/
theorem tmul_eq_zero_of_coprime_nsmul_eq_zero {p : ℕ} [hp : Fact p.Prime]
    {K : Type u} [AddCommGroup K] {n : ℕ} (hcop : p.Coprime n) {x : K} (hnx : n • x = 0)
    (z : ℤ_[p]) : z ⊗ₜ[ℤ] x = (0 : TensorProduct ℤ ℤ_[p] K) := by
  have hunit : IsUnit (n : ℤ_[p]) := by
    rw [SouleChernTower.isUnit_padicInt_iff_toZMod_ne_zero, map_natCast]
    exact fun h0 => (hp.out.coprime_iff_not_dvd.mp hcop) ((ZMod.natCast_eq_zero_iff n p).mp h0)
  rcases hunit with ⟨u, hu⟩
  have hmul : z = (z * (u⁻¹ : ℤ_[p]ˣ)) * (n : ℤ_[p]) := by
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  have hnsmul : (n : ℤ) • x = 0 := by simpa only [natCast_zsmul] using hnx
  calc
    z ⊗ₜ[ℤ] x = ((z * (u⁻¹ : ℤ_[p]ˣ)) * (n : ℤ)) ⊗ₜ[ℤ] x := by rw [Int.cast_natCast, ← hmul]
    _ = ((n : ℤ) • (z * (u⁻¹ : ℤ_[p]ˣ))) ⊗ₜ[ℤ] x := by rw [zsmul_eq_mul, mul_comm]
    _ = (z * (u⁻¹ : ℤ_[p]ˣ)) ⊗ₜ[ℤ] ((n : ℤ) • x) := TensorProduct.smul_tmul (n : ℤ) _ x
    _ = 0 := by rw [hnsmul, TensorProduct.tmul_zero]

/-- Transport `ℤ_[p]`-linear equivalence on `InverseLimitElement` along `hχ : χ₁ = χ₂`. -/
def castTargetLimitEquiv {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {χ₁ χ₂ : ModPrimeTate.CyclotomicTowerCharacter G p} (hχ : χ₁ = χ₂) (i : ℕ) :
    ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ₁ i) ≃ₗ[ℤ_[p]]
      ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ₂ i) :=
  hχ ▸ LinearEquiv.refl ℤ_[p] _

end CompletedLinearExtension

/-! ### Section 3: Nakayama Surjectivity, Borel Isomorphism, Adams Filtering, and Characters -/

section SurjectivityBorelAndAdams

/-- Canonical embedding of the integer lattice `Fin r → ℤ` into `Fin r → ℤ_[p]`. -/
def intVecToPadicHom (p r : ℕ) [Fact p.Prime] : (Fin r → ℤ) →+ (Fin r → ℤ_[p]) where
  toFun v a := (v a : ℤ_[p])
  map_zero' := funext fun _ => Int.cast_zero
  map_add' _ _ := funext fun _ => Int.cast_add _ _

/-- Canonical `ℤ_[p]`-linear isomorphism $\mathbb{Z}_p \otimes_{\mathbb{Z}} \mathbb{Z}^r \simeq
\mathbb{Z}_p^r$. -/
def tensorFreeLatticeEquiv (p r : ℕ) [Fact p.Prime] :
    TensorProduct ℤ ℤ_[p] (Fin r → ℤ) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
  let fwd : TensorProduct ℤ ℤ_[p] (Fin r → ℤ) →ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
    completedEtaleMapOfHom (p := p) (intVecToPadicHom p r)
  let inv : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] TensorProduct ℤ ℤ_[p] (Fin r → ℤ) :=
    { toFun := fun w => ∑ a : Fin r, (w a) ⊗ₜ[ℤ] (Pi.single (M := fun _ => ℤ) a 1)
      map_add' := fun _ _ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, ← smul_eq_mul, TensorProduct.smul_tmul'] }
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun w => funext fun b => by
      change (fwd (∑ a : Fin r, (w a) ⊗ₜ[ℤ] (Pi.single (M := fun _ => ℤ) a 1))) b = w b
      rw [map_sum, Finset.sum_apply]
      have hterm : ∀ a : Fin r,
          (fwd ((w a) ⊗ₜ[ℤ] (Pi.single (M := fun _ => ℤ) a 1))) b = if b = a then w a else 0 := by
        intro a
        change w a * ((Pi.single (M := fun _ => ℤ) a 1 b : ℤ) : ℤ_[p]) = if b = a then w a else 0
        by_cases hba : b = a
        · subst hba
          simp
        · simp [hba]
      simp_rw [hterm]
      simp)
    (TensorProduct.AlgebraTensorModule.ext fun z v => by
      have hv : v = ∑ a : Fin r, v a • Pi.single (M := fun _ => ℤ) a 1 := by
        funext b
        simp [Finset.sum_apply, Pi.single_apply]
      change ∑ a : Fin r, (z * (v a : ℤ_[p])) ⊗ₜ[ℤ] Pi.single (M := fun _ => ℤ) a 1 = z ⊗ₜ[ℤ] v
      conv_rhs => rw [hv]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      symm
      rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm])

/-- Canonical `ℤ_[p]`-linear isomorphism $\mathbb{Z}_p \otimes_{\mathbb{Z}} (\mathbb{Z}^r \oplus T)
\simeq \mathbb{Z}_p^r$ when $T$ is prime-to-$p$ torsion. -/
def tensorBorelCoprimeTorsionEquiv (p r : ℕ) [Fact p.Prime] {T : Type u} [AddCommGroup T]
    (hcop : ∀ t : T, ∃ n : ℕ, p.Coprime n ∧ n • t = 0) :
    TensorProduct ℤ ℤ_[p] ((Fin r → ℤ) × T) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
  let fstMap : TensorProduct ℤ ℤ_[p] ((Fin r → ℤ) × T) →ₗ[ℤ_[p]]
      TensorProduct ℤ ℤ_[p] (Fin r → ℤ) :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
      (AddMonoidHom.fst (Fin r → ℤ) T).toIntLinearMap
  let inlMap : TensorProduct ℤ ℤ_[p] (Fin r → ℤ) →ₗ[ℤ_[p]]
      TensorProduct ℤ ℤ_[p] ((Fin r → ℤ) × T) :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
      (AddMonoidHom.inl (Fin r → ℤ) T).toIntLinearMap
  let eProj : TensorProduct ℤ ℤ_[p] ((Fin r → ℤ) × T) ≃ₗ[ℤ_[p]]
      TensorProduct ℤ ℤ_[p] (Fin r → ℤ) :=
    LinearEquiv.ofLinearMap fstMap inlMap
      (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl)
      (TensorProduct.AlgebraTensorModule.ext fun z vt => by
        rcases vt with ⟨v, t⟩
        obtain ⟨n, hncop, hnt⟩ := hcop t
        have hsplit : ((v, t) : (Fin r → ℤ) × T) = (v, 0) + (0, t) := by simp
        have hnt0 : n • ((0 : Fin r → ℤ), t) = 0 := Prod.ext (nsmul_zero n) hnt
        have hzt0 : z ⊗ₜ[ℤ] ((0 : Fin r → ℤ), t) = 0 :=
          tmul_eq_zero_of_coprime_nsmul_eq_zero hncop hnt0 z
        change z ⊗ₜ[ℤ] (v, 0) = z ⊗ₜ[ℤ] (v, t)
        conv_rhs => rw [hsplit, TensorProduct.tmul_add, hzt0, add_zero])
  eProj.trans (tensorFreeLatticeEquiv p r)

/-- Mod-$p^m$ coordinate `SouleChernTower.ChernLevelTower` induced by $c : K \to+ M$ and
$e_M : M \simeq_{\mathbb{Z}_p} \mathbb{Z}_p^d$. -/
def chernLevelTowerOfEtaleHom {p d : ℕ} [Fact p.Prime] {K : Type u} [AddCommGroup K]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M] (c : K →+ M)
    (eM : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p])) : SouleChernTower.ChernLevelTower K p d :=
  SouleChernTower.towerOfPadicHom p d (eM.toAddMonoidHom.comp c)

/-- Every torsion element in $T$ lies in $\ker(c)$ when $M \simeq_{\mathbb{Z}_p} \mathbb{Z}_p^d$. -/
theorem etaleHom_torsion_eq_zero {p r d : ℕ} [Fact p.Prime] {T : Type u} [AddCommGroup T]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M]
    (htor : ∀ t : T, ∃ n : ℕ, 0 < n ∧ n • t = 0)
    (c : ((Fin r → ℤ) × T) →+ M) (eM : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p])) (t : T) :
    c (0, t) = 0 := by
  obtain ⟨n, hn, hnt⟩ := htor t
  apply eM.injective
  rw [map_zero]
  funext j
  have hmul : (n : ℤ_[p]) * (eM (c (0, t)) j) = 0 := by
    have hns : n • (eM (c (0, t))) = 0 := by
      rw [← map_nsmul, ← map_nsmul, Prod.smul_mk, smul_zero, hnt, Prod.mk_zero_zero,
        map_zero, map_zero]
    have hj := congrFun hns j
    rwa [Pi.smul_apply, nsmul_eq_mul] at hj
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))

private lemma completedLinearMap_eq_completedEtaleMap {p r d : ℕ} [Fact p.Prime]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M] (c₀ : (Fin r → ℤ) →+ M)
    (eM : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    (chernLevelTowerOfEtaleHom c₀ eM).completedLinearMap =
      eM.toLinearMap.comp
        ((completedEtaleMapOfHom (p := p) c₀).comp
          (tensorFreeLatticeEquiv p r).symm.toLinearMap) := by
  refine LinearMap.ext fun w => ?_
  have hw : w = ∑ a : Fin r, w a • Pi.single (M := fun _ => ℤ_[p]) a 1 := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smul, LinearMap.map_smul]
  congr 1
  let eInt : Fin r → ℤ := Pi.single (M := fun _ => ℤ) a 1
  have h1 : Pi.single (M := fun _ => ℤ_[p]) a 1 = fun b : Fin r => (eInt b : ℤ_[p]) := by
    funext b
    by_cases hba : b = a
    · subst hba
      simp [eInt]
    · simp [eInt, Pi.single_eq_of_ne hba]
  have hsymm : (tensorFreeLatticeEquiv p r).symm (Pi.single (M := fun _ => ℤ_[p]) a 1) =
      (1 : ℤ_[p]) ⊗ₜ[ℤ] eInt := by
    apply (tensorFreeLatticeEquiv p r).injective
    rw [LinearEquiv.apply_symm_apply]
    funext b
    change Pi.single (M := fun _ => ℤ_[p]) a 1 b = 1 * (eInt b : ℤ_[p])
    rw [one_mul]
    exact congrFun h1 b
  change (chernLevelTowerOfEtaleHom c₀ eM).completedLinearMap (Pi.single a 1) =
    eM (completedEtaleMapOfHom (p := p) c₀ ((tensorFreeLatticeEquiv p r).symm (Pi.single a 1)))
  rw [hsymm, completedEtaleMapOfHom_one_tmul, h1,
    SouleChernTower.ChernLevelTower.completedLinearMap_intVec]
  have hrec : (chernLevelTowerOfEtaleHom c₀ eM).completedChernMap =
      eM.toAddMonoidHom.comp c₀ :=
    (SouleChernTower.chernTowerEquivPadicHom (Fin r → ℤ) p d).apply_symm_apply _
  exact congrFun (congrArg DFunLike.coe hrec) eInt

/-- **Dwyer–Friedlander–Soulé $p$-Adic Nakayama Surjectivity Lifting Theorem**. -/
theorem dwyerFriedlanderSoule_surjectivity_lifting {p r d : ℕ} [Fact p.Prime]
    {T : Type u} [AddCommGroup T] {M : Type v} [AddCommGroup M] [Module ℤ_[p] M]
    (htor : ∀ t : T, ∃ n : ℕ, 0 < n ∧ n • t = 0)
    (c : ((Fin r → ℤ) × T) →+ M) (eM : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    let c₀ := c.comp (AddMonoidHom.inl (Fin r → ℤ) T)
    let Φ₀ := (chernLevelTowerOfEtaleHom c₀ eM).completedLinearMap
    (Function.Surjective (completedEtaleMapOfHom (p := p) c) ↔
        Function.Surjective (SouleChernTower.modPLinearMap Φ₀)) ∧
      (Function.Surjective (completedEtaleMapOfHom (p := p) c) ↔
        ∀ m : ℕ, Function.Surjective (SouleChernTower.modPowLinearMap m Φ₀)) ∧
      (Function.Surjective (SouleChernTower.modPLinearMap Φ₀) →
        d ≤ r ∧ ∃ σ : M →ₗ[ℤ_[p]] TensorProduct ℤ ℤ_[p] ((Fin r → ℤ) × T),
          (completedEtaleMapOfHom (p := p) c).comp σ = LinearMap.id) := by
  intro c₀ Φ₀
  have hΦ : Φ₀ = eM.toLinearMap.comp
      ((completedEtaleMapOfHom (p := p) c₀).comp
        (tensorFreeLatticeEquiv p r).symm.toLinearMap) :=
    completedLinearMap_eq_completedEtaleMap c₀ eM
  let fstT := TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
    (AddMonoidHom.fst (Fin r → ℤ) T).toIntLinearMap
  let inlT := TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
    (AddMonoidHom.inl (Fin r → ℤ) T).toIntLinearMap
  have hfst_inl : ∀ u, fstT (inlT u) = u := fun u =>
    LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl :
      fstT.comp inlT = LinearMap.id) u
  have hc_fst : completedEtaleMapOfHom (p := p) c =
      (completedEtaleMapOfHom (p := p) c₀).comp fstT := by
    symm
    refine completedEtaleMapOfHom_unique (p := p) c fun ⟨v, t⟩ => ?_
    have hsplit : ((v, t) : (Fin r → ℤ) × T) = (v, 0) + (0, t) := by simp
    change completedEtaleMapOfHom (p := p) c₀ ((1 : ℤ_[p]) ⊗ₜ[ℤ] v) = c (v, t)
    rw [completedEtaleMapOfHom_one_tmul, hsplit, map_add, etaleHom_torsion_eq_zero htor c eM t,
      add_zero]
    rfl
  have hsurj_eq : Function.Surjective (completedEtaleMapOfHom (p := p) c) ↔
      Function.Surjective Φ₀ := by
    constructor
    · intro hsurj w
      obtain ⟨u, hu⟩ := hsurj (eM.symm w)
      refine ⟨tensorFreeLatticeEquiv p r (fstT u), ?_⟩
      rw [hΦ, LinearMap.comp_apply, LinearMap.comp_apply]
      change eM (completedEtaleMapOfHom (p := p) c₀
        ((tensorFreeLatticeEquiv p r).symm (tensorFreeLatticeEquiv p r (fstT u)))) = w
      rw [LinearEquiv.symm_apply_apply]
      have hu' : completedEtaleMapOfHom (p := p) c₀ (fstT u) = eM.symm w := by
        rw [← LinearMap.comp_apply, ← hc_fst, hu]
      rw [hu', LinearEquiv.apply_symm_apply]
    · intro hsurj m
      obtain ⟨w, hw⟩ := hsurj (eM m)
      refine ⟨inlT ((tensorFreeLatticeEquiv p r).symm w), ?_⟩
      rw [hc_fst, LinearMap.comp_apply, hfst_inl]
      apply eM.injective
      rw [← hw, hΦ]
      rfl
  refine ⟨hsurj_eq.trans (SouleChernTower.surjective_iff_surjective_modPLinearMap Φ₀),
    hsurj_eq.trans (SouleChernTower.surjective_iff_forall_surjective_modPowLinearMap Φ₀),
    fun hmod => ⟨SouleChernTower.rank_le_of_surjective_modPLinearMap hmod, ?_⟩⟩
  refine ⟨inlT.comp ((tensorFreeLatticeEquiv p r).symm.toLinearMap.comp
      ((SouleChernTower.nakayamaSectionMap Φ₀ hmod).comp eM.toLinearMap)),
    LinearMap.ext fun y => ?_⟩
  change completedEtaleMapOfHom (p := p) c (inlT ((tensorFreeLatticeEquiv p r).symm
    (SouleChernTower.nakayamaSectionMap Φ₀ hmod (eM y)))) = y
  rw [hc_fst, LinearMap.comp_apply, hfst_inl]
  apply eM.injective
  let s := SouleChernTower.nakayamaSectionMap Φ₀ hmod (eM y)
  have hsec : Φ₀ s = eM y := SouleChernTower.nakayamaSectionMap_apply Φ₀ hmod (eM y)
  have happ : eM (completedEtaleMapOfHom (p := p) c₀ ((tensorFreeLatticeEquiv p r).symm s)) =
      Φ₀ s := by
    rw [hΦ]
    rfl
  exact happ.trans hsec

/-- Equal-rank `ℤ_[p]`-linear isomorphism $\mathbb{Z}_p \otimes_{\mathbb{Z}} \mathbb{Z}^d \simeq M$
induced by mod-$p$ surjectivity. -/
def borelFreeEtaleLinearEquiv {p d : ℕ} [Fact p.Prime]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M]
    (c₀ : (Fin d → ℤ) →+ M) (eM : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hmod : Function.Surjective
      (SouleChernTower.modPLinearMap (chernLevelTowerOfEtaleHom c₀ eM).completedLinearMap)) :
    TensorProduct ℤ ℤ_[p] (Fin d → ℤ) ≃ₗ[ℤ_[p]] M :=
  let eNak := SouleChernTower.nakayamaLinearEquiv
    (chernLevelTowerOfEtaleHom c₀ eM).completedLinearMap hmod
  let eComp := ((tensorFreeLatticeEquiv p d).trans eNak).trans eM.symm
  LinearEquiv.ofLinearMap (completedEtaleMapOfHom (p := p) c₀) eComp.symm.toLinearMap
    (LinearMap.ext fun y => eM.injective (by
      have hΦ := completedLinearMap_eq_completedEtaleMap c₀ eM
      change (eM.toLinearMap.comp ((completedEtaleMapOfHom (p := p) c₀).comp
          (tensorFreeLatticeEquiv p d).symm.toLinearMap)) (eNak.symm (eM y)) = eM y
      rw [← hΦ]
      exact eNak.apply_symm_apply (eM y)))
    (LinearMap.ext fun u => eComp.injective (by
      change eComp (eComp.symm (completedEtaleMapOfHom (p := p) c₀ u)) = eComp u
      rw [eComp.apply_symm_apply]
      dsimp only [eComp, LinearEquiv.trans_apply]
      have hΦ := completedLinearMap_eq_completedEtaleMap c₀ eM
      apply eM.injective
      rw [eM.apply_symm_apply]
      change eM (completedEtaleMapOfHom (p := p) c₀ u) =
        (chernLevelTowerOfEtaleHom c₀ eM).completedLinearMap (tensorFreeLatticeEquiv p d u)
      rw [hΦ]
      change eM (completedEtaleMapOfHom (p := p) c₀ u) =
        eM (completedEtaleMapOfHom (p := p) c₀
          ((tensorFreeLatticeEquiv p d).symm (tensorFreeLatticeEquiv p d u)))
      rw [LinearEquiv.symm_apply_apply]))

/-- Full completed `ℤ_[p]`-linear isomorphism $\mathbb{Z}_p \otimes_{\mathbb{Z}} (\mathbb{Z}^d
\oplus T) \simeq M$ when $T$ is prime-to-$p$ torsion and mod-$p$ detection is surjective. -/
def borelCompletedEtaleLinearEquiv {p d : ℕ} [Fact p.Prime] {T : Type u} [AddCommGroup T]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M]
    (hcop : ∀ t : T, ∃ n : ℕ, p.Coprime n ∧ n • t = 0)
    (c : ((Fin d → ℤ) × T) →+ M)
    (eM : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hmod : Function.Surjective (SouleChernTower.modPLinearMap
      (chernLevelTowerOfEtaleHom
        (c.comp (AddMonoidHom.inl (Fin d → ℤ) T)) eM).completedLinearMap)) :
    TensorProduct ℤ ℤ_[p] ((Fin d → ℤ) × T) ≃ₗ[ℤ_[p]] M :=
  let htor : ∀ t : T, ∃ n : ℕ, 0 < n ∧ n • t = 0 := fun t => by
    obtain ⟨n, hnc, hnt⟩ := hcop t
    refine ⟨n, Nat.pos_of_ne_zero fun h0 => ?_, hnt⟩
    rw [h0, Nat.coprime_zero_right] at hnc
    exact (Fact.out : p.Prime).ne_one hnc
  let eRed := (tensorBorelCoprimeTorsionEquiv p d hcop).trans (tensorFreeLatticeEquiv p d).symm
  let eOut := eRed.trans (borelFreeEtaleLinearEquiv (c.comp (AddMonoidHom.inl _ _)) eM hmod)
  have heq : completedEtaleMapOfHom (p := p) c = eOut.toLinearMap := by
    symm
    refine completedEtaleMapOfHom_unique (p := p) c fun ⟨v, t⟩ => ?_
    have hsplit : ((v, t) : (Fin d → ℤ) × T) = (v, 0) + (0, t) := by simp
    have hev : eRed ((1 : ℤ_[p]) ⊗ₜ[ℤ] (v, t)) = (1 : ℤ_[p]) ⊗ₜ[ℤ] v := by
      apply (tensorFreeLatticeEquiv p d).injective
      dsimp only [eRed, tensorBorelCoprimeTorsionEquiv, LinearEquiv.trans_apply]
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change completedEtaleMapOfHom (p := p) (c.comp (AddMonoidHom.inl (Fin d → ℤ) T))
        (eRed ((1 : ℤ_[p]) ⊗ₜ[ℤ] (v, t))) = c (v, t)
    rw [hev, completedEtaleMapOfHom_one_tmul, hsplit, map_add,
      etaleHom_torsion_eq_zero htor c eM t, add_zero]
    rfl
  LinearEquiv.ofLinearMap (completedEtaleMapOfHom (p := p) c) eOut.symm.toLinearMap
    (LinearMap.ext fun y => by
      rw [heq]
      exact eOut.apply_symm_apply y)
    (LinearMap.ext fun u => by
      rw [heq]
      exact eOut.symm_apply_apply u)

/-- **Borel Equal-Rank Isomorphism and Torsion-Kernel Theorem**. -/
theorem borel_equalRank_isomorphism_and_torsion_kernel {p d : ℕ} [Fact p.Prime]
    {T : Type u} [AddCommGroup T] {M : Type v} [AddCommGroup M] [Module ℤ_[p] M]
    (htor : ∀ t : T, ∃ n : ℕ, 0 < n ∧ n • t = 0)
    (c : ((Fin d → ℤ) × T) →+ M)
    (eM : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hmod : Function.Surjective (SouleChernTower.modPLinearMap
      (chernLevelTowerOfEtaleHom
        (c.comp (AddMonoidHom.inl (Fin d → ℤ) T)) eM).completedLinearMap)) :
    Function.Bijective (completedEtaleMapOfHom (p := p) (c.comp (AddMonoidHom.inl (Fin d → ℤ) T))) ∧
      (∀ (v : Fin d → ℤ) (t : T), (v, t) ∈ c.ker ↔ v = 0) ∧
      (∀ x : (Fin d → ℤ) × T, x ∈ c.ker ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0) := by
  let c₀ := c.comp (AddMonoidHom.inl (Fin d → ℤ) T)
  have hbij : Function.Bijective (completedEtaleMapOfHom (p := p) c₀) :=
    (borelFreeEtaleLinearEquiv c₀ eM hmod).bijective
  have hker_v : ∀ (v : Fin d → ℤ) (t : T), (v, t) ∈ c.ker ↔ v = 0 := by
    intro v t
    rw [AddMonoidHom.mem_ker]
    have hsplit : c (v, t) = c₀ v := by
      have hvt : ((v, t) : (Fin d → ℤ) × T) = (v, 0) + (0, t) := by simp
      rw [hvt, map_add, etaleHom_torsion_eq_zero htor c eM t, add_zero]
      rfl
    rw [hsplit]
    constructor
    · intro hc0
      have hinj_nak := (SouleChernTower.nakayamaLinearEquiv
        (chernLevelTowerOfEtaleHom c₀ eM).completedLinearMap hmod).injective
      have hpadic0 : (chernLevelTowerOfEtaleHom c₀ eM).completedLinearMap
          (fun a => (v a : ℤ_[p])) = 0 := by
        rw [SouleChernTower.ChernLevelTower.completedLinearMap_intVec]
        have hrec : (chernLevelTowerOfEtaleHom c₀ eM).completedChernMap =
            eM.toAddMonoidHom.comp c₀ :=
          (SouleChernTower.chernTowerEquivPadicHom (Fin d → ℤ) p d).apply_symm_apply _
        rw [hrec, AddMonoidHom.comp_apply, hc0, map_zero]
      have hv_cast : (fun a : Fin d => (v a : ℤ_[p])) = 0 :=
        hinj_nak (hpadic0.trans (map_zero _).symm)
      exact funext fun a => Int.cast_eq_zero.mp (congrFun hv_cast a)
    · rintro rfl
      exact map_zero c₀
  refine ⟨hbij, hker_v, fun ⟨v, t⟩ => ?_⟩
  rw [hker_v v t]
  refine ⟨?_, fun ⟨n, hn, hnvt⟩ => funext fun a => ?_⟩
  · rintro rfl
    obtain ⟨n, hn, hnt⟩ := htor t
    exact ⟨n, hn, Prod.ext (nsmul_zero n) hnt⟩
  · have hna : n • v a = 0 := congrFun (congrArg Prod.fst hnvt) a
    rw [nsmul_eq_mul] at hna
    exact (mul_eq_zero.mp hna).resolve_left (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))

/-- Homogeneity of `elemChernPoly` under Adams root scaling $x_j \mapsto k \cdot x_j$. -/
theorem elemChernPoly_adamsScale {A : Type u} [CommRing A] (N i : ℕ) (k : A) (x : Fin N → A) :
    UniversalLinearChern.elemChernPoly N i (fun j => k * x j) =
      k ^ i * UniversalLinearChern.elemChernPoly N i x := by
  rw [UniversalLinearChern.elemChernPoly_eq_sum_powersetCard,
    UniversalLinearChern.elemChernPoly_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]

/-- Homogeneity of `newtonPowerSum` under Adams root scaling $x_j \mapsto k \cdot x_j$. -/
theorem newtonPowerSum_adamsScale {A : Type u} [CommRing A] (N i : ℕ) (k : A) (x : Fin N → A) :
    UniversalLinearChern.newtonPowerSum N i (fun j => k * x j) =
      k ^ i * UniversalLinearChern.newtonPowerSum N i x := by
  rw [UniversalLinearChern.newtonPowerSum_eq_sum_pow,
    UniversalLinearChern.newtonPowerSum_eq_sum_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_pow k (x j) i

/-- **Adams $\psi^k$-Eigenspace Annihilation on `ℤ_[p]`-Modules**. -/
theorem etaleChern_adams_annihilation {p i k w : ℕ} [Fact p.Prime] {K : Type u} [AddCommGroup K]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M] (psi : K →+ K) (f : K →+ M)
    (hpsi : ∀ x : K, f (psi x) = ((k : ℤ_[p]) ^ i) • f x)
    {x : K} (hx : x ∈ SouleChernTower.adamsWeightSubgroup psi k w) :
    (IsUnit ((k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w) → f x = 0) ∧
      (2 ≤ k → w ≠ i → (∀ {n : ℕ}, 0 < n → ∀ {m : M}, n • m = 0 → m = 0) → f x = 0) := by
  have hx' : psi x = (k ^ w) • x := hx
  have hann : (((k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w) : ℤ_[p]) • f x = 0 := by
    rw [sub_smul, ← hpsi x, hx', map_nsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, sub_self]
  refine ⟨fun ⟨u, hu⟩ => ?_, fun hk hwi htf => ?_⟩
  · rw [← hu] at hann
    calc
      f x = ((u⁻¹ * u : ℤ_[p]ˣ) : ℤ_[p]) • f x := by rw [inv_mul_cancel, Units.val_one, one_smul]
      _ = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((u : ℤ_[p]) • f x) := by rw [Units.val_mul, mul_smul]
      _ = 0 := by rw [hann, smul_zero]
  · have hk1 : 1 < k := by omega
    rcases lt_or_gt_of_ne hwi with hlt | hgt
    · have hlt_pow := Nat.pow_lt_pow_right hk1 hlt
      refine htf (Nat.sub_pos_of_lt hlt_pow) ?_
      rwa [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_sub (le_of_lt hlt_pow),
        Nat.cast_pow, Nat.cast_pow]
    · have hgt_pow := Nat.pow_lt_pow_right hk1 hgt
      refine htf (Nat.sub_pos_of_lt hgt_pow) ?_
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_sub (le_of_lt hgt_pow),
        Nat.cast_pow, Nat.cast_pow]
      have hneg := neg_eq_zero.mpr hann
      rwa [← neg_smul, neg_sub] at hneg

/-- Integral $p$-adic étale Chern character of weight $i$ valued in
`InverseLimitElement (etaleChernTargetTower χ i)`. -/
structure EtaleChernCharacter (K : Type u) [AddCommGroup K] {G : Type v} [Group G]
    {p : ℕ} [Fact p.Prime] (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (i : ℕ) where
  /-- Assembled $p$-adic étale Chern class homomorphism $c_{i, 1}$. -/
  chernHom : K →+ ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i)
  /-- Integral $p$-adic étale Chern character homomorphism $\mathrm{ch}_{i, 1}$. -/
  charHom : K →+ ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i)
  /-- Soulé's signed factorial normalization
  $(-1)^{i-1}(i-1)! \cdot \mathrm{ch}_{i, 1} = c_{i, 1}$. -/
  factorial_eq : ∀ x : K,
    (SouleChernTower.souleFactorialFactor i : ℤ_[p]) • charHom x = chernHom x

/-- Canonical construction of an `EtaleChernCharacter` for small weights $i \le p$. -/
def etaleChernCharacterOfLePrime {K : Type u} [AddCommGroup K] {G : Type v} [Group G]
    {p i : ℕ} [Fact p.Prime] {χ : ModPrimeTate.CyclotomicTowerCharacter G p}
    (c : K →+ ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i))
    (hle : i ≤ p) : EtaleChernCharacter K χ i :=
  let u : ℤ_[p]ˣ := (SouleChernTower.isUnit_souleFactorialFactor_padicInt_of_le (p := p) hle).unit
  { chernHom := c
    charHom :=
      { toFun := fun x => ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • c x
        map_zero' := by rw [map_zero, smul_zero]
        map_add' := fun x y => by rw [map_add, smul_add] }
    factorial_eq := fun x => by
      have hu : ((u : ℤ_[p]ˣ) : ℤ_[p]) = (SouleChernTower.souleFactorialFactor i : ℤ_[p]) :=
        IsUnit.unit_spec _
      change (SouleChernTower.souleFactorialFactor i : ℤ_[p]) •
        (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • c x) = c x
      rw [← hu, ← mul_smul, Units.mul_inv, one_smul] }

namespace EtaleChernCharacter

private lemma factorial_nsmul_eq_zero_of_soule_smul {p i : ℕ} [Fact p.Prime]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M] {z : M}
    (hz : (SouleChernTower.souleFactorialFactor i : ℤ_[p]) • z = 0) :
    (i - 1).factorial • z = 0 := by
  have hsign : ((-1 : ℤ) ^ (i - 1) : ℤ_[p]) *
      (SouleChernTower.souleFactorialFactor i : ℤ_[p]) = ((i - 1).factorial : ℤ_[p]) := by
    have hs : SouleChernTower.souleFactorialFactor i =
        (-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ) := rfl
    rw [hs]
    push_cast
    have hsq : (-1 : ℤ_[p]) ^ (i - 1) * (-1 : ℤ_[p]) ^ (i - 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ℤ_[p]) ^ (i - 1) * ((-1 : ℤ_[p]) ^ (i - 1) * ((i - 1).factorial : ℤ_[p])) =
          ((-1 : ℤ_[p]) ^ (i - 1) * (-1 : ℤ_[p]) ^ (i - 1)) * ((i - 1).factorial : ℤ_[p]) := by
        ring
      _ = ((i - 1).factorial : ℤ_[p]) := by rw [hsq, one_mul]
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← hsign, mul_smul, hz, smul_zero]

/-- Bridge from `EtaleChernCharacter` to `SouleChernTower.IntegralChernCharacter`. -/
def toIntegralChernCharacter {K : Type u} [AddCommGroup K] {G : Type v} [Group G]
    {p i d : ℕ} [Fact p.Prime] {χ : ModPrimeTate.CyclotomicTowerCharacter G p}
    (E : EtaleChernCharacter K χ i)
    (eM : ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i) ≃ₗ[ℤ_[p]]
      (Fin d → ℤ_[p])) : SouleChernTower.IntegralChernCharacter K p i d where
  chernTower := chernLevelTowerOfEtaleHom E.chernHom eM
  chernCharMap := eM.toAddMonoidHom.comp E.charHom
  factorial_rel x j := by
    have htower : (chernLevelTowerOfEtaleHom E.chernHom eM).completedChernMap =
        eM.toAddMonoidHom.comp E.chernHom :=
      (SouleChernTower.chernTowerEquivPadicHom K p d).apply_symm_apply _
    rw [htower, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change (SouleChernTower.souleFactorialFactor i : ℤ_[p]) * eM (E.charHom x) j =
      eM (E.chernHom x) j
    rw [← E.factorial_eq x, eM.map_smul, Pi.smul_apply, smul_eq_mul]

/-- Uniqueness of `charHom` on $\mathbb{Z}$-torsion-free limit targets. -/
theorem charHom_unique_of_torsionFree {K : Type u} [AddCommGroup K] {G : Type v} [Group G]
    {p i : ℕ} [Fact p.Prime] {χ : ModPrimeTate.CyclotomicTowerCharacter G p}
    (htf : ∀ {n : ℕ}, 0 < n →
      ∀ {z : ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i)},
        n • z = 0 → z = 0)
    (E₁ E₂ : EtaleChernCharacter K χ i) (hEq : E₁.chernHom = E₂.chernHom) :
    E₁.charHom = E₂.charHom := by
  ext x
  have hdiff : (SouleChernTower.souleFactorialFactor i : ℤ_[p]) •
      (E₁.charHom x - E₂.charHom x) = 0 := by
    rw [smul_sub, E₁.factorial_eq x, E₂.factorial_eq x, hEq, sub_self]
  exact sub_eq_zero.mp (htf (Nat.factorial_pos (i - 1))
    (factorial_nsmul_eq_zero_of_soule_smul hdiff))

/-- Equality of kernels $\ker(\mathrm{ch}_{i, 1}) = \ker(c_{i, 1})$ on torsion-free targets. -/
theorem ker_charHom_eq_of_torsionFree {K : Type u} [AddCommGroup K] {G : Type v} [Group G]
    {p i : ℕ} [Fact p.Prime] {χ : ModPrimeTate.CyclotomicTowerCharacter G p}
    (htf : ∀ {n : ℕ}, 0 < n →
      ∀ {z : ProjectiveTateLimit.InverseLimitElement (etaleChernTargetTower χ i)},
        n • z = 0 → z = 0)
    (E : EtaleChernCharacter K χ i) : E.charHom.ker = E.chernHom.ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  refine ⟨fun hx => by rw [← E.factorial_eq x, hx, smul_zero], fun hx => ?_⟩
  exact htf (Nat.factorial_pos (i - 1)) (factorial_nsmul_eq_zero_of_soule_smul (by
    rw [E.factorial_eq x, hx]))

end EtaleChernCharacter

/-- **Factorial Cokernel Bound and Small-Weight Integral Surjectivity**. -/
theorem etaleChernCharacter_smallWeight_and_cokernel_bound {p r d i : ℕ} [Fact p.Prime]
    {M : Type v} [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : (Fin r → ℤ) →+ M)
    (eM : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective
      (SouleChernTower.modPLinearMap (chernLevelTowerOfEtaleHom ch₀ eM).completedLinearMap)) :
    let Φ_c : TensorProduct ℤ ℤ_[p] (Fin r → ℤ) →ₗ[ℤ_[p]] M :=
      (SouleChernTower.souleFactorialFactor i : ℤ_[p]) • completedEtaleMapOfHom (p := p) ch₀
    (∀ q : M ⧸ LinearMap.range Φ_c, (i - 1).factorial • q = 0) ∧
      (i ≤ p → Function.Surjective Φ_c) := by
  intro Φ_c
  let Ψ_ch := (chernLevelTowerOfEtaleHom ch₀ eM).completedLinearMap
  have hΨ : Ψ_ch = eM.toLinearMap.comp
      ((completedEtaleMapOfHom (p := p) ch₀).comp
        (tensorFreeLatticeEquiv p r).symm.toLinearMap) :=
    completedLinearMap_eq_completedEtaleMap ch₀ eM
  have hcok := SouleChernTower.cokernel_annihilated_by_factorial (i := i) Ψ_ch hsurj
  constructor
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    have hq' := hcok.1 (Submodule.Quotient.mk (eM y))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hq'
    obtain ⟨w, hw⟩ := hq'
    refine ⟨(tensorFreeLatticeEquiv p r).symm w, eM.injective ?_⟩
    rw [map_nsmul eM, ← hw]
    change eM ((SouleChernTower.souleFactorialFactor i : ℤ_[p]) •
        completedEtaleMapOfHom (p := p) ch₀ ((tensorFreeLatticeEquiv p r).symm w)) =
      ((SouleChernTower.souleFactorialFactor i : ℤ_[p]) • Ψ_ch) w
    rw [eM.map_smul, LinearMap.smul_apply, hΨ]
    rfl
  · intro hle y
    obtain ⟨w, hw⟩ := hcok.2 hle (eM y)
    refine ⟨(tensorFreeLatticeEquiv p r).symm w, eM.injective ?_⟩
    rw [← hw]
    change eM ((SouleChernTower.souleFactorialFactor i : ℤ_[p]) •
        completedEtaleMapOfHom (p := p) ch₀ ((tensorFreeLatticeEquiv p r).symm w)) =
      ((SouleChernTower.souleFactorialFactor i : ℤ_[p]) • Ψ_ch) w
    rw [eM.map_smul, LinearMap.smul_apply, hΨ]
    rfl

end SurjectivityBorelAndAdams

/-! ### Section 4: Concrete Ground Producers and Cohomological Sharpness -/

section ConcreteProducersAndSharpness

/-- Trivial-twist additive $1$-cocycle $n \mapsto n \bmod p^m$ in arbitrary weight $i$. -/
def intTrivialWeightCocycle (p m i : ℕ) :
    ModPrimeTate.TwistedOneCocycle
      (ModPrimeTate.CyclotomicTowerCharacter.trivial (Multiplicative ℤ) p) m i where
  toFun g := ((Multiplicative.toAdd g : ℤ) : ZMod (p ^ m))
  map_mul' g h := by rw [toAdd_mul, Int.cast_add, ModPrimeTate.tateAct_trivial_char]

/-- Canonical additive homomorphism $\mathbb{Z} \to H^1_{\mathrm{lim}}(\mathbb{Z}, \mathbf{1}_p(i))$
sending $z$ to $z$ times the additive $1$-cocycle at every mod-$p^m$ level. -/
def intAdditiveEtaleLimitHom (p i : ℕ) :
    ℤ →+ ProjectiveTateLimit.InverseLimitElement
      (etaleChernTargetTower
        (ModPrimeTate.CyclotomicTowerCharacter.trivial (Multiplicative ℤ) p) i) :=
  ProjectiveTateLimit.liftToInverseLimit _
    (fun m =>
      { toFun := fun z => z • (intTrivialWeightCocycle p m i).cohomologyClass
        map_zero' := zero_zsmul _
        map_add' := fun a b => add_zsmul _ a b })
    (fun {m m'} hle => AddMonoidHom.ext fun z => by
      change ModPrimeTate.reduceH1 _ i hle
          (z • (intTrivialWeightCocycle p m' i).cohomologyClass) =
        z • (intTrivialWeightCocycle p m i).cohomologyClass
      rw [map_zsmul]
      congr 1
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      refine congrArg _ (Subtype.ext (funext fun g => ?_))
      change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))
          (((Multiplicative.toAdd g : ℤ) : ZMod (p ^ m'))) =
        ((Multiplicative.toAdd g : ℤ) : ZMod (p ^ m))
      rw [map_intCast])

/-- Dihedral weight-$3$ translation $p$-adic $1$-cocycle on $D_\infty$. -/
def dihedralWeightThreePadicCocycle (p : ℕ) [Fact p.Prime] :
    ProjectiveTateLimit.PadicTwistedCocycle (ProjectiveTateLimit.dihedralSignChar p) 3 where
  toFun g := (ProjectiveTateLimit.dihedralTateCocycle p).toFun g
  map_mul_twisted g h := by
    have hbase := (ProjectiveTateLimit.dihedralTateCocycle p).map_mul_twisted g h
    have hpow : ((ProjectiveTateLimit.dihedralSignChar p g : ℤ_[p]) ^ 3) =
        ((ProjectiveTateLimit.dihedralSignChar p g : ℤ_[p]) ^ 1) := by
      rcases g with _ | _
      · change ((1 : ℤ_[p]) ^ 3) = ((1 : ℤ_[p]) ^ 1)
        ring
      · change ((-1 : ℤ_[p]) ^ 3) = ((-1 : ℤ_[p]) ^ 1)
        ring
    change (ProjectiveTateLimit.dihedralTateCocycle p).toFun (g * h) =
      (ProjectiveTateLimit.dihedralTateCocycle p).toFun g +
        ((ProjectiveTateLimit.dihedralSignChar p g : ℤ_[p]) ^ 3) *
          (ProjectiveTateLimit.dihedralTateCocycle p).toFun h
    rw [hpow]
    exact hbase

/-- First concrete `0`-axiom `EtaleChernCharacter` ground producer ($p = 3$, weight $i = 2$). -/
def intAdditiveEtaleChernCharThree :
    EtaleChernCharacter ℤ
      (ModPrimeTate.CyclotomicTowerCharacter.trivial (Multiplicative ℤ) 3) 2 :=
  etaleChernCharacterOfLePrime (intAdditiveEtaleLimitHom 3 2) (by decide)

/-- Second concrete `0`-axiom `EtaleChernCharacter` ground producer ($p = 5$, regular weight
$i = 3$, non-abelian dihedral group $D_\infty$). -/
def dihedralRegularEtaleChernCharFive :
    @EtaleChernCharacter ℤ _ _ _ 5 SouleChernTower.fact_prime_five
      (@cyclotomicTowerOfPadic _ _ 5 SouleChernTower.fact_prime_five
        (@ProjectiveTateLimit.dihedralSignChar 5 SouleChernTower.fact_prime_five)) 3 :=
  @etaleChernCharacterOfLePrime ℤ _ _ _ 5 3 SouleChernTower.fact_prime_five _
    ({ toFun := fun z =>
         z • (@padicEtaleComparison _ _ 5 SouleChernTower.fact_prime_five
           (@ProjectiveTateLimit.dihedralSignChar 5 SouleChernTower.fact_prime_five) 3
           (@ProjectiveTateLimit.mkPadicTateH1 _ _ 5 SouleChernTower.fact_prime_five _ 3
             (@dihedralWeightThreePadicCocycle 5 SouleChernTower.fact_prime_five)))
       map_zero' := zero_zsmul _
       map_add' := fun a b => add_zsmul _ a b }) (by decide)

/-- Non-vanishing of both concrete `EtaleChernCharacter` ground producers at $p = 3$ and $p = 5$. -/
theorem concrete_etaleChernCharacter_producers_nontrivial :
    let h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
    intAdditiveEtaleChernCharThree.chernHom 1 ≠ 0 ∧
      intAdditiveEtaleChernCharThree.charHom 1 ≠ 0 ∧
      (@EtaleChernCharacter.chernHom ℤ _ _ _ 5 h5 _ 3 dihedralRegularEtaleChernCharFive) 1 ≠ 0 ∧
      (@EtaleChernCharacter.charHom ℤ _ _ _ 5 h5 _ 3 dihedralRegularEtaleChernCharFive) 1 ≠ 0 := by
  have h1ne3 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  have h1ne5 : (1 : ZMod (5 ^ 1)) ≠ 0 := by decide
  have h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
  have hc3 : intAdditiveEtaleChernCharThree.chernHom 1 ≠ 0 := by
    intro h0
    have hm1 := congrArg (ProjectiveTateLimit.evalLevel _ 1) h0
    rw [map_zero, ProjectiveTateLimit.evalLevel_apply] at hm1
    change (1 : ℤ) • (intTrivialWeightCocycle 3 1 2).cohomologyClass = 0 at hm1
    rw [one_zsmul] at hm1
    change Submodule.Quotient.mk _ = 0 at hm1
    rw [Submodule.Quotient.mk_eq_zero, ModPrimeTate.mem_twistedCoboundaryInCocycle] at hm1
    rcases hm1 with ⟨a, ha⟩
    have hg1 := ha (Multiplicative.ofAdd 1)
    rw [ModPrimeTate.tateAct_trivial_char, sub_self] at hg1
    change ((1 : ℤ) : ZMod (3 ^ 1)) = 0 at hg1
    rw [Int.cast_one] at hg1
    exact h1ne3 hg1
  have hc5 : (@EtaleChernCharacter.chernHom ℤ _ _ _ 5 h5 _ 3
      dihedralRegularEtaleChernCharFive) 1 ≠ 0 := by
    intro h0
    have hm1 := congrArg (ProjectiveTateLimit.evalLevel _ 1) h0
    rw [map_zero, ProjectiveTateLimit.evalLevel_apply] at hm1
    change ((1 : ℤ) • (padicEtaleComparison (ProjectiveTateLimit.dihedralSignChar 5) 3
      (ProjectiveTateLimit.mkPadicTateH1 (ProjectiveTateLimit.dihedralSignChar 5) 3
        (dihedralWeightThreePadicCocycle 5)))).val 1 = 0 at hm1
    rw [one_zsmul] at hm1
    change Submodule.Quotient.mk _ = 0 at hm1
    rw [Submodule.Quotient.mk_eq_zero, ModPrimeTate.mem_twistedCoboundaryInCocycle] at hm1
    rcases hm1 with ⟨a, ha⟩
    have hr1 := ha (DihedralGroup.r 1)
    have hrhs : ModPrimeTate.tateAct
        (cyclotomicTowerOfPadic (ProjectiveTateLimit.dihedralSignChar 5)) 1 3
        (DihedralGroup.r 1) a - a = 0 := by
      change (PadicInt.toZModPow 1 (1 : ℤ_[5])) ^ 3 * a - a = 0
      rw [map_one, one_pow, one_mul, sub_self]
    change PadicInt.toZModPow 1 (1 : ℤ_[5]) = _ at hr1
    rw [map_one, hrhs] at hr1
    exact h1ne5 hr1
  exact ⟨hc3, fun h => hc3 (by
      have hr := intAdditiveEtaleChernCharThree.factorial_eq 1
      rw [h, smul_zero] at hr
      exact hr.symm),
    hc5, fun h => hc5 (by
      have hr := dihedralRegularEtaleChernCharFive.factorial_eq 1
      rw [h, smul_zero] at hr
      exact hr.symm)⟩

/-- **Sharpness Counterexample 1 ($p = 2$ Dyadic Sign/Torsion Obstruction)**. -/
theorem sharpness_dyadic_prime_two_h0_obstruction :
    (∀ (i : ℕ) (g : DihedralGroup 0),
        ¬ IsUnit ((((ModPrimeTate.dihedralSignCharacter 0 2).charModOne g : ZMod 2) ^ i) - 1)) ∧
      (∀ i : ℕ, ModPrimeTate.TateH0Submodule (ModPrimeTate.dihedralSignCharacter 0 2) 1 i ≠ ⊥) ∧
      (2 : ZMod (2 ^ 2)) ≠ 0 ∧
      (2 : ZMod (2 ^ 2)) ∈
        ModPrimeTate.TateH0Submodule (ModPrimeTate.dihedralSignCharacter 0 2) 2 3 := by
  have hu1 : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
  refine ⟨fun i g => ?_, fun i => ?_, by decide, ?_⟩
  · rw [hu1, one_pow, sub_self]
    exact not_isUnit_zero
  · have htop : ModPrimeTate.TateH0Submodule (ModPrimeTate.dihedralSignCharacter 0 2) 1 i = ⊤ := by
      ext x
      rw [ModPrimeTate.mem_tateH0Submodule]
      simp only [Submodule.mem_top, iff_true]
      intro g
      rcases g with _ | _
      · change ((1 : ZMod (2 ^ 1)) ^ i) * x = x
        rw [one_pow, one_mul]
      · change ((-1 : ZMod (2 ^ 1)) ^ i) * x = x
        rw [show (-1 : ZMod (2 ^ 1)) = 1 by decide, one_pow, one_mul]
    rw [htop]
    have : Nontrivial (ZMod (2 ^ 1)) := ⟨0, 1, by decide⟩
    exact top_ne_bot
  · rw [ModPrimeTate.mem_tateH0Submodule]
    intro g
    rcases g with _ | _
    · change ((1 : ZMod (2 ^ 2)) ^ 3) * (2 : ZMod (2 ^ 2)) = 2
      decide
    · change ((-1 : ZMod (2 ^ 2)) ^ 3) * (2 : ZMod (2 ^ 2)) = 2
      decide

/-- Compatible $5$-adic generator character tower $n \mapsto 2^n \bmod 5^m$ on
`Multiplicative ℤ`. -/
def twoPowerTowerCharacterFive : ModPrimeTate.CyclotomicTowerCharacter (Multiplicative ℤ) 5 :=
  @cyclotomicTowerOfPadic _ _ 5 SouleChernTower.fact_prime_five ProjectiveTateLimit.unitTwoCharFive

/-- **Sharpness Counterexample 2 (Critical Fermat Weights $i = p - 1$ at $p = 3$ and $p = 5$)**. -/
theorem sharpness_critical_fermat_weights_p3_i2_and_p5_i4 :
    ModPrimeTate.TateH0Submodule ModPrimeTate.twoPowerTowerCharacterThree 1 2 ≠ ⊥ ∧
      ¬ Function.Injective
        (ModPrimeTate.pushforwardH1 ModPrimeTate.twoPowerTowerCharacterThree 2 1 1) ∧
      (∀ {m : ℕ}, 1 ≤ m →
        ModPrimeTate.TateH0Submodule twoPowerTowerCharacterFive m 2 = ⊥ ∧
          ModPrimeTate.TateH0Submodule twoPowerTowerCharacterFive m 3 = ⊥) ∧
      ModPrimeTate.TateH0Submodule twoPowerTowerCharacterFive 1 4 ≠ ⊥ := by
  have hmul2 : (((2 : ZMod 5) ^ 2) - 1) * (2 : ZMod 5) = 1 := by decide
  have hmul3 : (((2 : ZMod 5) ^ 3) - 1) * (3 : ZMod 5) = 1 := by decide
  have h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
  have hp3 := ModPrimeTate.sharpness_twoPowerThree_bockstein_and_h1_noninjective
  have hval2 : (twoPowerTowerCharacterFive.charModOne (Multiplicative.ofAdd 1) : ZMod 5) = 2 := by
    have h1 := twoPowerTowerCharacterFive.castHom_prime_coe_charMod_pow (le_refl 1) 1
      (Multiplicative.ofAdd 1)
    have h1' : (twoPowerTowerCharacterFive.charModOne (Multiplicative.ofAdd 1) : ZMod 5) =
        ZMod.castHom (dvd_pow_self 5 (by omega : (1 : ℕ) ≠ 0)) (ZMod 5)
          (twoPowerTowerCharacterFive.charMod 1 (Multiplicative.ofAdd 1) : ZMod (5 ^ 1)) :=
      ((pow_one _).symm.trans h1.symm).trans (congrArg _ (pow_one _))
    rw [h1']
    change ZMod.castHom _ (ZMod 5) (PadicInt.toZModPow 1
      ((ProjectiveTateLimit.padicUnitTwo 5 (by decide) ^ (1 : ℤ) : ℤ_[5]ˣ) : ℤ_[5])) = 2
    rw [zpow_one, ← toZMod_eq_castHom_pow_one]
    change PadicInt.toZMod ((2 : ℕ) : ℤ_[5]) = 2
    rw [map_natCast]
    rfl
  have hu5_2 : IsUnit (((twoPowerTowerCharacterFive.charModOne (Multiplicative.ofAdd 1) :
      ZMod 5) ^ 2) - 1) := by
    rw [hval2]
    exact IsUnit.of_mul_eq_one (2 : ZMod 5) hmul2
  have hu5_3 : IsUnit (((twoPowerTowerCharacterFive.charModOne (Multiplicative.ofAdd 1) :
      ZMod 5) ^ 3) - 1) := by
    rw [hval2]
    exact IsUnit.of_mul_eq_one (3 : ZMod 5) hmul3
  exact ⟨hp3.1, hp3.2.2, fun hm =>
    ⟨ModPrimeTate.tateH0Submodule_eq_bot_of_regularTwist _ hm ⟨Multiplicative.ofAdd 1, hu5_2⟩,
     ModPrimeTate.tateH0Submodule_eq_bot_of_regularTwist _ hm ⟨Multiplicative.ofAdd 1, hu5_3⟩⟩,
    ModPrimeTate.tateH0Submodule_mod_prime_ne_bot twoPowerTowerCharacterFive⟩

/-- **Sharpness Counterexample 3 (Critical Factorial Weight $i = p + 1$ at $p = 3, i = 4$)**. -/
theorem sharpness_critical_factorial_weight_p3_i4 :
    let χ₀ := ModPrimeTate.CyclotomicTowerCharacter.trivial (Multiplicative ℤ) 3
    SouleChernTower.souleFactorialFactor 4 = -6 ∧
      (3 : ℤ_[3]) ∣ (SouleChernTower.souleFactorialFactor 4 : ℤ_[3]) ∧
      ¬ IsUnit (SouleChernTower.souleFactorialFactor 4 : ℤ_[3]) ∧
      ¬ Function.Surjective (fun z : ℤ_[3] =>
        (SouleChernTower.souleFactorialFactor 4 : ℤ_[3]) * z) ∧
      (∀ q : ℤ_[3] ⧸ LinearMap.range ((SouleChernTower.souleFactorialFactor 4 : ℤ_[3]) •
          (LinearMap.id : ℤ_[3] →ₗ[ℤ_[3]] ℤ_[3])),
        (4 - 1).factorial • q = 0) ∧
      ¬ ∃ E : EtaleChernCharacter ℤ χ₀ 4, E.chernHom = intAdditiveEtaleLimitHom 3 4 := by
  intro χ₀
  have h1ne3 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  refine ⟨SouleChernTower.souleFactorialFactor_four,
    SouleChernTower.dvd_souleFactorialFactor_padicInt_of_gt (p := 3) (i := 4) (by decide),
    SouleChernTower.not_isUnit_souleFactorialFactor_padicInt_of_gt (p := 3) (i := 4) (by decide),
    SouleChernTower.not_surjective_souleFactorialScale_p3_i4.2.2, ?_, ?_⟩
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨-z, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, SouleChernTower.souleFactorialFactor_four]
    change (-6 : ℤ_[3]) * (-z) = (6 : ℕ) • z
    rw [nsmul_eq_mul]
    push_cast
    ring
  · rintro ⟨E, hE⟩
    have hrel := congrArg (fun u => u.val 1) (E.factorial_eq 1)
    rw [hE] at hrel
    change (PadicInt.toZModPow 1 (SouleChernTower.souleFactorialFactor 4 : ℤ_[3])) •
        ((E.charHom 1).val 1) = (intAdditiveEtaleLimitHom 3 4 1).val 1 at hrel
    have hfac0 : PadicInt.toZModPow 1 (SouleChernTower.souleFactorialFactor 4 : ℤ_[3]) = 0 := by
      rw [SouleChernTower.souleFactorialFactor_four, map_intCast]
      decide
    rw [hfac0, zero_smul] at hrel
    have hne : (intAdditiveEtaleLimitHom 3 4 1).val 1 ≠ 0 := by
      intro hz
      change (1 : ℤ) • (intTrivialWeightCocycle 3 1 4).cohomologyClass = 0 at hz
      rw [one_zsmul] at hz
      change Submodule.Quotient.mk _ = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero, ModPrimeTate.mem_twistedCoboundaryInCocycle] at hz
      rcases hz with ⟨a, ha⟩
      have hg1 := ha (Multiplicative.ofAdd 1)
      rw [ModPrimeTate.tateAct_trivial_char, sub_self] at hg1
      change ((1 : ℤ) : ZMod (3 ^ 1)) = 0 at hg1
      rw [Int.cast_one] at hg1
      exact h1ne3 hg1
    exact hne hrel.symm

end ConcreteProducersAndSharpness

end NumberTheory.AlgebraicKTheory.CompletedChernLimit
