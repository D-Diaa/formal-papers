module

public import PaperLib.NumberTheory.AlgebraicKTheory.KummerUnitClass
public import PaperLib.NumberTheory.AlgebraicKTheory.LodayTwistPairing
public import PaperLib.NumberTheory.AlgebraicKTheory.SouleChernTower
public import PaperLib.NumberTheory.AlgebraicKTheory.TransferCupFormula
public import PaperLib.NumberTheory.AlgebraicKTheory.UniversalLinearChern

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Étale Chern-Tower Transfers, Determinant Norms, and Loday--Soulé Kummer--Chern Products

This module synthesizes universal $\mathrm{GL}_\infty$-stable mod-$p^m$ Chern classes, Soulé's
completed $p$-adic Chern towers, Kummer $S$-unit cohomology towers, and the Shapiro degree-two
projection formulas from `TransferCupFormula` to establish functoriality of étale Chern maps and
integral Chern characters under finite field-extension restriction and norm-transfer maps,
prime-to-$p$ $p$-adic transfer splitting, determinant Galois norm--corestriction compatibility, and
the multiplicative Loday--Soulé cup pairing of Kummer $S$-unit classes with weight-$j$ Chern
classes, following C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie
étale*, Invent. Math. **55** (1979), 251--295, and W. G. Dwyer and E. M. Friedlander, *Algebraic
and étale $K$-theory*, Trans. Amer. Math. Soc. **292** (1985), 247--280, under standard Lean
axioms.

## Main declarations and source correspondence

* `RestrictionChernHom`, `TransferChernHom`, `detGaloisNorm`, `detChernMap_galoisNorm_eq_cor`,
  `kummerCupChern`, `corH2_kummerCupChern_extIncl_left`, `corH2_kummerCupChern_galoisNorm_right`,
  `PullbackRootGroup`, and `KummerChernPairing`, with concrete `0`-axiom $p = 3, 5$ ground
  producers and sharpness counterexamples (`sharpness_wild_degree_prime_transfer_failure`,
  `sharpness_dihedral_kummerCupChern_noncomm_and_torsion`).
* Corresponds 1-to-1
  (`\label{sec:chern-transfer-product}`).
-/

@[expose] public section
namespace NumberTheory.AlgebraicKTheory.ChernTransferProduct
open NumberTheory.AlgebraicKTheory
open scoped BigOperators KummerUnitClass KummerUnitClass.TwistedCocycle
open scoped KummerUnitClass.PadicKummerH1 KummerUnitClass.ShearModule LodayTwistPairing
open scoped KummerUnitClass.DihedralKummerGroup SouleChernTower SouleChernTower.ChernLevelTower
open scoped TransferCupFormula UniversalLinearChern UniversalLinearChern.TwistedOneCocycle
open scoped CorestrictionNormTransfer UniversalLinearChern.KummerCocycleHom
/-! ### Section 1: Cyclotomic Bridges, Stable Chern Restriction, and `RestrictionChernHom` -/
section RestrictionChernTowers
/-- Views a mod-$p^m$ cyclotomic character `χ : G →* (ZMod (p ^ m))ˣ` as a graded
`LodayTwistPairing.TateTwistCharacter`. -/
def tateCharOfCyclotomic {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) : LodayTwistPairing.TateTwistCharacter G (ZMod (p ^ m)) := ⟨χ⟩
@[scoped simp]
theorem tateCharOfCyclotomic_unitHom {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) : (tateCharOfCyclotomic χ).unitHom = χ := rfl
/-- Explicit type-aligned pointwise character equality for `TransferCupFormula.congrCharH1` and
`congrCharH2`. -/
theorem asTateEq {G R : Type*} [Group G] [CommRing R]
    (χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R)
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) :
    ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R) := h
/-- Compatibility of `tateCharOfCyclotomic` with mod-$p^m$ cyclotomic character reduction. -/
theorem tateCharOfCyclotomic_reduceCyclotomic {G : Type*} [Group G] (p : ℕ) {m m' : ℕ}
    (hm : m ≤ m') (χ' : G →* (ZMod (p ^ m'))ˣ) :
    tateCharOfCyclotomic (UniversalLinearChern.reduceCyclotomic p hm χ') =
      (tateCharOfCyclotomic χ').mapRing (UniversalLinearChern.modPowRingHom p hm) := by
  ext g
  exact UniversalLinearChern.val_reduceCyclotomic_apply p hm χ' g
/-- Explicit scalar formula for `twistAct (tateCharOfCyclotomic χ)` at natural-number weights. -/
theorem twistAct_natCast_eq {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) (g : G) (x : ZMod (p ^ m)) :
    LodayTwistPairing.twistAct (tateCharOfCyclotomic χ) (i : ℤ) g x =
      ((χ g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * x := by
  change (((tateCharOfCyclotomic χ).unitHom g ^ (i : ℤ) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * x = _
  rw [tateCharOfCyclotomic_unitHom, zpow_natCast]
/-- Explicit scalar formula for `twistAct (tateCharOfCyclotomic χ)` at Tate weight `1`. -/
theorem twistAct_one_weight_eq {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (g : G) (x : ZMod (p ^ m)) :
    LodayTwistPairing.twistAct (tateCharOfCyclotomic χ) 1 g x = (χ g : ZMod (p ^ m)) * x := by
  change (((tateCharOfCyclotomic χ).unitHom g ^ (1 : ℤ) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * x = _
  rw [tateCharOfCyclotomic_unitHom, zpow_one]
/-- Linear equivalence between `UniversalLinearChern.TwistedOneCocycle G χ i` and
`LodayTwistPairing.TwistOneCocycle (tateCharOfCyclotomic χ) (i : ℤ)`. -/
def universalCocycleEquivTwistOneCocycle {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) :
    UniversalLinearChern.TwistedOneCocycle G χ i ≃ₗ[ZMod (p ^ m)]
      LodayTwistPairing.TwistOneCocycle (tateCharOfCyclotomic χ) (i : ℤ) where
  toFun c := ⟨c.toFun, fun g₁ g₂ ↦ by
    change c (g₁ * g₂) = c g₁ + LodayTwistPairing.twistAct _ _ g₁ (c g₂)
    rw [c.map_mul_twisted g₁ g₂, twistAct_natCast_eq]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨c.1, fun g₁ g₂ ↦ by rw [c.2 g₁ g₂, twistAct_natCast_eq]⟩
  left_inv _ := UniversalLinearChern.TwistedOneCocycle.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl
@[scoped simp]
theorem universalCocycleEquivTwistOneCocycle_apply {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) (c : UniversalLinearChern.TwistedOneCocycle G χ i)
    (g : G) : (universalCocycleEquivTwistOneCocycle χ i c).1 g = c g := rfl
/-- Canonical `ZMod (p ^ m)`-linear isomorphism identifying `UniversalLinearChern.TwistedH1 G χ i`
with `LodayTwistPairing.TwistH1 (tateCharOfCyclotomic χ) (i : ℤ)`. -/
def universalTwistedH1EquivTwistH1 {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) :
    UniversalLinearChern.TwistedH1 G χ i ≃ₗ[ZMod (p ^ m)]
      LodayTwistPairing.TwistH1 (tateCharOfCyclotomic χ) (i : ℤ) :=
  Submodule.Quotient.equiv (UniversalLinearChern.twistedCoboundarySubmodule G χ i)
    (LodayTwistPairing.twistOneCoboundarySubmodule (tateCharOfCyclotomic χ) (i : ℤ))
    (universalCocycleEquivTwistOneCocycle χ i) (by
      ext c
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨c₀, ⟨a, rfl⟩, rfl⟩
        refine ⟨a, Subtype.ext (funext fun g ↦ ?_)⟩
        change LodayTwistPairing.twistAct (tateCharOfCyclotomic χ) (i : ℤ) g a - a =
          (((χ g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) * a
        rw [twistAct_natCast_eq]
        ring
      · rintro ⟨a, ha⟩
        refine ⟨UniversalLinearChern.twistedCoboundary χ i a, ⟨a, rfl⟩, ?_⟩
        rw [← ha]
        refine Subtype.ext (funext fun g ↦ ?_)
        change (((χ g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) * a =
          LodayTwistPairing.twistAct (tateCharOfCyclotomic χ) (i : ℤ) g a - a
        rw [twistAct_natCast_eq]
        ring)
@[scoped simp]
theorem universalTwistedH1EquivTwistH1_mk {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) (c : UniversalLinearChern.TwistedOneCocycle G χ i) :
    universalTwistedH1EquivTwistH1 χ i (UniversalLinearChern.twistedH1Mk χ i c) =
      LodayTwistPairing.mkTwistH1 (tateCharOfCyclotomic χ) (i : ℤ)
        (universalCocycleEquivTwistOneCocycle χ i c) := rfl
/-- `universalTwistedH1EquivTwistH1` commutes with mod-$p^m$ level reduction across $m \le m'$. -/
theorem universalTwistedH1EquivTwistH1_reduceTwistedH1 {G : Type*} [Group G] (p : ℕ) {m m' : ℕ}
    (hm : m ≤ m') (χ' : G →* (ZMod (p ^ m'))ˣ) (i : ℕ)
    (α : UniversalLinearChern.TwistedH1 G χ' i) :
    universalTwistedH1EquivTwistH1 (UniversalLinearChern.reduceCyclotomic p hm χ') i
        (UniversalLinearChern.reduceTwistedH1 p hm χ' i α) =
      TransferCupFormula.congrCharH1
        (asTateEq ((tateCharOfCyclotomic χ').mapRing (UniversalLinearChern.modPowRingHom p hm))
          (tateCharOfCyclotomic (UniversalLinearChern.reduceCyclotomic p hm χ'))
          (fun g ↦ (UniversalLinearChern.val_reduceCyclotomic_apply p hm χ' g).symm)) (i : ℤ)
        (LodayTwistPairing.mapRingH1 (tateCharOfCyclotomic χ')
          (UniversalLinearChern.modPowRingHom p hm) (i : ℤ)
          (universalTwistedH1EquivTwistH1 χ' i α)) := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ α
  change universalTwistedH1EquivTwistH1 (UniversalLinearChern.reduceCyclotomic p hm χ') i
      (UniversalLinearChern.reduceTwistedH1 p hm χ' i
        (UniversalLinearChern.twistedH1Mk χ' i c)) =
    TransferCupFormula.congrCharH1
      (asTateEq ((tateCharOfCyclotomic χ').mapRing (UniversalLinearChern.modPowRingHom p hm))
        (tateCharOfCyclotomic (UniversalLinearChern.reduceCyclotomic p hm χ'))
        (fun g ↦ (UniversalLinearChern.val_reduceCyclotomic_apply p hm χ' g).symm)) (i : ℤ)
      (LodayTwistPairing.mapRingH1 (tateCharOfCyclotomic χ')
        (UniversalLinearChern.modPowRingHom p hm) (i : ℤ)
        (universalTwistedH1EquivTwistH1 χ' i (UniversalLinearChern.twistedH1Mk χ' i c)))
  rw [UniversalLinearChern.reduceTwistedH1_mk, universalTwistedH1EquivTwistH1_mk,
    universalTwistedH1EquivTwistH1_mk, LodayTwistPairing.mapRingH1_mk,
    TransferCupFormula.congrCharH1_mk]
  rfl
/-- Additive isomorphism between `KummerUnitClass.TwistedCocycle G p m χ` and weight-`1`
`LodayTwistPairing.TwistOneCocycle (tateCharOfCyclotomic χ) 1`. -/
def kummerCocycleEquivTwistOneCocycle {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) :
    KummerUnitClass.TwistedCocycle G p m χ ≃+
      LodayTwistPairing.TwistOneCocycle (tateCharOfCyclotomic χ) 1 where
  toFun z := ⟨z.toFun, fun g₁ g₂ ↦ by rw [z.map_mul g₁ g₂, twistAct_one_weight_eq]⟩
  invFun c := ⟨c.1, fun g₁ g₂ ↦ by
    have h := c.2 g₁ g₂
    rw [twistAct_one_weight_eq] at h
    exact h⟩
  left_inv _ := KummerUnitClass.TwistedCocycle.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
@[scoped simp]
theorem kummerCocycleEquivTwistOneCocycle_apply {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (z : KummerUnitClass.TwistedCocycle G p m χ) (g : G) :
    (kummerCocycleEquivTwistOneCocycle χ z).1 g = z g := rfl
/-- Canonical additive equivalence identifying `KummerUnitClass.KummerH1 G p m χ` with weight-`1`
cohomology `LodayTwistPairing.TwistH1 (tateCharOfCyclotomic χ) 1`. -/
def kummerH1EquivTwistH1 {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) :
    KummerUnitClass.KummerH1 G p m χ ≃+
      LodayTwistPairing.TwistH1 (tateCharOfCyclotomic χ) 1 :=
  QuotientAddGroup.congr (KummerUnitClass.coboundaryAddSubgroup χ)
    (LodayTwistPairing.twistOneCoboundarySubmodule (tateCharOfCyclotomic χ) 1).toAddSubgroup
    (kummerCocycleEquivTwistOneCocycle χ) (by
      ext z
      rw [AddSubgroup.mem_map]
      constructor
      · rintro ⟨z₀, ⟨a, rfl⟩, rfl⟩
        refine ⟨a, Subtype.ext (funext fun g ↦ ?_)⟩
        change LodayTwistPairing.twistAct (tateCharOfCyclotomic χ) 1 g a - a =
          ((χ g : ZMod (p ^ m)) - 1) * a
        rw [twistAct_one_weight_eq]
        ring
      · rintro ⟨a, ha⟩
        refine ⟨KummerUnitClass.coboundaryCocycle χ a, ⟨a, rfl⟩, ?_⟩
        rw [← ha]
        refine Subtype.ext (funext fun g ↦ ?_)
        change ((χ g : ZMod (p ^ m)) - 1) * a =
          LodayTwistPairing.twistAct (tateCharOfCyclotomic χ) 1 g a - a
        rw [twistAct_one_weight_eq]
        ring)
@[scoped simp]
theorem kummerH1EquivTwistH1_toKummerH1 {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (z : KummerUnitClass.TwistedCocycle G p m χ) :
    kummerH1EquivTwistH1 χ (KummerUnitClass.toKummerH1 χ z) =
      LodayTwistPairing.mkTwistH1 (tateCharOfCyclotomic χ) 1
        (kummerCocycleEquivTwistOneCocycle χ z) := rfl
/-- `kummerH1EquivTwistH1` intertwines `KummerUnitClass.resKummerH1` with
`LodayTwistPairing.resH1` for every subgroup `H ≤ G`. -/
theorem kummerH1EquivTwistH1_resKummerH1 {G : Type*} [Group G] (H : Subgroup G) {p m : ℕ}
    {χ_H : H →* (ZMod (p ^ m))ˣ} (χ : G →* (ZMod (p ^ m))ˣ)
    (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m)))
    (x : KummerUnitClass.KummerH1 G p m χ) :
    TransferCupFormula.congrCharH1
        (asTateEq (tateCharOfCyclotomic χ_H) ((tateCharOfCyclotomic χ).restrict H) hχ) 1
        (kummerH1EquivTwistH1 χ_H (KummerUnitClass.resKummerH1 H hχ x)) =
      LodayTwistPairing.resH1 (tateCharOfCyclotomic χ) H 1 (kummerH1EquivTwistH1 χ x) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  change TransferCupFormula.congrCharH1
      (asTateEq (tateCharOfCyclotomic χ_H) ((tateCharOfCyclotomic χ).restrict H) hχ) 1
      (kummerH1EquivTwistH1 χ_H
        (KummerUnitClass.resKummerH1 H hχ (KummerUnitClass.toKummerH1 χ z))) =
    LodayTwistPairing.resH1 (tateCharOfCyclotomic χ) H 1
      (kummerH1EquivTwistH1 χ (KummerUnitClass.toKummerH1 χ z))
  rw [KummerUnitClass.resKummerH1_toKummerH1, kummerH1EquivTwistH1_toKummerH1,
    TransferCupFormula.congrCharH1_mk, kummerH1EquivTwistH1_toKummerH1, LodayTwistPairing.resH1_mk]
  rfl
/-- `kummerH1EquivTwistH1` commutes with mod-$p^m$ Kummer reduction along `zmodReduce p hm`. -/
theorem kummerH1EquivTwistH1_reduceKummerH1 {G : Type*} [Group G] {p m m' : ℕ} (hm : m ≤ m')
    {χ : G →* (ZMod (p ^ m))ˣ} (χ' : G →* (ZMod (p ^ m'))ˣ)
    (hχ : ∀ g : G, KummerUnitClass.zmodReduce p hm (χ' g : ZMod (p ^ m')) = (χ g : ZMod (p ^ m)))
    (x : KummerUnitClass.KummerH1 G p m' χ') :
    kummerH1EquivTwistH1 χ (KummerUnitClass.reduceKummerH1 hm hχ x) =
      TransferCupFormula.congrCharH1
        (asTateEq ((tateCharOfCyclotomic χ').mapRing (KummerUnitClass.zmodReduce p hm))
          (tateCharOfCyclotomic χ) hχ) 1
        (LodayTwistPairing.mapRingH1 (tateCharOfCyclotomic χ')
          (KummerUnitClass.zmodReduce p hm) 1 (kummerH1EquivTwistH1 χ' x)) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  change kummerH1EquivTwistH1 χ
      (KummerUnitClass.reduceKummerH1 hm hχ (KummerUnitClass.toKummerH1 χ' z)) =
    TransferCupFormula.congrCharH1
      (asTateEq ((tateCharOfCyclotomic χ').mapRing (KummerUnitClass.zmodReduce p hm))
        (tateCharOfCyclotomic χ) hχ) 1
      (LodayTwistPairing.mapRingH1 (tateCharOfCyclotomic χ') (KummerUnitClass.zmodReduce p hm) 1
        (kummerH1EquivTwistH1 χ' (KummerUnitClass.toKummerH1 χ' z)))
  rw [KummerUnitClass.reduceKummerH1_toKummerH1, kummerH1EquivTwistH1_toKummerH1,
    kummerH1EquivTwistH1_toKummerH1, LodayTwistPairing.mapRingH1_mk,
    TransferCupFormula.congrCharH1_mk]
  rfl
/-- Converts a `LodayTwistPairing.CosetTransversal G H ι` into a
`KummerUnitClass.CosetTransversal G H ι`. -/
def toKummerCosetTransversal {G : Type*} [Group G] {H : Subgroup G} {ι : Type*} [Fintype ι]
    (T : LodayTwistPairing.CosetTransversal G H ι) :
    KummerUnitClass.CosetTransversal G H ι where
  rep := T.rep
  idx g s := T.perm g s
  idx_one s := T.disjoint _ _ (by
    have h1 := T.mul_rep 1 s
    rw [one_mul] at h1
    have heq : (T.rep (T.perm 1 s))⁻¹ * T.rep s = (T.factor 1 s : G) :=
      mul_left_cancel (a := T.rep (T.perm 1 s)) (by rw [← mul_assoc, mul_inv_cancel, one_mul, ← h1])
    rw [heq]
    exact (T.factor 1 s).2)
  idx_mul g₁ g₂ s := T.perm_mul g₁ g₂ s
  mem_sub g s := by
    have heq : (T.rep (T.perm g s))⁻¹ * g * T.rep s = (T.factor g s : G) :=
      mul_left_cancel (a := T.rep (T.perm g s)) (by
        calc
          T.rep (T.perm g s) * ((T.rep (T.perm g s))⁻¹ * g * T.rep s) = g * T.rep s := by group
          _ = T.rep (T.perm g s) * (T.factor g s : G) := T.mul_rep g s)
    rw [heq]
    exact (T.factor g s).2
/-- `kummerH1EquivTwistH1` intertwines `KummerUnitClass.corKummerH1` with `LodayTwistPairing.corH1`
along `toKummerCosetTransversal T`. -/
theorem kummerH1EquivTwistH1_corKummerH1 {G : Type*} [Group G] {H : Subgroup G} {ι : Type*}
    [Fintype ι] (T : LodayTwistPairing.CosetTransversal G H ι) {p m : ℕ}
    {χ_H : H →* (ZMod (p ^ m))ˣ} (χ : G →* (ZMod (p ^ m))ˣ)
    (hχ : ∀ h : H, (χ_H h : ZMod (p ^ m)) = (χ h.1 : ZMod (p ^ m)))
    (y : KummerUnitClass.KummerH1 H p m χ_H) :
    kummerH1EquivTwistH1 χ (KummerUnitClass.corKummerH1 (toKummerCosetTransversal T) hχ y) =
      LodayTwistPairing.corH1 (tateCharOfCyclotomic χ) T 1
        (TransferCupFormula.congrCharH1
          (asTateEq (tateCharOfCyclotomic χ_H) ((tateCharOfCyclotomic χ).restrict H) hχ) 1
          (kummerH1EquivTwistH1 χ_H y)) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
  change kummerH1EquivTwistH1 χ
      (KummerUnitClass.corKummerH1 (toKummerCosetTransversal T) hχ
        (KummerUnitClass.toKummerH1 χ_H z)) =
    LodayTwistPairing.corH1 (tateCharOfCyclotomic χ) T 1
      (TransferCupFormula.congrCharH1
        (asTateEq (tateCharOfCyclotomic χ_H) ((tateCharOfCyclotomic χ).restrict H) hχ) 1
        (kummerH1EquivTwistH1 χ_H (KummerUnitClass.toKummerH1 χ_H z)))
  rw [KummerUnitClass.corKummerH1_toKummerH1, kummerH1EquivTwistH1_toKummerH1,
    kummerH1EquivTwistH1_toKummerH1, TransferCupFormula.congrCharH1_mk, LodayTwistPairing.corH1_mk]
  congr 1
  ext g
  rw [kummerCocycleEquivTwistOneCocycle_apply, KummerUnitClass.corTwistedCocycle_apply,
    LodayTwistPairing.corOneCocycle_val_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [twistAct_one_weight_eq χ, TransferCupFormula.congrCharOneCocycle_val_apply,
    kummerCocycleEquivTwistOneCocycle_apply]
  refine congrArg ((χ (T.rep (T.perm g s)) : ZMod (p ^ m)) * z ·) (Subtype.ext ?_)
  apply mul_left_cancel (a := T.rep (T.perm g s))
  calc
    T.rep (T.perm g s) * ((T.rep (T.perm g s))⁻¹ * g * T.rep s) = g * T.rep s := by group
    _ = T.rep (T.perm g s) * (T.factor g s : G) := T.mul_rep g s
/-- Cohomological restriction of `UniversalLinearChern.TwistedH1 G χ i` along `φ : H →* G`. -/
def resUniversalTwistedH1 {G H : Type*} [Group G] [Group H] (φ : H →* G) {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) :
    UniversalLinearChern.TwistedH1 G χ i →ₗ[ZMod (p ^ m)]
      UniversalLinearChern.TwistedH1 H (χ.comp φ) i :=
  Submodule.mapQ (UniversalLinearChern.twistedCoboundarySubmodule G χ i)
    (UniversalLinearChern.twistedCoboundarySubmodule H (χ.comp φ) i)
    { toFun := fun c ↦ ⟨fun h ↦ c (φ h), fun h₁ h₂ ↦ by
        rw [map_mul, c.map_mul_twisted (φ h₁) (φ h₂)]
        rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨a, UniversalLinearChern.TwistedOneCocycle.ext fun _ ↦ rfl⟩)
@[scoped simp]
theorem resUniversalTwistedH1_mk {G H : Type*} [Group G] [Group H] (φ : H →* G) {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) (c : UniversalLinearChern.TwistedOneCocycle G χ i) :
    resUniversalTwistedH1 φ χ i (UniversalLinearChern.twistedH1Mk χ i c) =
      UniversalLinearChern.twistedH1Mk (χ.comp φ) i ⟨fun h ↦ c (φ h), fun h₁ h₂ ↦ by
        rw [map_mul, c.map_mul_twisted (φ h₁) (φ h₂)]
        rfl⟩ := rfl
/-- Restriction of a `UniversalLinearChern.StableChernClassHom` along `φ : H →* G`. -/
def restrictStableChernClass {G H R : Type*} [Group G] [Group H] [CommRing R] {p m i : ℕ}
    (φ : H →* G) (S : UniversalLinearChern.StableChernClassHom G R p m i) (N : ℕ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin N) R) :
    UniversalLinearChern.TwistedH1 H (S.cyclotomic.comp φ) i :=
  resUniversalTwistedH1 φ S.cyclotomic i (S.chernClass N ρ)
/-- `restrictStableChernClass` preserves matrix stabilization, Whitney direct sums, conjugation
invariance, and mod-$p^m$ level reduction. -/
theorem restrictStableChernClass_laws {G H R : Type*} [Group G] [Group H] [CommRing R]
    {p m m' i : ℕ} (hm : m ≤ m') (φ : H →* G)
    (S : UniversalLinearChern.StableChernClassHom G R p m' i)
    {M N : ℕ} (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin M) R)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin N) R)
    (P : Matrix.GeneralLinearGroup (Fin M) R) :
    restrictStableChernClass φ S (M + 1) (UniversalLinearChern.stabilizeRep M ρ₁) =
        restrictStableChernClass φ S M ρ₁ ∧
      restrictStableChernClass φ S (M + N) (UniversalLinearChern.directSumRep ρ₁ ρ₂) =
        restrictStableChernClass φ S M ρ₁ + restrictStableChernClass φ S N ρ₂ ∧
      restrictStableChernClass φ S M (UniversalLinearChern.conjRep P ρ₁) =
        restrictStableChernClass φ S M ρ₁ ∧
      UniversalLinearChern.reduceTwistedH1 p hm (S.cyclotomic.comp φ) i
          (restrictStableChernClass φ S M ρ₁) =
        restrictStableChernClass φ (S.reduceLevel hm) M ρ₁ := by
  refine ⟨congrArg (resUniversalTwistedH1 φ S.cyclotomic i) (S.chernClass_stabilize M ρ₁), ?_,
    congrArg (resUniversalTwistedH1 φ S.cyclotomic i) (S.chernClass_conj P ρ₁), ?_⟩
  · change resUniversalTwistedH1 φ S.cyclotomic i
        (S.chernClass (M + N) (UniversalLinearChern.directSumRep ρ₁ ρ₂)) = _
    rw [S.chernClass_directSum, map_add]
    rfl
  · obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (S.chernClass M ρ₁)
    change UniversalLinearChern.reduceTwistedH1 p hm (S.cyclotomic.comp φ) i
        (resUniversalTwistedH1 φ S.cyclotomic i (S.chernClass M ρ₁)) =
      resUniversalTwistedH1 φ (UniversalLinearChern.reduceCyclotomic p hm S.cyclotomic) i
        (UniversalLinearChern.reduceTwistedH1 p hm S.cyclotomic i (S.chernClass M ρ₁))
    have hmk : UniversalLinearChern.twistedH1Mk S.cyclotomic i c = S.chernClass M ρ₁ := hc
    rw [← hmk, resUniversalTwistedH1_mk, UniversalLinearChern.reduceTwistedH1_mk,
      UniversalLinearChern.reduceTwistedH1_mk, resUniversalTwistedH1_mk]
    rfl

/-- A functorial restriction morphism between Soulé mod-$p^m$ Chern level towers. -/
structure RestrictionChernHom (K_F K_E : Type*) [AddCommGroup K_F] [AddCommGroup K_E]
    (p d : ℕ) where
  /-- Base Soulé mod-$p^m$ Chern level tower on `K_F`. -/
  baseTower : SouleChernTower.ChernLevelTower K_F p d
  /-- Extension Soulé mod-$p^m$ Chern level tower on `K_E`. -/
  extTower : SouleChernTower.ChernLevelTower K_E p d
  /-- Algebraic scalar-extension homomorphism `K_F →+ K_E`. -/
  resAlg : K_F →+ K_E
  /-- Finite-level cohomological restriction maps on `(Fin d → ZMod (p ^ m))`. -/
  resLevel : ∀ m : ℕ, (Fin d → ZMod (p ^ m)) →+ (Fin d → ZMod (p ^ m))
  /-- Compatibility of `resLevel` with canonical modular projections `m ≤ m'`. -/
  resLevel_compat : ∀ {m m' : ℕ} (hle : m ≤ m') (v : Fin d → ZMod (p ^ m')) (j : Fin d),
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) (resLevel m' v j) =
      resLevel m (fun k ↦ ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) (v k)) j
  /-- Levelwise commutativity of mod-$p^m$ Chern classes with restriction. -/
  chernMod_resAlg : ∀ (m : ℕ) (x : K_F),
    extTower.chernMod m (resAlg x) = resLevel m (baseTower.chernMod m x)

namespace RestrictionChernHom
section TowerFunctoriality
variable {K_F K_E K_L : Type*} [AddCommGroup K_F] [AddCommGroup K_E] [AddCommGroup K_L] {p d : ℕ}
/-- Identity restriction morphism on any `SouleChernTower.ChernLevelTower`. -/
def id (T : SouleChernTower.ChernLevelTower K_F p d) : RestrictionChernHom K_F K_F p d where
  baseTower := T
  extTower := T
  resAlg := AddMonoidHom.id K_F
  resLevel m := AddMonoidHom.id (Fin d → ZMod (p ^ m))
  resLevel_compat _ _ _ := rfl
  chernMod_resAlg _ _ := rfl
/-- Composition of `RestrictionChernHom` morphisms across a tower `K_F → K_E → K_L`. -/
def comp (R₂ : RestrictionChernHom K_E K_L p d) (R₁ : RestrictionChernHom K_F K_E p d)
    (hT : R₂.baseTower = R₁.extTower) : RestrictionChernHom K_F K_L p d where
  baseTower := R₁.baseTower
  extTower := R₂.extTower
  resAlg := R₂.resAlg.comp R₁.resAlg
  resLevel m := (R₂.resLevel m).comp (R₁.resLevel m)
  resLevel_compat {m m'} hle v j := by
    simp only [AddMonoidHom.comp_apply]
    rw [R₂.resLevel_compat hle (R₁.resLevel m' v) j]
    exact congrArg (fun u ↦ R₂.resLevel m u j) (funext fun k ↦ R₁.resLevel_compat hle v k)
  chernMod_resAlg m x := by
    simp only [AddMonoidHom.comp_apply]
    rw [R₂.chernMod_resAlg m (R₁.resAlg x), hT, R₁.chernMod_resAlg m x]
@[scoped simp]
theorem comp_resAlg (R₂ : RestrictionChernHom K_E K_L p d)
    (R₁ : RestrictionChernHom K_F K_E p d) (hT : R₂.baseTower = R₁.extTower) (x : K_F) :
    (R₂.comp R₁ hT).resAlg x = R₂.resAlg (R₁.resAlg x) := rfl
end TowerFunctoriality

section CompletedCompatibility
variable {K_F K_E : Type*} [AddCommGroup K_F] [AddCommGroup K_E] {p d : ℕ} [hp : Fact p.Prime]
/-- Auxiliary `ChernLevelTower` on `Fin d → ℤ_[p]` assembling `R.resLevel m`. -/
noncomputable def targetResTower (R : RestrictionChernHom K_F K_E p d) :
    SouleChernTower.ChernLevelTower (Fin d → ℤ_[p]) p d where
  chernMod m := (R.resLevel m).comp (SouleChernTower.reduceVecPow p d m)
  compat_le {m m'} hle v j := by
    simp only [AddMonoidHom.comp_apply]
    rw [R.resLevel_compat hle _ j]
    refine congrArg (fun u ↦ R.resLevel m u j) (funext fun k ↦ ?_)
    rw [SouleChernTower.reduceVecPow_apply, SouleChernTower.reduceVecPow_apply]
    simpa only [RingHom.comp_apply] using
      RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m m' hle) (v k)
/-- Completed $p$-adic restriction homomorphism `(Fin d → ℤ_[p]) →+ (Fin d → ℤ_[p])`. -/
noncomputable def completedResMap (R : RestrictionChernHom K_F K_E p d) :
    (Fin d → ℤ_[p]) →+ (Fin d → ℤ_[p]) := R.targetResTower.completedChernMap
@[scoped simp]
theorem toZModPow_completedResMap (R : RestrictionChernHom K_F K_E p d)
    (m : ℕ) (v : Fin d → ℤ_[p]) (j : Fin d) :
    PadicInt.toZModPow m (R.completedResMap v j) =
      R.resLevel m (fun k ↦ PadicInt.toZModPow m (v k)) j :=
  R.targetResTower.toZModPow_completedChernMap m v j
/-- Compatibility of completed $p$-adic Soulé--Dwyer--Friedlander Chern maps with `resAlg`. -/
theorem completedChernMap_resAlg (R : RestrictionChernHom K_F K_E p d) (x : K_F) :
    R.extTower.completedChernMap (R.resAlg x) =
      R.completedResMap (R.baseTower.completedChernMap x) := by
  funext j
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [R.extTower.toZModPow_completedChernMap m (R.resAlg x) j, R.toZModPow_completedResMap]
  have hcoord : (fun k ↦ PadicInt.toZModPow m (R.baseTower.completedChernMap x k)) =
      R.baseTower.chernMod m x := funext fun k ↦ R.baseTower.toZModPow_completedChernMap m x k
  rw [hcoord, R.chernMod_resAlg m x]
/-- Unconditional compatibility of `SouleChernTower.IntegralChernCharacter` with restriction across
ALL weights `i : ℕ`. -/
theorem chernCharMap_resAlg {i : ℕ} (R : RestrictionChernHom K_F K_E p d)
    (C_F : SouleChernTower.IntegralChernCharacter K_F p i d)
    (C_E : SouleChernTower.IntegralChernCharacter K_E p i d)
    (hF : C_F.chernTower = R.baseTower) (hE : C_E.chernTower = R.extTower) (x : K_F) :
    C_E.chernCharMap (R.resAlg x) = R.completedResMap (C_F.chernCharMap x) := by
  have hne : (SouleChernTower.souleFactorialFactor i : ℤ_[p]) ≠ 0 :=
    Int.cast_ne_zero.mpr (SouleChernTower.souleFactorialFactor_ne_zero i)
  have hscale : ∀ (v : Fin d → ℤ_[p]) (j : Fin d),
      (SouleChernTower.souleFactorialFactor i : ℤ_[p]) * R.completedResMap v j =
        R.completedResMap (fun k ↦ (SouleChernTower.souleFactorialFactor i : ℤ_[p]) * v k) j := by
    intro v j
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    rw [map_mul, R.toZModPow_completedResMap, R.toZModPow_completedResMap, map_intCast]
    set s : ℤ := SouleChernTower.souleFactorialFactor i
    have hsmul : (fun k ↦ PadicInt.toZModPow m ((s : ℤ_[p]) * v k)) =
        s • (fun k ↦ PadicInt.toZModPow m (v k)) :=
      funext fun k ↦ by rw [map_mul, map_intCast, Pi.smul_apply, zsmul_eq_mul]
    rw [hsmul, map_zsmul, Pi.smul_apply, zsmul_eq_mul]
  funext j
  apply mul_left_cancel₀ hne
  rw [C_E.factorial_rel (R.resAlg x) j, hE, R.completedChernMap_resAlg x, hscale]
  have hrelF : (fun k ↦ (SouleChernTower.souleFactorialFactor i : ℤ_[p]) * C_F.chernCharMap x k) =
      R.baseTower.completedChernMap x := funext fun k ↦ by rw [C_F.factorial_rel x k, hF]
  rw [hrelF]
end CompletedCompatibility
end RestrictionChernHom
end RestrictionChernTowers

/-! ### Section 2: Corestriction--Norm Transfer on Chern Towers, Splitting, and Determinant Norm -/
section CorestrictionAndDetNorm
/-- A natural number `n` casts to a unit in `ℤ_[p]` if and only if `Nat.Coprime n p`. -/
theorem isUnit_natCast_padicInt_iff_coprime {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    IsUnit (n : ℤ_[p]) ↔ Nat.Coprime n p := by
  rw [SouleChernTower.isUnit_padicInt_iff_toZMod_ne_zero, map_natCast, ne_eq,
    ZMod.natCast_eq_zero_iff, Nat.coprime_comm, hp.out.coprime_iff_not_dvd]

/-- A restriction--corestriction transfer morphism of finite extension degree `deg` between Soulé
mod-$p^m$ Chern towers. -/
structure TransferChernHom (K_F K_E : Type*) [AddCommGroup K_F] [AddCommGroup K_E]
    (p d deg : ℕ) extends RestrictionChernHom K_F K_E p d where
  /-- Algebraic norm / transfer homomorphism `K_E →+ K_F`. -/
  normAlg : K_E →+ K_F
  /-- Finite-level cohomological corestriction maps on `(Fin d → ZMod (p ^ m))`. -/
  corLevel : ∀ m : ℕ, (Fin d → ZMod (p ^ m)) →+ (Fin d → ZMod (p ^ m))
  /-- Compatibility of `corLevel` with canonical modular projections `m ≤ m'`. -/
  corLevel_compat : ∀ {m m' : ℕ} (hle : m ≤ m') (w : Fin d → ZMod (p ^ m')) (j : Fin d),
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) (corLevel m' w j) =
      corLevel m (fun k ↦ ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) (w k)) j
  /-- Levelwise commutativity of mod-$p^m$ Chern classes with algebraic norm and corestriction. -/
  chernMod_normAlg : ∀ (m : ℕ) (y : K_E),
    baseTower.chernMod m (normAlg y) = corLevel m (extTower.chernMod m y)
  /-- Algebraic transfer--restriction degree identity `normAlg (resAlg x) = deg • x`. -/
  normAlg_resAlg : ∀ x : K_F, normAlg (resAlg x) = deg • x
  /-- Cohomological corestriction--restriction degree identity `corLevel (resLevel v) = deg • v`. -/
  corLevel_resLevel : ∀ (m : ℕ) (v : Fin d → ZMod (p ^ m)),
    corLevel m (resLevel m v) = deg • v

namespace TransferChernHom
variable {K_F K_E : Type*} [AddCommGroup K_F] [AddCommGroup K_E] {p d deg : ℕ} [hp : Fact p.Prime]
/-- Auxiliary `ChernLevelTower` on `Fin d → ℤ_[p]` assembling `M.corLevel m`. -/
noncomputable def targetCorTower (M : TransferChernHom K_F K_E p d deg) :
    SouleChernTower.ChernLevelTower (Fin d → ℤ_[p]) p d where
  chernMod m := (M.corLevel m).comp (SouleChernTower.reduceVecPow p d m)
  compat_le {m m'} hle w j := by
    simp only [AddMonoidHom.comp_apply]
    rw [M.corLevel_compat hle _ j]
    refine congrArg (fun u ↦ M.corLevel m u j) (funext fun k ↦ ?_)
    rw [SouleChernTower.reduceVecPow_apply, SouleChernTower.reduceVecPow_apply]
    simpa only [RingHom.comp_apply] using
      RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m m' hle) (w k)
/-- Completed $p$-adic corestriction homomorphism `(Fin d → ℤ_[p]) →+ (Fin d → ℤ_[p])`. -/
noncomputable def completedCorMap (M : TransferChernHom K_F K_E p d deg) :
    (Fin d → ℤ_[p]) →+ (Fin d → ℤ_[p]) := M.targetCorTower.completedChernMap
@[scoped simp]
theorem toZModPow_completedCorMap (M : TransferChernHom K_F K_E p d deg)
    (m : ℕ) (w : Fin d → ℤ_[p]) (j : Fin d) :
    PadicInt.toZModPow m (M.completedCorMap w j) =
      M.corLevel m (fun k ↦ PadicInt.toZModPow m (w k)) j :=
  M.targetCorTower.toZModPow_completedChernMap m w j
/-- Compatibility of completed $p$-adic Chern maps with `normAlg` and `completedCorMap`. -/
theorem completedChernMap_normAlg (M : TransferChernHom K_F K_E p d deg) (y : K_E) :
    M.baseTower.completedChernMap (M.normAlg y) =
      M.completedCorMap (M.extTower.completedChernMap y) := by
  funext j
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [M.baseTower.toZModPow_completedChernMap m (M.normAlg y) j, M.toZModPow_completedCorMap]
  have hcoord : (fun k ↦ PadicInt.toZModPow m (M.extTower.completedChernMap y k)) =
      M.extTower.chernMod m y := funext fun k ↦ M.extTower.toZModPow_completedChernMap m y k
  rw [hcoord, M.chernMod_normAlg m y]
/-- Completed $p$-adic degree identity `completedCorMap (completedResMap v) = deg • v`. -/
@[scoped simp]
theorem completedCorMap_completedResMap (M : TransferChernHom K_F K_E p d deg)
    (v : Fin d → ℤ_[p]) : M.completedCorMap (M.completedResMap v) = deg • v := by
  funext j
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [M.toZModPow_completedCorMap]
  have hres : (fun k ↦ PadicInt.toZModPow m (M.completedResMap v k)) =
      M.resLevel m (fun k ↦ PadicInt.toZModPow m (v k)) :=
    funext fun k ↦ M.toZModPow_completedResMap m v k
  rw [hres, M.corLevel_resLevel m _, Pi.smul_apply, Pi.smul_apply, map_nsmul]
/-- Unconditional compatibility of `SouleChernTower.IntegralChernCharacter` with norm/transfer
across ALL weights `i : ℕ`. -/
theorem chernCharMap_normAlg {i : ℕ} (M : TransferChernHom K_F K_E p d deg)
    (C_F : SouleChernTower.IntegralChernCharacter K_F p i d)
    (C_E : SouleChernTower.IntegralChernCharacter K_E p i d)
    (hF : C_F.chernTower = M.baseTower) (hE : C_E.chernTower = M.extTower) (y : K_E) :
    C_F.chernCharMap (M.normAlg y) = M.completedCorMap (C_E.chernCharMap y) := by
  let hflip : RestrictionChernHom K_E K_F p d :=
    ⟨M.extTower, M.baseTower, M.normAlg, M.corLevel, M.corLevel_compat, M.chernMod_normAlg⟩
  exact hflip.chernCharMap_resAlg C_E C_F hE hF y
/-- Normalized $p$-adic transfer retraction `deg⁻¹ • completedCorMap` when `Nat.Coprime deg p`. -/
noncomputable def normalizedCompletedCorMap (M : TransferChernHom K_F K_E p d deg)
    (hcop : Nat.Coprime deg p) : (Fin d → ℤ_[p]) →+ (Fin d → ℤ_[p]) :=
  let u : ℤ_[p]ˣ := ((isUnit_natCast_padicInt_iff_coprime deg).mpr hcop).unit
  { toFun := fun w j ↦ ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * M.completedCorMap w j
    map_zero' := funext fun _ ↦ by simp
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add] }
/-- When `Nat.Coprime deg p`, `normalizedCompletedCorMap` is an exact left inverse to
`completedResMap`, so `completedResMap` is injective and `completedCorMap` is surjective. -/
theorem normalizedCompletedCorMap_splitting (M : TransferChernHom K_F K_E p d deg)
    (hcop : Nat.Coprime deg p) :
    (∀ v : Fin d → ℤ_[p], M.normalizedCompletedCorMap hcop (M.completedResMap v) = v) ∧
      Function.Injective M.completedResMap ∧ Function.Surjective M.completedCorMap := by
  have hu_isUnit : IsUnit (deg : ℤ_[p]) := (isUnit_natCast_padicInt_iff_coprime deg).mpr hcop
  let u : ℤ_[p]ˣ := hu_isUnit.unit
  have hu_spec : ((u : ℤ_[p]ˣ) : ℤ_[p]) = (deg : ℤ_[p]) := IsUnit.unit_spec hu_isUnit
  have hleft : ∀ v : Fin d → ℤ_[p],
      M.normalizedCompletedCorMap hcop (M.completedResMap v) = v := fun v ↦ funext fun j ↦ by
    change ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * M.completedCorMap (M.completedResMap v) j = v j
    rw [M.completedCorMap_completedResMap v, Pi.smul_apply, nsmul_eq_mul, ← hu_spec,
      ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨hleft, Function.LeftInverse.injective hleft, fun v ↦ ?_⟩
  refine ⟨M.completedResMap (fun j ↦ ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * v j), funext fun j ↦ ?_⟩
  rw [M.completedCorMap_completedResMap, Pi.smul_apply, nsmul_eq_mul, ← hu_spec,
    ← mul_assoc, Units.mul_inv, one_mul]
end TransferChernHom

/-- Galois norm of the determinant of a matrix `A ∈ GL_N(R_E)` into `R_Fˣ`. -/
noncomputable def detGaloisNorm {G : Type*} [Group G] {H : Subgroup G} {I : Type*} [Fintype I]
    {R_F R_E Ω : Type*} [CommRing R_F] [CommRing R_E] [CommGroup Ω] [MulDistribMulAction G Ω]
    {p m : ℕ} (T : KummerUnitClass.CosetTransversal G H I)
    (KF : KummerUnitClass.KummerRootExtension G R_Fˣ Ω p m)
    (KE : KummerUnitClass.AmbientKummerExtension H R_Eˣ Ω p m)
    (N : ℕ) (A : Matrix.GeneralLinearGroup (Fin N) R_E) : R_Fˣ :=
  KummerUnitClass.galoisNorm T KF KE (Matrix.GeneralLinearGroup.det A)
/-- Determinant-level norm--corestriction theorem on `GL_N(R_E)` and diagonal matrices. -/
theorem detChernMap_galoisNorm_eq_cor {G : Type*} [Group G] {H : Subgroup G} {I : Type*}
    [Fintype I] {R_F R_E Ω : Type*} [CommRing R_F] [CommRing R_E] [CommGroup Ω]
    [MulDistribMulAction G Ω] {p m : ℕ} (T : KummerUnitClass.CosetTransversal G H I)
    (KF : KummerUnitClass.KummerRootExtension G R_Fˣ Ω p m)
    (KE : KummerUnitClass.AmbientKummerExtension H R_Eˣ Ω p m)
    (hχ : ∀ h : H, (KE.χ h : ZMod (p ^ m)) = (KF.χ h.1 : ZMod (p ^ m)))
    (hζ : KE.zetaHom = KF.zetaHom) (N : ℕ) (A : Matrix.GeneralLinearGroup (Fin N) R_E)
    (d : Fin N → R_Eˣ) :
    KummerUnitClass.detChernMap KF.toAmbientKummerExtension 1
        (Matrix.GeneralLinearGroup.scalar (Fin 1) (detGaloisNorm T KF KE N A)) =
      KummerUnitClass.corKummerH1 T hχ (KummerUnitClass.detChernMap KE N A) ∧
    KummerUnitClass.detChernMap KF.toAmbientKummerExtension 1
        (Matrix.GeneralLinearGroup.scalar (Fin 1)
          (detGaloisNorm T KF KE N (UniversalLinearChern.diagonalGL N d))) =
      ∑ j : Fin N, KummerUnitClass.corKummerH1 T hχ (KE.kummerClass (Additive.ofMul (d j))) := by
  refine ⟨?_, ?_⟩
  · rw [KummerUnitClass.detChernMap_scalar_fin_one]
    exact KummerUnitClass.kummerClass_galoisNorm_eq_cor T KF KE hχ hζ
      (Matrix.GeneralLinearGroup.det A)
  · rw [KummerUnitClass.detChernMap_scalar_fin_one]
    change KF.kummerClass (Additive.ofMul (KummerUnitClass.galoisNorm T KF KE
        (Matrix.GeneralLinearGroup.det (UniversalLinearChern.diagonalGL N d)))) = _
    rw [KummerUnitClass.kummerClass_galoisNorm_eq_cor T KF KE hχ hζ,
      UniversalLinearChern.det_diagonalGL, UniversalLinearChern.detDiag_apply,
      ofMul_prod, map_sum, map_sum]
end CorestrictionAndDetNorm

/-! ### Section 3: Multiplicative Loday--Soulé Kummer--Chern Pairing and Projection Formulas -/

section KummerChernCupPairing
/-- Weight-`1` Tate-twisted cohomology class associated to an $S$-unit `u : U`. -/
noncomputable def kummerTwistClass {G U Ω : Type*} [Group G] [CommGroup U] [CommGroup Ω]
    [MulDistribMulAction G Ω] {p m : ℕ}
    (K : KummerUnitClass.AmbientKummerExtension G U Ω p m) (u : U) :
    LodayTwistPairing.TwistH1 (tateCharOfCyclotomic K.χ) 1 :=
  kummerH1EquivTwistH1 K.χ (K.kummerClass (Additive.ofMul u))
/-- Multiplicative Loday--Soulé pairing of `u : U` with a weight-`j` Chern class. -/
noncomputable def kummerCupChern {G U Ω : Type*} [Group G] [CommGroup U] [CommGroup Ω]
    [MulDistribMulAction G Ω] {p m : ℕ}
    (K : KummerUnitClass.AmbientKummerExtension G U Ω p m) (j : ℤ) (u : U) :
    LodayTwistPairing.TwistH1 (tateCharOfCyclotomic K.χ) j →ₗ[ZMod (p ^ m)]
      LodayTwistPairing.TwistH2 (tateCharOfCyclotomic K.χ) (1 + j) :=
  LodayTwistPairing.cupH1H1 (tateCharOfCyclotomic K.χ) 1 j (kummerTwistClass K u)
@[scoped simp]
theorem kummerCupChern_apply {G U Ω : Type*} [Group G] [CommGroup U] [CommGroup Ω]
    [MulDistribMulAction G Ω] {p m : ℕ}
    (K : KummerUnitClass.AmbientKummerExtension G U Ω p m) (j : ℤ) (u : U)
    (y : LodayTwistPairing.TwistH1 (tateCharOfCyclotomic K.χ) j) :
    kummerCupChern K j u y =
      LodayTwistPairing.cupH1H1 (tateCharOfCyclotomic K.χ) 1 j (kummerTwistClass K u) y := rfl
/-- Multiplicative-to-additive unit bilinearity, $p^m$-power annihilation, and graded
anticommutativity of `kummerCupChern`. -/
theorem kummerCupChern_algebraic_laws {G U Ω : Type*} [Group G] [CommGroup U] [CommGroup Ω]
    [MulDistribMulAction G Ω] {p m : ℕ}
    (K : KummerUnitClass.AmbientKummerExtension G U Ω p m) (j : ℤ) (u v : U)
    (y : LodayTwistPairing.TwistH1 (tateCharOfCyclotomic K.χ) j) :
    kummerCupChern K j 1 y = 0 ∧
      kummerCupChern K j (u * v) y = kummerCupChern K j u y + kummerCupChern K j v y ∧
      kummerCupChern K j (u ^ (p ^ m)) y = 0 ∧
      kummerCupChern K j u y =
        -LodayTwistPairing.congrWeightH2 (tateCharOfCyclotomic K.χ) (add_comm j 1)
          (LodayTwistPairing.cupH1H1 (tateCharOfCyclotomic K.χ) j 1 y (kummerTwistClass K u)) := by
  have h1 : kummerTwistClass K 1 = 0 := by
    change kummerH1EquivTwistH1 K.χ (K.kummerClass (Additive.ofMul 1)) = 0
    rw [ofMul_one, map_zero, map_zero]
  have hmul : kummerTwistClass K (u * v) = kummerTwistClass K u + kummerTwistClass K v := by
    change kummerH1EquivTwistH1 K.χ (K.kummerClass (Additive.ofMul (u * v))) = _
    rw [K.kummerClass_mul_ofMul, map_add]
    rfl
  have hpow : kummerTwistClass K (u ^ (p ^ m)) = 0 := by
    change kummerH1EquivTwistH1 K.χ (K.kummerClass (Additive.ofMul (u ^ (p ^ m)))) = 0
    rw [K.kummerClass_pow_card_eq_zero, map_zero]
  refine ⟨?_, ?_, ?_,
    LodayTwistPairing.cupH1H1_anticomm (tateCharOfCyclotomic K.χ) 1 j (kummerTwistClass K u) y⟩
  · rw [kummerCupChern_apply, h1, map_zero, LinearMap.zero_apply]
  · rw [kummerCupChern_apply, hmul, map_add, LinearMap.add_apply]
    rfl
  · rw [kummerCupChern_apply, hpow, map_zero, LinearMap.zero_apply]
/-- Compatibility of `kummerCupChern` with subgroup restriction on $S$-units and Chern classes. -/
theorem resH2_kummerCupChern {G : Type*} [Group G] (H : Subgroup G) {U_F U_E Ω : Type*}
    [CommGroup U_F] [CommGroup U_E] [CommGroup Ω] [MulDistribMulAction G Ω] {p m : ℕ}
    (KF : KummerUnitClass.AmbientKummerExtension G U_F Ω p m)
    (KE : KummerUnitClass.AmbientKummerExtension H U_E Ω p m)
    (hχ : ∀ h : H, (KE.χ h : ZMod (p ^ m)) = (KF.χ h.1 : ZMod (p ^ m)))
    (hζ : KE.zetaHom = KF.zetaHom)
    (extIncl : U_F →* U_E) (hincl : ∀ u : U_F, KE.incl (extIncl u) = KF.incl u)
    (j : ℤ) (u : U_F) (y : LodayTwistPairing.TwistH1 (tateCharOfCyclotomic KF.χ) j) :
    TransferCupFormula.resH2 (tateCharOfCyclotomic KF.χ) H (1 + j) (kummerCupChern KF j u y) =
      TransferCupFormula.congrCharH2
        (asTateEq (tateCharOfCyclotomic KE.χ) ((tateCharOfCyclotomic KF.χ).restrict H) hχ) (1 + j)
        (kummerCupChern KE j (extIncl u)
          (TransferCupFormula.congrCharH1
            (asTateEq ((tateCharOfCyclotomic KF.χ).restrict H) (tateCharOfCyclotomic KE.χ)
              (fun h ↦ (hχ h).symm)) j
            (LodayTwistPairing.resH1 (tateCharOfCyclotomic KF.χ) H j y))) := by
  rw [kummerCupChern_apply, kummerCupChern_apply, TransferCupFormula.resH2_cupH1H1,
    TransferCupFormula.congrCharH2_cupH1H1, TransferCupFormula.congrCharH1_congrCharH1,
    TransferCupFormula.congrCharH1_refl]
  congr 2
  change LodayTwistPairing.resH1 (tateCharOfCyclotomic KF.χ) H 1
      (kummerH1EquivTwistH1 KF.χ (KF.kummerClass (Additive.ofMul u))) =
    TransferCupFormula.congrCharH1
      (asTateEq (tateCharOfCyclotomic KE.χ) ((tateCharOfCyclotomic KF.χ).restrict H) hχ) 1
      (kummerH1EquivTwistH1 KE.χ (KE.kummerClass (Additive.ofMul (extIncl u))))
  rw [← KummerUnitClass.resKummerH1_kummerClass_eq H KF KE hχ hζ extIncl hincl u,
    kummerH1EquivTwistH1_resKummerH1 H KF.χ hχ]
/-- **Kummer--Chern Left Projection Formula**: pairing the scalar-extended Kummer class of a base
$S$-unit `u : U_F` with an extension Chern class `y_E` and applying `corH2` equals pairing
`κ_F(u)` with `corH1 y_E`. -/
theorem corH2_kummerCupChern_extIncl_left {G : Type*} [Group G] {H : Subgroup G} {ι : Type*}
    [Fintype ι] (T : LodayTwistPairing.CosetTransversal G H ι) {U_F U_E Ω : Type*}
    [CommGroup U_F] [CommGroup U_E] [CommGroup Ω] [MulDistribMulAction G Ω] {p m : ℕ}
    (KF : KummerUnitClass.AmbientKummerExtension G U_F Ω p m)
    (KE : KummerUnitClass.AmbientKummerExtension H U_E Ω p m)
    (hχ : ∀ h : H, (KE.χ h : ZMod (p ^ m)) = (KF.χ h.1 : ZMod (p ^ m)))
    (hζ : KE.zetaHom = KF.zetaHom)
    (extIncl : U_F →* U_E) (hincl : ∀ u : U_F, KE.incl (extIncl u) = KF.incl u)
    (j : ℤ) (u : U_F) (y_E : LodayTwistPairing.TwistH1 (tateCharOfCyclotomic KE.χ) j) :
    TransferCupFormula.corH2 (tateCharOfCyclotomic KF.χ) T (1 + j)
        (TransferCupFormula.congrCharH2
          (asTateEq (tateCharOfCyclotomic KE.χ) ((tateCharOfCyclotomic KF.χ).restrict H) hχ)
          (1 + j) (kummerCupChern KE j (extIncl u) y_E)) =
      kummerCupChern KF j u
        (LodayTwistPairing.corH1 (tateCharOfCyclotomic KF.χ) T j
          (TransferCupFormula.congrCharH1
            (asTateEq (tateCharOfCyclotomic KE.χ) ((tateCharOfCyclotomic KF.χ).restrict H) hχ) j
            y_E)) := by
  rw [kummerCupChern_apply, kummerCupChern_apply, TransferCupFormula.congrCharH2_cupH1H1]
  have hk : TransferCupFormula.congrCharH1
      (asTateEq (tateCharOfCyclotomic KE.χ) ((tateCharOfCyclotomic KF.χ).restrict H) hχ) 1
      (kummerTwistClass KE (extIncl u)) =
      LodayTwistPairing.resH1 (tateCharOfCyclotomic KF.χ) H 1 (kummerTwistClass KF u) := by
    change TransferCupFormula.congrCharH1
        (asTateEq (tateCharOfCyclotomic KE.χ) ((tateCharOfCyclotomic KF.χ).restrict H) hχ) 1
        (kummerH1EquivTwistH1 KE.χ (KE.kummerClass (Additive.ofMul (extIncl u)))) = _
    rw [← KummerUnitClass.resKummerH1_kummerClass_eq H KF KE hχ hζ extIncl hincl u,
      kummerH1EquivTwistH1_resKummerH1 H KF.χ hχ]
    rfl
  rw [hk, TransferCupFormula.corH2_cupH1H1_resH1_left]
/-- **Kummer--Chern Right Projection Formula (Galois Norm Transfer)**: pairing the Kummer class of
an extension $S$-unit `v : U_E` with a restricted base Chern class `resH1 y_F` and applying
`corH2` equals pairing `galoisNorm (toKummerCosetTransversal T) KF KE v` with `y_F`. -/
theorem corH2_kummerCupChern_galoisNorm_right {G : Type*} [Group G] {H : Subgroup G} {ι : Type*}
    [Fintype ι] (T : LodayTwistPairing.CosetTransversal G H ι) {U_F U_E Ω : Type*}
    [CommGroup U_F] [CommGroup U_E] [CommGroup Ω] [MulDistribMulAction G Ω] {p m : ℕ}
    (KF : KummerUnitClass.KummerRootExtension G U_F Ω p m)
    (KE : KummerUnitClass.AmbientKummerExtension H U_E Ω p m)
    (hχ : ∀ h : H, (KE.χ h : ZMod (p ^ m)) = (KF.χ h.1 : ZMod (p ^ m)))
    (hζ : KE.zetaHom = KF.zetaHom)
    (j : ℤ) (v : U_E) (y_F : LodayTwistPairing.TwistH1 (tateCharOfCyclotomic KF.χ) j) :
    TransferCupFormula.corH2 (tateCharOfCyclotomic KF.χ) T (1 + j)
        (TransferCupFormula.congrCharH2
          (asTateEq (tateCharOfCyclotomic KE.χ) ((tateCharOfCyclotomic KF.χ).restrict H) hχ)
          (1 + j)
          (kummerCupChern KE j v
            (TransferCupFormula.congrCharH1
              (asTateEq ((tateCharOfCyclotomic KF.χ).restrict H) (tateCharOfCyclotomic KE.χ)
                (fun h ↦ (hχ h).symm)) j
              (LodayTwistPairing.resH1 (tateCharOfCyclotomic KF.χ) H j y_F)))) =
      kummerCupChern KF.toAmbientKummerExtension j
        (KummerUnitClass.galoisNorm (toKummerCosetTransversal T) KF KE v) y_F := by
  rw [kummerCupChern_apply, kummerCupChern_apply, TransferCupFormula.congrCharH2_cupH1H1,
    TransferCupFormula.congrCharH1_congrCharH1, TransferCupFormula.congrCharH1_refl,
    TransferCupFormula.corH2_cupH1H1_resH1_right]
  congr 2
  change LodayTwistPairing.corH1 (tateCharOfCyclotomic KF.χ) T 1
      (TransferCupFormula.congrCharH1
        (asTateEq (tateCharOfCyclotomic KE.χ) ((tateCharOfCyclotomic KF.χ).restrict H) hχ) 1
        (kummerH1EquivTwistH1 KE.χ (KE.kummerClass (Additive.ofMul v)))) =
    kummerH1EquivTwistH1 KF.χ
      (KF.kummerClass (Additive.ofMul
        (KummerUnitClass.galoisNorm (toKummerCosetTransversal T) KF KE v)))
  rw [KummerUnitClass.kummerClass_galoisNorm_eq_cor (toKummerCosetTransversal T) KF KE
    hχ hζ v, kummerH1EquivTwistH1_corKummerH1 T KF.χ hχ]
/-- Compatibility of `kummerCupChern` with `LodayTwistPairing.cupZeroOneUnitEquiv`,
`souleTwistTransfer`, and `lodayTwistTransfer`. -/
theorem kummerCupChern_souleTwistTransfer_compat {G : Type*} [Group G] {H : Subgroup G}
    {ι : Type*} [Fintype ι] (T : LodayTwistPairing.CosetTransversal G H ι)
    {U Ω : Type*} [CommGroup U] [CommGroup Ω] [MulDistribMulAction G Ω] {p m : ℕ}
    (K : KummerUnitClass.AmbientKummerExtension G U Ω p m)
    (hH : H ≤ (tateCharOfCyclotomic K.χ).ker) (j : ℤ) (u : U)
    (κ : LodayTwistPairing.TwistH1 ((tateCharOfCyclotomic K.χ).restrict H) 1) :
    kummerCupChern K j u
        (LodayTwistPairing.souleTwistTransfer (tateCharOfCyclotomic K.χ) T hH j κ) =
      TransferCupFormula.corH2 (tateCharOfCyclotomic K.χ) T (1 + j)
        (LodayTwistPairing.cupH1H1 ((tateCharOfCyclotomic K.χ).restrict H) 1 j
          (LodayTwistPairing.resH1 (tateCharOfCyclotomic K.χ) H 1 (kummerTwistClass K u))
          (LodayTwistPairing.congrWeightH1 ((tateCharOfCyclotomic K.χ).restrict H) (by omega)
            (LodayTwistPairing.cupZeroOneUnitEquiv ((tateCharOfCyclotomic K.χ).restrict H) 1
              (LodayTwistPairing.cyclotomicOrientation (tateCharOfCyclotomic K.χ) hH (j - 1))
              isUnit_one κ))) ∧
      LodayTwistPairing.lodayTwistTransfer (tateCharOfCyclotomic K.χ) T j
          (LodayTwistPairing.cyclotomicOrientation (tateCharOfCyclotomic K.χ) hH (j - 1)) κ =
        LodayTwistPairing.souleTwistTransfer (tateCharOfCyclotomic K.χ) T hH j κ := by
  refine ⟨?_,
    LodayTwistPairing.lodayTwistTransfer_orientation (tateCharOfCyclotomic K.χ) T hH j κ⟩
  rw [TransferCupFormula.corH2_cupH1H1_resH1_left]
  rfl

/-- Projective mod-$p^m$ Kummer--Chern pairing tower coupling a $p$-adic Kummer unit tower with a
Soulé `ChernLevelTower` and compatible weight-`j` cohomology frame. -/
structure KummerChernPairing (G U K : Type*) (Ω : ℕ → Type*) [Group G] [CommGroup U]
    [AddCommGroup K] [∀ m, CommGroup (Ω m)] [∀ m, MulDistribMulAction G (Ω m)]
    (p d : ℕ) (j : ℤ) where
  /-- Underlying projective $p$-adic Kummer unit tower. -/
  kummerTower : KummerUnitClass.KummerTower G U Ω p
  /-- Underlying Soulé mod-$p^m$ Chern level tower on `K`. -/
  chernTower : SouleChernTower.ChernLevelTower K p d
  /-- Projective frame of weight-`j` cohomology basis classes at each precision level `m`. -/
  chernFrame : ∀ m : ℕ,
    Fin d → LodayTwistPairing.TwistH1 (tateCharOfCyclotomic (kummerTower.extAt m).χ) j
  /-- Mod-$p^m$ transition compatibility of `chernFrame` across `m ≤ m'`. -/
  chernFrame_compat : ∀ {m m' : ℕ} (hm : m ≤ m') (r : Fin d),
    TransferCupFormula.congrCharH1
      (asTateEq
        ((tateCharOfCyclotomic (kummerTower.extAt m').χ).mapRing (KummerUnitClass.zmodReduce p hm))
        (tateCharOfCyclotomic (kummerTower.extAt m).χ) (fun g ↦ kummerTower.compat_χ hm g)) j
      (LodayTwistPairing.mapRingH1 (tateCharOfCyclotomic (kummerTower.extAt m').χ)
        (KummerUnitClass.zmodReduce p hm) j (chernFrame m' r)) = chernFrame m r

namespace KummerChernPairing
variable {G U K : Type*} {Ω : ℕ → Type*} [Group G] [CommGroup U] [AddCommGroup K]
  [∀ m, CommGroup (Ω m)] [∀ m, MulDistribMulAction G (Ω m)] {p d : ℕ} {j : ℤ}
/-- Assembled level-`m` weight-`j` Chern homomorphism `K →+ TwistH1 ... j`. -/
def chernClassAt (P : KummerChernPairing G U K Ω p d j) (m : ℕ) :
    K →+ LodayTwistPairing.TwistH1 (tateCharOfCyclotomic (P.kummerTower.extAt m).χ) j where
  toFun x := ∑ r : Fin d, P.chernTower.chernMod m x r • P.chernFrame m r
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
/-- Level-`m` bilinear Loday--Soulé pairing `Additive U →+ K →+ TwistH2 ... (1 + j)`. -/
noncomputable def pairAt (P : KummerChernPairing G U K Ω p d j) (m : ℕ) :
    Additive U →+ K →+
      LodayTwistPairing.TwistH2 (tateCharOfCyclotomic (P.kummerTower.extAt m).χ) (1 + j) where
  toFun u :=
    { toFun := fun x ↦
        LodayTwistPairing.cupH1H1 (tateCharOfCyclotomic (P.kummerTower.extAt m).χ) 1 j
          (kummerH1EquivTwistH1 (P.kummerTower.extAt m).χ
            ((KummerUnitClass.padicKummerMap P.kummerTower u).level m))
          (P.chernClassAt m x)
      map_zero' := by simp [map_zero]
      map_add' := fun x y ↦ by simp [map_add] }
  map_zero' := AddMonoidHom.ext fun _ ↦ by simp [map_zero]
  map_add' u v := AddMonoidHom.ext fun _ ↦ by simp [map_add]
@[scoped simp]
theorem pairAt_ofMul_apply (P : KummerChernPairing G U K Ω p d j) (m : ℕ) (u : U) (x : K) :
    P.pairAt m (Additive.ofMul u) x =
      kummerCupChern (P.kummerTower.extAt m).toAmbientKummerExtension j u (P.chernClassAt m x) :=
  rfl
/-- Mod-$p^m$ tower transition compatibility of `P.pairAt` across `m ≤ m'`. -/
theorem pairAt_tower_compat (P : KummerChernPairing G U K Ω p d j) {m m' : ℕ} (hm : m ≤ m')
    (u : Additive U) (x : K) :
    TransferCupFormula.congrCharH2
      (asTateEq
        ((tateCharOfCyclotomic (P.kummerTower.extAt m').χ).mapRing
          (KummerUnitClass.zmodReduce p hm))
        (tateCharOfCyclotomic (P.kummerTower.extAt m).χ) (fun g ↦ P.kummerTower.compat_χ hm g))
      (1 + j)
      (LodayTwistPairing.mapRingH2 (tateCharOfCyclotomic (P.kummerTower.extAt m').χ)
        (KummerUnitClass.zmodReduce p hm) (1 + j) (P.pairAt m' u x)) = P.pairAt m u x := by
  change TransferCupFormula.congrCharH2
      (asTateEq
        ((tateCharOfCyclotomic (P.kummerTower.extAt m').χ).mapRing
          (KummerUnitClass.zmodReduce p hm))
        (tateCharOfCyclotomic (P.kummerTower.extAt m).χ) (fun g ↦ P.kummerTower.compat_χ hm g))
      (1 + j)
      (LodayTwistPairing.mapRingH2 (tateCharOfCyclotomic (P.kummerTower.extAt m').χ)
        (KummerUnitClass.zmodReduce p hm) (1 + j)
        (LodayTwistPairing.cupH1H1 (tateCharOfCyclotomic (P.kummerTower.extAt m').χ) 1 j
          (kummerH1EquivTwistH1 (P.kummerTower.extAt m').χ
            ((KummerUnitClass.padicKummerMap P.kummerTower u).level m'))
          (∑ r : Fin d, P.chernTower.chernMod m' x r • P.chernFrame m' r))) =
    LodayTwistPairing.cupH1H1 (tateCharOfCyclotomic (P.kummerTower.extAt m).χ) 1 j
      (kummerH1EquivTwistH1 (P.kummerTower.extAt m).χ
        ((KummerUnitClass.padicKummerMap P.kummerTower u).level m))
      (∑ r : Fin d, P.chernTower.chernMod m x r • P.chernFrame m r)
  rw [LodayTwistPairing.mapRingH2_cupH1H1, TransferCupFormula.congrCharH2_cupH1H1,
    ← (KummerUnitClass.padicKummerMap P.kummerTower u).compat hm,
    kummerH1EquivTwistH1_reduceKummerH1 hm (P.kummerTower.extAt m').χ
      (fun g ↦ P.kummerTower.compat_χ hm g)]
  congr 1
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.map_smulₛₗ, LinearEquiv.map_smul, P.chernFrame_compat hm r]
  exact congrArg (· • P.chernFrame m r) (P.chernTower.compat_le hm x r)
end KummerChernPairing
end KummerChernCupPairing

/-! ### Section 4: Concrete `0`-Axiom Ground Producers ($p = 3, 5$) and Sharpness Counterexamples -/
section ConcreteProducersAndSharpness
/-- Scoped `Fact (Nat.Prime 5)` instance for concrete $5$-adic ground producers. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
/-- Helper scaling `AddMonoidHom` `v ↦ k • v` on any additive commutative group. -/
def scaleAddHom {A : Type*} [AddCommGroup A] (k : ℕ) : A →+ A :=
  ⟨⟨fun v ↦ k • v, nsmul_zero k⟩, fun x y ↦ smul_add k x y⟩
@[scoped simp]
theorem scaleAddHom_apply {A : Type*} [AddCommGroup A] (k : ℕ) (v : A) :
    scaleAddHom k v = k • v := rfl
/-- Parametric endomorphism `TransferChernHom` scaling by `r` on restriction and `c` on transfer. -/
def mkEndoTransfer (p : ℕ) (T : SouleChernTower.ChernLevelTower (Fin 2 → ℤ) p 2)
    (r c : ℕ) : TransferChernHom (Fin 2 → ℤ) (Fin 2 → ℤ) p 2 (r * c) where
  baseTower := T
  extTower := T
  resAlg := scaleAddHom r
  resLevel _ := scaleAddHom r
  resLevel_compat hle v j := map_nsmul (ZMod.castHom (pow_dvd_pow p hle) _) r (v j)
  chernMod_resAlg _ x := map_nsmul _ r x
  normAlg := scaleAddHom c
  corLevel _ := scaleAddHom c
  corLevel_compat hle w j := map_nsmul (ZMod.castHom (pow_dvd_pow p hle) _) c (w j)
  chernMod_normAlg _ y := map_nsmul _ c y
  normAlg_resAlg x := by
    change c • r • x = (r * c) • x
    exact (mul_nsmul x r c).symm
  corLevel_resLevel _ v := by
    change c • r • v = (r * c) • v
    exact (mul_nsmul v r c).symm
/-- First concrete `0`-axiom `RestrictionChernHom` producer ($p = 3$). -/
def shearRestrictionChernMod3 : RestrictionChernHom (Fin 2 → ℤ) (Fin 2 → ℤ) 3 2 :=
  (mkEndoTransfer 3 SouleChernTower.souleShearTowerMod3 2 1).toRestrictionChernHom
/-- Second concrete `0`-axiom `RestrictionChernHom` producer ($p = 5$). -/
def quarticRestrictionChernMod5 : RestrictionChernHom (Fin 2 → ℤ) (Fin 2 → ℤ) 5 2 :=
  (mkEndoTransfer 5 SouleChernTower.souleNonUnimodularTowerMod5 4 1).toRestrictionChernHom
/-- First concrete `0`-axiom `TransferChernHom` producer ($p = 3$, prime-to-$3$ degree `2`). -/
def indexTwoShearTransferMod3 :
    TransferChernHom (Fin 2 → ℤ) ((Fin 2 → ℤ) × (Fin 2 → ℤ)) 3 2 2 where
  baseTower := SouleChernTower.souleShearTowerMod3
  extTower :=
    SouleChernTower.souleShearTowerMod3.compAddMonoidHom (AddMonoidHom.fst _ _) +
      SouleChernTower.souleShearTowerMod3.compAddMonoidHom (AddMonoidHom.snd _ _)
  resAlg := ⟨⟨fun x ↦ (x, x), rfl⟩, fun _ _ ↦ rfl⟩
  resLevel _ := scaleAddHom 2
  resLevel_compat hle v j := map_nsmul (ZMod.castHom (pow_dvd_pow 3 hle) _) 2 (v j)
  chernMod_resAlg m x := funext fun j ↦ by
    rw [SouleChernTower.ChernLevelTower.add_chernMod,
      SouleChernTower.ChernLevelTower.compAddMonoidHom_chernMod,
      SouleChernTower.ChernLevelTower.compAddMonoidHom_chernMod]
    change SouleChernTower.souleShearTowerMod3.chernMod m x j +
        SouleChernTower.souleShearTowerMod3.chernMod m x j =
      ((2 : ℕ) • SouleChernTower.souleShearTowerMod3.chernMod m x) j
    rw [two_nsmul, Pi.add_apply]
  normAlg := AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _
  corLevel m := AddMonoidHom.id (Fin 2 → ZMod (3 ^ m))
  corLevel_compat _ _ _ := rfl
  chernMod_normAlg m y := funext fun j ↦ by
    rw [AddMonoidHom.id_apply, SouleChernTower.ChernLevelTower.add_chernMod,
      SouleChernTower.ChernLevelTower.compAddMonoidHom_chernMod,
      SouleChernTower.ChernLevelTower.compAddMonoidHom_chernMod]
    change SouleChernTower.souleShearTowerMod3.chernMod m (y.1 + y.2) j = _
    rw [map_add, Pi.add_apply]
    rfl
  normAlg_resAlg x := (two_nsmul x).symm
  corLevel_resLevel _ _ := rfl
/-- Second concrete `0`-axiom `TransferChernHom` producer ($p = 5$, prime-to-$5$ degree `4`). -/
def indexFourTransferMod5 : TransferChernHom (Fin 2 → ℤ) (Fin 2 → ℤ) 5 2 4 :=
  mkEndoTransfer 5 SouleChernTower.souleNonUnimodularTowerMod5 2 2

private lemma shearMod3_e0 (m : ℕ) :
    SouleChernTower.souleShearTowerMod3.chernMod m (Pi.single 0 1) 0 = (1 : ZMod (3 ^ m)) := by
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  have hp0 : e0 0 = 1 := by simp [e0]
  have hp1 : e0 1 = 0 := by decide
  change ∑ b : Fin 2, (SouleChernTower.shearMat3 0 b : ZMod (3 ^ m)) * (e0 b : ZMod (3 ^ m)) = 1
  rw [Fin.sum_univ_two, hp0, hp1]
  have hs00 : SouleChernTower.shearMat3 0 0 = 1 := rfl
  rw [hs00, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero]

private lemma nonUnimodMod5_e0 (m : ℕ) :
    SouleChernTower.souleNonUnimodularTowerMod5.chernMod m (Pi.single 0 1) 0 =
      (2 : ZMod (5 ^ m)) := by
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  have hp0 : e0 0 = 1 := by simp [e0]
  have hp1 : e0 1 = 0 := by decide
  change ∑ b : Fin 2,
    (SouleChernTower.nonUnimodularMat5 0 b : ZMod (5 ^ m)) * (e0 b : ZMod (5 ^ m)) = 2
  rw [Fin.sum_univ_two, hp0, hp1]
  have hs00 : SouleChernTower.nonUnimodularMat5 0 0 = 2 := rfl
  rw [hs00, Int.cast_ofNat, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero]

/-- Non-vanishing, split-injective completion, and Chern-character compatibility of the concrete
`RestrictionChernHom` and `TransferChernHom` producers at $p = 3$ and $p = 5$. -/
theorem concrete_restriction_and_transfer_nontrivial :
    let h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
    shearRestrictionChernMod3.extTower.chernMod 1
        (shearRestrictionChernMod3.resAlg (Pi.single 0 1)) 0 ≠ 0 ∧
      quarticRestrictionChernMod5.extTower.chernMod 1
        (quarticRestrictionChernMod5.resAlg (Pi.single 0 1)) 0 ≠ 0 ∧
      Function.Injective indexTwoShearTransferMod3.completedResMap ∧
      Function.Injective
        (@RestrictionChernHom.completedResMap _ _ _ _ 5 2 h5
          indexFourTransferMod5.toRestrictionChernHom) ∧
      SouleChernTower.integralChernCharMod3Weight2.chernCharMap
          (shearRestrictionChernMod3.resAlg (Pi.single 0 1)) =
        shearRestrictionChernMod3.completedResMap
          (SouleChernTower.integralChernCharMod3Weight2.chernCharMap (Pi.single 0 1)) ∧
      (@SouleChernTower.IntegralChernCharacter.chernCharMap (Fin 2 → ℤ) _ 5 4 2 h5
          SouleChernTower.integralChernCharMod5Weight4)
          (indexFourTransferMod5.normAlg (Pi.single 0 1)) =
        (@TransferChernHom.completedCorMap _ _ _ _ 5 2 4 h5 indexFourTransferMod5)
          ((@SouleChernTower.IntegralChernCharacter.chernCharMap (Fin 2 → ℤ) _ 5 4 2 h5
            SouleChernTower.integralChernCharMod5Weight4) (Pi.single 0 1)) := by
  refine ⟨?_, ?_, (indexTwoShearTransferMod3.normalizedCompletedCorMap_splitting (by decide)).2.1,
    (@TransferChernHom.normalizedCompletedCorMap_splitting _ _ _ _ 5 2 4
      SouleChernTower.fact_prime_five indexFourTransferMod5 (by decide)).2.1,
    shearRestrictionChernMod3.chernCharMap_resAlg
      SouleChernTower.integralChernCharMod3Weight2
      SouleChernTower.integralChernCharMod3Weight2 rfl rfl (Pi.single 0 1),
    @TransferChernHom.chernCharMap_normAlg _ _ _ _ 5 2 4 SouleChernTower.fact_prime_five 4
      indexFourTransferMod5 SouleChernTower.integralChernCharMod5Weight4
      SouleChernTower.integralChernCharMod5Weight4 rfl rfl (Pi.single 0 1)⟩
  · rw [shearRestrictionChernMod3.chernMod_resAlg 1]
    change ((2 : ℕ) • SouleChernTower.souleShearTowerMod3.chernMod 1 (Pi.single 0 1) 0) ≠ 0
    rw [shearMod3_e0 1]
    decide
  · rw [quarticRestrictionChernMod5.chernMod_resAlg 1]
    change ((4 : ℕ) •
      SouleChernTower.souleNonUnimodularTowerMod5.chernMod 1 (Pi.single 0 1) 0) ≠ 0
    rw [nonUnimodMod5_e0 1]
    decide
/-- Multiplicative root group equipping an $H$-module `Ω` with the pullback action along `π`. -/
@[scoped ext]
structure PullbackRootGroup {G H : Type*} [Group G] [Group H] (π : G →* H) (Ω : Type*) where
  /-- Underlying element of `Ω`. -/
  val : Ω
namespace PullbackRootGroup
section Instances
variable {G H Ω : Type*} [Group G] [Group H] [CommGroup Ω] [MulDistribMulAction H Ω] {π : G →* H}
/-- Commutative group structure on `PullbackRootGroup π Ω`. -/
scoped instance instCommGroup : CommGroup (PullbackRootGroup π Ω) where
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc a b c := PullbackRootGroup.ext (mul_assoc a.val b.val c.val)
  one_mul a := PullbackRootGroup.ext (one_mul a.val)
  mul_one a := PullbackRootGroup.ext (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := PullbackRootGroup.ext (pow_zero a.val)
  npow_succ n a := PullbackRootGroup.ext (pow_succ a.val n)
  inv_mul_cancel a := PullbackRootGroup.ext (inv_mul_cancel a.val)
  mul_comm a b := PullbackRootGroup.ext (mul_comm a.val b.val)
/-- Pullback scalar action of `G` on `PullbackRootGroup π Ω` via `π`. -/
scoped instance instSMul : SMul G (PullbackRootGroup π Ω) := ⟨fun g w ↦ ⟨(π g) • w.val⟩⟩
/-- Multiplicative distributive `G`-action on `PullbackRootGroup π Ω` via `π`. -/
scoped instance instMulDistribMulAction : MulDistribMulAction G (PullbackRootGroup π Ω) where
  one_smul w := PullbackRootGroup.ext ((congrArg (· • w.val) (map_one π)).trans (one_smul H w.val))
  mul_smul g₁ g₂ w := PullbackRootGroup.ext
    ((congrArg (· • w.val) (map_mul π g₁ g₂)).trans (mul_smul (π g₁) (π g₂) w.val))
  smul_mul g w₁ w₂ := PullbackRootGroup.ext (smul_mul' (π g) w₁.val w₂.val)
  smul_one g := PullbackRootGroup.ext (smul_one (π g))
end Instances
end PullbackRootGroup
open scoped PullbackRootGroup
/-- Pullback of a `KummerUnitClass.KummerTower H U Ω p` along a surjective `π : G →* H`. -/
def pullbackKummerTower {G H U : Type*} {Ω : ℕ → Type*} [Group G] [Group H] [CommGroup U]
    [∀ m, CommGroup (Ω m)] [∀ m, MulDistribMulAction H (Ω m)] {p : ℕ}
    (π : G →* H) (hsurj : Function.Surjective π)
    (T : KummerUnitClass.KummerTower H U Ω p) :
    KummerUnitClass.KummerTower G U (fun m ↦ PullbackRootGroup π (Ω m)) p where
  p_pos := T.p_pos
  extAt m :=
    { incl := ⟨⟨fun u ↦ ⟨(T.extAt m).incl u⟩, PullbackRootGroup.ext (map_one _)⟩,
        fun u v ↦ PullbackRootGroup.ext (map_mul _ u v)⟩
      incl_injective := fun _ _ h ↦ (T.extAt m).incl_injective (congrArg PullbackRootGroup.val h)
      smul_incl := fun g u ↦ PullbackRootGroup.ext ((T.extAt m).smul_incl (π g) u)
      χ := (T.extAt m).χ.comp π
      zetaHom := ⟨⟨fun a ↦ ⟨(T.extAt m).zetaHom a⟩, PullbackRootGroup.ext (map_one _)⟩,
        fun a b ↦ PullbackRootGroup.ext (map_mul _ a b)⟩
      zetaHom_injective := fun _ _ h ↦
        (T.extAt m).zetaHom_injective (congrArg PullbackRootGroup.val h)
      smul_zetaHom := fun g a ↦ PullbackRootGroup.ext ((T.extAt m).smul_zetaHom (π g) a)
      pow_eq_one_iff := fun w ↦ by
        rw [PullbackRootGroup.ext_iff]
        change w.val ^ (p ^ m) = 1 ↔ _
        rw [(T.extAt m).pow_eq_one_iff]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, PullbackRootGroup.ext ha⟩,
          fun ⟨a, ha⟩ ↦ ⟨a, congrArg PullbackRootGroup.val ha⟩⟩
      rootChoice := fun u ↦ ⟨(T.extAt m).rootChoice u⟩
      rootChoice_pow := fun u ↦ PullbackRootGroup.ext ((T.extAt m).rootChoice_pow u)
      mem_range_of_fixed := fun w hw ↦ by
        have hwH : ∀ h : H, h • w.val = w.val := fun h ↦ by
          obtain ⟨g, rfl⟩ := hsurj h
          exact congrArg PullbackRootGroup.val (hw g)
        obtain ⟨u, hu⟩ := (T.extAt m).mem_range_of_fixed w.val hwH
        exact ⟨u, PullbackRootGroup.ext hu⟩ }
  embed hm := ⟨⟨fun w ↦ ⟨T.embed hm w.val⟩, PullbackRootGroup.ext (map_one _)⟩,
    fun x y ↦ PullbackRootGroup.ext (map_mul _ x.val y.val)⟩
  embed_injective hm _ _ h :=
    PullbackRootGroup.ext (T.embed_injective hm (congrArg PullbackRootGroup.val h))
  embed_smul hm g w := PullbackRootGroup.ext (T.embed_smul hm (π g) w.val)
  embed_incl hm u := PullbackRootGroup.ext (T.embed_incl hm u)
  compat_χ hm g := T.compat_χ hm (π g)
  compat_zeta hm a' := PullbackRootGroup.ext (T.compat_zeta hm a')

/-- Dihedral-product Galois group `(ℤ ⋊ ℤˣ) × ℤ` supporting non-zero $H^2$ Kummer--Chern pairings.
-/
abbrev DihedralProdGroup : Type := KummerUnitClass.DihedralKummerGroup × Multiplicative ℤ
/-- First projection `DihedralProdGroup →* DihedralKummerGroup`. -/
def dihedralProdFst : DihedralProdGroup →* KummerUnitClass.DihedralKummerGroup :=
  MonoidHom.fst KummerUnitClass.DihedralKummerGroup (Multiplicative ℤ)
/-- Surjectivity of `dihedralProdFst`. -/
theorem dihedralProdFst_surjective : Function.Surjective dihedralProdFst := fun d ↦ ⟨(d, 1), rfl⟩
/-- First concrete `0`-axiom `PullbackRootGroup` ground element ($p = 3$, non-identity root). -/
def mod3PullbackRootGen :
    PullbackRootGroup dihedralProdFst (KummerUnitClass.MulIntZMod (3 ^ 1)) :=
  ⟨Multiplicative.ofAdd (1, 1)⟩
/-- Second concrete `0`-axiom `PullbackRootGroup` ground element ($p = 5$, non-identity root). -/
def mod5PullbackRootGen :
    PullbackRootGroup dihedralProdFst (KummerUnitClass.MulIntZMod (5 ^ 1)) :=
  ⟨Multiplicative.ofAdd (1, 2)⟩
/-- Every element of `DihedralProdGroup` acts trivially in even Tate weight `2`. -/
theorem dihedralSign_sq_eq_one (p m : ℕ) (g : DihedralProdGroup) :
    (((KummerUnitClass.dihedralCyclotomicChar p m).comp dihedralProdFst g :
      (ZMod (p ^ m))ˣ) ^ (2 : ℤ) : (ZMod (p ^ m))ˣ) = 1 := by
  apply Units.ext
  change (((g.1.sign : ℤ) : ZMod (p ^ m)) ^ (2 : ℕ)) = 1
  have hsq : (g.1.sign : ℤ) ^ (2 : ℕ) = 1 := by
    rcases Int.units_eq_one_or g.1.sign with h | h
    · rw [h]
      rfl
    · rw [h]
      rfl
  rw [← Int.cast_pow, hsq, Int.cast_one]
/-- Weight-`2` `TwistOneCocycle` `(d, z) ↦ (z : ZMod (p ^ m))` on `DihedralProdGroup`. -/
def dihedralProdSndCocycle (p m : ℕ) :
    LodayTwistPairing.TwistOneCocycle
      (tateCharOfCyclotomic ((KummerUnitClass.dihedralCyclotomicChar p m).comp dihedralProdFst))
      2 :=
  ⟨fun g ↦ ((Multiplicative.toAdd g.2 : ℤ) : ZMod (p ^ m)), fun g₁ g₂ ↦ by
    dsimp only
    change ((Multiplicative.toAdd (g₁.2 * g₂.2) : ℤ) : ZMod (p ^ m)) =
      ((Multiplicative.toAdd g₁.2 : ℤ) : ZMod (p ^ m)) +
        (((KummerUnitClass.dihedralCyclotomicChar p m).comp dihedralProdFst g₁ ^ (2 : ℤ) :
          (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * ((Multiplicative.toAdd g₂.2 : ℤ) : ZMod (p ^ m))
    rw [dihedralSign_sq_eq_one, Units.val_one, one_mul, toAdd_mul, Int.cast_add]⟩
/-- Parametric constructor coupling `KummerUnitClass.dihedralKummerTower` at odd `p > 1` with a
rank-`2` `SouleChernTower.ChernLevelTower`. -/
def mkDihedralKummerChernPairing (p : ℕ) (hp_gt : 1 < p) (hp_odd : Odd p)
    (C : SouleChernTower.ChernLevelTower (Fin 2 → ℤ) p 2) :
    KummerChernPairing DihedralProdGroup (Multiplicative ℤ) (Fin 2 → ℤ)
      (fun m ↦ PullbackRootGroup dihedralProdFst (KummerUnitClass.MulIntZMod (p ^ m))) p 2 2 where
  kummerTower := pullbackKummerTower dihedralProdFst dihedralProdFst_surjective
    (KummerUnitClass.dihedralKummerTower p hp_gt hp_odd)
  chernTower := C
  chernFrame m r :=
    if r = 0 then LodayTwistPairing.mkTwistH1
      (tateCharOfCyclotomic ((KummerUnitClass.dihedralCyclotomicChar p m).comp dihedralProdFst))
      2 (dihedralProdSndCocycle p m) else 0
  chernFrame_compat {m m'} hm r := by
    by_cases hr : r = 0
    · subst hr
      simp only [↓reduceIte]
      change TransferCupFormula.congrCharH1
          (asTateEq
            ((tateCharOfCyclotomic
              ((KummerUnitClass.dihedralCyclotomicChar p m').comp dihedralProdFst)).mapRing
              (KummerUnitClass.zmodReduce p hm))
            (tateCharOfCyclotomic
              ((KummerUnitClass.dihedralCyclotomicChar p m).comp dihedralProdFst))
            (fun g ↦ (KummerUnitClass.dihedralKummerTower p hp_gt hp_odd).compat_χ hm
              (dihedralProdFst g))) 2
          (LodayTwistPairing.mapRingH1
            (tateCharOfCyclotomic
              ((KummerUnitClass.dihedralCyclotomicChar p m').comp dihedralProdFst))
            (KummerUnitClass.zmodReduce p hm) 2
            (LodayTwistPairing.mkTwistH1
              (tateCharOfCyclotomic
                ((KummerUnitClass.dihedralCyclotomicChar p m').comp dihedralProdFst))
              2 (dihedralProdSndCocycle p m'))) = _
      rw [LodayTwistPairing.mapRingH1_mk, TransferCupFormula.congrCharH1_mk]
      exact congrArg (LodayTwistPairing.mkTwistH1
          (tateCharOfCyclotomic ((KummerUnitClass.dihedralCyclotomicChar p m).comp dihedralProdFst))
          2)
        (Subtype.ext (funext fun g ↦ map_intCast _ (Multiplicative.toAdd g.2)))
    · simp only [hr, ↓reduceIte, map_zero]
/-- First concrete `0`-axiom `KummerChernPairing` producer ($p = 3$). -/
def dihedralKummerChernPairingMod3 :
    KummerChernPairing DihedralProdGroup (Multiplicative ℤ) (Fin 2 → ℤ)
      (fun m ↦ PullbackRootGroup dihedralProdFst (KummerUnitClass.MulIntZMod (3 ^ m))) 3 2 2 :=
  mkDihedralKummerChernPairing 3 (by decide) ⟨1, rfl⟩ SouleChernTower.souleShearTowerMod3
/-- Second concrete `0`-axiom `KummerChernPairing` producer ($p = 5$). -/
def dihedralKummerChernPairingMod5 :
    KummerChernPairing DihedralProdGroup (Multiplicative ℤ) (Fin 2 → ℤ)
      (fun m ↦ PullbackRootGroup dihedralProdFst (KummerUnitClass.MulIntZMod (5 ^ m))) 5 2 2 :=
  mkDihedralKummerChernPairing 5 (by decide) ⟨2, rfl⟩ SouleChernTower.souleNonUnimodularTowerMod5
/-- Parametric commuting-kernel skew evaluation for `mkDihedralKummerChernPairing`. -/
theorem mkDihedralKummerChern_skew_eval (p : ℕ) (hp_gt : 1 < p) (hp_odd : Odd p)
    (C : SouleChernTower.ChernLevelTower (Fin 2 → ℤ) p 2) (m : ℕ) (a : ℤ) (x : Fin 2 → ℤ) :
    let P := mkDihedralKummerChernPairing p hp_gt hp_odd C
    let χ := tateCharOfCyclotomic (P.kummerTower.extAt m).χ
    let u₀ : DihedralProdGroup := (⟨1, 1⟩, 1)
    let v₀ : DihedralProdGroup := (⟨1, 0⟩, Multiplicative.ofAdd 1)
    have hu : u₀ ∈ χ.ker := Units.ext (Int.cast_one : ((1 : ℤ) : ZMod (p ^ m)) = 1)
    have hv : v₀ ∈ χ.ker := Units.ext (Int.cast_one : ((1 : ℤ) : ZMod (p ^ m)) = 1)
    LodayTwistPairing.twoCocycleSkewFunctional χ (1 + 2) hu hv
      (Prod.ext (KummerUnitClass.DihedralKummerGroup.ext rfl rfl) rfl)
      (P.pairAt m (Additive.ofMul (Multiplicative.ofAdd a)) x) =
        C.chernMod m x 0 * (a : ZMod (p ^ m)) := by
  let P := mkDihedralKummerChernPairing p hp_gt hp_odd C
  let χ := tateCharOfCyclotomic (P.kummerTower.extAt m).χ
  let u₀ : DihedralProdGroup := (⟨1, 1⟩, 1)
  let v₀ : DihedralProdGroup := (⟨1, 0⟩, Multiplicative.ofAdd 1)
  have hu : u₀ ∈ χ.ker := Units.ext (Int.cast_one : ((1 : ℤ) : ZMod (p ^ m)) = 1)
  have hv : v₀ ∈ χ.ker := Units.ext (Int.cast_one : ((1 : ℤ) : ZMod (p ^ m)) = 1)
  obtain ⟨c₂, hc_u, hc_v, hch⟩ :
      ∃ c₂ : LodayTwistPairing.TwistOneCocycle χ 2, c₂.1 u₀ = 0 ∧ c₂.1 v₀ = 1 ∧
        P.chernClassAt m x = C.chernMod m x 0 • LodayTwistPairing.mkTwistH1 χ 2 c₂ := by
    refine ⟨dihedralProdSndCocycle p m, Int.cast_zero, Int.cast_one, ?_⟩
    change (∑ r : Fin 2, C.chernMod m x r • P.chernFrame m r) = _
    rw [Fin.sum_univ_two]
    have hf1 : P.chernFrame m 1 = 0 := rfl
    have hf0 : P.chernFrame m 0 =
        LodayTwistPairing.mkTwistH1 χ 2 (dihedralProdSndCocycle p m) := rfl
    rw [hf1, smul_zero, add_zero, hf0]
  change LodayTwistPairing.twoCocycleSkewFunctional χ (1 + 2) hu hv _
      (LodayTwistPairing.cupH1H1 χ 1 2
        (kummerH1EquivTwistH1 (P.kummerTower.extAt m).χ
          ((P.kummerTower.extAt m).kummerClass (Additive.ofMul (Multiplicative.ofAdd a))))
        (P.chernClassAt m x)) = C.chernMod m x 0 * (a : ZMod (p ^ m))
  rw [hch, LinearMap.map_smul, LinearMap.map_smul,
    KummerUnitClass.AmbientKummerExtension.kummerClass_ofMul, kummerH1EquivTwistH1_toKummerH1,
    LodayTwistPairing.cupH1H1_mk, LodayTwistPairing.twoCocycleSkewFunctional_mk,
    LodayTwistPairing.cupOneOne_val_apply, LodayTwistPairing.cupOneOne_val_apply,
    LodayTwistPairing.twistAct_of_mem_ker _ hu, LodayTwistPairing.twistAct_of_mem_ker _ hv]
  have hk_u : ((P.kummerTower.extAt m).kummerCoeff (Multiplicative.ofAdd a) u₀) =
      (a : ZMod (p ^ m)) := by
    rw [(P.kummerTower.extAt m).kummerCoeff_eq_iff]
    refine PullbackRootGroup.ext (Multiplicative.toAdd.injective ?_)
    change (0, (a : ZMod (p ^ m))) = Multiplicative.toAdd
      ((⟨1, 1⟩ : KummerUnitClass.DihedralKummerGroup) •
        Multiplicative.ofAdd (a, (0 : ZMod (p ^ m))) *
        (Multiplicative.ofAdd (a, (0 : ZMod (p ^ m))))⁻¹)
    rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    ext
    · dsimp only [Prod.fst_add, Prod.fst_neg]
      rw [KummerUnitClass.DihedralKummerGroup.toAdd_smul_fst, toAdd_ofAdd]
      ring
    · dsimp only [Prod.snd_add, Prod.snd_neg]
      rw [KummerUnitClass.DihedralKummerGroup.toAdd_smul_snd, toAdd_ofAdd]
      push_cast
      ring
  change C.chernMod m x 0 •
      (((P.kummerTower.extAt m).kummerCoeff (Multiplicative.ofAdd a) u₀) * c₂.1 v₀ -
        ((P.kummerTower.extAt m).kummerCoeff (Multiplicative.ofAdd a) v₀) * c₂.1 u₀) =
    C.chernMod m x 0 * (a : ZMod (p ^ m))
  rw [hk_u, hc_u, hc_v, mul_one, mul_zero, sub_zero, smul_eq_mul]
private lemma mkDihedralKummerChern_pairAt_ne_zero (p : ℕ) (hp_gt : 1 < p) (hp_odd : Odd p)
    (C : SouleChernTower.ChernLevelTower (Fin 2 → ℤ) p 2) (m : ℕ) (a : ℤ) (x : Fin 2 → ℤ)
    (hne : C.chernMod m x 0 * (a : ZMod (p ^ m)) ≠ 0) :
    (mkDihedralKummerChernPairing p hp_gt hp_odd C).pairAt m
      (Additive.ofMul (Multiplicative.ofAdd a)) x ≠ 0 := by
  intro hzero
  have hval := mkDihedralKummerChern_skew_eval p hp_gt hp_odd C m a x
  dsimp only at hval
  rw [hzero, map_zero] at hval
  exact hne hval.symm
/-- Non-vanishing of both `PullbackRootGroup` and `KummerChernPairing` ground producers at $p = 3$
and $p = 5$, together with non-zero restricted universal $\mathrm{GL}_N$ stable Chern classes. -/
theorem concrete_kummerChernPairing_and_universal_nontrivial :
    mod3PullbackRootGen ≠ 1 ∧ mod5PullbackRootGen ≠ 1 ∧
      dihedralKummerChernPairingMod3.pairAt 1
        (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ))) (Pi.single 0 1) ≠ 0 ∧
      dihedralKummerChernPairingMod5.pairAt 1
        (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ))) (Pi.single 0 1) ≠ 0 ∧
      restrictStableChernClass (MonoidHom.id (Multiplicative ℤ))
        UniversalLinearChern.modNineStableChernClass 2
        UniversalLinearChern.shearRepModNine ≠ 0 ∧
      restrictStableChernClass (MonoidHom.id (Multiplicative ℤ))
        UniversalLinearChern.modTwentyFiveStableChernClass 3
        UniversalLinearChern.upperTriRepModTwentyFive ≠ 0 := by
  refine ⟨fun h ↦ absurd (congrArg (fun w ↦ (Multiplicative.toAdd w.val).1) h) (by decide),
    fun h ↦ absurd (congrArg (fun w ↦ (Multiplicative.toAdd w.val).1) h) (by decide),
    mkDihedralKummerChern_pairAt_ne_zero 3 (by decide) ⟨1, rfl⟩
      SouleChernTower.souleShearTowerMod3 1 1 (Pi.single 0 1) (by
        rw [shearMod3_e0 1]
        decide),
    mkDihedralKummerChern_pairAt_ne_zero 5 (by decide) ⟨2, rfl⟩
      SouleChernTower.souleNonUnimodularTowerMod5 1 1 (Pi.single 0 1) (by
        rw [nonUnimodMod5_e0 1]
        decide),
    UniversalLinearChern.concrete_modNine_gl2_chern_properties.2.1,
    UniversalLinearChern.concrete_modTwentyFive_gl3_chern_properties.2.1⟩
/-- Wildly ramified degree-`3` `TransferChernHom` at $p = 3$ (`cor ∘ res = 3 • id`). -/
def wildRamifiedTransferMod3 : TransferChernHom (Fin 2 → ℤ) (Fin 2 → ℤ) 3 2 3 :=
  mkEndoTransfer 3 SouleChernTower.souleShearTowerMod3 1 3
/-- Wildly ramified degree-`5` `TransferChernHom` at $p = 5$ (`cor ∘ res = 5 • id`). -/
def wildRamifiedTransferMod5 : TransferChernHom (Fin 2 → ℤ) (Fin 2 → ℤ) 5 2 5 :=
  mkEndoTransfer 5 SouleChernTower.souleNonUnimodularTowerMod5 1 5
/-- **Sharpness I (Wild Degree-$p$ Ramification / Failure of Prime-to-$p$ Transfer Splitting at
$p = 3$ and $p = 5$)**: When $p \mid [G : H]$ (index `3` at $p = 3$ and index `5` at $p = 5$),
`cor ∘ res = p • id` annihilates non-zero mod-$p$ Kummer and Chern classes, `¬ IsUnit (p : ℤ_[p])`,
and no additive homomorphism can retract `resKummerH1`. -/
theorem sharpness_wild_degree_prime_transfer_failure :
    let x₃ := KummerUnitClass.toKummerH1 (1 : KummerUnitClass.MulZMod 3 →* (ZMod (3 ^ 1))ˣ)
      (KummerUnitClass.homCocycleModThree 1)
    let x₅ := KummerUnitClass.toKummerH1 (1 : KummerUnitClass.MulZMod 5 →* (ZMod (5 ^ 1))ˣ)
      (KummerUnitClass.homCocycleModFive 1)
    x₃ ≠ 0 ∧
      KummerUnitClass.corKummerH1 (χ := 1) (χ_H := 1)
        KummerUnitClass.modThreeTrivialTransversal (fun _ ↦ rfl)
        (KummerUnitClass.resKummerH1 (χ_H := 1) ⊥ (fun _ ↦ rfl) x₃) = 0 ∧
      (¬ ∃ s : KummerUnitClass.KummerH1 (⊥ : Subgroup (KummerUnitClass.MulZMod 3)) 3 1 1 →+
          KummerUnitClass.KummerH1 (KummerUnitClass.MulZMod 3) 3 1 1,
        ∀ z, s (KummerUnitClass.resKummerH1 (χ_H := 1) ⊥ (fun _ ↦ rfl) z) = z) ∧
      x₅ ≠ 0 ∧
      KummerUnitClass.corKummerH1 (χ := 1) (χ_H := 1)
        KummerUnitClass.modFiveTrivialTransversal (fun _ ↦ rfl)
        (KummerUnitClass.resKummerH1 (χ_H := 1) ⊥ (fun _ ↦ rfl) x₅) = 0 ∧
      wildRamifiedTransferMod3.corLevel 1
        (wildRamifiedTransferMod3.resLevel 1
          (wildRamifiedTransferMod3.baseTower.chernMod 1 (Pi.single 0 1))) = 0 ∧
      (¬ IsUnit ((3 : ℕ) : ℤ_[3]) ∧ ¬ @IsUnit ℤ_[5] _ ((5 : ℕ) : ℤ_[5])) := by
  let χ₃ : KummerUnitClass.MulZMod 3 →* (ZMod (3 ^ 1))ˣ := 1
  let χ₅ : KummerUnitClass.MulZMod 5 →* (ZMod (5 ^ 1))ˣ := 1
  let hχ₃ : ∀ h : (⊥ : Subgroup (KummerUnitClass.MulZMod 3)),
      ((1 : (⊥ : Subgroup (KummerUnitClass.MulZMod 3)) →* (ZMod (3 ^ 1))ˣ) h : ZMod (3 ^ 1)) =
        (χ₃ h.1 : ZMod (3 ^ 1)) := fun _ ↦ rfl
  let hχ₅ : ∀ h : (⊥ : Subgroup (KummerUnitClass.MulZMod 5)),
      ((1 : (⊥ : Subgroup (KummerUnitClass.MulZMod 5)) →* (ZMod (5 ^ 1))ˣ) h : ZMod (5 ^ 1)) =
        (χ₅ h.1 : ZMod (5 ^ 1)) := fun _ ↦ rfl
  let x₃ := KummerUnitClass.toKummerH1 χ₃ (KummerUnitClass.homCocycleModThree 1)
  let x₅ := KummerUnitClass.toKummerH1 χ₅ (KummerUnitClass.homCocycleModFive 1)
  have hx_ne : ∀ {p : ℕ} (c : KummerUnitClass.TwistedCocycle (KummerUnitClass.MulZMod p) p 1 1),
      c (Multiplicative.ofAdd 1) ≠ 0 → KummerUnitClass.toKummerH1 1 c ≠ 0 := by
    intro p c hne h0
    rcases (KummerUnitClass.toKummerH1_eq_zero_iff 1 c).mp h0 with ⟨a, ha⟩
    have h1 := congrArg (fun z : KummerUnitClass.TwistedCocycle _ _ _ _ ↦
      z (Multiplicative.ofAdd 1)) ha
    rw [KummerUnitClass.coboundaryCocycle_apply, MonoidHom.one_apply, Units.val_one, sub_self,
      zero_mul] at h1
    exact hne h1.symm
  have hx₃_ne : x₃ ≠ 0 := hx_ne (KummerUnitClass.homCocycleModThree 1) (by decide)
  have hx₅_ne : x₅ ≠ 0 := hx_ne (KummerUnitClass.homCocycleModFive 1) (by decide)
  have hres_x₃_zero : KummerUnitClass.resKummerH1 ⊥ hχ₃ x₃ = 0 := by
    change KummerUnitClass.resKummerH1 ⊥ hχ₃
      (KummerUnitClass.toKummerH1 χ₃ (KummerUnitClass.homCocycleModThree 1)) = 0
    rw [KummerUnitClass.resKummerH1_toKummerH1, KummerUnitClass.toKummerH1_eq_zero_iff]
    refine ⟨0, KummerUnitClass.TwistedCocycle.ext (funext fun h ↦ ?_)⟩
    rw [Subsingleton.elim h 1, KummerUnitClass.coboundaryCocycle_apply, mul_zero,
      KummerUnitClass.TwistedCocycle.map_one]
  refine ⟨hx₃_ne, ?_, ?_, hx₅_ne, ?_, ?_,
    ⟨fun hu ↦ absurd ((isUnit_natCast_padicInt_iff_coprime (p := 3) 3).mp hu) (by decide),
      fun hu ↦ absurd ((@isUnit_natCast_padicInt_iff_coprime 5 SouleChernTower.fact_prime_five 5).mp
        hu) (by decide)⟩⟩
  · rw [KummerUnitClass.corKummerH1_comp_resKummerH1 KummerUnitClass.modThreeTrivialTransversal
      hχ₃ x₃, show Fintype.card (KummerUnitClass.MulZMod 3) = 3 ^ 1 from ZMod.card 3,
      KummerUnitClass.pow_nsmul_kummerH1_eq_zero]
  · rintro ⟨s, hs⟩
    have hcontra := hs x₃
    rw [hres_x₃_zero, map_zero] at hcontra
    exact hx₃_ne hcontra.symm
  · rw [KummerUnitClass.corKummerH1_comp_resKummerH1 KummerUnitClass.modFiveTrivialTransversal
      hχ₅ x₅, show Fintype.card (KummerUnitClass.MulZMod 5) = 5 ^ 1 from ZMod.card 5,
      KummerUnitClass.pow_nsmul_kummerH1_eq_zero]
  · rw [wildRamifiedTransferMod3.corLevel_resLevel 1]
    funext j
    rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, show ((3 : ℕ) : ZMod (3 ^ 1)) = 0 by decide,
      zero_mul]
private lemma mkDihedralKummerChern_noncomm (p : ℕ) (hp_gt : 1 < p) (hp_odd : Odd p)
    (C : SouleChernTower.ChernLevelTower (Fin 2 → ℤ) p 2) (x : Fin 2 → ℤ)
    (hne : C.chernMod 1 x 0 * 1 + C.chernMod 1 x 0 * 1 ≠ 0) :
    let P := mkDihedralKummerChernPairing p hp_gt hp_odd C
    let K := (P.kummerTower.extAt 1).toAmbientKummerExtension
    let c := P.chernClassAt 1 x
    kummerCupChern K 2 (Multiplicative.ofAdd 1) c ≠
      LodayTwistPairing.congrWeightH2 (tateCharOfCyclotomic K.χ) (add_comm 2 1)
        (LodayTwistPairing.cupH1H1 (tateCharOfCyclotomic K.χ) 2 1 c
          (kummerTwistClass K (Multiplicative.ofAdd 1))) := by
  dsimp only
  intro heq
  let P := mkDihedralKummerChernPairing p hp_gt hp_odd C
  have hanti : P.pairAt 1 (Additive.ofMul (Multiplicative.ofAdd 1)) x =
      -P.pairAt 1 (Additive.ofMul (Multiplicative.ofAdd 1)) x := by
    rw [KummerChernPairing.pairAt_ofMul_apply]
    have ha := (kummerCupChern_algebraic_laws (P.kummerTower.extAt 1).toAmbientKummerExtension 2
      (Multiplicative.ofAdd 1) 1 (P.chernClassAt 1 x)).2.2.2
    dsimp only [P] at ha ⊢
    rw [← heq] at ha
    exact ha
  have hsum : P.pairAt 1 (Additive.ofMul (Multiplicative.ofAdd 1)) x +
      P.pairAt 1 (Additive.ofMul (Multiplicative.ofAdd 1)) x = 0 := by
    nth_rw 2 [hanti]
    exact add_neg_cancel _
  let u₀ : DihedralProdGroup := (⟨1, 1⟩, 1)
  let v₀ : DihedralProdGroup := (⟨1, 0⟩, Multiplicative.ofAdd 1)
  have hu : u₀ ∈ (tateCharOfCyclotomic (P.kummerTower.extAt 1).χ).ker :=
    Units.ext (Int.cast_one : ((1 : ℤ) : ZMod (p ^ 1)) = 1)
  have hv : v₀ ∈ (tateCharOfCyclotomic (P.kummerTower.extAt 1).χ).ker :=
    Units.ext (Int.cast_one : ((1 : ℤ) : ZMod (p ^ 1)) = 1)
  have hskew := mkDihedralKummerChern_skew_eval p hp_gt hp_odd C 1 1 x
  dsimp only at hskew
  have h2 := congrArg (LodayTwistPairing.twoCocycleSkewFunctional
    (tateCharOfCyclotomic (P.kummerTower.extAt 1).χ) (1 + 2) hu hv
    (Prod.ext (KummerUnitClass.DihedralKummerGroup.ext rfl rfl) rfl)) hsum
  dsimp only [P] at h2
  rw [map_add, map_zero, hskew, Int.cast_one] at h2
  exact hne h2
/-- **Sharpness II (Graded Non-Commutativity & Exact $p^m$-Torsion Boundary of `KummerChernPairing`
at $p = 3$ and $p = 5$)**: On `dihedralKummerChernPairingMod3` and `dihedralKummerChernPairingMod5`,
`kummerCupChern` is strictly non-commutative (`κ(u) ∪ c ≠ c ∪ κ(u)`), and the $p$-th power unit
`Multiplicative.ofAdd p` vanishes at level `m = 1` (`ZMod p`) yet pairs **non-trivially** at level
`m = 2` (`ZMod (p^2)`). -/
theorem sharpness_dihedral_kummerCupChern_noncomm_and_torsion :
    let K₃ := (dihedralKummerChernPairingMod3.kummerTower.extAt 1).toAmbientKummerExtension
    let c₃ := dihedralKummerChernPairingMod3.chernClassAt 1 (Pi.single 0 1)
    let K₅ := (dihedralKummerChernPairingMod5.kummerTower.extAt 1).toAmbientKummerExtension
    let c₅ := dihedralKummerChernPairingMod5.chernClassAt 1 (Pi.single 0 1)
    let u₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
    kummerCupChern K₃ 2 u₁ c₃ ≠
        LodayTwistPairing.congrWeightH2 (tateCharOfCyclotomic K₃.χ) (add_comm 2 1)
          (LodayTwistPairing.cupH1H1 (tateCharOfCyclotomic K₃.χ) 2 1 c₃
            (kummerTwistClass K₃ u₁)) ∧
      kummerCupChern K₅ 2 u₁ c₅ ≠
        LodayTwistPairing.congrWeightH2 (tateCharOfCyclotomic K₅.χ) (add_comm 2 1)
          (LodayTwistPairing.cupH1H1 (tateCharOfCyclotomic K₅.χ) 2 1 c₅
            (kummerTwistClass K₅ u₁)) ∧
      dihedralKummerChernPairingMod3.pairAt 1 (Additive.ofMul (Multiplicative.ofAdd 3))
          (Pi.single 0 1) = 0 ∧
      dihedralKummerChernPairingMod3.pairAt 2 (Additive.ofMul (Multiplicative.ofAdd 3))
          (Pi.single 0 1) ≠ 0 ∧
      dihedralKummerChernPairingMod5.pairAt 1 (Additive.ofMul (Multiplicative.ofAdd 5))
          (Pi.single 0 1) = 0 ∧
      dihedralKummerChernPairingMod5.pairAt 2 (Additive.ofMul (Multiplicative.ofAdd 5))
          (Pi.single 0 1) ≠ 0 := by
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  refine ⟨mkDihedralKummerChern_noncomm 3 (by decide) ⟨1, rfl⟩
      SouleChernTower.souleShearTowerMod3 e0 (by
        rw [shearMod3_e0 1]
        decide),
    mkDihedralKummerChern_noncomm 5 (by decide) ⟨2, rfl⟩
      SouleChernTower.souleNonUnimodularTowerMod5 e0 (by
        rw [nonUnimodMod5_e0 1]
        decide),
    (kummerCupChern_algebraic_laws
      (dihedralKummerChernPairingMod3.kummerTower.extAt 1).toAmbientKummerExtension 2
      (Multiplicative.ofAdd 1) 1 (dihedralKummerChernPairingMod3.chernClassAt 1 e0)).2.2.1,
    mkDihedralKummerChern_pairAt_ne_zero 3 (by decide) ⟨1, rfl⟩
      SouleChernTower.souleShearTowerMod3 2 3 e0 (by
        rw [shearMod3_e0 2]
        decide),
    (kummerCupChern_algebraic_laws
      (dihedralKummerChernPairingMod5.kummerTower.extAt 1).toAmbientKummerExtension 2
      (Multiplicative.ofAdd 1) 1 (dihedralKummerChernPairingMod5.chernClassAt 1 e0)).2.2.1,
    mkDihedralKummerChern_pairAt_ne_zero 5 (by decide) ⟨2, rfl⟩
      SouleChernTower.souleNonUnimodularTowerMod5 2 5 e0 (by
        rw [nonUnimodMod5_e0 2]
        decide)⟩
end ConcreteProducersAndSharpness
end NumberTheory.AlgebraicKTheory.ChernTransferProduct
