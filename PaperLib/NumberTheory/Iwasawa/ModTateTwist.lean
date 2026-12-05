module

public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Finite-Level Tate Twists, S-Ramified Kummer Cocycle Finiteness, and Coboundary Limits

Building on global $S$-ramified Tate twists, this module defines discrete
finite-level Tate-twist modules `Iwasawa.ModPadicTateTwist`, equivariant reduction and transition
maps, and bilinear twist pairings, proves finiteness of continuous $1$-cocycles and $H^1$ on
`Iwasawa.unramifiedOutsideGaloisGroup F S` for every finite set $S \supseteq S_\ell$, and proves by
compact inverse-limit lifting of coboundary cosets that a continuous $2$-cocycle in
$Z^2_{\mathrm{cont}}(G_{F, S}, \mathbb{Z}_\ell(i))$ whose modulo-$\ell^n$ reductions are all
coboundaries is itself a continuous $2$-coboundary.

## Main declarations

* `Iwasawa.ModPadicTateTwist`, `Iwasawa.ModPadicTateTwist.castHom`,
  `Iwasawa.PadicTateTwist.toModHom`, `Iwasawa.padicTateTwistPairing`,
  `Iwasawa.modPadicTateTwistPairing`, `Iwasawa.toModHom_padicTateTwistPairing`.
* `Iwasawa.primRootTower`, `Iwasawa.primRootTower_pow_ell`, `Iwasawa.apply_primRootTower`,
  `Iwasawa.existsUnique_rootRatioZMod`, `Iwasawa.padicOfZModSeq`,
  `Iwasawa.toZModPow_padicOfZModSeq`, `Iwasawa.continuous_padicOfContinuousZMod`,
  `Iwasawa.fieldRootTower`, `Iwasawa.kummerFieldModLevel`, `Iwasawa.kummerFieldPadicVal`,
  `Iwasawa.kummerFieldCocycle`.
* `Iwasawa.mem_unramifiedOutside_of_pow_eq`, `Iwasawa.finite_Z1_modPadicTateTwist`,
  `Iwasawa.finite_H1_modPadicTateTwist`, `Iwasawa.mem_B2_padicTateTwist_of_forall_mod`.

-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
open scoped AdicCompletionExtension NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa

/-! ### 1. Finite-Level Tate-Twist Coefficients and Bilinear Twist Pairings -/

section ModPadicTateTwist

/-- The discrete modulo-$\ell^n$ Tate twist $(\mathbb{Z} / \ell^n \mathbb{Z})(i)$ attached to a
continuous character $\chi : G \toₜ* \mathbb{Z}_\ell^\times$, level $n \in \mathbb{N}$, and weight
$i \in \mathbb{Z}$. -/
@[scoped ext]
structure ModPadicTateTwist {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (i : ℤ) : Type where
  /-- Underlying residue class in `ZMod (ℓ ^ n)`. -/
  val : ZMod (ℓ ^ n)

namespace ModPadicTateTwist

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (i : ℤ)

/-- Additive commutative group structure on `ModPadicTateTwist χ n i`. -/
scoped instance instAddCommGroup : AddCommGroup (ModPadicTateTwist χ n i) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[scoped simp] theorem val_zero : (0 : ModPadicTateTwist χ n i).val = 0 := rfl

@[scoped simp] theorem val_add (x y : ModPadicTateTwist χ n i) : (x + y).val = x.val + y.val := rfl

@[scoped simp] theorem val_neg (x : ModPadicTateTwist χ n i) : (-x).val = -x.val := rfl

@[scoped simp] theorem val_sub (x y : ModPadicTateTwist χ n i) : (x - y).val = x.val - y.val := rfl

@[scoped simp]
theorem val_nsmul (k : ℕ) (x : ModPadicTateTwist χ n i) : (k • x).val = k • x.val :=
  map_nsmul (⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ : ModPadicTateTwist χ n i →+ ZMod (ℓ ^ n)) k x

@[scoped simp]
theorem val_zsmul (k : ℤ) (x : ModPadicTateTwist χ n i) : (k • x).val = k • x.val :=
  map_zsmul (⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ : ModPadicTateTwist χ n i →+ ZMod (ℓ ^ n)) k x

/-- `ℓ ^ n` annihilates `ModPadicTateTwist χ n i`. -/
@[scoped simp]
theorem pow_nsmul_eq_zero (x : ModPadicTateTwist χ n i) : (ℓ ^ n) • x = 0 := by
  ext1
  rw [val_nsmul, val_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Discrete topology on `ModPadicTateTwist χ n i`. -/
scoped instance instTopologicalSpace : TopologicalSpace (ModPadicTateTwist χ n i) := ⊥

/-- Discrete-topology witness on `ModPadicTateTwist χ n i`. -/
scoped instance instDiscreteTopology : DiscreteTopology (ModPadicTateTwist χ n i) := ⟨rfl⟩

/-- Topological additive group structure on `ModPadicTateTwist χ n i`. -/
scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ModPadicTateTwist χ n i) := ⟨⟩

/-- Finiteness of `ModPadicTateTwist χ n i`. -/
scoped instance instFinite : Finite (ModPadicTateTwist χ n i) := by
  have h_inst1 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  exact Finite.of_equiv (ZMod (ℓ ^ n)) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Subsingleton witness at level `n = 0`. -/
scoped instance instSubsingletonZero : Subsingleton (ModPadicTateTwist χ 0 i) := by
  have h_inst2 : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero ℓ)
  exact ⟨fun x y ↦ ModPadicTateTwist.ext (Subsingleton.elim x.val y.val)⟩

/-- Twisted scalar action $g \cdot x = (\chi(g)^i \bmod \ell^n) x$ on `ModPadicTateTwist χ n i`. -/
scoped instance instSMul : SMul G (ModPadicTateTwist χ n i) where
  smul g x := ⟨(((χ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) * x.val⟩

@[scoped simp]
theorem val_smul (g : G) (x : ModPadicTateTwist χ n i) :
    (g • x).val = (((χ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) * x.val := rfl

/-- Distributive multiplicative action of `G` on `ModPadicTateTwist χ n i`. -/
scoped instance instDistribMulAction : DistribMulAction G (ModPadicTateTwist χ n i) where
  one_smul x := ModPadicTateTwist.ext (by simp)
  mul_smul g h x := ModPadicTateTwist.ext (by
    simp [map_mul, (Commute.all (χ g) (χ h)).mul_zpow i, mul_assoc])
  smul_zero g := ModPadicTateTwist.ext (by simp)
  smul_add g x y := ModPadicTateTwist.ext (by simp [mul_add])

/-- Continuity of the twisted `G`-action on discrete `ModPadicTateTwist χ n i`. -/
scoped instance instContinuousSMul : ContinuousSMul G (ModPadicTateTwist χ n i) where
  continuous_smul := by
    have hscalar : Continuous (fun g : G ↦ (((χ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n)) :=
      (PadicInt.continuous_toZModPow n).comp
        (Units.continuous_val.comp ((continuous_zpow i).comp χ.continuous))
    exact (continuous_of_discreteTopology
      (f := fun p : ZMod (ℓ ^ n) × ModPadicTateTwist χ n i ↦
        (⟨p.1 * p.2.val⟩ : ModPadicTateTwist χ n i))).comp
      ((hscalar.comp continuous_fst).prodMk continuous_snd)

/-- Equivariant level-transition homomorphism
$(\mathbb{Z} / \ell^n \mathbb{Z})(i) \to (\mathbb{Z} / \ell^m \mathbb{Z})(i)$ for $m \le n$. -/
@[expose]
def castHom {m n : ℕ} (hmn : m ≤ n) :
    ModPadicTateTwist χ n i →+[G] ModPadicTateTwist χ m i where
  toFun x := ⟨ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m)) x.val⟩
  map_smul' g x := ModPadicTateTwist.ext (by
    simp only [val_smul, map_mul, MonoidHom.id_apply]
    have hcast := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n hmn)
      ((χ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    simpa using congrArg (· * ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m)) x.val) hcast)
  map_zero' := ModPadicTateTwist.ext (map_zero _)
  map_add' x y := ModPadicTateTwist.ext (map_add _ x.val y.val)

/-- Evaluation of `ModPadicTateTwist.castHom`. -/
@[scoped simp]
theorem val_castHom {m n : ℕ} (hmn : m ≤ n) (x : ModPadicTateTwist χ n i) :
    (castHom χ i hmn x).val = ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m)) x.val := rfl

end ModPadicTateTwist

attribute [scoped instance] ModPadicTateTwist.instAddCommGroup
  ModPadicTateTwist.instTopologicalSpace ModPadicTateTwist.instDiscreteTopology
  ModPadicTateTwist.instIsTopologicalAddGroup ModPadicTateTwist.instFinite
  ModPadicTateTwist.instSubsingletonZero ModPadicTateTwist.instSMul
  ModPadicTateTwist.instDistribMulAction ModPadicTateTwist.instContinuousSMul
attribute [scoped simp] ModPadicTateTwist.val_zero ModPadicTateTwist.val_add
  ModPadicTateTwist.val_neg ModPadicTateTwist.val_sub ModPadicTateTwist.val_nsmul
  ModPadicTateTwist.val_zsmul ModPadicTateTwist.pow_nsmul_eq_zero ModPadicTateTwist.val_smul
  ModPadicTateTwist.val_castHom

/-- Continuous `G`-equivariant reduction homomorphism
$\mathbb{Z}_\ell(i) \to (\mathbb{Z} / \ell^n \mathbb{Z})(i)$. -/
@[expose]
def PadicTateTwist.toModHom {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (i : ℤ) :
    PadicTateTwist χ i →+[G] ModPadicTateTwist χ n i where
  toFun x := ⟨x.val.toZModPow n⟩
  map_smul' g x := ModPadicTateTwist.ext (by simp)
  map_zero' := ModPadicTateTwist.ext (map_zero _)
  map_add' x y := ModPadicTateTwist.ext (map_add _ x.val y.val)

/-- Evaluation of `PadicTateTwist.toModHom`. -/
@[scoped simp]
theorem PadicTateTwist.val_toModHom {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (i : ℤ) (x : PadicTateTwist χ i) :
    (PadicTateTwist.toModHom χ n i x).val = x.val.toZModPow n := rfl

attribute [scoped simp] PadicTateTwist.val_toModHom

/-- Continuity of `PadicTateTwist.toModHom`. -/
theorem PadicTateTwist.continuous_toModHom {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (i : ℤ) :
    Continuous (PadicTateTwist.toModHom χ n i) :=
  (continuous_of_discreteTopology (f := ModPadicTateTwist.mk)).comp
    ((PadicInt.continuous_toZModPow n).comp continuous_induced_dom)

/-- Compatibility of `PadicTateTwist.toModHom` with `ModPadicTateTwist.castHom`. -/
theorem PadicTateTwist.castHom_toModHom {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) {m n : ℕ} (hmn : m ≤ n) (i : ℤ)
    (x : PadicTateTwist χ i) :
    ModPadicTateTwist.castHom χ i hmn (PadicTateTwist.toModHom χ n i x) =
      PadicTateTwist.toModHom χ m i x := by
  ext1
  exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n hmn) x.val

/-- Equivariant bilinear twist pairing
$\mathbb{Z}_\ell(i) \times \mathbb{Z}_\ell(j) \to \mathbb{Z}_\ell(i + j)$ given by multiplication
in `ℤ_[ℓ]`. -/
@[expose]
def padicTateTwistPairing {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i j : ℤ) :
    PadicTateTwist χ i →+ PadicTateTwist χ j →+ PadicTateTwist χ (i + j) where
  toFun x :=
    { toFun := fun y ↦ ⟨x.val * y.val⟩
      map_zero' := PadicTateTwist.ext (mul_zero x.val)
      map_add' := fun y₁ y₂ ↦ PadicTateTwist.ext (mul_add x.val y₁.val y₂.val) }
  map_zero' := AddMonoidHom.ext fun y ↦ PadicTateTwist.ext (zero_mul y.val)
  map_add' x₁ x₂ := AddMonoidHom.ext fun y ↦ PadicTateTwist.ext (add_mul x₁.val x₂.val y.val)

/-- Evaluation of `padicTateTwistPairing`. -/
@[scoped simp]
theorem val_padicTateTwistPairing {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i j : ℤ)
    (x : PadicTateTwist χ i) (y : PadicTateTwist χ j) :
    (padicTateTwistPairing χ i j x y).val = x.val * y.val := rfl

/-- Joint continuity of `padicTateTwistPairing`. -/
theorem continuous_padicTateTwistPairing {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i j : ℤ) :
    Continuous (fun p : PadicTateTwist χ i × PadicTateTwist χ j ↦
      padicTateTwistPairing χ i j p.1 p.2) :=
  continuous_induced_rng.mpr <|
    (continuous_induced_dom.comp continuous_fst).mul
      (continuous_induced_dom.comp continuous_snd)

/-- Equivariance of `padicTateTwistPairing`. -/
theorem padicTateTwistPairing_smul {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i j : ℤ) (g : G)
    (x : PadicTateTwist χ i) (y : PadicTateTwist χ j) :
    padicTateTwistPairing χ i j (g • x) (g • y) = g • padicTateTwistPairing χ i j x y := by
  ext1
  simp only [val_padicTateTwistPairing, PadicTateTwist.val_smul, zpow_add, Units.val_mul]
  ring

/-- Equivariant finite-level bilinear twist pairing
$(\mathbb{Z} / \ell^n \mathbb{Z})(i) \times (\mathbb{Z} / \ell^n \mathbb{Z})(j) \to
(\mathbb{Z} / \ell^n \mathbb{Z})(i + j)$. -/
@[expose]
def modPadicTateTwistPairing {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (i j : ℤ) :
    ModPadicTateTwist χ n i →+ ModPadicTateTwist χ n j →+ ModPadicTateTwist χ n (i + j) where
  toFun x :=
    { toFun := fun y ↦ ⟨x.val * y.val⟩
      map_zero' := ModPadicTateTwist.ext (mul_zero x.val)
      map_add' := fun y₁ y₂ ↦ ModPadicTateTwist.ext (mul_add x.val y₁.val y₂.val) }
  map_zero' := AddMonoidHom.ext fun y ↦ ModPadicTateTwist.ext (zero_mul y.val)
  map_add' x₁ x₂ := AddMonoidHom.ext fun y ↦ ModPadicTateTwist.ext (add_mul x₁.val x₂.val y.val)

/-- Evaluation of `modPadicTateTwistPairing`. -/
@[scoped simp]
theorem val_modPadicTateTwistPairing {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (i j : ℤ)
    (x : ModPadicTateTwist χ n i) (y : ModPadicTateTwist χ n j) :
    (modPadicTateTwistPairing χ n i j x y).val = x.val * y.val := rfl

/-- Equivariance of `modPadicTateTwistPairing`. -/
theorem modPadicTateTwistPairing_smul {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (i j : ℤ) (g : G)
    (x : ModPadicTateTwist χ n i) (y : ModPadicTateTwist χ n j) :
    modPadicTateTwistPairing χ n i j (g • x) (g • y) =
      g • modPadicTateTwistPairing χ n i j x y := by
  ext1
  simp only [val_modPadicTateTwistPairing, ModPadicTateTwist.val_smul, zpow_add, Units.val_mul,
    map_mul]
  ring

/-- Compatibility of `padicTateTwistPairing` and `modPadicTateTwistPairing` under `toModHom`. -/
theorem toModHom_padicTateTwistPairing {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (i j : ℤ)
    (x : PadicTateTwist χ i) (y : PadicTateTwist χ j) :
    PadicTateTwist.toModHom χ n (i + j) (padicTateTwistPairing χ i j x y) =
      modPadicTateTwistPairing χ n i j
        (PadicTateTwist.toModHom χ n i x) (PadicTateTwist.toModHom χ n j y) := by
  ext1
  simp

/-- Inflation on explicit degree-$1$ continuous cohomology is injective along any surjective
group homomorphism and bijective equivariant coefficient map. -/
theorem explicitMap1_injective_of_surjective_of_bijective
    {G H M N : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
    [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [DistribMulAction H N]
    [ContinuousSMul H N]
    (φ : H →ₜ* G) (hφ : Function.Surjective φ)
    (f : M →+ N) (hf_cont : Continuous f) (hf_bij : Function.Bijective f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    Function.Injective (explicitMap1 G M H N φ f hf_cont hequiv) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
    obtain ⟨n₀, hn₀⟩ := hx
    obtain ⟨m₀, rfl⟩ := hf_bij.2 n₀
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨m₀, fun g ↦ ?_⟩
    obtain ⟨h, rfl⟩ := hφ g
    apply hf_bij.1
    rw [map_sub, hequiv]
    exact (hn₀ h).trans (cocyclesMap1_apply G M H N φ f hf_cont hequiv c h)

end ModPadicTateTwist

attribute [scoped instance] ModPadicTateTwist.instAddCommGroup
  ModPadicTateTwist.instTopologicalSpace ModPadicTateTwist.instDiscreteTopology
  ModPadicTateTwist.instIsTopologicalAddGroup ModPadicTateTwist.instFinite
  ModPadicTateTwist.instSubsingletonZero ModPadicTateTwist.instSMul
  ModPadicTateTwist.instDistribMulAction ModPadicTateTwist.instContinuousSMul
attribute [scoped simp] ModPadicTateTwist.val_zero ModPadicTateTwist.val_add
  ModPadicTateTwist.val_neg ModPadicTateTwist.val_sub ModPadicTateTwist.val_nsmul
  ModPadicTateTwist.val_zsmul ModPadicTateTwist.pow_nsmul_eq_zero ModPadicTateTwist.val_smul
  ModPadicTateTwist.val_castHom

/-! ### 2. Coherent `ℓ`-Power Roots of Unity and `ℓ`-Adic Sequence Assembly -/

section PrimRootAndPadicSeq

universe u

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- Coercion from `Field.absoluteGaloisGroup F` to `Gal(AlgebraicClosure F/F)` exposing
`FunLike` application. -/
@[expose]
def galAut {F : Type u} [Field F] (σ : Field.absoluteGaloisGroup F) :
    Gal(AlgebraicClosure F/F) := σ

/-- Coherent system of primitive $\ell^n$-th roots of unity $(\zeta_{\ell^n})_{n \in \mathbb{N}}$
in `AlgebraicClosure F` satisfying $\zeta_{\ell^{n + 1}}^\ell = \zeta_{\ell^n}$. -/
@[expose]
def primRootTower (F : Type u) [Field F] [CharZero F] :
    (n : ℕ) → {ζ : AlgebraicClosure F // IsPrimitiveRoot ζ (ℓ ^ n)}
  | 0 => ⟨1, IsPrimitiveRoot.one⟩
  | 1 =>
    have h_inst3 : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    have h_inst4 : NeZero (ℓ : F) := inferInstance
    ⟨Classical.choose (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ 1)),
      Classical.choose_spec
        (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ 1))⟩
  | n + 2 =>
    let prev := primRootTower F (n + 1)
    let ξ := Classical.choose (IsAlgClosed.exists_pow_nat_eq prev.1 hℓ.out.pos)
    have hξ_pow : ξ ^ ℓ = prev.1 :=
      Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq prev.1 hℓ.out.pos)
    ⟨ξ, by
      have hpow_one : ξ ^ ℓ ^ (n + 2) = 1 := by
        rw [pow_succ' ℓ (n + 1), pow_mul, hξ_pow, prev.2.pow_eq_one]
      have hord_dvd : orderOf ξ ∣ ℓ ^ (n + 2) := orderOf_dvd_of_pow_eq_one hpow_one
      obtain ⟨k, _, hord⟩ := (Nat.dvd_prime_pow hℓ.out).mp hord_dvd
      have hk_eq : k = n + 2 := by
        by_contra hk_ne
        have hk_le1 : k ≤ n + 1 := by omega
        have h1 : ξ ^ ℓ ^ (n + 1) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hord ▸ pow_dvd_pow ℓ hk_le1)
        have h2 : prev.1 ^ ℓ ^ n = 1 := by
          rw [← hξ_pow, ← pow_mul, ← pow_succ' ℓ n]
          exact h1
        have hdvd_prev : ℓ ^ (n + 1) ∣ ℓ ^ n := prev.2.dvd_of_pow_eq_one (ℓ ^ n) h2
        exact absurd (Nat.le_of_dvd (pow_pos hℓ.out.pos n) hdvd_prev)
          (not_le_of_gt (pow_lt_pow_right₀ hℓ.out.one_lt (Nat.lt_succ_self n)))
      rw [hk_eq] at hord
      exact (IsPrimitiveRoot.iff_def ξ (ℓ ^ (n + 2))).mpr
        ⟨hpow_one, fun d hd ↦ hord ▸ orderOf_dvd_of_pow_eq_one hd⟩⟩

/-- Coherence identity $(\zeta_{\ell^{n + 1}})^\ell = \zeta_{\ell^n}$ for `primRootTower`. -/
theorem primRootTower_pow_ell (F : Type u) [Field F] [CharZero F] (n : ℕ) :
    (primRootTower ℓ F (n + 1)).1 ^ ℓ = (primRootTower ℓ F n).1 := by
  cases n with
  | zero =>
    simpa [primRootTower] using (primRootTower ℓ F 1).2.pow_eq_one
  | succ m =>
    rw [primRootTower]
    exact Classical.choose_spec
      (IsAlgClosed.exists_pow_nat_eq (primRootTower ℓ F (m + 1)).1 hℓ.out.pos)

/-- Galois action on `primRootTower ℓ F n` via `localCyclotomicCharacter ℓ F`. -/
theorem apply_primRootTower {F : Type u} [Field F] [CharZero F] (n : ℕ)
    (σ : Field.absoluteGaloisGroup F) :
    (galAut σ) (primRootTower ℓ F n).1 =
      (primRootTower ℓ F n).1 ^
        (((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n).val := by
  rw [localCyclotomicCharacter_apply]
  exact cyclotomicCharacter.spec ℓ (galAut σ).toRingEquiv (primRootTower ℓ F n).1
    (primRootTower ℓ F n).2.pow_eq_one

/-- Unique `ZMod (ℓ ^ n)` exponent characterizing the ratio of two elements in `AlgebraicClosure F`
with equal $\ell^n$-th powers. -/
theorem existsUnique_rootRatioZMod {F : Type u} [Field F] [CharZero F] (n : ℕ)
    {x y : AlgebraicClosure F} (hy : y ≠ 0) (hpow : x ^ ℓ ^ n = y ^ ℓ ^ n) :
    ∃! z : ZMod (ℓ ^ n), x = (primRootTower ℓ F n).1 ^ z.val * y := by
  have hln_ne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  have h_inst5 : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  have hζ : IsPrimitiveRoot (primRootTower ℓ F n).1 (ℓ ^ n) := (primRootTower ℓ F n).2
  have hrat : (x / y) ^ ℓ ^ n = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero _ hy)]
  obtain ⟨k, hk_lt, hk⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
    (rootsOfUnity.mkOfPowEq _ hrat).2
  have hmul : x = (primRootTower ℓ F n).1 ^ k * y :=
    (div_eq_iff hy).mp (by simpa using congrArg Units.val hk.symm)
  refine ⟨(k : ZMod (ℓ ^ n)), ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
  · have heq_pow : (primRootTower ℓ F n).1 ^ z.val =
        (primRootTower ℓ F n).1 ^ ((k : ZMod (ℓ ^ n)).val) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
      exact mul_right_cancel₀ hy (hz.symm.trans hmul)
    exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt z) (ZMod.val_lt _) heq_pow)

/-- Integer divisibility between consecutive representatives of a compatible `ZMod (ℓ ^ n)`
tower. -/
theorem dvd_sub_zmodSeq {s : ∀ n : ℕ, ZMod (ℓ ^ n)}
    (hs : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (s (n + 1)) = s n)
    (n : ℕ) :
    (ℓ : ℤ) ^ n ∣ ((s (n + 1)).val : ℤ) - ((s n).val : ℤ) := by
  have h_inst6 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [ZMod.natCast_zmod_val, ← hs n]
  simp

/-- Limit $\ell$-adic integer in `ℤ_[ℓ]` assembled from a compatible sequence in
`∀ n, ZMod (ℓ ^ n)`. -/
@[expose]
def padicOfZModSeq (s : ∀ n : ℕ, ZMod (ℓ ^ n))
    (hs : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (s (n + 1)) = s n) :
    ℤ_[ℓ] :=
  PadicInt.ofIntSeq (fun n ↦ ((s n).val : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ ℓ (dvd_sub_zmodSeq ℓ hs))

/-- Reduction modulo $\ell^n$ of `padicOfZModSeq ℓ s hs` recovers `s n`. -/
@[scoped simp]
theorem toZModPow_padicOfZModSeq (s : ∀ n : ℕ, ZMod (ℓ ^ n))
    (hs : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (s (n + 1)) = s n)
    (n : ℕ) :
    (padicOfZModSeq ℓ s hs).toZModPow n = s n := by
  have h_inst7 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  rw [padicOfZModSeq,
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ ℓ (dvd_sub_zmodSeq ℓ hs)]
  simp

/-- Continuity into `ℤ_[ℓ]` of a parameterized compatible family of continuous maps into
`ZMod (ℓ ^ n)`. -/
theorem continuous_padicOfContinuousZMod {X : Type*} [TopologicalSpace X]
    (s : ∀ n : ℕ, X → ZMod (ℓ ^ n))
    (hcont : ∀ n : ℕ, Continuous (s n))
    (hs : ∀ (n : ℕ) (x : X),
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (s (n + 1) x) = s n x) :
    Continuous (fun x : X ↦ padicOfZModSeq ℓ (fun n ↦ s n x) (fun n ↦ hs n x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  have hopen : IsOpen ((s n) ⁻¹' {s n x₀}) := (isOpen_discrete {s n x₀}).preimage (hcont n)
  filter_upwards [hopen.mem_nhds rfl] with x hx
  have hspan : padicOfZModSeq ℓ (fun m ↦ s m x) (fun m ↦ hs m x) -
      padicOfZModSeq ℓ (fun m ↦ s m x₀) (fun m ↦ hs m x₀) ∈
      Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, toZModPow_padicOfZModSeq,
      toZModPow_padicOfZModSeq, Set.mem_preimage.mp hx, sub_self]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hspan).trans_lt hn

/-- Coherent system of $\ell^n$-th roots $(a^{1 / \ell^n})_{n \in \mathbb{N}}$ in
`AlgebraicClosure F` of a field unit $a \in F^\times$. -/
@[expose]
def fieldRootTower (F : Type u) [Field F] (a : Fˣ) : ℕ → AlgebraicClosure F
  | 0 => algebraMap F (AlgebraicClosure F) (a : F)
  | n + 1 =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (fieldRootTower F a n) hℓ.out.pos)

/-- Step identity $(a^{1 / \ell^{n + 1}})^\ell = a^{1 / \ell^n}$ for `fieldRootTower`. -/
theorem fieldRootTower_succ_pow (F : Type u) [Field F] (a : Fˣ) (n : ℕ) :
    (fieldRootTower ℓ F a (n + 1)) ^ ℓ = fieldRootTower ℓ F a n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (fieldRootTower ℓ F a n) hℓ.out.pos)

/-- Iterated step identity $(a^{1 / \ell^{m + k}})^{\ell^k} = a^{1 / \ell^m}$. -/
theorem fieldRootTower_add_pow (F : Type u) [Field F] (a : Fˣ) (m : ℕ) :
    ∀ k : ℕ, (fieldRootTower ℓ F a (m + k)) ^ ℓ ^ k = fieldRootTower ℓ F a m
  | 0 => by simp
  | k + 1 => by
    rw [Nat.add_succ, pow_succ' ℓ k, pow_mul, fieldRootTower_succ_pow,
      fieldRootTower_add_pow F a m k]

/-- Defining power identity $(a^{1 / \ell^n})^{\ell^n} = a$ in `AlgebraicClosure F`. -/
theorem fieldRootTower_pow (F : Type u) [Field F] (a : Fˣ) (n : ℕ) :
    (fieldRootTower ℓ F a n) ^ ℓ ^ n = algebraMap F (AlgebraicClosure F) (a : F) := by
  have h := fieldRootTower_add_pow ℓ F a 0 n
  rwa [Nat.zero_add, fieldRootTower] at h

/-- Every term of `fieldRootTower ℓ F a` is nonzero. -/
theorem fieldRootTower_ne_zero (F : Type u) [Field F] (a : Fˣ) (n : ℕ) :
    fieldRootTower ℓ F a n ≠ 0 := fun h0 ↦ by
  have hpow := fieldRootTower_pow ℓ F a n
  rw [h0, zero_pow (pow_ne_zero n hℓ.out.ne_zero)] at hpow
  exact a.ne_zero ((algebraMap F (AlgebraicClosure F)).injective (by simpa using hpow.symm))

/-- Equality of $\ell^n$-th powers between $\sigma(a^{1 / \ell^n})$ and $a^{1 / \ell^n}$. -/
theorem galApply_fieldRootTower_pow {F : Type u} [Field F] (a : Fˣ) (n : ℕ)
    (σ : Field.absoluteGaloisGroup F) :
    ((galAut σ) (fieldRootTower ℓ F a n)) ^ ℓ ^ n =
      (fieldRootTower ℓ F a n) ^ ℓ ^ n := by
  rw [← map_pow, fieldRootTower_pow, AlgEquiv.commutes]

/-- Finite-level Kummer coordinate $c_{a, n}(\sigma) \in \mathbb{Z} / \ell^n \mathbb{Z}$ satisfying
$\sigma(a^{1 / \ell^n}) = \zeta_{\ell^n}^{c_{a, n}(\sigma)} a^{1 / \ell^n}$. -/
@[expose]
def kummerFieldModLevel {F : Type u} [Field F] [CharZero F] (a : Fˣ) (n : ℕ)
    (σ : Field.absoluteGaloisGroup F) : ZMod (ℓ ^ n) :=
  Classical.choose
    (existsUnique_rootRatioZMod ℓ n (fieldRootTower_ne_zero ℓ F a n)
      (galApply_fieldRootTower_pow ℓ a n σ)).exists

/-- Defining Galois action identity for `kummerFieldModLevel`. -/
theorem kummerFieldModLevel_spec {F : Type u} [Field F] [CharZero F] (a : Fˣ) (n : ℕ)
    (σ : Field.absoluteGaloisGroup F) :
    (galAut σ) (fieldRootTower ℓ F a n) =
      (primRootTower ℓ F n).1 ^ (kummerFieldModLevel ℓ a n σ).val * fieldRootTower ℓ F a n :=
  Classical.choose_spec
    (existsUnique_rootRatioZMod ℓ n (fieldRootTower_ne_zero ℓ F a n)
      (galApply_fieldRootTower_pow ℓ a n σ)).exists

/-- Uniqueness characterization of `kummerFieldModLevel`. -/
theorem kummerFieldModLevel_unique {F : Type u} [Field F] [CharZero F] (a : Fˣ) (n : ℕ)
    (σ : Field.absoluteGaloisGroup F) (z : ZMod (ℓ ^ n))
    (hz : (galAut σ) (fieldRootTower ℓ F a n) =
      (primRootTower ℓ F n).1 ^ z.val * fieldRootTower ℓ F a n) :
    kummerFieldModLevel ℓ a n σ = z :=
  (existsUnique_rootRatioZMod ℓ n (fieldRootTower_ne_zero ℓ F a n)
    (galApply_fieldRootTower_pow ℓ a n σ)).unique
    (kummerFieldModLevel_spec ℓ a n σ) hz

/-- Level-transition compatibility of `kummerFieldModLevel`. -/
theorem castHom_kummerFieldModLevel_succ {F : Type u} [Field F] [CharZero F] (a : Fˣ)
    (n : ℕ) (σ : Field.absoluteGaloisGroup F) :
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
        (kummerFieldModLevel ℓ a (n + 1) σ) =
      kummerFieldModLevel ℓ a n σ := by
  symm
  apply kummerFieldModLevel_unique
  have hspec := congrArg (· ^ ℓ) (kummerFieldModLevel_spec ℓ a (n + 1) σ)
  change ((galAut σ) (fieldRootTower ℓ F a (n + 1))) ^ ℓ = _ at hspec
  rw [← map_pow, fieldRootTower_succ_pow, mul_pow, ← pow_mul, mul_comm _ ℓ, pow_mul,
    primRootTower_pow_ell, fieldRootTower_succ_pow] at hspec
  have h_inst8 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let z0 : ZMod (ℓ ^ n) := ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
    (kummerFieldModLevel ℓ a (n + 1) σ)
  have hmod : (kummerFieldModLevel ℓ a (n + 1) σ).val % ℓ ^ n = z0.val := by
    have hcast : ((kummerFieldModLevel ℓ a (n + 1) σ).val : ZMod (ℓ ^ n)) = z0 := by
      simp [z0]
    rw [← hcast, ZMod.val_natCast]
  rw [pow_eq_pow_mod _ (primRootTower ℓ F n).2.pow_eq_one, hmod] at hspec
  exact hspec

/-- Limit $\ell$-adic Kummer coordinate $c_a(\sigma) \in \mathbb{Z}_\ell$ assembled from
`kummerFieldModLevel`. -/
@[expose]
def kummerFieldPadicVal {F : Type u} [Field F] [CharZero F] (a : Fˣ)
    (σ : Field.absoluteGaloisGroup F) : ℤ_[ℓ] :=
  padicOfZModSeq ℓ (fun n ↦ kummerFieldModLevel ℓ a n σ)
    (fun n ↦ castHom_kummerFieldModLevel_succ ℓ a n σ)

/-- Modulo-$\ell^n$ reduction of `kummerFieldPadicVal` recovers `kummerFieldModLevel`. -/
@[scoped simp]
theorem toZModPow_kummerFieldPadicVal {F : Type u} [Field F] [CharZero F] (a : Fˣ)
    (σ : Field.absoluteGaloisGroup F) (n : ℕ) :
    (kummerFieldPadicVal ℓ a σ).toZModPow n = kummerFieldModLevel ℓ a n σ :=
  toZModPow_padicOfZModSeq ℓ _ _ n

private lemma kummerFieldModLevel_mul {F : Type u} [Field F] [CharZero F] (a : Fˣ) (n : ℕ)
    (g h : Field.absoluteGaloisGroup F) :
    kummerFieldModLevel ℓ a n (g * h) =
      kummerFieldModLevel ℓ a n g +
        (((localCyclotomicCharacter ℓ F g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) *
          kummerFieldModLevel ℓ a n h := by
  have h_inst9 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  apply kummerFieldModLevel_unique
  have hgh : (galAut (g * h)) (fieldRootTower ℓ F a n) =
      (galAut g) ((galAut h) (fieldRootTower ℓ F a n)) := rfl
  have hspec_h : (galAut h) (fieldRootTower ℓ F a n) =
      (primRootTower ℓ F n).1 ^ (kummerFieldModLevel ℓ a n h).val * fieldRootTower ℓ F a n :=
    kummerFieldModLevel_spec ℓ a n h
  have hspec_g : (galAut g) (fieldRootTower ℓ F a n) =
      (primRootTower ℓ F n).1 ^ (kummerFieldModLevel ℓ a n g).val * fieldRootTower ℓ F a n :=
    kummerFieldModLevel_spec ℓ a n g
  have happ_g : (galAut g) (primRootTower ℓ F n).1 =
      (primRootTower ℓ F n).1 ^
        (((localCyclotomicCharacter ℓ F g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n).val :=
    apply_primRootTower ℓ n g
  change (galAut (g * h)) (fieldRootTower ℓ F a n) = _
  rw [hgh, hspec_h, map_mul, map_pow, happ_g, hspec_g, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 1
  let c_g := ((localCyclotomicCharacter ℓ F g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n
  let k_g := kummerFieldModLevel ℓ a n g
  let k_h := kummerFieldModLevel ℓ a n h
  rw [pow_eq_pow_mod (c_g.val * k_h.val + k_g.val) (primRootTower ℓ F n).2.pow_eq_one,
    pow_eq_pow_mod (k_g + c_g * k_h).val (primRootTower ℓ F n).2.pow_eq_one]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.val_natCast]
  congr 1
  push_cast
  simp [add_comm]

/-- Continuity of `kummerFieldModLevel ℓ a n` on `Field.absoluteGaloisGroup F`. -/
theorem continuous_kummerFieldModLevel {F : Type u} [Field F] [CharZero F] (a : Fˣ) (n : ℕ) :
    Continuous (kummerFieldModLevel ℓ a n) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  let α := fieldRootTower ℓ F a n
  let En : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {α}
  have hα_int : IsIntegral F α :=
    (IsIntegral.pow_iff (pow_pos hℓ.out.pos n)).mp
      (fieldRootTower_pow ℓ F a n ▸ isIntegral_algebraMap)
  have h_inst10 : FiniteDimensional F En := IntermediateField.adjoin.finiteDimensional hα_int
  have hopen : IsOpen (En.fixingSubgroup : Set Gal(AlgebraicClosure F/F)) :=
    IntermediateField.fixingSubgroup_isOpen En
  let coset : Set (Field.absoluteGaloisGroup F) :=
    (fun g : Field.absoluteGaloisGroup F ↦ (g₀⁻¹ * g : Gal(AlgebraicClosure F/F))) ⁻¹'
      (En.fixingSubgroup : Set Gal(AlgebraicClosure F/F))
  have hcoset_open : IsOpen coset := hopen.preimage (continuous_const.mul continuous_id)
  have hg₀_mem : g₀ ∈ coset := by
    change (g₀⁻¹ * g₀ : Gal(AlgebraicClosure F/F)) ∈ En.fixingSubgroup
    rw [inv_mul_cancel]
    exact En.fixingSubgroup.one_mem
  rw [ContinuousAt, @nhds_discrete (ZMod (ℓ ^ n)), Filter.tendsto_pure]
  filter_upwards [hcoset_open.mem_nhds hg₀_mem] with g hg
  apply kummerFieldModLevel_unique
  have hfix : (galAut (g₀⁻¹ * g)) α = α :=
    hg ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
  have hg_α : (galAut g) α = (galAut g₀) α := by
    calc (galAut g) α
        = (galAut (g₀ * (g₀⁻¹ * g))) α := by simp
      _ = (galAut g₀) ((galAut (g₀⁻¹ * g)) α) := rfl
      _ = (galAut g₀) α := by rw [hfix]
  change (galAut g) α = _
  rw [hg_α]
  exact kummerFieldModLevel_spec ℓ a n g₀

/-- Membership of `fun σ ↦ ⟨kummerFieldPadicVal ℓ a σ⟩` in
`Z1 (Field.absoluteGaloisGroup F) (PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1)`. -/
theorem kummerFieldCocycle_mem_Z1 (F : Type u) [Field F] [CharZero F] (a : Fˣ) :
    (fun σ : Field.absoluteGaloisGroup F ↦
      (⟨kummerFieldPadicVal ℓ a σ⟩ :
        PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1)) ∈
      Z1 (Field.absoluteGaloisGroup F)
        (PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1) := by
  refine mem_Z1_iff.mpr
    ⟨(PadicTateTwist.isInducing_val _ 1).continuous_iff.mpr
        (continuous_padicOfContinuousZMod ℓ (fun n ↦ kummerFieldModLevel ℓ a n)
          (continuous_kummerFieldModLevel ℓ a)
          (fun n σ ↦ castHom_kummerFieldModLevel_succ ℓ a n σ)),
      fun g h ↦ PadicTateTwist.ext ?_⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  simp only [PadicTateTwist.val_add, PadicTateTwist.val_smul, zpow_one,
    continuousLocalCyclotomicCharacter_apply, map_add, map_mul,
    toZModPow_kummerFieldPadicVal, kummerFieldModLevel_mul ℓ a n g h, add_comm]

/-- The continuous global $\ell$-adic Kummer $1$-cocycle
$c_a \in Z^1_{\mathrm{cont}}(G_F, \mathbb{Z}_\ell(1))$ attached to a unit $a \in F^\times$. -/
@[expose]
def kummerFieldCocycle (F : Type u) [Field F] [CharZero F] (a : Fˣ) :
    Z1 (Field.absoluteGaloisGroup F)
      (PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1) :=
  ⟨fun σ ↦ ⟨kummerFieldPadicVal ℓ a σ⟩, kummerFieldCocycle_mem_Z1 ℓ F a⟩

/-- Evaluation of `kummerFieldCocycle`. -/
@[scoped simp]
theorem kummerFieldCocycle_val_apply (F : Type u) [Field F] [CharZero F] (a : Fˣ)
    (σ : Field.absoluteGaloisGroup F) :
    ((kummerFieldCocycle ℓ F a).1 σ).val = kummerFieldPadicVal ℓ a σ := rfl

end PrimRootAndPadicSeq

/-! ### 3. S-Ramified Finite-Level Kummer Cocycle Finiteness and Coboundary Limits -/

section FiniteModZ1

universe u

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

private def galAut' {F : Type u} [Field F] (σ : Field.absoluteGaloisGroup F) :
    Gal(AlgebraicClosure F/F) := σ

/-- Transport of `Algebra.IsUnramifiedIn` along an $F$-algebra equivalence of number fields. -/
theorem isUnramifiedIn_congr_ringEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] (e : E₁ ≃ₐ[F] E₂) {v : Ideal (𝓞 F)}
    (hur : Algebra.IsUnramifiedIn (𝓞 E₂) v) :
    Algebra.IsUnramifiedIn (𝓞 E₁) v := by
  let eI : 𝓞 E₁ ≃ₐ[𝓞 F] 𝓞 E₂ :=
    { RingOfIntegers.mapRingEquiv e.toRingEquiv with
      commutes' := fun r ↦ RingOfIntegers.ext (e.commutes (algebraMap (𝓞 F) F r)) }
  intro Q hQp hQl
  have h_inst11 : Q.IsPrime := hQp
  let Q₂ : Ideal (𝓞 E₂) := Ideal.comap eI.symm.toRingHom Q
  have hQ₂p : Q₂.IsPrime := Ideal.comap_isPrime eI.symm.toRingHom Q
  have h_inst12 : Q₂.IsPrime := hQ₂p
  have hQ₂l : Q₂.LiesOver v := ⟨by
    rw [hQl.over]
    ext r
    simp only [Q₂, Ideal.mem_comap]
    change _ ↔ (eI.symm (algebraMap (𝓞 F) (𝓞 E₂) r)) ∈ Q
    rw [eI.symm.commutes]⟩
  have h_inst13 : Algebra.IsUnramifiedAt (𝓞 F) Q₂ := hur Q₂ hQ₂p hQ₂l
  have hcom : Q = Ideal.comap eI Q₂ := by
    ext x
    simp [Q₂]
  exact (eI.isUnramifiedAt_iff_of_eq_comap hcom).mpr ‹_›

/-- Any $\ell^n$-th root $\alpha \in \overline{F}$ of an $S$-unit $a \in F^\times$ (having
valuation $1$ at every prime outside $S$) belongs to `unramifiedOutsideMaximalField F S` whenever
`primesAboveSet F ℓ ⊆ S`. -/
theorem mem_unramifiedOutside_of_pow_eq {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) {a : Fˣ}
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F (a : F) = 1)
    {α : AlgebraicClosure F} (hα : α ^ ℓ ^ n = algebraMap F (AlgebraicClosure F) (a : F)) :
    α ∈ unramifiedOutsideMaximalField F S := by
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have hln_ne : ℓ ^ n ≠ 0 := hln_pos.ne'
  have h_inst14 : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  let ζ : AlgebraicClosure F := (primRootTower ℓ F n).1
  have hζ : IsPrimitiveRoot ζ (ℓ ^ n) := (primRootTower ℓ F n).2
  let E₂ : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F ({ζ, α} : Set _)
  have hζ_int : IsIntegral F ζ := (hζ.isIntegral hln_pos).tower_top
  have hα_int : IsIntegral F α := (IsIntegral.pow_iff hln_pos).mp (hα ▸ isIntegral_algebraMap)
  have hE₂_eq : E₂ = IntermediateField.adjoin F {ζ} ⊔ IntermediateField.adjoin F {α} := by
    rw [← IntermediateField.adjoin_union]
    rfl
  have h_inst15 : FiniteDimensional F (IntermediateField.adjoin F {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hζ_int
  have h_inst16 : FiniteDimensional F (IntermediateField.adjoin F {α}) :=
    IntermediateField.adjoin.finiteDimensional hα_int
  have hfin_E₂ : FiniteDimensional F E₂ := by
    rw [hE₂_eq]
    infer_instance
  have h_inst17 : NumberField E₂ := NumberField.of_module_finite F E₂
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hln_ne] at hα
    exact a.ne_zero ((algebraMap F (AlgebraicClosure F)).injective (by simpa using hα.symm))
  have hmap_E₂ : ∀ τ : Gal(AlgebraicClosure F/F), E₂.map τ.toAlgHom ≤ E₂ := by
    intro τ
    conv_lhs => rw [hE₂_eq]
    rw [IntermediateField.map_sup]
    refine sup_le ?_ ?_
    · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      have hpow : (τ ζ) ^ ℓ ^ n = 1 := by
        rw [← map_pow, hζ.pow_eq_one, map_one]
      obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
        (rootsOfUnity.mkOfPowEq (τ ζ) hpow).2
      have hτζ : τ.toAlgHom ζ = ζ ^ i := by simpa using congrArg Units.val hi.symm
      change τ.toAlgHom ζ ∈ E₂
      rw [hτζ]
      exact pow_mem (IntermediateField.subset_adjoin F ({ζ, α} : Set _) (by simp)) i
    · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      have hτpow : (τ α) ^ ℓ ^ n = α ^ ℓ ^ n := by
        rw [← map_pow, hα, AlgEquiv.commutes]
      have hpow : (τ α / α) ^ ℓ ^ n = 1 := by
        rw [div_pow, hτpow, div_self (pow_ne_zero _ hα_ne)]
      obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
        (rootsOfUnity.mkOfPowEq (τ α / α) hpow).2
      have hdiv : τ α / α = ζ ^ i := by simpa using congrArg Units.val hi.symm
      have hτα : τ.toAlgHom α = ζ ^ i * α := (div_eq_iff hα_ne).mp hdiv
      change τ.toAlgHom α ∈ E₂
      rw [hτα]
      exact mul_mem (pow_mem (IntermediateField.subset_adjoin F ({ζ, α} : Set _) (by simp)) i)
        (IntermediateField.subset_adjoin F ({ζ, α} : Set _) (by simp))
  have hnorm_fix : E₂.fixingSubgroup.Normal := by
    refine ⟨fun σ hσ τ ⟨x, hx⟩ ↦ ?_⟩
    have hτinv : τ⁻¹ x ∈ E₂ := hmap_E₂ τ⁻¹ ⟨x, hx, rfl⟩
    have h1 : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hτinv⟩
    change τ (σ (τ⁻¹ x)) = x
    rw [h1]
    exact τ.apply_symm_apply x
  have hgal_E₂ : IsGalois F E₂ := (InfiniteGalois.normal_iff_isGalois E₂).mp hnorm_fix
  have hur_E₂ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 E₂) v.asIdeal := by
    intro v hvS
    have hlv : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ hvS (hSℓ (mem_primesAboveSet_iff.mpr hmem))
    have hln_v : ((ℓ ^ n : ℕ) : 𝓞 F) ∉ v.asIdeal := by
      rw [Nat.cast_pow]
      exact fun hpow ↦ hlv (v.isPrime.mem_of_pow_mem n hpow)
    let ζE : E₂ := ⟨ζ, IntermediateField.subset_adjoin F ({ζ, α} : Set _) (by simp)⟩
    let αE : E₂ := ⟨α, IntermediateField.subset_adjoin F ({ζ, α} : Set _) (by simp)⟩
    have htop_E₂ : IntermediateField.adjoin F ({ζE, αE} : Set E₂) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hle : E₂ ≤ (IntermediateField.adjoin F ({ζE, αE} : Set E₂)).map E₂.val := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz2
        · exact ⟨ζE, IntermediateField.subset_adjoin F _ (by simp), rfl⟩
        · rw [Set.mem_singleton_iff.mp hz2]
          exact ⟨αE, IntermediateField.subset_adjoin F _ (by simp), rfl⟩
      obtain ⟨w, hw, hwy⟩ := hle y.2
      exact (Subtype.ext hwy : w = y) ▸ hw
    have hur_top := TauCeti.NumberField.isUnramifiedIn_adjoin_of_pow_eq_of_valuation_eq_one
      (K := F) (M := E₂) (n := ℓ ^ n) (s := ({ζE, αE} : Set E₂)) (v := v) ?_ hln_v
    · exact isUnramifiedIn_congr_ringEquiv
        (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop_E₂).symm)
        hur_top
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · exact ⟨1, Subtype.ext (by simpa [ζE] using hζ.pow_eq_one), by simp⟩
      · rw [Set.mem_singleton_iff.mp hx2]
        exact ⟨(a : F), Subtype.ext hα, ha v hvS⟩
  have hE₂_le : E₂ ≤ unramifiedOutsideMaximalField F S := by
    rw [unramifiedOutsideMaximalField_def]
    exact le_sSup ⟨hfin_E₂, hgal_E₂, hur_E₂⟩
  exact hE₂_le (IntermediateField.subset_adjoin F ({ζ, α} : Set _) (by simp))

private lemma finite_primesOver_set {F E : Type*} [Field F] [Field E]
    [NumberField E] [Algebra F E] {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) :
    {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∈ S}.Finite := by
  have hsub : {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∈ S} ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum (𝓞 E) |
        w.asIdeal ∣ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal} := by
    intro w hw
    refine Set.mem_iUnion₂.mpr ⟨w.under (𝓞 F), hw, Ideal.dvd_iff_le.mpr ?_⟩
    rw [Ideal.map_le_iff_le_comap]
    exact le_rfl
  refine (hSfin.biUnion fun v _ ↦ Ideal.finite_factors ?_).subset hsub
  intro hbot
  exact v.ne_bot
    ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))).mp hbot)

/-- Any two elements $\alpha, \beta \in F_S$ lie in a common finite Galois subextension
$E_0 / F$ inside $\overline{F}$ that is unramified at every prime outside $S$. -/
theorem exists_galois_unramifiedOutside_pair {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {α β : AlgebraicClosure F}
    (hα : α ∈ unramifiedOutsideMaximalField F S) (hβ : β ∈ unramifiedOutsideMaximalField F S) :
    ∃ E₀ : IntermediateField F (AlgebraicClosure F),
      (FiniteDimensional F E₀ ∧ IsGalois F E₀ ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E₀) v.asIdeal) ∧
      α ∈ E₀ ∧ β ∈ E₀ := by
  let genSet : Set (IntermediateField F (AlgebraicClosure F)) :=
    {E | FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}
  have hbot : ⊥ ∈ genSet := by
    refine ⟨inferInstance, inferInstance, fun v _ ↦ ?_⟩
    refine isUnramifiedIn_congr_ringEquiv (IntermediateField.botEquiv F (AlgebraicClosure F)) ?_
    intro Q hQp _
    have h_inst18 : Q.IsPrime := hQp
    exact ⟨(Algebra.FormallyEtale.of_isLocalization
      (Rₘ := Localization.AtPrime Q) Q.primeCompl).subsingleton_kaehlerDifferential⟩
  have hdir : DirectedOn (· ≤ ·) genSet := by
    rintro E₁ ⟨hf₁, hg₁, hu₁⟩ E₂ ⟨hf₂, hg₂, hu₂⟩
    have h_inst19 : FiniteDimensional F E₁ := hf₁
    have h_inst20 : FiniteDimensional F E₂ := hf₂
    have h_inst21 : IsGalois F E₁ := hg₁
    have h_inst22 : IsGalois F E₂ := hg₂
    have h_inst23 : NumberField E₁ := NumberField.of_module_finite F E₁
    have h_inst24 : NumberField E₂ := NumberField.of_module_finite F E₂
    have h_inst25 : NumberField ↥(E₁ ⊔ E₂) := NumberField.of_module_finite F ↥(E₁ ⊔ E₂)
    refine ⟨E₁ ⊔ E₂, ⟨inferInstance, inferInstance, fun v hvS ↦ ?_⟩, le_sup_left, le_sup_right⟩
    let L₁ : IntermediateField F ↥(E₁ ⊔ E₂) := E₁.comap (E₁ ⊔ E₂).val
    let L₂ : IntermediateField F ↥(E₁ ⊔ E₂) := E₂.comap (E₁ ⊔ E₂).val
    have hsup_eq : L₁ ⊔ L₂ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hle1 : E₁ ≤ (L₁ ⊔ L₂).map (E₁ ⊔ E₂).val := fun y hy ↦
        ⟨⟨y, (le_sup_left : E₁ ≤ E₁ ⊔ E₂) hy⟩, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) hy, rfl⟩
      have hle2 : E₂ ≤ (L₁ ⊔ L₂).map (E₁ ⊔ E₂).val := fun y hy ↦
        ⟨⟨y, (le_sup_right : E₂ ≤ E₁ ⊔ E₂) hy⟩, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) hy, rfl⟩
      obtain ⟨y, hy, hyx⟩ := (sup_le hle1 hle2) x.2
      exact (Subtype.ext hyx : y = x) ▸ hy
    let e₁ : L₁ ≃ₐ[F] E₁ :=
      { toFun := fun x ↦ ⟨(x.1 : AlgebraicClosure F), x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, (le_sup_left : E₁ ≤ E₁ ⊔ E₂) x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    let e₂ : L₂ ≃ₐ[F] E₂ :=
      { toFun := fun x ↦ ⟨(x.1 : AlgebraicClosure F), x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, (le_sup_right : E₂ ≤ E₁ ⊔ E₂) x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hur_sup : Algebra.IsUnramifiedIn (𝓞 ↥(L₁ ⊔ L₂)) v.asIdeal :=
      (Ideal.isUnramifiedIn_sup_iff v.asIdeal L₁ L₂).mpr
        ⟨isUnramifiedIn_congr_ringEquiv e₁ (hu₁ v hvS),
          isUnramifiedIn_congr_ringEquiv e₂ (hu₂ v hvS)⟩
    let eTop : ↥(E₁ ⊔ E₂) ≃ₐ[F] ↥(L₁ ⊔ L₂) :=
      { toFun := fun x ↦ ⟨x, hsup_eq.symm ▸ IntermediateField.mem_top⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    exact isUnramifiedIn_congr_ringEquiv eTop hur_sup
  let Ud : IntermediateField F (AlgebraicClosure F) :=
    { carrier := {x | ∃ E ∈ genSet, x ∈ E}
      add_mem' := fun ⟨E₁, h₁, hx₁⟩ ⟨E₂, h₂, hx₂⟩ ↦
        let ⟨E₃, h₃, hle₁, hle₂⟩ := hdir E₁ h₁ E₂ h₂
        ⟨E₃, h₃, E₃.add_mem (hle₁ hx₁) (hle₂ hx₂)⟩
      zero_mem' := ⟨⊥, hbot, (⊥ : IntermediateField F (AlgebraicClosure F)).zero_mem⟩
      mul_mem' := fun ⟨E₁, h₁, hx₁⟩ ⟨E₂, h₂, hx₂⟩ ↦
        let ⟨E₃, h₃, hle₁, hle₂⟩ := hdir E₁ h₁ E₂ h₂
        ⟨E₃, h₃, E₃.mul_mem (hle₁ hx₁) (hle₂ hx₂)⟩
      one_mem' := ⟨⊥, hbot, (⊥ : IntermediateField F (AlgebraicClosure F)).one_mem⟩
      algebraMap_mem' := fun r ↦ ⟨⊥, hbot, IntermediateField.algebraMap_mem _ r⟩
      inv_mem' := fun _ ⟨E₁, h₁, hx₁⟩ ↦ ⟨E₁, h₁, E₁.inv_mem hx₁⟩ }
  have hle_Ud : unramifiedOutsideMaximalField F S ≤ Ud := by
    rw [unramifiedOutsideMaximalField_def]
    exact sSup_le fun E hE x hx ↦ ⟨E, hE, hx⟩
  obtain ⟨E₁, hE₁, hα₁⟩ := hle_Ud hα
  obtain ⟨E₂, hE₂, hβ₂⟩ := hle_Ud hβ
  obtain ⟨E₀, hE₀, hle₁, hle₂⟩ := hdir E₁ hE₁ E₂ hE₂
  exact ⟨E₀, hE₀, hle₁ hα₁, hle₂ hβ₂⟩

private lemma finite_Z1_of_algHom {F K : Type u} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (jK : K →ₐ[F] unramifiedOutsideMaximalField F S) (hjK : Function.Injective jK)
    (U : Subgroup (unramifiedOutsideGaloisGroup F S))
    (hU : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ U ↔ ∀ x : K, g (jK x) = jK x)
    (ζK : K) (hζbar : IsPrimitiveRoot ((jK ζK : unramifiedOutsideMaximalField F S) :
      AlgebraicClosure F) (ℓ ^ n))
    (hK_gen : ∀ x : K, jK x ∈ IntermediateField.adjoin F {jK ζK})
    (hU_triv : ∀ (u : U)
      (m : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i), u • m = m) :
    Finite (Z1 U (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i)) := by
  have hln_ne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  have h_inst26 : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  let M := ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i
  let ζbar : AlgebraicClosure F := ((jK ζK : unramifiedOutsideMaximalField F S) : _)
  have hζ_mem : ζbar ∈ unramifiedOutsideMaximalField F S := (jK ζK).2
  let ιFS : unramifiedOutsideMaximalField F S →ₐ[F] SeparableClosure F :=
    { toFun := fun y ↦ ⟨(y : AlgebraicClosure F), Algebra.IsSeparable.isSeparable F _⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ Subtype.ext
        (((unramifiedOutsideMaximalField F S).val.commutes r).trans
          ((separableClosure F (AlgebraicClosure F)).val.commutes r).symm) }
  let ιK : K →ₐ[F] SeparableClosure F := ιFS.comp jK
  let ψF : AbsoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup F :=
    ((absoluteGaloisGroupRestrictEquiv F).symm :
      AbsoluteGaloisGroup F →ₜ* Field.absoluteGaloisGroup F).comp
      ((ContinuousMonoidHom.subgroupSubtype ιK.fieldRange.fixingSubgroup).comp
        (absoluteGaloisGroupEquivFixingSubgroup F K ιK :
          AbsoluteGaloisGroup K →ₜ* ↥ιK.fieldRange.fixingSubgroup))
  have hψ_mem : ∀ σ : AbsoluteGaloisGroup K, (unramifiedOutsideMk F S) (ψF σ) ∈ U := by
    intro σ
    rw [hU]
    intro x
    apply Subtype.ext
    have hcomm : ((unramifiedOutsideMk F S (ψF σ)) (jK x) : AlgebraicClosure F) =
        (galAut' (ψF σ)) (jK x : AlgebraicClosure F) := by
      rw [unramifiedOutsideMk_apply]
      exact (galAut' (ψF σ)).restrictNormal_commutes (unramifiedOutsideMaximalField F S) (jK x)
    have hsep : (galAut' (ψF σ)) (ιK x : AlgebraicClosure F) =
        (((absoluteGaloisGroupEquivFixingSubgroup F K ιK σ).1) (ιK x) : AlgebraicClosure F) :=
      absoluteGaloisGroupRestrictEquiv_symm_apply_coe F
        ((absoluteGaloisGroupEquivFixingSubgroup F K ιK σ).1) (ιK x)
    exact hcomm.trans (hsep.trans
      (congrArg Subtype.val
        ((absoluteGaloisGroupEquivFixingSubgroup F K ιK σ).2 ⟨ιK x, ⟨x, rfl⟩⟩)))
  let πU : AbsoluteGaloisGroup K →ₜ* U :=
    { toFun := fun σ ↦ ⟨unramifiedOutsideMk F S (ψF σ), hψ_mem σ⟩
      map_one' := Subtype.ext (map_one ((unramifiedOutsideMk F S).comp ψF))
      map_mul' := fun a b ↦ Subtype.ext (map_mul ((unramifiedOutsideMk F S).comp ψF) a b)
      continuous_toFun := (((unramifiedOutsideMk F S).comp ψF).continuous).subtype_mk hψ_mem }
  have hπU_surj : Function.Surjective πU := by
    intro u
    obtain ⟨σF, hσF⟩ := surjective_unramifiedOutsideMk F S u.1
    have hfix : absoluteGaloisGroupRestrictEquiv F σF ∈ ιK.fieldRange.fixingSubgroup := by
      rintro ⟨_, hx_mem⟩
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hx_mem
      apply Subtype.ext
      change (absoluteGaloisGroupRestrictEquiv F σF (ιK x) : AlgebraicClosure F) =
        (ιK x : AlgebraicClosure F)
      rw [coe_absoluteGaloisGroupRestrictEquiv_apply F σF (ιK x)]
      have hcomm : ((unramifiedOutsideMk F S σF) (jK x) : AlgebraicClosure F) =
          (galAut' σF) (jK x : AlgebraicClosure F) := by
        rw [unramifiedOutsideMk_apply]
        exact (galAut' σF).restrictNormal_commutes (unramifiedOutsideMaximalField F S) (jK x)
      change (galAut' σF) (jK x : AlgebraicClosure F) = _
      rw [← hcomm, hσF]
      exact congrArg Subtype.val ((hU u.1).mp u.2 x)
    let σK := (absoluteGaloisGroupEquivFixingSubgroup F K ιK).symm ⟨_, hfix⟩
    refine ⟨σK, Subtype.ext ?_⟩
    have hψ_eq : ψF σK = σF := by
      change (absoluteGaloisGroupRestrictEquiv F).symm
        ((absoluteGaloisGroupEquivFixingSubgroup F K ιK σK).1) = σF
      rw [(absoluteGaloisGroupEquivFixingSubgroup F K ιK).apply_symm_apply]
      exact (absoluteGaloisGroupRestrictEquiv F).symm_apply_apply σF
    exact (congrArg (unramifiedOutsideMk F S) hψ_eq).trans hσF
  have hζK : IsPrimitiveRoot ζK (ℓ ^ n) :=
    hζbar.of_map_of_injective (f := ((unramifiedOutsideMaximalField F S).val.comp jK).toRingHom)
      ((unramifiedOutsideMaximalField F S).val.injective.comp hjK)
  have hζK_sep : IsPrimitiveRoot (algebraMap K (SeparableClosure K) ζK) (ℓ ^ n) :=
    hζK.map_of_injective (algebraMap K (SeparableClosure K)).injective
  let eCoeff : M ≃+ KummerCoeff K (ℓ ^ n) :=
    ({ toFun := ModPadicTateTwist.val, invFun := ModPadicTateTwist.mk
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl } : M ≃+ ZMod (ℓ ^ n)).trans
      (hζK_sep.isUnit_unit hln_ne).zmodEquivRootsOfUnity
  have hequiv : ∀ (σ : AbsoluteGaloisGroup K) (m : M),
      eCoeff (πU σ • m) = σ • eCoeff m := fun σ m ↦ by
    rw [hU_triv, smul_kummerCoeff_eq_self hζK]
  let infMap := explicitMap1 U M (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ n))
    πU eCoeff.toAddMonoidHom continuous_of_discreteTopology hequiv
  have hinf_inj : Function.Injective infMap :=
    explicitMap1_injective_of_surjective_of_bijective πU hπU_surj eCoeff.toAddMonoidHom
      continuous_of_discreteTopology eCoeff.bijective hequiv
  have hH1pi_inj : Function.Injective (H1pi U M) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [QuotientAddGroup.mk'_apply, H1pi_eq_zero_iff, B1_eq_bot_of_smul_eq_self hU_triv,
      AddSubgroup.mem_bot] at hz
    exact Subtype.ext hz
  let SK : Set (HeightOneSpectrum (𝓞 K)) := {w | w.under (𝓞 F) ∈ S}
  have hSK_fin : SK.Finite := finite_primesOver_set hSfin
  have hnK : IsUnit ((ℓ ^ n : ℕ) : K) := (Nat.cast_ne_zero.mpr hln_ne).isUnit
  have h_inst27 :
      Finite (IsDedekindDomain.selmerGroup (R := 𝓞 K) (K := K) (S := SK) (n := ℓ ^ n)) :=
    IsDedekindDomain.finite_selmerGroup_of_numberField K SK (ℓ ^ n) hSK_fin
  let aLift : Z1 U M → Kˣ := fun z ↦
    Classical.choose (kummerMap_surjective hnK (Multiplicative.ofAdd (infMap (H1pi U M z))))
  have haLift_spec : ∀ z : Z1 U M,
      (kummerMap K (ℓ ^ n) hnK (aLift z)).toAdd = infMap (H1pi U M z) := fun z ↦
    (congrArg Multiplicative.toAdd
      (Classical.choose_spec
        (kummerMap_surjective hnK (Multiplicative.ofAdd (infMap (H1pi U M z)))))).trans
      (toAdd_ofAdd _)
  have hland : ∀ z : Z1 U M,
      (QuotientGroup.mk (aLift z) : Kˣ ⧸ (powMonoidHom (ℓ ^ n) : Kˣ →* Kˣ).range) ∈
        IsDedekindDomain.selmerGroup (R := 𝓞 K) (K := K) (S := SK) (n := ℓ ^ n) := by
    intro z
    let a : Kˣ := aLift z
    have ha_eq : (kummerMap K (ℓ ^ n) hnK a).toAdd = infMap (H1pi U M z) := haLift_spec z
    obtain ⟨αs, hαs⟩ := exists_pow_eq_units_map hnK a
    have hB1_K : B1 (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ n)) = ⊥ :=
      B1_eq_bot_of_smul_eq_self (smul_kummerCoeff_eq_self hζK)
    have hcoc_eq : kummerCocycle hαs = fun σ ↦ eCoeff (z.1 (πU σ)) := by
      have hcls : H1pi _ _ ⟨kummerCocycle hαs, kummerCocycle_mem_Z1 hαs⟩ =
          H1pi _ _ (cocyclesMap1 _ _ _ _ πU eCoeff.toAddMonoidHom
            continuous_of_discreteTopology hequiv z) := by
        rw [← kummerCocycleClass_def, ← kummerMap_eq_kummerCocycleClass hnK hαs, ha_eq]
        exact explicitMap1_mk _ _ _ _ _ _ _ _ z
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, H1pi_eq_iff, hB1_K,
        AddSubgroup.mem_bot, sub_eq_zero] at hcls
      funext σ
      exact (congrFun hcls σ).trans (cocyclesMap1_apply _ _ _ _ _ _ _ _ z σ)
    let φSep : SeparableClosure K ≃+* SeparableClosure F :=
      separableClosureRingEquiv F K ιK
    let αbar : AlgebraicClosure F := (φSep (αs : SeparableClosure K) : AlgebraicClosure F)
    have hαbar_mem : αbar ∈ unramifiedOutsideMaximalField F S := by
      have hfix_sub : IntermediateField.fixedField
          (unramifiedOutsideMaximalField F S).fixingSubgroup =
          unramifiedOutsideMaximalField F S :=
        InfiniteGalois.fixedField_fixingSubgroup (unramifiedOutsideMaximalField F S)
      rw [← hfix_sub, IntermediateField.mem_fixedField_iff]
      intro τ hτ
      have hτ_K : absoluteGaloisGroupRestrictEquiv F τ ∈ ιK.fieldRange.fixingSubgroup := by
        rintro ⟨_, hx_mem⟩
        obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hx_mem
        apply Subtype.ext
        change (absoluteGaloisGroupRestrictEquiv F τ (ιK x) : AlgebraicClosure F) =
          (ιK x : AlgebraicClosure F)
        rw [coe_absoluteGaloisGroupRestrictEquiv_apply F]
        exact hτ ⟨(jK x : AlgebraicClosure F), (jK x).2⟩
      let σK : AbsoluteGaloisGroup K :=
        (absoluteGaloisGroupEquivFixingSubgroup F K ιK).symm ⟨_, hτ_K⟩
      have hπ_one : πU σK = 1 := by
        apply Subtype.ext
        have hψ_τ : ψF σK = τ := by
          change (absoluteGaloisGroupRestrictEquiv F).symm
            ((absoluteGaloisGroupEquivFixingSubgroup F K ιK σK).1) = τ
          rw [(absoluteGaloisGroupEquivFixingSubgroup F K ιK).apply_symm_apply]
          exact (absoluteGaloisGroupRestrictEquiv F).symm_apply_apply τ
        rw [show (πU σK).1 = unramifiedOutsideMk F S (ψF σK) from rfl, hψ_τ,
          unramifiedOutsideMk_apply F S (τ : Field.absoluteGaloisGroup F)]
        apply AlgEquiv.ext
        intro y
        apply Subtype.ext
        exact (τ.restrictNormal_commutes (unramifiedOutsideMaximalField F S) y).trans (hτ y)
      have hcoc0 : kummerCocycle hαs σK = 0 := by
        rw [hcoc_eq]
        dsimp only
        rw [hπ_one, map_one_of_mem_Z1 z.2, map_zero]
      have hσ_αs : σK (αs : SeparableClosure K) = (αs : SeparableClosure K) :=
        congrArg Units.val ((kummerCocycle_eq_zero_iff hαs σK).mp hcoc0)
      have hrel : (absoluteGaloisGroupRestrictEquiv F τ) (φSep (αs : SeparableClosure K)) =
          φSep (σK (αs : SeparableClosure K)) := by
        have h1 := absoluteGaloisGroupEquivFixingSubgroup_symm_apply F K ιK
          ⟨absoluteGaloisGroupRestrictEquiv F τ, hτ_K⟩ (αs : SeparableClosure K)
        exact (φSep.apply_symm_apply _).symm.trans (congrArg φSep h1.symm)
      calc τ αbar = ((absoluteGaloisGroupRestrictEquiv F τ)
            (φSep (αs : SeparableClosure K)) : AlgebraicClosure F) :=
              (coe_absoluteGaloisGroupRestrictEquiv_apply F τ _).symm
        _ = (φSep (σK (αs : SeparableClosure K)) : AlgebraicClosure F) := congrArg Subtype.val hrel
        _ = αbar := by rw [hσ_αs]
    intro w hw
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    obtain ⟨E₀, ⟨hf₀, hg₀, hu₀⟩, hα_in, hζ_in⟩ :=
      exists_galois_unramifiedOutside_pair hαbar_mem hζ_mem
    have h_inst28 : FiniteDimensional F E₀ := hf₀
    have h_inst29 : IsGalois F E₀ := hg₀
    have h_inst30 : NumberField E₀ := NumberField.of_module_finite F E₀
    have hK_le : (IntermediateField.adjoin F {jK ζK}).map
        (unramifiedOutsideMaximalField F S).val ≤ E₀ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      exact hζ_in
    let jK0 : K →ₐ[F] E₀ :=
      { toFun := fun x ↦ ⟨(jK x : AlgebraicClosure F), hK_le ⟨jK x, hK_gen x, rfl⟩⟩
        map_one' := Subtype.ext ((congrArg Subtype.val (map_one jK)).trans
          (unramifiedOutsideMaximalField F S).val.map_one)
        map_mul' := fun x y ↦ Subtype.ext ((congrArg Subtype.val (map_mul jK x y)).trans
          ((unramifiedOutsideMaximalField F S).val.map_mul _ _))
        map_zero' := Subtype.ext ((congrArg Subtype.val (map_zero jK)).trans
          (unramifiedOutsideMaximalField F S).val.map_zero)
        map_add' := fun x y ↦ Subtype.ext ((congrArg Subtype.val (map_add jK x y)).trans
          ((unramifiedOutsideMaximalField F S).val.map_add _ _))
        commutes' := fun r ↦ Subtype.ext
          ((congrArg Subtype.val (jK.commutes r)).trans
            ((unramifiedOutsideMaximalField F S).val.commutes r)) }
    let x_inst31 : Algebra K E₀ := jK0.toRingHom.toAlgebra
    let x_inst32 : Algebra (𝓞 K) (𝓞 E₀) := (RingOfIntegers.mapRingHom jK0.toRingHom).toAlgebra
    have h_inst33 : IsScalarTower (𝓞 F) (𝓞 K) (𝓞 E₀) :=
      IsScalarTower.of_algebraMap_eq fun r ↦
        RingOfIntegers.ext (jK0.commutes (algebraMap (𝓞 F) F r)).symm
    have h_inst34 : IsScalarTower (𝓞 K) E₀ E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h_inst35 : IsScalarTower (𝓞 K) K E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h_inst36 : IsScalarTower (𝓞 K) (𝓞 E₀) E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let αE₀ : E₀ := ⟨αbar, hα_in⟩
    have hαE₀_pow : αE₀ ^ ℓ ^ n = algebraMap K E₀ (a : K) := by
      apply Subtype.ext
      change (φSep (αs : SeparableClosure K) : AlgebraicClosure F) ^ ℓ ^ n =
        (jK (a : K) : AlgebraicClosure F)
      have hpow_val : (αs : SeparableClosure K) ^ ℓ ^ n =
          algebraMap K (SeparableClosure K) (a : K) := by
        simpa using congrArg Units.val hαs
      have h1 : (φSep (αs : SeparableClosure K) : AlgebraicClosure F) ^ ℓ ^ n =
          (φSep ((αs : SeparableClosure K) ^ ℓ ^ n) : AlgebraicClosure F) := by
        rw [map_pow]
        rfl
      rw [h1, hpow_val, separableClosureRingEquiv_algebraMap]
      rfl
    have hαE₀_ne : αE₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hln_ne] at hαE₀_pow
      exact a.ne_zero ((algebraMap K E₀).injective (hαE₀_pow.symm.trans (map_zero _).symm))
    obtain ⟨Q, hQprime, hQlies⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 E₀)))
    have h_inst37 : Q.IsPrime := hQprime
    have h_inst38 : Q.LiesOver w.asIdeal := hQlies
    let P : HeightOneSpectrum (𝓞 E₀) :=
      ⟨Q, hQprime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
    let vF : HeightOneSpectrum (𝓞 F) := w.under (𝓞 F)
    have h_inst39 : w.asIdeal.LiesOver vF.asIdeal :=
      ⟨by simp [vF, HeightOneSpectrum.under, Ideal.under]⟩
    have hP_lies_vF : P.asIdeal.LiesOver vF.asIdeal :=
      Ideal.LiesOver.trans P.asIdeal w.asIdeal vF.asIdeal
    have h_inst40 : P.asIdeal.LiesOver vF.asIdeal := hP_lies_vF
    have h_inst41 : Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal := hu₀ vF hw P.asIdeal hQprime hP_lies_vF
    have h_inst42 : IsScalarTower F K E₀ :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (jK0.commutes r).symm
    have h_inst43 : IsScalarTower (𝓞 F) F E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h_inst44 : P.asIdeal.LiesOver w.asIdeal := hQlies
    have he_Fv : P.asIdeal.ramificationIdx (𝓞 F) = 1 := Ideal.ramificationIdx_eq_one P.asIdeal (𝓞 F)
    have he_K : P.asIdeal.ramificationIdx (𝓞 K) = 1 :=
      Nat.eq_one_of_mul_eq_one_left
        ((Ideal.ramificationIdx_tower (R := 𝓞 F) w.asIdeal P.asIdeal).symm.trans he_Fv)
    have hval_a : P.valuation E₀ (algebraMap K E₀ (a : K)) = w.valuation K (a : K) := by
      rw [← HeightOneSpectrum.valuation_liesOver (K := K) E₀ w P (a : K), he_K, pow_one]
    have hval_pow : w.valuation K (a : K) =
        P.valuation E₀ (Units.mk0 αE₀ hαE₀_ne : E₀) ^ (ℓ ^ n) := by
      rw [← hval_a, ← hαE₀_pow, ← map_pow]
      rfl
    rw [← HeightOneSpectrum.valuationOfNeZero_eq w a,
      ← HeightOneSpectrum.valuationOfNeZero_eq P (Units.mk0 αE₀ hαE₀_ne),
      ← WithZero.coe_pow, WithZero.coe_inj] at hval_pow
    rw [hval_pow, toAdd_pow, nsmul_eq_mul]
    exact dvd_mul_right _ _
  refine @Finite.of_injective _
    (IsDedekindDomain.selmerGroup (R := 𝓞 K) (K := K) (S := SK) (n := ℓ ^ n))
    inferInstance
    (fun z ↦ ⟨QuotientGroup.mk (aLift z), hland z⟩) fun z₁ z₂ hz ↦ ?_
  obtain ⟨b, hb⟩ := QuotientGroup.eq.mp (congrArg Subtype.val hz)
  have hk_eq : kummerMap K (ℓ ^ n) hnK (aLift z₁) = kummerMap K (ℓ ^ n) hnK (aLift z₂) := by
    have hb' : b ^ (ℓ ^ n) = (aLift z₁)⁻¹ * aLift z₂ := by simpa [powMonoidHom_apply] using hb
    have hmul : aLift z₂ = aLift z₁ * b ^ (ℓ ^ n) := by rw [hb', mul_inv_cancel_left]
    rw [hmul, map_mul, (kummerMap_eq_one_iff hnK (b ^ (ℓ ^ n))).mpr ⟨b, rfl⟩, mul_one]
  exact hH1pi_inj (hinf_inj (by rw [← haLift_spec z₁, ← haLift_spec z₂, hk_eq]))

/-- For every number field $F$, prime $\ell$, finite set of height-one primes $S \supseteq S_\ell$,
level $n \in \mathbb{N}$, and weight $i \in \mathbb{Z}$, the group of continuous $1$-cocycles
`Z1 (unramifiedOutsideGaloisGroup F S) (ModPadicTateTwist _ n i)` is finite. -/
theorem finite_Z1_modPadicTateTwist {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (n : ℕ) (i : ℤ) :
    Finite (Z1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h_inst45 : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero ℓ)
    refine @Finite.of_injective _ Unit inferInstance (fun _ ↦ ()) fun c₁ c₂ _ ↦ ?_
    ext g
    exact Subsingleton.elim (c₁.1 g).val (c₂.1 g).val
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have hln_ne : ℓ ^ n ≠ 0 := hln_pos.ne'
  have h_inst46 : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  let G := unramifiedOutsideGaloisGroup F S
  let χS := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  let M := ModPadicTateTwist χS n i
  let ζbar : AlgebraicClosure F := (primRootTower ℓ F n).1
  have hζbar : IsPrimitiveRoot ζbar (ℓ ^ n) := (primRootTower ℓ F n).2
  have hζ_mem : ζbar ∈ unramifiedOutsideMaximalField F S :=
    kummer_mem_unramifiedOutsideMaximalField hSℓ n 1 (by simpa using hζbar.pow_eq_one)
  let ζFS : unramifiedOutsideMaximalField F S := ⟨ζbar, hζ_mem⟩
  let En : IntermediateField F (unramifiedOutsideMaximalField F S) :=
    IntermediateField.adjoin F {ζFS}
  have hζFS_int : IsIntegral F ζFS :=
    (IsIntegral.pow_iff hln_pos).mp
      ((Subtype.ext hζbar.pow_eq_one : ζFS ^ ℓ ^ n = 1) ▸ isIntegral_one)
  have h_inst47 : FiniteDimensional F En := IntermediateField.adjoin.finiteDimensional hζFS_int
  have h_inst48 : NumberField En := NumberField.of_module_finite F En
  let U : Subgroup G := En.fixingSubgroup
  have h_inst49 : U.FiniteIndex := ⟨by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'⟩
  have h_inst50 : Fintype (G ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  have hU_triv : ∀ (u : U) (m : M), u • m = m := by
    intro u m
    obtain ⟨σ, hσ⟩ := surjective_unramifiedOutsideMk F S u.1
    have hu_ζ : (u.1 ζFS : AlgebraicClosure F) = ζbar :=
      congrArg Subtype.val (u.2 ⟨ζFS, IntermediateField.mem_adjoin_simple_self F ζFS⟩)
    have hσ_ζ : (galAut' σ) ζbar = ζbar := by
      have hcomm : ((unramifiedOutsideMk F S σ) ζFS : AlgebraicClosure F) =
          (galAut' σ) ζbar := by
        rw [unramifiedOutsideMk_apply]
        exact (galAut' σ).restrictNormal_commutes (unramifiedOutsideMaximalField F S) ζFS
      rw [← hcomm, hσ, hu_ζ]
    have hchar1 : (((χS u.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) = 1 := by
      rw [← hσ, unramifiedOutsideCyclotomicChar_mk]
      have happ := apply_primRootTower ℓ n σ
      change (galAut' σ) ζbar = _ at happ
      rw [hσ_ζ] at happ
      have h1lt : 1 < ℓ ^ n := one_lt_pow₀ hℓ.out.one_lt hn_pos.ne'
      have h_inst51 : Fact (1 < ℓ ^ n) := ⟨h1lt⟩
      have h1 : ζbar ^ (1 % (ℓ ^ n)) =
          ζbar ^ (((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n).val := by
        rw [Nat.mod_eq_of_lt h1lt, pow_one]
        exact happ
      have hval := hζbar.pow_inj (Nat.mod_lt 1 hln_pos) (ZMod.val_lt _) h1
      rw [Nat.mod_eq_of_lt h1lt] at hval
      exact ZMod.val_injective _ (hval.symm.trans (ZMod.val_one (ℓ ^ n)).symm)
    ext1
    change (((χS u.1 ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) * m.val = m.val
    let uZ : (ZMod (ℓ ^ n))ˣ := Units.map (PadicInt.toZModPow n).toMonoidHom (χS u.1)
    have huZ : uZ = 1 := Units.ext hchar1
    have hpowZ : (((χS u.1 ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) =
        ((uZ ^ i : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) := by
      change (Units.map (PadicInt.toZModPow n).toMonoidHom (χS u.1 ^ i) : ZMod (ℓ ^ n)) = _
      rw [map_zpow]
    rw [hpowZ, huZ, one_zpow, Units.val_one, one_mul]
  have h_inst52 : Finite (Z1 U M) :=
    finite_Z1_of_algHom ℓ hSfin hSℓ n i En.val En.val.injective U
      (fun g ↦ ⟨fun hg x ↦ hg x, fun hg x ↦ hg x⟩)
      ⟨ζFS, IntermediateField.mem_adjoin_simple_self F ζFS⟩ hζbar Subtype.prop hU_triv
  let resZ1 : Z1 G M → (G ⧸ U → M) × Z1 U M := fun z ↦
    (fun q ↦ z.1 q.out,
      ⟨fun u ↦ z.1 u.1,
        mem_Z1_iff.mpr ⟨(mem_Z1_iff.mp z.2).1.comp continuous_subtype_val,
          fun u₁ u₂ ↦ (mem_Z1_iff.mp z.2).2 u₁.1 u₂.1⟩⟩)
  refine @Finite.of_injective _ ((G ⧸ U → M) × Z1 U M) inferInstance resZ1 fun z₁ z₂ heq ↦ ?_
  have hfst := congrArg Prod.fst heq
  have hsnd := congrArg Prod.snd heq
  ext g
  let q : G ⧸ U := g
  have hu_mem : q.out⁻¹ * g ∈ U := by
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' q
  let u : U := ⟨q.out⁻¹ * g, hu_mem⟩
  have hg_fac : g = q.out * u.1 := by simp [u]
  have hz₁ := (mem_Z1_iff.mp z₁.2).2 q.out u.1
  have hz₂ := (mem_Z1_iff.mp z₂.2).2 q.out u.1
  have hq_eq : z₁.1 q.out = z₂.1 q.out := congrFun hfst q
  have hu_eq : z₁.1 u.1 = z₂.1 u.1 := congrFun (congrArg Subtype.val hsnd) u
  rw [hg_fac, hz₁, hz₂, hq_eq, hu_eq]

/-- For every number field $F$, prime $\ell$, finite set of height-one primes $S \supseteq S_\ell$,
level $n \in \mathbb{N}$, and weight $i \in \mathbb{Z}$, the continuous cohomology group
`H1 (unramifiedOutsideGaloisGroup F S) (ModPadicTateTwist _ n i)` is finite. -/
theorem finite_H1_modPadicTateTwist {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (n : ℕ) (i : ℤ) :
    Finite (H1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i)) := by
  have h_inst53 : Finite (Z1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i)) :=
    finite_Z1_modPadicTateTwist ℓ hSfin hSℓ n i
  exact Finite.of_surjective (H1pi _ _) (QuotientAddGroup.mk'_surjective _)

private def iterDownSeq {K : ℕ → Type*} (step : ∀ n : ℕ, K (n + 1) → K n) :
    ∀ {m k : ℕ}, m ≤ k → K k → K m
  | m, 0, hm0, uk => Nat.eq_zero_of_le_zero hm0 ▸ uk
  | m, k + 1, hmk, uk =>
    if hlt : m ≤ k then iterDownSeq step hlt (step k uk)
    else (show m = k + 1 by omega) ▸ uk

private lemma iterDownSeq_refl {K : ℕ → Type*} (step : ∀ n : ℕ, K (n + 1) → K n) :
    ∀ {m : ℕ} (um : K m), iterDownSeq step (le_rfl : m ≤ m) um = um
  | 0, _ => rfl
  | _ + 1, _ => by simp [iterDownSeq]

private lemma iterDownSeq_step {K : ℕ → Type*} (step : ∀ n : ℕ, K (n + 1) → K n)
    {n N : ℕ} (hn : n < N) (uN : K N) :
    step n (iterDownSeq step (Nat.succ_le_of_lt hn) uN) = iterDownSeq step hn.le uN := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hnk : n < k
    · have h1 : iterDownSeq step (Nat.succ_le_of_lt hn) uN =
          iterDownSeq step (Nat.succ_le_of_lt hnk) (step k uN) := by
        simp [iterDownSeq, Nat.succ_le_of_lt hnk]
      have h2 : iterDownSeq step hn.le uN = iterDownSeq step hnk.le (step k uN) := by
        simp [iterDownSeq, hnk.le]
      rw [h1, h2]
      exact ih hnk (step k uN)
    · have hnk_eq : n = k := by omega
      subst hnk_eq
      have h1 : iterDownSeq step (le_rfl : n + 1 ≤ n + 1) uN = uN :=
        iterDownSeq_refl step uN
      have h2 : iterDownSeq step (Nat.le_succ n) uN = step n uN := by
        simp [iterDownSeq, iterDownSeq_refl]
      rw [h1, h2]

/-- **Compact inverse-limit coboundary criterion**: for a number field $F$, prime $\ell$, finite set
$S \supseteq S_\ell$, weight $i \in \mathbb{Z}$, and continuous $2$-cocycle
$z \in Z^2_{\mathrm{cont}}(G_{F, S}, \mathbb{Z}_\ell(i))$, if every modulo-$\ell^n$ reduction of $z$
lies in $B^2(G_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(i))$, then $z$ lies in
$B^2_{\mathrm{cont}}(G_{F, S}, \mathbb{Z}_\ell(i))$. -/
theorem mem_B2_padicTateTwist_of_forall_mod {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (i : ℤ) (z : Z2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i))
    (hmod : ∀ n : ℕ,
      cochainsMap2 (MonoidHom.id (unramifiedOutsideGaloisGroup F S))
        (PadicTateTwist.toModHom (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i).toAddMonoidHom
        z.1 ∈
        B2 (unramifiedOutsideGaloisGroup F S)
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i)) :
    z.1 ∈ B2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i) := by
  let G := unramifiedOutsideGaloisGroup F S
  let χS := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  let zMod : ∀ n : ℕ, G × G → ModPadicTateTwist χS n i := fun n ↦
    cochainsMap2 (MonoidHom.id G) (PadicTateTwist.toModHom χS n i).toAddMonoidHom z.1
  let K : ∀ n : ℕ, Type _ := fun n ↦
    {u : C1 G (ModPadicTateTwist χS n i) // d1 G (ModPadicTateTwist χS n i) u.1 = zMod n}
  have hK_nonempty : ∀ n : ℕ, Nonempty (K n) := fun n ↦ by
    obtain ⟨c, hc_cont, hc_d1⟩ := mem_B2_iff.mp (hmod n)
    exact ⟨⟨⟨c, mem_C1_iff.mpr hc_cont⟩, hc_d1⟩⟩
  have h_inst54 : ∀ n : ℕ, Nonempty (K n) := hK_nonempty
  have hK_finite : ∀ n : ℕ, Finite (K n) := fun n ↦ by
    obtain ⟨u₀⟩ := hK_nonempty n
    have h_inst55 : Finite (Z1 G (ModPadicTateTwist χS n i)) :=
      finite_Z1_modPadicTateTwist ℓ hSfin hSℓ n i
    refine @Finite.of_injective (K n) (Z1 G (ModPadicTateTwist χS n i)) inferInstance
      (fun u ↦ ⟨u.1.1 - u₀.1.1, mem_Z1_iff.mpr
        ⟨(mem_C1_iff.mp u.1.2).sub (mem_C1_iff.mp u₀.1.2),
          d1_apply_eq_zero_iff.mp (by rw [map_sub, u.2, u₀.2, sub_self])⟩⟩)
      fun u₁ u₂ heq ↦ ?_
    have hsub := congrArg Subtype.val heq
    exact Subtype.ext (Subtype.ext (sub_left_inj.mp hsub))
  have h_inst56 : ∀ n : ℕ, Finite (K n) := hK_finite
  let x_inst57 : ∀ n : ℕ, TopologicalSpace (K n) := fun _ ↦ ⊥
  have h_inst58 : ∀ n : ℕ, DiscreteTopology (K n) := fun _ ↦ ⟨rfl⟩
  let mapK : ∀ n : ℕ, K (n + 1) → K n := fun n u ↦
    ⟨⟨cochainsMap1 (MonoidHom.id G) (ModPadicTateTwist.castHom χS i (Nat.le_succ n)).toAddMonoidHom
        u.1.1,
      mem_C1_iff.mpr
        (continuous_cochainsMap1 (ContinuousMonoidHom.id G)
          (ModPadicTateTwist.castHom χS i (Nat.le_succ n)).toAddMonoidHom
          continuous_of_discreteTopology (mem_C1_iff.mp u.1.2))⟩,
      by
        rw [← cochainsMap2_d1 (MonoidHom.id G)
          (ModPadicTateTwist.castHom χS i (Nat.le_succ n)).toAddMonoidHom
          (fun g m ↦ (ModPadicTateTwist.castHom χS i (Nat.le_succ n)).map_smul g m) u.1.1,
          u.2]
        funext ⟨g₁, g₂⟩
        simp only [zMod, cochainsMap2_apply, MonoidHom.id_apply]
        exact PadicTateTwist.castHom_toModHom χS (Nat.le_succ n) i (z.1 (g₁, g₂))⟩
  let Cset : ℕ → Set (∀ n : ℕ, K n) := fun N ↦
    {seq | ∀ n < N, mapK n (seq (n + 1)) = seq n}
  have hC_closed : ∀ N : ℕ, IsClosed (Cset N) := fun N ↦ by
    have heq_iInter : Cset N = ⋂ (n : ℕ) (_ : n < N),
        {seq : ∀ m : ℕ, K m | mapK n (seq (n + 1)) = seq n} := by
      ext seq
      simp [Cset]
    rw [heq_iInter]
    refine isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ (continuous_apply n)
    exact (continuous_of_discreteTopology (f := mapK n)).comp (continuous_apply (n + 1))
  have hC_step : ∀ N : ℕ, Cset (N + 1) ⊆ Cset N :=
    fun _ _ hseq n hn ↦ hseq n (Nat.lt_succ_of_lt hn)
  have hC_nonempty : ∀ N : ℕ, (Cset N).Nonempty := fun N ↦ by
    obtain ⟨uN⟩ := hK_nonempty N
    let seq : ∀ n : ℕ, K n := fun n ↦
      if hn : n ≤ N then iterDownSeq mapK hn uN else Classical.arbitrary (K n)
    refine ⟨seq, fun n hn ↦ ?_⟩
    simp only [seq, Nat.succ_le_of_lt hn, hn.le, ↓reduceDIte]
    exact iterDownSeq_step mapK hn uN
  have hC0_compact : IsCompact (Cset 0) :=
    isCompact_univ.of_isClosed_subset (hC_closed 0) (Set.subset_univ _)
  obtain ⟨seq, hseq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    Cset hC_step hC_nonempty hC0_compact hC_closed
  have hcompat : ∀ (n : ℕ) (g : G),
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
        ((seq (n + 1)).1.1 g).val = ((seq n).1.1 g).val := by
    intro n g
    have hstep := Set.mem_iInter.mp hseq (n + 1) n (Nat.lt_succ_self n)
    have hval := congrFun (congrArg (fun u : K n ↦ u.1.1) hstep) g
    dsimp only [mapK] at hval
    rw [cochainsMap1_apply] at hval
    exact congrArg ModPadicTateTwist.val hval
  let prim : G → PadicTateTwist χS i := fun g ↦
    ⟨padicOfZModSeq ℓ (fun n ↦ ((seq n).1.1 g).val) (fun n ↦ hcompat n g)⟩
  have hprim_cont : Continuous prim :=
    (PadicTateTwist.isInducing_val χS i).continuous_iff.mpr <|
      continuous_padicOfContinuousZMod ℓ (fun n g ↦ ((seq n).1.1 g).val)
        (fun n ↦ (continuous_of_discreteTopology (f := ModPadicTateTwist.val)).comp
          (mem_C1_iff.mp (seq n).1.2))
        hcompat
  refine mem_B2_iff.mpr ⟨prim, hprim_cont, ?_⟩
  funext ⟨g₁, g₂⟩
  apply PadicTateTwist.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hd_n := congrArg ModPadicTateTwist.val (congrFun (seq n).2 (g₁, g₂))
  dsimp only [zMod] at hd_n
  rw [d1_apply, cochainsMap2_apply, MonoidHom.id_apply, MonoidHom.id_apply] at hd_n
  simp only [d1_apply, PadicTateTwist.val_add, PadicTateTwist.val_sub, PadicTateTwist.val_smul,
    map_add, map_sub, map_mul, prim, toZModPow_padicOfZModSeq]
  exact hd_n

end FiniteModZ1

end PaperLib.NumberTheory.Iwasawa
