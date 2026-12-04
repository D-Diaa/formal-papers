module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.ChernTwistDescent
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.DedekindTameFiniteness
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.UnramifiedBrauerSandwich

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Milnor Projective-Limit Comparison and $T$-Unit Radical Unramifiedness

Building on `Iwasawa.DedekindTameFiniteness`, `Iwasawa.ChernTwistDescent`, and
`Iwasawa.UnramifiedBrauerSandwich`, this module establishes under standard Lean axioms alone
(`propext`, `Classical.choice`, `Quot.sound`) three unconditional cohomological and Dedekind
valuation pillars without importing `SouleEtaleChern`:

1. **Unconditional $\mathbb{Z}_\ell$-linear Milnor $\varprojlim^1 = 0$ projective-limit
   isomorphism**: recursive finite-level $2$-cocycle lifting and Cantor–Tychonoff compactness of
   finite $1$-cochain coboundary fibers yield a canonical $\mathbb{Z}_\ell$-linear isomorphism
   $H^2(G, \mathbb{Z}_\ell(\chi^r)) \simeq_{\mathbb{Z}_\ell} \varprojlim_n H^2(G,
   (\mathbb{Z}/\ell^n\mathbb{Z})(\chi^r))$ whenever $H^1(G, (\mathbb{Z}/\ell^n\mathbb{Z})(\chi^r))$
   is finite at every level $n$, specializing unconditionally on $G_{F, S}$ for every number field
   $F$, finite $S \supseteq S_\ell$, and weight $r \in \mathbb{Z}$.
2. **Coherent roots-of-unity tower & `CohomInverseLimit` comparison**: a compatible $\ell$-power
   system of primitive roots of unity in $F^{\mathrm{s}}$ identifies `ModPowTateTwist χ_F 2 n` with
   `KummerTensorSquare F (ℓ ^ n)` across all levels $n$ and induces `absPadicLineH2ToCohomLim`,
   `sSupH2ToKummerLevel`, and `sSupEnlargeModPowH2`.
3. **Valuation support finiteness & Dedekind $T$-unit radical unramifiedness**: for every $a \in
   F^\times$, `valSupportSet F a` is finite, every $\ell^n$-th root of a $T$-unit in $\overline{F}$
   ($T \supseteq S_\ell$) lies in $F_T$, and for $a + b = 1$ every monic irreducible divisor
   $f \mid X^{\ell^n} - a$ satisfies $\mathrm{supp}(N_{F[X]/(f) / F}(1 - \theta)) \subseteq T$.
-/

public section

noncomputable section

open Function Polynomial IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open MilnorKTheory TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.ChernTwistDescent PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
  PaperLib.NumberTheory.Iwasawa.DedekindTameFiniteness
open PaperLib.NumberTheory.Iwasawa.InverseLimitSymbol
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol
open PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
open PaperLib.Iwasawa.TateTwistTower PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerSandwich
  PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
open scoped PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport NumberField Pointwise Topology
  TensorProduct WithZero

namespace PaperLib.NumberTheory.Iwasawa.ProjectiveLimitComparison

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
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt
  ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.locallyCompactSpace_absoluteGaloisGroup
  instAddCommGroupKummerTensorSquare
  instModuleZModKummerTensorSquare
  instTopologicalSpaceKummerTensorSquare
  discreteTopology_kummerTensorSquare
  instDistribMulActionKummerTensorSquare
  smulCommClass_zmod_galois_kummerTensorSquare
  continuousSMul_kummerTensorSquare
  instModuleZModCohomKummerTensorSquare
  instModulePadicIntCohomInverseLimit
  projLimPadicSMul
  projLimPadicModule
  isDVRValSubring

universe u

/-! ### 1. Unconditional `ℤ_[ℓ]`-Linear Milnor `lim¹ = 0` Projective-Limit Isomorphism -/

section PadicProjLim

private lemma nsmul_modPowLineH2_eq_zero {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (x : H2 G (ModPowTateTwist χ r n)) : (ℓ ^ n) • x = 0 :=
  QuotientAddGroup.induction_on x fun c ↦ by
    rw [← QuotientAddGroup.mk_nsmul]
    have hc : (ℓ ^ n) • c = 0 := Subtype.ext <| funext fun p ↦ ModPowTateTwist.ext <| by
      change ((ℓ ^ n) • c.1 p).val = 0
      rw [ModPowTateTwist.val_nsmul, nsmul_eq_mul, CharP.cast_eq_zero (ZMod (ℓ ^ n)) (ℓ ^ n),
        zero_mul]
    rw [hc, QuotientAddGroup.mk_zero]

/-- Scoped `ZMod (ℓ ^ n)`-module structure on `H2 G (ModPowTateTwist χ r n)`. -/
scoped instance instModPowLineH2ZModModule {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Module (ZMod (ℓ ^ n)) (H2 G (ModPowTateTwist χ r n)) :=
  AddCommGroup.zmodModule fun x ↦ QuotientAddGroup.induction_on x fun c ↦ by
    rw [← QuotientAddGroup.mk_nsmul]
    have hc : (ℓ ^ n) • c = 0 := Subtype.ext <| funext fun p ↦ ModPowTateTwist.ext <| by
      change ((ℓ ^ n) • c.1 p).val = 0
      rw [ModPowTateTwist.val_nsmul, nsmul_eq_mul, CharP.cast_eq_zero (ZMod (ℓ ^ n)) (ℓ ^ n),
        zero_mul]
    rw [hc, QuotientAddGroup.mk_zero]

private def padicLineScaleEnd {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ]) :
    PadicTateLine χ r →+[G] PadicTateLine χ r where
  toFun m := ⟨a * m.val⟩
  map_zero' := PadicTateLine.ext (mul_zero a)
  map_add' x y := PadicTateLine.ext (mul_add a x.val y.val)
  map_smul' g m := PadicTateLine.ext <| by
    change a * (((charPow χ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * m.val) =
      ((charPow χ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (a * m.val)
    ring

private lemma continuous_padicLineScaleEnd {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ]) :
    Continuous (padicLineScaleEnd χ r a) :=
  (PadicTateLine.isInducing_val χ r).continuous_iff.mpr <|
    continuous_const.mul (PadicTateLine.isInducing_val χ r).continuous

private def padicLineScaleCocycle {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ])
    (c : Z2 G (PadicTateLine χ r)) : Z2 G (PadicTateLine χ r) :=
  cocyclesMap2 G (PadicTateLine χ r) G (PadicTateLine χ r)
    (ContinuousMonoidHom.id G) (padicLineScaleEnd χ r a)
    (continuous_padicLineScaleEnd χ r a)
    (fun g x ↦ map_smul (padicLineScaleEnd χ r a) g x) c

private lemma padicLineScaleCocycle_apply {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ])
    (c : Z2 G (PadicTateLine χ r)) (p : G × G) :
    (padicLineScaleCocycle χ r a c).1 p = ⟨a * (c.1 p).val⟩ :=
  cocyclesMap2_apply G (PadicTateLine χ r) G (PadicTateLine χ r)
    (ContinuousMonoidHom.id G) (padicLineScaleEnd χ r a)
    (continuous_padicLineScaleEnd χ r a)
    (fun g x ↦ map_smul (padicLineScaleEnd χ r a) g x) c p.1 p.2

private lemma explicitCoeff2_padicLineScaleEnd_mk {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ])
    (c : Z2 G (PadicTateLine χ r)) :
    explicitCoeff2 G (PadicTateLine χ r) (padicLineScaleEnd χ r a)
      (continuous_padicLineScaleEnd χ r a) (c : H2 G (PadicTateLine χ r)) =
      (padicLineScaleCocycle χ r a c : H2 G (PadicTateLine χ r)) :=
  explicitCoeff2_mk G (PadicTateLine χ r) (padicLineScaleEnd χ r a)
    (continuous_padicLineScaleEnd χ r a) c

/-- Scoped `ℤ_[ℓ]`-scalar multiplication on `H2 G (PadicTateLine χ r)`. -/
scoped instance instPadicLineH2SMul {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    SMul ℤ_[ℓ] (H2 G (PadicTateLine χ r)) where
  smul a x :=
    let φ : PadicTateLine χ r →+[G] PadicTateLine χ r :=
      { toFun := fun m ↦ ⟨a * m.val⟩
        map_zero' := PadicTateLine.ext (mul_zero a)
        map_add' := fun u v ↦ PadicTateLine.ext (mul_add a u.val v.val)
        map_smul' := fun g m ↦ PadicTateLine.ext <| by
          change a * (((charPow χ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * m.val) =
            ((charPow χ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (a * m.val)
          ring }
    explicitCoeff2 G (PadicTateLine χ r) φ
      ((PadicTateLine.isInducing_val χ r).continuous_iff.mpr <|
        continuous_const.mul (PadicTateLine.isInducing_val χ r).continuous) x

/-- Scoped `ℤ_[ℓ]`-module structure on `H2 G (PadicTateLine χ r)`. -/
scoped instance instPadicLineH2Module {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Module ℤ_[ℓ] (H2 G (PadicTateLine χ r)) where
  one_smul x := QuotientAddGroup.induction_on x fun c ↦ by
    change explicitCoeff2 G _ (padicLineScaleEnd χ r 1) _ (c : H2 G _) = c
    rw [explicitCoeff2_padicLineScaleEnd_mk]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦
      (padicLineScaleCocycle_apply χ r 1 c p).trans (PadicTateLine.ext (one_mul (c.1 p).val))))
  mul_smul a b x := QuotientAddGroup.induction_on x fun c ↦ by
    change explicitCoeff2 G _ (padicLineScaleEnd χ r (a * b)) _ (c : H2 G _) =
      explicitCoeff2 G _ (padicLineScaleEnd χ r a) _
        (explicitCoeff2 G _ (padicLineScaleEnd χ r b) _ (c : H2 G _))
    rw [explicitCoeff2_padicLineScaleEnd_mk, explicitCoeff2_padicLineScaleEnd_mk,
      explicitCoeff2_padicLineScaleEnd_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦ ?_))
    rw [padicLineScaleCocycle_apply, padicLineScaleCocycle_apply, padicLineScaleCocycle_apply]
    exact PadicTateLine.ext (mul_assoc a b (c.1 p).val)
  smul_zero a := map_zero _
  smul_add a := map_add _
  add_smul a b x := QuotientAddGroup.induction_on x fun c ↦ by
    change explicitCoeff2 G _ (padicLineScaleEnd χ r (a + b)) _ (c : H2 G _) =
      explicitCoeff2 G _ (padicLineScaleEnd χ r a) _ (c : H2 G _) +
        explicitCoeff2 G _ (padicLineScaleEnd χ r b) _ (c : H2 G _)
    rw [explicitCoeff2_padicLineScaleEnd_mk, explicitCoeff2_padicLineScaleEnd_mk,
      explicitCoeff2_padicLineScaleEnd_mk, ← QuotientAddGroup.mk_add]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦ ?_))
    apply PadicTateLine.ext
    rw [AddSubgroup.coe_add, Pi.add_apply, PadicTateLine.val_add,
      padicLineScaleCocycle_apply, padicLineScaleCocycle_apply, padicLineScaleCocycle_apply]
    exact add_mul a b (c.1 p).val
  zero_smul x := QuotientAddGroup.induction_on x fun c ↦ by
    change explicitCoeff2 G _ (padicLineScaleEnd χ r 0) _ (c : H2 G _) = 0
    rw [explicitCoeff2_padicLineScaleEnd_mk, ← QuotientAddGroup.mk_zero]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (funext fun p ↦
      (padicLineScaleCocycle_apply χ r 0 c p).trans (PadicTateLine.ext (zero_mul (c.1 p).val))))

private lemma continuous_padicProjModPow_hom {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Continuous ⇑(padicProjModPow χ r n).toAddMonoidHom :=
  continuous_padicProjModPow χ r n

private lemma equivariant_padicProjModPow_hom {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) (g : G) (m : PadicTateLine χ r) :
    (padicProjModPow χ r n).toAddMonoidHom ((ContinuousMonoidHom.id G g) • m) =
      g • (padicProjModPow χ r n).toAddMonoidHom m :=
  padicProjModPow_equivariant χ r n g m

/-- Degree-`2` level-`n` projection `H2 G (PadicTateLine χ r) →+ H2 G (ModPowTateTwist χ r n)`. -/
def padicLineH2LevelProj {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    H2 G (PadicTateLine χ r) →+ H2 G (ModPowTateTwist χ r n) :=
  explicitMap2 G _ G _ (.id G) (padicProjModPow χ r n).toAddMonoidHom
    (continuous_padicProjModPow_hom χ r n) (equivariant_padicProjModPow_hom χ r n)

/-- Cocycle-level evaluation of `padicLineH2LevelProj`. -/
theorem exists_rep_padicLineH2LevelProj_mk {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (c : Z2 G (PadicTateLine χ r)) :
    ∃ c' : Z2 G (ModPowTateTwist χ r n),
      padicLineH2LevelProj χ r n (c : H2 G _) = (c' : H2 G _) ∧
      ∀ g h : G, c'.1 (g, h) = padicProjModPow χ r n (c.1 (g, h)) := by
  dsimp only [padicLineH2LevelProj]
  refine ⟨cocyclesMap2 G _ G _ (.id G) (padicProjModPow χ r n).toAddMonoidHom
    (continuous_padicProjModPow_hom χ r n) (equivariant_padicProjModPow_hom χ r n) c,
    explicitMap2_mk G _ G _ (.id G) (padicProjModPow χ r n).toAddMonoidHom
      (continuous_padicProjModPow_hom χ r n) (equivariant_padicProjModPow_hom χ r n) c,
    fun g h ↦ cocyclesMap2_apply G _ G _ (.id G) (padicProjModPow χ r n).toAddMonoidHom
      (continuous_padicProjModPow_hom χ r n) (equivariant_padicProjModPow_hom χ r n) c g h⟩

/-- Degree-`2` step reduction `H2 G (ModPowTateTwist χ r (n + 1)) →+
H2 G (ModPowTateTwist χ r n)`. -/
@[expose]
def modPowLineH2Step {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    H2 G (ModPowTateTwist χ r (n + 1)) →+ H2 G (ModPowTateTwist χ r n) :=
  explicitMap2 G _ G _ (.id G) (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom
    continuous_of_discreteTopology (modPowReduce_equivariant χ r (Nat.le_succ n))

/-- Cocycle-level evaluation of `modPowLineH2Step`. -/
theorem exists_rep_modPowLineH2Step_mk {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (c : Z2 G (ModPowTateTwist χ r (n + 1))) :
    ∃ c' : Z2 G (ModPowTateTwist χ r n),
      modPowLineH2Step χ r n (c : H2 G _) = (c' : H2 G _) ∧
      ∀ g h : G, c'.1 (g, h) = modPowReduce χ r (Nat.le_succ n) (c.1 (g, h)) := by
  dsimp only [modPowLineH2Step]
  refine ⟨cocyclesMap2 G _ G _ (.id G) (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom
    continuous_of_discreteTopology (modPowReduce_equivariant χ r (Nat.le_succ n)) c,
    explicitMap2_mk G _ G _ (.id G) (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom
      continuous_of_discreteTopology (modPowReduce_equivariant χ r (Nat.le_succ n)) c,
    fun g h ↦ cocyclesMap2_apply G _ G _ (.id G) (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom
      continuous_of_discreteTopology (modPowReduce_equivariant χ r (Nat.le_succ n)) c g h⟩

/-- Compatibility of `modPowLineH2Step` with `padicLineH2LevelProj`. -/
@[scoped simp]
theorem modPowLineH2Step_comp_levelProj {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    (modPowLineH2Step χ r n).comp (padicLineH2LevelProj χ r (n + 1)) =
      padicLineH2LevelProj χ r n := by
  refine AddMonoidHom.ext fun x ↦ ?_
  rw [AddMonoidHom.comp_apply]
  have hc := DFunLike.congr_fun (explicitMap2_comp G _ G _ (.id G)
    (padicProjModPow χ r (n + 1)).toAddMonoidHom (continuous_padicProjModPow χ r (n + 1))
    (padicProjModPow_equivariant χ r (n + 1)) G _ (.id G)
    (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom continuous_of_discreteTopology
    (modPowReduce_equivariant χ r (Nat.le_succ n))) x
  exact hc.symm.trans <| DFunLike.congr_fun (explicitMap2_congr_of_eq G _ G _ _ _ _ _ rfl
    (AddMonoidHom.ext fun a ↦
      LinearMap.congr_fun (modPowReduce_comp_padicProjModPow χ r (Nat.le_succ n)) a)) x

/-- Canonical homomorphism from `H2 G (PadicTateLine χ r)` to `ProjLim` of finite-level `H2`. -/
@[expose]
def padicLineH2ToProjLim {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    H2 G (PadicTateLine χ r) →+
      ProjLim (fun n ↦ H2 G (ModPowTateTwist χ r n)) (modPowLineH2Step χ r) :=
  ProjLim.lift (fun n ↦ H2 G (ModPowTateTwist χ r n)) (modPowLineH2Step χ r)
    (padicLineH2LevelProj χ r) (modPowLineH2Step_comp_levelProj χ r)

/-- `ℤ_[ℓ]`-linear promotion of `padicLineH2ToProjLim χ r`. -/
def padicLineH2ToProjLimLinear {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    H2 G (PadicTateLine χ r) →ₗ[ℤ_[ℓ]]
      ProjLim (fun n ↦ H2 G (ModPowTateTwist χ r n)) (modPowLineH2Step χ r) where
  toFun := padicLineH2ToProjLim χ r
  map_add' := map_add _
  map_smul' a x := ProjLim.ext fun n ↦ QuotientAddGroup.induction_on x fun c ↦ by
    rw [RingHom.id_apply, ProjLim.val_padicInt_smul_apply]
    change padicLineH2LevelProj χ r n
        (explicitCoeff2 G _ (padicLineScaleEnd χ r a) _ (c : H2 G _)) =
      PadicInt.toZModPow n a • padicLineH2LevelProj χ r n (c : H2 G _)
    have hsmul_zmod : ∀ (k : ZMod (ℓ ^ n)) (y : H2 G (ModPowTateTwist χ r n)),
        k • y = k.val • y := fun k y ↦ by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)) k.val y, ZMod.natCast_zmod_val]
    rw [hsmul_zmod, explicitCoeff2_padicLineScaleEnd_mk]
    obtain ⟨cL, hcL, hcL_val⟩ :=
      exists_rep_padicLineH2LevelProj_mk χ r n (padicLineScaleCocycle χ r a c)
    obtain ⟨cR, hcR, hcR_val⟩ := exists_rep_padicLineH2LevelProj_mk χ r n c
    rw [hcL, hcR, ← QuotientAddGroup.mk_nsmul]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    rw [hcL_val g h, AddSubgroup.coe_nsmul, Pi.smul_apply, hcR_val g h,
      padicLineScaleCocycle_apply]
    apply ModPowTateTwist.ext
    rw [val_padicProjModPow, ModPowTateTwist.val_nsmul, val_padicProjModPow]
    change PadicInt.toZModPow n (a * (c.1 (g, h)).val) =
      (PadicInt.toZModPow n a).val • PadicInt.toZModPow n (c.1 (g, h)).val
    rw [map_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Evaluation of `padicLineH2ToProjLimLinear χ r` as `padicLineH2ToProjLim χ r`. -/
@[scoped simp] theorem padicLineH2ToProjLimLinear_apply {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (x : H2 G (PadicTateLine χ r)) :
    padicLineH2ToProjLimLinear χ r x = padicLineH2ToProjLim χ r x := by rfl

private theorem exists_padic_cochain_of_step {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] {α : Type*} [TopologicalSpace α]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (f : ∀ n : ℕ, α → ModPowTateTwist χ r n)
    (hcont : ∀ n : ℕ, Continuous (f n))
    (hstep : ∀ (n : ℕ) (a : α), modPowReduce χ r (Nat.le_succ n) (f (n + 1) a) = f n a) :
    ∃ F : α → PadicTateLine χ r, Continuous F ∧
      ∀ (n : ℕ) (a : α), padicProjModPow χ r n (F a) = f n a := by
  have hle : ∀ {j k : ℕ} (h : j ≤ k) (a : α), modPowReduce χ r h (f k a) = f j a := by
    intro j k h a
    induction k, h using Nat.le_induction with
    | base => exact LinearMap.congr_fun (modPowReduce_self χ r j) (f j a)
    | succ k hjk ih =>
      rw [← modPowReduce_comp_modPowReduce χ r hjk (Nat.le_succ k), LinearMap.comp_apply,
        hstep k a, ih]
  let F : α → PadicTateLine χ r := fun a ↦
    (padicToInverseLimitEquiv χ r).symm ⟨fun n ↦ f n a, fun _ _ h ↦ hle h a⟩
  have hproj : ∀ (n : ℕ) (a : α), padicProjModPow χ r n (F a) = f n a := fun n a ↦
    congrArg (fun u : modPowInverseLimitSubmodule χ r ↦ u.1 n)
      ((padicToInverseLimitEquiv χ r).apply_symm_apply _)
  refine ⟨F, (isInducing_pi_padicProjModPow χ r).continuous_iff.mpr ?_, hproj⟩
  rw [show ((fun a n ↦ padicProjModPow χ r n a) ∘ F) = fun a n ↦ f n a from
    funext fun a ↦ funext fun n ↦ hproj n a]
  exact continuous_pi hcont

private theorem padicLine_eq_of_proj_eq {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) {x y : PadicTateLine χ r}
    (h : ∀ n : ℕ, padicProjModPow χ r n x = padicProjModPow χ r n y) : x = y :=
  PadicTateLine.ext <| PadicInt.ext_of_toZModPow.mp fun n ↦ congrArg ModPowTateTwist.val (h n)

/-- **Unconditional Surjectivity of `padicLineH2ToProjLim χ r`**. -/
theorem surjective_padicLineH2ToProjLim {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Surjective (padicLineH2ToProjLim χ r) := by
  intro y
  have hy_surj : ∀ n : ℕ, ∃ w : Z2 G (ModPowTateTwist χ r n), (w : H2 G _) = y.1 n :=
    fun n ↦ QuotientAddGroup.mk'_surjective _ (y.1 n)
  choose w hw using hy_surj
  have hrel : ∀ (n : ℕ) (z : Z2 G (ModPowTateTwist χ r n)), (z : H2 G _) = y.1 n →
      ∃ z' : Z2 G (ModPowTateTwist χ r (n + 1)), (z' : H2 G _) = y.1 (n + 1) ∧
        ∀ p : G × G, modPowReduce χ r (Nat.le_succ n) (z'.1 p) = z.1 p := fun n z hz ↦ by
    let red := modPowReduce χ r (Nat.le_succ n)
    have hred_eq : modPowLineH2Step χ r n (w (n + 1) : H2 G _) = (z : H2 G _) := by
      rw [hw (n + 1), y.2 n, hz]
    obtain ⟨cRed, hcRed, hcRed_val⟩ := exists_rep_modPowLineH2Step_mk χ r n (w (n + 1))
    rw [hcRed, QuotientAddGroup.eq] at hred_eq
    obtain ⟨b, hb_cont, hb_d1⟩ := mem_B2_iff.mp (AddSubgroup.mem_addSubgroupOf.mp hred_eq)
    let sec : ModPowTateTwist χ r n → ModPowTateTwist χ r (n + 1) :=
      fun a ↦ ⟨(a.val.val : ZMod (ℓ ^ (n + 1)))⟩
    have hsec : ∀ a, red (sec a) = a := fun a ↦ ModPowTateTwist.ext <| by
      rw [val_modPowReduce, map_natCast, ZMod.natCast_zmod_val]
    let b' : G → ModPowTateTwist χ r (n + 1) := sec ∘ b
    have hb'_cont : Continuous b' := continuous_of_discreteTopology.comp hb_cont
    let db' : Z2 G (ModPowTateTwist χ r (n + 1)) :=
      ⟨d1 G _ b', B2_le_Z2 G _ (mem_B2_iff.mpr ⟨b', hb'_cont, rfl⟩)⟩
    refine ⟨w (n + 1) + db', ?_, fun ⟨g, h⟩ ↦ ?_⟩
    · rw [QuotientAddGroup.mk_add,
        (QuotientAddGroup.eq_zero_iff db').mpr (mem_B2_iff.mpr ⟨b', hb'_cont, rfl⟩), add_zero]
      exact hw (n + 1)
    · have hd1_eq : red (d1 G _ b' (g, h)) = d1 G _ b (g, h) := by
        simp only [d1_apply, map_add, map_sub, b', comp_apply, hsec]
        rw [show red (g • sec (b h)) = g • red (sec (b h)) from
          modPowReduce_equivariant χ r (Nat.le_succ n) g (sec (b h)), hsec]
      have hpt := congrFun hb_d1 (g, h)
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
        hcRed_val g h] at hpt
      change red ((w (n + 1)).1 (g, h) + d1 G _ b' (g, h)) = z.1 (g, h)
      rw [map_add, hd1_eq, hpt, add_neg_cancel_left]
  let seq : ∀ n : ℕ, { z : Z2 G (ModPowTateTwist χ r n) // (z : H2 G _) = y.1 n } :=
    Nat.rec ⟨w 0, hw 0⟩ fun n ih ↦
      ⟨Classical.choose (hrel n ih.1 ih.2), (Classical.choose_spec (hrel n ih.1 ih.2)).1⟩
  obtain ⟨F, hF_cont, hF_proj⟩ := exists_padic_cochain_of_step χ r (fun n ↦ (seq n).1.1)
    (fun n ↦ (mem_Z2_iff.mp (seq n).1.2).1)
    (fun n p ↦ (Classical.choose_spec (hrel n (seq n).1 (seq n).2)).2 p)
  have hF_Z2 : F ∈ Z2 G (PadicTateLine χ r) := mem_Z2_iff.mpr ⟨hF_cont,
    d2_apply_eq_zero_iff.mp <| funext fun ⟨g, h, k⟩ ↦ padicLine_eq_of_proj_eq χ r fun n ↦ by
      have hz0 : d2 G _ (seq n).1.1 (g, h, k) = 0 :=
        congrFun (d2_apply_eq_zero_iff.mpr (mem_Z2_iff.mp (seq n).1.2).2) (g, h, k)
      simpa only [d2_apply, map_sub, map_add, padicProjModPow_equivariant, hF_proj, Pi.zero_apply,
        map_zero] using hz0⟩
  refine ⟨(⟨F, hF_Z2⟩ : Z2 G (PadicTateLine χ r)), ProjLim.ext fun n ↦ ?_⟩
  change padicLineH2LevelProj χ r n (⟨F, hF_Z2⟩ : Z2 G (PadicTateLine χ r)) = y.1 n
  obtain ⟨cP, hcP, hcP_val⟩ := exists_rep_padicLineH2LevelProj_mk χ r n ⟨F, hF_Z2⟩
  rw [hcP, ← (seq n).2]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
  rw [hcP_val g h]
  exact hF_proj n (g, h)

private lemma finite_Z1_of_finite_H1 {G A : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
    [ContinuousSMul G A] [Finite A] (hH1 : Finite (H1 G A)) :
    Finite (Z1 G A) := by
  have _ : Finite (H1 G A) := hH1
  let d0Map : A → B1 G A := fun a ↦ ⟨d0 G A a, d0_mem_B1 a⟩
  have hd0_surj : Surjective d0Map := fun b ↦ by
    obtain ⟨a, ha⟩ := mem_B1_iff.mp b.2
    exact ⟨a, Subtype.ext (funext fun g ↦ (d0_apply a g).trans (ha g))⟩
  have _ : Finite (B1 G A) := Finite.of_surjective d0Map hd0_surj
  let Bsub := (B1 G A).addSubgroupOf (Z1 G A)
  have _ : Finite Bsub := Finite.of_injective
    (fun x : Bsub ↦ (⟨x.1.1, AddSubgroup.mem_addSubgroupOf.mp x.2⟩ : B1 G A))
    fun x₁ x₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : B1 G A ↦ u.1) h))
  let enc : Z1 G A → H1 G A × Bsub := fun z ↦
    let q : H1 G A := QuotientAddGroup.mk z
    let z₀ : Z1 G A := Quotient.out q
    have hmem : z - z₀ ∈ Bsub := by
      have hq : QuotientAddGroup.mk (s := Bsub) z = QuotientAddGroup.mk (s := Bsub) z₀ :=
        (Quotient.out_eq q).symm
      have hneg : -z + z₀ ∈ Bsub := QuotientAddGroup.eq.mp hq
      simpa [sub_eq_add_neg, add_comm] using Bsub.neg_mem hneg
    (q, ⟨z - z₀, hmem⟩)
  refine Finite.of_injective enc fun z₁ z₂ henc ↦ ?_
  have hq : QuotientAddGroup.mk (s := Bsub) z₁ = QuotientAddGroup.mk (s := Bsub) z₂ :=
    congrArg Prod.fst henc
  have hb : z₁ - Quotient.out (QuotientAddGroup.mk (s := Bsub) z₁) =
      z₂ - Quotient.out (QuotientAddGroup.mk (s := Bsub) z₂) :=
    congrArg (fun p : H1 G A × Bsub ↦ p.2.1) henc
  rw [hq] at hb
  exact sub_left_inj.mp hb

/-- **Milnor `lim¹ = 0` Bijectivity of `padicLineH2ToProjLim χ r` Under Finite `H1`**. -/
theorem bijective_padicLineH2ToProjLim_of_finite_H1 {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin : ∀ n : ℕ, Finite (H1 G (ModPowTateTwist χ r n))) :
    Bijective (padicLineH2ToProjLim χ r) := by
  refine ⟨?_, surjective_padicLineH2ToProjLim χ r⟩
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  have hB2 : ∀ n : ℕ, ∃ b : C1 G (ModPowTateTwist χ r n),
      d1 G _ b.1 = padicProjModPow χ r n ∘ z.1 := fun n ↦ by
    have h0 : padicLineH2LevelProj χ r n (z : H2 G _) = 0 := congrArg (fun u ↦ u.1 n) hx
    obtain ⟨cP, hcP, hcP_val⟩ := exists_rep_padicLineH2LevelProj_mk χ r n z
    rw [hcP, QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨b, hb_cont, hb_eq⟩ := mem_B2_iff.mp (AddSubgroup.mem_addSubgroupOf.mp h0)
    exact ⟨⟨b, mem_C1_iff.mpr hb_cont⟩,
      hb_eq.trans (funext fun ⟨g, h⟩ ↦ hcP_val g h)⟩
  choose b₀ hb₀ using hB2
  let Fib (n : ℕ) :=
    { b : C1 G (ModPowTateTwist χ r n) // d1 G _ b.1 = padicProjModPow χ r n ∘ z.1 }
  have _ (n : ℕ) : T2Space (ModPowTateTwist χ r n) := DiscreteTopology.toT2Space
  have _ (n : ℕ) : Finite (Fib n) := by
    have _ : Finite (Z1 G (ModPowTateTwist χ r n)) := finite_Z1_of_finite_H1 (hfin n)
    refine Finite.of_injective (fun b : Fib n ↦ (⟨b.1.1 - (b₀ n).1, mem_Z1_iff.mpr
      ⟨(mem_C1_iff.mp b.1.2).sub (mem_C1_iff.mp (b₀ n).2),
        d1_apply_eq_zero_iff.mp (by rw [map_sub, b.2, hb₀ n, sub_self])⟩⟩ :
          Z1 G (ModPowTateTwist χ r n)))
      fun b₁ b₂ heq ↦ Subtype.ext <| Subtype.ext <|
        sub_left_inj.mp (congrArg (Subtype.val : Z1 G _ → _) heq)
  have _ (n : ℕ) : CompactSpace (Fib n) := Finite.compactSpace
  let τ (n : ℕ) : Fib (n + 1) → Fib n := fun b ↦
    ⟨⟨modPowReduce χ r (Nat.le_succ n) ∘ b.1.1,
      mem_C1_iff.mpr (continuous_of_discreteTopology.comp (mem_C1_iff.mp b.1.2))⟩,
      funext fun ⟨g, h⟩ ↦ by
      have hd1 : d1 G _ (modPowReduce χ r (Nat.le_succ n) ∘ b.1.1) (g, h) =
          modPowReduce χ r (Nat.le_succ n) (d1 G _ b.1.1 (g, h)) := by
        simp only [d1_apply, comp_apply, map_add, map_sub, modPowReduce_equivariant]
      rw [hd1, congrFun b.2 (g, h)]
      exact LinearMap.congr_fun (modPowReduce_comp_padicProjModPow χ r (Nat.le_succ n))
        (z.1 (g, h))⟩
  have hτ_cont (n : ℕ) : Continuous (τ n) :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun g ↦
      continuous_of_discreteTopology.comp
        ((continuous_apply g).comp (continuous_subtype_val.comp continuous_subtype_val))) _) _
  let K (N : ℕ) : Set (∀ n : ℕ, Fib n) := ⋂ k : Fin N, { s | τ k.1 (s (k.1 + 1)) = s k.1 }
  have hK_closed (N : ℕ) : IsClosed (K N) := isClosed_iInter fun k ↦
    isClosed_eq ((hτ_cont k.1).comp (continuous_apply (k.1 + 1))) (continuous_apply k.1)
  let extDown : ∀ N : ℕ, Fib N → (∀ n : ℕ, Fib n) :=
    Nat.rec (fun y n ↦ Nat.casesOn n y fun k ↦ ⟨b₀ (k + 1), hb₀ (k + 1)⟩) fun N rec y n ↦
      if _ : n ≤ N then rec (τ N y) n else if hEq : n = N + 1 then hEq ▸ y else ⟨b₀ n, hb₀ n⟩
  have htop_ext : ∀ (M : ℕ) (w : Fib M), extDown M w M = w := fun M w ↦ by
    cases M with
    | zero => rfl
    | succ M =>
      change (if _ : M + 1 ≤ M then _ else if hEq : M + 1 = M + 1 then hEq ▸ w else _) = w
      simp only [Nat.not_succ_le_self M, ↓reduceDIte]
  have hext_mem : ∀ (N : ℕ) (y : Fib N), extDown N y ∈ K N := by
    intro N
    induction N with
    | zero => exact fun _ ↦ Set.mem_iInter.mpr fun k ↦ Fin.elim0 k
    | succ N ih =>
      refine fun y ↦ Set.mem_iInter.mpr fun ⟨k, hk⟩ ↦ ?_
      by_cases hkN : k < N
      · have h1 : extDown (N + 1) y (k + 1) = extDown N (τ N y) (k + 1) :=
          dite_eq_left_of_eq_true (eq_true hkN)
        have h2 : extDown (N + 1) y k = extDown N (τ N y) k :=
          dite_eq_left_of_eq_true (eq_true hkN.le)
        change τ k (extDown (N + 1) y (k + 1)) = extDown (N + 1) y k
        rw [h1, h2]
        exact Set.mem_iInter.mp (ih (τ N y)) ⟨k, hkN⟩
      · have hk_eq : k = N := by omega
        subst hk_eq
        change τ k (extDown (k + 1) y (k + 1)) = extDown (k + 1) y k
        have hstepN : extDown (k + 1) y k = extDown k (τ k y) k :=
          dite_eq_left_of_eq_true (eq_true le_rfl)
        rw [htop_ext (k + 1) y, hstepN, htop_ext k (τ k y)]
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun N s hs ↦ Set.mem_iInter.mpr fun ⟨k, hk⟩ ↦
      Set.mem_iInter.mp hs ⟨k, Nat.lt_succ_of_lt hk⟩)
    (fun N ↦ ⟨extDown N ⟨b₀ N, hb₀ N⟩, hext_mem N ⟨b₀ N, hb₀ N⟩⟩)
    (hK_closed 0).isCompact hK_closed
  have hs_step : ∀ (n : ℕ) (g : G),
      modPowReduce χ r (Nat.le_succ n) ((s (n + 1)).1.1 g) = (s n).1.1 g := fun n g ↦
    congrFun (congrArg (fun u : Fib n ↦ u.1.1)
      (Set.mem_iInter.mp (Set.mem_iInter.mp hs (n + 1)) ⟨n, Nat.lt_succ_self n⟩)) g
  obtain ⟨B, hB_cont, hB_proj⟩ := exists_padic_cochain_of_step χ r (fun n ↦ (s n).1.1)
    (fun n ↦ mem_C1_iff.mp (s n).1.2) hs_step
  have hd1B : d1 G _ B = z.1 := funext fun ⟨g, h⟩ ↦ padicLine_eq_of_proj_eq χ r fun n ↦ by
    simpa only [d1_apply, map_add, map_sub, padicProjModPow_equivariant, hB_proj, comp_apply] using
      congrFun (s n).2 (g, h)
  exact (QuotientAddGroup.eq_zero_iff z).mpr (mem_B2_iff.mpr ⟨B, hB_cont, hd1B⟩)

/-- **Canonical `ℤ_[ℓ]`-Linear Projective-Limit Isomorphism for `H2 G (PadicTateLine χ r)`**. -/
def padicLineH2LinearEquivProjLim {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin : ∀ n : ℕ, Finite (H1 G (ModPowTateTwist χ r n))) :
    H2 G (PadicTateLine χ r) ≃ₗ[ℤ_[ℓ]]
      ProjLim (fun n ↦ H2 G (ModPowTateTwist χ r n)) (modPowLineH2Step χ r) :=
  LinearEquiv.ofBijective (padicLineH2ToProjLimLinear χ r)
    (bijective_padicLineH2ToProjLim_of_finite_H1 χ r hfin)

/-- Level-`n` coordinate evaluation of `padicLineH2LinearEquivProjLim`. -/
@[scoped simp] theorem val_padicLineH2LinearEquivProjLim_apply {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin : ∀ n : ℕ, Finite (H1 G (ModPowTateTwist χ r n)))
    (x : H2 G (PadicTateLine χ r)) (n : ℕ) :
    (padicLineH2LinearEquivProjLim χ r hfin x).1 n = padicLineH2LevelProj χ r n x := by rfl

/-- **Unconditional Milnor `ℤ_[ℓ]`-Linear Projective-Limit Isomorphism on `G_{F, S}`**:
discharges `Finite H1` unconditionally via `finite_h1_modPowTateTwist_sSup`. -/
@[expose]
def sSupPadicLineH2LinearEquivProjLim (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primeDivisorsSet F ℓ ⊆ S) (r : ℤ) :
    H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
        (PadicTateLine (sSupCyclotomicChar ℓ F S hSℓ) r) ≃ₗ[ℤ_[ℓ]]
      ProjLim (fun n ↦ H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) r n))
        (modPowLineH2Step (sSupCyclotomicChar ℓ F S hSℓ) r) :=
  padicLineH2LinearEquivProjLim (sSupCyclotomicChar ℓ F S hSℓ) r
    (finite_h1_modPowTateTwist_sSup ℓ hSfin hSℓ r)

/-- Level-`n` coordinate evaluation of `sSupPadicLineH2LinearEquivProjLim`. -/
@[scoped simp]
theorem val_sSupPadicLineH2LinearEquivProjLim_apply (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primeDivisorsSet F ℓ ⊆ S) (r : ℤ)
    (x : H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F S hSℓ) r)) (n : ℕ) :
    (sSupPadicLineH2LinearEquivProjLim ℓ hSfin hSℓ r x).1 n =
      padicLineH2LevelProj (sSupCyclotomicChar ℓ F S hSℓ) r n x := by
  change padicLineH2LevelProj (sSupCyclotomicChar ℓ F S hSℓ) r n x = _
  rfl

end PadicProjLim

/-! ### 2. Coherent Roots-of-Unity Tower and `CohomInverseLimit` Comparison -/

section CoherentRoots

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (F : Type u) [Field F] [CharZero F]

/-- Compatible tower of primitive `(ℓ ^ n)`-th roots of unity in `SeparableClosure F`. -/
@[expose]
def coherentSepPrimRoot : (n : ℕ) → {ζ : SeparableClosure F // IsPrimitiveRoot ζ (ℓ ^ n)} := fun
  | 0 => ⟨1, IsPrimitiveRoot.one⟩
  | 1 =>
    have _ : NeZero ((ℓ ^ 1 : ℕ) : F) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero 1 hℓ.out.ne_zero)⟩
    have _ : NeZero ((ℓ ^ 1 : ℕ) : AlgebraicClosure F) :=
      NeZero.nat_of_injective (algebraMap F (AlgebraicClosure F)).injective
    have _ : HasEnoughRootsOfUnity (AlgebraicClosure F) (ℓ ^ 1) :=
      IsSepClosed.hasEnoughRootsOfUnity (AlgebraicClosure F) (ℓ ^ 1)
    let hEx := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ 1)
    let ζSep : SeparableClosure F :=
      ⟨hEx.choose, mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F hEx.choose)⟩
    ⟨ζSep, (IsPrimitiveRoot.iff_def ζSep (ℓ ^ 1)).mpr
      ⟨Subtype.ext hEx.choose_spec.pow_eq_one, fun d hd ↦ hEx.choose_spec.dvd_of_pow_eq_one d
        ((SubmonoidClass.coe_pow ζSep d).symm.trans (congrArg Subtype.val hd))⟩⟩
  | n + 2 =>
    let prev := coherentSepPrimRoot (n + 1)
    let hEx := IsAlgClosed.exists_pow_nat_eq (prev.1 : AlgebraicClosure F) hℓ.out.pos
    let ξSep : SeparableClosure F :=
      ⟨hEx.choose, mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F hEx.choose)⟩
    have hξSep_pow : ξSep ^ ℓ = prev.1 := Subtype.ext hEx.choose_spec
    ⟨ξSep, by
      have hpow_one : ξSep ^ ℓ ^ (n + 2) = 1 := by
        rw [pow_succ' ℓ (n + 1), pow_mul, hξSep_pow, prev.2.pow_eq_one]
      obtain ⟨k, _, hord⟩ := (Nat.dvd_prime_pow hℓ.out).mp (orderOf_dvd_of_pow_eq_one hpow_one)
      have hk_eq : k = n + 2 := by
        by_contra hk_ne
        have h1 : ξSep ^ ℓ ^ (n + 1) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hord ▸ pow_dvd_pow ℓ (by omega : k ≤ n + 1))
        have h2 : prev.1 ^ ℓ ^ n = 1 := by
          rw [← hξSep_pow, ← pow_mul, ← pow_succ' ℓ n]
          exact h1
        exact absurd (Nat.le_of_dvd (pow_pos hℓ.out.pos n) (prev.2.dvd_of_pow_eq_one (ℓ ^ n) h2))
          (not_le_of_gt (pow_lt_pow_right₀ hℓ.out.one_lt (Nat.lt_succ_self n)))
      rw [hk_eq] at hord
      exact (IsPrimitiveRoot.iff_def ξSep (ℓ ^ (n + 2))).mpr
        ⟨hpow_one, fun d hd ↦ hord ▸ orderOf_dvd_of_pow_eq_one hd⟩⟩

/-- Tower relation `ζ_{n+1} ^ ℓ = ζ_n` for `coherentSepPrimRoot`. -/
theorem coherentSepPrimRoot_pow_ell (n : ℕ) :
    (coherentSepPrimRoot ℓ F (n + 1)).1 ^ ℓ = (coherentSepPrimRoot ℓ F n).1 := by
  cases n with
  | zero => simpa [coherentSepPrimRoot] using (coherentSepPrimRoot ℓ F 1).2.pow_eq_one
  | succ m =>
    exact Subtype.ext (IsAlgClosed.exists_pow_nat_eq
      ((coherentSepPrimRoot ℓ F (m + 1)).1 : AlgebraicClosure F) hℓ.out.pos).choose_spec

/-- Additive generator of `KummerCoeff F (ℓ ^ n)` attached to `coherentSepPrimRoot ℓ F n`. -/
@[expose]
def coherentKummerGen (n : ℕ) : KummerCoeff F (ℓ ^ n) :=
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  Additive.ofMul (rootsOfUnity.mkOfPowEq (coherentSepPrimRoot ℓ F n).1
    (coherentSepPrimRoot ℓ F n).2.pow_eq_one)

/-- Underlying `SeparableClosure F` element of `coherentKummerGen ℓ F n`. -/
@[scoped simp]
theorem coe_toMul_coherentKummerGen (n : ℕ) :
    ((((coherentKummerGen ℓ F n).toMul :
        rootsOfUnity (ℓ ^ n) (SeparableClosure F)) : (SeparableClosure F)ˣ) :
      SeparableClosure F) = (coherentSepPrimRoot ℓ F n).1 := by
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  unfold coherentKummerGen
  rfl

private lemma kummerCoeffPow_coherentKummerGen (n : ℕ) :
    kummerCoeffPow F (pow_dvd_pow ℓ (Nat.le_succ n)) (coherentKummerGen ℓ F (n + 1)) =
      coherentKummerGen ℓ F n := by
  have hdiv : ℓ ^ (n + 1) / ℓ ^ n = ℓ := by
    rw [pow_succ, Nat.mul_div_cancel_left ℓ (pow_pos hℓ.out.pos n)]
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  rw [coe_toMul_kummerCoeffPow, hdiv]
  exact coherentSepPrimRoot_pow_ell ℓ F n

/-- Galois action on `coherentKummerGen ℓ F n` via `continuousLocalCyclotomicCharacter ℓ F`. -/
theorem smul_coherentKummerGen (n : ℕ) (σ : Field.absoluteGaloisGroup F) :
    (TauCeti.absoluteGaloisGroupRestrictEquiv F σ) • coherentKummerGen ℓ F n =
      (((continuousLocalCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) •
        coherentKummerGen ℓ F n := by
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let c : ZMod (ℓ ^ n) := ((continuousLocalCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n
  rw [show c • coherentKummerGen ℓ F n = c.val • coherentKummerGen ℓ F n by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)) c.val, ZMod.natCast_zmod_val]]
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  apply Subtype.ext
  simp only [coherentKummerGen, Additive.toMul_smul, toMul_nsmul, rootsOfUnity.coe_smul,
    Subgroup.coe_pow, Units.val_pow_eq_pow_val, AlgEquiv.smul_units_def, toMul_ofMul,
    rootsOfUnity.val_mkOfPowEq_coe]
  let ζ := (coherentSepPrimRoot ℓ F n).1
  have hc_eq : c = ((cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]).toZModPow n := by
    dsimp only [c]
    rw [continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_apply]
  calc ((TauCeti.absoluteGaloisGroupRestrictEquiv F σ ζ : SeparableClosure F) : AlgebraicClosure F)
    _ = DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ (ζ : AlgebraicClosure F) :=
        TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) σ ζ
    _ = σ.toRingEquiv (ζ : AlgebraicClosure F) := rfl
    _ = (ζ : AlgebraicClosure F) ^ c.val := by
        rw [hc_eq]
        exact cyclotomicCharacter.spec ℓ σ.toRingEquiv (ζ : AlgebraicClosure F)
          (congrArg Subtype.val (coherentSepPrimRoot ℓ F n).2.pow_eq_one)
    _ = ((ζ ^ c.val : SeparableClosure F) : AlgebraicClosure F) :=
        (SubmonoidClass.coe_pow ζ c.val).symm

private lemma coherentPrimRootUnit (n : ℕ) :
    IsPrimitiveRoot
      ((coherentSepPrimRoot ℓ F n).2.isUnit (pow_ne_zero n hℓ.out.ne_zero)).unit (ℓ ^ n) :=
  IsPrimitiveRoot.coe_units_iff.mp (by simpa using (coherentSepPrimRoot ℓ F n).2)

private def coherentZModEquivKummerCoeff (n : ℕ) :
    ZMod (ℓ ^ n) ≃ₗ[ZMod (ℓ ^ n)] KummerCoeff F (ℓ ^ n) :=
  let _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  { (coherentPrimRootUnit ℓ F n).zmodEquivRootsOfUnity with
    map_smul' := ZMod.map_smul (coherentPrimRootUnit ℓ F n).zmodEquivRootsOfUnity }

private lemma coherentZModEquivKummerCoeff_one (n : ℕ) :
    coherentZModEquivKummerCoeff ℓ F n 1 = coherentKummerGen ℓ F n := by
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  unfold coherentZModEquivKummerCoeff
  dsimp +zetaHave only
  refine Additive.toMul.injective (Subtype.ext ?_)
  have h1 := IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast
    (coherentPrimRootUnit ℓ F n) 1
  rw [Nat.cast_one, pow_one] at h1
  exact h1.trans (Units.ext (IsUnit.unit_spec _))

/-- Canonical additive isomorphism `ModPowTateTwist χ_F 2 n ≃+ KummerTensorSquare F (ℓ ^ n)`. -/
def modPowTwoEquivKummerTensorSquare (n : ℕ) :
    ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n ≃+
      KummerTensorSquare F (ℓ ^ n) :=
  (ModPowTateTwist.toZModAddEquiv (continuousLocalCyclotomicCharacter ℓ F) 2 n).trans
    (((TensorProduct.lid (ZMod (ℓ ^ n)) (ZMod (ℓ ^ n))).symm.trans
      (TensorProduct.congr (coherentZModEquivKummerCoeff ℓ F n)
        (coherentZModEquivKummerCoeff ℓ F n))).trans
      (equivTensorProduct F (ℓ ^ n)).symm).toAddEquiv

/-- Explicit generator formula for `modPowTwoEquivKummerTensorSquare ℓ F n`. -/
theorem modPowTwoEquivKummerTensorSquare_apply (n : ℕ)
    (x : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n) :
    modPowTwoEquivKummerTensorSquare ℓ F n x =
      x.val • tmul F (ℓ ^ n) (coherentKummerGen ℓ F n) (coherentKummerGen ℓ F n) := by
  have he1_one := coherentZModEquivKummerCoeff_one ℓ F n
  have he1_apply : coherentZModEquivKummerCoeff ℓ F n x.val =
      x.val • coherentKummerGen ℓ F n := by
    have hsm := map_smul (coherentZModEquivKummerCoeff ℓ F n) x.val (1 : ZMod (ℓ ^ n))
    rw [smul_eq_mul, mul_one, he1_one] at hsm
    exact hsm
  unfold modPowTwoEquivKummerTensorSquare
  change (equivTensorProduct F (ℓ ^ n)).symm
    (coherentZModEquivKummerCoeff ℓ F n 1 ⊗ₜ[ZMod (ℓ ^ n)]
      coherentZModEquivKummerCoeff ℓ F n x.val) = _
  rw [he1_one, he1_apply, equivTensorProduct_symm_tmul, tmul_smul_right_zmod]

private lemma modPowTwoEquivKummerTensorSquare_smul (n : ℕ) (σ : Field.absoluteGaloisGroup F)
    (x : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n) :
    modPowTwoEquivKummerTensorSquare ℓ F n (σ • x) =
      (TauCeti.absoluteGaloisGroupRestrictEquiv F σ) •
        modPowTwoEquivKummerTensorSquare ℓ F n x := by
  rw [modPowTwoEquivKummerTensorSquare_apply, modPowTwoEquivKummerTensorSquare_apply,
    ← smul_comm x.val, smul_tmul, smul_coherentKummerGen, smul_tmul_left_zmod,
    tmul_smul_right_zmod, smul_smul, smul_smul, ModPowTateTwist.val_smul, charScalar_apply,
    charPow_apply, zpow_two, Units.val_mul, map_mul]
  ring_nf

omit [Fact ℓ.Prime] [CharZero F] in
private def galRestrictSymmHom : AbsoluteGaloisGroup F →ₜ* Field.absoluteGaloisGroup F where
  toMonoidHom := (TauCeti.absoluteGaloisGroupRestrictEquiv F).symm.toMonoidHom
  continuous_toFun := (TauCeti.absoluteGaloisGroupRestrictEquiv F).symm.continuous

omit [Fact ℓ.Prime] [CharZero F] in
private def galRestrictHom : Field.absoluteGaloisGroup F →ₜ* AbsoluteGaloisGroup F where
  toMonoidHom := (TauCeti.absoluteGaloisGroupRestrictEquiv F).toMonoidHom
  continuous_toFun := (TauCeti.absoluteGaloisGroupRestrictEquiv F).continuous

private lemma modPowTwoEquiv_galSymm_smul (n : ℕ) (g : AbsoluteGaloisGroup F)
    (x : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n) :
    (modPowTwoEquivKummerTensorSquare ℓ F n).toAddMonoidHom ((galRestrictSymmHom F g) • x) =
      g • (modPowTwoEquivKummerTensorSquare ℓ F n).toAddMonoidHom x := by
  dsimp only [AddEquiv.coe_toAddMonoidHom, galRestrictSymmHom, ContinuousMonoidHom.coe_mk]
  exact (modPowTwoEquivKummerTensorSquare_smul ℓ F n
    ((TauCeti.absoluteGaloisGroupRestrictEquiv F).symm g) x).trans
    (congrArg (· • modPowTwoEquivKummerTensorSquare ℓ F n x)
      ((TauCeti.absoluteGaloisGroupRestrictEquiv F).apply_symm_apply g))

private def galoisModPowFwdHom (n : ℕ) :
    H2 (Field.absoluteGaloisGroup F)
        (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n) →+
      H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (ℓ ^ n)) :=
  explicitMap2 (Field.absoluteGaloisGroup F)
    (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n)
    (AbsoluteGaloisGroup F) (KummerTensorSquare F (ℓ ^ n))
    (galRestrictSymmHom F) (modPowTwoEquivKummerTensorSquare ℓ F n).toAddMonoidHom
    continuous_of_discreteTopology (modPowTwoEquiv_galSymm_smul ℓ F n)

/-- Canonical degree-`2` Galois cohomology isomorphism between `ModPowTateTwist χ_F 2 n` and
`KummerTensorSquare F (ℓ ^ n)`. -/
def galoisModPowTwoH2EquivKummer (n : ℕ) :
    H2 (Field.absoluteGaloisGroup F)
        (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n) ≃+
      H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (ℓ ^ n)) :=
  let eGal := TauCeti.absoluteGaloisGroupRestrictEquiv F
  let bwd := explicitMap2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (ℓ ^ n))
    (Field.absoluteGaloisGroup F) (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n)
    (galRestrictHom F) (modPowTwoEquivKummerTensorSquare ℓ F n).symm.toAddMonoidHom
    continuous_of_discreteTopology
    (fun σ z ↦ (modPowTwoEquivKummerTensorSquare ℓ F n).injective (by
      dsimp only [AddEquiv.coe_toAddMonoidHom, galRestrictHom, ContinuousMonoidHom.coe_mk]
      rw [AddEquiv.apply_symm_apply, modPowTwoEquivKummerTensorSquare_smul,
        AddEquiv.apply_symm_apply]
      rfl))
  AddEquiv.ofBijective (galoisModPowFwdHom ℓ F n) ⟨fun a b hab ↦ by
    have hleft : ∀ x, bwd (galoisModPowFwdHom ℓ F n x) = x :=
      fun x ↦ QuotientAddGroup.induction_on x fun c ↦ by
        dsimp only [galoisModPowFwdHom, bwd]
        rw [explicitMap2_mk, explicitMap2_mk]
        refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨σ₁, σ₂⟩ ↦ ?_))
        rw [cocyclesMap2_apply, cocyclesMap2_apply]
        exact (modPowTwoEquivKummerTensorSquare ℓ F n).symm_apply_apply _ |>.trans
          (congrArg c.1 (Prod.ext (eGal.symm_apply_apply σ₁) (eGal.symm_apply_apply σ₂)))
    exact (hleft a).symm.trans ((congrArg bwd hab).trans (hleft b)),
    fun y ↦ ⟨bwd y, QuotientAddGroup.induction_on y fun c ↦ by
      dsimp only [galoisModPowFwdHom, bwd]
      rw [explicitMap2_mk, explicitMap2_mk]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
      rw [cocyclesMap2_apply, cocyclesMap2_apply]
      exact (modPowTwoEquivKummerTensorSquare ℓ F n).apply_symm_apply _ |>.trans
        (congrArg c.1 (Prod.ext (eGal.apply_symm_apply g₁) (eGal.apply_symm_apply g₂)))⟩⟩

private lemma galoisModPowTwoH2EquivKummer_apply (n : ℕ)
    (x : H2 (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n)) :
    galoisModPowTwoH2EquivKummer ℓ F n x = galoisModPowFwdHom ℓ F n x :=
  rfl

/-- Tower compatibility of `galoisModPowTwoH2EquivKummer` with `modPowLineH2Step`. -/
theorem cohomTransition_galoisModPowTwoH2EquivKummer (n : ℕ)
    (x : H2 (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 (n + 1))) :
    cohomTransition F (pow_dvd_pow ℓ (Nat.le_succ n))
        (galoisModPowTwoH2EquivKummer ℓ F (n + 1) x) =
      galoisModPowTwoH2EquivKummer ℓ F n
        (modPowLineH2Step (continuousLocalCyclotomicCharacter ℓ F) 2 n x) := by
  have hcoeff : ∀ m : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 (n + 1),
      kummerTensorPow F (pow_dvd_pow ℓ (Nat.le_succ n))
          (modPowTwoEquivKummerTensorSquare ℓ F (n + 1) m) =
        modPowTwoEquivKummerTensorSquare ℓ F n
          (modPowReduce (continuousLocalCyclotomicCharacter ℓ F) 2 (Nat.le_succ n) m) := fun m ↦ by
    have _ : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hℓ.out.ne_zero⟩
    rw [modPowTwoEquivKummerTensorSquare_apply, modPowTwoEquivKummerTensorSquare_apply]
    have hm_nsmul : m.val • tmul F (ℓ ^ (n + 1)) (coherentKummerGen ℓ F (n + 1))
        (coherentKummerGen ℓ F (n + 1)) = m.val.val • tmul F (ℓ ^ (n + 1))
        (coherentKummerGen ℓ F (n + 1)) (coherentKummerGen ℓ F (n + 1)) := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (n + 1))) m.val.val, ZMod.natCast_zmod_val]
    have hcast_eq : (modPowReduce (continuousLocalCyclotomicCharacter ℓ F) 2
        (Nat.le_succ n) m).val = (m.val.val : ZMod (ℓ ^ n)) :=
      (val_modPowReduce _ _ _ m).trans
        ((congrArg _ (ZMod.natCast_zmod_val m.val).symm).trans (map_natCast _ m.val.val))
    rw [hm_nsmul, map_nsmul, kummerTensorPow_tmul, kummerCoeffPow_coherentKummerGen,
      hcast_eq, Nat.cast_smul_eq_nsmul]
  exact QuotientAddGroup.induction_on x fun c ↦ by
    obtain ⟨cStep, hcStep, hcStep_val⟩ :=
      exists_rep_modPowLineH2Step_mk (continuousLocalCyclotomicCharacter ℓ F) 2 n c
    rw [cohomTransition_def, hcStep, galoisModPowTwoH2EquivKummer_apply,
      galoisModPowTwoH2EquivKummer_apply]
    dsimp only [galoisModPowFwdHom]
    rw [explicitMap2_mk, explicitCoeff2_mk, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g₁ g₂).trans ?_
    refine (congrArg (kummerTensorPow F (pow_dvd_pow ℓ (Nat.le_succ n)))
      (cocyclesMap2_apply _ _ _ _ _ _ _ _ c g₁ g₂)).trans ?_
    refine (hcoeff _).trans ?_
    refine (congrArg (modPowTwoEquivKummerTensorSquare ℓ F n) (hcStep_val _ _).symm).trans ?_
    symm
    exact cocyclesMap2_apply _ _ _ _ _ _ _ _ cStep g₁ g₂

private lemma cohomTransition_pow_le_galoisModPow {j k : ℕ} (hjk : j ≤ k)
    (x : ProjLim (fun n ↦ H2 (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2 n))
      (modPowLineH2Step (continuousLocalCyclotomicCharacter ℓ F) 2)) :
    cohomTransition F (pow_dvd_pow ℓ hjk) (galoisModPowTwoH2EquivKummer ℓ F k (x.1 k)) =
      galoisModPowTwoH2EquivKummer ℓ F j (x.1 j) := by
  induction k, hjk using Nat.le_induction with
  | base =>
    exact DFunLike.congr_fun (cohomTransition_id F (pow_ne_zero j hℓ.out.ne_zero)) _
  | succ m hjm ih =>
    rw [← cohomTransition_comp F (pow_ne_zero j hℓ.out.ne_zero)
        (pow_dvd_pow ℓ hjm) (pow_dvd_pow ℓ m.le_succ),
      AddMonoidHom.comp_apply, cohomTransition_galoisModPowTwoH2EquivKummer, x.2 m, ih]

/-- Canonical `ℤ_[ℓ]`-linear comparison map from `H2 G_F (PadicTateLine χ_F 2)` into
`CohomInverseLimit F ℓ`. -/
def absPadicLineH2ToCohomLim :
    H2 (Field.absoluteGaloisGroup F)
        (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2) →ₗ[ℤ_[ℓ]]
      CohomInverseLimit F ℓ where
  toFun x :=
    ⟨fun n ↦ galoisModPowTwoH2EquivKummer ℓ F n
        (padicLineH2LevelProj (continuousLocalCyclotomicCharacter ℓ F) 2 n x),
      fun {_ _} hjk ↦ cohomTransition_pow_le_galoisModPow ℓ F hjk
        (padicLineH2ToProjLim (continuousLocalCyclotomicCharacter ℓ F) 2 x)⟩
  map_add' x y := Subtype.ext <| funext fun n ↦ by
    change galoisModPowTwoH2EquivKummer ℓ F n (padicLineH2LevelProj _ 2 n (x + y)) =
      galoisModPowTwoH2EquivKummer ℓ F n (padicLineH2LevelProj _ 2 n x) +
        galoisModPowTwoH2EquivKummer ℓ F n (padicLineH2LevelProj _ 2 n y)
    rw [map_add, map_add]
  map_smul' a x := cohomInverseLimit_ext F fun n ↦ by
    rw [RingHom.id_apply, cohomInverseLimitProj_smul_padicInt]
    have hlin := congrArg (fun u : ProjLim _ _ ↦ u.1 n)
      ((padicLineH2ToProjLimLinear (continuousLocalCyclotomicCharacter ℓ F) 2).map_smul a x)
    change galoisModPowTwoH2EquivKummer ℓ F n ((padicLineH2ToProjLimLinear _ 2 (a • x)).1 n) =
      PadicInt.toZModPow n a • galoisModPowTwoH2EquivKummer ℓ F n (padicLineH2LevelProj _ 2 n x)
    rw [hlin, ProjLim.val_padicInt_smul_apply]
    let c := PadicInt.toZModPow n a
    change galoisModPowTwoH2EquivKummer ℓ F n (c • padicLineH2LevelProj _ 2 n x) =
      c • galoisModPowTwoH2EquivKummer ℓ F n (padicLineH2LevelProj _ 2 n x)
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- Level-`n` projection of `absPadicLineH2ToCohomLim`. -/
@[scoped simp]
theorem cohomInverseLimitProj_absPadicLineH2ToCohomLim (n : ℕ)
    (x : H2 (Field.absoluteGaloisGroup F)
      (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2)) :
    cohomInverseLimitProj F ℓ n (absPadicLineH2ToCohomLim ℓ F x) =
      galoisModPowTwoH2EquivKummer ℓ F n
        (padicLineH2LevelProj (continuousLocalCyclotomicCharacter ℓ F) 2 n x) := by
  rfl

end CoherentRoots

section SSupCohomLim

variable (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
  (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primeDivisorsSet F ℓ ⊆ S)

private def modPowCoeffIdPlc {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂] (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ)
    (r : ℤ) (n : ℕ) :
    ModPowTateTwist χ₁ r n →+ ModPowTateTwist χ₂ r n where
  toFun x := ⟨x.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma modPowCoeffIdPlc_sSupMk_smul (n : ℕ) (σ : Field.absoluteGaloisGroup F)
    (x : ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) 2 n) :
    modPowCoeffIdPlc ℓ (sSupCyclotomicChar ℓ F S hSℓ)
        (continuousLocalCyclotomicCharacter ℓ F) 2 n (sSupMk F S σ • x) =
      σ • modPowCoeffIdPlc ℓ (sSupCyclotomicChar ℓ F S hSℓ)
        (continuousLocalCyclotomicCharacter ℓ F) 2 n x := by
  apply ModPowTateTwist.ext
  change (((charPow (sSupCyclotomicChar ℓ F S hSℓ) 2 (sSupMk F S σ) : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]).toZModPow n) * x.val =
    (((charPow (continuousLocalCyclotomicCharacter ℓ F) 2 σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) *
      x.val
  rw [charPow_apply, charPow_apply, sSupCyclotomicChar_mk, continuousLocalCyclotomicCharacter_apply]

/-- Level-`n` Galois cohomology inflation-comparison map from `G_{F, S}` into
`H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (ℓ ^ n))`. -/
def sSupH2ToKummerLevel (n : ℕ) :
    H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) 2 n) →+
      H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (ℓ ^ n)) :=
  (galoisModPowTwoH2EquivKummer ℓ F n).toAddMonoidHom.comp
    (explicitMap2 _ _ _ _ (sSupMk F S)
      (modPowCoeffIdPlc ℓ (sSupCyclotomicChar ℓ F S hSℓ)
        (continuousLocalCyclotomicCharacter ℓ F) 2 n)
      continuous_of_discreteTopology (modPowCoeffIdPlc_sSupMk_smul ℓ F S hSℓ n))

/-- Cocycle-level evaluation of `sSupH2ToKummerLevel` on `Z2`. -/
theorem exists_rep_sSupH2ToKummerLevel_mk (n : ℕ)
    (c : Z2 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) 2 n)) :
    ∃ cK : Z2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (ℓ ^ n)),
      sSupH2ToKummerLevel ℓ F S hSℓ n (c : H2 _ _) = (cK : H2 _ _) ∧
      ∀ g h : AbsoluteGaloisGroup F,
        cK.1 (g, h) =
          (c.1 (sSupMk F S ((TauCeti.absoluteGaloisGroupRestrictEquiv F).symm g),
            sSupMk F S ((TauCeti.absoluteGaloisGroupRestrictEquiv F).symm h))).val •
            tmul F (ℓ ^ n) (coherentKummerGen ℓ F n) (coherentKummerGen ℓ F n) := by
  let c₁ := cocyclesMap2 _ _ _ _ (sSupMk F S)
    (modPowCoeffIdPlc ℓ (sSupCyclotomicChar ℓ F S hSℓ)
      (continuousLocalCyclotomicCharacter ℓ F) 2 n)
    continuous_of_discreteTopology (modPowCoeffIdPlc_sSupMk_smul ℓ F S hSℓ n) c
  let cK := cocyclesMap2 _ _ _ _ (galRestrictSymmHom F)
    (modPowTwoEquivKummerTensorSquare ℓ F n).toAddMonoidHom
    continuous_of_discreteTopology (modPowTwoEquiv_galSymm_smul ℓ F n) c₁
  refine ⟨cK, ?_, fun g h ↦ ?_⟩
  · dsimp only [sSupH2ToKummerLevel, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [explicitMap2_mk, galoisModPowTwoH2EquivKummer_apply]
    dsimp only [galoisModPowFwdHom]
    rw [explicitMap2_mk]
  · dsimp only [cK, c₁]
    rw [cocyclesMap2_apply, cocyclesMap2_apply, AddEquiv.coe_toAddMonoidHom,
      modPowTwoEquivKummerTensorSquare_apply]
    rfl

/-- Compatibility of `sSupH2ToKummerLevel` with `sSupToAbsPadicLineH2` and `padicLineH2LevelProj`.
-/
theorem sSupH2ToKummerLevel_levelProj (n : ℕ)
    (y : H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F S hSℓ) 2)) :
    sSupH2ToKummerLevel ℓ F S hSℓ n
        (padicLineH2LevelProj (sSupCyclotomicChar ℓ F S hSℓ) 2 n y) =
      cohomInverseLimitProj F ℓ n
        (absPadicLineH2ToCohomLim ℓ F (sSupToAbsPadicLineH2 ℓ hSℓ 2 y)) := by
  refine QuotientAddGroup.induction_on y fun c ↦ ?_
  obtain ⟨c', hc', hval⟩ := exists_rep_sSupToAbsPadicLineH2_mk ℓ hSℓ 2 c
  rw [hc', cohomInverseLimitProj_absPadicLineH2ToCohomLim]
  dsimp only [sSupH2ToKummerLevel, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    padicLineH2LevelProj]
  apply congrArg (galoisModPowTwoH2EquivKummer ℓ F n)
  rw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨σ₁, σ₂⟩ ↦ ?_))
  rw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
  apply ModPowTateTwist.ext
  change (padicProjModPow _ 2 n (c.1 (sSupMk F S σ₁, sSupMk F S σ₂))).val =
    (padicProjModPow _ 2 n (c'.1 (σ₁, σ₂))).val
  rw [val_padicProjModPow, val_padicProjModPow, hval σ₁ σ₂]

/-- Level-`n` degree-`2` inflation homomorphism along `S₁ ⊆ S₂` on `ModPowTateTwist`. -/
def sSupEnlargeModPowH2 {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ℓ : primeDivisorsSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂) (r : ℤ) (n : ℕ) :
    H2 Gal(↥(sSup (unramifiedGenSet F S₁))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F S₁ hS₁ℓ) r n) →+
      H2 Gal(↥(sSup (unramifiedGenSet F S₂))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)) r n) :=
  let χ₁ := sSupCyclotomicChar ℓ F S₁ hS₁ℓ
  let χ₂ := sSupCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)
  explicitMap2 _ _ _ _ (sSupPlaceMonoHom hS) (modPowCoeffIdPlc ℓ χ₁ χ₂ r n)
    continuous_of_discreteTopology fun g x ↦ ModPowTateTwist.ext <| by
      change (((charPow χ₁ r (sSupPlaceMonoHom hS g) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) * x.val =
        (((charPow χ₂ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) * x.val
      rw [charPow_apply, charPow_apply, sSupCyclotomicChar_placeMonoHom]

/-- Cocycle-level evaluation of `sSupEnlargeModPowH2`. -/
theorem exists_rep_sSupEnlargeModPowH2_mk {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ℓ : primeDivisorsSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂) (r : ℤ) (n : ℕ)
    (c : Z2 Gal(↥(sSup (unramifiedGenSet F S₁))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F S₁ hS₁ℓ) r n)) :
    ∃ c' : Z2 Gal(↥(sSup (unramifiedGenSet F S₂))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)) r n),
      sSupEnlargeModPowH2 ℓ F hS₁ℓ hS r n (c : H2 _ _) = (c' : H2 _ _) ∧
      ∀ g₁ g₂ : Gal(↥(sSup (unramifiedGenSet F S₂))/F),
        (c'.1 (g₁, g₂)).val =
          (c.1 (sSupPlaceMonoHom hS g₁, sSupPlaceMonoHom hS g₂)).val := by
  dsimp only [sSupEnlargeModPowH2]
  rw [explicitMap2_mk]
  refine ⟨_, rfl, fun g₁ g₂ ↦ ?_⟩
  rw [cocyclesMap2_apply]
  rfl

/-- Compatibility of `padicLineH2LevelProj` with `sSupEnlargePadicLineH2`. -/
theorem padicLineH2LevelProj_sSupEnlarge {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ℓ : primeDivisorsSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂) (r : ℤ) (n : ℕ)
    (y : H2 Gal(↥(sSup (unramifiedGenSet F S₁))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F S₁ hS₁ℓ) r)) :
    padicLineH2LevelProj (sSupCyclotomicChar ℓ F S₂ (hS₁ℓ.trans hS)) r n
        (sSupEnlargePadicLineH2 ℓ hS₁ℓ hS r y) =
      sSupEnlargeModPowH2 ℓ F hS₁ℓ hS r n
        (padicLineH2LevelProj (sSupCyclotomicChar ℓ F S₁ hS₁ℓ) r n y) := by
  refine QuotientAddGroup.induction_on y fun c ↦ ?_
  obtain ⟨c', hc', hval⟩ := exists_rep_sSupEnlargePadicLineH2_mk ℓ hS₁ℓ hS r c
  refine (congrArg _ hc').trans ?_
  dsimp only [padicLineH2LevelProj, sSupEnlargeModPowH2]
  refine (explicitMap2_mk _ _ _ _ _ _ _ _ c').trans ?_
  symm
  refine (congrArg (explicitMap2 _ _ _ _ (sSupPlaceMonoHom hS) _ _ _)
    (explicitMap2_mk _ _ _ _ _ _ _ _ c)).trans ?_
  refine (explicitMap2_mk _ _ _ _ _ _ _ _ _).trans ?_
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
  refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g₁ g₂).trans ?_
  refine (congrArg (modPowCoeffIdPlc ℓ _ _ r n)
    (cocyclesMap2_apply _ _ _ _ _ _ _ _ c _ _)).trans ?_
  symm
  refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ c' g₁ g₂).trans ?_
  apply ModPowTateTwist.ext
  change (padicProjModPow _ r n (c'.1 (g₁, g₂))).val =
    (padicProjModPow _ r n (c.1 (sSupPlaceMonoHom hS g₁, sSupPlaceMonoHom hS g₂))).val
  rw [val_padicProjModPow, val_padicProjModPow, hval g₁ g₂]

end SSupCohomLim

/-! ### 3. Valuation Support Finiteness and Dedekind `T`-Unit Radical Unramifiedness -/

section TUnitSupport

/-- The set of height-one primes of `𝓞 F` at which a field unit `a : Fˣ` has non-unit valuation. -/
@[expose]
def valSupportSet (F : Type u) [Field F] [NumberField F] (a : Fˣ) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v : HeightOneSpectrum (𝓞 F) | v.valuation F (a : F) ≠ 1}

/-- Membership characterization for `valSupportSet F a`. -/
@[scoped simp]
theorem mem_valSupportSet_iff {F : Type u} [Field F] [NumberField F] {a : Fˣ}
    {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ valSupportSet F a ↔ v.valuation F (a : F) ≠ 1 := by
  rfl

/-- Finiteness of `valSupportSet F a` over any number field `F`. -/
theorem finite_valSupportSet (F : Type u) [Field F] [NumberField F] (a : Fˣ) :
    (valSupportSet F a).Finite := by
  obtain ⟨r, s, hs_mem, hdiv⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs_mem
  have hr0 : r ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, zero_div] at hdiv
    exact a.ne_zero hdiv.symm
  have hfin_r : {v : HeightOneSpectrum (𝓞 F) | r ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {r})
      (mt Ideal.span_singleton_eq_bot.mp hr0)).subset fun v hv ↦
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)
  have hfin_s : {v : HeightOneSpectrum (𝓞 F) | s ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {s})
      (mt Ideal.span_singleton_eq_bot.mp hs0)).subset fun v hv ↦
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)
  refine (hfin_r.union hfin_s).subset fun v hv ↦ ?_
  by_contra hnot
  have hr_v : r ∉ v.asIdeal := fun h ↦ hnot (Or.inl h)
  have hs_v : s ∉ v.asIdeal := fun h ↦ hnot (Or.inr h)
  have hvr : v.valuation F (algebraMap (𝓞 F) F r) = 1 :=
    (v.valuation_of_algebraMap r).trans (v.intValuation_eq_one_iff.mpr hr_v)
  have hvs : v.valuation F (algebraMap (𝓞 F) F s) = 1 :=
    (v.valuation_of_algebraMap s).trans (v.intValuation_eq_one_iff.mpr hs_v)
  exact (mem_valSupportSet_iff.mp hv) (by rw [← hdiv, map_div₀, hvr, hvs, div_one])

/-- **Dedekind Different-Ideal `T`-Unit Radical Unramifiedness**: every `(ℓ ^ n)`-th root in
`AlgebraicClosure F` of a `T`-unit `a ∈ Fˣ` (`valSupportSet F a ⊆ T`, `primeDivisorsSet F ℓ ⊆ T`)
belongs to `sSup (unramifiedGenSet F T)`. -/
theorem kummer_tUnit_mem_sSup_unramifiedGenSet {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {T : Set (HeightOneSpectrum (𝓞 F))}
    (hTℓ : primeDivisorsSet F ℓ ⊆ T) (n : ℕ) {a : Fˣ} (ha : valSupportSet F a ⊆ T)
    {α : AlgebraicClosure F} (hα : α ^ ℓ ^ n = algebraMap F (AlgebraicClosure F) (a : F)) :
    α ∈ sSup (unramifiedGenSet F T) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [pow_zero, pow_one] at hα
    rw [hα]
    exact (sSup (unramifiedGenSet F T)).algebraMap_mem (a : F)
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let m : ℕ := ℓ ^ n
    have hm_pos : 0 < m := pow_pos hℓ.out.pos n
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have _ : NeZero m := ⟨hm_ne⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) m
    let E₁ : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζ}
    let Eα : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {α}
    let E₂ : IntermediateField F (AlgebraicClosure F) := E₁ ⊔ Eα
    have _ : FiniteDimensional F E₁ :=
      IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral hm_pos).tower_top)
    have _ : FiniteDimensional F Eα :=
      IntermediateField.adjoin.finiteDimensional
        ((IsIntegral.pow_iff hm_pos).mp (hα ▸ isIntegral_algebraMap))
    have hfin_E₂ : FiniteDimensional F E₂ := inferInstance
    have _ : NumberField E₁ := NumberField.of_module_finite F E₁
    have _ : NumberField E₂ := NumberField.of_module_finite F E₂
    have hE₁_le_E₂ : E₁ ≤ E₂ := le_sup_left
    have hEα_le_E₂ : Eα ≤ E₂ := le_sup_right
    let inc : E₁ →ₐ[F] E₂ := IntermediateField.inclusion hE₁_le_E₂
    let _ : Algebra E₁ E₂ := inc.toRingHom.toAlgebra
    have _ : IsScalarTower F E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hα_ne : α ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hm_ne] at hα
      exact a.ne_zero ((map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mp hα.symm)
    have hmap_E₂ : ∀ τ : Gal(AlgebraicClosure F/F), E₂.map τ.toAlgHom ≤ E₂ := fun τ ↦ by
      change (E₁ ⊔ Eα).map τ.toAlgHom ≤ E₂
      rw [IntermediateField.map_sup]
      refine sup_le ?_ ?_
      · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
          Set.singleton_subset_iff]
        have hpow : (τ ζ) ^ m = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
        obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hm_ne).eq_pow_of_mem_rootsOfUnity
          (rootsOfUnity.mkOfPowEq (τ ζ) hpow).2
        rw [show τ.toAlgHom ζ = ζ ^ i by simpa using congrArg Units.val hi.symm]
        exact pow_mem (hE₁_le_E₂ (IntermediateField.mem_adjoin_simple_self F ζ)) i
      · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
          Set.singleton_subset_iff]
        have hτpow : (τ α) ^ m = α ^ m := by rw [← map_pow, hα, AlgEquiv.commutes]
        have hpow : (τ α / α) ^ m = 1 := by rw [div_pow, hτpow, div_self (pow_ne_zero _ hα_ne)]
        obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hm_ne).eq_pow_of_mem_rootsOfUnity
          (rootsOfUnity.mkOfPowEq (τ α / α) hpow).2
        have hdiv : τ α / α = ζ ^ i := by simpa using congrArg Units.val hi.symm
        rw [show τ.toAlgHom α = ζ ^ i * α from (div_eq_iff hα_ne).mp hdiv]
        exact mul_mem (pow_mem (hE₁_le_E₂ (IntermediateField.mem_adjoin_simple_self F ζ)) i)
          (hEα_le_E₂ (IntermediateField.mem_adjoin_simple_self F α))
    have hgal_E₂ : IsGalois F E₂ := (InfiniteGalois.normal_iff_isGalois E₂).mp
      ⟨fun σ hσ τ ⟨x, hx⟩ ↦ by
        have h1 : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hmap_E₂ τ⁻¹ ⟨x, hx, rfl⟩⟩
        change τ (σ (τ⁻¹ x)) = x
        rw [h1]
        exact τ.apply_symm_apply x⟩
    have hur_E₂ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T →
        Algebra.IsUnramifiedIn (𝓞 E₂) v.asIdeal := fun v hvT ↦ by
      have hlv : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hm_v ↦ hvT (hTℓ (mem_primeDivisorsSet_iff.mpr hm_v))
      have hm_v : (m : 𝓞 F) ∉ v.asIdeal := by
        dsimp only [m]
        rw [Nat.cast_pow]
        exact fun hpow ↦ hlv (v.isPrime.mem_of_pow_mem n hpow)
      have hur1 : Algebra.IsUnramifiedIn (𝓞 E₁) v.asIdeal :=
        isUnramifiedIn_of_pow_unit hm_ne (u := 1)
          (Subtype.ext (by simpa using hζ.pow_eq_one))
          (adjoin_coe_eq_top_of_simple ζ) hm_v
      have hva : v.valuation F (a : F) = 1 := by
        by_contra hne
        exact hvT (ha (mem_valSupportSet_iff.mpr hne))
      let Av := v.valuationSubringAtPrime F
      have ha_Av : (a : F) ∈ Av := by
        change (a : F) ∈ v.valuationSubringAtPrime F
        rw [v.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff, hva]
      have hainv_Av : ((a⁻¹ : Fˣ) : F) ∈ Av := by
        change ((a⁻¹ : Fˣ) : F) ∈ v.valuationSubringAtPrime F
        rw [v.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
          Units.val_inv_eq_inv_val, map_inv₀, hva, inv_one]
      let uA : Avˣ := ⟨⟨(a : F), ha_Av⟩, ⟨((a⁻¹ : Fˣ) : F), hainv_Av⟩,
        Subtype.ext a.mul_inv, Subtype.ext a.inv_mul⟩
      obtain ⟨⟨r, s⟩, hus⟩ := IsLocalization.surj v.asIdeal.primeCompl (uA : Av)
      have hs_not : (s : 𝓞 F) ∉ v.asIdeal := s.2
      have hr_not : r ∉ v.asIdeal := fun hr_in ↦ by
        have hmem_max : algebraMap (𝓞 F) Av r ∈ IsLocalRing.maximalIdeal Av :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal r).mpr hr_in
        rw [← hus] at hmem_max
        have hs_mem : algebraMap (𝓞 F) Av s ∈ IsLocalRing.maximalIdeal Av := by
          have hm0 := Ideal.mul_mem_left (IsLocalRing.maximalIdeal Av) (↑uA⁻¹ : Av) hmem_max
          rwa [← mul_assoc, Units.inv_mul, one_mul] at hm0
        exact hs_not ((IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal s).mp hs_mem)
      have hsF_ne : algebraMap (𝓞 F) F (s : 𝓞 F) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr
          fun h0 ↦ hs_not (h0 ▸ v.asIdeal.zero_mem)
      have husF : (a : F) * algebraMap (𝓞 F) F (s : 𝓞 F) = algebraMap (𝓞 F) F r :=
        congrArg Subtype.val hus
      let αE₂ : E₂ := ⟨α, hEα_le_E₂ (IntermediateField.mem_adjoin_simple_self F α)⟩
      let sE₂ : E₂ := algebraMap F E₂ (algebraMap (𝓞 F) F (s : 𝓞 F))
      let βE₂ : E₂ := sE₂ * αE₂
      let cInt : 𝓞 F := (s : 𝓞 F) ^ (m - 1) * r
      have hc_not : cInt ∉ v.asIdeal :=
        v.isPrime.mul_notMem (fun hp ↦ hs_not (v.isPrime.mem_of_pow_mem _ hp)) hr_not
      have hβ_pow : βE₂ ^ m = algebraMap F E₂ (algebraMap (𝓞 F) F cInt) := by
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        calc βE₂ ^ m = sE₂ ^ m * αE₂ ^ m := mul_pow sE₂ αE₂ m
          _ = sE₂ ^ (m - 1 + 1) * algebraMap F E₂ (a : F) := by
              rw [hm1]
              exact congrArg (sE₂ ^ m * ·) (Subtype.ext hα)
          _ = algebraMap F E₂ (algebraMap (𝓞 F) F (s : 𝓞 F) ^ (m - 1) *
                ((a : F) * algebraMap (𝓞 F) F (s : 𝓞 F))) := by
              rw [pow_succ, map_mul, map_mul, map_pow]
              ring
          _ = algebraMap F E₂ (algebraMap (𝓞 F) F cInt) := by
              rw [husF, ← map_pow, ← map_mul]
      have hE₂_adj_β : IntermediateField.adjoin E₁ {βE₂} = ⊤ := by
        rw [eq_top_iff]
        intro x _
        let subF : IntermediateField F (AlgebraicClosure F) :=
          ((IntermediateField.adjoin E₁ {βE₂}).restrictScalars F).map E₂.val
        have hle₁ : E₁ ≤ subF := by
          rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          exact ⟨⟨ζ, hE₁_le_E₂ (IntermediateField.mem_adjoin_simple_self F ζ)⟩,
            IntermediateField.algebraMap_mem (IntermediateField.adjoin E₁ {βE₂})
              ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩, rfl⟩
        have hα_in_β : αE₂ ∈ IntermediateField.adjoin E₁ {βE₂} := by
          have hs_in : sE₂ ∈ IntermediateField.adjoin E₁ {βE₂} :=
            (IntermediateField.adjoin E₁ {βE₂}).algebraMap_mem
              (algebraMap F E₁ (algebraMap (𝓞 F) F (s : 𝓞 F)))
          have hsE₂_ne : sE₂ ≠ 0 :=
            (map_ne_zero_iff (algebraMap F E₂) (algebraMap F E₂).injective).mpr hsF_ne
          have hmul_inv : sE₂⁻¹ * βE₂ = αE₂ := inv_mul_cancel_left₀ hsE₂_ne αE₂
          exact hmul_inv ▸ mul_mem (inv_mem hs_in) (IntermediateField.mem_adjoin_simple_self E₁ βE₂)
        have hleα : Eα ≤ subF := by
          rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          exact ⟨αE₂, hα_in_β, rfl⟩
        rcases (sup_le hle₁ hleα) x.2 with ⟨w, hw, hwx⟩
        exact (Subtype.ext hwx : w = x) ▸ hw
      have hadj_alg : Algebra.adjoin E₁ {βE₂} = ⊤ :=
        (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsAlgebraic.isAlgebraic βE₂)).symm.trans
          (congrArg IntermediateField.toSubalgebra hE₂_adj_β)
      let βO : 𝓞 E₂ := ⟨βE₂, (IsIntegral.pow_iff hm_pos).mp
        (hβ_pow ▸ (cInt.isIntegral_coe.map (Algebra.ofId F E₂)))⟩
      have hβO_pow : βO ^ m = algebraMap (𝓞 E₁) (𝓞 E₂) (algebraMap (𝓞 F) (𝓞 E₁) cInt) :=
        RingOfIntegers.ext hβ_pow
      have hdiff := natCast_mul_mem_differentIdeal_of_pow_eq (A := 𝓞 E₁) (K := E₁) (L := E₂)
        (B := 𝓞 E₂) (x := βO) hadj_alg hβO_pow
      intro Q hQprime hQlies
      have _ : Q.IsPrime := hQprime
      have _ : Q.LiesOver v.asIdeal := hQlies
      let P₁ : Ideal (𝓞 E₁) := Q.under (𝓞 E₁)
      have _ : P₁.IsPrime := Q.comap_isPrime _
      have _ : Q.LiesOver P₁ := ⟨rfl⟩
      have hP₁_lies : P₁.LiesOver v.asIdeal :=
        ⟨by rw [hQlies.over, Ideal.under_def, Ideal.under_def,
          IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 E₁) (𝓞 E₂), Ideal.comap_comap]⟩
      have _ : P₁.LiesOver v.asIdeal := hP₁_lies
      have _ : Algebra.IsUnramifiedAt (𝓞 F) P₁ := hur1 P₁ inferInstance hP₁_lies
      have hur_Q : Algebra.IsUnramifiedAt (𝓞 E₁) Q := by
        by_contra hQram
        have hmem_Q : (m : 𝓞 E₂) *
            algebraMap (𝓞 E₁) (𝓞 E₂) (algebraMap (𝓞 F) (𝓞 E₁) cInt) ∈ Q :=
          Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQram) hdiff
        have hprod_F : (m : 𝓞 F) * cInt ∈ v.asIdeal := by
          rw [hQlies.over]
          refine Ideal.mem_comap.mpr ?_
          rw [map_mul, map_natCast, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E₁) (𝓞 E₂) cInt]
          exact hmem_Q
        exact v.isPrime.mul_notMem hm_v hc_not hprod_F
      have _ : Algebra.IsUnramifiedAt (𝓞 E₁) Q := hur_Q
      exact Algebra.IsUnramifiedAt.comp P₁ Q
    have hE₂_le : E₂ ≤ sSup (unramifiedGenSet F T) :=
      le_sSup (mem_unramifiedGenSet_iff.mpr ⟨hfin_E₂, hgal_E₂, hur_E₂⟩)
    exact hE₂_le (hEα_le_E₂ (IntermediateField.mem_adjoin_simple_self F α))

private lemma valuation_eq_one_of_pow_eq_one_plc {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    {x : K} {m : ℕ} (hm : 0 < m) (hpow : v x ^ m = 1) : v x = 1 := by
  rcases lt_trichotomy (v x) 1 with hlt | heq | hgt
  · exact absurd hpow (pow_lt_one₀ (zero_le (a := v x)) hlt hm.ne').ne
  · exact heq
  · exact absurd hpow (one_lt_pow₀ hgt hm.ne').ne'

/-- Nonarchimedean unit-valuation identity for `1 - x` when `x ^ m = a` and `a + b = 1` with
`v a = 1` and `v b = 1`. -/
theorem valuation_one_sub_eq_one_of_pow_eq {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) {a b x : K} {m : ℕ} (hm : 0 < m)
    (hva : v a = 1) (hvb : v b = 1) (hab : a + b = 1) (hx : x ^ m = a) :
    v (1 - x) = 1 := by
  have hvx : v x = 1 := valuation_eq_one_of_pow_eq_one_plc v hm (by rw [← map_pow, hx, hva])
  have hle1 : v (1 - x) ≤ 1 :=
    (v.map_sub (1 : K) x).trans (max_le (by rw [v.map_one]) hvx.le)
  let S : K := ∑ i ∈ Finset.range m, x ^ i
  have hS_le : v S ≤ 1 :=
    v.map_sum_le (s := Finset.range m) (f := fun i ↦ x ^ i) fun i _ ↦ by
      rw [map_pow, hvx, one_pow]
  have hprod : (1 - x) * S = b := by
    have hgeom : S * (x - 1) = x ^ m - 1 := geom_sum_mul x m
    have hneg : (1 - x) * S = 1 - x ^ m := by linear_combination -hgeom
    rw [hneg, hx, ← hab, add_sub_cancel_left]
  have hvprod : v (1 - x) * v S = 1 := by rw [← map_mul, hprod, hvb]
  exact le_antisymm hle1 (by
    by_contra hlt
    have hlt' : v (1 - x) < 1 := lt_of_le_of_ne hle1 (not_le.mp hlt).ne
    have hmul_lt : v (1 - x) * v S < 1 :=
      calc v (1 - x) * v S ≤ v (1 - x) * 1 := mul_le_mul_right hS_le (v (1 - x))
        _ = v (1 - x) := mul_one _
        _ < 1 := hlt'
    exact hmul_lt.ne hvprod)

/-- Valuation support containment for `N_{F[X]/(f) / F}(1 - θ)` when `f` is an irreducible
factor of `X ^ (ℓ ^ n) - C a` and `a + b = 1`. -/
theorem valSupportSet_normUnits_one_sub_root_subset (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {T : Set (HeightOneSpectrum (𝓞 F))}
    {n : ℕ} {a b : Fˣ} (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T)
    (hab : (a : F) + (b : F) = 1) {f : F[X]} [hirr : Fact (Irreducible f)]
    (hdvd : f ∣ X ^ (ℓ ^ n) - C (a : F))
    (hθ1 : (1 : AdjoinRoot f) - AdjoinRoot.root f ≠ 0) :
    valSupportSet F
      (Algebra.normUnits F (Units.mk0 ((1 : AdjoinRoot f) - AdjoinRoot.root f) hθ1)) ⊆ T := by
  intro v hv
  by_contra hvT
  let m : ℕ := ℓ ^ n
  have hm_pos : 0 < m := pow_pos hℓ.out.pos n
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have _ : NeZero m := ⟨hm_ne⟩
  let L := AdjoinRoot f
  have _ : FiniteDimensional F L := (AdjoinRoot.powerBasis hirr.out.ne_zero).finite
  let θ : L := AdjoinRoot.root f
  have hθ : θ ^ m = algebraMap F L (a : F) := by
    have h0 := AdjoinRoot.mk_eq_zero.mpr hdvd
    rw [← AdjoinRoot.aeval_eq, map_sub, map_pow, aeval_X, aeval_C] at h0
    exact sub_eq_zero.mp h0
  let uL : Lˣ := Units.mk0 ((1 : L) - θ) hθ1
  let c : Fˣ := Algebra.normUnits F uL
  have hva : v.valuation F (a : F) = 1 := by
    by_contra hne
    exact hvT (ha (mem_valSupportSet_iff.mpr hne))
  have hvb : v.valuation F (b : F) = 1 := by
    by_contra hne
    exact hvT (hb (mem_valSupportSet_iff.mpr hne))
  obtain ⟨xBar, hxBar⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) f
    (degree_pos_of_irreducible hirr.out).ne'
  have hx_pow : xBar ^ m = algebraMap F (AlgebraicClosure F) (a : F) := by
    rcases hdvd with ⟨q, hq⟩
    have haev := congrArg (aeval xBar) hq
    rw [map_sub, map_pow, aeval_X, aeval_C, map_mul, hxBar, zero_mul, sub_eq_zero] at haev
    exact haev
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) m
  let E₂ : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζ, xBar}
  have hsub_eq : E₂ = IntermediateField.adjoin F {ζ} ⊔ IntermediateField.adjoin F {xBar} := by
    rw [← IntermediateField.adjoin_union]
    rfl
  have _ : FiniteDimensional F (IntermediateField.adjoin F {ζ}) :=
    IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral hm_pos).tower_top)
  have _ : FiniteDimensional F (IntermediateField.adjoin F {xBar}) :=
    IntermediateField.adjoin.finiteDimensional
      ((IsIntegral.pow_iff hm_pos).mp (hx_pow ▸ isIntegral_algebraMap))
  have _ : FiniteDimensional F E₂ := hsub_eq ▸ inferInstance
  have _ : NumberField E₂ := NumberField.of_module_finite F E₂
  have _ : Algebra.IsIntegral (𝓞 F) (𝓞 E₂) := Algebra.IsIntegral.of_finite (𝓞 F) (𝓞 E₂)
  have _ : FaithfulSMul (𝓞 F) (𝓞 E₂) :=
    FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 E₂) F E₂
  obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (B := 𝓞 E₂) v
  have _ : Q.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hQ_under
  have hQa : Q.valuation E₂ (algebraMap F E₂ (a : F)) = 1 := by
    rw [← HeightOneSpectrum.valuation_liesOver E₂ v Q (a : F), hva, one_pow]
  have hQb : Q.valuation E₂ (algebraMap F E₂ (b : F)) = 1 := by
    rw [← HeightOneSpectrum.valuation_liesOver E₂ v Q (b : F), hvb, one_pow]
  let S_gen : Set (AlgebraicClosure F) := {ζ, xBar}
  let xE₂ : E₂ := ⟨xBar, IntermediateField.subset_adjoin F S_gen (Or.inr rfl)⟩
  let ιE₂ : L →ₐ[F] E₂ := AdjoinRoot.liftAlgHom f (Algebra.ofId F E₂) xE₂
    (Subtype.ext ((Polynomial.aeval_algHom_apply E₂.val xE₂ f).symm.trans hxBar))
  have hsplits_E₂ : ∀ w : L, ((minpoly F w).map (algebraMap F E₂)).Splits := fun w ↦ by
    have hxBar_ne : xBar ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hm_ne] at hx_pow
      exact a.ne_zero
        ((map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mp hx_pow.symm)
    have hζ_E₂ : ζ ∈ E₂ := IntermediateField.subset_adjoin F S_gen (Or.inl rfl)
    have hx_E₂ : xBar ∈ E₂ := IntermediateField.subset_adjoin F S_gen (Or.inr rfl)
    have hmap_E₂ : ∀ τ : Gal(AlgebraicClosure F/F), E₂.map τ.toAlgHom ≤ E₂ := fun τ ↦ by
      conv_lhs => rw [hsub_eq]
      rw [IntermediateField.map_sup]
      refine sup_le ?_ ?_
      · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
          Set.singleton_subset_iff]
        have hpow : (τ ζ) ^ m = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
        obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hm_ne).eq_pow_of_mem_rootsOfUnity
          (rootsOfUnity.mkOfPowEq (τ ζ) hpow).2
        rw [show τ.toAlgHom ζ = ζ ^ i by simpa using congrArg Units.val hi.symm]
        exact pow_mem hζ_E₂ i
      · rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
          Set.singleton_subset_iff]
        have hτp : (τ xBar) ^ m = xBar ^ m := by rw [← map_pow, hx_pow, AlgEquiv.commutes]
        have hp1 : (τ xBar / xBar) ^ m = 1 := by
          rw [div_pow, hτp, div_self (pow_ne_zero _ hxBar_ne)]
        obtain ⟨i, _, hi⟩ := (hζ.isUnit_unit hm_ne).eq_pow_of_mem_rootsOfUnity
          (rootsOfUnity.mkOfPowEq (τ xBar / xBar) hp1).2
        have hdiv : τ xBar / xBar = ζ ^ i := by simpa using congrArg Units.val hi.symm
        rw [show τ.toAlgHom xBar = ζ ^ i * xBar from (div_eq_iff hxBar_ne).mp hdiv]
        exact mul_mem (pow_mem hζ_E₂ i) hx_E₂
    have hgal_E₂ : IsGalois F E₂ := (InfiniteGalois.normal_iff_isGalois E₂).mp
      ⟨fun σ hσ τ ⟨z, hz⟩ ↦ by
        have h1 : σ (τ⁻¹ z) = τ⁻¹ z := hσ ⟨τ⁻¹ z, hmap_E₂ τ⁻¹ ⟨z, hz, rfl⟩⟩
        change τ (σ (τ⁻¹ z)) = z
        rw [h1]
        exact τ.apply_symm_apply z⟩
    rw [← minpoly.algHom_eq ιE₂ ιE₂.injective w]
    exact Normal.splits hgal_E₂.to_normal (ιE₂ w)
  have hnorm_E₂ : algebraMap F E₂ (c : F) = ∏ σ : L →ₐ[F] E₂, σ uL.1 := by
    apply (algebraMap E₂ (AlgebraicClosure F)).injective
    dsimp only [c]
    rw [TauCeti.Algebra.coe_normUnits, map_prod,
      ← IsScalarTower.algebraMap_apply F E₂ (AlgebraicClosure F),
      Algebra.norm_eq_prod_embeddings (K := F) (L := L) (E := AlgebraicClosure F) uL.1]
    exact (Fintype.prod_equiv
      (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (AlgebraicClosure F) E₂ hsplits_E₂)
      _ _ fun σ ↦ rfl).symm
  have hQc : Q.valuation E₂ (algebraMap F E₂ (c : F)) = 1 := by
    rw [hnorm_E₂, map_prod]
    refine Finset.prod_eq_one fun σ _ ↦ ?_
    have hσθ : (σ θ) ^ m = algebraMap F E₂ (a : F) := by rw [← map_pow, hθ, AlgHom.commutes]
    have habE₂ : algebraMap F E₂ (a : F) + algebraMap F E₂ (b : F) = 1 := by
      rw [← map_add, hab, map_one]
    have hσu : σ uL.1 = 1 - σ θ := by
      dsimp only [uL]
      rw [Units.val_mk0, map_sub, map_one]
    rw [hσu]
    exact valuation_one_sub_eq_one_of_pow_eq (Q.valuation E₂) hm_pos hQa hQb habE₂ hσθ
  rw [← HeightOneSpectrum.valuation_liesOver E₂ v Q (c : F)] at hQc
  have _ : Module.Finite (𝓞 F) (𝓞 E₂) := IsIntegralClosure.finite (𝓞 F) F E₂ (𝓞 E₂)
  exact (mem_valSupportSet_iff.mp hv)
    (valuation_eq_one_of_pow_eq_one_plc (v.valuation F) (Q.asIdeal.ramificationIdx_pos (𝓞 F)) hQc)

end TUnitSupport

end PaperLib.NumberTheory.Iwasawa.ProjectiveLimitComparison
