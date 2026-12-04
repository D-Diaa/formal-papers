/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import PaperLib.NumberTheory.EtaleCohomology.SouleChernSurjectivity.HigherTwistFiniteness
public import PaperLib.NumberTheory.Iwasawa.TateChernBijection.PadicTameInflation

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Topology.Compactness.Compact
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Hermite
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Compositum
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Hermite–Minkowski Finiteness and Unconditional Milnor Projective-Limit Comparison on $F_S$

Building on `PaperLib.NumberTheory.Iwasawa.TateChernBijection.PadicTameInflation`, this module
establishes the unconditional Hermite–Minkowski cohomological finiteness and Milnor
projective-limit comparison theorem for $S$-ramified Galois extensions of number fields under
standard Lean axioms alone:

1. **Inhomogeneous projective-limit comparison for `H2 G (PadicTateLine χ r)`**: recursive lifting
   of finite-level $2$-cocycles establishes unconditional surjectivity onto
   `InverseLimitTower (fun n ↦ H2 G (ModPowTateTwist χ r n))`, while Cantor–Tychonoff compactness
   of finite `C1` coboundary fibers proves injectivity whenever `Z1 G (ModPowTateTwist χ r n)` is
   finite at every level $n$.
2. **Hermite–Minkowski bounded-index open subgroup finiteness**: for every number field $F$, finite
   set of primes $S$ of $\mathcal{O}_F$, Galois subextension $M \le F_S$, and bound
   $d \in \mathbb{N}$, $\mathrm{Gal}(M/F)$ has only finitely many open subgroups of index at most
   $d$, hence finite `Z1` and `H1` on every finite discrete continuous $\mathrm{Gal}(M/F)$-module.
3. **Unconditional Milnor $\varprojlim^1 = 0$ isomorphism & small number-field copies**: combining
   (1) and (2) yields the unconditional isomorphism
   $H^2(\mathrm{Gal}(M/F), \mathbb{Z}_\ell(\chi^r)) \simeq_+
   \varprojlim_n H^2(\mathrm{Gal}(M/F), (\mathbb{Z}/\ell^n\mathbb{Z})(\chi^r))$ across all weights
   $r \in \mathbb{Z}$, paired with canonical `Type 0` number-field and $K_2(\mathcal{O}_F)$
   isomorphisms (`numberFieldSmallCopy`, `algebraicK2SmallMulEquiv`).

## Main declarations

* `Iwasawa.TateChernBijection.tateModPowH2Reduce`,
  `Iwasawa.TateChernBijection.tatePadicLineH2Proj`,
  `Iwasawa.TateChernBijection.tatePadicLineH2ToInverseLimit`,
  `Iwasawa.TateChernBijection.surjective_tatePadicLineH2ToInverseLimit`,
  `Iwasawa.TateChernBijection.tateH2PadicTateLineEquivInverseLimit`,
  `Iwasawa.TateChernBijection.finite_h2_padicTateLine_of_natCard_modPow_le`.
* `Iwasawa.TateChernBijection.finite_openSubgroup_sRamifiedGalois_index_le`,
  `Iwasawa.TateChernBijection.finite_z1_and_h1_of_finite_openSubgroup`,
  `Iwasawa.TateChernBijection.finite_z1_and_h1_sRamifiedGalois`,
  `Iwasawa.TateChernBijection.finite_h1_modPowTateTwist_sRamifiedGalois`.
* `Iwasawa.TateChernBijection.h2SRamifiedPadicTateLineEquivInverseLimit`,
  `Iwasawa.TateChernBijection.h2SRamifiedGroupPadicTateLineEquivInverseLimit`,
  `Iwasawa.TateChernBijection.padicCohomologySRamifiedLimEquiv`,
  `Iwasawa.TateChernBijection.numberFieldSmallCopy`,
  `Iwasawa.TateChernBijection.ringOfIntegersSmallRingEquiv`,
  `Iwasawa.TateChernBijection.algebraicK2SmallMulEquiv`.

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257--274.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251--295.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  der math. Wissenschaften **323**, Springer, 2008, Chapter VIII.
-/

public section

open PaperLib.Algebra.KTheory

open PaperLib.NumberTheory.Iwasawa

noncomputable section

open PaperLib

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.Iwasawa.TateTwistTower PaperLib.Iwasawa.TateTwistCohomology
open PaperLib.EtaleCohomology.SouleChernSurjectivity
open scoped PaperLib.EtaleCohomology.SouleChernSurjectivity NumberField Topology

namespace PaperLib.Iwasawa.TateChernBijection

universe u

section ScopedModPowTateTwistInstances

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)

/-- Scoped additive group structure on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instAddCommGroupModPowTateTwist : AddCommGroup (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instAddCommGroup χ r n

/-- Scoped discrete topology on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instTopologicalSpaceModPowTateTwist : TopologicalSpace (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instTopologicalSpace χ r n

/-- Scoped `DiscreteTopology` instance on `ModPowTateTwist χ r n`. -/
scoped instance instDiscreteTopologyModPowTateTwist : DiscreteTopology (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instDiscreteTopology χ r n

/-- Scoped topological additive group structure on `ModPowTateTwist χ r n`. -/
scoped instance instIsTopologicalAddGroupModPowTateTwist :
    IsTopologicalAddGroup (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instIsTopologicalAddGroup χ r n

/-- Scoped finiteness of `ModPowTateTwist χ r n`. -/
scoped instance instFiniteModPowTateTwist : Finite (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instFinite χ r n

/-- Scoped triviality of `ModPowTateTwist χ r 0`. -/
scoped instance instSubsingletonZeroModPowTateTwist : Subsingleton (ModPowTateTwist χ r 0) :=
  ModPowTateTwist.instSubsingletonZero χ r

/-- Scoped `ℤ_[ℓ]`-scalar multiplication on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instSMulPadicIntModPowTateTwist : SMul ℤ_[ℓ] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instSMulPadicInt χ r n

/-- Scoped `ℤ_[ℓ]`-module structure on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instModulePadicIntModPowTateTwist : Module ℤ_[ℓ] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instModulePadicInt χ r n

/-- Scoped continuity of `ℤ_[ℓ]`-scalar multiplication on `ModPowTateTwist χ r n`. -/
scoped instance instContinuousSMulPadicIntModPowTateTwist :
    ContinuousSMul ℤ_[ℓ] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instContinuousSMulPadicInt χ r n

/-- Scoped twisted `G`-action on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instSMulGModPowTateTwist : SMul G (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instSMulG χ r n

/-- Scoped distributive `G`-action on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instDistribMulActionGModPowTateTwist : DistribMulAction G (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instDistribMulActionG χ r n

/-- Scoped commutativity of the `G`-action and `ℤ_[ℓ]`-scalars on `ModPowTateTwist χ r n`. -/
scoped instance instSMulCommClassGPadicIntModPowTateTwist :
    SMulCommClass G ℤ_[ℓ] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instSMulCommClassGPadicInt χ r n

/-- Scoped continuity of the `G`-action on `ModPowTateTwist χ r n`. -/
scoped instance instContinuousSMulGModPowTateTwist : ContinuousSMul G (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instContinuousSMulG χ r n

end ScopedModPowTateTwistInstances

/-! ### 1. Inhomogeneous Projective-Limit Comparison for `H2 G (PadicTateLine χ r)` -/

section CochainInverseLimit

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]

private theorem exists_padic_cochain_of_compatible {α : Type*} [TopologicalSpace α]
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

private theorem padic_eq_of_proj_eq (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) {x y : PadicTateLine χ r}
    (h : ∀ n : ℕ, padicProjModPow χ r n x = padicProjModPow χ r n y) : x = y :=
  PadicTateLine.ext <| PadicInt.ext_of_toZModPow.mp fun n ↦ congrArg ModPowTateTwist.val (h n)

variable [IsTopologicalGroup G]

/-- Degree-two reduction map $H^2(G, (\mathbb{Z}/\ell^{n+1}\mathbb{Z})(\chi^r)) \to_+
H^2(G, (\mathbb{Z}/\ell^n\mathbb{Z})(\chi^r))$ (`\label{thm:tcb_cochain_inv_lim}`). -/
def tateModPowH2Reduce (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    H2 G (ModPowTateTwist χ r (n + 1)) →+ H2 G (ModPowTateTwist χ r n) :=
  explicitMap2 G _ G _ (.id G) (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom
    continuous_of_discreteTopology (modPowReduce_equivariant χ r (Nat.le_succ n))

/-- Degree-two projection map $H^2(G, \mathbb{Z}_\ell(\chi^r)) \to_+
H^2(G, (\mathbb{Z}/\ell^n\mathbb{Z})(\chi^r))$ (`\label{thm:tcb_cochain_inv_lim}`). -/
def tatePadicLineH2Proj (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    H2 G (PadicTateLine χ r) →+ H2 G (ModPowTateTwist χ r n) :=
  explicitMap2 G _ G _ (.id G) (padicProjModPow χ r n).toAddMonoidHom
    (continuous_padicProjModPow χ r n) (padicProjModPow_equivariant χ r n)

/-- Compatibility of `tatePadicLineH2Proj` with `tateModPowH2Reduce`. -/
@[scoped simp]
theorem tateModPowH2Reduce_padicLineH2Proj (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (x : H2 G (PadicTateLine χ r)) :
    tateModPowH2Reduce χ r n (tatePadicLineH2Proj χ r (n + 1) x) =
      tatePadicLineH2Proj χ r n x := by
  have hc := DFunLike.congr_fun (explicitMap2_comp G _ G _ (.id G)
    (padicProjModPow χ r (n + 1)).toAddMonoidHom (continuous_padicProjModPow χ r (n + 1))
    (padicProjModPow_equivariant χ r (n + 1)) G _ (.id G)
    (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom continuous_of_discreteTopology
    (modPowReduce_equivariant χ r (Nat.le_succ n))) x
  exact hc.symm.trans <| DFunLike.congr_fun (explicitMap2_congr_of_eq G _ G _ _ _ _ _ rfl
    (AddMonoidHom.ext fun a ↦
      LinearMap.congr_fun (modPowReduce_comp_padicProjModPow χ r (Nat.le_succ n)) a)) x

/-- Canonical homomorphism from `H2 G (PadicTateLine χ r)` to the inverse limit of finite-level
`H2 G (ModPowTateTwist χ r n)` (`\label{thm:tcb_cochain_inv_lim}`). -/
def tatePadicLineH2ToInverseLimit (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    H2 G (PadicTateLine χ r) →+
      InverseLimitTower (fun n ↦ H2 G (ModPowTateTwist χ r n)) (tateModPowH2Reduce χ r) where
  toFun x := ⟨fun n ↦ tatePadicLineH2Proj χ r n x,
    fun n ↦ tateModPowH2Reduce_padicLineH2Proj χ r n x⟩
  map_zero' := Subtype.ext (funext fun n ↦ map_zero (tatePadicLineH2Proj χ r n))
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (tatePadicLineH2Proj χ r n) x y)

private theorem tateModPowH2Reduce_mk (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (c : Z2 G (ModPowTateTwist χ r (n + 1))) :
    tateModPowH2Reduce χ r n (c : H2 G (ModPowTateTwist χ r (n + 1))) =
      (cocyclesMap2 G (ModPowTateTwist χ r (n + 1)) G (ModPowTateTwist χ r n) (.id G)
        (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom continuous_of_discreteTopology
        (modPowReduce_equivariant χ r (Nat.le_succ n)) c : H2 G (ModPowTateTwist χ r n)) :=
  explicitMap2_mk G (ModPowTateTwist χ r (n + 1)) G (ModPowTateTwist χ r n) (.id G)
    (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom continuous_of_discreteTopology
    (modPowReduce_equivariant χ r (Nat.le_succ n)) c

private theorem tatePadicLineH2Proj_mk (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (c : Z2 G (PadicTateLine χ r)) :
    tatePadicLineH2Proj χ r n (c : H2 G (PadicTateLine χ r)) =
      (cocyclesMap2 G (PadicTateLine χ r) G (ModPowTateTwist χ r n) (.id G)
        (padicProjModPow χ r n).toAddMonoidHom (continuous_padicProjModPow χ r n)
        (padicProjModPow_equivariant χ r n) c : H2 G (ModPowTateTwist χ r n)) :=
  explicitMap2_mk G (PadicTateLine χ r) G (ModPowTateTwist χ r n) (.id G)
    (padicProjModPow χ r n).toAddMonoidHom (continuous_padicProjModPow χ r n)
    (padicProjModPow_equivariant χ r n) c

omit [IsTopologicalGroup G] in
private theorem cocyclesMap2_modPowReduce_apply (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (c : Z2 G (ModPowTateTwist χ r (n + 1))) (g h : G) :
    (cocyclesMap2 G (ModPowTateTwist χ r (n + 1)) G (ModPowTateTwist χ r n) (.id G)
      (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom continuous_of_discreteTopology
      (modPowReduce_equivariant χ r (Nat.le_succ n)) c).1 (g, h) =
      modPowReduce χ r (Nat.le_succ n) (c.1 (g, h)) :=
  cocyclesMap2_apply G (ModPowTateTwist χ r (n + 1)) G (ModPowTateTwist χ r n) (.id G)
    (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom continuous_of_discreteTopology
    (modPowReduce_equivariant χ r (Nat.le_succ n)) c g h

omit [IsTopologicalGroup G] in
private theorem cocyclesMap2_padicProjModPow_apply (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (c : Z2 G (PadicTateLine χ r)) (g h : G) :
    (cocyclesMap2 G (PadicTateLine χ r) G (ModPowTateTwist χ r n) (.id G)
      (padicProjModPow χ r n).toAddMonoidHom (continuous_padicProjModPow χ r n)
      (padicProjModPow_equivariant χ r n) c).1 (g, h) =
      padicProjModPow χ r n (c.1 (g, h)) :=
  cocyclesMap2_apply G (PadicTateLine χ r) G (ModPowTateTwist χ r n) (.id G)
    (padicProjModPow χ r n).toAddMonoidHom (continuous_padicProjModPow χ r n)
    (padicProjModPow_equivariant χ r n) c g h

/-- Unconditional surjectivity of `tatePadicLineH2ToInverseLimit χ r` via recursive lifting of
inhomogeneous $2$-cocycles (`\label{thm:tcb_cochain_inv_lim}`). -/
theorem surjective_tatePadicLineH2ToInverseLimit (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Surjective (tatePadicLineH2ToInverseLimit χ r) := fun y ↦ by
  have hy_surj : ∀ n : ℕ, ∃ w : Z2 G (ModPowTateTwist χ r n), (w : H2 G _) = y.val n :=
    fun n ↦ QuotientAddGroup.mk'_surjective _ (y.val n)
  choose w hw using hy_surj
  have hrel : ∀ (n : ℕ) (z : Z2 G (ModPowTateTwist χ r n)), (z : H2 G _) = y.val n →
      ∃ z' : Z2 G (ModPowTateTwist χ r (n + 1)), (z' : H2 G _) = y.val (n + 1) ∧
        ∀ p : G × G, modPowReduce χ r (Nat.le_succ n) (z'.1 p) = z.1 p := fun n z hz ↦ by
    let red := modPowReduce χ r (Nat.le_succ n)
    have hred_eq : tateModPowH2Reduce χ r n (w (n + 1) : H2 G _) = (z : H2 G _) := by
      rw [hw (n + 1), y.property n, hz]
    rw [tateModPowH2Reduce_mk, QuotientAddGroup.eq] at hred_eq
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
      have hcm := cocyclesMap2_modPowReduce_apply χ r n (w (n + 1)) g h
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply, hcm] at hpt
      change red ((w (n + 1)).1 (g, h) + d1 G _ b' (g, h)) = z.1 (g, h)
      rw [map_add, hd1_eq, hpt, add_neg_cancel_left]
  let seq : ∀ n : ℕ, { z : Z2 G (ModPowTateTwist χ r n) // (z : H2 G _) = y.val n } :=
    Nat.rec ⟨w 0, hw 0⟩ fun n ih ↦
      ⟨Classical.choose (hrel n ih.1 ih.2), (Classical.choose_spec (hrel n ih.1 ih.2)).1⟩
  obtain ⟨F, hF_cont, hF_proj⟩ := exists_padic_cochain_of_compatible χ r (fun n ↦ (seq n).1.1)
    (fun n ↦ (mem_Z2_iff.mp (seq n).1.2).1)
    (fun n p ↦ (Classical.choose_spec (hrel n (seq n).1 (seq n).2)).2 p)
  have hF_Z2 : F ∈ Z2 G (PadicTateLine χ r) := mem_Z2_iff.mpr ⟨hF_cont,
    d2_apply_eq_zero_iff.mp <| funext fun ⟨g, h, k⟩ ↦ padic_eq_of_proj_eq χ r fun n ↦ by
      have hz0 : d2 G _ (seq n).1.1 (g, h, k) = 0 :=
        congrFun (d2_apply_eq_zero_iff.mpr (mem_Z2_iff.mp (seq n).1.2).2) (g, h, k)
      simpa only [d2_apply, map_sub, map_add, padicProjModPow_equivariant, hF_proj, Pi.zero_apply,
        map_zero] using hz0⟩
  refine ⟨(⟨F, hF_Z2⟩ : Z2 G (PadicTateLine χ r)), InverseLimitTower.ext fun n ↦ ?_⟩
  change tatePadicLineH2Proj χ r n (⟨F, hF_Z2⟩ : Z2 G (PadicTateLine χ r)) = y.val n
  rw [tatePadicLineH2Proj_mk, ← (seq n).2]
  exact congrArg (fun z : Z2 G (ModPowTateTwist χ r n) ↦ (z : H2 G (ModPowTateTwist χ r n)))
    (Subtype.ext (funext fun ⟨g, h⟩ ↦
      (cocyclesMap2_padicProjModPow_apply χ r n ⟨F, hF_Z2⟩ g h).trans (hF_proj n (g, h))))

/-- **Explicit inhomogeneous projective-limit isomorphism for `H2 G (PadicTateLine χ r)`** whenever
`Z1 G (ModPowTateTwist χ r n)` is finite for all $n \in \mathbb{N}$
(`\label{thm:tcb_cochain_inv_lim}`). -/
def tateH2PadicTateLineEquivInverseLimit (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin : ∀ n : ℕ, Finite (Z1 G (ModPowTateTwist χ r n))) :
    H2 G (PadicTateLine χ r) ≃+
      InverseLimitTower (fun n ↦ H2 G (ModPowTateTwist χ r n)) (tateModPowH2Reduce χ r) := by
  refine AddEquiv.ofBijective (tatePadicLineH2ToInverseLimit χ r)
    ⟨?_, surjective_tatePadicLineH2ToInverseLimit χ r⟩
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  have hB2 : ∀ n : ℕ, ∃ b : C1 G (ModPowTateTwist χ r n),
      d1 G _ b.1 = padicProjModPow χ r n ∘ z.1 := fun n ↦ by
    have h0 : tatePadicLineH2Proj χ r n (z : H2 G _) = 0 := congrArg (fun u ↦ u.val n) hx
    rw [tatePadicLineH2Proj_mk, QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨b, hb_cont, hb_eq⟩ := mem_B2_iff.mp (AddSubgroup.mem_addSubgroupOf.mp h0)
    exact ⟨⟨b, mem_C1_iff.mpr hb_cont⟩,
      hb_eq.trans (funext fun ⟨g, h⟩ ↦ cocyclesMap2_padicProjModPow_apply χ r n z g h)⟩
  choose b₀ hb₀ using hB2
  let Fib (n : ℕ) :=
    { b : C1 G (ModPowTateTwist χ r n) // d1 G _ b.1 = padicProjModPow χ r n ∘ z.1 }
  have instT2Mod (n : ℕ) : T2Space (ModPowTateTwist χ r n) := DiscreteTopology.toT2Space
  have instFinFib (n : ℕ) : Finite (Fib n) := by
    have instFinZ1 := hfin n
    refine Finite.of_injective (fun b : Fib n ↦ (⟨b.1.1 - (b₀ n).1, mem_Z1_iff.mpr
      ⟨(mem_C1_iff.mp b.1.2).sub (mem_C1_iff.mp (b₀ n).2),
        d1_apply_eq_zero_iff.mp (by
          rw [map_sub, b.2, hb₀ n, sub_self])⟩⟩ : Z1 G (ModPowTateTwist χ r n)))
      fun b₁ b₂ heq ↦ Subtype.ext <| Subtype.ext <|
        sub_left_inj.mp (congrArg (Subtype.val : Z1 G _ → _) heq)
  have instCompFib (n : ℕ) : CompactSpace (Fib n) := Finite.compactSpace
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
  obtain ⟨B, hB_cont, hB_proj⟩ := exists_padic_cochain_of_compatible χ r (fun n ↦ (s n).1.1)
    (fun n ↦ mem_C1_iff.mp (s n).1.2) hs_step
  have hd1B : d1 G _ B = z.1 := funext fun ⟨g, h⟩ ↦ padic_eq_of_proj_eq χ r fun n ↦ by
    simpa only [d1_apply, map_add, map_sub, padicProjModPow_equivariant, hB_proj, comp_apply] using
      congrFun (s n).2 (g, h)
  exact (QuotientAddGroup.eq_zero_iff z).mpr (mem_B2_iff.mpr ⟨B, hB_cont, hd1B⟩)

/-- Uniform-bound finiteness criterion for `H2 G (PadicTateLine χ r)` from bounded finite-level
`H2 G (ModPowTateTwist χ r n)` and finite `Z1 G (ModPowTateTwist χ r n)`
(`\label{thm:tcb_cochain_inv_lim}`). -/
theorem finite_h2_padicTateLine_of_natCard_modPow_le (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin₁ : ∀ n : ℕ, Finite (Z1 G (ModPowTateTwist χ r n)))
    (hfin₂ : ∀ n : ℕ, Finite (H2 G (ModPowTateTwist χ r n)))
    {B : ℕ} (hB : ∀ n : ℕ, Nat.card (H2 G (ModPowTateTwist χ r n)) ≤ B) :
    Finite (H2 G (PadicTateLine χ r)) ∧ Nat.card (H2 G (PadicTateLine χ r)) ≤ B := by
  have instFin2 := hfin₂
  let e := tateH2PadicTateLineEquivInverseLimit χ r hfin₁
  have hlim := finite_inverseLimitTower_of_natCard_le (tateModPowH2Reduce χ r) hB
  refine ⟨@Finite.of_equiv _ _ hlim e.symm.toEquiv, ?_⟩
  rw [Nat.card_congr e.toEquiv]
  exact natCard_inverseLimitTower_le (tateModPowH2Reduce χ r) hB

end CochainInverseLimit

/-! ### 2. Hermite–Minkowski Finiteness and Milnor Projective-Limit Comparison on $F_S$ -/

section HermiteMinkowskiSRamified

private theorem sigma_snd_eq_of_eq {α : Type*} {β : α → Type*} {p q : Σ a, β a}
    (hpq : p = q) (h1 : p.1 = q.1) : h1 ▸ p.2 = q.2 := by
  cases hpq
  rfl

private theorem isUnramifiedIn_iff_notMem_ramifiedSupport {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal ↔ v ∉ TauCeti.NumberField.ramifiedSupport F E := by
  refine ⟨fun hur hv ↦ ?_, fun hv Q hQp hQlies ↦ ?_⟩
  · rw [TauCeti.NumberField.mem_ramifiedSupport,
      TauCeti.dvd_relDiscr_iff_exists_not_isUnramifiedAt] at hv
    obtain ⟨⟨Q, hQp, hQlies⟩, hnot⟩ := hv
    exact hnot (hur Q hQp hQlies)
  · have instQp : Q.IsPrime := hQp
    have instQl : Q.LiesOver v.asIdeal := hQlies
    exact TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v hv Q

/-- Unramifiedness of a prime in a finite intermediate field is preserved under
automorphisms of the ambient algebraic closure. -/
theorem isUnramifiedIn_congr_algEquiv {F E₁ E₂ : Type*} [Field F] [NumberField F]
    [Field E₁] [NumberField E₁] [Algebra F E₁] [Field E₂] [NumberField E₂] [Algebra F E₂]
    (e : E₁ ≃ₐ[F] E₂) (v : HeightOneSpectrum (𝓞 F)) :
    Algebra.IsUnramifiedIn (𝓞 E₁) v.asIdeal ↔ Algebra.IsUnramifiedIn (𝓞 E₂) v.asIdeal := by
  rw [isUnramifiedIn_iff_notMem_ramifiedSupport, isUnramifiedIn_iff_notMem_ramifiedSupport]
  let instAlg12 : Algebra E₁ E₂ := e.toAlgHom.toRingHom.toAlgebra
  have instTow12 : IsScalarTower F E₁ E₂ :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  let instAlg21 : Algebra E₂ E₁ := e.symm.toAlgHom.toRingHom.toAlgebra
  have instTow21 : IsScalarTower F E₂ E₁ :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (e.symm.commutes r).symm
  rw [Finset.Subset.antisymm (TauCeti.NumberField.ramifiedSupport_mono (K := F) (L := E₁) (M := E₂))
    (TauCeti.NumberField.ramifiedSupport_mono (K := F) (L := E₂) (M := E₁))]

/-- The generating set of finite subextensions of `AlgebraicClosure K` unramified
outside `S`. -/
@[expose] def sRamifiedGenSet (F : Type*) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Set (IntermediateField F (AlgebraicClosure F)) :=
  {E | FiniteDimensional F E ∧ IsGalois F E ∧
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

private theorem bot_mem_sRamifiedGenSet (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (⊥ : IntermediateField F (AlgebraicClosure F)) ∈ sRamifiedGenSet F S := by
  let E₀ : IntermediateField F (AlgebraicClosure F) := ⊥
  have instNF0 : NumberField E₀ := NumberField.of_module_finite F E₀
  exact ⟨inferInstance, inferInstance, fun v _ ↦
    (isUnramifiedIn_congr_algEquiv (IntermediateField.botEquiv F (AlgebraicClosure F)).symm v).mp
      ((isUnramifiedIn_iff_notMem_ramifiedSupport v).mpr
        (by simp [TauCeti.NumberField.ramifiedSupport_self]))⟩

private theorem sup_mem_sRamifiedGenSet {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {E₁ E₂ : IntermediateField F (AlgebraicClosure F)}
    (h₁ : E₁ ∈ sRamifiedGenSet F S) (h₂ : E₂ ∈ sRamifiedGenSet F S) :
    E₁ ⊔ E₂ ∈ sRamifiedGenSet F S := by
  rcases h₁ with ⟨hfin₁, hgal₁, hur₁⟩
  rcases h₂ with ⟨hfin₂, hgal₂, hur₂⟩
  let M : IntermediateField F (AlgebraicClosure F) := E₁ ⊔ E₂
  have instFin1 := hfin₁
  have instFin2 := hfin₂
  have instGal1 := hgal₁
  have instGal2 := hgal₂
  have hnormM : Normal F M := by
    let pairSet : Set (IntermediateField F (AlgebraicClosure F)) := {E₁, E₂}
    have instNormP (E : pairSet) : Normal F E.1 := by
      rcases E.2 with h1 | h2
      · rw [h1]
        exact hgal₁.to_normal
      · rw [Set.mem_singleton_iff.mp h2]
        exact hgal₂.to_normal
    have hM_eq : M = ⨆ E : pairSet, E.1 :=
      (sSup_pair (a := E₁) (b := E₂)).symm.trans (sSup_eq_iSup' pairSet)
    rw [hM_eq]
    exact IntermediateField.normal_iSup F (AlgebraicClosure F) (fun E : pairSet ↦ E.1)
  have instGalM : IsGalois F M :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F M, to_normal := hnormM }
  have instNF1 : NumberField E₁ := NumberField.of_module_finite F E₁
  have instNF2 : NumberField E₂ := NumberField.of_module_finite F E₂
  have instNFM : NumberField M := NumberField.of_module_finite F M
  refine ⟨inferInstance, inferInstance, fun v hvS ↦ ?_⟩
  have instMaxV : v.asIdeal.IsMaximal := v.isMaximal
  let inc₁ : E₁ →ₐ[F] M := IntermediateField.inclusion le_sup_left
  let inc₂ : E₂ →ₐ[F] M := IntermediateField.inclusion le_sup_right
  let L₁ : IntermediateField F M := inc₁.fieldRange
  let L₂ : IntermediateField F M := inc₂.fieldRange
  let H₁ : Subgroup Gal(M/F) := L₁.fixingSubgroup
  let H₂ : Subgroup Gal(M/F) := L₂.fixingSubgroup
  have hL_top : L₁ ⊔ L₂ = ⊤ := eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ by
    have hle_map : M ≤ (L₁ ⊔ L₂).map M.val := sup_le
      (fun y hy ↦ ⟨inc₁ ⟨y, hy⟩, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) ⟨⟨y, hy⟩, rfl⟩, rfl⟩)
      (fun y hy ↦ ⟨inc₂ ⟨y, hy⟩, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) ⟨⟨y, hy⟩, rfl⟩, rfl⟩)
    have hx_map : (x : AlgebraicClosure F) ∈ (L₁ ⊔ L₂).map M.val := hle_map hx
    rcases hx_map with ⟨z, hz, hzx⟩
    exact (Subtype.ext hzx : z = ⟨x, hx⟩) ▸ hz
  have hH_inf : H₁ ⊓ H₂ = ⊥ := Subgroup.ext fun σ ↦ by
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    refine ⟨fun ⟨hσ₁, hσ₂⟩ ↦ AlgEquiv.ext fun x ↦ ?_, fun hσ ↦ hσ ▸ ⟨H₁.one_mem, H₂.one_mem⟩⟩
    exact (IntermediateField.mem_fixedField_iff (H₁ ⊓ H₂) x).mp
      ((sup_le ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ L₁).mpr inf_le_left)
        ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ L₂).mpr inf_le_right))
        (hL_top.symm ▸ IntermediateField.mem_top)) σ ⟨hσ₁, hσ₂⟩
  have hur_fixed : ∀ H : Subgroup Gal(M/F),
      have instNFFH : NumberField (IntermediateField.fixedField H) :=
        NumberField.of_module_finite F (IntermediateField.fixedField H)
      Algebra.IsUnramifiedIn (𝓞 (IntermediateField.fixedField H)) v.asIdeal ↔
        ∀ Q ∈ v.asIdeal.primesOver (𝓞 M), Q.inertia Gal(M/F) ≤ H := fun H ↦ by
    let FH := IntermediateField.fixedField H
    have instNFFH : NumberField FH := NumberField.of_module_finite F FH
    let instAlgOFH : Algebra (𝓞 F) FH :=
      RingHom.toAlgebra ((algebraMap F FH).comp (algebraMap (𝓞 F) F))
    have instT1 : IsScalarTower (𝓞 F) F FH := .of_algebraMap_eq' rfl
    have instT2 : IsScalarTower (𝓞 F) (𝓞 FH) FH := .of_algebraMap_eq fun _ ↦ rfl
    have instT3 : IsScalarTower (𝓞 F) (𝓞 FH) (𝓞 M) :=
      .of_algebraMap_eq fun _ ↦ RingOfIntegers.ext rfl
    have instT4 : IsScalarTower (𝓞 FH) (𝓞 M) M := .of_algebraMap_eq fun _ ↦ rfl
    exact Ideal.isUnramifiedIn_iff_forall_inertia_le_of_isIntegralClosure
      (A := 𝓞 F) (K := F) (M := M) (B := 𝓞 M) H (𝓞 FH) v.asIdeal
  have instNFH1 : NumberField (IntermediateField.fixedField H₁) := NumberField.of_module_finite F _
  have instNFH2 : NumberField (IntermediateField.fixedField H₂) := NumberField.of_module_finite F _
  have instNFH12 : NumberField (IntermediateField.fixedField (H₁ ⊓ H₂)) :=
    NumberField.of_module_finite F _
  let e₁ : E₁ ≃ₐ[F] IntermediateField.fixedField H₁ := (AlgEquiv.ofInjectiveField inc₁).trans
    (IntermediateField.equivOfEq (IntermediateField.fixedField_fixingSubgroup L₁).symm)
  let e₂ : E₂ ≃ₐ[F] IntermediateField.fixedField H₂ := (AlgEquiv.ofInjectiveField inc₂).trans
    (IntermediateField.equivOfEq (IntermediateField.fixedField_fixingSubgroup L₂).symm)
  let e₁₂ : IntermediateField.fixedField (H₁ ⊓ H₂) ≃ₐ[F] M :=
    (IntermediateField.equivOfEq (by rw [hH_inf, IntermediateField.fixedField_bot])).trans
      IntermediateField.topEquiv
  exact (isUnramifiedIn_congr_algEquiv e₁₂ v).mp <| (hur_fixed (H₁ ⊓ H₂)).mpr fun Q hQ ↦
    le_inf ((hur_fixed H₁).mp ((isUnramifiedIn_congr_algEquiv e₁ v).mp (hur₁ v hvS)) Q hQ)
      ((hur_fixed H₂).mp ((isUnramifiedIn_congr_algEquiv e₂ v).mp (hur₂ v hvS)) Q hQ)

/-- Every element of `sRamifiedMaximalField K S` lies in some finite intermediate
field unramified outside `S`. -/
theorem exists_mem_sRamifiedGenSet
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ≤ sRamifiedMaximalField F S)
    (K : IntermediateField F M) [FiniteDimensional F K] :
    ∃ E ∈ sRamifiedGenSet F S, K.map M.val ≤ E := by
  let gen := sRamifiedGenSet F S
  have hmem : ∀ x ∈ M, ∃ E ∈ gen, x ∈ E := by
    let U : Subfield (AlgebraicClosure F) :=
      { carrier := {x | ∃ E ∈ gen, x ∈ E}
        mul_mem' := fun {_ _} ⟨E₁, h₁, ha⟩ ⟨E₂, h₂, hb⟩ ↦ ⟨E₁ ⊔ E₂, sup_mem_sRamifiedGenSet h₁ h₂,
          mul_mem ((le_sup_left : E₁ ≤ _) ha) ((le_sup_right : E₂ ≤ _) hb)⟩
        one_mem' := ⟨⊥, bot_mem_sRamifiedGenSet F S, one_mem _⟩
        add_mem' := fun {_ _} ⟨E₁, h₁, ha⟩ ⟨E₂, h₂, hb⟩ ↦ ⟨E₁ ⊔ E₂, sup_mem_sRamifiedGenSet h₁ h₂,
          add_mem ((le_sup_left : E₁ ≤ _) ha) ((le_sup_right : E₂ ≤ _) hb)⟩
        zero_mem' := ⟨⊥, bot_mem_sRamifiedGenSet F S, zero_mem _⟩
        neg_mem' := fun {_} ⟨E, hE, ha⟩ ↦ ⟨E, hE, neg_mem ha⟩
        inv_mem' := fun {_} ⟨E, hE, ha⟩ ↦ ⟨E, hE, inv_mem ha⟩ }
    let UInt : IntermediateField F (AlgebraicClosure F) :=
      { U with algebraMap_mem' := fun r ↦
          ⟨⊥, bot_mem_sRamifiedGenSet F S, IntermediateField.algebraMap_mem ⊥ r⟩ }
    exact fun x hx ↦ (sSup_le (a := UInt) fun E hE y hy ↦ ⟨E, hE, hy⟩) (hM hx)
  let b := Module.Free.chooseBasis F K
  have instFinB : Finite (Module.Free.ChooseBasisIndex F K) := Module.Finite.finite_basis b
  let instFintypeB : Fintype (Module.Free.ChooseBasisIndex F K) := Fintype.ofFinite _
  have hfinset : ∀ s : Finset (Module.Free.ChooseBasisIndex F K),
      ∃ E ∈ gen, ∀ i ∈ s, ((b i : K) : AlgebraicClosure F) ∈ E := fun s ↦ by
    classical
    induction s using Finset.cons_induction with
    | empty =>
      exact ⟨⊥, bot_mem_sRamifiedGenSet F S, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | cons i s _ ih =>
      obtain ⟨E₁, hE₁, hs₁⟩ := ih
      obtain ⟨E₂, hE₂, hi₂⟩ := hmem ((b i : K) : AlgebraicClosure F) (b i : K).1.2
      exact ⟨E₁ ⊔ E₂, sup_mem_sRamifiedGenSet hE₁ hE₂, fun j hj ↦
        (Finset.mem_cons.mp hj).elim (fun hji ↦ hji ▸ (le_sup_right : E₂ ≤ _) hi₂)
          (fun hj' ↦ (le_sup_left : E₁ ≤ _) (hs₁ j hj'))⟩
  obtain ⟨E, hE, hall⟩ := hfinset Finset.univ
  refine ⟨E, hE, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ ?_⟩
  let xK : K := ⟨x, hx⟩
  have h1 := congrArg (fun y : K ↦ ((y : M) : AlgebraicClosure F)) (b.sum_repr xK).symm
  change ((xK : K) : AlgebraicClosure F) ∈ E
  rw [show ((xK : K) : AlgebraicClosure F) = ∑ i, algebraMap F (AlgebraicClosure F) (b.repr xK i) *
    ((b i : K) : AlgebraicClosure F) by simpa [Algebra.smul_def] using h1]
  exact sum_mem fun i _ ↦ mul_mem (E.algebraMap_mem _) (hall i (Finset.mem_univ i))

private theorem ramifiedSupport_subset_of_le_sRamified
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ≤ sRamifiedMaximalField F S)
    (K : IntermediateField F M) [FiniteDimensional F K] :
    have _instFinMap : FiniteDimensional F (K.map M.val) :=
      Module.Finite.equiv (IntermediateField.equivMap K M.val).toLinearEquiv
    have _instNFMap : NumberField (K.map M.val) := NumberField.of_module_finite F _
    TauCeti.NumberField.ramifiedSupport F (K.map M.val) ⊆ hSfin.toFinset := by
  let K' := K.map M.val
  have instFinK' : FiniteDimensional F K' :=
    Module.Finite.equiv (IntermediateField.equivMap K M.val).toLinearEquiv
  have instNFK' : NumberField K' := NumberField.of_module_finite F K'
  obtain ⟨E, ⟨hfinE, _, hurE⟩, hK'E⟩ := exists_mem_sRamifiedGenSet hM K
  have instFinE : FiniteDimensional F E := hfinE
  have instNFE : NumberField E := NumberField.of_module_finite F E
  let instAlgKE : Algebra K' E := (IntermediateField.inclusion hK'E).toRingHom.toAlgebra
  have instTowKE : IsScalarTower F K' E := .of_algebraMap_eq fun _ ↦ rfl
  refine (TauCeti.NumberField.ramifiedSupport_mono (K := F) (L := K') (M := E)).trans fun v hv ↦ ?_
  apply hSfin.mem_toFinset.mpr
  by_contra hvS
  exact (isUnramifiedIn_iff_notMem_ramifiedSupport v).mp (hurE v hvS) hv

private theorem finite_openNormalSubgroup_galois_index_le
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    {M : IntermediateField F (AlgebraicClosure F)} [IsGalois F M]
    (hM : M ≤ sRamifiedMaximalField F S) (D : ℕ) :
    {N : OpenNormalSubgroup Gal(M/F) | N.toSubgroup.index ≤ D}.Finite := by
  let G := Gal(M/F)
  let Target := {L : {L : IntermediateField F (AlgebraicClosure F) // FiniteDimensional F L} |
    have instNFL : NumberField L.1 :=
      let instFinL := L.2
      NumberField.of_module_finite F L.1
    Module.finrank F L.1 ≤ D ∧ TauCeti.NumberField.ramifiedSupport F L.1 ⊆ hSfin.toFinset}
  have instFinTarget : Finite Target :=
    (TauCeti.NumberField.finite_of_finrank_le_of_ramifiedSupport_subset
      (AlgebraicClosure F) D hSfin.toFinset).to_subtype
  let φ : {N : OpenNormalSubgroup G | N.toSubgroup.index ≤ D} → Target := fun ⟨N, hN⟩ ↦ by
    let Nc : ClosedSubgroup G := ⟨N.toSubgroup, N.toOpenSubgroup.isClosed⟩
    let K : IntermediateField F M := IntermediateField.fixedField N.toSubgroup
    have hKfix : K.fixingSubgroup = N.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField Nc
    have instFinK : FiniteDimensional F K :=
      (InfiniteGalois.isOpen_iff_finite K).mp (hKfix.symm ▸ N.toOpenSubgroup.isOpen)
    have instGalK : IsGalois F K :=
      (InfiniteGalois.normal_iff_isGalois K).mp (hKfix.symm ▸ N.isNormal')
    let K' : IntermediateField F (AlgebraicClosure F) := K.map M.val
    have instFinK' : FiniteDimensional F K' :=
      Module.Finite.equiv (IntermediateField.equivMap K M.val).toLinearEquiv
    have instNFK' : NumberField K' := NumberField.of_module_finite F K'
    have hcard : Module.finrank F K = N.toSubgroup.index := by
      rw [← IsGalois.card_aut_eq_finrank F K, Subgroup.index_eq_card]
      exact Nat.card_congr (InfiniteGalois.normalAutEquivQuotient Nc).symm.toEquiv
    have heq : Module.finrank F K' = Module.finrank F K :=
      LinearEquiv.finrank_eq (IntermediateField.equivMap K M.val).symm.toLinearEquiv
    have hleD : Module.finrank F K' ≤ D := by
      have hN' : N.toSubgroup.index ≤ D := hN
      omega
    exact ⟨⟨K', instFinK'⟩, hleD, ramifiedSupport_subset_of_le_sRamified hSfin hM K⟩
  refine Finite.of_injective φ fun ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ hφ ↦ Subtype.ext ?_
  have hmap_eq : (IntermediateField.fixedField N₁.toSubgroup).map M.val =
      (IntermediateField.fixedField N₂.toSubgroup).map M.val := congrArg (fun t ↦ t.1.1) hφ
  have hfix_eq : IntermediateField.fixedField N₁.toSubgroup =
      IntermediateField.fixedField N₂.toSubgroup := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hx' : (x : AlgebraicClosure F) ∈
          (IntermediateField.fixedField N₁.toSubgroup).map M.val := ⟨x, hx, rfl⟩
      rw [hmap_eq] at hx'
      rcases hx' with ⟨y, hy, hyx⟩
      exact (M.val.injective hyx : y = x) ▸ hy
    · have hx' : (x : AlgebraicClosure F) ∈
          (IntermediateField.fixedField N₂.toSubgroup).map M.val := ⟨x, hx, rfl⟩
      rw [← hmap_eq] at hx'
      rcases hx' with ⟨y, hy, hyx⟩
      exact (M.val.injective hyx : y = x) ▸ hy
  let Nc₁ : ClosedSubgroup G := ⟨N₁.toSubgroup, N₁.toOpenSubgroup.isClosed⟩
  let Nc₂ : ClosedSubgroup G := ⟨N₂.toSubgroup, N₂.toOpenSubgroup.isClosed⟩
  have hsub_eq : N₁.toSubgroup = N₂.toSubgroup :=
    (InfiniteGalois.fixingSubgroup_fixedField Nc₁).symm.trans
      ((congrArg IntermediateField.fixingSubgroup hfix_eq).trans
        (InfiniteGalois.fixingSubgroup_fixedField Nc₂))
  ext g
  exact SetLike.ext_iff.mp hsub_eq g

/-- **Hermite–Minkowski bounded-index open subgroup finiteness**
(`\label{thm:tcb_hermite_milnor_h2}`): for every number field $F$, finite set of primes $S$,
Galois subextension $M \le F_S$, and bound $d \in \mathbb{N}$, the Galois group
$\mathrm{Gal}(M / F)$ has only finitely many open subgroups of index at most $d$. -/
theorem finite_openSubgroup_sRamifiedGalois_index_le
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    {M : IntermediateField F (AlgebraicClosure F)} [IsGalois F M]
    (hM : M ≤ sRamifiedMaximalField F S) (d : ℕ) :
    {U : OpenSubgroup Gal(M/F) | U.toSubgroup.index ≤ d}.Finite := by
  classical
  let G := Gal(M/F)
  let NormBdd := {N : OpenNormalSubgroup G | N.toSubgroup.index ≤ d.factorial}
  have instFinNormBdd : Finite NormBdd :=
    (finite_openNormalSubgroup_galois_index_le hSfin hM d.factorial).to_subtype
  have instFinQuotN (N : NormBdd) : Finite (G ⧸ N.1.toSubgroup) :=
    inferInstanceAs (Finite (G ⧸ N.1.toOpenSubgroup.toSubgroup))
  have instFinSubQuot (N : NormBdd) : Finite (Subgroup (G ⧸ N.1.toSubgroup)) :=
    Finite.of_injective (fun H : Subgroup (G ⧸ N.1.toSubgroup) ↦ (H : Set (G ⧸ N.1.toSubgroup)))
      (SetLike.coe_injective (A := Subgroup (G ⧸ N.1.toSubgroup)))
  have hcore_open : ∀ U : OpenSubgroup G,
      IsOpen (((MulAction.toPermHom G (G ⧸ U.toSubgroup)).ker : Subgroup G) : Set G) := fun U ↦ by
    have instFinQU : Finite (G ⧸ U.toSubgroup) := inferInstance
    rw [show (((MulAction.toPermHom G (G ⧸ U.toSubgroup)).ker : Subgroup G) : Set G) =
      ⋂ x : G ⧸ U.toSubgroup, (MulAction.stabilizer G x : Set G) from Set.ext fun g ↦
        ⟨fun hg ↦ Set.mem_iInter.mpr fun x ↦ Equiv.Perm.ext_iff.mp hg x,
          fun hg ↦ Equiv.Perm.ext fun x ↦ Set.mem_iInter.mp hg x⟩]
    refine isOpen_iInter_of_finite fun x ↦ ?_
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective x
    rw [show (MulAction.stabilizer G (g₀ : G ⧸ U.toSubgroup) : Set G) =
      (fun g : G ↦ g₀⁻¹ * g * g₀) ⁻¹' (U.toSubgroup : Set G) from Set.ext fun g ↦ by
        change ((g * g₀ : G) : G ⧸ U.toSubgroup) = (g₀ : G ⧸ U.toSubgroup) ↔ _
        rw [QuotientGroup.eq, show (g * g₀)⁻¹ * g₀ = (g₀⁻¹ * g * g₀)⁻¹ by group,
          Subgroup.inv_mem_iff]
        rfl]
    exact U.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  let core : OpenSubgroup G → OpenNormalSubgroup G := fun U ↦
    ⟨⟨(MulAction.toPermHom G (G ⧸ U.toSubgroup)).ker, hcore_open U⟩,
      (MulAction.toPermHom G (G ⧸ U.toSubgroup)).normal_ker⟩
  have hcore_idx : ∀ U : OpenSubgroup G, U.toSubgroup.index ≤ d →
      (core U).toSubgroup.index ≤ d.factorial := fun U hU ↦ by
    have instFinQU : Finite (G ⧸ U.toSubgroup) := inferInstance
    let instFintypeQU : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
    rw [Subgroup.index_eq_card]
    refine (Nat.card_le_card_of_injective
      (QuotientGroup.kerLift (MulAction.toPermHom G (G ⧸ U.toSubgroup)))
      (QuotientGroup.kerLift_injective _)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card]
    exact Nat.factorial_le hU
  have hcore_le : ∀ U : OpenSubgroup G, (core U).toSubgroup ≤ U.toSubgroup := fun U g hg ↦ by
    simpa [QuotientGroup.eq] using Equiv.Perm.ext_iff.mp hg ((1 : G) : G ⧸ U.toSubgroup)
  let ψ : {U : OpenSubgroup G | U.toSubgroup.index ≤ d} →
      Σ N : NormBdd, Subgroup (G ⧸ N.1.toSubgroup) := fun ⟨U, hU⟩ ↦
    ⟨⟨core U, hcore_idx U hU⟩, U.toSubgroup.map (QuotientGroup.mk' (core U).toSubgroup)⟩
  refine Finite.of_injective ψ fun ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩ hψ ↦ Subtype.ext ?_
  have hN_eq : (ψ ⟨U₁, hU₁⟩).1 = (ψ ⟨U₂, hU₂⟩).1 := congrArg Sigma.fst hψ
  have hcore_eq : (core U₁).toSubgroup = (core U₂).toSubgroup :=
    congrArg (fun x : NormBdd ↦ x.1.toSubgroup) hN_eq
  have hquot : ∀ (N K : Subgroup G) [N.Normal], N ≤ K → ∀ y : G,
      (y : G ⧸ N) ∈ K.map (QuotientGroup.mk' N) ↔ y ∈ K := fun N K _ hNK y ↦ by
    simp only [Subgroup.mem_map, QuotientGroup.mk'_apply]
    exact ⟨fun ⟨k, hk, hky⟩ ↦
        mul_inv_cancel_left k y ▸ K.mul_mem hk (hNK (QuotientGroup.eq.mp hky)),
      fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hmap_eq : U₁.toSubgroup.map (QuotientGroup.mk' (core U₁).toSubgroup) =
      U₂.toSubgroup.map (QuotientGroup.mk' (core U₁).toSubgroup) := by
    have hcast : ∀ {a b : NormBdd} (hab : a = b) (H : Subgroup (G ⧸ a.1.toSubgroup)) (g : G),
        (g : G ⧸ b.1.toSubgroup) ∈ (hab ▸ H : Subgroup (G ⧸ b.1.toSubgroup)) ↔
          (g : G ⧸ a.1.toSubgroup) ∈ H := by
      intro a b hab H g
      cases hab
      rfl
    have hsnd := sigma_snd_eq_of_eq hψ hN_eq
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hmem := (hcast hN_eq (ψ ⟨U₁, hU₁⟩).2 g).symm.trans
      (SetLike.ext_iff.mp hsnd (g : G ⧸ (core U₂).toSubgroup))
    change (g : G ⧸ (core U₁).toSubgroup) ∈
        U₁.toSubgroup.map (QuotientGroup.mk' (core U₁).toSubgroup) ↔
      (g : G ⧸ (core U₁).toSubgroup) ∈
        U₂.toSubgroup.map (QuotientGroup.mk' (core U₁).toSubgroup)
    rwa [hquot _ _ (hcore_le U₁), hquot _ _ (hcore_eq ▸ hcore_le U₂),
      ← hquot _ _ (hcore_le U₂), ← hquot _ _ (hcore_le U₁)]
  have hsub_eq : U₁.toSubgroup = U₂.toSubgroup := by
    rw [← Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le (hcore_le U₁)), hmap_eq,
      Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le (hcore_eq ▸ hcore_le U₂))]
  ext g
  exact SetLike.ext_iff.mp hsub_eq g

/-- **Finiteness of $Z^1$ and $H^1$ from bounded-index open subgroup finiteness**
(`\label{thm:tcb_hermite_milnor_h2}`): over any compact topological group $G$ with finitely many
open subgroups of each bounded index, both `Z1 G A` and `H1 G A` are finite for every finite
discrete continuous $G$-module $A$. -/
theorem finite_z1_and_h1_of_finite_openSubgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hbdd : ∀ d : ℕ, {U : OpenSubgroup G | U.toSubgroup.index ≤ d}.Finite)
    (A : Type*) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A] :
    Finite (Z1 G A) ∧ Finite (H1 G A) := by
  classical
  obtain ⟨K₀, hK₀⟩ := (Set.finite_univ (α := A)).exists_openNormalSubgroup_smul_eq_self (G := G)
  have instFinQK₀ : Finite (G ⧸ K₀.toSubgroup) :=
    inferInstanceAs (Finite (G ⧸ K₀.toOpenSubgroup.toSubgroup))
  let instFinIdxK₀ : K₀.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let B : ℕ := Nat.card A * K₀.toSubgroup.index
  let SubBdd := {U : OpenSubgroup G | U.toSubgroup.index ≤ B}
  have instFinSubBdd : Finite SubBdd := (hbdd B).to_subtype
  have instFinCoset (U : SubBdd) : Finite (Quotient (QuotientGroup.leftRel U.1.toSubgroup)) :=
    inferInstanceAs (Finite (G ⧸ U.1.toSubgroup))
  have hc_mul_all : ∀ (c : Z1 G A) (g h : G), c.val (g * h) = c.val g + g • c.val h :=
    fun c g h ↦ ((mem_Z1_iff.mp c.property).2 g h).trans (add_comm _ _)
  let enc : Z1 G A → Σ U : SubBdd, (Quotient (QuotientGroup.leftRel U.1.toSubgroup) → A) :=
    fun c ↦ by
      have hc_cont : Continuous c.val := (mem_Z1_iff.mp c.property).1
      have hc_mul := hc_mul_all c
      have hc_one : c.val 1 = 0 := by
        have h1 := hc_mul 1 1
        rw [mul_one, one_smul] at h1
        exact (add_right_cancel ((zero_add (c.val 1)).trans h1)).symm
      let cK : K₀.toSubgroup →* Multiplicative A :=
        { toFun := fun k ↦ .ofAdd (c.val k.1)
          map_one' := congrArg Multiplicative.ofAdd hc_one
          map_mul' := fun k₁ k₂ ↦ by
            rw [← ofAdd_add, Subgroup.coe_mul, hc_mul k₁.1 k₂.1,
              hK₀ k₁.1 k₁.2 (c.val k₂.1) trivial] }
      let Uc : OpenSubgroup G := ⟨{
          carrier := {u : G | u ∈ K₀.toSubgroup ∧ c.val u = 0}
          one_mem' := ⟨K₀.toSubgroup.one_mem, hc_one⟩
          mul_mem' := fun hu₁ hu₂ ↦ ⟨K₀.toSubgroup.mul_mem hu₁.1 hu₂.1, by
            rw [hc_mul, hu₁.2, hu₂.2, smul_zero, add_zero]⟩
          inv_mem' := fun {u} hu ↦ ⟨K₀.toSubgroup.inv_mem hu.1, by
            have hinv := hc_mul u⁻¹ u
            rw [inv_mul_cancel, hc_one, hu.2, smul_zero, add_zero] at hinv
            exact hinv.symm⟩ },
        K₀.toOpenSubgroup.isOpen.inter ((isOpen_discrete ({0} : Set A)).preimage hc_cont)⟩
      have hUc_le : Uc.toSubgroup ≤ K₀.toSubgroup := fun _ hu ↦ hu.1
      have hsub_eq : Uc.toSubgroup.subgroupOf K₀.toSubgroup = cK.ker :=
        Subgroup.ext fun k ↦ (and_iff_right k.2).trans ofAdd_eq_one.symm
      have hrel_le : Uc.toSubgroup.relIndex K₀.toSubgroup ≤ Nat.card A := by
        rw [Subgroup.relIndex, hsub_eq, Subgroup.index_eq_card,
          ← Nat.card_congr (Multiplicative.toAdd : Multiplicative A ≃ A)]
        exact Nat.card_le_card_of_injective (QuotientGroup.kerLift cK)
          (QuotientGroup.kerLift_injective cK)
      have hUc_idx : Uc.toSubgroup.index ≤ B :=
        Subgroup.relIndex_mul_index hUc_le ▸ Nat.mul_le_mul_right K₀.toSubgroup.index hrel_le
      refine ⟨⟨Uc, hUc_idx⟩, Quotient.lift c.val fun g₁ g₂ hrel ↦ ?_⟩
      have hu : g₁⁻¹ * g₂ ∈ Uc.toSubgroup := QuotientGroup.leftRel_apply.mp hrel
      conv_rhs => rw [(mul_inv_cancel_left g₁ g₂).symm, hc_mul, hu.2, smul_zero, add_zero]
  have hZ1_fin : Finite (Z1 G A) := Finite.of_injective enc fun c₁ c₂ henc ↦
    Subtype.ext <| funext fun g ↦ by
      have hU : (enc c₁).1 = (enc c₂).1 := congrArg Sigma.fst henc
      have hfun : ∀ q, (hU ▸ (enc c₁).2) q = (enc c₂).2 q := congrFun (sigma_snd_eq_of_eq henc hU)
      have hcast : ∀ {U₁ U₂ : SubBdd} (h : U₁ = U₂)
          (f : Quotient (QuotientGroup.leftRel U₁.1.toSubgroup) → A) (x : G),
          (h ▸ f) ⟦x⟧ = f ⟦x⟧ := by
        intro U₁ U₂ h f x
        cases h
        rfl
      exact (hcast hU (enc c₁).2 g).symm.trans (hfun ⟦g⟧)
  have instFinZ1 : Finite (Z1 G A) := hZ1_fin
  exact ⟨hZ1_fin, Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)⟩

/-- **Unconditional Hermite–Minkowski degree-one cohomology finiteness**
(`\label{thm:tcb_hermite_milnor_h2}`): for every number field $F$, finite set of primes $S$,
Galois subextension $M \le F_S$, and finite discrete continuous $\mathrm{Gal}(M/F)$-module $A$,
both `Z1 Gal(M/F) A` and `H1 Gal(M/F) A` are finite. -/
theorem finite_z1_and_h1_sRamifiedGalois
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    {M : IntermediateField F (AlgebraicClosure F)} [IsGalois F M]
    (hM : M ≤ sRamifiedMaximalField F S)
    (A : Type*) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction Gal(M/F) A] [ContinuousSMul Gal(M/F) A] [Finite A] :
    Finite (Z1 Gal(M/F) A) ∧ Finite (H1 Gal(M/F) A) :=
  finite_z1_and_h1_of_finite_openSubgroup (finite_openSubgroup_sRamifiedGalois_index_le hSfin hM) A

/-- **Unconditional Hermite–Minkowski mod-$\ell^n$ Tate-twist $H^1$ finiteness**
(`\label{thm:tcb_hermite_milnor_h2}`): for every prime $\ell$, number field $F$, finite set of
primes $S$, Galois subextension $M \le F_S$, continuous character
$\chi : \mathrm{Gal}(M/F) \to_{\mathrm{t}*} \mathbb{Z}_\ell^\times$, integer weight
$r \in \mathbb{Z}$, and level $n \in \mathbb{N}$, `H1 Gal(M/F) (ModPowTateTwist χ r n)` is
finite. -/
theorem finite_h1_modPowTateTwist_sRamifiedGalois
    {ℓ : ℕ} [Fact ℓ.Prime] {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    {M : IntermediateField F (AlgebraicClosure F)} [IsGalois F M]
    (hM : M ≤ sRamifiedMaximalField F S)
    (χ : Gal(M/F) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Finite (H1 Gal(M/F) (ModPowTateTwist χ r n)) :=
  (finite_z1_and_h1_sRamifiedGalois hSfin hM (ModPowTateTwist χ r n)).2

/-- **Unconditional Milnor projective-limit comparison for $H^2(\mathrm{Gal}(M/F),
\mathbb{Z}_\ell(\chi^r))$** (`\label{thm:tcb_hermite_milnor_h2}`): when $S$ is finite,
`H2 Gal(M/F) (PadicTateLine χ r)` is canonically isomorphic to
`InverseLimitTower (fun n ↦ H2 Gal(M/F) (ModPowTateTwist χ r n))` for every Galois $M \le F_S$ and
every integer weight $r \in \mathbb{Z}$. -/
def h2SRamifiedPadicTateLineEquivInverseLimit
    {ℓ : ℕ} [Fact ℓ.Prime] {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    {M : IntermediateField F (AlgebraicClosure F)} [IsGalois F M]
    (hM : M ≤ sRamifiedMaximalField F S)
    (χ : Gal(M/F) →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    H2 Gal(M/F) (PadicTateLine χ r) ≃+
      InverseLimitTower (fun n ↦ H2 Gal(M/F) (ModPowTateTwist χ r n)) (tateModPowH2Reduce χ r) :=
  tateH2PadicTateLineEquivInverseLimit χ r
    fun n ↦ (finite_z1_and_h1_sRamifiedGalois hSfin hM (ModPowTateTwist χ r n)).1

/-- Full $G_{F, S}$ specialization of `h2SRamifiedPadicTateLineEquivInverseLimit` at the
$\ell$-adic cyclotomic character (`\label{thm:tcb_hermite_milnor_h2}`). -/
def h2SRamifiedGroupPadicTateLineEquivInverseLimit
    (ℓ : ℕ) [Fact ℓ.Prime] {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : sPrimesAboveSet F ℓ ⊆ S)
    (r : ℤ) :
    H2 (sRamifiedGaloisGroup F S) (PadicTateLine (sRamifiedCyclotomicChar ℓ F S hSℓ) r) ≃+
      InverseLimitTower
        (fun n ↦ H2 (sRamifiedGaloisGroup F S)
          (ModPowTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) r n))
        (tateModPowH2Reduce (sRamifiedCyclotomicChar ℓ F S hSℓ) r) :=
  h2SRamifiedPadicTateLineEquivInverseLimit hSfin le_rfl (sRamifiedCyclotomicChar ℓ F S hSℓ) r

/-- Categorical `PadicCohomology` projective-limit isomorphism on $G_{F, S}$ via
`padicH2LimEquivOfFiniteExplicitH1` (`\label{thm:tcb_hermite_milnor_h2}`). -/
def padicCohomologySRamifiedLimEquiv
    (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : sPrimesAboveSet F ℓ ⊆ S)
    (r : ℤ) :
    PadicCohomology (sRamifiedCyclotomicChar ℓ F S hSℓ) r 2 ≃ₗ[ℤ_[ℓ]]
      (tateCohomologyTower (sRamifiedCyclotomicChar ℓ F S hSℓ) r 2).lim :=
  padicH2LimEquivOfFiniteExplicitH1 (sRamifiedCyclotomicChar ℓ F S hSℓ) r
    (finite_h1_modPowTateTwist_sRamifiedGalois hSfin le_rfl (sRamifiedCyclotomicChar ℓ F S hSℓ) r)

end HermiteMinkowskiSRamified

/-! ### 3. Universe-Polymorphic Small Number-Field Copy (`(F : Type u) ≃ₐ[ℚ] (F₀ : Type 0)`) -/

section SmallNumberFieldCopy

/-- Canonical `Type 0` subfield copy of any universe-polymorphic number field `F : Type u`,
realized as the image of a $\mathbb{Q}$-embedding `F →ₐ[ℚ] AlgebraicClosure ℚ`
(`\label{prop:tcb_small_number_field_copy}`). -/
abbrev numberFieldSmallCopy (F : Type u) [Field F] [NumberField F] : Type :=
  ↥(IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosure ℚ).fieldRange

/-- Canonical $\mathbb{Q}$-algebra equivalence `F ≃ₐ[ℚ] numberFieldSmallCopy F`. -/
def numberFieldSmallAlgEquiv (F : Type u) [Field F] [NumberField F] :
    F ≃ₐ[ℚ] numberFieldSmallCopy F :=
  (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosure ℚ).equivFieldRange

/-- `NumberField` instance on `numberFieldSmallCopy F : Type 0`. -/
scoped instance instNumberFieldSmallCopy (F : Type u) [Field F] [NumberField F] :
    NumberField (numberFieldSmallCopy F) := by
  have instFinQ : Module.Finite ℚ (numberFieldSmallCopy F) :=
    Module.Finite.equiv (numberFieldSmallAlgEquiv F).toLinearEquiv
  exact NumberField.of_module_finite ℚ (numberFieldSmallCopy F)

/-- Canonical ring isomorphism `𝓞 F ≃+* 𝓞 (numberFieldSmallCopy F)` on rings of integers. -/
def ringOfIntegersSmallRingEquiv (F : Type u) [Field F] [NumberField F] :
    𝓞 F ≃+* 𝓞 (numberFieldSmallCopy F) :=
  let fwd := (RingOfIntegers.mapAlgHom (numberFieldSmallAlgEquiv F).toAlgHom).toRingHom
  let bwd := (RingOfIntegers.mapAlgHom (numberFieldSmallAlgEquiv F).symm.toAlgHom).toRingHom
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ RingOfIntegers.ext <|
      (numberFieldSmallAlgEquiv F).symm_apply_apply (x : F)
    right_inv := fun y ↦ RingOfIntegers.ext <|
      (numberFieldSmallAlgEquiv F).apply_symm_apply (y : numberFieldSmallCopy F)
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

/-- Canonical multiplicative group isomorphism on Milnor--Quillen $K_2$ induced by any ring
isomorphism `e : R₁ ≃+* R₂`. -/
def algebraicK2Congr {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] (e : R₁ ≃+* R₂) :
    PaperLib.Algebra.KTheory.AlgebraicK2 R₁ ≃* PaperLib.Algebra.KTheory.AlgebraicK2 R₂ :=
  let fwd := PaperLib.Algebra.KTheory.AlgebraicK2.map e.toRingHom
  let bwd := PaperLib.Algebra.KTheory.AlgebraicK2.map e.symm.toRingHom
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      dsimp only [fwd, bwd]
      rw [PaperLib.Algebra.KTheory.AlgebraicK2.map_map,
        show e.symm.toRingHom.comp e.toRingHom = RingHom.id R₁ from
          RingHom.ext e.symm_apply_apply,
        PaperLib.Algebra.KTheory.AlgebraicK2.map_id, MonoidHom.id_apply]
    right_inv := fun y ↦ by
      dsimp only [fwd, bwd]
      rw [PaperLib.Algebra.KTheory.AlgebraicK2.map_map,
        show e.toRingHom.comp e.symm.toRingHom = RingHom.id R₂ from
          RingHom.ext e.apply_symm_apply,
        PaperLib.Algebra.KTheory.AlgebraicK2.map_id, MonoidHom.id_apply]
    map_mul' := fwd.map_mul }

/-- Evaluation of `algebraicK2Congr e` on `x : AlgebraicK2 R₁`. -/
@[scoped simp]
theorem algebraicK2Congr_apply {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] (e : R₁ ≃+* R₂)
    (x : PaperLib.Algebra.KTheory.AlgebraicK2 R₁) :
    algebraicK2Congr e x = PaperLib.Algebra.KTheory.AlgebraicK2.map e.toRingHom x := by
  rfl

/-- Inverse of `algebraicK2Congr e` agrees with `algebraicK2Congr e.symm`. -/
@[scoped simp]
theorem algebraicK2Congr_symm {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] (e : R₁ ≃+* R₂) :
    (algebraicK2Congr e).symm = algebraicK2Congr e.symm := by
  exact MulEquiv.ext fun _ ↦ rfl

/-- Canonical `Type 0` isomorphism `AlgebraicK2 (𝓞 F) ≃* AlgebraicK2 (𝓞 (numberFieldSmallCopy F))`
(`\label{prop:tcb_small_number_field_copy}`). -/
@[expose] def algebraicK2SmallMulEquiv (F : Type u) [Field F] [NumberField F] :
    AlgebraicK2 (𝓞 F) ≃* AlgebraicK2 (𝓞 (numberFieldSmallCopy F)) :=
  algebraicK2Congr (ringOfIntegersSmallRingEquiv F)

/-- Evaluation of `algebraicK2SmallMulEquiv F` via `AlgebraicK2.map`. -/
@[scoped simp]
theorem algebraicK2SmallMulEquiv_apply (F : Type u) [Field F] [NumberField F]
    (x : PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) :
    algebraicK2SmallMulEquiv F x =
      PaperLib.Algebra.KTheory.AlgebraicK2.map (ringOfIntegersSmallRingEquiv F).toRingHom x := by
  rfl

end SmallNumberFieldCopy

end PaperLib.Iwasawa.TateChernBijection
end
