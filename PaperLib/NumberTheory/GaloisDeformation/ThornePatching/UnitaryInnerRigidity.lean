/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupDeformation
public import PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility.ReducibilityIdealGma
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Inner-Conjugation Coboundary Triviality and Projective Polarized Rigidity

This module establishes the unconditional cohomological inner-conjugation theory and projective
centralizer rigidity theorems underlying Taylor--Wiles--Thorne patching for polarized unitary
Galois deformations, proved directly atop live `TauCeti.ContCohomology`,
`PaperLib.NumberTheory.Selmer.Cocycle`, `PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup`,
`PolarizedGroupDeformation`, `CentralizerRigidity`, and
`PseudocharReducibility.ReducibilityIdealGma` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional Topological-Group `H¹` Inner-Conjugation Coboundary Triviality and General Sah's
   Lemma**: for any topological group `G` (including profinite Galois groups, with no local
   compactness or discreteness assumption) and continuous `G`-module `M`, both right (`g ↦ k⁻¹ g k`)
   and left (`g ↦ k g k⁻¹`) inner conjugation act as the identity on `TauCeti.ContCohomology.H1 G M`
   via explicit `1`-coboundaries; compatible-pair pullbacks are homotopy-invariant under left and
   right inner conjugation; and any central element `z ∈ Z(G)` acts as the identity on `H¹(G, M)`
   (general operator-level Sah's lemma, implying `Subsingleton (H1 G M)` whenever `z • · - id`
   admits a continuous `G`-equivariant retraction).
2. **Algebraic `FirstCohomology` Functoriality, Polarized Adjoint Coboundaries, and Tangent Space
   Rigidity**: compatible-pair `R`-linear pullbacks on `NumberTheory.FirstCohomology G M`,
   inner-conjugation triviality, operator-level Sah vanishing, explicit strict equivalence of
   inner-conjugated polarized dual-number liftings via `polarizedFramedTangentEquiv`, and Sah
   vanishing for `TangentSpace (polarizedDeformationFunctor r₀ χ)`.
3. **Projective & Polarized Centralizer Rigidity**: invariance of `HasScalarCentralizer` under
   scalar character twists, matrix conjugation, and inner automorphisms; projective intertwiner
   uniqueness up to central scalars (and over Artinian local algebras `A : ArtinLocalAlg Λ k`);
   invariance of `PolarizedCentralizerTrivial` under `CHTGroup`-conjugation and inner automorphisms;
   `±1` polarized intertwiner rigidity over fields; freeness of the `kerAugmentationGL n A` torsor
   action on `PolarizedFramedLift r₀ χ A`; and natural isomorphisms / Schlessinger `(H_4)` transfer
   for inner-conjugated and `CHTGroup`-conjugated polarized deformation functors.
4. **Taylor Pseudocharacter and Bellaïche--Chenevier / Ribet GMA Inner-Conjugacy Invariance**:
   inner-conjugacy invariance of `TaylorPseudochar`, `charpolyThree`, `GmaTwo.diagCharOne`,
   `GmaTwo.diagCharTwo`, `GmaTwo.twistChar`, explicit twisted coboundary formula for inner
   conjugation on `IsTwistedOneCocycle` and `GmaTwo.ribetCocycle`, invariance of
   `¬ IsTwistedCoboundary`, and the twisted Sah vanishing lemma.
5. **Closed Ground Realizations and Sharpness Counterexamples**: concrete `0`-binder realizations
   over `ℚ`, plus sharpness counterexamples showing that outer inversion `g ↦ g⁻¹` acts
   nontrivially (`-1 ≠ 1`) on `ContCohomology.H1 ((ZMod 7)ˣ) (ZMod 3)` and
   `FirstCohomology ((ZMod 7)ˣ) (ZMod 3)`, that dropping `HasScalarCentralizer` breaks projective
   intertwiner uniqueness, and that dropping the odd-parity hypothesis breaks `±1` polarized
   rigidity.

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS **108** (2008), 1–181.
* B. Mazur, *Deforming Galois representations*, in *Galois Groups over `ℚ`*, MSRI Publ. **16**,
  Springer (1989), 385–437.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  Math. Wiss. **323**, Springer (2008), Ch. I §5.
* J. Thorne, *On the automorphy of `l`-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855–920.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, SMF (2009), Ch. 1.
* K. A. Ribet, *A modular construction of unramified `p`-extensions of `ℚ(μ_p)`*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation TauCeti.ContCohomology
open Matrix (GeneralLinearGroup)
open GaloisDeformation PaperLib.GaloisDeformation
open PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility
open scoped PaperLib.GaloisDeformation

universe uG uH uM uN uR

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching

/-! ### Section 1: Unconditional Profinite `H¹` Inner-Conjugation Triviality and Sah's Lemma -/

section ContinuousInnerConjugation

section InnerAutomorphisms

variable {G : Type uG} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Continuous right (inverse) inner automorphism `g ↦ k⁻¹ * g * k` of a topological group `G`. -/
@[expose] def innerConjContHom (k : G) : G →ₜ* G where
  toFun g := k⁻¹ * g * k
  map_one' := by simp
  map_mul' _ _ := by simp [mul_assoc]
  continuous_toFun := (continuous_mul_const k).comp (continuous_const_mul k⁻¹)

/-- Evaluation formula for `innerConjContHom`. -/
@[simp] theorem innerConjContHom_apply (k g : G) : innerConjContHom k g = k⁻¹ * g * k := rfl

/-- Continuous left inner automorphism `g ↦ k * g * k⁻¹` of a topological group `G`. -/
@[expose] def innerConjLeftContHom (k : G) : G →ₜ* G where
  toFun g := k * g * k⁻¹
  map_one' := by simp
  map_mul' _ _ := by simp [mul_assoc]
  continuous_toFun := (continuous_mul_const k⁻¹).comp (continuous_const_mul k)

/-- Evaluation formula for `innerConjLeftContHom`. -/
@[simp] theorem innerConjLeftContHom_apply (k g : G) : innerConjLeftContHom k g = k * g * k⁻¹ := rfl

/-- `innerConjLeftContHom k` equals `innerConjContHom k⁻¹`. -/
theorem innerConjLeftContHom_eq_inv (k : G) : innerConjLeftContHom k = innerConjContHom k⁻¹ := by
  ext g; simp

end InnerAutomorphisms

section CoeffActionMaps

variable {G : Type uG} [Group G] {M : Type uM} [AddCommGroup M] [DistribMulAction G M]

variable (M) in
/-- Additive coefficient action `m ↦ k • m` on a `G`-module `M`. -/
@[expose] def innerConjCoeffHom (k : G) : M →+ M :=
  DistribSMul.toAddMonoidHom M k

/-- Evaluation formula for `innerConjCoeffHom`. -/
@[simp] theorem innerConjCoeffHom_apply (k : G) (m : M) : innerConjCoeffHom M k m = k • m := rfl

/-- Continuous `G`-equivariant endomorphism `m ↦ z • m` induced by a central element `z ∈ Z(G)`. -/
@[expose] def centralSmulGModHom (z : G) (hz : ∀ g : G, z * g = g * z) : M →+[G] M where
  toFun m := z • m
  map_zero' := smul_zero z
  map_add' m₁ m₂ := smul_add z m₁ m₂
  map_smul' g m := by simp only [MonoidHom.id_apply, smul_smul, hz g]

/-- Continuous `G`-equivariant endomorphism `m ↦ z • m - m` induced by a central `z ∈ Z(G)`. -/
@[expose] def centralSubOneGModHom (z : G) (hz : ∀ g : G, z * g = g * z) : M →+[G] M where
  toFun m := z • m - m
  map_zero' := by simp
  map_add' m₁ m₂ := by rw [smul_add]; abel
  map_smul' g m := by simp only [MonoidHom.id_apply, smul_sub, smul_smul, hz g]

/-- Equivariance of the right inner-conjugation pair `(g ↦ k⁻¹ * g * k, m ↦ k • m)`. -/
theorem innerConjCoeffHom_smul [TopologicalSpace G] [SeparatelyContinuousMul G]
    (k g : G) (m : M) :
    innerConjCoeffHom M k (innerConjContHom k g • m) = g • innerConjCoeffHom M k m := by
  simp only [innerConjCoeffHom_apply, innerConjContHom_apply, smul_smul]
  congr 1; simp [mul_assoc]

/-- Equivariance of the left inner-conjugation pair `(g ↦ k * g * k⁻¹, m ↦ k⁻¹ • m)`. -/
theorem innerConjLeftCoeffHom_smul [TopologicalSpace G] [SeparatelyContinuousMul G]
    (k g : G) (m : M) :
    innerConjCoeffHom M k⁻¹ (innerConjLeftContHom k g • m) = g • innerConjCoeffHom M k⁻¹ m := by
  simp only [innerConjCoeffHom_apply, innerConjLeftContHom_apply, smul_smul]
  congr 1; simp [mul_assoc]

/-- Continuity of `innerConjCoeffHom M k`. -/
theorem continuous_innerConjCoeffHom [TopologicalSpace G] [TopologicalSpace M]
    [ContinuousSMul G M] (k : G) : Continuous (innerConjCoeffHom M k) :=
  continuous_const_smul k

/-- Continuity of `centralSmulGModHom z hz`. -/
theorem continuous_centralSmulGModHom [TopologicalSpace G] [TopologicalSpace M]
    [ContinuousSMul G M] (z : G) (hz : ∀ g : G, z * g = g * z) :
    Continuous (centralSmulGModHom (M := M) z hz) :=
  continuous_const_smul z

/-- Continuity of `centralSubOneGModHom z hz`. -/
theorem continuous_centralSubOneGModHom [TopologicalSpace G] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M] (z : G) (hz : ∀ g : G, z * g = g * z) :
    Continuous (centralSubOneGModHom (M := M) z hz) :=
  (continuous_const_smul z).sub continuous_id

end CoeffActionMaps

section ContH1Theorems

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- **Explicit Right Inner-Conjugation Coboundary Formula on Continuous `1`-Cocycles**:
for any `c ∈ Z¹(G, M)` and `k, g ∈ G`, `k • c(k⁻¹ g k) - c(g) = g • c(k) - c(k)`. -/
theorem innerConj_cocycle_sub_eq_coboundary (c : Z1 G M) (k g : G) :
    k • (c : G → M) (k⁻¹ * g * k) - (c : G → M) g = g • (c : G → M) k - (c : G → M) k := by
  have hc := groupCohomology.smul_apply_inv_mul_mul_of_isCocycle₁ (mem_Z1_iff.mp c.2).2 k g
  rw [hc]; abel

/-- **Explicit Left Inner-Conjugation Coboundary Formula on Continuous `1`-Cocycles**:
for any `c ∈ Z¹(G, M)` and `k, g ∈ G`,
`k⁻¹ • c(k g k⁻¹) - c(g) = g • (-(k⁻¹ • c(k))) - (-(k⁻¹ • c(k)))`. -/
theorem innerConjLeft_cocycle_sub_eq_coboundary (c : Z1 G M) (k g : G) :
    k⁻¹ • (c : G → M) (k * g * k⁻¹) - (c : G → M) g =
      g • (-(k⁻¹ • (c : G → M) k)) - (-(k⁻¹ • (c : G → M) k)) := by
  have h1 := innerConj_cocycle_sub_eq_coboundary c k⁻¹ g
  rw [inv_inv] at h1
  have hinv : (c : G → M) k⁻¹ = -(k⁻¹ • (c : G → M) k) :=
    (NumberTheory.isOneCocycle_iff_isCocycle₁.mpr (mem_Z1_iff.mp c.2).2).map_inv k
  rwa [hinv] at h1

variable [ContinuousSMul G M]

/-- **Unconditional Right Inner-Conjugation Triviality on Continuous `H¹(G, M)`**:
the compatible pair `(g ↦ k⁻¹ * g * k, m ↦ k • m)` induces the identity on `H¹(G, M)` for every
topological group `G` and continuous `G`-module `M`. -/
theorem contCohomology_innerConj_eq_id [SeparatelyContinuousMul G] (k : G) :
    explicitMap1 G M G M (innerConjContHom k) (innerConjCoeffHom M k)
        (continuous_innerConjCoeffHom k) (innerConjCoeffHom_smul k) =
      AddMonoidHom.id (H1 G M) := by
  have h := explicitMap1_eq_of_conj G M G M (ContinuousMonoidHom.id G) (innerConjContHom k)
    (AddMonoidHom.id M) (innerConjCoeffHom M k) continuous_id (fun _ _ ↦ rfl) k
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact h.trans (explicitMap1_id G M (fun _ _ ↦ rfl))

/-- **Unconditional Left Inner-Conjugation Triviality on Continuous `H¹(G, M)`**:
the compatible pair `(g ↦ k * g * k⁻¹, m ↦ k⁻¹ • m)` induces the identity on `H¹(G, M)`. -/
theorem contCohomology_innerConjLeft_eq_id [SeparatelyContinuousMul G] (k : G) :
    explicitMap1 G M G M (innerConjLeftContHom k) (innerConjCoeffHom M k⁻¹)
        (continuous_innerConjCoeffHom k⁻¹) (innerConjLeftCoeffHom_smul k) =
      AddMonoidHom.id (H1 G M) := by
  have heq : explicitMap1 G M G M (innerConjLeftContHom k) (innerConjCoeffHom M k⁻¹)
      (continuous_innerConjCoeffHom k⁻¹) (innerConjLeftCoeffHom_smul k) =
      explicitMap1 G M G M (innerConjContHom k⁻¹) (innerConjCoeffHom M k⁻¹)
        (continuous_innerConjCoeffHom k⁻¹) (innerConjCoeffHom_smul k⁻¹) :=
    explicitMap1_congr_of_eq G M G M _ _ _ _ (innerConjLeftContHom_eq_inv k) rfl
  exact heq.trans (contCohomology_innerConj_eq_id k⁻¹)

/-- When `k : G` acts trivially on `M`, pure inner conjugation `g ↦ k⁻¹ * g * k` induces the
identity on `H¹(G, M)` without twisting coefficients. -/
theorem contCohomology_innerConj_eq_id_of_smul_trivial [SeparatelyContinuousMul G]
    (k : G) (htriv : ∀ m : M, k • m = m) :
    explicitMap1 G M G M (innerConjContHom k) (AddMonoidHom.id M) continuous_id
        (fun g m ↦ by
          change (k⁻¹ * g * k) • m = g • m
          rw [mul_smul, mul_smul, htriv m]
          calc k⁻¹ • (g • m) = k⁻¹ • (k • (g • m)) := by rw [htriv]
            _ = g • m := inv_smul_smul k _) =
      AddMonoidHom.id (H1 G M) := by
  have hfeq : AddMonoidHom.id M = innerConjCoeffHom M k :=
    AddMonoidHom.ext fun m ↦ (htriv m).symm
  exact (explicitMap1_congr_of_eq G M G M (innerConjContHom k) (innerConjContHom k)
    (AddMonoidHom.id M) (innerConjCoeffHom M k) (hf := continuous_id)
    (hq := continuous_innerConjCoeffHom k) (hψ := innerConjCoeffHom_smul k) rfl hfeq).trans
    (contCohomology_innerConj_eq_id k)

/-- **General Operator-Level Sah's Center Lemma on `ContCohomology.H1 G M`**:
for any central element `z ∈ Z(G)` (no scalar or `R`-module assumption), the coefficient action
`m ↦ z • m` induces the identity endomorphism of `H¹(G, M)`. -/
theorem contCohomology_sah_center_eq_id (z : G) (hz : ∀ g : G, z * g = g * z) :
    explicitCoeff1 G M (centralSmulGModHom z hz) (continuous_centralSmulGModHom z hz) =
      AddMonoidHom.id (H1 G M) := by
  have h := explicitMap1_eq_of_conj G M G M (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G)
    (AddMonoidHom.id M) (centralSmulGModHom (M := M) z hz).toAddMonoidHom continuous_id
    (fun _ _ ↦ rfl) z
    (fun g ↦ by change g = z⁻¹ * g * z; rw [mul_assoc, ← hz g, inv_mul_cancel_left])
    (fun _ ↦ rfl)
  rw [explicitCoeff1_eq_explicitMap1]
  exact (explicitMap1_congr_of_eq G M G M _ _ _ _ rfl rfl).trans
    (h.trans (explicitMap1_id G M (fun _ _ ↦ rfl)))

/-- **General Operator-Level Sah's Annihilation Lemma on `ContCohomology.H1 G M`**:
for any central element `z ∈ Z(G)`, the `G`-equivariant endomorphism `m ↦ z • m - m` induces the
zero map on `H¹(G, M)`. -/
theorem contCohomology_sah_sub_one_eq_zero (z : G) (hz : ∀ g : G, z * g = g * z) :
    explicitCoeff1 G M (centralSubOneGModHom z hz) (continuous_centralSubOneGModHom z hz) = 0 := by
  let negId : M →+[G] M :=
    { toFun := fun m ↦ -m
      map_zero' := neg_zero
      map_add' := fun a b ↦ neg_add a b
      map_smul' := fun g m ↦ by simp only [MonoidHom.id_apply, smul_neg] }
  have hneg : explicitCoeff1 G M negId continuous_neg = -AddMonoidHom.id (H1 G M) := by
    rw [explicitCoeff1_eq_neg G M (DistribMulActionHom.id G) negId continuous_id continuous_neg
      (fun _ ↦ rfl), explicitCoeff1_id]
  rw [explicitCoeff1_eq_add G M (centralSmulGModHom z hz) negId (centralSubOneGModHom z hz)
    (continuous_centralSmulGModHom z hz) continuous_neg (continuous_centralSubOneGModHom z hz)
    (fun m ↦ sub_eq_add_neg (z • m) m), contCohomology_sah_center_eq_id z hz, hneg,
    add_neg_cancel]

/-- **General Operator-Level Sah Vanishing Criterion on `ContCohomology.H1 G M`**:
if a central element `z ∈ Z(G)` has a continuous `G`-equivariant retraction `r : M →+[G] M`
satisfying `r (z • m - m) = m`, then `H¹(G, M)` is subsingleton. -/
theorem subsingleton_contH1_of_central_sub_one_retract (z : G) (hz : ∀ g : G, z * g = g * z)
    (r : M →+[G] M) (hr_cont : Continuous r) (hr : ∀ m : M, r (z • m - m) = m) :
    Subsingleton (H1 G M) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  let fcomp : M →+[G] M := r.comp (centralSubOneGModHom z hz)
  have hfcomp : Continuous fcomp := hr_cont.comp (continuous_centralSubOneGModHom z hz)
  have hid : explicitCoeff1 G M fcomp hfcomp = AddMonoidHom.id (H1 G M) := by
    rw [explicitCoeff1_eq_explicitMap1 G M fcomp hfcomp]
    exact (explicitMap1_congr_of_eq G M G M (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G)
      fcomp.toAddMonoidHom (AddMonoidHom.id M) (hq := continuous_id) (hψ := fun _ _ ↦ rfl)
      rfl (AddMonoidHom.ext fun m ↦ hr m)).trans (explicitMap1_id G M (fun _ _ ↦ rfl))
  have hcomp := explicitCoeff1_comp G M (centralSubOneGModHom z hz) r
    (continuous_centralSubOneGModHom z hz) hr_cont
  have hx := DFunLike.congr_fun (hid.symm.trans hcomp) x
  rw [AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
    contCohomology_sah_sub_one_eq_zero z hz, AddMonoidHom.zero_apply, map_zero] at hx
  exact hx

/-- **Left Inner-Conjugacy Homotopy Invariance for Compatible Pairs**:
conjugating `φ` on the left by `k : G` and twisting `f` by `k⁻¹ • ·` does not change
`explicitMap1`. -/
theorem contCohomology_explicitMap1_eq_of_innerConjLeft
    {H : Type uH} [Monoid H] [TopologicalSpace H]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N]
    (φ ψ : H →ₜ* G) (f q : M →+ N) (hf : Continuous f) (hq : Continuous q)
    (hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hψ : ∀ (h : H) (m : M), q (ψ h • m) = h • q m)
    (k : G) (hconj : ∀ h : H, ψ h = k * φ h * k⁻¹) (hqf : ∀ m : M, q m = f (k⁻¹ • m)) :
    explicitMap1 G M H N ψ q hq hψ = explicitMap1 G M H N φ f hf hφ := by
  have h := explicitMap1_eq_of_conj G M H N φ ψ f q hf hφ k⁻¹
    (fun h ↦ by rw [inv_inv, hconj h]) hqf
  exact (explicitMap1_congr_of_eq G M H N ψ ψ q q rfl rfl).trans h

/-- **Trivial-Action Inner-Conjugacy Homotopy Invariance for Compatible Pairs**:
when `k : G` acts trivially on `M`, replacing `φ` by `h ↦ k⁻¹ * φ h * k` leaves `explicitMap1`
unchanged with the same coefficient map `f`. -/
theorem contCohomology_explicitMap1_eq_of_innerConj_trivial
    {H : Type uH} [Monoid H] [TopologicalSpace H]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N]
    (φ ψ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hψ : ∀ (h : H) (m : M), f (ψ h • m) = h • f m)
    (k : G) (hconj : ∀ h : H, ψ h = k⁻¹ * φ h * k) (htriv : ∀ m : M, k • m = m) :
    explicitMap1 G M H N ψ f hf hψ = explicitMap1 G M H N φ f hf hφ := by
  have h := explicitMap1_eq_of_conj G M H N φ ψ f f hf hφ k hconj
    (fun m ↦ congrArg f (htriv m).symm)
  exact (explicitMap1_congr_of_eq G M H N ψ ψ f f rfl rfl).trans h

end ContH1Theorems

end ContinuousInnerConjugation

/-! ### Section 2: Algebraic `FirstCohomology` Inner Conjugation & Polarized Tangent Rigidity -/

section AlgebraicFirstCohomology

variable (R : Type uR) [Ring R]
  {G : Type uG} [Group G] {H : Type uH} [Group H]
  {M : Type uM} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  {N : Type uN} [AddCommGroup N] [Module R N] [DistribMulAction H N] [SMulCommClass H R N]

/-- Compatible-pair `R`-linear pullback of algebraic `1`-cocycles
`Z¹(G, M) →ₗ[R] Z¹(H, N)` sending `z` to `h ↦ f (z (φ h))`. -/
@[expose] def cocyclePullbackLinearMap (φ : H →* G) (f : M →ₗ[R] N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    NumberTheory.oneCocycleSubmodule R G M →ₗ[R] NumberTheory.oneCocycleSubmodule R H N where
  toFun z := ⟨fun h ↦ f (z.1 (φ h)), fun h₁ h₂ ↦ by
    dsimp only; rw [map_mul, z.2 (φ h₁) (φ h₂), map_add, hequiv]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add f _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ map_smul f _ _

/-- Pointwise evaluation of `cocyclePullbackLinearMap`. -/
@[simp] theorem cocyclePullbackLinearMap_apply (φ : H →* G) (f : M →ₗ[R] N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (z : NumberTheory.oneCocycleSubmodule R G M) (h : H) :
    (cocyclePullbackLinearMap R φ f hequiv z).1 h = f (z.1 (φ h)) := rfl

/-- Compatible-pair `R`-linear pullback on algebraic first cohomology
`H¹(G, M) →ₗ[R] H¹(H, N)`. -/
@[expose] noncomputable def firstCohomologyMapLinear (φ : H →* G) (f : M →ₗ[R] N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    NumberTheory.FirstCohomology G M →ₗ[R] NumberTheory.FirstCohomology H N :=
  (Submodule.liftQ _ ((NumberTheory.firstCohomologyLinearMk R H N).comp
      (cocyclePullbackLinearMap R φ f hequiv)) fun z hz ↦ by
      rw [NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
        NumberTheory.mem_oneCoboundarySubmodule_iff] at hz
      obtain ⟨m, hm⟩ := hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
        NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
        NumberTheory.mem_oneCoboundarySubmodule_iff]
      refine ⟨f m, funext fun h ↦ ?_⟩
      have hmh : φ h • m - m = z.1 (φ h) := congrFun hm (φ h)
      rw [NumberTheory.principalOneCoboundary_apply, Submodule.coe_subtype,
        cocyclePullbackLinearMap_apply, ← hmh, map_sub, hequiv]).comp
    ((NumberTheory.firstCohomologyLinearMk R G M).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective).symm.toLinearMap

/-- Evaluation of `firstCohomologyMapLinear` on a cocycle class `[z]`. -/
theorem firstCohomologyMapLinear_apply_mk (φ : H →* G) (f : M →ₗ[R] N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (z : NumberTheory.oneCocycleSubmodule R G M) :
    firstCohomologyMapLinear R φ f hequiv (NumberTheory.firstCohomologyLinearMk R G M z) =
      NumberTheory.firstCohomologyLinearMk R H N (cocyclePullbackLinearMap R φ f hequiv z) := by
  let e := (NumberTheory.firstCohomologyLinearMk R G M).quotKerEquivOfSurjective
    NumberTheory.firstCohomologyLinearMk_surjective
  have hsymm : e.symm (NumberTheory.firstCohomologyLinearMk R G M z) =
      (LinearMap.ker (NumberTheory.firstCohomologyLinearMk R G M)).mkQ z :=
    e.symm_apply_eq.mpr rfl
  unfold firstCohomologyMapLinear
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, Submodule.mkQ_apply,
    Submodule.liftQ_apply, LinearMap.comp_apply]

/-- Algebraic `1`-cocycle right inner-conjugation coboundary identity:
`k • z (k⁻¹ * g * k) - z g = g • z k - z k`. -/
theorem isOneCocycle_innerConj_sub_eq_coboundary {c : G → M}
    (hc : NumberTheory.IsOneCocycle G M c) (k g : G) :
    k • c (k⁻¹ * g * k) - c g = g • c k - c k := by
  have h1 : c (g * k) = c g + g • c k := hc g k
  have h2 : c (k * (k⁻¹ * g * k)) = c k + k • c (k⁻¹ * g * k) := hc k (k⁻¹ * g * k)
  have hmul : k * (k⁻¹ * g * k) = g * k := by simp [mul_assoc]
  rw [hmul, h1] at h2
  have h3 := congrArg (fun x ↦ x - c g - c k) h2.symm
  calc k • c (k⁻¹ * g * k) - c g
      = c k + k • c (k⁻¹ * g * k) - c g - c k := by abel
    _ = c g + g • c k - c g - c k := h3
    _ = g • c k - c k := by abel

/-- **Compatible-Pair Inner-Conjugacy Homotopy Invariance on Algebraic `FirstCohomology`**:
if `(ψ, q)` is obtained from `(φ, f)` by conjugating `φ` by `k : G` and precomposing `f` with
`k • ·`, they induce the same `R`-linear map `H¹(G, M) →ₗ[R] H¹(H, N)`. -/
theorem firstCohomologyMapLinear_eq_of_innerConj (φ ψ : H →* G) (f q : M →ₗ[R] N)
    (hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hψ : ∀ (h : H) (m : M), q (ψ h • m) = h • q m)
    (k : G) (hconj : ∀ h : H, ψ h = k⁻¹ * φ h * k) (hqf : ∀ m : M, q m = f (k • m)) :
    firstCohomologyMapLinear R ψ q hψ = firstCohomologyMapLinear R φ f hφ := by
  ext ξ
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M) ξ
  rw [firstCohomologyMapLinear_apply_mk, firstCohomologyMapLinear_apply_mk,
    NumberTheory.firstCohomologyLinearMk_apply, NumberTheory.firstCohomologyLinearMk_apply,
    NumberTheory.firstCohomologyMk_eq_iff, NumberTheory.mem_oneCoboundaryAddSubgroup_iff]
  refine ⟨f (z.1 k), funext fun h ↦ ?_⟩
  rw [NumberTheory.principalOneCoboundary_apply, Pi.sub_apply, cocyclePullbackLinearMap_apply,
    cocyclePullbackLinearMap_apply, hqf, hconj, ← map_sub,
    isOneCocycle_innerConj_sub_eq_coboundary z.2 k (φ h), map_sub, hφ]

/-- `R`-linear automorphism `m ↦ k • m` on `M` for `k : G`. -/
@[expose] def groupSmulLinearMap (k : G) : M →ₗ[R] M where
  toFun m := k • m
  map_add' m₁ m₂ := smul_add k m₁ m₂
  map_smul' r m := by rw [RingHom.id_apply, smul_comm]

/-- Evaluation formula for `groupSmulLinearMap`. -/
@[simp] theorem groupSmulLinearMap_apply (k : G) (m : M) :
    groupSmulLinearMap R k m = k • m := rfl

/-- **Unconditional Inner-Conjugation Triviality on Algebraic `FirstCohomology G M`**:
inner conjugation `(g ↦ k⁻¹ * g * k, m ↦ k • m)` induces `LinearMap.id` on `H¹(G, M)`. -/
theorem firstCohomology_innerConj_eq_id (k : G) :
    firstCohomologyMapLinear R (MulAut.conj k⁻¹).toMonoidHom (groupSmulLinearMap R (M := M) k)
        (fun g m ↦ by
          simp only [groupSmulLinearMap_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            inv_inv, smul_smul]
          congr 1; simp [mul_assoc]) =
      (LinearMap.id : NumberTheory.FirstCohomology G M →ₗ[R] NumberTheory.FirstCohomology G M) := by
  have hid := firstCohomologyMapLinear_eq_of_innerConj R (MonoidHom.id G)
    (MulAut.conj k⁻¹).toMonoidHom (LinearMap.id (R := R) (M := M))
    (groupSmulLinearMap R (M := M) k) (fun _ _ ↦ rfl)
    (fun g m ↦ by
      simp only [groupSmulLinearMap_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_inv, smul_smul]
      congr 1; simp [mul_assoc])
    k (fun g ↦ by simp) (fun _ ↦ rfl)
  rw [hid]
  ext ξ
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M) ξ
  rw [firstCohomologyMapLinear_apply_mk]; rfl

/-- **Operator-Level Sah Center Lemma on Algebraic `FirstCohomology G M`**:
a central element `z ∈ Z(G)` acts via `groupSmulLinearMap R z` as `LinearMap.id` on `H¹(G, M)`. -/
theorem firstCohomology_sah_center_eq_id (z : G) (hz : ∀ g : G, z * g = g * z) :
    firstCohomologyMapLinear R (MonoidHom.id G) (groupSmulLinearMap R (M := M) z)
        (fun g m ↦ by
          simp only [groupSmulLinearMap_apply, MonoidHom.id_apply, smul_smul, hz g]) =
      (LinearMap.id : NumberTheory.FirstCohomology G M →ₗ[R] NumberTheory.FirstCohomology G M) := by
  have h := firstCohomologyMapLinear_eq_of_innerConj R (MonoidHom.id G) (MonoidHom.id G)
    (LinearMap.id (R := R) (M := M)) (groupSmulLinearMap R (M := M) z) (fun _ _ ↦ rfl)
    (fun g m ↦ by simp only [groupSmulLinearMap_apply, MonoidHom.id_apply, smul_smul, hz g])
    z (fun g ↦ by change g = z⁻¹ * g * z; rw [mul_assoc, ← hz g, inv_mul_cancel_left])
    (fun _ ↦ rfl)
  rw [h]
  ext ξ
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M) ξ
  rw [firstCohomologyMapLinear_apply_mk]; rfl

/-- **Operator-Level Sah Annihilation Lemma on Algebraic `FirstCohomology G M`**:
for any central `z ∈ Z(G)`, the `R`-linear `G`-equivariant map `m ↦ z • m - m` induces `0` on
`H¹(G, M)`. -/
theorem firstCohomology_sah_sub_one_eq_zero (z : G) (hz : ∀ g : G, z * g = g * z) :
    firstCohomologyMapLinear R (MonoidHom.id G)
        (groupSmulLinearMap R (M := M) z - LinearMap.id)
        (fun g m ↦ by
          simp only [LinearMap.sub_apply, groupSmulLinearMap_apply, LinearMap.id_apply,
            MonoidHom.id_apply, smul_sub, smul_smul, hz g]) =
      (0 : NumberTheory.FirstCohomology G M →ₗ[R] NumberTheory.FirstCohomology G M) := by
  ext ξ
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M) ξ
  rw [firstCohomologyMapLinear_apply_mk, LinearMap.zero_apply,
    NumberTheory.firstCohomologyLinearMk_apply, NumberTheory.firstCohomologyMk_eq_zero_iff,
    NumberTheory.mem_oneCoboundaryAddSubgroup_iff]
  refine ⟨c.1 z, funext fun g ↦ ?_⟩
  rw [NumberTheory.principalOneCoboundary_apply, cocyclePullbackLinearMap_apply]
  have h1 := isOneCocycle_innerConj_sub_eq_coboundary c.2 z g
  have hconj : z⁻¹ * g * z = g := by rw [mul_assoc, ← hz g, inv_mul_cancel_left]
  rw [hconj] at h1
  exact h1.symm

/-- **Operator-Level Sah Vanishing Criterion on Algebraic `FirstCohomology G M`**:
if `z ∈ Z(G)` admits an `R`-linear `G`-equivariant retraction `r : M →ₗ[R] M` with
`r (z • m - m) = m`, then `H¹(G, M)` is subsingleton. -/
theorem subsingleton_firstCohomology_of_central_sub_one_retract (z : G)
    (hz : ∀ g : G, z * g = g * z) (r : M →ₗ[R] M)
    (hr_equiv : ∀ (g : G) (m : M), r (g • m) = g • r m) (hr : ∀ m : M, r (z • m - m) = m) :
    Subsingleton (NumberTheory.FirstCohomology G M) := by
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M) ξ
  let fsub : M →ₗ[R] M := groupSmulLinearMap R (M := M) z - LinearMap.id
  have hsub_eq : ∀ (g : G) (m : M), fsub ((MonoidHom.id G) g • m) = g • fsub m := fun g m ↦ by
    simp only [fsub, LinearMap.sub_apply, groupSmulLinearMap_apply, LinearMap.id_apply,
      MonoidHom.id_apply, smul_sub, smul_smul, hz g]
  have hzero : firstCohomologyMapLinear R (MonoidHom.id G) fsub hsub_eq
      (NumberTheory.firstCohomologyLinearMk R G M c) = 0 := by
    rw [firstCohomology_sah_sub_one_eq_zero R z hz, LinearMap.zero_apply]
  have hpush := congrArg (firstCohomologyMapLinear R (MonoidHom.id G) r hr_equiv) hzero
  rw [map_zero, firstCohomologyMapLinear_apply_mk, firstCohomologyMapLinear_apply_mk] at hpush
  have hc_eq : cocyclePullbackLinearMap R (MonoidHom.id G) r hr_equiv
      (cocyclePullbackLinearMap R (MonoidHom.id G) fsub hsub_eq c) = c :=
    Subtype.ext <| funext fun g ↦ hr (c.1 g)
  rwa [hc_eq] at hpush

end AlgebraicFirstCohomology

section PolarizedTangentRigidity

variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {Γ : Type uG} [Group Γ] {n : Type*} [DecidableEq n] [Fintype n]

/-- Inner-conjugation endomorphism on polarized adjoint `1`-cocycles
`z ↦ (γ ↦ γ₀ • z (γ₀⁻¹ * γ * γ₀))` for `r₀ : Γ →* CHTGroup n R`. -/
@[expose] def polarizedInnerConjCocycle {R : Type*} [CommRing R]
    (r₀ : Γ →* CHTGroup n R) (γ₀ : Γ) :
    NumberTheory.oneCocycleSubmodule R Γ (PolarizedAdjointModule r₀) →ₗ[R]
      NumberTheory.oneCocycleSubmodule R Γ (PolarizedAdjointModule r₀) :=
  cocyclePullbackLinearMap R (MulAut.conj γ₀⁻¹).toMonoidHom
    (groupSmulLinearMap R (M := PolarizedAdjointModule r₀) γ₀)
    (fun γ x ↦ by
      simp only [groupSmulLinearMap_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_inv, smul_smul]
      congr 1; simp [mul_assoc])

/-- Pointwise evaluation of `polarizedInnerConjCocycle`. -/
@[simp] theorem polarizedInnerConjCocycle_apply {R : Type*} [CommRing R]
    (r₀ : Γ →* CHTGroup n R) (γ₀ : Γ)
    (z : NumberTheory.oneCocycleSubmodule R Γ (PolarizedAdjointModule r₀)) (γ : Γ) :
    (polarizedInnerConjCocycle r₀ γ₀ z).1 γ = γ₀ • z.1 (γ₀⁻¹ * γ * γ₀) := by
  rw [polarizedInnerConjCocycle, cocyclePullbackLinearMap_apply]
  simp

/-- The difference between an inner-conjugated polarized adjoint `1`-cocycle and the original
cocycle is the principal coboundary of `z γ₀`. -/
theorem polarizedInnerConjCocycle_sub_mem_coboundary {R : Type*} [CommRing R]
    (r₀ : Γ →* CHTGroup n R) (γ₀ : Γ)
    (z : NumberTheory.oneCocycleSubmodule R Γ (PolarizedAdjointModule r₀)) :
    ((polarizedInnerConjCocycle r₀ γ₀ z - z :
        NumberTheory.oneCocycleSubmodule R Γ (PolarizedAdjointModule r₀)) :
        Γ → PolarizedAdjointModule r₀) ∈
      NumberTheory.oneCoboundarySubmodule R Γ (PolarizedAdjointModule r₀) := by
  rw [NumberTheory.mem_oneCoboundarySubmodule_iff]
  refine ⟨z.1 γ₀, funext fun γ ↦ ?_⟩
  change γ • z.1 γ₀ - z.1 γ₀ = (polarizedInnerConjCocycle r₀ γ₀ z).1 γ - z.1 γ
  rw [polarizedInnerConjCocycle_apply]
  exact (isOneCocycle_innerConj_sub_eq_coboundary z.2 γ₀ γ).symm

/-- **Strict Equivalence of Inner-Conjugated Polarized Infinitesimal Liftings**:
for any polarized representation `r₀ : Γ →* CHTGroup n k`, multiplier `χ`, `γ₀ : Γ`, and cocycle
`z ∈ Z¹(Γ, ad(r₀))`, the dual-number polarized framed liftings attached to `z` and to
`polarizedInnerConjCocycle r₀ γ₀ z` are polarized strictly equivalent. -/
theorem arePolarizedStrictlyEquivalent_innerConj_framedTangent
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    (γ₀ : Γ) (z : NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) :
    ArePolarizedStrictlyEquivalent
      (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ z).val
      (polarizedFramedTangentEquiv (Λ := Λ) r₀ χ (polarizedInnerConjCocycle r₀ γ₀ z)).val :=
  (arePolarizedStrictlyEquivalent_framedTangent_iff (Λ := Λ) r₀ χ z
    (polarizedInnerConjCocycle r₀ γ₀ z)).mpr
    (polarizedInnerConjCocycle_sub_mem_coboundary r₀ γ₀ z)

/-- **Inner-Conjugation Triviality on Polarized Deformation Tangent Spaces**:
transporting inner conjugation by `γ₀ : Γ` across `polarizedDeformationTangentEquiv` yields the
identity linear map on `TangentSpace (polarizedDeformationFunctor r₀ χ)`. -/
theorem polarizedDeformationTangent_innerConj_eq_id
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    (γ₀ : Γ) (v : TangentSpace (polarizedDeformationFunctor (Λ := Λ) r₀ χ)) :
    polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ
        (firstCohomologyMapLinear k (MulAut.conj γ₀⁻¹).toMonoidHom
          (groupSmulLinearMap k (M := PolarizedAdjointModule r₀) γ₀)
          (fun γ x ↦ by
            simp only [groupSmulLinearMap_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
              inv_inv, smul_smul]
            congr 1; simp [mul_assoc])
          ((polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ).symm v)) = v := by
  rw [firstCohomology_innerConj_eq_id k γ₀, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

/-- **Polarized Sah Vanishing for `TangentSpace (polarizedDeformationFunctor r₀ χ)`**:
if a central element `γ₀ ∈ Z(Γ)` acts on `PolarizedAdjointModule r₀` so that `γ₀ • · - id` admits
a `Γ`-equivariant `k`-linear retraction, then `H¹(Γ, ad(r₀))` and the tangent space
`t_{Def^{pol}_{r₀, χ}}` are both subsingleton. -/
theorem subsingleton_polarizedDeformationTangent_of_central_sub_one_retract
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    (γ₀ : Γ) (hγ₀ : ∀ γ : Γ, γ₀ * γ = γ * γ₀)
    (r : PolarizedAdjointModule r₀ →ₗ[k] PolarizedAdjointModule r₀)
    (hr_equiv : ∀ (γ : Γ) (x : PolarizedAdjointModule r₀), r (γ • x) = γ • r x)
    (hr : ∀ x : PolarizedAdjointModule r₀, r (γ₀ • x - x) = x) :
    Subsingleton (NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀)) ∧
      Subsingleton (TangentSpace (polarizedDeformationFunctor (Λ := Λ) r₀ χ)) := by
  have hH1 : Subsingleton (NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀)) :=
    subsingleton_firstCohomology_of_central_sub_one_retract k γ₀ hγ₀ r hr_equiv hr
  exact ⟨hH1, (polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ).symm.injective.subsingleton⟩

end PolarizedTangentRigidity

/-! ### Section 3: Projective and Polarized Centralizer Rigidity -/

section ProjectiveCentralizerRigidity

variable {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
  {n : Type*} [DecidableEq n] [Fintype n]

/-- Scalar character twist `g ↦ scalar n (χ g) * ρ₀ g` of a representation `ρ₀ : G →* GL n R`. -/
@[expose] def twistScalarGL (ρ₀ : G →* GeneralLinearGroup n R) (χ : G →* Rˣ) :
    G →* GeneralLinearGroup n R where
  toFun g := GeneralLinearGroup.scalar n (χ g) * ρ₀ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, map_mul]
    calc GeneralLinearGroup.scalar n (χ g) * GeneralLinearGroup.scalar n (χ h) * (ρ₀ g * ρ₀ h)
        = GeneralLinearGroup.scalar n (χ g) *
            (GeneralLinearGroup.scalar n (χ h) * ρ₀ g) * ρ₀ h := by simp [mul_assoc]
      _ = GeneralLinearGroup.scalar n (χ g) *
            (ρ₀ g * GeneralLinearGroup.scalar n (χ h)) * ρ₀ h := by
            rw [GeneralLinearGroup.scalar_commute (χ h) (ρ₀ g)]
      _ = (GeneralLinearGroup.scalar n (χ g) * ρ₀ g) *
            (GeneralLinearGroup.scalar n (χ h) * ρ₀ h) := by simp [mul_assoc]

/-- Evaluation formula for `twistScalarGL`. -/
@[simp] theorem twistScalarGL_apply (ρ₀ : G →* GeneralLinearGroup n R) (χ : G →* Rˣ) (g : G) :
    twistScalarGL ρ₀ χ g = GeneralLinearGroup.scalar n (χ g) * ρ₀ g := rfl

/-- Change-of-basis conjugation `g ↦ P * ρ₀ g * P⁻¹` of a representation `ρ₀ : G →* GL n R`. -/
@[expose] def conjGL (P : GeneralLinearGroup n R) (ρ₀ : G →* GeneralLinearGroup n R) :
    G →* GeneralLinearGroup n R :=
  (MulAut.conj P).toMonoidHom.comp ρ₀

/-- Evaluation formula for `conjGL`. -/
@[simp] theorem conjGL_apply (P : GeneralLinearGroup n R) (ρ₀ : G →* GeneralLinearGroup n R)
    (g : G) : conjGL P ρ₀ g = P * ρ₀ g * P⁻¹ := rfl

/-- **Projective Invariance of `HasScalarCentralizer` Under Scalar Twists**:
twisting `ρ₀` by any unit-valued character `χ : G →* Rˣ` preserves `HasScalarCentralizer`. -/
theorem hasScalarCentralizer_twistScalarGL_iff (ρ₀ : G →* GeneralLinearGroup n R)
    (χ : G →* Rˣ) :
    HasScalarCentralizer (twistScalarGL ρ₀ χ) ↔ HasScalarCentralizer ρ₀ := by
  have hcomm_iff : ∀ (X : Matrix n n R) (g : G),
      (twistScalarGL ρ₀ χ g : Matrix n n R) * X = X * (twistScalarGL ρ₀ χ g : Matrix n n R) ↔
        (ρ₀ g : Matrix n n R) * X = X * (ρ₀ g : Matrix n n R) := fun X g ↦ by
    simp only [twistScalarGL_apply, Units.val_mul, GeneralLinearGroup.coe_scalar]
    constructor
    · intro h
      have h' := congrArg (Matrix.scalar n (((χ g)⁻¹ : Rˣ) : R) * ·) h
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, Units.inv_mul, map_one,
        Matrix.one_mul, ← Matrix.mul_assoc,
        Matrix.scalar_comm (((χ g)⁻¹ : Rˣ) : R) (Commute.all _) X, Matrix.mul_assoc X,
        ← Matrix.mul_assoc (Matrix.scalar n (((χ g)⁻¹ : Rˣ) : R)), ← map_mul, Units.inv_mul,
        map_one, Matrix.one_mul] at h'
      exact h'
    · intro h
      rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc,
        Matrix.scalar_comm (χ g : R) (Commute.all _) X, Matrix.mul_assoc]
  rw [hasScalarCentralizer_iff, hasScalarCentralizer_iff]
  exact forall_congr' fun X ↦ imp_congr (forall_congr' fun g ↦ hcomm_iff X g) Iff.rfl

/-- **Conjugation Invariance of `HasScalarCentralizer`**:
conjugating `ρ₀` by any `P : GL n R` preserves `HasScalarCentralizer`. -/
theorem hasScalarCentralizer_conjGL_iff (P : GeneralLinearGroup n R)
    (ρ₀ : G →* GeneralLinearGroup n R) :
    HasScalarCentralizer (conjGL P ρ₀) ↔ HasScalarCentralizer ρ₀ := by
  rw [hasScalarCentralizer_iff, hasScalarCentralizer_iff]
  constructor
  · intro h X hX
    have hPX : ∀ g : G, (conjGL P ρ₀ g : Matrix n n R) * (P.val * X * P⁻¹.val) =
        (P.val * X * P⁻¹.val) * (conjGL P ρ₀ g : Matrix n n R) := fun g ↦ by
      simp only [conjGL_apply, Units.val_mul]
      calc P.val * (ρ₀ g).val * P⁻¹.val * (P.val * X * P⁻¹.val)
          = P.val * ((ρ₀ g).val * (P⁻¹.val * P.val) * X) * P⁻¹.val := by simp [Matrix.mul_assoc]
        _ = P.val * ((ρ₀ g).val * X) * P⁻¹.val := by rw [Units.inv_mul, Matrix.mul_one]
        _ = P.val * (X * (ρ₀ g).val) * P⁻¹.val := by rw [hX g]
        _ = P.val * (X * (P⁻¹.val * P.val) * (ρ₀ g).val) * P⁻¹.val := by
              rw [Units.inv_mul, Matrix.mul_one]
        _ = P.val * X * P⁻¹.val * (P.val * (ρ₀ g).val * P⁻¹.val) := by simp [Matrix.mul_assoc]
    obtain ⟨c, hc⟩ := h (P.val * X * P⁻¹.val) hPX
    refine ⟨c, ?_⟩
    calc X = (P⁻¹.val * P.val) * X * (P⁻¹.val * P.val) := by
          rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
      _ = P⁻¹.val * (P.val * X * P⁻¹.val) * P.val := by simp only [Matrix.mul_assoc]
      _ = P⁻¹.val * Matrix.scalar n c * P.val := by rw [hc]
      _ = Matrix.scalar n c := by
          rw [← Matrix.scalar_comm c (Commute.all _) P⁻¹.val, Matrix.mul_assoc, Units.inv_mul,
            Matrix.mul_one]
  · intro h X hX
    have hPX : ∀ g : G, (ρ₀ g : Matrix n n R) * (P⁻¹.val * X * P.val) =
        (P⁻¹.val * X * P.val) * (ρ₀ g : Matrix n n R) := fun g ↦ by
      have hg := congrArg (fun M ↦ P⁻¹.val * M * P.val) (hX g)
      simp only [conjGL_apply, Units.val_mul] at hg
      calc (ρ₀ g).val * (P⁻¹.val * X * P.val)
          = (P⁻¹.val * P.val) * (ρ₀ g).val * (P⁻¹.val * P.val) * (P⁻¹.val * X * P.val) := by
              rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
        _ = P⁻¹.val * (P.val * (ρ₀ g).val * P⁻¹.val * X) * P.val := by simp [Matrix.mul_assoc]
        _ = P⁻¹.val * (X * (P.val * (ρ₀ g).val * P⁻¹.val)) * P.val := by rw [hg]
        _ = P⁻¹.val * X * P.val * (ρ₀ g).val * (P⁻¹.val * P.val) := by simp [Matrix.mul_assoc]
        _ = P⁻¹.val * X * P.val * (ρ₀ g).val := by rw [Units.inv_mul, Matrix.mul_one]
    obtain ⟨c, hc⟩ := h (P⁻¹.val * X * P.val) hPX
    refine ⟨c, ?_⟩
    calc X = (P.val * P⁻¹.val) * X * (P.val * P⁻¹.val) := by
          rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = P.val * (P⁻¹.val * X * P.val) * P⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = P.val * Matrix.scalar n c * P⁻¹.val := by rw [hc]
      _ = Matrix.scalar n c := by
          rw [← Matrix.scalar_comm c (Commute.all _) P.val, Matrix.mul_assoc, Units.mul_inv,
            Matrix.mul_one]

/-- **Inner-Automorphism Invariance of `HasScalarCentralizer`**:
precomposing `ρ₀` with any inner automorphism `MulAut.conj k` of a group `Γ` preserves
`HasScalarCentralizer`. -/
theorem hasScalarCentralizer_comp_innerConj_iff {Γ : Type uG} [Group Γ]
    (ρ₀ : Γ →* GeneralLinearGroup n R) (k : Γ) :
    HasScalarCentralizer (ρ₀.comp (MulAut.conj k).toMonoidHom) ↔ HasScalarCentralizer ρ₀ :=
  ⟨fun h ↦ by
      have heq : ρ₀ = (ρ₀.comp (MulAut.conj k).toMonoidHom).comp (MulAut.conj k⁻¹).toMonoidHom :=
        MonoidHom.ext fun g ↦ by simp [MulAut.conj_apply, mul_assoc]
      rw [heq]
      exact h.of_surjective (MulAut.conj k⁻¹).surjective,
    fun h ↦ h.of_surjective (MulAut.conj k).surjective⟩

/-- **Projective Intertwiner Uniqueness (`HasScalarCentralizer`)**:
if `HasScalarCentralizer ρ₀` holds and `P, Q : GL n R` both intertwine `ρ₀` with `ρ₁` up to the
same character twist `χ`, then `Q⁻¹ * P` is a central scalar unit `GeneralLinearGroup.scalar n u`
(unique when `n` is nonempty). -/
theorem projective_intertwiner_eq_scalar_of_hasScalarCentralizer [Nonempty n]
    {ρ₀ ρ₁ : G →* GeneralLinearGroup n R} (hρ₀ : HasScalarCentralizer ρ₀) (χ : G →* Rˣ)
    {P Q : GeneralLinearGroup n R}
    (hP : ∀ g : G, P * ρ₀ g * P⁻¹ = twistScalarGL ρ₁ χ g)
    (hQ : ∀ g : G, Q * ρ₀ g * Q⁻¹ = twistScalarGL ρ₁ χ g) :
    ∃! u : Rˣ, Q⁻¹ * P = GeneralLinearGroup.scalar n u := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let D : GeneralLinearGroup n R := Q⁻¹ * P
  have hcomm : ∀ g : G, (ρ₀ g : Matrix n n R) * D.val = D.val * (ρ₀ g : Matrix n n R) :=
    fun g ↦ by
      have h1 : D * ρ₀ g = ρ₀ g * D := by
        have h2 := congrArg (fun M ↦ Q⁻¹ * M * P) ((hP g).trans (hQ g).symm)
        simpa [D, mul_assoc] using h2
      simpa [Units.val_mul] using congrArg Units.val h1.symm
  have hcomm_inv : ∀ g : G,
      (ρ₀ g : Matrix n n R) * D⁻¹.val = D⁻¹.val * (ρ₀ g : Matrix n n R) := fun g ↦ by
    have h1 : D⁻¹ * ρ₀ g = ρ₀ g * D⁻¹ := by
      have h2 := congrArg (fun M ↦ P⁻¹ * M * Q) ((hQ g).trans (hP g).symm)
      simpa [D, mul_assoc] using h2
    simpa [Units.val_mul] using congrArg Units.val h1.symm
  obtain ⟨a, ha⟩ := hasScalarCentralizer_iff.mp hρ₀ D.val hcomm
  obtain ⟨b, hb⟩ := hasScalarCentralizer_iff.mp hρ₀ D⁻¹.val hcomm_inv
  have hab : a * b = 1 := by
    have hmul : D.val * D⁻¹.val = 1 := Units.mul_inv D
    rw [ha, hb, ← map_mul] at hmul
    simpa using congrFun (congrFun hmul i₀) i₀
  let u : Rˣ := ⟨a, b, hab, mul_comm a b ▸ hab⟩
  have hDu : D = GeneralLinearGroup.scalar n u := Units.ext ha
  refine ⟨u, hDu, fun v hv ↦ Units.ext ?_⟩
  have hii := congrArg (fun M : GeneralLinearGroup n R ↦ (M : Matrix n n R) i₀ i₀) hv
  have hu := congrArg (fun M : GeneralLinearGroup n R ↦ (M : Matrix n n R) i₀ i₀) hDu
  simpa [u, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using hii.symm.trans hu

/-- **Artinian Congruence-Kernel Projective Intertwiner Rigidity**:
over any `A : ArtinLocalAlg Λ k`, if `HasScalarCentralizer ρ₀` holds and `u₁, u₂` in
`kerAugmentationGL n A` act identically on a framed lift `ρ : FramedLift ρ₀ A`, then
`u₂⁻¹ * u₁ = scalarOneAddMaximal A m hm` for a unique `m ∈ 𝔪_A` (when `n` is nonempty). -/
theorem kerAugmentationGL_intertwiner_eq_scalar_of_hasScalarCentralizer
    {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k] [Nonempty n]
    {ρ₀ : G →* GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀)
    {A : ArtinLocalAlg Λ k} {ρ : FramedLift ρ₀ A} {u₁ u₂ : kerAugmentationGL n A}
    (hu : u₁ • ρ = u₂ • ρ) :
    ∃! m : maximalIdeal A.obj.left, u₂⁻¹ * u₁ = scalarOneAddMaximal A m.1 m.2 := by
  have hfix : (u₂⁻¹ * u₁) • ρ = ρ := by rw [mul_smul, hu, inv_smul_smul]
  obtain ⟨m, hm, hmu⟩ := (smul_framedLift_eq_self_iff hρ₀).mp hfix
  refine ⟨⟨m, hm⟩, hmu, fun m' hm' ↦ Subtype.ext ?_⟩
  exact (scalarOneAddMaximal_eq_iff A m'.2 hm).mp (hm'.symm.trans hmu)

end ProjectiveCentralizerRigidity

section PolarizedCentralizerRigidity

variable {R : Type*} [CommRing R] {Γ : Type uG} [Group Γ]
  {n : Type*} [DecidableEq n] [Fintype n]

/-- Conjugation `γ ↦ C * r₀ γ * C⁻¹` of a polarized representation `r₀ : Γ →* CHTGroup n R`
by an element `C : CHTGroup n R`. -/
@[expose] def conjCHT (C : CHTGroup n R) (r₀ : Γ →* CHTGroup n R) : Γ →* CHTGroup n R :=
  (MulAut.conj C).toMonoidHom.comp r₀

/-- Evaluation formula for `conjCHT`. -/
@[simp] theorem conjCHT_apply (C : CHTGroup n R) (r₀ : Γ →* CHTGroup n R) (γ : Γ) :
    conjCHT C r₀ γ = C * r₀ γ * C⁻¹ := rfl

/-- `CHTGroup.parityHom` is invariant under conjugation in `CHTGroup n R`. -/
theorem conjCHT_parity (C : CHTGroup n R) (r₀ : Γ →* CHTGroup n R) (γ : Γ) :
    (conjCHT C r₀ γ).parity = (r₀ γ).parity := by
  simp only [conjCHT_apply, CHTGroup.mul_parity, CHTGroup.inv_parity]
  cases C.parity <;> cases (r₀ γ).parity <;> rfl

/-- `CHTGroup.multiplier` is invariant under conjugation in `CHTGroup n R`. -/
theorem conjCHT_multiplier (C : CHTGroup n R) (r₀ : Γ →* CHTGroup n R) (γ : Γ) :
    CHTGroup.multiplier (conjCHT C r₀ γ) = CHTGroup.multiplier (r₀ γ) := by
  rw [conjCHT_apply, map_mul, map_mul, map_inv, mul_comm (CHTGroup.multiplier C),
    mul_assoc, mul_inv_cancel, mul_one]

/-- `evenSubgroup` is invariant under `CHTGroup` conjugation. -/
@[simp] theorem evenSubgroup_conjCHT (C : CHTGroup n R) (r₀ : Γ →* CHTGroup n R) :
    evenSubgroup (conjCHT C r₀) = evenSubgroup r₀ := by
  ext γ; rw [mem_evenSubgroup_iff, mem_evenSubgroup_iff, conjCHT_parity]

/-- `R`-linear equivalence `PolarizedAdjointModule r₀ ≃ₗ[R] PolarizedAdjointModule (conjCHT C r₀)`
given by the polarized adjoint action `X ↦ chtAdjointAction C X`. -/
@[expose] def chtAdjointConjEquiv (C : CHTGroup n R) (r₀ : Γ →* CHTGroup n R) :
    PolarizedAdjointModule r₀ ≃ₗ[R] PolarizedAdjointModule (conjCHT C r₀) where
  toFun x := ⟨chtAdjointAction C x.toMatrix⟩
  invFun y := ⟨chtAdjointAction C⁻¹ y.toMatrix⟩
  map_add' x y := PolarizedAdjointModule.ext <| smul_add C x.toMatrix y.toMatrix
  map_smul' c x := PolarizedAdjointModule.ext <| by
    rw [RingHom.id_apply]; exact smul_comm C c x.toMatrix
  left_inv x := PolarizedAdjointModule.ext <| by
    change C⁻¹ • (C • x.toMatrix) = x.toMatrix; rw [inv_smul_smul]
  right_inv y := PolarizedAdjointModule.ext <| by
    change C • (C⁻¹ • y.toMatrix) = y.toMatrix; rw [smul_inv_smul]

/-- `chtAdjointConjEquiv C r₀` is `Γ`-equivariant. -/
theorem chtAdjointConjEquiv_smul (C : CHTGroup n R) (r₀ : Γ →* CHTGroup n R)
    (γ : Γ) (x : PolarizedAdjointModule r₀) :
    chtAdjointConjEquiv C r₀ (γ • x) = γ • chtAdjointConjEquiv C r₀ x :=
  PolarizedAdjointModule.ext <| by
    change C • (r₀ γ • x.toMatrix) = (C * r₀ γ * C⁻¹) • (C • x.toMatrix)
    rw [mul_smul, mul_smul, inv_smul_smul]

/-- **Conjugation Invariance of `PolarizedCentralizerTrivial`**:
conjugating `r₀ : Γ →* CHTGroup n R` by any `C : CHTGroup n R` preserves
`PolarizedCentralizerTrivial`. -/
theorem polarizedCentralizerTrivial_conjCHT_iff (C : CHTGroup n R) (r₀ : Γ →* CHTGroup n R) :
    PolarizedCentralizerTrivial (conjCHT C r₀) ↔ PolarizedCentralizerTrivial r₀ := by
  have hdir : ∀ (D : CHTGroup n R) (r : Γ →* CHTGroup n R),
      PolarizedCentralizerTrivial (conjCHT D r) → PolarizedCentralizerTrivial r :=
    fun D r h X hX ↦ by
    have hDX : chtAdjointAction D X = 0 := h (chtAdjointAction D X) fun γ ↦ by
      have hsm := chtAdjointConjEquiv_smul D r γ ⟨X⟩
      have hfix : γ • (⟨X⟩ : PolarizedAdjointModule r) = ⟨X⟩ := PolarizedAdjointModule.ext (hX γ)
      rw [hfix] at hsm
      exact (congrArg PolarizedAdjointModule.toMatrix hsm).symm
    have h0 := congrArg (chtAdjointAction D⁻¹) hDX
    change D⁻¹ • (D • X) = D⁻¹ • (0 : Matrix n n R) at h0
    rwa [inv_smul_smul, smul_zero] at h0
  refine ⟨hdir C r₀, fun h ↦ hdir C⁻¹ (conjCHT C r₀) ?_⟩
  have heq : conjCHT C⁻¹ (conjCHT C r₀) = r₀ :=
    MonoidHom.ext fun γ ↦ by simp [conjCHT_apply, mul_assoc]
  rwa [heq]

/-- **Inner-Automorphism Invariance of `PolarizedCentralizerTrivial`**:
precomposing `r₀` with any inner automorphism `MulAut.conj k` of `Γ` preserves
`PolarizedCentralizerTrivial`. -/
theorem polarizedCentralizerTrivial_comp_innerConj_iff (r₀ : Γ →* CHTGroup n R) (k : Γ) :
    PolarizedCentralizerTrivial (r₀.comp (MulAut.conj k).toMonoidHom) ↔
      PolarizedCentralizerTrivial r₀ := by
  have heq : r₀.comp (MulAut.conj k).toMonoidHom = conjCHT (r₀ k) r₀ :=
    MonoidHom.ext fun γ ↦ by simp [MulAut.conj_apply, conjCHT_apply]
  rw [heq]
  exact polarizedCentralizerTrivial_conjCHT_iff (r₀ k) r₀

/-- **Even-Component Scalar Centralizer Invariance Under `ofGL P` Conjugation**:
conjugating `r₀` by `CHTGroup.ofGL P` conjugates `evenRep r₀` by `P`, hence preserves
`HasScalarCentralizer (evenRep r₀)`. -/
theorem hasScalarCentralizer_evenRep_conjCHT_ofGL_iff (P : GeneralLinearGroup n R)
    (r₀ : Γ →* CHTGroup n R) :
    HasScalarCentralizer (evenRep (conjCHT (CHTGroup.ofGL P) r₀)) ↔
      HasScalarCentralizer (evenRep r₀) := by
  let eSub : evenSubgroup (conjCHT (CHTGroup.ofGL P) r₀) ≃* evenSubgroup r₀ :=
    MulEquiv.subgroupCongr (evenSubgroup_conjCHT (CHTGroup.ofGL P) r₀)
  have hcomp : evenRep (conjCHT (CHTGroup.ofGL P) r₀) =
      (conjGL P (evenRep r₀)).comp eSub.toMonoidHom := by
    ext γ i j
    have hp : (r₀ γ.1).parity = false := by
      have := mem_evenSubgroup_iff.mp γ.2; rwa [conjCHT_parity] at this
    change (CHTGroup.ofGL P * r₀ γ.1 * (CHTGroup.ofGL P)⁻¹).mat.val i j =
      (P * (r₀ γ.1).mat * P⁻¹).val i j
    rw [← map_inv CHTGroup.ofGL P]
    simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.ofGL_parity, CHTGroup.ofGL_mat,
      hp, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
  rw [hcomp]
  constructor
  · intro h
    have hconj : HasScalarCentralizer (conjGL P (evenRep r₀)) := by
      have hback : conjGL P (evenRep r₀) =
          ((conjGL P (evenRep r₀)).comp eSub.toMonoidHom).comp eSub.symm.toMonoidHom :=
        MonoidHom.ext fun γ ↦ by simp
      rw [hback]
      exact h.of_surjective eSub.symm.surjective
    exact (hasScalarCentralizer_conjGL_iff P (evenRep r₀)).mp hconj
  · intro h
    exact ((hasScalarCentralizer_conjGL_iff P (evenRep r₀)).mpr h).of_surjective eSub.surjective

/-- **Projective Polarized Intertwiner `±1`-Rigidity Over Fields**:
over a field `k` with `n` nonempty, if `evenRep r₀` has scalar centralizer and `r₀` admits an odd
element, then any two matrices `C, D : GL n k` conjugating `r₀` to the same polarized
representation satisfy `D⁻¹ * C = 1 ∨ D⁻¹ * C = -1`. -/
theorem polarized_intertwiner_pm_one_of_hasScalarCentralizer {k : Type*} [Field k] [Nonempty n]
    {r₀ : Γ →* CHTGroup n k} (hscal : HasScalarCentralizer (evenRep r₀))
    (hodd : ∃ γ₀ : Γ, (r₀ γ₀).parity = true) {C D : GeneralLinearGroup n k}
    (hCD : ∀ γ : Γ, CHTGroup.ofGL C * r₀ γ * (CHTGroup.ofGL C)⁻¹ =
      CHTGroup.ofGL D * r₀ γ * (CHTGroup.ofGL D)⁻¹) :
    D⁻¹ * C = 1 ∨ D⁻¹ * C = -1 := by
  refine mem_pm_one_of_ofGL_conj_eq_self hscal hodd fun γ ↦ ?_
  rw [map_mul, map_inv, mul_inv_rev, inv_inv]
  have h1 := congrArg (fun x ↦ (CHTGroup.ofGL D)⁻¹ * x * CHTGroup.ofGL D) (hCD γ)
  simpa [mul_assoc] using h1

/-- **Freeness and Connected Centralizer Rigidity for Polarized Framed Liftings Over Artinian
Local Algebras**: under `PolarizedCentralizerTrivial r₀`, for every `A : ArtinLocalAlg Λ k` and
`r : PolarizedFramedLift r₀ χ A`:
(i) the `kerAugmentationGL n A` action on the orbit of `r` is free (`u₁ • r = u₂ • r → u₁ = u₂`),
and (ii) any connected element `ofConnected (u.1, v)` with `u : kerAugmentationGL n A`,
`v : A.obj.leftˣ` centralizing `r.hom` centralizes all even matrices and satisfies `u = 1` whenever
`v = 1`. -/
theorem kerAugmentationGL_action_free_of_polarizedCentralizerTrivial
    {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ} (hcent : PolarizedCentralizerTrivial r₀)
    {A : ArtinLocalAlg Λ k} (r : PolarizedFramedLift r₀ χ A) :
    Function.Injective (fun u : kerAugmentationGL n A ↦ u • r) ∧
      ∀ (u : kerAugmentationGL n A) (v : A.obj.leftˣ),
        (∀ γ : Γ, CHTGroup.ofConnected (u.1, v) * r.hom γ * (CHTGroup.ofConnected (u.1, v))⁻¹ =
          r.hom γ) →
        (∀ γ : Γ, (r₀ γ).parity = false → u.1 * (r.hom γ).mat * u.1⁻¹ = (r.hom γ).mat) ∧
        (v = 1 → u = 1) := by
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun u v huv ↦ ⟨fun γ hγ ↦ ?_, fun hv ↦ ?_⟩⟩
  · dsimp only at hu
    have hfix : (u₁⁻¹ * u₂) • r = r := by rw [mul_smul, ← hu, inv_smul_smul]
    exact inv_mul_eq_one.mp
      ((smul_polarizedFramedLift_eq_self_iff_of_polarizedCentralizerTrivial hcent r
        (u₁⁻¹ * u₂)).mp hfix)
  · have hp : (r.hom γ).parity = false := (r.parity_hom_apply γ).trans hγ
    have hmat := congrArg CHTGroup.mat (huv γ)
    change (CHTGroup.ofConnected (u.1, v) * r.hom γ * (CHTGroup.ofConnected (u.1, v))⁻¹).mat =
      (r.hom γ).mat at hmat
    have hinv : (CHTGroup.ofConnected (u.1, v))⁻¹ = CHTGroup.ofConnected (u.1⁻¹, v⁻¹) := by
      rw [← map_inv CHTGroup.ofConnected]; rfl
    have hmat_eq : (CHTGroup.ofConnected (u.1, v)).mat = u.1 := rfl
    have hpar_eq : (CHTGroup.ofConnected (u.1, v)).parity = false := rfl
    have hmat_inv : (CHTGroup.ofConnected (u.1⁻¹, v⁻¹)).mat = u.1⁻¹ := rfl
    rw [hinv, CHTGroup.mul_mat, CHTGroup.mul_mat, CHTGroup.mul_parity, hpar_eq, hmat_eq, hmat_inv,
      hp] at hmat
    simpa only [Bool.false_bne, Bool.false_eq_true, ↓reduceIte] using hmat
  · subst hv
    refine (smul_polarizedFramedLift_eq_self_iff_of_polarizedCentralizerTrivial hcent r u).mp ?_
    refine PolarizedFramedLift.ext <| MonoidHom.ext fun γ ↦ ?_
    rw [PolarizedFramedLift.smul_hom_apply]; exact huv γ

/-- **Transfer of Schlessinger `(H_4)` Under `CHTGroup` Conjugation**:
if `PolarizedCentralizerTrivial r₀` holds, then `polarizedDeformationFunctor (conjCHT C r₀) χ`
satisfies Schlessinger's `(H_4)` for every `C : CHTGroup n k`. -/
theorem satisfiesH4_polarizedDeformationFunctor_conjCHT
    {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {r₀ : Γ →* CHTGroup n k} (χ : Γ →* Λˣ) (C : CHTGroup n k)
    (hcent : PolarizedCentralizerTrivial r₀) :
    SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ) (conjCHT C r₀) χ) :=
  satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial χ
    ((polarizedCentralizerTrivial_conjCHT_iff C r₀).mpr hcent)

/-- Equivalence of `PolarizedFramedLift` functors under precomposition with an inner automorphism
`MulAut.conj γ₀` of `Γ`. -/
@[expose] def innerConjPolarizedFramedEquiv
    {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) (γ₀ : Γ) (A : ArtinLocalAlg Λ k) :
    PolarizedFramedLift r₀ χ A ≃
      PolarizedFramedLift (r₀.comp (MulAut.conj γ₀).toMonoidHom)
        (χ.comp (MulAut.conj γ₀).toMonoidHom) A where
  toFun r :=
    { hom := r.hom.comp (MulAut.conj γ₀).toMonoidHom
      augmentation_map γ := r.augmentation_map (MulAut.conj γ₀ γ)
      multiplier_map γ := r.multiplier_map (MulAut.conj γ₀ γ) }
  invFun r :=
    { hom := r.hom.comp (MulAut.conj γ₀⁻¹).toMonoidHom
      augmentation_map γ := by
        have h := r.augmentation_map (MulAut.conj γ₀⁻¹ γ)
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          inv_inv] at h ⊢
        simpa [mul_assoc] using h
      multiplier_map γ := by
        have h := r.multiplier_map (MulAut.conj γ₀⁻¹ γ)
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          inv_inv] at h ⊢
        simpa [mul_assoc] using h }
  left_inv r := PolarizedFramedLift.ext <| MonoidHom.ext fun γ ↦ by
    simp [MulAut.conj_apply, mul_assoc]
  right_inv r := PolarizedFramedLift.ext <| MonoidHom.ext fun γ ↦ by
    simp [MulAut.conj_apply, mul_assoc]

/-- Natural isomorphism `polarizedDeformationFunctor r₀ χ ≅
polarizedDeformationFunctor (r₀.comp (MulAut.conj γ₀)) (χ.comp (MulAut.conj γ₀))`. -/
@[expose] def innerConjPolarizedDeformationNatIso
    {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) (γ₀ : Γ) :
    polarizedDeformationFunctor (Λ := Λ) r₀ χ ≅
      polarizedDeformationFunctor (Λ := Λ) (r₀.comp (MulAut.conj γ₀).toMonoidHom)
        (χ.comp (MulAut.conj γ₀).toMonoidHom) :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso
      { toFun := Quotient.map (innerConjPolarizedFramedEquiv r₀ χ γ₀ A) fun _ _ ⟨u, hu⟩ ↦
          ⟨u, PolarizedFramedLift.ext_mat fun γ ↦ by
            have h := congrArg (fun r' : PolarizedFramedLift r₀ χ A ↦
              (r'.hom (MulAut.conj γ₀ γ)).mat) hu
            rw [PolarizedFramedLift.smul_hom_apply] at h ⊢
            exact h⟩
        invFun := Quotient.map (innerConjPolarizedFramedEquiv r₀ χ γ₀ A).symm fun _ _ ⟨u, hu⟩ ↦
          ⟨u, PolarizedFramedLift.ext_mat fun γ ↦ by
            have h := congrArg (fun r' ↦ (r'.hom (MulAut.conj γ₀⁻¹ γ)).mat) hu
            rw [PolarizedFramedLift.smul_hom_apply] at h ⊢
            exact h⟩
        left_inv x := by
          obtain ⟨r, rfl⟩ := PolarizedDeformation.mk_surjective x
          exact congrArg PolarizedDeformation.mk
            ((innerConjPolarizedFramedEquiv r₀ χ γ₀ A).symm_apply_apply r)
        right_inv x := by
          obtain ⟨r, rfl⟩ := PolarizedDeformation.mk_surjective x
          exact congrArg PolarizedDeformation.mk
            ((innerConjPolarizedFramedEquiv r₀ χ γ₀ A).apply_symm_apply r) })
    (fun {A B} f ↦ by
      ext x
      obtain ⟨r, rfl⟩ := PolarizedDeformation.mk_surjective x
      exact congrArg PolarizedDeformation.mk (PolarizedFramedLift.ext_mat fun _ ↦ rfl))

/-- **Transfer of Schlessinger `(H_4)` Under Inner Automorphisms of `Γ`**:
if `PolarizedCentralizerTrivial r₀` holds, then precomposing `r₀` with `MulAut.conj γ₀` preserves
`(H_4)` on `polarizedDeformationFunctor`. -/
theorem satisfiesH4_polarizedDeformationFunctor_comp_innerConj
    {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {r₀ : Γ →* CHTGroup n k} (χ : Γ →* Λˣ) (γ₀ : Γ)
    (hcent : PolarizedCentralizerTrivial r₀) :
    SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ)
      (r₀.comp (MulAut.conj γ₀).toMonoidHom) (χ.comp (MulAut.conj γ₀).toMonoidHom)) :=
  satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial _
    ((polarizedCentralizerTrivial_comp_innerConj_iff r₀ γ₀).mpr hcent)

end PolarizedCentralizerRigidity

/-! ### Section 4: Taylor Pseudocharacter & Bellaïche--Chenevier / Ribet GMA Inner-Conjugacy -/

section PseudocharAndRibetInnerConjugacy

variable {G R : Type*} [Group G] [CommRing R]

/-- **Inner-Conjugacy Invariance of `TaylorPseudochar`**:
every `d`-dimensional Taylor pseudocharacter is constant on conjugacy classes in `G`. -/
@[simp] theorem taylorPseudochar_innerConj {d : ℕ} (T : TaylorPseudochar G R d) (k g : G) :
    T (k⁻¹ * g * k) = T g := by
  rw [T.comm (k⁻¹ * g) k, ← mul_assoc, mul_inv_cancel, one_mul]

/-- **Inner-Conjugacy Invariance of `charpolyThree` (`TaylorPseudochar G R 3`)**:
conjugating `g` by `k : G` leaves the cubic characteristic polynomial `charpolyThree T g`
identically unchanged. -/
@[simp] theorem charpolyThree_innerConj [Invertible (2 : R)] [Invertible (3 : R)]
    (T : TaylorPseudochar G R 3) (k g : G) :
    charpolyThree T (k⁻¹ * g * k) = charpolyThree T g := by
  have hpow : ∀ m : ℕ, (k⁻¹ * g * k) ^ m = k⁻¹ * g ^ m * k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ]; simp [mul_assoc]
  have ht1 : T (k⁻¹ * g * k) = T g := taylorPseudochar_innerConj T k g
  have ht2 : T ((k⁻¹ * g * k) ^ 2) = T (g ^ 2) := by rw [hpow 2, taylorPseudochar_innerConj]
  have ht3 : T ((k⁻¹ * g * k) ^ 3) = T (g ^ 3) := by rw [hpow 3, taylorPseudochar_innerConj]
  have he2 : newtonE2 T (k⁻¹ * g * k) = newtonE2 T g := by
    change ⅟(2 : R) * (T (k⁻¹ * g * k) ^ 2 - T ((k⁻¹ * g * k) ^ 2)) =
      ⅟(2 : R) * (T g ^ 2 - T (g ^ 2))
    rw [ht1, ht2]
  have he3 : newtonE3 T (k⁻¹ * g * k) = newtonE3 T g := by
    change ⅟(2 : R) * ⅟(3 : R) * (T (k⁻¹ * g * k) ^ 3 - 3 * T (k⁻¹ * g * k) *
        T ((k⁻¹ * g * k) ^ 2) + 2 * T ((k⁻¹ * g * k) ^ 3)) =
      ⅟(2 : R) * ⅟(3 : R) * (T g ^ 3 - 3 * T g * T (g ^ 2) + 2 * T (g ^ 3))
    rw [ht1, ht2, ht3]
  have he1 : newtonE1 T (k⁻¹ * g * k) = newtonE1 T g := ht1
  change Polynomial.X ^ 3 - Polynomial.C (newtonE1 T (k⁻¹ * g * k)) * Polynomial.X ^ 2 +
      Polynomial.C (newtonE2 T (k⁻¹ * g * k)) * Polynomial.X -
      Polynomial.C (newtonE3 T (k⁻¹ * g * k)) =
    Polynomial.X ^ 3 - Polynomial.C (newtonE1 T g) * Polynomial.X ^ 2 +
      Polynomial.C (newtonE2 T g) * Polynomial.X - Polynomial.C (newtonE3 T g)
  rw [he1, he2, he3]

/-- **Explicit Inner-Conjugation Twisted Coboundary Theorem (`IsTwistedOneCocycle`)**:
for any commutative-ring character `χ : G →* Rˣ`, `R`-module `M`, twisted `1`-cocycle `c`, and
`k : G`, the difference `g ↦ (χ k : R) • c (k⁻¹ * g * k) - c g` is a twisted `1`-coboundary
with witness `c k`. -/
theorem isTwistedCoboundary_innerConj_sub {M : Type*} [AddCommGroup M] [Module R M]
    {χ : G →* Rˣ} {c : G → M} (hc : IsTwistedOneCocycle χ c) (k : G) :
    IsTwistedCoboundary χ (fun g ↦ (χ k : R) • c (k⁻¹ * g * k) - c g) := by
  refine ⟨c k, fun g ↦ ?_⟩
  have h1 : c (g * k) = c g + (χ g : R) • c k := hc g k
  have h2 : c (k * (k⁻¹ * g * k)) = c k + (χ k : R) • c (k⁻¹ * g * k) := hc k (k⁻¹ * g * k)
  have hmul : k * (k⁻¹ * g * k) = g * k := by simp [mul_assoc]
  rw [hmul, h1] at h2
  have h3 := congrArg (fun x ↦ x - c g - c k) h2.symm
  calc (χ k : R) • c (k⁻¹ * g * k) - c g
      = c k + (χ k : R) • c (k⁻¹ * g * k) - c g - c k := by abel
    _ = c g + (χ g : R) • c k - c g - c k := h3
    _ = (χ g : R) • c k - c k := by abel

/-- **Twisted Sah's Vanishing Lemma (`IsTwistedOneCocycle`)**:
if a central element `z ∈ Z(G)` satisfies `IsUnit ((χ z : R) - 1)`, then every twisted `1`-cocycle
`IsTwistedOneCocycle χ c` is a twisted `1`-coboundary. -/
theorem isTwistedCoboundary_of_central_isUnit_sub_one {M : Type*} [AddCommGroup M] [Module R M]
    {χ : G →* Rˣ} {c : G → M} (hc : IsTwistedOneCocycle χ c)
    (z : G) (hz : ∀ g : G, z * g = g * z) (hu : IsUnit ((χ z : R) - 1)) :
    IsTwistedCoboundary χ c := by
  obtain ⟨m, hm⟩ := isTwistedCoboundary_innerConj_sub hc z
  refine ⟨(hu.unit⁻¹ : Rˣ).val • m, fun g ↦ ?_⟩
  have hconj : z⁻¹ * g * z = g := by rw [mul_assoc, ← hz g, inv_mul_cancel_left]
  have hmg : (χ z : R) • c (z⁻¹ * g * z) - c g = (χ g : R) • m - m := hm g
  rw [hconj] at hmg
  have hsub : ((χ z : R) - 1) • c g = (χ g : R) • m - m := by rw [sub_smul, one_smul]; exact hmg
  have hscale := congrArg (fun x : M ↦ (hu.unit⁻¹ : Rˣ).val • x) hsub
  rw [smul_smul, hu.val_inv_mul, one_smul, smul_sub, smul_comm] at hscale
  exact hscale

/-- **Invariance of `GmaTwo` Diagonal Characters, Twist Character, and Non-Coboundary Ribet
Cocycles Under Inner Automorphisms of `G`**:
for any `2 × 2` GMA `A : GmaTwo R B C`, representation `ρ : G →* GmaTwoElem A`, ideal `I ≥ I_tot`,
and `k : G`, let `ρ_k := ρ.comp (MulAut.conj k⁻¹).toMonoidHom`. Then:
(i) `diagCharOne`, `diagCharTwo`, and `twistChar` are identically preserved;
(ii) `g ↦ (twistChar ρ k) • ribetCocycle ρ_k g - ribetCocycle ρ g` is a twisted coboundary; and
(iii) `IsTwistedCoboundary` (and hence Bellaïche--Chenevier / Ribet non-splitness) is invariant! -/
theorem gmaTwo_ribetCocycle_innerConj_invariant {B C : Type*} [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (A : GmaTwo R B C) (ρ : G →* GmaTwoElem A) (I : Ideal R)
    (hI : A.totalReducibilityIdeal ≤ I) (k : G) :
    let ρk : G →* GmaTwoElem A := ρ.comp (MulAut.conj k⁻¹).toMonoidHom
    A.diagCharOne ρk I hI = A.diagCharOne ρ I hI ∧
      A.diagCharTwo ρk I hI = A.diagCharTwo ρ I hI ∧
      A.twistChar ρk I hI = A.twistChar ρ I hI ∧
      IsTwistedCoboundary (A.twistChar ρ I hI)
        (fun g ↦ ((A.twistChar ρ I hI k : (R ⧸ I)ˣ) : R ⧸ I) • A.ribetCocycle ρk I hI g -
          A.ribetCocycle ρ I hI g) ∧
      (IsTwistedCoboundary (A.twistChar ρk I hI) (A.ribetCocycle ρk I hI) ↔
        IsTwistedCoboundary (A.twistChar ρ I hI) (A.ribetCocycle ρ I hI)) := by
  intro ρk
  have hd1 : A.diagCharOne ρk I hI = A.diagCharOne ρ I hI := MonoidHom.ext fun g ↦ Units.ext <| by
    have h1 : A.diagCharOne ρ I hI (k⁻¹ * g * k) = A.diagCharOne ρ I hI g := by
      rw [map_mul, map_mul, map_inv, mul_comm (A.diagCharOne ρ I hI k)⁻¹, mul_assoc,
        inv_mul_cancel, mul_one]
    have h2 : ((A.diagCharOne ρk I hI g : (R ⧸ I)ˣ) : R ⧸ I) =
        ((A.diagCharOne ρ I hI (k⁻¹ * g * k) : (R ⧸ I)ˣ) : R ⧸ I) := by
      simp only [GmaTwo.diagCharOne_coe, ρk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, inv_inv]
    exact h2.trans (congrArg Units.val h1)
  have hd2 : A.diagCharTwo ρk I hI = A.diagCharTwo ρ I hI := MonoidHom.ext fun g ↦ Units.ext <| by
    have h1 : A.diagCharTwo ρ I hI (k⁻¹ * g * k) = A.diagCharTwo ρ I hI g := by
      rw [map_mul, map_mul, map_inv, mul_comm (A.diagCharTwo ρ I hI k)⁻¹, mul_assoc,
        inv_mul_cancel, mul_one]
    have h2 : ((A.diagCharTwo ρk I hI g : (R ⧸ I)ˣ) : R ⧸ I) =
        ((A.diagCharTwo ρ I hI (k⁻¹ * g * k) : (R ⧸ I)ˣ) : R ⧸ I) := by
      simp only [GmaTwo.diagCharTwo_coe, ρk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, inv_inv]
    exact h2.trans (congrArg Units.val h1)
  have htw : A.twistChar ρk I hI = A.twistChar ρ I hI := by
    change A.diagCharOne ρk I hI * (A.diagCharTwo ρk I hI)⁻¹ =
      A.diagCharOne ρ I hI * (A.diagCharTwo ρ I hI)⁻¹
    rw [hd1, hd2]
  have hrib_eq : ∀ g : G, A.ribetCocycle ρk I hI g = A.ribetCocycle ρ I hI (k⁻¹ * g * k) :=
    fun g ↦ by
      have harg : A.diagCharTwo ρk I hI g⁻¹ = A.diagCharTwo ρ I hI (k⁻¹ * g * k)⁻¹ := by
        rw [hd2, map_inv, map_inv, map_mul, map_mul, map_inv,
          mul_comm (A.diagCharTwo ρ I hI k)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      have hb : (ρk g).b = (ρ (k⁻¹ * g * k)).b := by
        simp only [ρk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      change ((A.diagCharTwo ρk I hI g⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) •
          Submodule.Quotient.mk (p := I • (⊤ : Submodule R B)) (ρk g).b =
        ((A.diagCharTwo ρ I hI (k⁻¹ * g * k)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) •
          Submodule.Quotient.mk (p := I • (⊤ : Submodule R B)) (ρ (k⁻¹ * g * k)).b
      rw [harg, hb]
  have hcob : IsTwistedCoboundary (A.twistChar ρ I hI)
      (fun g ↦ ((A.twistChar ρ I hI k : (R ⧸ I)ˣ) : R ⧸ I) • A.ribetCocycle ρk I hI g -
        A.ribetCocycle ρ I hI g) := by
    have h := isTwistedCoboundary_innerConj_sub (A.isTwistedOneCocycle_ribetCocycle ρ I hI) k
    have hfun : (fun g ↦ ((A.twistChar ρ I hI k : (R ⧸ I)ˣ) : R ⧸ I) •
        A.ribetCocycle ρk I hI g - A.ribetCocycle ρ I hI g) =
        (fun g ↦ ((A.twistChar ρ I hI k : (R ⧸ I)ˣ) : R ⧸ I) •
          A.ribetCocycle ρ I hI (k⁻¹ * g * k) - A.ribetCocycle ρ I hI g) :=
      funext fun g ↦ by rw [hrib_eq g]
    rwa [hfun]
  refine ⟨hd1, hd2, htw, hcob, ?_⟩
  rw [htw]
  obtain ⟨m₀, hm₀⟩ := hcob
  let u : (R ⧸ I)ˣ := A.twistChar ρ I hI k
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨(u : R ⧸ I) • m - m₀, fun g ↦ ?_⟩
    have hg : (u : R ⧸ I) • A.ribetCocycle ρk I hI g - A.ribetCocycle ρ I hI g =
        ((A.twistChar ρ I hI g : (R ⧸ I)ˣ) : R ⧸ I) • m₀ - m₀ := hm₀ g
    have hsub : A.ribetCocycle ρ I hI g =
        (u : R ⧸ I) • A.ribetCocycle ρk I hI g -
          (((A.twistChar ρ I hI g : (R ⧸ I)ˣ) : R ⧸ I) • m₀ - m₀) := by rw [← hg]; abel
    rw [hsub, hm g, smul_sub, smul_sub, smul_comm]; abel
  · rintro ⟨m, hm⟩
    refine ⟨((u⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) • (m + m₀), fun g ↦ ?_⟩
    have hsum : (u : R ⧸ I) • A.ribetCocycle ρk I hI g =
        ((A.twistChar ρ I hI g : (R ⧸ I)ˣ) : R ⧸ I) • (m + m₀) - (m + m₀) := by
      have h1 := eq_add_of_sub_eq (hm₀ g)
      rw [h1, hm g, smul_add]; abel
    have hmul := congrArg (fun x ↦ ((u⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) • x) hsum
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, smul_sub,
      smul_comm] at hmul
    exact hmul

end PseudocharAndRibetInnerConjugacy

/-! ### Section 5: Closed `0`-Binder Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- **Closed Ground Realization #1 (Polarized Sah Vanishing over `ℚ`)**:
for `zmodTwoJRep (Fin 1) ℚ`, the odd central involution `Multiplicative.ofAdd 1` acts as `-id` on
`PolarizedAdjointModule`, so `γ₀ • · - id = -2 • id` is invertible over `ℚ` and both
`H¹(Multiplicative (ZMod 2), ad(zmodTwoJRep (Fin 1) ℚ))` and
`TangentSpace (polarizedDeformationFunctor (zmodTwoJRep (Fin 1) ℚ) ...)` are subsingleton. -/
theorem ground_zmodTwoJRep_rat_sah_tangent_subsingleton :
    let r₀ := zmodTwoJRep (Fin 1) ℚ
    let χ := CHTGroup.multiplier.comp r₀
    let _ : Fact ((Units.map (algebraMap ℚ ℚ).toMonoidHom).comp χ =
        CHTGroup.multiplier.comp r₀) := ⟨rfl⟩
    Subsingleton (NumberTheory.FirstCohomology (Multiplicative (ZMod 2))
        (PolarizedAdjointModule r₀)) ∧
      Subsingleton (TangentSpace (polarizedDeformationFunctor (Λ := ℚ) r₀ χ)) := by
  intro r₀ χ _
  let γ₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let retr : PolarizedAdjointModule r₀ →ₗ[ℚ] PolarizedAdjointModule r₀ :=
    (-((1 / 2 : ℚ))) • LinearMap.id
  refine subsingleton_polarizedDeformationTangent_of_central_sub_one_retract (Λ := ℚ) r₀ χ γ₀
    (fun γ ↦ mul_comm γ₀ γ) retr
    (fun γ x ↦ by
      simp only [retr, LinearMap.smul_apply, LinearMap.id_apply]
      exact (smul_comm γ (-((1 / 2 : ℚ))) x).symm)
    (fun x ↦ PolarizedAdjointModule.ext <| Matrix.ext fun i j ↦ ?_)
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hact : (γ₀ • x).toMatrix = -x.toMatrix := by
    rw [PolarizedAdjointModule.smul_toMatrix]
    change chtAdjointAction (zmodTwoJRep (Fin 1) ℚ (Multiplicative.ofAdd 1)) x.toMatrix =
      -x.toMatrix
    rw [zmodTwoJRep_ofAdd_one, chtAdjointAction_of_parity_true rfl, CHTGroup.jElem_mat, inv_one,
      GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one]
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; rfl
  change ((-((1 / 2 : ℚ))) • (γ₀ • x - x)).toMatrix 0 0 = x.toMatrix 0 0
  rw [PolarizedAdjointModule.toMatrix_smul, PolarizedAdjointModule.toMatrix_sub, hact]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring

/-- **Closed Ground Realization #2 (`CHTGroup` Conjugation Preserves Dihedral Polarized Rigidity
and Schlessinger `(H_4)` over `ℚ`)**:
conjugating `dihedralPolarizedRep ℚ` by `CHTGroup.ofGL (rot90GL ℚ)` preserves
`HasScalarCentralizer (evenRep ...)`, `PolarizedCentralizerTrivial`, and `SatisfiesH4`. -/
theorem ground_dihedralPolarizedRep_rat_conjCHT_rigidity :
    let r₁ := conjCHT (CHTGroup.ofGL (rot90GL ℚ)) (dihedralPolarizedRep ℚ)
    HasScalarCentralizer (evenRep r₁) ∧
      PolarizedCentralizerTrivial r₁ ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := ℚ) r₁
        (CHTGroup.multiplier.comp (dihedralPolarizedRep ℚ))) := by
  intro r₁
  exact ⟨(hasScalarCentralizer_evenRep_conjCHT_ofGL_iff (rot90GL ℚ) (dihedralPolarizedRep ℚ)).mpr
      (hasScalarCentralizer_evenRep_dihedralPolarizedRep two_ne_zero),
    (polarizedCentralizerTrivial_conjCHT_iff (CHTGroup.ofGL (rot90GL ℚ))
      (dihedralPolarizedRep ℚ)).mpr polarizedCentralizerTrivial_dihedralPolarizedRep_rat,
    satisfiesH4_polarizedDeformationFunctor_conjCHT
      (CHTGroup.multiplier.comp (dihedralPolarizedRep ℚ))
      (CHTGroup.ofGL (rot90GL ℚ)) polarizedCentralizerTrivial_dihedralPolarizedRep_rat⟩

/-- **Closed Ground Realization #3 (Projective Scalar-Twist Rigidity of `standardTwoDimRep ℚ`)**:
twisting `standardTwoDimRep ℚ` by the sign character sending `true ↦ -1`, `false ↦ 1` preserves
`HasScalarCentralizer`. -/
theorem ground_standardTwoDimRep_rat_projective_rigidity :
    let χ : FreeMonoid Bool →* ℚˣ := FreeMonoid.lift fun b ↦ if b then -1 else 1
    HasScalarCentralizer (twistScalarGL (standardTwoDimRep ℚ) χ) :=
  (hasScalarCentralizer_twistScalarGL_iff (standardTwoDimRep ℚ) _).mpr
    (hasScalarCentralizer_standardTwoDimRep ℚ)

/-- **Closed Ground Realization #4 (Inner-Conjugacy Invariance of `charpolyThree` over `ℚ`)**:
for a `3`-character `TaylorPseudochar` over `ℚ`, `charpolyThree` is invariant under inner
conjugation in `DihedralGroup 0`. -/
theorem ground_threeChar_charpolyThree_innerConj_rat :
    let χ : DihedralGroup 0 →* ℚ :=
      { toFun := fun d ↦ match d with | .r _ => 1 | .sr _ => -1
        map_one' := rfl
        map_mul' := fun x y ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> norm_num }
    let T := TaylorPseudochar.ofThreeChars (1 : DihedralGroup 0 →* ℚ) χ χ
    charpolyThree T ((DihedralGroup.sr 0)⁻¹ * DihedralGroup.r 1 * DihedralGroup.sr 0) =
      charpolyThree T (DihedralGroup.r 1) := by
  intro χ T
  exact charpolyThree_innerConj T (DihedralGroup.sr 0) (DihedralGroup.r 1)

private def zmod7UnitsToZMod3 : (ZMod 7)ˣ →* Multiplicative (ZMod 3) where
  toFun u :=
    if u.val = 1 ∨ u.val = 6 then Multiplicative.ofAdd 0
    else if u.val = 2 ∨ u.val = 5 then Multiplicative.ofAdd 1
    else Multiplicative.ofAdd 2
  map_one' := by decide
  map_mul' a b := by revert a b; decide

/-- **Sharpness Counterexample #1 (Outer Automorphism Acts Nontrivially on Continuous `H¹`)**:
on `(ZMod 7)ˣ` acting trivially on `ZMod 3` (discrete topology), the outer inversion automorphism
`g ↦ g⁻¹` sends a nonzero cohomology class `x ∈ ContCohomology.H1 ((ZMod 7)ˣ) (ZMod 3)` to
`-x ≠ x`, proving the inner-automorphism hypothesis in `contCohomology_innerConj_eq_id` is sharp. -/
theorem sharpness_outer_inversion_nontrivial_on_contH1 :
    let _ : TopologicalSpace (ZMod 7)ˣ := ⊥
    let _ : DiscreteTopology (ZMod 7)ˣ := ⟨rfl⟩
    let _ : TopologicalSpace (ZMod 3) := ⊥
    let _ : DiscreteTopology (ZMod 3) := ⟨rfl⟩
    let _ : IsTopologicalAddGroup (ZMod 3) :=
      { continuous_add := continuous_of_discreteTopology
        continuous_neg := continuous_of_discreteTopology }
    let _ : DistribMulAction (ZMod 7)ˣ (ZMod 3) :=
      { smul := fun _ m ↦ m, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
        smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
    let _ : ContinuousSMul (ZMod 7)ˣ (ZMod 3) := ⟨continuous_of_discreteTopology⟩
    let invHom : (ZMod 7)ˣ →ₜ* (ZMod 7)ˣ :=
      { toFun := fun g ↦ g⁻¹, map_one' := inv_one, map_mul' := fun a b ↦ mul_inv a b,
        continuous_toFun := continuous_of_discreteTopology }
    ∃ x : H1 (ZMod 7)ˣ (ZMod 3),
      x ≠ 0 ∧
      explicitMap1 (ZMod 7)ˣ (ZMod 3) (ZMod 7)ˣ (ZMod 3) invHom (AddMonoidHom.id (ZMod 3))
        continuous_id (fun _ _ ↦ rfl) x = -x ∧
      explicitMap1 (ZMod 7)ˣ (ZMod 3) (ZMod 7)ˣ (ZMod 3) invHom (AddMonoidHom.id (ZMod 3))
        continuous_id (fun _ _ ↦ rfl) x ≠ x := by
  intro _ _ _ _ _ _ _ invHom
  let u2 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
  let c : Z1 (ZMod 7)ˣ (ZMod 3) :=
    ⟨fun g ↦ Multiplicative.toAdd (zmod7UnitsToZMod3 g),
      mem_Z1_iff.mpr ⟨continuous_of_discreteTopology, fun a b ↦ by
        change Multiplicative.toAdd (zmod7UnitsToZMod3 (a * b)) =
          Multiplicative.toAdd (zmod7UnitsToZMod3 b) + Multiplicative.toAdd (zmod7UnitsToZMod3 a)
        rw [map_mul, toAdd_mul, add_comm]⟩⟩
  let x : H1 (ZMod 7)ˣ (ZMod 3) := H1pi (ZMod 7)ˣ (ZMod 3) c
  have hB1 : B1 (ZMod 7)ˣ (ZMod 3) = ⊥ := B1_eq_bot_of_smul_eq_self (fun _ _ ↦ rfl)
  have hc2 : (c : (ZMod 7)ˣ → ZMod 3) u2 = 1 := by decide
  have hx_ne : x ≠ 0 := by
    intro h0; change (c : H1 (ZMod 7)ˣ (ZMod 3)) = 0 at h0
    rw [H1pi_eq_zero_iff, hB1, AddSubgroup.mem_bot] at h0
    have hval := congrFun h0 u2; rw [hc2] at hval; exact (by decide : (1 : ZMod 3) ≠ 0) hval
  have hneg : explicitMap1 (ZMod 7)ˣ (ZMod 3) (ZMod 7)ˣ (ZMod 3) invHom
      (AddMonoidHom.id (ZMod 3)) continuous_id (fun _ _ ↦ rfl) x = -x := by
    change explicitMap1 (ZMod 7)ˣ (ZMod 3) (ZMod 7)ˣ (ZMod 3) invHom
      (AddMonoidHom.id (ZMod 3)) continuous_id (fun _ _ ↦ rfl) (c : H1 (ZMod 7)ˣ (ZMod 3)) =
      ((-c : Z1 (ZMod 7)ˣ (ZMod 3)) : H1 (ZMod 7)ˣ (ZMod 3))
    rw [explicitMap1_mk]
    refine congrArg (H1pi (ZMod 7)ˣ (ZMod 3)) (Subtype.ext (funext fun g ↦ ?_))
    rw [cocyclesMap1_apply]
    change Multiplicative.toAdd (zmod7UnitsToZMod3 g⁻¹) =
      -(Multiplicative.toAdd (zmod7UnitsToZMod3 g))
    rw [map_inv, toAdd_inv]
  refine ⟨x, hx_ne, hneg, ?_⟩
  rw [hneg]; intro heq
  have h2x : x + x = 0 := (congrArg (· + x) heq.symm).trans (neg_add_cancel x)
  have h2c : ((c + c : Z1 (ZMod 7)ˣ (ZMod 3)) : (ZMod 7)ˣ → ZMod 3) = 0 := by
    have h0 : ((c + c : Z1 (ZMod 7)ˣ (ZMod 3)) : H1 (ZMod 7)ˣ (ZMod 3)) = 0 := by
      rw [QuotientAddGroup.mk_add]; exact h2x
    rwa [H1pi_eq_zero_iff, hB1, AddSubgroup.mem_bot] at h0
  have hval := congrFun h2c u2
  change (c : (ZMod 7)ˣ → ZMod 3) u2 + (c : (ZMod 7)ˣ → ZMod 3) u2 = 0 at hval
  rw [hc2] at hval; exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hval

/-- **Sharpness Counterexample #2 (Outer Automorphism Acts Nontrivially on Algebraic
`FirstCohomology`)**:
the same outer inversion `g ↦ g⁻¹` on `(ZMod 7)ˣ` acts as `-1 ≠ 1` on a nonzero class in
`NumberTheory.FirstCohomology ((ZMod 7)ˣ) (ZMod 3)`. -/
theorem sharpness_outer_inversion_nontrivial_on_firstCohomology :
    let _ : DistribMulAction (ZMod 7)ˣ (ZMod 3) :=
      { smul := fun _ m ↦ m, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
        smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
    let _ : SMulCommClass (ZMod 7)ˣ (ZMod 3) (ZMod 3) := ⟨fun _ _ _ ↦ rfl⟩
    let invHom : (ZMod 7)ˣ →* (ZMod 7)ˣ :=
      { toFun := fun g ↦ g⁻¹, map_one' := inv_one, map_mul' := fun a b ↦ mul_inv a b }
    ∃ x : NumberTheory.FirstCohomology (ZMod 7)ˣ (ZMod 3),
      x ≠ 0 ∧
      firstCohomologyMapLinear (ZMod 3) invHom LinearMap.id (fun _ _ ↦ rfl) x = -x ∧
      firstCohomologyMapLinear (ZMod 3) invHom LinearMap.id (fun _ _ ↦ rfl) x ≠ x := by
  intro _ _ invHom
  let u2 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
  let c : NumberTheory.oneCocycleSubmodule (ZMod 3) (ZMod 7)ˣ (ZMod 3) :=
    ⟨fun g ↦ Multiplicative.toAdd (zmod7UnitsToZMod3 g), fun a b ↦ by
      change Multiplicative.toAdd (zmod7UnitsToZMod3 (a * b)) =
        Multiplicative.toAdd (zmod7UnitsToZMod3 a) + Multiplicative.toAdd (zmod7UnitsToZMod3 b)
      rw [map_mul, toAdd_mul]⟩
  let x : NumberTheory.FirstCohomology (ZMod 7)ˣ (ZMod 3) :=
    NumberTheory.firstCohomologyLinearMk (ZMod 3) (ZMod 7)ˣ (ZMod 3) c
  have hB1 : NumberTheory.oneCoboundaryAddSubgroup (ZMod 7)ˣ (ZMod 3) = ⊥ :=
    NumberTheory.oneCoboundaryAddSubgroup_eq_bot_of_smul_eq_self (fun _ _ ↦ rfl)
  have hc2 : c.1 u2 = 1 := by decide
  have hx_ne : x ≠ 0 := by
    intro h0; dsimp only [x] at h0
    rw [NumberTheory.firstCohomologyLinearMk_apply, NumberTheory.firstCohomologyMk_eq_zero_iff,
      hB1, AddSubgroup.mem_bot] at h0
    have hval := congrFun h0 u2; rw [hc2] at hval; exact (by decide : (1 : ZMod 3) ≠ 0) hval
  have hneg : firstCohomologyMapLinear (ZMod 3) invHom LinearMap.id (fun _ _ ↦ rfl) x = -x := by
    rw [firstCohomologyMapLinear_apply_mk, ← map_neg]
    refine congrArg (NumberTheory.firstCohomologyLinearMk (ZMod 3) (ZMod 7)ˣ (ZMod 3))
      (Subtype.ext (funext fun g ↦ ?_))
    rw [cocyclePullbackLinearMap_apply]
    change Multiplicative.toAdd (zmod7UnitsToZMod3 g⁻¹) =
      -(Multiplicative.toAdd (zmod7UnitsToZMod3 g))
    rw [map_inv, toAdd_inv]
  refine ⟨x, hx_ne, hneg, ?_⟩
  rw [hneg]; intro heq
  have h2x : x + x = 0 := (congrArg (· + x) heq.symm).trans (neg_add_cancel x)
  have h2c : ((c + c : NumberTheory.oneCocycleSubmodule (ZMod 3) (ZMod 7)ˣ (ZMod 3)).1) = 0 := by
    have h0 : NumberTheory.firstCohomologyLinearMk (ZMod 3) (ZMod 7)ˣ (ZMod 3) (c + c) = 0 := by
      rw [map_add]; exact h2x
    rwa [NumberTheory.firstCohomologyLinearMk_apply, NumberTheory.firstCohomologyMk_eq_zero_iff,
      hB1, AddSubgroup.mem_bot] at h0
  have hval := congrFun h2c u2
  change c.1 u2 + c.1 u2 = 0 at hval
  rw [hc2] at hval; exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hval

/-- **Sharpness Counterexample #3 (Failure of Projective Intertwiner Uniqueness Without
`HasScalarCentralizer`)**:
for `1 : Multiplicative ℤ →* GL (Fin 2) ℚ`, the non-scalar matrix `rot90GL ℚ` intertwines `1` with
itself, refuting scalar uniqueness when `HasScalarCentralizer` fails. -/
theorem sharpness_nonscalar_centralizer_fails_projective_uniqueness :
    let ρ₀ : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) ℚ := 1
    (∀ g : Multiplicative ℤ, rot90GL ℚ * ρ₀ g * (rot90GL ℚ)⁻¹ = ρ₀ g) ∧
      ¬ ∃ u : ℚˣ, rot90GL ℚ = GeneralLinearGroup.scalar (Fin 2) u := by
  intro ρ₀
  refine ⟨fun _ ↦ by simp [ρ₀], ?_⟩
  rintro ⟨u, hu⟩
  have h01 := congrArg (fun M : GeneralLinearGroup (Fin 2) ℚ ↦ (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1)
    hu
  have hrot : (rot90GL ℚ : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = -1 := rfl
  rw [hrot, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h01
  simp at h01

/-- **Sharpness Counterexample #4 (Failure of `±1` Polarized Rigidity Without an Odd Element)**:
for the purely even dihedral representation `r₀ := CHTGroup.ofGL.comp (dihedralGLRep ℚ)`,
`evenRep r₀` has scalar centralizer yet `CHTGroup.ofGL (scalar (Fin 2) 2)` centralizes `r₀` with
`scalar (Fin 2) 2 ≠ ±1`, proving the odd-parity hypothesis in
`polarized_intertwiner_pm_one_of_hasScalarCentralizer` is sharp. -/
theorem sharpness_purely_even_fails_pm_one_rigidity :
    let r₀ : DihedralGroup 0 →* CHTGroup (Fin 2) ℚ := CHTGroup.ofGL.comp (dihedralGLRep ℚ)
    let C : GeneralLinearGroup (Fin 2) ℚ :=
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 2 two_ne_zero)
    (∀ d : DihedralGroup 0, CHTGroup.ofGL C * r₀ d * (CHTGroup.ofGL C)⁻¹ = r₀ d) ∧
      C ≠ 1 ∧ C ≠ -1 := by
  intro r₀ C
  refine ⟨fun d ↦ ?_, fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · change CHTGroup.ofGL C * CHTGroup.ofGL (dihedralGLRep ℚ d) * (CHTGroup.ofGL C)⁻¹ =
      CHTGroup.ofGL (dihedralGLRep ℚ d)
    rw [← map_inv CHTGroup.ofGL, ← map_mul CHTGroup.ofGL, ← map_mul CHTGroup.ofGL,
      GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]
  · have h00 := congrArg (fun M : GeneralLinearGroup (Fin 2) ℚ ↦ (M : Matrix (Fin 2) (Fin 2) ℚ) 0 0)
      h1
    simp [C, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h00
  · have h00 := congrArg (fun M : GeneralLinearGroup (Fin 2) ℚ ↦ (M : Matrix (Fin 2) (Fin 2) ℚ) 0 0)
      hm1
    simp [C, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h00
    norm_num at h00

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching
