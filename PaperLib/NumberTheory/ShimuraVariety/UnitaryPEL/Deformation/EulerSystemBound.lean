module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transitivity
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.KolyvaginDerivative
public import PaperLib.NumberTheory.Iwasawa.KolyvaginCohomologySystem.LocalSingularDual
public import PaperLib.NumberTheory.Selmer.Duality

import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Length

/-!
# CM-Field Euler Systems, Local--Global Cohomology Localization, and Selmer Annihilation Bounds

Textbook theory of Euler systems for conjugate-self-dual Galois representations over CM fields
(Rubin 2000, Mazur--Rubin 2004, Bellaïche--Chenevier 2009, Skinner--Urban 2014,
Liu--Tian--Xiao--Zhang--Zhu 2022), proved under standard Lean axioms:
(1) continuous `O`-scalar action `cmCoeffSmul` on `H¹(G, M)`, open normal finite-index abelian
prime towers `CmAbelianExtensionTower` with complex conjugation, `cmTowerRes`/`cmTowerCor`,
Frobenius Euler factor operators, `CmEulerClasses` iterated norm relation and base collapse,
`mapCoeff`, and complex conjugation `cmConjH1`;
(2) canonical `O`-linear localization `localResH1` bridging `SelmerStructure` to `selmerModule`,
`cmUnramifiedLocalCond`, and `cmConjugateSelfDual_reciprocity_transfer`;
(3) finite-level dual Selmer annihilation, `d`-generator length bounds, odd-characteristic
involution splitting `M = M⁺ ⊕ M⁻`, `ℤ_[ℓ]` synthesis, and concrete non-degenerate witnesses.

## References

* K. Rubin, *Euler Systems*, Ann. of Math. Stud. **147**, Princeton Univ. Press (2000), Ch. II--V,
  ISBN 978-0-691-05076-8, MR1749177.
* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. **168** (2004), no. 799,
  doi:10.1090/memo/0799, MR2031496.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), doi:10.24033/ast.782, MR2581036.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Invent. Math.
  **195** (2014), no. 1, 1--277, doi:10.1007/s00222-013-0448-1, MR3148103.
* Y. Liu, Y. Tian, L. Xiao, W. Zhang, and X. Zhu, *On the Beilinson--Bloch--Kato conjecture for
  Rankin--Selberg motives*, Invent. Math. **228** (2022), no. 1, 107--375,
  doi:10.1007/s00222-021-01088-4, MR4392458.
-/

public section

noncomputable section

namespace PaperLib.EulerSystemBound

open IsLocalRing Module _root_.NumberTheory Submodule TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.KatoSelmer
open scoped Pointwise Polynomial

/-! ### Section 1: Continuous `H¹` Coefficient Action and CM-Field Abelian Prime Towers -/

section CoeffAction

variable {O : Type*} [Ring O]
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  [Module O M] [SMulCommClass G O M] [ContinuousConstSMul O M]

private def cmCoeffHom (a : O) : M →+[G] M where
  toFun := (a • ·)
  map_zero' := smul_zero a
  map_add' := smul_add a
  map_smul' g m := (smul_comm g a m).symm

omit [TopologicalSpace G] [IsTopologicalAddGroup M] [ContinuousSMul G M] in
private lemma continuous_cmCoeffHom (a : O) : Continuous (cmCoeffHom (G := G) (M := M) a) :=
  continuous_const_smul a

/-- Continuous `O`-scalar action on `TauCeti.ContCohomology.H1 G M`. -/
def cmCoeffSmul (a : O) : H1 G M →+ H1 G M :=
  explicitCoeff1 G M (cmCoeffHom a) (continuous_cmCoeffHom a)

omit [Group G] [TopologicalSpace G] [IsTopologicalAddGroup M] [DistribMulAction G M]
  [ContinuousSMul G M] [SMulCommClass G O M] in
private lemma cmCoeffSmul_cont (a : O) : Continuous (DistribSMul.toAddMonoidHom M a) :=
  continuous_const_smul a

private lemma cmCoeffSmul_eq_explicitMap1 (a : O) :
    cmCoeffSmul (G := G) (M := M) a =
      explicitMap1 G M G M (ContinuousMonoidHom.id G) (DistribSMul.toAddMonoidHom M a)
        (cmCoeffSmul_cont a) (fun g m ↦ (smul_comm g a m).symm) := by
  rw [cmCoeffSmul, explicitCoeff1_eq_explicitMap1]
  exact explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl (AddMonoidHom.ext fun _ ↦ rfl)

@[simp]
lemma cmCoeffSmul_zero (x : H1 G M) : cmCoeffSmul (0 : O) x = 0 :=
  DFunLike.congr_fun (explicitCoeff1_eq_zero G M (cmCoeffHom (0 : O))
    (continuous_cmCoeffHom (0 : O)) (fun m ↦ zero_smul O m)) x

@[simp]
lemma cmCoeffSmul_one (x : H1 G M) : cmCoeffSmul (1 : O) x = x := by
  rw [cmCoeffSmul_eq_explicitMap1]
  have h := explicitMap1_congr_of_eq G M G M (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G)
    (DistribSMul.toAddMonoidHom M (1 : O)) (AddMonoidHom.id M)
    (hf := cmCoeffSmul_cont (1 : O)) (hq := continuous_id)
    (hφ := fun g m ↦ (smul_comm g (1 : O) m).symm) (hψ := fun _ _ ↦ rfl)
    rfl (AddMonoidHom.ext fun m ↦ one_smul O m)
  rw [h, explicitMap1_id G M]; rfl

@[simp]
lemma cmCoeffSmul_mul (a b : O) (x : H1 G M) :
    cmCoeffSmul (a * b) x = cmCoeffSmul a (cmCoeffSmul b x) := by
  rw [cmCoeffSmul_eq_explicitMap1, cmCoeffSmul_eq_explicitMap1, cmCoeffSmul_eq_explicitMap1,
    ← AddMonoidHom.comp_apply,
    ← explicitMap1_comp G M G M (ContinuousMonoidHom.id G) (DistribSMul.toAddMonoidHom M b)
      (cmCoeffSmul_cont b) (fun g m ↦ (smul_comm g b m).symm) G M (ContinuousMonoidHom.id G)
      (DistribSMul.toAddMonoidHom M a) (cmCoeffSmul_cont a) (fun g m ↦ (smul_comm g a m).symm)]
  exact DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _
    (ContinuousMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext fun m ↦ mul_smul a b m)) x

lemma cmCoeffSmul_add (a b : O) (x : H1 G M) :
    cmCoeffSmul (a + b) x = cmCoeffSmul a x + cmCoeffSmul b x :=
  DFunLike.congr_fun (explicitCoeff1_eq_add G M (cmCoeffHom a) (cmCoeffHom b)
    (cmCoeffHom (a + b)) (continuous_cmCoeffHom a) (continuous_cmCoeffHom b)
    (continuous_cmCoeffHom (a + b)) (fun m ↦ add_smul a b m)) x

/-- Naturality of `cmCoeffSmul` with respect to any `O`-linear compatible pair `explicitMap1`. -/
theorem explicitMap1_cmCoeffSmul {H : Type*} [Group H] [TopologicalSpace H]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N] [Module O N] [SMulCommClass H O N]
    [ContinuousConstSMul O N] (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hO : ∀ (a : O) (m : M), f (a • m) = a • f m) (a : O) (x : H1 G M) :
    explicitMap1 G M H N φ f hf hequiv (cmCoeffSmul a x) =
      cmCoeffSmul a (explicitMap1 G M H N φ f hf hequiv x) := by
  rw [cmCoeffSmul_eq_explicitMap1, cmCoeffSmul_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq G M G M (ContinuousMonoidHom.id G)
    (DistribSMul.toAddMonoidHom M a) (cmCoeffSmul_cont a) (fun g m ↦ (smul_comm g a m).symm)
    H N φ f hf hequiv φ f hf hequiv (ContinuousMonoidHom.id H)
    (DistribSMul.toAddMonoidHom N a) (cmCoeffSmul_cont a) (fun h n ↦ (smul_comm h a n).symm)
    (ContinuousMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext fun m ↦ hO a m) x

/-- Conjugation by `g : G` on `H¹(N, M)` commutes with `cmCoeffSmul`. -/
theorem explicitConj1_cmCoeffSmul [SeparatelyContinuousMul G]
    (N : Subgroup G) [N.Normal] (g : G) (a : O) (x : H1 N M) :
    explicitConj1 N g (cmCoeffSmul a x) = cmCoeffSmul a (explicitConj1 N g x) := by
  have h := explicitCoeff1_smul_of_map_smul N (cmCoeffHom (G := N) a)
    (continuous_cmCoeffHom a) g 1 (fun m ↦ by simp only [one_smul]; exact (smul_comm g a m).symm) x
  simpa only [one_smul, cmCoeffSmul, explicitConj1_apply_eq_smul] using h.symm

lemma smul_cmCoeffSmul [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal] (g : G) (a : O)
    (x : H1 N M) : g • cmCoeffSmul a x = cmCoeffSmul a (g • x) :=
  explicitConj1_cmCoeffSmul N g a x

/-- Scoped `O`-module structure on continuous cohomology `H¹(G, M)` induced by `cmCoeffSmul`. -/
scoped instance instModuleH1 : Module O (H1 G M) where
  smul a x := cmCoeffSmul a x
  one_smul := cmCoeffSmul_one
  mul_smul := cmCoeffSmul_mul
  smul_zero a := map_zero (cmCoeffSmul a)
  smul_add a := map_add (cmCoeffSmul a)
  add_smul := cmCoeffSmul_add
  zero_smul := cmCoeffSmul_zero

end CoeffAction

/-- A **CM-Field Abelian Prime Tower** of open normal finite-index subgroups `U(S) ◁ G` indexed by
finite prime sets `S : Finset Q`, equipped with a continuous involutive complex-conjugation
automorphism `conjAut : G ≃ₜ* G` and prime-conjugation involution `conjPrime : Q ≃ Q` satisfying
`g ∈ U(S) ↔ conjAut g ∈ U(Sᶜ)`. -/
structure CmAbelianExtensionTower (G : Type*) [Group G] [TopologicalSpace G] (Q : Type*) where
  /-- The open normal subgroup `U(S) ≤ G` fixing the finite abelian extension `E[S]/E`. -/
  subgroup : Finset Q → Subgroup G
  /-- Every subgroup in the tower is normal in `G`. -/
  normal : ∀ S, (subgroup S).Normal
  /-- Every subgroup in the tower is open in `G`. -/
  isOpen : ∀ S, IsOpen (subgroup S : Set G)
  /-- Every subgroup in the tower has finite index in `G`. -/
  finiteIndex : ∀ S, (subgroup S).FiniteIndex
  /-- The empty prime set corresponds to the CM base field (`U(∅) = ⊤`). -/
  base_eq_top : subgroup ∅ = ⊤
  /-- Enlarging the ramification set shrinks the fixing subgroup (`S₁ ⊆ S₂ → U(S₂) ≤ U(S₁)`). -/
  antitone : ∀ {S₁ S₂ : Finset Q}, S₁ ⊆ S₂ → subgroup S₂ ≤ subgroup S₁
  /-- Every Galois group `G / U(S)` is abelian. -/
  abelian : ∀ (S : Finset Q) (g h : G), g * h * g⁻¹ * h⁻¹ ∈ subgroup S
  /-- Complex conjugation automorphism `c ∈ Gal(E/E⁺)` acting continuously on `G = Gal(Ē/E)`. -/
  conjAut : G ≃ₜ* G
  /-- Involutivity of complex conjugation on `G`. -/
  conjAut_involutive : ∀ g : G, conjAut (conjAut g) = g
  /-- Complex conjugation action on the prime index set `Q` (`q ↦ qᶜ`). -/
  conjPrime : Q ≃ Q
  /-- Involutivity of complex conjugation on `Q`. -/
  conjPrime_involutive : ∀ q : Q, conjPrime (conjPrime q) = q
  /-- Complex-conjugation equivariance of the abelian extension tower:
  `g ∈ U(S) ↔ conjAut g ∈ U(Sᶜ)`. -/
  conj_stable : ∀ (S : Finset Q) (g : G),
    g ∈ subgroup S ↔ conjAut g ∈ subgroup (S.map conjPrime.toEmbedding)

namespace CmAbelianExtensionTower

variable {G : Type*} [Group G] [TopologicalSpace G] {Q : Type*}
variable (tower : CmAbelianExtensionTower G Q)

instance instNormal (S : Finset Q) : (tower.subgroup S).Normal := tower.normal S

instance instFiniteIndex (S : Finset Q) : (tower.subgroup S).FiniteIndex := tower.finiteIndex S

/-- Relative subgroup `U(S₂)` inside `U(S₁)` for `S₁ ⊆ S₂`. -/
abbrev relSubgroup {S₁ S₂ : Finset Q} (_h : S₁ ⊆ S₂) : Subgroup (tower.subgroup S₁) :=
  (tower.subgroup S₂).subgroupOf (tower.subgroup S₁)

instance relSubgroup_normal {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) : (tower.relSubgroup h).Normal :=
  let _ := tower.normal S₂; inferInstanceAs ((tower.subgroup S₂).subgroupOf _).Normal

lemma relSubgroup_isOpen {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    IsOpen ((tower.relSubgroup h : Subgroup (tower.subgroup S₁)) : Set (tower.subgroup S₁)) :=
  Subgroup.subgroupOf_isOpen (tower.subgroup S₁) (tower.subgroup S₂) (tower.isOpen S₂)

instance relSubgroup_finiteIndex {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    (tower.relSubgroup h).FiniteIndex :=
  let _ := tower.finiteIndex S₂; inferInstanceAs ((tower.subgroup S₂).subgroupOf _).FiniteIndex

private lemma cmSubgroupInclusion_smul {T : Type*} [AddCommGroup T] [DistribMulAction G T]
    {H S : Subgroup G} (h : H ≤ S) (x : H) (m : T) :
    (AddMonoidHom.id T) (TauCeti.ContinuousMonoidHom.subgroupInclusion h x • m) =
      x • (AddMonoidHom.id T) m :=
  rfl

private def cmSubgroupOfMap {T : Type*} [AddCommGroup T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] [DistribMulAction G T] [ContinuousSMul G T]
    {U V : Subgroup G} (hVU : V ≤ U) : H1 V T →+ H1 (V.subgroupOf U) T :=
  explicitMap1 V T (V.subgroupOf U) T
    (Subgroup.subgroupOfContinuousMulEquivOfLe hVU : V.subgroupOf U →ₜ* V)
    (AddMonoidHom.id T) continuous_id
    (by
      simpa only [AddMonoidHom.id_apply, ContinuousMonoidHom.coe_coe, MonoidHom.coe_ofClass] using
        Subgroup.subgroupOfContinuousMulEquivOfLe_smul (M := T) hVU)

private lemma cmExplicitCor1Le_eq_comp [IsTopologicalGroup G]
    {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [DistribMulAction G T] [ContinuousSMul G T]
    (U V : Subgroup G) (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex]
    (hV : IsOpen ((V.subgroupOf U : Subgroup U) : Set U)) (x : H1 V T) :
    explicitCor1Le G T U V hVU hV x =
      explicitCor1 U T (V.subgroupOf U) hV (cmSubgroupOfMap hVU x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ f => rw [explicitCor1Le_mk, cmSubgroupOfMap, explicitMap1_mk, explicitCor1_mk]

private lemma cmExplicitCor1_equiv [SeparatelyContinuousMul G]
    {H : Type*} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] [DistribMulAction H M] [ContinuousSMul H M]
    (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (V : Subgroup H) [V.FiniteIndex] (hV : IsOpen (V : Set H))
    (e : H ≃ₜ* G) (heU : ∀ h : H, h ∈ V ↔ e h ∈ U)
    (f : M →+ M) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f ((e : H →ₜ* G) h • m) = h • f m)
    (eUV : V →ₜ* U) (heUV : ∀ v : V, (eUV v : G) = e (v : H)) (x : H1 U M) :
    explicitMap1 G M H M (e : H →ₜ* G) f hf hequiv (explicitCor1 G M U hU x) =
      explicitCor1 H M V hV
        (explicitMap1 U M V M eUV f hf
          (fun v m ↦ by
            change f ((eUV v : G) • m) = (v : H) • f m
            rw [heUV v]
            exact hequiv (v : H) m) x) := by
  let E : H ⧸ V ≃ G ⧸ U := Quotient.congr e.toEquiv fun a b ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change a⁻¹ * b ∈ V ↔ (e a)⁻¹ * e b ∈ U
    rw [heU, map_mul, map_inv]
  have hE (h : H) : E (QuotientGroup.mk h) = QuotientGroup.mk (e h) := rfl
  let tH : H ⧸ V → H := Quotient.out
  let tG : G ⧸ U → G := fun q ↦ e (tH (E.symm q))
  have htG (q : G ⧸ U) : (QuotientGroup.mk (tG q) : G ⧸ U) = q := by
    change QuotientGroup.mk (e (tH (E.symm q))) = q
    rw [← hE, QuotientGroup.out_eq', Equiv.apply_symm_apply]
  let _ : Fintype (G ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  let _ : Fintype (H ⧸ V) := Subgroup.fintypeQuotientOfFiniteIndex
  rw [explicitCor1_eq_transversal G M U tG htG hU]
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitCor1Transversal_mk, explicitMap1_mk, explicitMap1_mk, explicitCor1_mk]
    refine congrArg (fun z : TauCeti.ContCohomology.Z1 H M ↦ (z : H1 H M))
      (Subtype.ext (funext fun γ ↦ ?_))
    rw [cocyclesMap1_apply, coe_cocyclesCor1, coe_cocyclesCor1, cochainsCor1_apply,
      cochainsCor1_apply, map_sum]
    refine Fintype.sum_equiv E.symm _ _ fun q ↦ ?_
    rw [cocyclesMap1_apply]
    have hsmul : E.symm ((e γ)⁻¹ • q) = γ⁻¹ • E.symm q := by
      apply E.injective; rw [Equiv.apply_symm_apply]
      obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (E.symm q)
      have hq : q = QuotientGroup.mk (e h) := ((Equiv.symm_apply_eq E).mp hh.symm).trans (hE h)
      rw [← hh, hq]; change (e γ)⁻¹ • QuotientGroup.mk (e h) = E (QuotientGroup.mk (γ⁻¹ * h))
      rw [hE, map_mul, map_inv]; rfl
    have heq_word :
        (⟨TauCeti.lWord U tG q (e γ), TauCeti.lWord_mem U tG htG q (e γ)⟩ : U) =
          eUV ⟨TauCeti.lWord V tH (E.symm q) γ,
            TauCeti.lWord_mem V tH Quotient.out_eq (E.symm q) γ⟩ := by
      apply Subtype.ext; rw [heUV]; dsimp only
      rw [TauCeti.lWord_def, TauCeti.lWord_def]; simp only [tG, hsmul, map_mul, map_inv]
    change f (tG q • (c : U → M) ⟨TauCeti.lWord U tG q (e γ), _⟩) =
      tH (E.symm q) • f ((c : U → M) (eUV ⟨TauCeti.lWord V tH (E.symm q) γ, _⟩))
    rw [heq_word]; exact hequiv (tH (E.symm q)) _

section CohomologyOps

variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]

/-- Restriction homomorphism along an inclusion `S₁ ⊆ S₂` in a `CmAbelianExtensionTower`. -/
def cmTowerRes {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    H1 (tower.subgroup S₁) T →+ H1 (tower.subgroup S₂) T :=
  explicitMap1 (tower.subgroup S₁) T (tower.subgroup S₂) T
    (TauCeti.ContinuousMonoidHom.subgroupInclusion (tower.antitone h))
    (AddMonoidHom.id T) continuous_id (cmSubgroupInclusion_smul (tower.antitone h))

@[simp]
lemma cmTowerRes_refl (S : Finset Q) :
    tower.cmTowerRes (T := T) (Finset.Subset.refl S) = AddMonoidHom.id _ := by
  rw [cmTowerRes]
  refine (explicitMap1_congr_of_eq (tower.subgroup S) T (tower.subgroup S) T
    (TauCeti.ContinuousMonoidHom.subgroupInclusion (tower.antitone (Finset.Subset.refl S)))
    (ContinuousMonoidHom.id (tower.subgroup S)) (AddMonoidHom.id T) (AddMonoidHom.id T)
    (hf := continuous_id) (hq := continuous_id)
    (hφ := cmSubgroupInclusion_smul (tower.antitone (Finset.Subset.refl S)))
    (hψ := fun _ _ ↦ rfl)
    (TauCeti.ContinuousMonoidHom.subgroupInclusion_refl (tower.subgroup S)) rfl).trans ?_
  exact explicitMap1_id _ _ (fun _ _ ↦ rfl)

lemma cmTowerRes_trans {S₁ S₂ S₃ : Finset Q} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    (tower.cmTowerRes (T := T) h₂₃).comp (tower.cmTowerRes h₁₂) =
      tower.cmTowerRes (h₁₂.trans h₂₃) := by
  rw [cmTowerRes, cmTowerRes, cmTowerRes,
    ← explicitMap1_comp (tower.subgroup S₁) T (tower.subgroup S₂) T _ _ _ _ (tower.subgroup S₃) T]
  exact explicitMap1_congr_of_eq _ _ _ _ _ _ _ _
    (TauCeti.ContinuousMonoidHom.subgroupInclusion_comp_subgroupInclusion
      (tower.antitone h₂₃) (tower.antitone h₁₂)) rfl

/-- Corestriction homomorphism along `S₁ ⊆ S₂` in a `CmAbelianExtensionTower`. -/
def cmTowerCor [IsTopologicalGroup G] {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    H1 (tower.subgroup S₂) T →+ H1 (tower.subgroup S₁) T :=
  explicitCor1Le G T (tower.subgroup S₁) (tower.subgroup S₂) (tower.antitone h)
    (Subgroup.subgroupOf_isOpen (tower.subgroup S₁) (tower.subgroup S₂) (tower.isOpen S₂))

/-- **`cor ∘ res = [U(S₁) : U(S₂)] • id`** on `H¹(U(S₁), T)`. -/
theorem cmTowerCor_comp_cmTowerRes [IsTopologicalGroup G] {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂)
    (x : H1 (tower.subgroup S₁) T) :
    tower.cmTowerCor h (tower.cmTowerRes h x) =
      (tower.subgroup S₂).relIndex (tower.subgroup S₁) • x := by
  let U := tower.subgroup S₁
  let V := tower.subgroup S₂
  have hVU : V ≤ U := tower.antitone h
  have hres : cmSubgroupOfMap hVU (tower.cmTowerRes h x) = explicitRes1 U T (V.subgroupOf U) x := by
    rw [explicitRes1_eq_explicitMap1, cmTowerRes, cmSubgroupOfMap, ← AddMonoidHom.comp_apply,
      ← explicitMap1_comp U T V T _ _ _ _ (V.subgroupOf U) T]
    exact DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun _ ↦ rfl) rfl) x
  rw [cmTowerCor, cmExplicitCor1Le_eq_comp, hres, explicitCor1_comp_res1, Subgroup.relIndex]

@[simp]
lemma cmTowerCor_refl [IsTopologicalGroup G] (S : Finset Q) :
    tower.cmTowerCor (T := T) (Finset.Subset.refl S) = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun x ↦ by
    have h := tower.cmTowerCor_comp_cmTowerRes (T := T) (Finset.Subset.refl S) x
    rw [tower.cmTowerRes_refl, AddMonoidHom.id_apply, Subgroup.relIndex_self, one_smul] at h
    exact h

/-- Transitivity of corestriction along `S₁ ⊆ S₂ ⊆ S₃`. -/
theorem cmTowerCor_trans [IsTopologicalGroup G] {S₁ S₂ S₃ : Finset Q}
    (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    (tower.cmTowerCor (T := T) h₁₂).comp (tower.cmTowerCor h₂₃) =
      tower.cmTowerCor (h₁₂.trans h₂₃) := by
  let U := tower.subgroup S₁; let V := tower.subgroup S₂; let W := tower.subgroup S₃
  have hVU : V ≤ U := tower.antitone h₁₂
  have hWV : W ≤ V := tower.antitone h₂₃
  have hWU : W ≤ U := tower.antitone (h₁₂.trans h₂₃)
  let V' : Subgroup U := V.subgroupOf U; let W' : Subgroup U := W.subgroupOf U
  have hW'V' : W' ≤ V' := fun _ hu ↦ hWV hu
  have hV'open : IsOpen (V' : Set U) := tower.relSubgroup_isOpen h₁₂
  have hW'open : IsOpen (W' : Set U) := tower.relSubgroup_isOpen (h₁₂.trans h₂₃)
  have _ : V'.FiniteIndex := tower.relSubgroup_finiteIndex h₁₂
  have _ : W'.FiniteIndex := tower.relSubgroup_finiteIndex (h₁₂.trans h₂₃)
  have _ : (W.subgroupOf V).FiniteIndex := tower.relSubgroup_finiteIndex h₂₃
  have _ : (W'.subgroupOf V').FiniteIndex :=
    ⟨(Subgroup.relIndex_subgroupOf hVU).trans_ne Subgroup.FiniteIndex.index_ne_zero⟩
  have htrans := explicitCor1_trans U T V' W' hW'V' hV'open hW'open
  refine AddMonoidHom.ext fun x ↦ ?_
  change tower.cmTowerCor h₁₂ (tower.cmTowerCor h₂₃ x) = tower.cmTowerCor (h₁₂.trans h₂₃) x
  rw [cmTowerCor, cmTowerCor, cmTowerCor, cmExplicitCor1Le_eq_comp, cmExplicitCor1Le_eq_comp,
    cmExplicitCor1Le_eq_comp]
  let eV : V' ≃ₜ* V := Subgroup.subgroupOfContinuousMulEquivOfLe hVU
  let eSub : W'.subgroupOf V' →ₜ* W.subgroupOf V :=
    { toFun := fun w ↦ ⟨eV w.1, w.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      continuous_toFun := Continuous.subtype_mk (eV.continuous.comp continuous_subtype_val) _ }
  have hstep :
      cmSubgroupOfMap hVU (explicitCor1 V T (W.subgroupOf V) (tower.relSubgroup_isOpen h₂₃)
        (cmSubgroupOfMap hWV x)) =
      explicitCor1Le U T V' W' hW'V' (Subgroup.subgroupOf_isOpen V' W' hW'open)
        (cmSubgroupOfMap hWU x) := by
    rw [cmSubgroupOfMap, cmExplicitCor1_equiv (W.subgroupOf V)
      (tower.relSubgroup_isOpen h₂₃) (W'.subgroupOf V') (Subgroup.subgroupOf_isOpen V' W' hW'open)
      eV (fun _ ↦ Iff.rfl) (AddMonoidHom.id T) continuous_id
      (by
        simpa only [AddMonoidHom.id_apply, ContinuousMonoidHom.coe_coe,
          MonoidHom.coe_ofClass] using Subgroup.subgroupOfContinuousMulEquivOfLe_smul (M := T) hVU)
      eSub (fun _ ↦ rfl), cmExplicitCor1Le_eq_comp]
    congr 1
    induction x using QuotientAddGroup.induction_on with
    | _ c =>
      rw [cmSubgroupOfMap, cmSubgroupOfMap, cmSubgroupOfMap, explicitMap1_mk, explicitMap1_mk,
        explicitMap1_mk, explicitMap1_mk]
      exact congrArg (fun z : TauCeti.ContCohomology.Z1 (W'.subgroupOf V') T ↦
        (z : H1 (W'.subgroupOf V') T))
        (Subtype.ext (funext fun _ ↦ by simp only [cocyclesMap1_apply]; rfl))
  rw [hstep]
  exact (DFunLike.congr_fun htrans (cmSubgroupOfMap hWU x)).symm

/-- **Normal Trace Formula** `res ∘ cor = ∑_{u ∈ U(S₁)/U(S₂)} t(u) • x` on `H¹(U(S₂), T)`. -/
theorem cmTowerRes_comp_cmTowerCor_eq_sum [IsTopologicalGroup G] {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂)
    [Fintype (tower.subgroup S₁ ⧸ tower.relSubgroup h)]
    (t : tower.subgroup S₁ ⧸ tower.relSubgroup h → tower.subgroup S₁)
    (ht : ∀ u, (QuotientGroup.mk (t u) : tower.subgroup S₁ ⧸ tower.relSubgroup h) = u)
    (x : H1 (tower.subgroup S₂) T) :
    tower.cmTowerRes h (tower.cmTowerCor h x) =
      ∑ u : tower.subgroup S₁ ⧸ tower.relSubgroup h, (t u : G) • x := by
  let U := tower.subgroup S₁
  let V := tower.subgroup S₂
  have hVU : V ≤ U := tower.antitone h
  let V' : Subgroup U := tower.relSubgroup h
  have hV'open : IsOpen (V' : Set U) := tower.relSubgroup_isOpen h
  let _ : Fintype (U ⧸ V') := ‹_›
  rw [cmTowerCor, cmExplicitCor1Le_eq_comp]
  change tower.cmTowerRes h (explicitCor1 U T V' hV'open (cmSubgroupOfMap hVU x)) = _
  rw [explicitCor1_eq_transversal U T V' t ht hV'open]
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [cmSubgroupOfMap, explicitMap1_mk, explicitCor1Transversal_mk, cmTowerRes, explicitMap1_mk]
    have hcont : ∀ u : U ⧸ V', Continuous (DistribSMul.toAddMonoidHom T (t u : G)) :=
      fun u ↦ continuous_const_smul (t u : G)
    let conjC : (U ⧸ V') → TauCeti.ContCohomology.Z1 V T := fun u ↦
      cocyclesMap1 V T V T (V.inverseConjugationHom (t u : G))
        (DistribSMul.toAddMonoidHom T (t u : G)) (hcont u)
        (Subgroup.inverseConjugationHom_smul V (t u : G)) c
    have hsum : (∑ u : U ⧸ V', (t u : G) • (c : H1 V T)) =
        ((∑ u : U ⧸ V', conjC u : TauCeti.ContCohomology.Z1 V T) : H1 V T) := by
      let mkH1 : TauCeti.ContCohomology.Z1 V T →+ H1 V T :=
        QuotientAddGroup.mk' ((B1 V T).addSubgroupOf (TauCeti.ContCohomology.Z1 V T))
      have hterm : ∀ u : U ⧸ V', (t u : G) • (c : H1 V T) = mkH1 (conjC u) := fun u ↦ by
        rw [smul_mk]; rfl
      simp_rw [hterm]
      exact (map_sum mkH1 conjC Finset.univ).symm
    rw [hsum]
    refine congrArg (fun z : TauCeti.ContCohomology.Z1 V T ↦ (z : H1 V T))
      (Subtype.ext (funext fun v ↦ ?_))
    rw [cocyclesMap1_apply, AddMonoidHom.id_apply, coe_cocyclesCor1, cochainsCor1_apply]
    have hfin : ((∑ u : U ⧸ V', conjC u : TauCeti.ContCohomology.Z1 V T) : V → T) v =
        ∑ u : U ⧸ V', (conjC u : V → T) v := by
      let ev : TauCeti.ContCohomology.Z1 V T →+ T :=
        (Pi.evalAddMonoidHom (fun _ : V ↦ T) v).comp (TauCeti.ContCohomology.Z1 V T).subtype
      exact map_sum ev conjC Finset.univ
    rw [hfin, show @Finset.univ (U ⧸ V') Subgroup.fintypeQuotientOfFiniteIndex =
      @Finset.univ (U ⧸ V') ‹_› by congr 1; exact Subsingleton.elim _ _]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfix : (TauCeti.ContinuousMonoidHom.subgroupInclusion hVU v)⁻¹ • u = u := by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective u
      rw [show (TauCeti.ContinuousMonoidHom.subgroupInclusion hVU v)⁻¹ • QuotientGroup.mk w =
        QuotientGroup.mk ((TauCeti.ContinuousMonoidHom.subgroupInclusion hVU v)⁻¹ * w) from rfl,
        QuotientGroup.eq]
      change (((v : G)⁻¹ * (w : G))⁻¹ * (w : G)) ∈ V
      rw [mul_inv_rev, inv_inv]
      exact (tower.normal S₂).conj_mem' (v : G) v.2 (w : G)
    dsimp only [conjC]
    rw [cocyclesMap1_apply, cocyclesMap1_apply]
    simp only [AddMonoidHom.id_apply, DistribSMul.toAddMonoidHom_apply]
    congr 1; apply congrArg (c : V → T); apply Subtype.ext
    rw [Subgroup.inverseConjugationHom_apply]
    change ((TauCeti.lWord V' t u
      (TauCeti.ContinuousMonoidHom.subgroupInclusion hVU v) : U) : G) = _
    rw [TauCeti.lWord_def, hfix]; rfl

/-- Conjugation by `g : G` commutes with `cmTowerCor`. -/
theorem cmTowerCor_smul_conj [IsTopologicalGroup G] {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (g : G)
    (x : H1 (tower.subgroup S₂) T) :
    g • tower.cmTowerCor h x = tower.cmTowerCor h (g • x) := by
  let U := tower.subgroup S₁
  let V := tower.subgroup S₂
  let V' : Subgroup U := V.subgroupOf U
  let conjU : U ≃ₜ* U :=
    { toFun := Subgroup.inverseConjugationHom U g
      invFun := Subgroup.inverseConjugationHom U g⁻¹
      left_inv := fun u ↦ by ext; simp [Subgroup.inverseConjugationHom_apply]; group
      right_inv := fun u ↦ by ext; simp [Subgroup.inverseConjugationHom_apply]; group
      map_mul' := (Subgroup.inverseConjugationHom U g).map_mul'
      continuous_toFun := (Subgroup.inverseConjugationHom U g).continuous_toFun
      continuous_invFun := (Subgroup.inverseConjugationHom U g⁻¹).continuous_toFun }
  have hmem : ∀ u : U, u ∈ V' ↔ conjU u ∈ V' := fun u ↦ ⟨fun hu ↦ by
      change ((U.inverseConjugationHom g u : U) : G) ∈ V
      rw [Subgroup.inverseConjugationHom_apply]
      exact (tower.normal S₂).conj_mem' (u : G) hu g, fun hu ↦ by
      have hu' : ((U.inverseConjugationHom g u : U) : G) ∈ V := hu
      rw [Subgroup.inverseConjugationHom_apply] at hu'
      change (u : G) ∈ V
      simpa [mul_assoc] using (tower.normal S₂).conj_mem _ hu' g⟩
  let conjV' : V' →ₜ* V' :=
    { toFun := fun v ↦ ⟨conjU v.1, (hmem v.1).mp v.2⟩
      map_one' := by ext; simp [conjU]
      map_mul' := fun _ _ ↦ by ext; simp [conjU]; group
      continuous_toFun := Continuous.subtype_mk (conjU.continuous.comp continuous_subtype_val) _ }
  have hcontg : Continuous (DistribSMul.toAddMonoidHom T g) := continuous_const_smul g
  have hconjU_equiv : ∀ (u : U) (m : T),
      (DistribSMul.toAddMonoidHom T g) ((conjU : U →ₜ* U) u • m) =
        u • (DistribSMul.toAddMonoidHom T g) m := fun u m ↦
    Subgroup.inverseConjugationHom_smul U g u m
  have hconjU_eq : ∀ y : H1 U T, g • y =
      explicitMap1 U T U T (conjU : U →ₜ* U) (DistribSMul.toAddMonoidHom T g) hcontg
        hconjU_equiv y := fun y ↦ by
    induction y using QuotientAddGroup.induction_on with
    | _ c =>
      rw [smul_mk, explicitMap1_mk]
      exact congrArg (fun z : TauCeti.ContCohomology.Z1 U T ↦ (z : H1 U T))
        (Subtype.ext (funext fun _ ↦ rfl))
  rw [cmTowerCor, cmExplicitCor1Le_eq_comp, cmExplicitCor1Le_eq_comp, hconjU_eq,
    cmExplicitCor1_equiv V' (tower.relSubgroup_isOpen h) V' (tower.relSubgroup_isOpen h) conjU hmem
      (DistribSMul.toAddMonoidHom T g) hcontg hconjU_equiv conjV' (fun _ ↦ rfl)]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [cmSubgroupOfMap, explicitMap1_mk, smul_mk]
    refine congrArg (fun z : TauCeti.ContCohomology.Z1 V' T ↦ (z : H1 V' T))
      (Subtype.ext (funext fun v ↦ ?_))
    simp only [cocyclesMap1_apply, AddMonoidHom.id_apply, DistribSMul.toAddMonoidHom_apply,
      Subgroup.inverseConjugationHom_apply]
    congr 1; apply congrArg (c : V → T); ext
    change ((U.inverseConjugationHom g v.1 : U) : G) = _
    rw [Subgroup.inverseConjugationHom_apply]; rfl

/-- Conjugation by `g : G` commutes with `cmTowerRes`. -/
theorem cmTowerRes_smul_conj [SeparatelyContinuousMul G] {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (g : G)
    (x : H1 (tower.subgroup S₁) T) :
    tower.cmTowerRes h (g • x) = g • tower.cmTowerRes h x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [cmTowerRes, smul_mk, explicitMap1_mk, explicitMap1_mk, smul_mk]
    refine congrArg (fun z : TauCeti.ContCohomology.Z1 (tower.subgroup S₂) T ↦
        (z : H1 (tower.subgroup S₂) T)) (Subtype.ext (funext fun _ ↦ ?_))
    simp only [cocyclesMap1_apply, AddMonoidHom.id_apply, DistribSMul.toAddMonoidHom_apply,
      Subgroup.inverseConjugationHom_apply, TauCeti.ContinuousMonoidHom.subgroupInclusion_apply]
    rfl

/-- Abelianity of `G / U(S)` makes the `G`-conjugation actions on `H¹(U(S), T)` commute. -/
theorem smul_comm_of_abelian [SeparatelyContinuousMul G] (S : Finset Q) (g h : G)
    (x : H1 (tower.subgroup S) T) : g • (h • x) = h • (g • x) := by
  calc g • (h • x) = (g * h) • x := (mul_smul g h x).symm
    _ = ((g * h * g⁻¹ * h⁻¹) * (h * g)) • x := by group
    _ = (g * h * g⁻¹ * h⁻¹) • ((h * g) • x) := mul_smul _ _ x
    _ = (h * g) • x :=
        smul_eq_self_of_mem (tower.subgroup S) ⟨g * h * g⁻¹ * h⁻¹, tower.abelian S g h⟩ _
    _ = h • (g • x) := mul_smul h g x

/-- Naturality of `cmTowerCor` under continuous `G`-equivariant coefficient homomorphisms. -/
theorem cmTowerCor_explicitCoeff1 [IsTopologicalGroup G]
    {T' : Type*} [AddCommGroup T'] [TopologicalSpace T'] [IsTopologicalAddGroup T']
    [DistribMulAction G T'] [ContinuousSMul G T']
    (f : T →+[G] T') (hf : Continuous f) {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂)
    (x : H1 (tower.subgroup S₂) T) :
    tower.cmTowerCor h
        (explicitMap1 (tower.subgroup S₂) T (tower.subgroup S₂) T'
          (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
          (fun u m ↦ by change f ((u : G) • m) = (u : G) • f m; exact f.map_smul (u : G) m) x) =
      explicitMap1 (tower.subgroup S₁) T (tower.subgroup S₁) T'
        (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
        (fun u m ↦ by change f ((u : G) • m) = (u : G) • f m; exact f.map_smul (u : G) m)
        (tower.cmTowerCor h x) := by
  rw [cmTowerCor, cmTowerCor, cmExplicitCor1Le_eq_comp, cmExplicitCor1Le_eq_comp]
  have hstep := explicitCor1_explicitMap1_id (tower.subgroup S₁) T
    ((tower.subgroup S₂).subgroupOf (tower.subgroup S₁))
    (Subgroup.subgroupOf_isOpen (tower.subgroup S₁) (tower.subgroup S₂) (tower.isOpen S₂))
    f.toAddMonoidHom hf
    (fun u m ↦ by change f ((u : G) • m) = (u : G) • f m; exact f.map_smul (u : G) m)
    (cmSubgroupOfMap (tower.antitone h) x)
  refine Eq.trans ?_ hstep
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [cmSubgroupOfMap, cmSubgroupOfMap, explicitMap1_mk, explicitMap1_mk,
      explicitMap1_mk, explicitMap1_mk]
    exact congrArg (fun z : TauCeti.ContCohomology.Z1
      ((tower.subgroup S₂).subgroupOf (tower.subgroup S₁)) T' ↦
      (z : H1 ((tower.subgroup S₂).subgroupOf (tower.subgroup S₁)) T'))
      (Subtype.ext (funext fun _ ↦ by simp only [cocyclesMap1_apply]; rfl))

lemma cmTowerCor_cmCoeffSmul [IsTopologicalGroup G] {O : Type*} [Ring O] [Module O T]
    [SMulCommClass G O T] [ContinuousConstSMul O T] {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (a : O)
    (x : H1 (tower.subgroup S₂) T) :
    tower.cmTowerCor h (cmCoeffSmul a x) = cmCoeffSmul a (tower.cmTowerCor h x) := by
  rw [cmCoeffSmul_eq_explicitMap1, cmCoeffSmul_eq_explicitMap1]
  exact tower.cmTowerCor_explicitCoeff1 (cmCoeffHom (G := G) a) (continuous_cmCoeffHom a) h x

lemma cmTowerRes_cmCoeffSmul {O : Type*} [Ring O] [Module O T] [SMulCommClass G O T]
    [ContinuousConstSMul O T] {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (a : O)
    (x : H1 (tower.subgroup S₁) T) :
    tower.cmTowerRes h (cmCoeffSmul a x) = cmCoeffSmul a (tower.cmTowerRes h x) := by
  rw [cmTowerRes]
  exact explicitMap1_cmCoeffSmul _ _ continuous_id (cmSubgroupInclusion_smul (tower.antitone h))
    (fun _ _ ↦ rfl) a x

end CohomologyOps

end CmAbelianExtensionTower

/-! ### Section 2: Frobenius Euler Factor Operators, CM Euler Systems, and Complex Conjugation -/

section CmEulerSystems

variable {O : Type*} [CommRing O]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]
  [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]

/-- Polynomial evaluation `P(g)` at the conjugation automorphism `explicitConj1 N g` on
`H¹(N, T)`. -/
def cmEvalPolyConj (N : Subgroup G) [N.Normal] (P : O[X]) (g : G) : H1 N T →+ H1 N T :=
  P.sum fun k a ↦ (cmCoeffSmul (G := N) (M := T) a).comp (explicitConj1 N (g ^ k))

/-- Frobenius Euler factor operator `P(frob⁻¹)` acting on `H¹(N, T)`. -/
def cmEulerFactorOp (N : Subgroup G) [N.Normal] (P : O[X]) (frob : G) : H1 N T →+ H1 N T :=
  cmEvalPolyConj N P frob⁻¹

private lemma cmFinset_sum_apply {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A →+ B) (x : A) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

lemma cmEvalPolyConj_apply (N : Subgroup G) [N.Normal] (P : O[X]) (g : G) (x : H1 N T) :
    cmEvalPolyConj N P g x = P.sum fun k a ↦ cmCoeffSmul a ((g ^ k) • x) := by
  rw [cmEvalPolyConj, Polynomial.sum, Polynomial.sum, cmFinset_sum_apply]; rfl

lemma cmEulerFactorOp_apply (N : Subgroup G) [N.Normal] (P : O[X]) (frob : G) (x : H1 N T) :
    cmEulerFactorOp N P frob x = cmEvalPolyConj N P frob⁻¹ x := by rfl

lemma cmEvalPolyConj_add (N : Subgroup G) [N.Normal] (P Q : O[X]) (g : G) :
    cmEvalPolyConj (T := T) N (P + Q) g = cmEvalPolyConj N P g + cmEvalPolyConj N Q g := by
  rw [cmEvalPolyConj, cmEvalPolyConj, cmEvalPolyConj]
  exact Polynomial.sum_add_index _ _ _ (fun _ ↦ AddMonoidHom.ext fun x ↦ by simp)
    (fun _ a b ↦ AddMonoidHom.ext fun x ↦ cmCoeffSmul_add a b _)

lemma cmEvalPolyConj_monomial (N : Subgroup G) [N.Normal] (k : ℕ) (a : O) (g : G) :
    cmEvalPolyConj (T := T) N (Polynomial.monomial k a) g =
      (cmCoeffSmul (G := N) (M := T) a).comp (explicitConj1 N (g ^ k)) := by
  rw [cmEvalPolyConj]
  exact Polynomial.sum_monomial_index a _ (AddMonoidHom.ext fun x ↦ by simp)

lemma cmEvalPolyConj_comm (N : Subgroup G) [N.Normal] (P Q : O[X]) (g h : G)
    (hcomm : ∀ x : H1 N T, g • (h • x) = h • (g • x)) :
    (cmEvalPolyConj (T := T) N P g).comp (cmEvalPolyConj N Q h) =
      (cmEvalPolyConj N Q h).comp (cmEvalPolyConj N P g) := by
  have hgm : ∀ (m : ℕ) (y : H1 N T), g • ((h ^ m) • y) = (h ^ m) • (g • y) := fun m ↦ by
    induction m with
    | zero => intro y; simp
    | succ m ihm => intro y; rw [pow_succ', mul_smul, hcomm, ihm, ← mul_smul, ← pow_succ']
  have hpow : ∀ (k m : ℕ) (x : H1 N T), (g ^ k) • ((h ^ m) • x) = (h ^ m) • ((g ^ k) • x) :=
    fun k m ↦ by
      induction k with
      | zero => intro x; simp
      | succ k ih => intro x; rw [pow_succ', mul_smul, ih, hgm, ← mul_smul g, ← pow_succ']
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [cmEvalPolyConj_add, AddMonoidHom.add_comp, AddMonoidHom.comp_add, hp₁, hp₂]
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [cmEvalPolyConj_add, AddMonoidHom.comp_add, AddMonoidHom.add_comp, hq₁, hq₂]
    | monomial m b =>
      exact AddMonoidHom.ext fun x ↦ by
        simp only [cmEvalPolyConj_monomial, AddMonoidHom.comp_apply, explicitConj1_apply_eq_smul]
        rw [smul_cmCoeffSmul, smul_cmCoeffSmul, ← cmCoeffSmul_mul, ← cmCoeffSmul_mul, mul_comm a b,
          hpow]

/-- If `g • x = x` in `H¹(N, T)`, then `cmEvalPolyConj N P g x = cmCoeffSmul (P.eval 1) x`. -/
theorem cmEvalPolyConj_of_invariant (N : Subgroup G) [N.Normal] (P : O[X]) (g : G)
    {x : H1 N T} (hx : g • x = x) :
    cmEvalPolyConj N P g x = cmCoeffSmul (P.eval 1) x := by
  have hpow : ∀ k : ℕ, (g ^ k) • x = x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, hx]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [cmEvalPolyConj_add, AddMonoidHom.add_apply, hp, hq, Polynomial.eval_add, cmCoeffSmul_add]
  | monomial n a =>
    rw [cmEvalPolyConj_monomial, AddMonoidHom.comp_apply, explicitConj1_apply_eq_smul, hpow,
      Polynomial.eval_monomial, one_pow, mul_one]

private def cmEulerEnd {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S : Finset Q) (q : Q) :
    AddMonoid.End (H1 (tower.subgroup S) T) :=
  cmEulerFactorOp (T := T) (tower.subgroup S) (eulerPoly q) (frob q)

private lemma cmEulerEnd_commute {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S : Finset Q) (q₁ q₂ : Q) :
    Commute (cmEulerEnd (T := T) tower frob eulerPoly S q₁)
      (cmEulerEnd (T := T) tower frob eulerPoly S q₂) :=
  cmEvalPolyConj_comm (tower.subgroup S) (eulerPoly q₁) (eulerPoly q₂) (frob q₁)⁻¹ (frob q₂)⁻¹
    (tower.smul_comm_of_abelian S _ _)

private lemma cmEulerEnd_pairwise {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S D : Finset Q) :
    (D : Set Q).Pairwise (Function.onFun Commute (cmEulerEnd (T := T) tower frob eulerPoly S)) :=
  fun q₁ _ q₂ _ _ ↦ cmEulerEnd_commute tower frob eulerPoly S q₁ q₂

private def cmProdEulerEnd {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S D : Finset Q) :
    AddMonoid.End (H1 (tower.subgroup S) T) :=
  D.noncommProd (cmEulerEnd (T := T) tower frob eulerPoly S)
    (cmEulerEnd_pairwise tower frob eulerPoly S D)

/-- Commuting product of Frobenius Euler factor operators `∏_{q ∈ D} P_q(frob_q⁻¹)` acting on
`H¹(tower.subgroup S, T)`. -/
def cmProdEulerFactorOp {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S D : Finset Q) :
    H1 (tower.subgroup S) T →+ H1 (tower.subgroup S) T :=
  cmProdEulerEnd (T := T) tower frob eulerPoly S D

private lemma cmProdEulerFactorOp_empty {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S : Finset Q) (x : H1 (tower.subgroup S) T) :
    cmProdEulerFactorOp tower frob eulerPoly S ∅ x = x := by
  have h : cmProdEulerEnd (T := T) tower frob eulerPoly S ∅ = 1 := Finset.noncommProd_empty _ _
  change (cmProdEulerEnd (T := T) tower frob eulerPoly S ∅) x = x; rw [h]; rfl

private lemma cmProdEulerFactorOp_insert {Q : Type*} [DecidableEq Q]
    (tower : CmAbelianExtensionTower G Q) (frob : Q → G) (eulerPoly : Q → O[X])
    (S D : Finset Q) {q : Q} (hq : q ∉ D) (x : H1 (tower.subgroup S) T) :
    cmProdEulerFactorOp tower frob eulerPoly S (insert q D) x =
      cmEulerFactorOp (tower.subgroup S) (eulerPoly q) (frob q)
        (cmProdEulerFactorOp tower frob eulerPoly S D x) := by
  have h : cmProdEulerEnd (T := T) tower frob eulerPoly S (insert q D) =
      cmEulerEnd (T := T) tower frob eulerPoly S q *
        cmProdEulerEnd (T := T) tower frob eulerPoly S D :=
    Finset.noncommProd_insert_of_notMem D q _ _ hq
  change (cmProdEulerEnd (T := T) tower frob eulerPoly S (insert q D)) x = _; rw [h]; rfl

lemma cmTowerCor_cmEvalPolyConj {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (P : O[X]) (g : G) (x : H1 (tower.subgroup S₂) T) :
    tower.cmTowerCor h (cmEvalPolyConj (tower.subgroup S₂) P g x) =
      cmEvalPolyConj (tower.subgroup S₁) P g (tower.cmTowerCor h x) := by
  rw [cmEvalPolyConj_apply, cmEvalPolyConj_apply, Polynomial.sum, Polynomial.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tower.cmTowerCor_cmCoeffSmul, ← tower.cmTowerCor_smul_conj]

end CmEulerSystems

/-- A **CM-Field Euler System Family** `{c_S ∈ H¹(U(S), T)}_{S : Finset Q}` over a
`CmAbelianExtensionTower G Q` with Frobenius elements `frob : Q → G` and Euler polynomials
`eulerPoly : Q → O[X]`. -/
structure CmEulerClasses (O : Type*) [CommRing O]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Q : Type*} [DecidableEq Q]
    (T : Type*) [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [DistribMulAction G T] [ContinuousSMul G T]
    [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]
    (tower : CmAbelianExtensionTower G Q) (frob : Q → G) (eulerPoly : Q → O[X]) where
  /-- The cohomology class `c_S ∈ H¹(U(S), T)` at finite ramification set `S`. -/
  classAt : ∀ S : Finset Q, H1 (tower.subgroup S) T
  /-- Single-prime Frobenius corestriction norm relation. -/
  norm_rel : ∀ (S : Finset Q) (q : Q) (_hq : q ∉ S),
    tower.cmTowerCor (Finset.subset_insert q S) (classAt (insert q S)) =
      cmEulerFactorOp (tower.subgroup S) (eulerPoly q) (frob q) (classAt S)

section CmEulerSystems

variable {O : Type*} [CommRing O]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]
  [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]

namespace CmEulerClasses

private lemma cmTowerCor_cast {Q : Type*} {tower : CmAbelianExtensionTower G Q}
    {S₁ S₂ S₂' : Finset Q} (h : S₁ ⊆ S₂) (hEq : S₂ = S₂')
    (f : ∀ S, H1 (tower.subgroup S) T) :
    tower.cmTowerCor h (f S₂) = tower.cmTowerCor (hEq ▸ h) (f S₂') := by
  subst hEq
  rfl

/-- **Iterated CM Euler System Norm Relation**: for every inclusion `S₁ ⊆ S₂` of finite prime
sets, corestricting `c.classAt S₂` down to `U(S₁)` applies the product of Euler factor operators
over `S₂ \ S₁`. -/
theorem cor_eq_prod_eulerFactor {Q : Type*} [DecidableEq Q]
    {tower : CmAbelianExtensionTower G Q} {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : CmEulerClasses O T tower frob eulerPoly) {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    tower.cmTowerCor h (c.classAt S₂) =
      cmProdEulerFactorOp tower frob eulerPoly S₁ (S₂ \ S₁) (c.classAt S₁) := by
  suffices haux : ∀ (D : Finset Q), Disjoint S₁ D →
      tower.cmTowerCor (Finset.subset_union_left (s₁ := S₁) (s₂ := D)) (c.classAt (S₁ ∪ D)) =
        cmProdEulerFactorOp tower frob eulerPoly S₁ D (c.classAt S₁) by
    rw [← haux (S₂ \ S₁) Finset.disjoint_sdiff]
    exact (cmTowerCor_cast (tower := tower) Finset.subset_union_left
      (Finset.union_sdiff_of_subset h) c.classAt).symm
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _
    rw [cmTowerCor_cast (tower := tower) Finset.subset_union_left (Finset.union_empty S₁) c.classAt,
      tower.cmTowerCor_refl, AddMonoidHom.id_apply, cmProdEulerFactorOp_empty]
  | insert q D hqD ih =>
    intro hdisj
    have hqS₁ : q ∉ S₁ := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self q D)
    have hdisjD : Disjoint S₁ D := Disjoint.mono_right (Finset.subset_insert q D) hdisj
    have hqU : q ∉ S₁ ∪ D := by simp [hqS₁, hqD]
    have hsub1 : S₁ ⊆ S₁ ∪ D := Finset.subset_union_left
    have hsub2 : S₁ ∪ D ⊆ insert q (S₁ ∪ D) := Finset.subset_insert q (S₁ ∪ D)
    calc tower.cmTowerCor (Finset.subset_union_left (s₁ := S₁) (s₂ := insert q D))
            (c.classAt (S₁ ∪ insert q D))
        = tower.cmTowerCor (hsub1.trans hsub2) (c.classAt (insert q (S₁ ∪ D))) :=
          cmTowerCor_cast (tower := tower) Finset.subset_union_left (Finset.union_insert q S₁ D) _
      _ = tower.cmTowerCor hsub1 (tower.cmTowerCor hsub2 (c.classAt (insert q (S₁ ∪ D)))) :=
          (DFunLike.congr_fun (tower.cmTowerCor_trans hsub1 hsub2) _).symm
      _ = tower.cmTowerCor hsub1
            (cmEulerFactorOp (tower.subgroup (S₁ ∪ D)) (eulerPoly q) (frob q)
              (c.classAt (S₁ ∪ D))) := by
          rw [c.norm_rel (S₁ ∪ D) q hqU]
      _ = cmEulerFactorOp (tower.subgroup S₁) (eulerPoly q) (frob q)
            (tower.cmTowerCor hsub1 (c.classAt (S₁ ∪ D))) :=
          cmTowerCor_cmEvalPolyConj tower hsub1 (eulerPoly q) (frob q)⁻¹ _
      _ = cmEulerFactorOp (tower.subgroup S₁) (eulerPoly q) (frob q)
            (cmProdEulerFactorOp tower frob eulerPoly S₁ D (c.classAt S₁)) := by
          rw [ih hdisjD]
      _ = cmProdEulerFactorOp tower frob eulerPoly S₁ (insert q D) (c.classAt S₁) :=
          (cmProdEulerFactorOp_insert tower frob eulerPoly S₁ D hqD (c.classAt S₁)).symm

/-- **Base-Field Norm Collapse over a CM Field**: corestricting `c.classAt S` all the way to the
CM base field `U(∅) = ⊤` collapses every Frobenius conjugation to the identity and multiplies
`c.classAt ∅` by the scalar Euler product `∏_{q ∈ S} P_q(1)`. -/
theorem cor_to_base_eq_prod_eval_one {Q : Type*} [DecidableEq Q]
    {tower : CmAbelianExtensionTower G Q} {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : CmEulerClasses O T tower frob eulerPoly) (S : Finset Q) :
    tower.cmTowerCor (Finset.empty_subset S) (c.classAt S) =
      cmCoeffSmul (∏ q ∈ S, (eulerPoly q).eval 1) (c.classAt ∅) := by
  rw [c.cor_eq_prod_eulerFactor (Finset.empty_subset S), Finset.sdiff_empty]
  have hprod : ∀ (D : Finset Q) (x : H1 (tower.subgroup ∅) T),
      cmProdEulerFactorOp tower frob eulerPoly ∅ D x =
        cmCoeffSmul (∏ q ∈ D, (eulerPoly q).eval 1) x := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => intro x; rw [cmProdEulerFactorOp_empty, Finset.prod_empty, cmCoeffSmul_one]
    | insert q D hq ih =>
      intro x
      rw [cmProdEulerFactorOp_insert tower frob eulerPoly ∅ D hq, Finset.prod_insert hq,
        cmCoeffSmul_mul, ih x, cmEulerFactorOp]
      exact cmEvalPolyConj_of_invariant (tower.subgroup ∅) (eulerPoly q) (frob q)⁻¹
        (smul_eq_self_of_mem (tower.subgroup ∅) ⟨(frob q)⁻¹, by rw [tower.base_eq_top]; trivial⟩ _)
  exact hprod S (c.classAt ∅)

/-- Functorial coefficient pushforward of a `CmEulerClasses` along a continuous `O`-linear
`G`-equivariant homomorphism `f : T →+[G] T'` (e.g. modulo-`ϖ^m` reduction). -/
def mapCoeff {Q : Type*} [DecidableEq Q]
    {tower : CmAbelianExtensionTower G Q} {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : CmEulerClasses O T tower frob eulerPoly)
    {T' : Type*} [AddCommGroup T'] [TopologicalSpace T'] [IsTopologicalAddGroup T']
    [DistribMulAction G T'] [ContinuousSMul G T']
    [Module O T'] [SMulCommClass G O T'] [ContinuousConstSMul O T']
    (f : T →+[G] T') (hf : Continuous f) (hO : ∀ (a : O) (t : T), f (a • t) = a • f t) :
    CmEulerClasses O T' tower frob eulerPoly where
  classAt S := explicitMap1 (tower.subgroup S) T (tower.subgroup S) T'
    (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
    (fun u m ↦ by change f ((u : G) • m) = (u : G) • f m; exact f.map_smul (u : G) m)
    (c.classAt S)
  norm_rel S q hq := by
    rw [tower.cmTowerCor_explicitCoeff1 f hf (Finset.subset_insert q S), c.norm_rel S q hq,
      cmEulerFactorOp, cmEulerFactorOp, cmEvalPolyConj_apply, cmEvalPolyConj_apply,
      Polynomial.sum, Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [explicitMap1_cmCoeffSmul (G := tower.subgroup S) (H := tower.subgroup S)
      (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
      (fun u m ↦ by change f ((u : G) • m) = (u : G) • f m; exact f.map_smul (u : G) m) hO]
    congr 1
    let fS : T →+[tower.subgroup S] T' :=
      { toFun := f, map_zero' := f.map_zero', map_add' := f.map_add',
        map_smul' := fun u t ↦ f.map_smul' (u : G) t }
    have hfS : explicitMap1 (tower.subgroup S) T (tower.subgroup S) T'
        (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
        (fun u m ↦ by change f ((u : G) • m) = (u : G) • f m; exact f.map_smul (u : G) m) =
        explicitCoeff1 (tower.subgroup S) T fS hf := by
      rw [explicitCoeff1_eq_explicitMap1]
      exact explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl rfl
    rw [hfS]
    have hconj := explicitCoeff1_smul_of_map_smul (tower.subgroup S) fS hf ((frob q)⁻¹ ^ k) 1
      (fun m ↦ by simp only [one_smul]; exact f.map_smul' ((frob q)⁻¹ ^ k) m) (c.classAt S)
    simpa only [one_smul] using hconj

end CmEulerClasses

private def cmConjSubgroupHom {Q : Type*} (tower : CmAbelianExtensionTower G Q) (S : Finset Q) :
    tower.subgroup (S.map tower.conjPrime.toEmbedding) →ₜ* tower.subgroup S where
  toFun u := ⟨tower.conjAut u.1, (tower.conj_stable S (tower.conjAut u.1)).mpr
    (by rw [tower.conjAut_involutive]; exact u.2)⟩
  map_one' := Subtype.ext (map_one tower.conjAut)
  map_mul' _ _ := Subtype.ext (map_mul tower.conjAut _ _)
  continuous_toFun := Continuous.subtype_mk (tower.conjAut.continuous.comp continuous_subtype_val) _

omit [IsTopologicalGroup G] [TopologicalSpace T] [IsTopologicalAddGroup T] [ContinuousSMul G T] in
private lemma cmConjSubgroupHom_equiv {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (θ : T →+ T) (hθ_equiv : ∀ (g : G) (t : T), θ (tower.conjAut g • t) = g • θ t) (S : Finset Q)
    (u : tower.subgroup (S.map tower.conjPrime.toEmbedding)) (t : T) :
    θ ((cmConjSubgroupHom tower S) u • t) = u • θ t :=
  hθ_equiv (u : G) t

/-- **Complex-Conjugation Map on Tower Cohomology**: given a continuous `O`-linear involution
`θ : T →+ T` intertwining complex conjugation (`θ (conjAut g • t) = g • θ t`), induces
`cmConjH1 : H¹(U(S), T) →+ H¹(U(Sᶜ), T)`. -/
def cmConjH1 {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (θ : T →+ T) (hθ_cont : Continuous θ)
    (hθ_equiv : ∀ (g : G) (t : T), θ (tower.conjAut g • t) = g • θ t) (S : Finset Q) :
    H1 (tower.subgroup S) T →+ H1 (tower.subgroup (S.map tower.conjPrime.toEmbedding)) T :=
  explicitMap1 (tower.subgroup S) T (tower.subgroup (S.map tower.conjPrime.toEmbedding)) T
    (cmConjSubgroupHom tower S) θ hθ_cont (cmConjSubgroupHom_equiv tower θ hθ_equiv S)

private def cmConjSubgroupHomSelf {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    {S : Finset Q} (hS : S.map tower.conjPrime.toEmbedding = S) :
    tower.subgroup S →ₜ* tower.subgroup S where
  toFun u := ⟨tower.conjAut u.1,
    Eq.mp (congrArg (fun R ↦ tower.conjAut u.1 ∈ tower.subgroup R) hS)
      ((tower.conj_stable S u.1).mp u.2)⟩
  map_one' := Subtype.ext (map_one tower.conjAut)
  map_mul' _ _ := Subtype.ext (map_mul tower.conjAut _ _)
  continuous_toFun := Continuous.subtype_mk (tower.conjAut.continuous.comp continuous_subtype_val) _

omit [IsTopologicalGroup G] [TopologicalSpace T] [IsTopologicalAddGroup T] [ContinuousSMul G T] in
private lemma cmConjSubgroupHomSelf_equiv {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (θ : T →+ T) (hθ_equiv : ∀ (g : G) (t : T), θ (tower.conjAut g • t) = g • θ t)
    {S : Finset Q} (hS : S.map tower.conjPrime.toEmbedding = S) (u : tower.subgroup S) (t : T) :
    θ ((cmConjSubgroupHomSelf tower hS) u • t) = u • θ t :=
  hθ_equiv (u : G) t

/-- **Self-Conjugate Complex-Conjugation Endomorphism** on `H¹(U(S), T)` when `Sᶜ = S`. -/
def cmConjH1Self {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (θ : T →+ T) (hθ_cont : Continuous θ)
    (hθ_equiv : ∀ (g : G) (t : T), θ (tower.conjAut g • t) = g • θ t)
    {S : Finset Q} (hS : S.map tower.conjPrime.toEmbedding = S) :
    H1 (tower.subgroup S) T →+ H1 (tower.subgroup S) T :=
  explicitMap1 (tower.subgroup S) T (tower.subgroup S) T
    (cmConjSubgroupHomSelf tower hS) θ hθ_cont (cmConjSubgroupHomSelf_equiv tower θ hθ_equiv hS)

omit [IsTopologicalGroup G] in
/-- **Involutivity of Complex Conjugation on `H¹`**: for any self-conjugate prime set `S`
(`S.map conjPrime = S`) and involutive `θ` (`θ (θ t) = t`), `cmConjH1Self` is an involution. -/
theorem cmConjH1_involutive {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (θ : T →+ T) (hθ_cont : Continuous θ)
    (hθ_equiv : ∀ (g : G) (t : T), θ (tower.conjAut g • t) = g • θ t)
    (hθ_inv : ∀ t : T, θ (θ t) = t) {S : Finset Q}
    (hS : S.map tower.conjPrime.toEmbedding = S) (x : H1 (tower.subgroup S) T) :
    cmConjH1Self tower θ hθ_cont hθ_equiv hS (cmConjH1Self tower θ hθ_cont hθ_equiv hS x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [cmConjH1Self, explicitMap1_mk, explicitMap1_mk]
    refine congrArg (fun z : TauCeti.ContCohomology.Z1 (tower.subgroup S) T ↦
      (z : H1 (tower.subgroup S) T)) (Subtype.ext (funext fun u ↦ ?_))
    simp only [cocyclesMap1_apply]
    have harg : cmConjSubgroupHomSelf tower hS (cmConjSubgroupHomSelf tower hS u) = u :=
      Subtype.ext (tower.conjAut_involutive (u : G))
    rw [harg, hθ_inv]

/-- **Conjugate-Self-Dual Euler Factor Symmetry**: `cmConjH1` conjugates `cmEvalPolyConj P g` to
`cmEvalPolyConj P (conjAut g)`. In particular, for anticyclotomic Frobenius elements with
`conjAut (frob q) * frob q ∈ U(S)`, complex conjugation maps `P(frob_q⁻¹)` to `P(frob_q)`. -/
theorem cmConjH1_evalPolyConj {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    (θ : T →+ T) (hθ_cont : Continuous θ)
    (hθ_equiv : ∀ (g : G) (t : T), θ (tower.conjAut g • t) = g • θ t)
    (hθ_O : ∀ (a : O) (t : T), θ (a • t) = a • θ t)
    (S : Finset Q) (P : O[X]) (g : G) (x : H1 (tower.subgroup S) T) :
    cmConjH1 tower θ hθ_cont hθ_equiv S (cmEvalPolyConj (tower.subgroup S) P g x) =
      cmEvalPolyConj (tower.subgroup (S.map tower.conjPrime.toEmbedding)) P (tower.conjAut g)
        (cmConjH1 tower θ hθ_cont hθ_equiv S x) := by
  rw [cmEvalPolyConj_apply, cmEvalPolyConj_apply, Polynomial.sum, Polynomial.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cmConjH1, explicitMap1_cmCoeffSmul _ _ hθ_cont
    (cmConjSubgroupHom_equiv tower θ hθ_equiv S) hθ_O]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [smul_mk, explicitMap1_mk, explicitMap1_mk, smul_mk]
    refine congrArg (fun z : TauCeti.ContCohomology.Z1
      (tower.subgroup (S.map tower.conjPrime.toEmbedding)) T ↦
      (z : H1 (tower.subgroup (S.map tower.conjPrime.toEmbedding)) T))
      (Subtype.ext (funext fun u ↦ ?_))
    simp only [cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply]
    have hact : ∀ t : T, θ ((g ^ k) • t) = (tower.conjAut g ^ k) • θ t := fun t ↦ by
      have hk := hθ_equiv (tower.conjAut g ^ k) t
      rw [map_pow, tower.conjAut_involutive] at hk
      exact hk
    rw [hact]
    congr 2; apply congrArg (c : tower.subgroup S → T); apply Subtype.ext
    rw [Subgroup.inverseConjugationHom_apply]
    change (g ^ k)⁻¹ * tower.conjAut (u : G) * (g ^ k) =
      tower.conjAut
        (((tower.subgroup (S.map tower.conjPrime.toEmbedding)).inverseConjugationHom
          (tower.conjAut g ^ k) u : _) : G)
    rw [Subgroup.inverseConjugationHom_apply, map_mul, map_mul, map_inv, map_pow,
      tower.conjAut_involutive]

end CmEulerSystems

/-! ### Section 3: Local--Global Cohomology Localization & Conjugate-Self-Dual Selmer Structures -/

section LocalGlobalLocalization

open scoped PaperLib.EulerSystemBound

variable {O : Type*} [CommRing O]
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]
  [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]

/-- Canonical `O`-linear localization homomorphism `H¹(G, T) →ₗ[O] H¹(D, T)` along a continuous
decomposition homomorphism `ι : D →ₜ* G`. -/
def localResH1 {D : Type*} [Group D] [TopologicalSpace D]
    [DistribMulAction D T] [ContinuousSMul D T] [SMulCommClass D O T]
    (ι : D →ₜ* G) (hsmul : ∀ (d : D) (t : T), ι d • t = d • t) :
    H1 G T →ₗ[O] H1 D T where
  toFun := explicitMap1 G T D T ι (AddMonoidHom.id T) continuous_id (fun d t ↦ hsmul d t)
  map_add' := map_add _
  map_smul' a x := explicitMap1_cmCoeffSmul ι (AddMonoidHom.id T) continuous_id
    (fun d t ↦ hsmul d t) (fun _ _ ↦ rfl) a x

/-- Exact agreement between `O`-linear `localResH1` and `TauCeti.ContCohomology.SelmerStructure`
localization when coefficient maps are `id`. -/
theorem localResH1_eq_selmerStructure_localization {V : Type*}
    {D : V → Type*} [∀ v, Group (D v)] [∀ v, TopologicalSpace (D v)]
    [∀ v, DistribMulAction (D v) T] [∀ v, ContinuousSMul (D v) T] [∀ v, SMulCommClass (D v) O T]
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G T D (fun _ ↦ T))
    (hcoeff : ∀ v, 𝓕.coeffHom v = AddMonoidHom.id T) (v : V) (x : H1 G T) :
    localResH1 (O := O) (𝓕.groupHom v) (fun d t ↦ by
      have h := 𝓕.coeffHom_smul v d t
      simpa only [hcoeff v, AddMonoidHom.id_apply] using h) x =
      𝓕.localization v x := by
  rw [localResH1, TauCeti.ContCohomology.SelmerStructure.localization_eq_explicitMap1]
  exact DFunLike.congr_fun
    (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl (hcoeff v).symm) x

/-- Bridge between `TauCeti.ContCohomology.SelmerStructure.selmerGroup` and `O`-linear
`NumberTheory.selmerModule` whenever every local condition is an `O`-submodule. -/
theorem mem_selmerGroup_iff_mem_selmerModule {V : Type*}
    {D : V → Type*} [∀ v, Group (D v)] [∀ v, TopologicalSpace (D v)]
    [∀ v, DistribMulAction (D v) T] [∀ v, ContinuousSMul (D v) T] [∀ v, SMulCommClass (D v) O T]
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G T D (fun _ ↦ T))
    (hcoeff : ∀ v, 𝓕.coeffHom v = AddMonoidHom.id T)
    (F : LinearSelmerStructure O (fun v ↦ H1 (D v) T))
    (hcond : ∀ v, (F.localCond v).toAddSubgroup = 𝓕.localCondition v) (x : H1 G T) :
    x ∈ 𝓕.selmerGroup ↔
      x ∈ _root_.NumberTheory.selmerModule
        (fun v ↦ localResH1 (O := O) (𝓕.groupHom v) (fun d t ↦ by
          have h := 𝓕.coeffHom_smul v d t
          simpa only [hcoeff v, AddMonoidHom.id_apply] using h)) F := by
  rw [TauCeti.ContCohomology.SelmerStructure.mem_selmerGroup_iff, mem_selmerModule_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← localResH1_eq_selmerStructure_localization (O := O) 𝓕 hcoeff v x, ← hcond v]
  rfl

/-- Compatibility of `localResH1` with base-change restriction `cmTowerRes` in a CM tower. -/
theorem localResH1_comp_cmTowerRes {Q : Type*} (tower : CmAbelianExtensionTower G Q)
    {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) {D : Type*} [Group D] [TopologicalSpace D]
    [DistribMulAction D T] [ContinuousSMul D T] [SMulCommClass D O T]
    (ι₂ : D →ₜ* tower.subgroup S₂) (hsmul : ∀ (d : D) (t : T), (ι₂ d : G) • t = d • t)
    (x : H1 (tower.subgroup S₁) T) :
    localResH1 (O := O) ι₂ (fun d t ↦ hsmul d t) (tower.cmTowerRes h x) =
      localResH1 (O := O)
        ((TauCeti.ContinuousMonoidHom.subgroupInclusion (tower.antitone h)).comp ι₂)
        (fun d t ↦ hsmul d t) x := by
  change explicitMap1 (tower.subgroup S₂) T D T ι₂ (AddMonoidHom.id T) continuous_id _
      (tower.cmTowerRes h x) = _
  rw [CmAbelianExtensionTower.cmTowerRes, ← AddMonoidHom.comp_apply,
    ← explicitMap1_comp (tower.subgroup S₁) T (tower.subgroup S₂) T _ _ _ _ D T]
  exact DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl rfl) x

/-- The local unramified submodule `H¹_ur(D, T) = ker(H¹(D, T) → H¹(I, T))` as an `O`-submodule. -/
def cmUnramifiedLocalCond {D : Type*} [Group D] [TopologicalSpace D]
    [DistribMulAction D T] [ContinuousSMul D T] [SMulCommClass D O T]
    (I : Subgroup D) : Submodule O (H1 D T) :=
  LinearMap.ker (localResH1 (O := O) (TauCeti.ContinuousMonoidHom.subgroupSubtype I)
    (fun _ _ ↦ rfl))

/-- Unramified membership coincides with `PaperLib.KolyvaginCohomologySystem.localFiniteSubgroup`
when inertia `I ◁ D` is normal. -/
theorem mem_cmUnramifiedLocalCond_iff_mem_localFiniteSubgroup {D : Type*} [Group D]
    [TopologicalSpace D] [DistribMulAction D T] [ContinuousSMul D T] [SMulCommClass D O T]
    (I : Subgroup D) [I.Normal]
    [ContinuousSMul (D ⧸ I) (FixedPoints.addSubgroup I T)] (x : H1 D T) :
    x ∈ cmUnramifiedLocalCond (O := O) I ↔
      x ∈ PaperLib.KolyvaginCohomologySystem.localFiniteSubgroup D T I := by
  rw [cmUnramifiedLocalCond, LinearMap.mem_ker,
    PaperLib.KolyvaginCohomologySystem.mem_localFiniteSubgroup_iff, explicitRes1_eq_explicitMap1]
  rfl

/-- The unramified `O`-linear Selmer structure over a family of local decomposition/inertia
pairs `(D_v, I_v)`. -/
def cmUnramifiedSelmerStructure {V : Type*} {D : V → Type*} [∀ v, Group (D v)]
    [∀ v, TopologicalSpace (D v)] [∀ v, DistribMulAction (D v) T]
    [∀ v, ContinuousSMul (D v) T] [∀ v, SMulCommClass (D v) O T]
    (I : ∀ v : V, Subgroup (D v)) :
    LinearSelmerStructure O (fun v ↦ H1 (D v) T) where
  localCond v := cmUnramifiedLocalCond (O := O) (I v)

/-- **Conjugate-Place Local Pairing & Self-Dual Reciprocity Transfer**: given a CM place
conjugation `conjV : V ≃ V`, transporting local pairings `B_v : Hloc v →ₗ[O] Hloc (conjV v) →ₗ[O] A`
along `conjV` preserves global reciprocity `SatisfiesGlobalReciprocity`. -/
theorem cmConjugateSelfDual_reciprocity_transfer {V A Hglob HglobDual : Type*}
    {Hloc HlocDual : V → Type*} [AddCommGroup A] [Module O A]
    [AddCommGroup Hglob] [Module O Hglob] [AddCommGroup HglobDual] [Module O HglobDual]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module O (Hloc v)]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module O (HlocDual v)]
    (conjV : V ≃ V)
    {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] A}
    {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual) :
    SatisfiesGlobalReciprocity
      (fun v ↦ B (conjV v)) (fun v ↦ loc (conjV v)) (fun v ↦ locDual (conjV v)) := by
  intro x y
  obtain ⟨hsupp, hsum⟩ := hrec x y
  refine ⟨?_, ?_⟩
  · dsimp only
    change Set.Finite (Function.support fun v ↦ B (conjV v) (loc (conjV v) x) (locDual (conjV v) y))
    have heq : Function.support (fun v ↦ B (conjV v) (loc (conjV v) x) (locDual (conjV v) y)) =
        conjV ⁻¹' Function.support (fun w ↦ B w (loc w x) (locDual w y)) := rfl
    rw [heq]
    exact hsupp.preimage (conjV.injective.injOn)
  · dsimp only
    rw [finsum_comp_equiv conjV (f := fun w ↦ B w (loc w x) (locDual w y)), hsum]

end LocalGlobalLocalization

/-! ### Section 4: Selmer-Group Annihilation and Involution-Splitting Bounds -/

section SelmerAnnihilationBounds

private lemma length_le_mul_length_quotient_of_annihilator {𝒪 M : Type*} [CommRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M] {d : ℕ} (φ : (Fin d → 𝒪) →ₗ[𝒪] M)
    (hφ : Function.Surjective φ) {I : Ideal 𝒪} (hI : I ≤ Module.annihilator 𝒪 M) :
    Module.length 𝒪 M ≤ (d : ℕ∞) * Module.length 𝒪 (𝒪 ⧸ I) ∧
      (Module.length 𝒪 (𝒪 ⧸ I) ≠ ⊤ →
        Module.length 𝒪 M ≠ ⊤ ∧
          (Module.length 𝒪 M).toNat ≤ d * (Module.length 𝒪 (𝒪 ⧸ I)).toNat) := by
  let q : (Fin d → 𝒪) →ₗ[𝒪] (Fin d → 𝒪 ⧸ I) :=
    LinearMap.pi fun i ↦ I.mkQ.comp (LinearMap.proj i)
  have hker : LinearMap.ker q ≤ LinearMap.ker φ := by
    intro v hv
    rw [LinearMap.mem_ker]
    have hvi : ∀ i : Fin d, v i ∈ I := fun i ↦
      (Submodule.Quotient.mk_eq_zero I).mp (congrFun (LinearMap.mem_ker.mp hv) i)
    have hv_eq : v = ∑ i : Fin d, v i • Pi.single i (1 : 𝒪) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul]; exact Module.mem_annihilator.mp (hI (hvi i)) (φ (Pi.single i 1))
  have hq_surj : Function.Surjective q := fun w ↦ by
    choose a ha using fun i : Fin d ↦ Submodule.mkQ_surjective I (w i)
    exact ⟨a, funext ha⟩
  let e : ((Fin d → 𝒪) ⧸ LinearMap.ker q) ≃ₗ[𝒪] (Fin d → 𝒪 ⧸ I) :=
    LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker q) q le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl), fun w ↦ by
        obtain ⟨v, rfl⟩ := hq_surj w; exact ⟨Submodule.Quotient.mk v, rfl⟩⟩
  let ψ : (Fin d → 𝒪 ⧸ I) →ₗ[𝒪] M :=
    (Submodule.liftQ (LinearMap.ker q) φ hker).comp e.symm.toLinearMap
  have hψ_surj : Function.Surjective ψ := fun m ↦ by
    obtain ⟨v, rfl⟩ := hφ m
    have hsymm : e.symm (q v) = Submodule.Quotient.mk v := e.symm_apply_eq.mpr rfl
    exact ⟨q v, congrArg (Submodule.liftQ (LinearMap.ker q) φ hker) hsymm⟩
  have hle : Module.length 𝒪 M ≤ (d : ℕ∞) * Module.length 𝒪 (𝒪 ⧸ I) := by
    calc Module.length 𝒪 M ≤ Module.length 𝒪 (Fin d → 𝒪 ⧸ I) :=
          Module.length_le_of_surjective ψ hψ_surj
      _ = ∑ _ : Fin d, Module.length 𝒪 (𝒪 ⧸ I) :=
          Module.length_pi_of_fintype 𝒪 (fun _ : Fin d ↦ 𝒪 ⧸ I)
      _ = (d : ℕ∞) * Module.length 𝒪 (𝒪 ⧸ I) := by simp
  refine ⟨hle, fun hI_fin ↦ ?_⟩
  have hM_fin : Module.length 𝒪 M ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.natCast_ne_top d) hI_fin) hle
  have hnat : (Module.length 𝒪 M).toNat ≤ d * (Module.length 𝒪 (𝒪 ⧸ I)).toNat := by
    rw [← ENat.natCast_toNat hM_fin, ← ENat.natCast_toNat hI_fin] at hle
    exact_mod_cast hle
  exact ⟨hM_fin, hnat⟩

/-- **Finite-Level Euler System Dual Selmer Annihilation & `d`-Generator Length Bound**: given a
`KolyvaginSelmerPairing` datum `P` over a DVR `(O, ϖ)` with base divisibility index `k`:
1. `(ϖ ^ k) • x = 0` for all `x : S_dual`, i.e. `maximalIdeal O ^ k ≤ Module.annihilator O S_dual`;
2. If `S_dual` is generated by `d` elements (`φ : (Fin d → O) →ₗ[O] S_dual` surjective), then
   `IsFiniteLength O S_dual`, `Module.length O S_dual ≤ d * k`, and
   `(Module.length O S_dual).toNat ≤ d * k`;
3. If `k = 0` (primitive base Euler class), then `Subsingleton S_dual`. -/
theorem selmer_annihilated_of_kolyvaginSelmerPairing
    {O PrimeIdx S_dual : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [DecidableEq PrimeIdx] [AddCommGroup S_dual] [Module O S_dual]
    {H_global : Finset PrimeIdx → Type*}
    [∀ 𝔯, AddCommGroup (H_global 𝔯)] [∀ 𝔯, Module O (H_global 𝔯)]
    (P : KolyvaginSelmerPairing O PrimeIdx S_dual H_global) :
    (∀ x : S_dual, (P.reciprocity.ϖ ^ P.baseIndex) • x = 0) ∧
      maximalIdeal O ^ P.baseIndex ≤ Module.annihilator O S_dual ∧
      (∀ {d : ℕ} (φ : (Fin d → O) →ₗ[O] S_dual), Function.Surjective φ →
        IsFiniteLength O S_dual ∧
        Module.length O S_dual ≤ (d * P.baseIndex : ℕ) ∧
        (Module.length O S_dual).toNat ≤ d * P.baseIndex) ∧
      (P.baseIndex = 0 → Subsingleton S_dual) := by
  have hann_pt : ∀ x : S_dual, (P.reciprocity.ϖ ^ P.baseIndex) • x = 0 :=
    rubinFiniteLevelSelmer_annihilated P
  have hann_ideal : maximalIdeal O ^ P.baseIndex ≤ Module.annihilator O S_dual := by
    rw [P.reciprocity.irreducible_ϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
    exact hann_pt
  refine ⟨hann_pt, hann_ideal, fun {d} φ hφ ↦ ?_,
    rubinFiniteLevelSelmer_subsingleton_of_zero_index P⟩
  have hbound := length_le_mul_length_quotient_of_annihilator φ hφ hann_ideal
  rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O P.baseIndex] at hbound
  have hne : Module.length O S_dual ≠ ⊤ := (hbound.2 (ENat.natCast_ne_top P.baseIndex)).1
  exact ⟨Module.length_ne_top_iff.mp hne, by simpa only [Nat.cast_mul] using hbound.1,
    by simpa only [ENat.toNat_natCast] using (hbound.2 (ENat.natCast_ne_top P.baseIndex)).2⟩

/-- **Conjugate-Self-Dual Involution-Splitting Annihilation & Length Bound**: over a commutative
ring `O` with `2 ∈ Oˣ`, any linear involution `θ : M →ₗ[O] M` (`θ ∘ₗ θ = id`) splits `M` into
complementary `+1` and `-1` eigenspaces `M⁺ ⊕ M⁻` with `Module.length O M = Module.length O M⁺ +
Module.length O M⁻`. Separate annihilation bounds `ϖ^{k₁}` on `M⁺` and `ϖ^{k₂}` on `M⁻` yield
combined annihilation by `ϖ^{max k₁ k₂}`, and separate length bounds `k₁, k₂` yield
`Module.length O M ≤ k₁ + k₂` and `IsFiniteLength O M`. -/
theorem dualSelmer_involution_splitting_annihilator_and_length {O M : Type*} [CommRing O]
    [AddCommGroup M] [Module O M]
    (h2 : IsUnit (2 : O)) {θ : M →ₗ[O] M} (hθ : θ.comp θ = LinearMap.id) :
    let Mplus := LinearMap.ker (θ - LinearMap.id)
    let Mminus := LinearMap.ker (θ + LinearMap.id)
    IsCompl Mplus Mminus ∧
      Module.length O M = Module.length O Mplus + Module.length O Mminus ∧
      (∀ {ϖ : O} {k₁ k₂ : ℕ},
        (∀ x ∈ Mplus, (ϖ ^ k₁) • x = 0) →
        (∀ y ∈ Mminus, (ϖ ^ k₂) • y = 0) →
        ∀ z : M, (ϖ ^ max k₁ k₂) • z = 0) ∧
      (∀ {k₁ k₂ : ℕ}, Module.length O Mplus ≤ k₁ → Module.length O Mminus ≤ k₂ →
        IsFiniteLength O M ∧ Module.length O M ≤ ((k₁ + k₂ : ℕ) : ℕ∞) ∧
        (Module.length O M).toNat ≤ k₁ + k₂) := by
  intro Mplus Mminus
  obtain ⟨u2, hu2⟩ := h2
  have hθ2 : ∀ z : M, θ (θ z) = z := fun z ↦ LinearMap.congr_fun hθ z
  have hcompl : IsCompl Mplus Mminus := ⟨Submodule.disjoint_def.mpr fun z hz1 hz2 ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hz1
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hz2
      have h2z : (2 : O) • z = 0 := by
        calc (2 : O) • z = z + z := two_smul O z
          _ = θ z + z := by rw [hz1]
          _ = 0 := hz2
      calc z = ((u2⁻¹ : Oˣ) : O) • ((u2 : O) • z) := by rw [← mul_smul, Units.inv_mul, one_smul]
        _ = 0 := by rw [hu2, h2z, smul_zero],
    codisjoint_iff.mpr <| eq_top_iff.mpr fun z _ ↦ by
      let zp : M := ((u2⁻¹ : Oˣ) : O) • (z + θ z)
      let zm : M := ((u2⁻¹ : Oˣ) : O) • (z - θ z)
      have hzp : zp ∈ Mplus := by
        simp only [Mplus, zp, LinearMap.mem_ker, map_smul, LinearMap.sub_apply, LinearMap.id_apply,
          map_add, hθ2]
        convert smul_zero ((u2⁻¹ : Oˣ) : O); abel
      have hzm : zm ∈ Mminus := by
        simp only [Mminus, zm, LinearMap.mem_ker, map_smul, LinearMap.add_apply, LinearMap.id_apply,
          map_sub, hθ2]
        convert smul_zero ((u2⁻¹ : Oˣ) : O); abel
      rw [show z = zp + zm by
        simp only [zp, zm, ← smul_add, show (z + θ z) + (z - θ z) = (2 : O) • z by
          rw [two_smul]; abel, ← hu2, ← mul_smul, Units.inv_mul, one_smul]]
      exact Submodule.add_mem_sup hzp hzm⟩
  have hlen_add : Module.length O M = Module.length O Mplus + Module.length O Mminus := by
    rw [(Submodule.prodEquivOfIsCompl Mplus Mminus hcompl).symm.length_eq, Module.length_prod]
  refine ⟨hcompl, hlen_add, fun {ϖ k₁ k₂} h1 h2m z ↦ ?_, fun {k₁ k₂} hk₁ hk₂ ↦ ?_⟩
  · have hz : z ∈ Mplus ⊔ Mminus := hcompl.codisjoint.eq_top ▸ (Submodule.mem_top : z ∈ ⊤)
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    rw [smul_add,
      show (ϖ ^ max k₁ k₂) • x = 0 by
        rw [← Nat.sub_add_cancel (le_max_left k₁ k₂), pow_add, mul_smul, h1 x hx, smul_zero],
      show (ϖ ^ max k₁ k₂) • y = 0 by
        rw [← Nat.sub_add_cancel (le_max_right k₁ k₂), pow_add, mul_smul, h2m y hy, smul_zero],
      add_zero]
  · have htot : Module.length O M ≤ ((k₁ + k₂ : ℕ) : ℕ∞) := by
      rw [hlen_add, Nat.cast_add]; exact add_le_add hk₁ hk₂
    have hne : Module.length O M ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) htot
    exact ⟨Module.length_ne_top_iff.mp hne, htot,
      Nat.cast_le.mp ((ENat.natCast_toNat hne).symm ▸ htot)⟩

/-- **Unitary PEL `ℤ_[ℓ]` CM Euler-System Selmer Annihilation Synthesis**: over `ℤ_[ℓ]` for any
prime `ℓ`, a `KolyvaginSelmerPairing` datum `P` with uniformizer `(ℓ : ℤ_[ℓ])` and base index `k`
yields `ℓ^k`-annihilation, `maximalIdeal ℤ_[ℓ] ^ k ≤ annihilator`, finite length `≤ d * k` with
`ℕ∞ → ℕ` descent for `d`-generated `S_dual`, and `Subsingleton S_dual` when `k = 0`. -/
theorem padicInt_cm_eulerSystem_selmer_annihilation_synthesis {ℓ : ℕ} [Fact ℓ.Prime]
    {PrimeIdx S_dual : Type*} [DecidableEq PrimeIdx] [AddCommGroup S_dual] [Module ℤ_[ℓ] S_dual]
    {H_global : Finset PrimeIdx → Type*}
    [∀ 𝔯, AddCommGroup (H_global 𝔯)] [∀ 𝔯, Module ℤ_[ℓ] (H_global 𝔯)]
    (P : KolyvaginSelmerPairing ℤ_[ℓ] PrimeIdx S_dual H_global)
    (hϖ : P.reciprocity.ϖ = (ℓ : ℤ_[ℓ])) :
    (∀ x : S_dual, ((ℓ : ℤ_[ℓ]) ^ P.baseIndex) • x = 0) ∧
      maximalIdeal ℤ_[ℓ] ^ P.baseIndex ≤ Module.annihilator ℤ_[ℓ] S_dual ∧
      (∀ {d : ℕ} (φ : (Fin d → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] S_dual), Function.Surjective φ →
        IsFiniteLength ℤ_[ℓ] S_dual ∧
        Module.length ℤ_[ℓ] S_dual ≤ (d * P.baseIndex : ℕ) ∧
        (Module.length ℤ_[ℓ] S_dual).toNat ≤ d * P.baseIndex) ∧
      (P.baseIndex = 0 → Subsingleton S_dual) := by
  have hmain := selmer_annihilated_of_kolyvaginSelmerPairing P
  exact ⟨fun x ↦ hϖ ▸ hmain.1 x, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

end SelmerAnnihilationBounds

/-! ### Section 5: Explicit Non-Degenerate CM Tower & `ℤ_[5]` Annihilation Witness -/

section NonDegenerateWitness

private abbrev CmWitnessG : Type := Multiplicative (ZMod 2 × ZMod 3)

private local instance instTopCmW : TopologicalSpace CmWitnessG := ⊥

private local instance instDiscCmW : DiscreteTopology CmWitnessG := ⟨rfl⟩

private local instance instTopGrpCmW : IsTopologicalGroup CmWitnessG := {}

private local instance instTopZ2 : TopologicalSpace (ZMod 2) := ⊥

private local instance instDiscZ2 : DiscreteTopology (ZMod 2) := ⟨rfl⟩

private local instance instTopAddZ2 : IsTopologicalAddGroup (ZMod 2) := {}

private local instance instTrivActZ2 : DistribMulAction CmWitnessG (ZMod 2) :=
  { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
    smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }

private local instance instContSmulZ2 : ContinuousSMul CmWitnessG (ZMod 2) :=
  ⟨continuous_of_discreteTopology⟩

private local instance instContConstZ2 : ContinuousConstSMul (ZMod 2) (ZMod 2) :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

private local instance instCommZ2 : SMulCommClass CmWitnessG (ZMod 2) (ZMod 2) := ⟨fun _ _ _ ↦ rfl⟩

private def cmWitnessConjAut : CmWitnessG ≃ₜ* CmWitnessG where
  toFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g).1, -(Multiplicative.toAdd g).2)
  invFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g).1, -(Multiplicative.toAdd g).2)
  left_inv _ := Multiplicative.toAdd.injective (Prod.ext rfl (neg_neg _))
  right_inv _ := Multiplicative.toAdd.injective (Prod.ext rfl (neg_neg _))
  map_mul' _ _ := Multiplicative.toAdd.injective (Prod.ext rfl (neg_add _ _))
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

private def cmWitnessSubgroup (S : Finset Unit) : Subgroup CmWitnessG where
  carrier := {g | () ∈ S → (Multiplicative.toAdd g).2 = 0}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb h := by
    change (Multiplicative.toAdd (a * b)).2 = 0; rw [toAdd_mul, Prod.snd_add, ha h, hb h, add_zero]
  inv_mem' {a} ha h := by
    change (Multiplicative.toAdd a⁻¹).2 = 0; rw [toAdd_inv, Prod.snd_neg, ha h, neg_zero]

private def cmWitnessTower : CmAbelianExtensionTower CmWitnessG Unit where
  subgroup := cmWitnessSubgroup
  normal _ := ⟨fun a ha g h ↦ by
    change (Multiplicative.toAdd (g * a * g⁻¹)).2 = 0
    rw [toAdd_mul, toAdd_mul, toAdd_inv, Prod.snd_add, Prod.snd_add, Prod.snd_neg, ha h]; abel⟩
  isOpen _ := isOpen_discrete _
  finiteIndex _ := Subgroup.finiteIndex_of_finite
  base_eq_top := by ext g; simp [cmWitnessSubgroup]
  antitone h _ hg hu := hg (h hu)
  abelian _ g h _ := by
    change (Multiplicative.toAdd (g * h * g⁻¹ * h⁻¹)).2 = 0
    simp only [toAdd_mul, toAdd_inv, Prod.snd_add, Prod.snd_neg]; abel
  conjAut := cmWitnessConjAut
  conjAut_involutive _ := Multiplicative.toAdd.injective (Prod.ext rfl (neg_neg _))
  conjPrime := Equiv.refl Unit
  conjPrime_involutive _ := rfl
  conj_stable S g := by
    change (∀ _ : () ∈ S, (Multiplicative.toAdd g).2 = 0) ↔
      (∀ _ : () ∈ S.map (Equiv.refl Unit).toEmbedding, -(Multiplicative.toAdd g).2 = 0)
    simp

private lemma cmWitness_relIndex :
    (cmWitnessTower.subgroup {()}).relIndex (cmWitnessTower.subgroup ∅) = 3 := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  let φ : cmWitnessTower.subgroup ∅ →* Multiplicative (ZMod 3) :=
    { toFun := fun u ↦ Multiplicative.ofAdd (Multiplicative.toAdd (u : CmWitnessG)).2
      map_one' := rfl
      map_mul' := fun a b ↦ Multiplicative.toAdd.injective (by simp [toAdd_mul]) }
  have hker : ∀ u ∈ (cmWitnessTower.subgroup {()}).subgroupOf (cmWitnessTower.subgroup ∅),
      φ u = 1 := fun u hu ↦ Multiplicative.toAdd.injective (hu (Finset.mem_singleton_self ()))
  let e : (cmWitnessTower.subgroup ∅ ⧸
      (cmWitnessTower.subgroup {()}).subgroupOf (cmWitnessTower.subgroup ∅)) ≃ ZMod 3 :=
    { toFun := fun q ↦ Multiplicative.toAdd (QuotientGroup.lift _ φ hker q)
      invFun := fun r ↦ QuotientGroup.mk
        ⟨Multiplicative.ofAdd ((0 : ZMod 2), r), fun h ↦ absurd h (Finset.notMem_empty _)⟩
      left_inv := fun q ↦ by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        apply QuotientGroup.eq.mpr; intro _
        change -(Multiplicative.toAdd (φ u)) + (Multiplicative.toAdd (u : CmWitnessG)).2 = 0
        simp [φ]
      right_inv := fun r ↦ by
        change (Multiplicative.toAdd (Multiplicative.ofAdd ((0 : ZMod 2), r))).2 = r; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private lemma cmWitness_two_smul (y : H1 (cmWitnessTower.subgroup ∅) (ZMod 2)) :
    (2 : ℕ) • y = 0 := by
  induction y using QuotientAddGroup.induction_on with
  | _ f =>
    rw [← QuotientAddGroup.mk_nsmul, H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨0, fun u ↦ ?_⟩
    change (0 : ZMod 2) - 0 = (2 : ℕ) • (f : _ → ZMod 2) u
    rw [sub_self, two_smul, CharTwo.add_self_eq_zero]

/-- Non-vacuity witness: (1) exhibits a concrete finite abelian CM tower on
`Multiplicative (ZMod 2 × ZMod 3)` with nontrivial anticyclotomic complex conjugation `conjAut`
negating the `ZMod 3` factor and a genuinely nonzero `CmEulerClasses` (`c.classAt ∅ ≠ 0`) satisfying
`cor_to_base_eq_prod_eval_one`; (2) exhibits a concrete `ℤ_[5]` `KolyvaginSelmerPairing` witness
(`dvrBicyclicSelmerPairing`, `baseIndex = 1`) verifying `5`-annihilation and finite length `≤ 1`. -/
private example :
    (∃ (c : CmEulerClasses (ZMod 2) (ZMod 2) cmWitnessTower (fun _ ↦ 1) (fun _ ↦ Polynomial.C 1)),
        c.classAt ∅ ≠ 0 ∧
        cmWitnessTower.cmTowerCor (Finset.empty_subset {()}) (c.classAt {()}) =
          cmCoeffSmul (1 : ZMod 2) (c.classAt ∅)) ∧
      (∃ (_ : Fact (Nat.Prime 5)),
        let P := dvrBicyclicSelmerPairing ℤ_[5] (PadicInt.irreducible_p (p := 5)) 1 0
        (∀ x : (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 1}) × (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 0}),
          ((5 : ℤ_[5]) ^ 1) • x = 0) ∧
        Module.length ℤ_[5]
          ((ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 1}) × (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 0})) ≤
            (1 : ℕ) ∧
        P.baseIndex = 1) := by
  constructor
  · let z₀ : TauCeti.ContCohomology.Z1 (cmWitnessTower.subgroup ∅) (ZMod 2) :=
      ⟨fun u ↦ (Multiplicative.toAdd (u : CmWitnessG)).1,
        TauCeti.ContCohomology.mem_Z1_iff.mpr ⟨continuous_of_discreteTopology, fun a b ↦ by
          change (Multiplicative.toAdd ((a : CmWitnessG) * (b : CmWitnessG))).1 =
            (Multiplicative.toAdd (b : CmWitnessG)).1 + (Multiplicative.toAdd (a : CmWitnessG)).1
          rw [toAdd_mul, Prod.fst_add, add_comm]⟩⟩
    let x₀ : H1 (cmWitnessTower.subgroup ∅) (ZMod 2) := (z₀ : H1 _ _)
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [H1pi_eq_zero_iff, mem_B1_iff] at h0
      obtain ⟨m, hm⟩ := h0
      have h1 := hm ⟨Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 3)),
        fun h ↦ absurd h (Finset.notMem_empty _)⟩
      change m - m = (1 : ZMod 2) at h1
      rw [sub_self] at h1; exact zero_ne_one h1
    let c : CmEulerClasses (ZMod 2) (ZMod 2) cmWitnessTower (fun _ ↦ 1) (fun _ ↦ Polynomial.C 1) :=
      { classAt := fun S ↦ cmWitnessTower.cmTowerRes (Finset.empty_subset S) x₀
        norm_rel := fun S q hq ↦ by
          have hS : S = ∅ := by
            ext u; simp only [Finset.notMem_empty, iff_false]
            intro hu; cases u; cases q; exact hq hu
          subst hS; cases q
          have hsub : Finset.empty_subset (insert () (∅ : Finset Unit)) =
              Finset.subset_insert () (∅ : Finset Unit) := rfl
          rw [hsub, cmWitnessTower.cmTowerCor_comp_cmTowerRes,
            show insert () (∅ : Finset Unit) = {()} from rfl, cmWitness_relIndex,
            cmWitnessTower.cmTowerRes_refl, AddMonoidHom.id_apply, cmEulerFactorOp, inv_one,
            cmEvalPolyConj_of_invariant _ _ _ (smul_eq_self_of_mem _ ⟨1, Subgroup.one_mem _⟩ _),
            Polynomial.eval_C, cmCoeffSmul_one,
            show (3 : ℕ) • x₀ = (2 : ℕ) • x₀ + x₀ by rw [succ_nsmul],
            cmWitness_two_smul, zero_add] }
    refine ⟨c, ?_, ?_⟩
    · simpa only [c, cmWitnessTower.cmTowerRes_refl, AddMonoidHom.id_apply] using hx₀_ne
    · simpa only [Finset.prod_singleton, Polynomial.eval_C] using
        c.cor_to_base_eq_prod_eval_one {()}
  · have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P := dvrBicyclicSelmerPairing ℤ_[5] (PadicInt.irreducible_p (p := 5)) 1 0
    have hsyn := padicInt_cm_eulerSystem_selmer_annihilation_synthesis (ℓ := 5) P rfl
    let φ : (Fin 1 → ℤ_[5]) →ₗ[ℤ_[5]]
        ((ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 1}) × (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 0})) :=
      LinearMap.prod ((Ideal.span {(5 : ℤ_[5]) ^ 1}).mkQ.comp (LinearMap.proj 0)) 0
    have hφ : Function.Surjective φ := fun ⟨a, b⟩ ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      refine ⟨fun _ ↦ r, Prod.ext rfl ?_⟩
      exact (Submodule.Quotient.eq _).mpr (by rw [pow_zero, Ideal.span_singleton_one]; trivial)
    have hlen := (hsyn.2.2.1 φ hφ).2.1
    have hbi : P.baseIndex = 1 := rfl
    refine ⟨h5, ?_, ?_, rfl⟩
    · simpa only [hbi, Nat.cast_ofNat] using hsyn.1
    · simpa only [hbi, one_mul, Nat.cast_ofNat] using hlen

end NonDegenerateWitness

end PaperLib.EulerSystemBound
