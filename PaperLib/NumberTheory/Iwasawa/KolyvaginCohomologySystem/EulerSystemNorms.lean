module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.CoprimeDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transitivity
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Galois Euler System Norm Relations in Continuous Cohomology

Foundational cohomology-level infrastructure for Euler systems over abelian prime towers of open
finite-index normal subgroups of a topological group:

1. **Coefficient-ring action on `H¹`**: Explicit `O`-action `smulH1` and a scoped
   `Module O (H1 G M)` instance on `TauCeti.ContCohomology.H1 G M`, natural under restriction,
   corestriction, conjugation, and equivariant coefficient maps.
2. **Abelian prime towers (`AbelianPrimeTower`)**: Families of open, normal, finite-index
   subgroups indexed by finite sets of primes with abelian quotients, with functorial restriction
   (`towerRes`) and corestriction (`towerCor`) satisfying transitivity, index scaling, the normal
   trace formula, conjugation equivariance, and commutativity of the Galois action.
3. **Frobenius Euler factor operators (`evalPolyConj`, `eulerFactorOp`)**: Polynomial evaluation at
   conjugation automorphisms, naturality, invariant evaluation `evalPolyConj P g x = P(1) • x`, and
   a characteristic-polynomial bridge (`charpolyEulerFactor`).
4. **Euler systems (`EulerCohomologyFamily`)**: Cohomology families satisfying the single-prime
   Frobenius norm relation, iterated norm relation across any `S₁ ⊆ S₂`, coefficient pushforward,
   and `O`-module operations.
5. **Non-vacuity and sharpness witnesses**: Concrete finite abelian examples establishing
   non-vacuity of `AbelianPrimeTower` and `EulerCohomologyFamily` and sharpness of norm relations.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.KolyvaginCohomologySystem

open TauCeti.ContCohomology
open scoped Polynomial

/-! ### Section 1: Coefficient-Ring Action on Continuous `H¹` -/

section CoeffAction

variable {O : Type*} [Ring O]
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  [Module O M] [SMulCommClass G O M] [ContinuousConstSMul O M]

private def coeffSmulHom (a : O) : M →+[G] M :=
  { toFun := (a • ·), map_zero' := smul_zero a, map_add' := smul_add a,
    map_smul' := fun g m => (smul_comm g a m).symm }

omit [TopologicalSpace G] [IsTopologicalAddGroup M] [ContinuousSMul G M] in
private theorem continuous_coeffSmulHom (a : O) : Continuous (coeffSmulHom (G := G) (M := M) a) :=
  continuous_const_smul a

/-- Explicit scalar action of `O` on continuous cohomology `H¹(G, M)`. -/
noncomputable def smulH1 (a : O) : H1 G M →+ H1 G M :=
  explicitCoeff1 G M (coeffSmulHom a) (continuous_coeffSmulHom a)

/-- Defining equation of `smulH1` in terms of `explicitMap1`. -/
theorem smulH1_eq_explicitMap1 (a : O) :
    smulH1 (G := G) (M := M) a =
      explicitMap1 G M G M (ContinuousMonoidHom.id G) (DistribSMul.toAddMonoidHom M a)
        (continuous_const_smul a : Continuous (DistribSMul.toAddMonoidHom M a))
        (fun g m => (smul_comm g a m).symm) := by
  rw [smulH1, explicitCoeff1_eq_explicitMap1]
  exact explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl (AddMonoidHom.ext fun _ => rfl)

/-- Action of `smulH1 a` on a cocycle class. -/
theorem smulH1_mk (a : O) (c : Z1 G M) :
    smulH1 a (c : H1 G M) =
      (cocyclesMap1 G M G M (ContinuousMonoidHom.id G) (DistribSMul.toAddMonoidHom M a)
        (continuous_const_smul a : Continuous (DistribSMul.toAddMonoidHom M a))
        (fun g m => (smul_comm g a m).symm) c : H1 G M) := by
  rw [smulH1_eq_explicitMap1]; exact explicitMap1_mk _ _ _ _ _ _ _ _ c

/-- Scalar multiplication by `0 : O` annihilates `H¹(G, M)`. -/
@[simp] theorem smulH1_zero (x : H1 G M) : smulH1 (0 : O) x = 0 :=
  DFunLike.congr_fun (explicitCoeff1_eq_zero G M (coeffSmulHom (0 : O))
    (continuous_coeffSmulHom (0 : O)) (fun m => zero_smul O m)) x

/-- Scalar multiplication by `1 : O` is the identity on `H¹(G, M)`. -/
@[simp] theorem smulH1_one (x : H1 G M) : smulH1 (1 : O) x = x := by
  rw [smulH1_eq_explicitMap1]
  have h := explicitMap1_congr_of_eq G M G M (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G)
    (DistribSMul.toAddMonoidHom M (1 : O)) (AddMonoidHom.id M)
    (hf := (continuous_const_smul (1 : O) : Continuous (DistribSMul.toAddMonoidHom M (1 : O))))
    (hq := continuous_id) (hφ := fun g m => (smul_comm g (1 : O) m).symm) (hψ := fun _ _ => rfl)
    rfl (AddMonoidHom.ext fun m => one_smul O m)
  rw [h, explicitMap1_id G M]; rfl

/-- Associativity of the `O`-action `smulH1` on `H¹(G, M)`. -/
@[simp] theorem smulH1_mul (a b : O) (x : H1 G M) : smulH1 (a * b) x = smulH1 a (smulH1 b x) := by
  rw [smulH1_eq_explicitMap1, smulH1_eq_explicitMap1, smulH1_eq_explicitMap1,
    ← AddMonoidHom.comp_apply,
    ← explicitMap1_comp G M G M (ContinuousMonoidHom.id G) (DistribSMul.toAddMonoidHom M b)
      (continuous_const_smul b : Continuous (DistribSMul.toAddMonoidHom M b))
      (fun g m => (smul_comm g b m).symm) G M (ContinuousMonoidHom.id G)
      (DistribSMul.toAddMonoidHom M a)
      (continuous_const_smul a : Continuous (DistribSMul.toAddMonoidHom M a))
      (fun g m => (smul_comm g a m).symm)]
  exact DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _
    (ContinuousMonoidHom.ext fun _ => rfl) (AddMonoidHom.ext fun m => mul_smul a b m)) x

/-- Additivity in the scalar argument for `smulH1`. -/
theorem smulH1_add (a b : O) (x : H1 G M) : smulH1 (a + b) x = smulH1 a x + smulH1 b x :=
  DFunLike.congr_fun (explicitCoeff1_eq_add G M (coeffSmulHom a) (coeffSmulHom b)
    (coeffSmulHom (a + b)) (continuous_coeffSmulHom a) (continuous_coeffSmulHom b)
    (continuous_coeffSmulHom (a + b)) (fun m => add_smul a b m)) x

/-- Negation in the scalar argument for `smulH1`. -/
@[simp] theorem smulH1_neg (a : O) (x : H1 G M) : smulH1 (-a) x = -smulH1 a x :=
  DFunLike.congr_fun (explicitCoeff1_eq_neg G M (coeffSmulHom a) (coeffSmulHom (-a))
    (continuous_coeffSmulHom a) (continuous_coeffSmulHom (-a)) (fun m => neg_smul a m)) x

/-- Additivity of `smulH1 a` in the cohomology class argument. -/
theorem smulH1_map_add (a : O) (x y : H1 G M) : smulH1 a (x + y) = smulH1 a x + smulH1 a y :=
  map_add (smulH1 a) x y

/-- Natural-number casts in `O` act via additive `ℕ`-scaling on `H¹(G, M)`. -/
@[simp] theorem smulH1_natCast (n : ℕ) (x : H1 G M) : smulH1 (n : O) x = n • x := by
  rw [smulH1]; exact explicitCoeff1_eq_nsmul G M (coeffSmulHom (n : O))
    (continuous_coeffSmulHom (n : O)) (fun m => Nat.cast_smul_eq_nsmul O n m) x

/-- Naturality of `smulH1` with respect to any `O`-linear compatible pair `explicitMap1`. -/
theorem explicitMap1_smulH1 {H : Type*} [Group H] [TopologicalSpace H]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N] [Module O N] [SMulCommClass H O N]
    [ContinuousConstSMul O N] (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hO : ∀ (a : O) (m : M), f (a • m) = a • f m) (a : O) (x : H1 G M) :
    explicitMap1 G M H N φ f hf hequiv (smulH1 a x) =
      smulH1 a (explicitMap1 G M H N φ f hf hequiv x) := by
  rw [smulH1_eq_explicitMap1, smulH1_eq_explicitMap1]
  refine explicitMap1_explicitMap1_of_comp_eq G M G M (ContinuousMonoidHom.id G)
    (DistribSMul.toAddMonoidHom M a)
    (continuous_const_smul a : Continuous (DistribSMul.toAddMonoidHom M a))
    (fun g m => (smul_comm g a m).symm) H N φ f hf hequiv φ f hf hequiv
    (ContinuousMonoidHom.id H) (DistribSMul.toAddMonoidHom N a)
    (continuous_const_smul a : Continuous (DistribSMul.toAddMonoidHom N a))
    (fun h n => (smul_comm h a n).symm)
    (ContinuousMonoidHom.ext fun _ => rfl) (AddMonoidHom.ext fun m => hO a m) x

/-- Restriction to a subgroup is `O`-linear with respect to `smulH1`. -/
@[simp] theorem explicitRes1_smulH1 (S : Subgroup G) (a : O) (x : H1 G M) :
    explicitRes1 G M S (smulH1 a x) = smulH1 a (explicitRes1 G M S x) := by
  rw [explicitRes1_eq_explicitMap1]
  exact explicitMap1_smulH1 (TauCeti.ContinuousMonoidHom.subgroupSubtype S) (AddMonoidHom.id M)
    continuous_id (TauCeti.ContinuousMonoidHom.id_subgroupSubtype_smul M S) (fun _ _ => rfl) a x

/-- Corestriction from an open finite-index subgroup is `O`-linear with respect to `smulH1`. -/
@[simp] theorem explicitCor1_smulH1 [SeparatelyContinuousMul G]
    (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G)) (a : O) (x : H1 U M) :
    explicitCor1 G M U hU (smulH1 a x) = smulH1 a (explicitCor1 G M U hU x) := by
  rw [smulH1_eq_explicitMap1, smulH1_eq_explicitMap1]
  exact explicitCor1_explicitMap1_id G M U hU (DistribSMul.toAddMonoidHom M a)
    (continuous_const_smul a : Continuous (DistribSMul.toAddMonoidHom M a))
    (fun g m => (smul_comm g a m).symm) x

/-- Conjugation by `g : G` on `H¹(N, M)` commutes with `smulH1`. -/
theorem explicitConj1_smulH1 [SeparatelyContinuousMul G]
    (N : Subgroup G) [N.Normal] (g : G) (a : O) (x : H1 N M) :
    explicitConj1 N g (smulH1 a x) = smulH1 a (explicitConj1 N g x) := by
  have h := explicitCoeff1_smul_of_map_smul N (coeffSmulHom (G := N) a)
    (continuous_coeffSmulHom a) g 1 (fun m => by simp only [one_smul]; exact (smul_comm g a m).symm)
    x
  simpa only [one_smul, smulH1, explicitConj1_apply_eq_smul] using h.symm

/-- The `G`-action on `H¹(N, M)` commutes with `smulH1`. -/
@[simp] theorem smul_smulH1 [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal] (g : G) (a : O)
    (x : H1 N M) : g • smulH1 a x = smulH1 a (g • x) := explicitConj1_smulH1 N g a x

/-- Continuous `O`-linear `G`-equivariant coefficient maps commute with `smulH1`. -/
@[simp] theorem explicitCoeff1_smulH1 {N : Type*} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N] [Module O N]
    [SMulCommClass G O N] [ContinuousConstSMul O N] (f : M →+[G] N) (hf : Continuous f)
    (hO : ∀ (a : O) (m : M), f (a • m) = a • f m) (a : O) (x : H1 G M) :
    explicitCoeff1 G M f hf (smulH1 a x) = smulH1 a (explicitCoeff1 G M f hf x) := by
  rw [explicitCoeff1_eq_explicitMap1]
  exact explicitMap1_smulH1 (ContinuousMonoidHom.id G) f.toAddMonoidHom hf
    (fun g m => f.map_smul' g m) hO a x

/-- Scoped `O`-module structure on continuous cohomology `H¹(G, M)` defined by `smulH1`. -/
noncomputable scoped instance instModuleH1 : Module O (H1 G M) :=
  { smul := fun a x => smulH1 a x, one_smul := smulH1_one, mul_smul := smulH1_mul,
    smul_zero := fun a => map_zero (smulH1 a), smul_add := smulH1_map_add,
    add_smul := smulH1_add, zero_smul := smulH1_zero }

/-- Under `open scoped PaperLib.KolyvaginCohomologySystem`, the `O`-action agrees with `smulH1`. -/
theorem smulH1_eq_smul (a : O) (x : H1 G M) : smulH1 a x = a • x := rfl

end CoeffAction

/-! ### Section 2: Abelian Prime Towers and Functoriality -/

/-- An abelian prime tower of open, normal, finite-index subgroups of a topological group `G`
indexed by finite sets of primes `S : Finset Q`, with abelian quotients `G / subgroup S`. -/
structure AbelianPrimeTower (G : Type*) [Group G] [TopologicalSpace G] (Q : Type*) where
  /-- The open normal subgroup at finite prime set `S`. -/
  subgroup : Finset Q → Subgroup G
  /-- Every subgroup in the tower is normal in `G`. -/
  normal : ∀ S, (subgroup S).Normal
  /-- Every subgroup in the tower is open in `G`. -/
  isOpen : ∀ S, IsOpen (subgroup S : Set G)
  /-- Every subgroup in the tower has finite index in `G`. -/
  finiteIndex : ∀ S, (subgroup S).FiniteIndex
  /-- The empty prime set corresponds to the ambient group `⊤`. -/
  base_eq_top : subgroup ∅ = ⊤
  /-- Enlarging the prime set shrinks the subgroup. -/
  antitone : ∀ {S₁ S₂ : Finset Q}, S₁ ⊆ S₂ → subgroup S₂ ≤ subgroup S₁
  /-- Every quotient `G / subgroup S` is abelian. -/
  abelian : ∀ (S : Finset Q) (g h : G), g * h * g⁻¹ * h⁻¹ ∈ subgroup S

namespace AbelianPrimeTower

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G] {Q : Type*}
variable (tower : AbelianPrimeTower G Q)

/-- Each subgroup in an `AbelianPrimeTower` is normal in `G`. -/
instance instNormalSubgroup (S : Finset Q) : (tower.subgroup S).Normal := tower.normal S

/-- Each subgroup in an `AbelianPrimeTower` has finite index in `G`. -/
instance instFiniteIndexSubgroup (S : Finset Q) : (tower.subgroup S).FiniteIndex :=
  tower.finiteIndex S

/-- For `S₁ ⊆ S₂`, the relative subgroup `subgroup S₂` inside `subgroup S₁`. -/
@[expose] def relSubgroup {S₁ S₂ : Finset Q} (_h : S₁ ⊆ S₂) : Subgroup (tower.subgroup S₁) :=
  (tower.subgroup S₂).subgroupOf (tower.subgroup S₁)

/-- Defining equation of `relSubgroup`. -/
theorem relSubgroup_def {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    tower.relSubgroup h = (tower.subgroup S₂).subgroupOf (tower.subgroup S₁) := rfl

/-- Membership in `relSubgroup`. -/
@[simp] theorem mem_relSubgroup_iff {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (u : tower.subgroup S₁) :
    u ∈ tower.relSubgroup h ↔ (u : G) ∈ tower.subgroup S₂ := Iff.rfl

/-- The relative subgroup `relSubgroup h` is normal in `tower.subgroup S₁`. -/
instance relSubgroup_normal {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    (tower.relSubgroup h).Normal := by
  have := tower.normal S₂; exact inferInstanceAs ((tower.subgroup S₂).subgroupOf _).Normal

/-- The relative subgroup `relSubgroup h` is open in `tower.subgroup S₁`. -/
theorem relSubgroup_isOpen {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    IsOpen ((tower.relSubgroup h : Subgroup (tower.subgroup S₁)) : Set (tower.subgroup S₁)) :=
  Subgroup.subgroupOf_isOpen (tower.subgroup S₁) (tower.subgroup S₂) (tower.isOpen S₂)

/-- The relative subgroup `relSubgroup h` has finite index in `tower.subgroup S₁`. -/
instance relSubgroup_finiteIndex {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    (tower.relSubgroup h).FiniteIndex := by
  have := tower.finiteIndex S₂
  exact inferInstanceAs ((tower.subgroup S₂).subgroupOf _).FiniteIndex

end Basic

private noncomputable def subgroupOfMap {G : Type*} [Group G] [TopologicalSpace G]
    {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [DistribMulAction G T] [ContinuousSMul G T]
    {U V : Subgroup G} (hVU : V ≤ U) : H1 V T →+ H1 (V.subgroupOf U) T :=
  explicitMap1 V T (V.subgroupOf U) T
    (Subgroup.subgroupOfContinuousMulEquivOfLe hVU : V.subgroupOf U →ₜ* V)
    (AddMonoidHom.id T) continuous_id
    (by
      simpa only [AddMonoidHom.id_apply, ContinuousMonoidHom.coe_coe, MonoidHom.coe_ofClass] using
        Subgroup.subgroupOfContinuousMulEquivOfLe_smul (M := T) hVU)

private theorem explicitCor1Le_eq_comp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [DistribMulAction G T] [ContinuousSMul G T]
    (U V : Subgroup G) (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex]
    (hV : IsOpen ((V.subgroupOf U : Subgroup U) : Set U)) (x : H1 V T) :
    explicitCor1Le G T U V hVU hV x =
      explicitCor1 U T (V.subgroupOf U) hV (subgroupOfMap hVU x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ f => rw [explicitCor1Le_mk, subgroupOfMap, explicitMap1_mk, explicitCor1_mk]

private theorem explicitCor1_explicitMap1_equiv
    {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    {H : Type*} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [DistribMulAction H M] [ContinuousSMul H M]
    (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (V : Subgroup H) [V.FiniteIndex] (hV : IsOpen (V : Set H))
    (e : H ≃ₜ* G) (heU : ∀ h : H, h ∈ V ↔ e h ∈ U)
    (f : M →+ M) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f ((e : H →ₜ* G) h • m) = h • f m)
    (eUV : V →ₜ* U) (heUV : ∀ v : V, (eUV v : G) = e (v : H)) (x : H1 U M) :
    explicitMap1 G M H M (e : H →ₜ* G) f hf hequiv (explicitCor1 G M U hU x) =
      explicitCor1 H M V hV
        (explicitMap1 U M V M eUV f hf
          (fun v m => by
            change f ((eUV v : G) • m) = (v : H) • f m
            rw [heUV v]; exact hequiv (v : H) m) x) := by
  let E : H ⧸ V ≃ G ⧸ U := Quotient.congr e.toEquiv fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change a⁻¹ * b ∈ V ↔ (e a)⁻¹ * e b ∈ U
    rw [heU, map_mul, map_inv]
  have hE (h : H) : E (QuotientGroup.mk h) = QuotientGroup.mk (e h) := rfl
  let tH : H ⧸ V → H := Quotient.out
  let tG : G ⧸ U → G := fun q => e (tH (E.symm q))
  have htG (q : G ⧸ U) : (QuotientGroup.mk (tG q) : G ⧸ U) = q := by
    change QuotientGroup.mk (e (tH (E.symm q))) = q
    rw [← hE, QuotientGroup.out_eq', Equiv.apply_symm_apply]
  let _ : Fintype (G ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  let _ : Fintype (H ⧸ V) := Subgroup.fintypeQuotientOfFiniteIndex
  rw [explicitCor1_eq_transversal G M U tG htG hU]
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitCor1Transversal_mk, explicitMap1_mk, explicitMap1_mk, explicitCor1_mk]
    refine congrArg (fun z : Z1 H M => (z : H1 H M)) (Subtype.ext (funext fun γ => ?_))
    rw [cocyclesMap1_apply, coe_cocyclesCor1, coe_cocyclesCor1, cochainsCor1_apply,
      cochainsCor1_apply, map_sum]
    refine Fintype.sum_equiv E.symm _ _ fun q => ?_
    rw [cocyclesMap1_apply]
    have hsmul : E.symm ((e γ)⁻¹ • q) = γ⁻¹ • E.symm q := by
      apply E.injective
      rw [Equiv.apply_symm_apply]
      obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (E.symm q)
      have hq : q = QuotientGroup.mk (e h) := ((Equiv.symm_apply_eq E).mp hh.symm).trans (hE h)
      rw [← hh, hq]
      change (e γ)⁻¹ • QuotientGroup.mk (e h) = E (QuotientGroup.mk (γ⁻¹ * h))
      rw [hE, map_mul, map_inv]; rfl
    have heq_word :
        (⟨TauCeti.lWord U tG q (e γ), TauCeti.lWord_mem U tG htG q (e γ)⟩ : U) =
          eUV ⟨TauCeti.lWord V tH (E.symm q) γ,
            TauCeti.lWord_mem V tH Quotient.out_eq (E.symm q) γ⟩ := by
      apply Subtype.ext; rw [heUV]; dsimp only
      rw [TauCeti.lWord_def, TauCeti.lWord_def]
      simp only [tG, hsmul, map_mul, map_inv]
    change f (tG q • (c : U → M) ⟨TauCeti.lWord U tG q (e γ), _⟩) =
      tH (E.symm q) • f ((c : U → M) (eUV ⟨TauCeti.lWord V tH (E.symm q) γ, _⟩))
    rw [heq_word]
    exact hequiv (tH (E.symm q)) _

private theorem subgroupInclusion_id_smul {G : Type*} [Group G] [TopologicalSpace G]
    {T : Type*} [AddCommGroup T] [DistribMulAction G T]
    {H S : Subgroup G} (h : H ≤ S) (x : H) (m : T) :
    (AddMonoidHom.id T) (TauCeti.ContinuousMonoidHom.subgroupInclusion h x • m) =
      x • (AddMonoidHom.id T) m := rfl

section Cohomology

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {Q : Type*} (tower : AbelianPrimeTower G Q)
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]

/-- Restriction homomorphism along an inclusion `S₁ ⊆ S₂` in an `AbelianPrimeTower`. -/
noncomputable def towerRes {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    H1 (tower.subgroup S₁) T →+ H1 (tower.subgroup S₂) T :=
  explicitMap1 (tower.subgroup S₁) T (tower.subgroup S₂) T
    (TauCeti.ContinuousMonoidHom.subgroupInclusion (tower.antitone h))
    (AddMonoidHom.id T) continuous_id (subgroupInclusion_id_smul (tower.antitone h))

/-- Defining equation of `towerRes`. -/
theorem towerRes_def {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    tower.towerRes (T := T) h =
      explicitMap1 (tower.subgroup S₁) T (tower.subgroup S₂) T
        (TauCeti.ContinuousMonoidHom.subgroupInclusion (tower.antitone h))
        (AddMonoidHom.id T) continuous_id
        (fun x m => by
          simp only [AddMonoidHom.id_apply, Subgroup.smul_def,
            TauCeti.ContinuousMonoidHom.subgroupInclusion_apply, Subgroup.coe_inclusion]) := by
  rw [towerRes]

/-- Restriction along the reflexive inclusion `S ⊆ S` is the identity. -/
@[simp] theorem towerRes_refl (S : Finset Q) :
    tower.towerRes (T := T) (Finset.Subset.refl S) = AddMonoidHom.id _ := by
  rw [towerRes_def]
  refine (explicitMap1_congr_of_eq (tower.subgroup S) T (tower.subgroup S) T
    (TauCeti.ContinuousMonoidHom.subgroupInclusion (tower.antitone (Finset.Subset.refl S)))
    (ContinuousMonoidHom.id (tower.subgroup S)) (AddMonoidHom.id T) (AddMonoidHom.id T)
    (hf := continuous_id) (hq := continuous_id)
    (hφ := subgroupInclusion_id_smul (tower.antitone (Finset.Subset.refl S)))
    (hψ := fun _ _ => rfl)
    (TauCeti.ContinuousMonoidHom.subgroupInclusion_refl (tower.subgroup S)) rfl).trans ?_
  exact explicitMap1_id _ _ (fun _ _ => rfl)

/-- Restriction is functorial with respect to composition of inclusions. -/
theorem towerRes_trans {S₁ S₂ S₃ : Finset Q} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    (tower.towerRes (T := T) h₂₃).comp (tower.towerRes h₁₂) =
      tower.towerRes (h₁₂.trans h₂₃) := by
  rw [towerRes_def, towerRes_def, towerRes_def,
    ← explicitMap1_comp (tower.subgroup S₁) T (tower.subgroup S₂) T _ _ _ _ (tower.subgroup S₃) T]
  exact explicitMap1_congr_of_eq _ _ _ _ _ _ _ _
    (TauCeti.ContinuousMonoidHom.subgroupInclusion_comp_subgroupInclusion
      (tower.antitone h₂₃) (tower.antitone h₁₂)) rfl

/-- Pointwise transitivity of `towerRes`. -/
@[simp] theorem towerRes_towerRes {S₁ S₂ S₃ : Finset Q} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃)
    (x : H1 (tower.subgroup S₁) T) :
    tower.towerRes h₂₃ (tower.towerRes h₁₂ x) = tower.towerRes (h₁₂.trans h₂₃) x :=
  DFunLike.congr_fun (tower.towerRes_trans h₁₂ h₂₃) x

variable [IsTopologicalGroup G]

/-- Corestriction homomorphism along an inclusion `S₁ ⊆ S₂` in an `AbelianPrimeTower`. -/
noncomputable def towerCor {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    H1 (tower.subgroup S₂) T →+ H1 (tower.subgroup S₁) T :=
  explicitCor1Le G T (tower.subgroup S₁) (tower.subgroup S₂) (tower.antitone h)
    (Subgroup.subgroupOf_isOpen (tower.subgroup S₁) (tower.subgroup S₂) (tower.isOpen S₂))

/-- Defining equation of `towerCor`. -/
theorem towerCor_def {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    tower.towerCor (T := T) h =
      explicitCor1Le G T (tower.subgroup S₁) (tower.subgroup S₂) (tower.antitone h)
        (Subgroup.subgroupOf_isOpen (tower.subgroup S₁) (tower.subgroup S₂) (tower.isOpen S₂)) := by
  rw [towerCor]

/-- **`cor ∘ res = [U(S₁) : U(S₂)] • id`** on `H¹(U(S₁), T)`. -/
theorem towerCor_comp_towerRes {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂)
    (x : H1 (tower.subgroup S₁) T) :
    tower.towerCor h (tower.towerRes h x) =
      (tower.subgroup S₂).relIndex (tower.subgroup S₁) • x := by
  let U := tower.subgroup S₁; let V := tower.subgroup S₂
  have hVU : V ≤ U := tower.antitone h
  have hres : subgroupOfMap hVU (tower.towerRes h x) = explicitRes1 U T (V.subgroupOf U) x := by
    rw [explicitRes1_eq_explicitMap1, towerRes_def, subgroupOfMap, ← AddMonoidHom.comp_apply,
      ← explicitMap1_comp U T V T _ _ _ _ (V.subgroupOf U) T]
    exact DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun _ => rfl) rfl) x
  rw [towerCor_def, explicitCor1Le_eq_comp, hres, explicitCor1_comp_res1, Subgroup.relIndex]

/-- Corestriction along the reflexive inclusion `S ⊆ S` is the identity. -/
@[simp] theorem towerCor_refl (S : Finset Q) :
    tower.towerCor (T := T) (Finset.Subset.refl S) = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun x => by
    have h := tower.towerCor_comp_towerRes (T := T) (Finset.Subset.refl S) x
    rw [tower.towerRes_refl, AddMonoidHom.id_apply, Subgroup.relIndex_self, one_smul] at h
    exact h

/-- Transitivity of corestriction along `S₁ ⊆ S₂ ⊆ S₃`. -/
theorem towerCor_trans {S₁ S₂ S₃ : Finset Q} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    (tower.towerCor (T := T) h₁₂).comp (tower.towerCor h₂₃) =
      tower.towerCor (h₁₂.trans h₂₃) := by
  let U := tower.subgroup S₁; let V := tower.subgroup S₂; let W := tower.subgroup S₃
  have hVU : V ≤ U := tower.antitone h₁₂
  have hWV : W ≤ V := tower.antitone h₂₃
  have hWU : W ≤ U := tower.antitone (h₁₂.trans h₂₃)
  let V' : Subgroup U := V.subgroupOf U; let W' : Subgroup U := W.subgroupOf U
  have hW'V' : W' ≤ V' := fun _ hu => hWV hu
  have hV'open : IsOpen (V' : Set U) := tower.relSubgroup_isOpen h₁₂
  have hW'open : IsOpen (W' : Set U) := tower.relSubgroup_isOpen (h₁₂.trans h₂₃)
  have : V'.FiniteIndex := tower.relSubgroup_finiteIndex h₁₂
  have : W'.FiniteIndex := tower.relSubgroup_finiteIndex (h₁₂.trans h₂₃)
  have : (W.subgroupOf V).FiniteIndex := tower.relSubgroup_finiteIndex h₂₃
  have : (W'.subgroupOf V').FiniteIndex :=
    ⟨(Subgroup.relIndex_subgroupOf hVU).trans_ne Subgroup.FiniteIndex.index_ne_zero⟩
  have htrans := explicitCor1_trans U T V' W' hW'V' hV'open hW'open
  refine AddMonoidHom.ext fun x => ?_
  change tower.towerCor h₁₂ (tower.towerCor h₂₃ x) = tower.towerCor (h₁₂.trans h₂₃) x
  rw [towerCor_def, towerCor_def, towerCor_def, explicitCor1Le_eq_comp, explicitCor1Le_eq_comp,
    explicitCor1Le_eq_comp]
  let eV : V' ≃ₜ* V := Subgroup.subgroupOfContinuousMulEquivOfLe hVU
  let eSub : W'.subgroupOf V' →ₜ* W.subgroupOf V :=
    { toFun := fun w => ⟨eV w.1, w.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := Continuous.subtype_mk (eV.continuous.comp continuous_subtype_val) _ }
  have hstep :
      subgroupOfMap hVU (explicitCor1 V T (W.subgroupOf V) (tower.relSubgroup_isOpen h₂₃)
        (subgroupOfMap hWV x)) =
      explicitCor1Le U T V' W' hW'V' (Subgroup.subgroupOf_isOpen V' W' hW'open)
        (subgroupOfMap hWU x) := by
    rw [subgroupOfMap, explicitCor1_explicitMap1_equiv (W.subgroupOf V)
      (tower.relSubgroup_isOpen h₂₃) (W'.subgroupOf V') (Subgroup.subgroupOf_isOpen V' W' hW'open)
      eV (fun _ => Iff.rfl) (AddMonoidHom.id T) continuous_id
      (by simpa only [AddMonoidHom.id_apply, ContinuousMonoidHom.coe_coe,
        MonoidHom.coe_ofClass] using
        Subgroup.subgroupOfContinuousMulEquivOfLe_smul (M := T) hVU) eSub (fun _ => rfl),
      explicitCor1Le_eq_comp]
    congr 1
    induction x using QuotientAddGroup.induction_on with
    | _ c =>
      rw [subgroupOfMap, subgroupOfMap, subgroupOfMap, explicitMap1_mk, explicitMap1_mk,
        explicitMap1_mk, explicitMap1_mk]
      exact congrArg (fun z : Z1 (W'.subgroupOf V') T => (z : H1 (W'.subgroupOf V') T))
        (Subtype.ext (funext fun _ => by simp only [cocyclesMap1_apply]; rfl))
  rw [hstep]
  exact (DFunLike.congr_fun htrans (subgroupOfMap hWU x)).symm

/-- Pointwise transitivity of `towerCor`. -/
@[simp] theorem towerCor_towerCor {S₁ S₂ S₃ : Finset Q} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃)
    (x : H1 (tower.subgroup S₃) T) :
    tower.towerCor h₁₂ (tower.towerCor h₂₃ x) = tower.towerCor (h₁₂.trans h₂₃) x :=
  DFunLike.congr_fun (tower.towerCor_trans h₁₂ h₂₃) x

/-- **`res ∘ cor = ∑_{u ∈ U(S₁)/U(S₂)} t(u) • x`** on `H¹(U(S₂), T)`. -/
theorem towerRes_comp_towerCor_eq_sum {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂)
    [Fintype (tower.subgroup S₁ ⧸ tower.relSubgroup h)]
    (t : tower.subgroup S₁ ⧸ tower.relSubgroup h → tower.subgroup S₁)
    (ht : ∀ u, (QuotientGroup.mk (t u) : tower.subgroup S₁ ⧸ tower.relSubgroup h) = u)
    (x : H1 (tower.subgroup S₂) T) :
    tower.towerRes h (tower.towerCor h x) =
      ∑ u : tower.subgroup S₁ ⧸ tower.relSubgroup h, (t u : G) • x := by
  let U := tower.subgroup S₁; let V := tower.subgroup S₂
  have hVU : V ≤ U := tower.antitone h
  let V' : Subgroup U := V.subgroupOf U
  let e : V' ≃ₜ* V := Subgroup.subgroupOfContinuousMulEquivOfLe hVU
  have heBack : ∀ (v : V) (m : T),
      (AddMonoidHom.id T) ((e.symm : V →ₜ* V') v • m) = v • (AddMonoidHom.id T) m :=
    fun _ _ => rfl
  let eBack : H1 V' T →+ H1 V T :=
    explicitMap1 V' T V T (e.symm : V →ₜ* V') (AddMonoidHom.id T) continuous_id heBack
  have hres_eq : tower.towerRes (T := T) h = eBack.comp (explicitRes1 U T V') := by
    refine AddMonoidHom.ext fun y => ?_
    induction y using QuotientAddGroup.induction_on with
    | _ c =>
      rw [towerRes_def, AddMonoidHom.comp_apply, explicitRes1_mk, explicitMap1_mk, explicitMap1_mk]
      exact congrArg (fun z : Z1 V T => (z : H1 V T))
        (Subtype.ext (funext fun _ => by simp only [cocyclesMap1_apply]; rfl))
  rw [towerCor_def, explicitCor1Le_eq_comp, DFunLike.congr_fun hres_eq _, AddMonoidHom.comp_apply]
  have hnorm := explicitRes1_explicitCor1_of_normal U T V'
    (Subgroup.subgroupOf_isOpen U V (tower.isOpen S₂)) t ht (subgroupOfMap hVU x)
  rw [hnorm, map_sum]
  have huniv : @Finset.univ (U ⧸ V') Subgroup.fintypeQuotientOfFiniteIndex =
      @Finset.univ (U ⧸ V') ‹_› := by
    congr 1; exact Subsingleton.elim _ _
  rw [huniv]
  refine Finset.sum_congr rfl fun u _ => ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [subgroupOfMap, explicitMap1_mk, smul_mk, explicitMap1_mk, smul_mk]
    refine congrArg (fun z : Z1 V T => (z : H1 V T)) (Subtype.ext (funext fun v => ?_))
    simp only [cocyclesMap1_apply, AddMonoidHom.id_apply, DistribSMul.toAddMonoidHom_apply,
      Subgroup.inverseConjugationHom_apply]
    rfl

/-- Conjugation by `g : G` commutes with `towerCor`. -/
theorem towerCor_smul_conj {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (g : G)
    (x : H1 (tower.subgroup S₂) T) :
    g • tower.towerCor h x = tower.towerCor h (g • x) := by
  let U := tower.subgroup S₁; let V := tower.subgroup S₂
  have _hVU : V ≤ U := tower.antitone h
  let V' : Subgroup U := V.subgroupOf U
  let conjU : U ≃ₜ* U :=
    { toFun := Subgroup.inverseConjugationHom U g
      invFun := Subgroup.inverseConjugationHom U g⁻¹
      left_inv := fun u => by ext; simp [Subgroup.inverseConjugationHom_apply]; group
      right_inv := fun u => by ext; simp [Subgroup.inverseConjugationHom_apply]; group
      map_mul' := (Subgroup.inverseConjugationHom U g).map_mul'
      continuous_toFun := (Subgroup.inverseConjugationHom U g).continuous_toFun
      continuous_invFun := (Subgroup.inverseConjugationHom U g⁻¹).continuous_toFun }
  have hmem : ∀ u : U, u ∈ V' ↔ conjU u ∈ V' := fun u => by
    constructor
    · intro hu
      change ((U.inverseConjugationHom g u : U) : G) ∈ V
      rw [Subgroup.inverseConjugationHom_apply]
      exact (tower.normal S₂).conj_mem' (u : G) hu g
    · intro hu
      have hu' : ((U.inverseConjugationHom g u : U) : G) ∈ V := hu
      rw [Subgroup.inverseConjugationHom_apply] at hu'
      have h' := (tower.normal S₂).conj_mem _ hu' g
      change (u : G) ∈ V
      simpa [mul_assoc] using h'
  let conjV' : V' →ₜ* V' :=
    { toFun := fun v => ⟨conjU v.1, (hmem v.1).mp v.2⟩
      map_one' := by ext; simp [conjU]
      map_mul' := fun _ _ => by ext; simp [conjU]; group
      continuous_toFun := Continuous.subtype_mk (conjU.continuous.comp continuous_subtype_val) _ }
  have hcontg : Continuous (DistribSMul.toAddMonoidHom T g) := continuous_const_smul g
  have hconjU_equiv : ∀ (u : U) (m : T),
      (DistribSMul.toAddMonoidHom T g) ((conjU : U →ₜ* U) u • m) =
        u • (DistribSMul.toAddMonoidHom T g) m :=
    fun u m => Subgroup.inverseConjugationHom_smul U g u m
  have hconjU_eq : ∀ y : H1 U T, g • y =
      explicitMap1 U T U T (conjU : U →ₜ* U) (DistribSMul.toAddMonoidHom T g) hcontg
        hconjU_equiv y := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | _ c =>
      refine (smul_mk U g c).trans ((Eq.trans ?_ (explicitMap1_mk U T U T (conjU : U →ₜ* U)
        (DistribSMul.toAddMonoidHom T g) hcontg hconjU_equiv c).symm))
      exact congrArg (fun z : Z1 U T => (z : H1 U T)) (Subtype.ext (funext fun u =>
        (cocyclesMap1_apply _ _ _ _ _ _ _ _ c u).trans
          (cocyclesMap1_apply _ _ _ _ _ _ _ _ c u).symm))
  rw [towerCor_def, explicitCor1Le_eq_comp, explicitCor1Le_eq_comp, hconjU_eq]
  rw [explicitCor1_explicitMap1_equiv V' (tower.relSubgroup_isOpen h)
    V' (tower.relSubgroup_isOpen h) conjU hmem (DistribSMul.toAddMonoidHom T g) hcontg
    hconjU_equiv conjV' (fun _ => rfl)]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [subgroupOfMap, explicitMap1_mk, smul_mk]
    refine congrArg (fun z : Z1 V' T => (z : H1 V' T)) (Subtype.ext (funext fun v => ?_))
    simp only [cocyclesMap1_apply, AddMonoidHom.id_apply, DistribSMul.toAddMonoidHom_apply,
      Subgroup.inverseConjugationHom_apply]
    congr 1
    apply congrArg (c : V → T)
    ext
    change ((U.inverseConjugationHom g v.1 : U) : G) = _
    rw [Subgroup.inverseConjugationHom_apply]
    rfl

/-- Conjugation by `g : G` commutes with `towerRes`. -/
theorem towerRes_smul_conj {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (g : G)
    (x : H1 (tower.subgroup S₁) T) :
    tower.towerRes h (g • x) = g • tower.towerRes h x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [towerRes_def, smul_mk, explicitMap1_mk, explicitMap1_mk, smul_mk]
    refine congrArg (fun z : Z1 (tower.subgroup S₂) T => (z : H1 (tower.subgroup S₂) T))
      (Subtype.ext (funext fun v => ?_))
    simp only [cocyclesMap1_apply, AddMonoidHom.id_apply, DistribSMul.toAddMonoidHom_apply,
      Subgroup.inverseConjugationHom_apply, TauCeti.ContinuousMonoidHom.subgroupInclusion_apply]
    rfl

/-- Because `G / subgroup S` is abelian, the conjugation actions of `g, h : G` on
`H¹(subgroup S, T)` commute. -/
theorem smul_comm_of_abelian (S : Finset Q) (g h : G) (x : H1 (tower.subgroup S) T) :
    g • (h • x) = h • (g • x) := by
  calc
    g • (h • x) = (g * h) • x := (mul_smul g h x).symm
    _ = ((g * h * g⁻¹ * h⁻¹) * (h * g)) • x := by group
    _ = (g * h * g⁻¹ * h⁻¹) • ((h * g) • x) := mul_smul _ _ x
    _ = (h * g) • x :=
      smul_eq_self_of_mem (tower.subgroup S) ⟨g * h * g⁻¹ * h⁻¹, tower.abelian S g h⟩ _
    _ = h • (g • x) := mul_smul h g x

omit [IsTopologicalGroup G] in
/-- Restriction `towerRes` is natural in continuous `G`-equivariant coefficient maps. -/
theorem towerRes_explicitCoeff1
    {T' : Type*} [AddCommGroup T'] [TopologicalSpace T'] [IsTopologicalAddGroup T']
    [DistribMulAction G T'] [ContinuousSMul G T']
    (f : T →+[G] T') (hf : Continuous f) {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂)
    (x : H1 (tower.subgroup S₁) T) :
    tower.towerRes h
        (explicitMap1 (tower.subgroup S₁) T (tower.subgroup S₁) T'
          (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
          (fun u m => f.map_smul (u : G) m) x) =
      explicitMap1 (tower.subgroup S₂) T (tower.subgroup S₂) T'
        (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
        (fun u m => f.map_smul (u : G) m) (tower.towerRes h x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [towerRes_def]
    refine (congrArg _ (explicitMap1_mk _ _ _ _ _ _ _ _ c)).trans ?_
    refine (explicitMap1_mk _ _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (explicitMap1_mk _ _ _ _ _ _ _ _ c)).symm
    refine Eq.trans ?_ (explicitMap1_mk _ _ _ _ _ _ _ _ _).symm
    refine congrArg (fun z : Z1 (tower.subgroup S₂) T' => (z : H1 (tower.subgroup S₂) T'))
      (Subtype.ext (funext fun v => ?_))
    refine (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ v).trans ?_
    refine (congrArg (AddMonoidHom.id T') (cocyclesMap1_apply _ _ _ _ _ _ _ _ c _)).trans ?_
    refine Eq.trans ?_ (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ v).symm
    refine Eq.trans ?_ (congrArg f.toAddMonoidHom (cocyclesMap1_apply _ _ _ _ _ _ _ _ c _)).symm
    rfl

/-- Corestriction `towerCor` is natural in continuous `G`-equivariant coefficient maps. -/
theorem towerCor_explicitCoeff1
    {T' : Type*} [AddCommGroup T'] [TopologicalSpace T'] [IsTopologicalAddGroup T']
    [DistribMulAction G T'] [ContinuousSMul G T']
    (f : T →+[G] T') (hf : Continuous f) {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂)
    (x : H1 (tower.subgroup S₂) T) :
    tower.towerCor h
        (explicitMap1 (tower.subgroup S₂) T (tower.subgroup S₂) T'
          (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
          (fun u m => f.map_smul (u : G) m) x) =
      explicitMap1 (tower.subgroup S₁) T (tower.subgroup S₁) T'
        (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
        (fun u m => f.map_smul (u : G) m) (tower.towerCor h x) := by
  rw [towerCor_def, towerCor_def, explicitCor1Le_eq_comp, explicitCor1Le_eq_comp]
  have hstep := explicitCor1_explicitMap1_id (tower.subgroup S₁) T
    ((tower.subgroup S₂).subgroupOf (tower.subgroup S₁))
    (Subgroup.subgroupOf_isOpen (tower.subgroup S₁) (tower.subgroup S₂) (tower.isOpen S₂))
    f.toAddMonoidHom hf (fun u m => f.map_smul (u : G) m)
    (subgroupOfMap (tower.antitone h) x)
  refine Eq.trans ?_ hstep
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [subgroupOfMap, subgroupOfMap]
    refine (congrArg _ (explicitMap1_mk _ _ _ _ _ _ _ _ c)).trans ?_
    refine (explicitMap1_mk _ _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (explicitMap1_mk _ _ _ _ _ _ _ _ c)).symm
    refine Eq.trans ?_ (explicitMap1_mk _ _ _ _ _ _ _ _ _).symm
    refine congrArg (fun z : Z1 ((tower.subgroup S₂).subgroupOf (tower.subgroup S₁)) T' =>
      (z : H1 ((tower.subgroup S₂).subgroupOf (tower.subgroup S₁)) T'))
      (Subtype.ext (funext fun v => ?_))
    refine (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ v).trans ?_
    refine (congrArg (AddMonoidHom.id T') (cocyclesMap1_apply _ _ _ _ _ _ _ _ c _)).trans ?_
    refine Eq.trans ?_ (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ v).symm
    refine Eq.trans ?_ (congrArg f.toAddMonoidHom (cocyclesMap1_apply _ _ _ _ _ _ _ _ c _)).symm
    rfl

section OLinear

variable {O : Type*} [Ring O] [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]

omit [IsTopologicalGroup G] in
/-- `towerRes` commutes with `smulH1`. -/
@[simp] theorem towerRes_smulH1 {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (a : O)
    (x : H1 (tower.subgroup S₁) T) :
    tower.towerRes h (smulH1 a x) = smulH1 a (tower.towerRes h x) := by
  rw [towerRes_def]
  exact explicitMap1_smulH1 _ _ continuous_id (subgroupInclusion_id_smul (tower.antitone h))
    (fun _ _ => rfl) a x

/-- `towerCor` commutes with `smulH1`. -/
@[simp] theorem towerCor_smulH1 {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (a : O)
    (x : H1 (tower.subgroup S₂) T) :
    tower.towerCor h (smulH1 a x) = smulH1 a (tower.towerCor h x) := by
  rw [smulH1_eq_explicitMap1, smulH1_eq_explicitMap1]
  exact tower.towerCor_explicitCoeff1 (coeffSmulHom (G := G) a) (continuous_coeffSmulHom a) h x

end OLinear

end Cohomology

end AbelianPrimeTower

/-! ### Section 3: Frobenius Characteristic Polynomial Euler Factors -/

section EulerFactor

variable {O : Type*} [CommRing O]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]
  [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]

/-- Evaluation of a polynomial `P ∈ O[X]` at the conjugation automorphism `explicitConj1 N g`
acting on `H¹(N, T)`. -/
noncomputable def evalPolyConj (N : Subgroup G) [N.Normal] (P : O[X]) (g : G) :
    H1 N T →+ H1 N T :=
  P.sum fun k a => (smulH1 (G := N) (M := T) a).comp (explicitConj1 N (g ^ k))

/-- Euler factor operator `P(frob⁻¹)` acting on `H¹(N, T)`. -/
noncomputable def eulerFactorOp (N : Subgroup G) [N.Normal] (P : O[X]) (frob : G) :
    H1 N T →+ H1 N T :=
  evalPolyConj N P frob⁻¹

private theorem finset_sum_addMonoidHom_apply {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A →+ B) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Pointwise formula for `evalPolyConj`. -/
theorem evalPolyConj_apply (N : Subgroup G) [N.Normal] (P : O[X]) (g : G) (x : H1 N T) :
    evalPolyConj N P g x = P.sum fun k a => smulH1 a ((g ^ k) • x) := by
  rw [evalPolyConj, Polynomial.sum, Polynomial.sum, finset_sum_addMonoidHom_apply]
  rfl

/-- Defining equation of `eulerFactorOp`. -/
theorem eulerFactorOp_def (N : Subgroup G) [N.Normal] (P : O[X]) (frob : G) :
    eulerFactorOp (T := T) N P frob = evalPolyConj N P frob⁻¹ := by rw [eulerFactorOp]

/-- Pointwise formula for `eulerFactorOp`. -/
@[simp] theorem eulerFactorOp_apply (N : Subgroup G) [N.Normal] (P : O[X]) (frob : G) (x : H1 N T) :
    eulerFactorOp N P frob x = evalPolyConj N P frob⁻¹ x := by rw [eulerFactorOp_def]

/-- Evaluation of the zero polynomial is the zero endomorphism. -/
@[simp] theorem evalPolyConj_zero (N : Subgroup G) [N.Normal] (g : G) :
    evalPolyConj (O := O) (T := T) N 0 g = 0 := by
  rw [evalPolyConj, Polynomial.sum_zero_index]

/-- Evaluation of a monomial `a X^k` is `a • g^k`. -/
@[simp] theorem evalPolyConj_monomial (N : Subgroup G) [N.Normal] (k : ℕ) (a : O) (g : G) :
    evalPolyConj (T := T) N (Polynomial.monomial k a) g =
      (smulH1 (G := N) (M := T) a).comp (explicitConj1 N (g ^ k)) := by
  rw [evalPolyConj]
  exact Polynomial.sum_monomial_index a _ (AddMonoidHom.ext fun x => by simp)

/-- Evaluation of a constant polynomial `C a` is `smulH1 a`. -/
@[simp] theorem evalPolyConj_C (N : Subgroup G) [N.Normal] (a : O) (g : G) :
    evalPolyConj (T := T) N (Polynomial.C a) g = smulH1 a := by
  rw [← Polynomial.monomial_zero_left, evalPolyConj_monomial, pow_zero, explicitConj1_one,
    AddMonoidHom.comp_id]

/-- Evaluation of `1 : O[X]` is the identity endomorphism. -/
@[simp] theorem evalPolyConj_one (N : Subgroup G) [N.Normal] (g : G) :
    evalPolyConj (O := O) (T := T) N 1 g = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun x => by rw [← Polynomial.C_1, evalPolyConj_C, smulH1_one]; rfl

/-- Evaluation of `X : O[X]` at `g` is `explicitConj1 N g`. -/
@[simp] theorem evalPolyConj_X (N : Subgroup G) [N.Normal] (g : G) :
    evalPolyConj (O := O) (T := T) N Polynomial.X g = explicitConj1 N g :=
  AddMonoidHom.ext fun x => by
    rw [Polynomial.X, evalPolyConj_monomial, pow_one, AddMonoidHom.comp_apply, smulH1_one]

/-- Evaluation of `P + Q` is the sum of evaluations. -/
@[simp] theorem evalPolyConj_add (N : Subgroup G) [N.Normal] (P Q : O[X]) (g : G) :
    evalPolyConj (T := T) N (P + Q) g = evalPolyConj N P g + evalPolyConj N Q g := by
  rw [evalPolyConj, evalPolyConj, evalPolyConj]
  exact Polynomial.sum_add_index _ _ _ (fun _ => AddMonoidHom.ext fun x => by simp)
    (fun k a b => AddMonoidHom.ext fun x => smulH1_add a b _)

/-- Evaluation of `-P` is the negation of the evaluation of `P`. -/
@[simp] theorem evalPolyConj_neg_apply (N : Subgroup G) [N.Normal] (P : O[X]) (g : G) (x : H1 N T) :
    evalPolyConj N (-P) g x = -evalPolyConj N P g x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← AddMonoidHom.add_apply, ← evalPolyConj_add, neg_add_cancel, evalPolyConj_zero,
    AddMonoidHom.zero_apply]

/-- Evaluation of a product `P * Q` is the composition of evaluations. -/
theorem evalPolyConj_mul (N : Subgroup G) [N.Normal] (P Q : O[X]) (g : G) :
    evalPolyConj (T := T) N (P * Q) g =
      (evalPolyConj N P g).comp (evalPolyConj N Q g) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, evalPolyConj_add, hp, hq, evalPolyConj_add, AddMonoidHom.add_comp]
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, evalPolyConj_add, hp, hq, evalPolyConj_add, AddMonoidHom.comp_add]
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, evalPolyConj_monomial, evalPolyConj_monomial,
        evalPolyConj_monomial]
      exact AddMonoidHom.ext fun x => by
        simp only [AddMonoidHom.comp_apply, explicitConj1_apply_eq_smul, pow_add, mul_smul]
        rw [smul_smulH1, ← smulH1_mul]

/-- `evalPolyConj N P g` commutes with `smulH1 a`. -/
theorem evalPolyConj_smulH1 (N : Subgroup G) [N.Normal] (P : O[X]) (g : G) (a : O)
    (x : H1 N T) :
    evalPolyConj N P g (smulH1 a x) = smulH1 a (evalPolyConj N P g x) := by
  have h1 := DFunLike.congr_fun (evalPolyConj_mul (T := T) N P (Polynomial.C a) g) x
  have h2 := DFunLike.congr_fun (evalPolyConj_mul (T := T) N (Polynomial.C a) P g) x
  rw [mul_comm] at h1; rw [evalPolyConj_C] at h1 h2
  exact h1.symm.trans h2

/-- If `g` and `h` commute on `H¹(N, T)`, then `evalPolyConj N P g` and `evalPolyConj N Q h`
commute as endomorphisms of `H¹(N, T)`. -/
theorem evalPolyConj_comm (N : Subgroup G) [N.Normal] (P Q : O[X]) (g h : G)
    (hcomm : ∀ x : H1 N T, g • (h • x) = h • (g • x)) :
    (evalPolyConj (T := T) N P g).comp (evalPolyConj N Q h) =
      (evalPolyConj N Q h).comp (evalPolyConj N P g) := by
  have hgm : ∀ (m : ℕ) (y : H1 N T), g • ((h ^ m) • y) = (h ^ m) • (g • y) := by
    intro m; induction m with
    | zero => intro y; simp
    | succ m ihm =>
      intro y; rw [pow_succ', mul_smul, hcomm, ihm, ← mul_smul, ← pow_succ']
  have hpow : ∀ (k m : ℕ) (x : H1 N T), (g ^ k) • ((h ^ m) • x) = (h ^ m) • ((g ^ k) • x) := by
    intro k m; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_smul, ih, hgm, ← mul_smul g, ← pow_succ']
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [evalPolyConj_add, AddMonoidHom.add_comp, AddMonoidHom.comp_add, hp₁, hp₂]
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [evalPolyConj_add, AddMonoidHom.comp_add, AddMonoidHom.add_comp, hq₁, hq₂]
    | monomial m b =>
      exact AddMonoidHom.ext fun x => by
        simp only [evalPolyConj_monomial, AddMonoidHom.comp_apply, explicitConj1_apply_eq_smul]
        rw [smul_smulH1, smul_smulH1, ← smulH1_mul, ← smulH1_mul, mul_comm a b, hpow]

/-- Naturality of `evalPolyConj` under continuous `O`-linear `G`-equivariant coefficient maps. -/
theorem evalPolyConj_map_coeff
    {T' : Type*} [AddCommGroup T'] [TopologicalSpace T'] [IsTopologicalAddGroup T']
    [DistribMulAction G T'] [ContinuousSMul G T']
    [Module O T'] [SMulCommClass G O T'] [ContinuousConstSMul O T']
    (N : Subgroup G) [N.Normal] (f : T →+[G] T') (hf : Continuous f)
    (hO : ∀ (a : O) (t : T), f (a • t) = a • f t)
    (P : O[X]) (g : G) (x : H1 N T) :
    explicitMap1 N T N T' (ContinuousMonoidHom.id N) f.toAddMonoidHom hf
        (fun u t => f.map_smul (u : G) t) (evalPolyConj N P g x) =
      evalPolyConj N P g
        (explicitMap1 N T N T' (ContinuousMonoidHom.id N) f.toAddMonoidHom hf
          (fun u t => f.map_smul (u : G) t) x) := by
  let fN : T →+[N] T' :=
    { toFun := f, map_zero' := f.map_zero', map_add' := f.map_add',
      map_smul' := fun u t => f.map_smul (u : G) t }
  have hfN : explicitMap1 N T N T' (ContinuousMonoidHom.id N) f.toAddMonoidHom hf
      (fun u t => f.map_smul (u : G) t) = explicitCoeff1 N T fN hf := by
    rw [explicitCoeff1_eq_explicitMap1]
    exact explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl rfl
  rw [hfN, evalPolyConj_apply, evalPolyConj_apply, Polynomial.sum, Polynomial.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [explicitCoeff1_smulH1 fN hf hO]
  congr 1
  have hconj := explicitCoeff1_smul_of_map_smul N fN hf (g ^ k) 1
    (fun m => by
      simp only [one_smul]
      exact f.map_smul (g ^ k) m) x
  simpa only [one_smul] using hconj

/-- If `x ∈ H¹(N, T)` is fixed by `g`, then `evalPolyConj N P g x = smulH1 (P.eval 1) x`. -/
theorem evalPolyConj_of_invariant (N : Subgroup G) [N.Normal] (P : O[X]) (g : G)
    {x : H1 N T} (hx : g • x = x) :
    evalPolyConj N P g x = smulH1 (P.eval 1) x := by
  have hpow : ∀ k : ℕ, (g ^ k) • x = x := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, hx]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [evalPolyConj_add, AddMonoidHom.add_apply, hp, hq, Polynomial.eval_add, smulH1_add]
  | monomial n a =>
    rw [evalPolyConj_monomial, AddMonoidHom.comp_apply, explicitConj1_apply_eq_smul, hpow,
      Polynomial.eval_monomial, one_pow, mul_one]

/-- If `x ∈ H¹(N, T)` is fixed by `frob`, then `eulerFactorOp N P frob x = smulH1 (P.eval 1) x`. -/
theorem eulerFactorOp_of_invariant (N : Subgroup G) [N.Normal] (P : O[X]) (frob : G)
    {x : H1 N T} (hx : frob • x = x) :
    eulerFactorOp N P frob x = smulH1 (P.eval 1) x := by
  have hinv : frob⁻¹ • x = x := by
    calc frob⁻¹ • x = frob⁻¹ • (frob • x) := by rw [hx]
      _ = (frob⁻¹ * frob) • x := (mul_smul _ _ _).symm
      _ = x := by simp
  exact evalPolyConj_of_invariant N P frob⁻¹ hinv

/-- Restriction in an `AbelianPrimeTower` commutes with `evalPolyConj`. -/
theorem towerRes_evalPolyConj {Q : Type*} (tower : AbelianPrimeTower G Q)
    {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (P : O[X]) (g : G) (x : H1 (tower.subgroup S₁) T) :
    tower.towerRes h (evalPolyConj (tower.subgroup S₁) P g x) =
      evalPolyConj (tower.subgroup S₂) P g (tower.towerRes h x) := by
  rw [evalPolyConj_apply, evalPolyConj_apply, Polynomial.sum, Polynomial.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tower.towerRes_smulH1, tower.towerRes_smul_conj]

/-- Corestriction in an `AbelianPrimeTower` commutes with `evalPolyConj`. -/
theorem towerCor_evalPolyConj {Q : Type*} (tower : AbelianPrimeTower G Q)
    {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (P : O[X]) (g : G) (x : H1 (tower.subgroup S₂) T) :
    tower.towerCor h (evalPolyConj (tower.subgroup S₂) P g x) =
      evalPolyConj (tower.subgroup S₁) P g (tower.towerCor h x) := by
  rw [evalPolyConj_apply, evalPolyConj_apply, Polynomial.sum, Polynomial.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tower.towerCor_smulH1, ← tower.towerCor_smul_conj]

/-- In an `AbelianPrimeTower`, any two polynomial conjugation operators commute. -/
theorem AbelianPrimeTower.evalPolyConj_comm {Q : Type*} (tower : AbelianPrimeTower G Q)
    (S : Finset Q) (P P' : O[X]) (g h : G) :
    (evalPolyConj (T := T) (tower.subgroup S) P g).comp
        (evalPolyConj (tower.subgroup S) P' h) =
      (evalPolyConj (tower.subgroup S) P' h).comp
        (evalPolyConj (tower.subgroup S) P g) :=
  PaperLib.KolyvaginCohomologySystem.evalPolyConj_comm (tower.subgroup S) P P' g h
    (tower.smul_comm_of_abelian S g h)

/-- In an `AbelianPrimeTower`, any two Euler factor operators commute. -/
theorem AbelianPrimeTower.eulerFactorOp_comm {Q : Type*} (tower : AbelianPrimeTower G Q)
    (S : Finset Q) (P P' : O[X]) (g h : G) :
    (eulerFactorOp (T := T) (tower.subgroup S) P g).comp
        (eulerFactorOp (tower.subgroup S) P' h) =
      (eulerFactorOp (tower.subgroup S) P' h).comp
        (eulerFactorOp (tower.subgroup S) P g) :=
  tower.evalPolyConj_comm S P P' g⁻¹ h⁻¹

end EulerFactor

/-- Reciprocal characteristic polynomial Euler factor `det(I - X · F) = (charpoly F).reverse`
attached to an `O`-linear endomorphism `F`. -/
noncomputable def charpolyEulerFactor {O : Type*} [CommRing O]
    {V : Type*} [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V]
    (F : V →ₗ[O] V) : O[X] :=
  (LinearMap.charpoly F).reverse

/-- Defining equation of `charpolyEulerFactor`. -/
theorem charpolyEulerFactor_def {O : Type*} [CommRing O]
    {V : Type*} [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V]
    (F : V →ₗ[O] V) : charpolyEulerFactor F = (LinearMap.charpoly F).reverse := by
  rw [charpolyEulerFactor]

/-- The constant coefficient of `charpolyEulerFactor F` is `1`. -/
@[simp] theorem charpolyEulerFactor_coeff_zero {O : Type*} [CommRing O]
    {V : Type*} [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V]
    (F : V →ₗ[O] V) : (charpolyEulerFactor F).coeff 0 = 1 := by
  rw [charpolyEulerFactor_def, Polynomial.coeff_zero_reverse,
    (LinearMap.charpoly_monic F).leadingCoeff]

/-- Evaluating `charpolyEulerFactor F` at `0` yields `1`. -/
@[simp] theorem charpolyEulerFactor_eval_zero {O : Type*} [CommRing O]
    {V : Type*} [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V]
    (F : V →ₗ[O] V) : (charpolyEulerFactor F).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, charpolyEulerFactor_coeff_zero]

/-- Evaluating `charpolyEulerFactor F` at `1` agrees with `(LinearMap.charpoly F).eval 1`. -/
theorem charpolyEulerFactor_eval_one {O : Type*} [CommRing O]
    {V : Type*} [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V]
    (F : V →ₗ[O] V) : (charpolyEulerFactor F).eval 1 = (LinearMap.charpoly F).eval 1 := by
  rw [charpolyEulerFactor_def]
  have : Invertible (1 : O) := invertibleOne
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id O) (1 : O) (LinearMap.charpoly F)
  change Polynomial.eval₂ (RingHom.id O) 1 (LinearMap.charpoly F).reverse =
    Polynomial.eval₂ (RingHom.id O) 1 (LinearMap.charpoly F)
  simpa only [invOf_one, one_pow, mul_one] using h

/-- For `F = 0`, the Euler factor `det(I - X · 0)` is the constant polynomial `1`. -/
@[simp] theorem charpolyEulerFactor_zero {O : Type*} [CommRing O] [StrongRankCondition O]
    {V : Type*} [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V] :
    charpolyEulerFactor (0 : V →ₗ[O] V) = 1 := by
  rw [charpolyEulerFactor_def, LinearMap.charpoly_zero]
  ext k
  cases k with
  | zero => simp [Polynomial.coeff_zero_reverse]
  | succ k =>
    simp only [Polynomial.coeff_reverse, Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    change (Polynomial.X (R := O) ^ Module.finrank O V).coeff
      (if k + 1 ≤ (Polynomial.X (R := O) ^ Module.finrank O V).natDegree then
        (Polynomial.X (R := O) ^ Module.finrank O V).natDegree - (k + 1) else k + 1) = 0
    split_ifs with hk
    · have hdeg : (Polynomial.X (R := O) ^ Module.finrank O V).natDegree = Module.finrank O V := by
        simp
      have hne : (Polynomial.X (R := O) ^ Module.finrank O V).natDegree - (k + 1) ≠
          Module.finrank O V := by omega
      simp only [Polynomial.coeff_X_pow, hne, ↓reduceIte]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-! ### Section 4: Euler Systems and Iterated Norm Relations -/

section EulerCohomologyFamilySection

variable {O : Type*} [CommRing O]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Type*}
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]
  [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]

private noncomputable def eulerFactorEnd (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S : Finset Q) (q : Q) :
    AddMonoid.End (H1 (tower.subgroup S) T) :=
  eulerFactorOp (T := T) (tower.subgroup S) (eulerPoly q) (frob q)

private theorem eulerFactorEnd_commute (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S : Finset Q) (q₁ q₂ : Q) :
    Commute (eulerFactorEnd (T := T) tower frob eulerPoly S q₁)
      (eulerFactorEnd (T := T) tower frob eulerPoly S q₂) :=
  tower.eulerFactorOp_comm S (eulerPoly q₁) (eulerPoly q₂) (frob q₁) (frob q₂)

private noncomputable def prodEulerFactorEnd (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S D : Finset Q) :
    AddMonoid.End (H1 (tower.subgroup S) T) :=
  D.noncommProd (eulerFactorEnd (T := T) tower frob eulerPoly S)
    (fun q₁ _ q₂ _ _ => eulerFactorEnd_commute tower frob eulerPoly S q₁ q₂)

/-- Iterated product of commuting Euler factor operators `∏_{q ∈ D} P_q(frob_q⁻¹)` acting on
`H¹(tower.subgroup S, T)`. -/
noncomputable def prodEulerFactorOp (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S D : Finset Q) :
    H1 (tower.subgroup S) T →+ H1 (tower.subgroup S) T :=
  prodEulerFactorEnd (T := T) tower frob eulerPoly S D

/-- The empty product of Euler factor operators is the identity. -/
@[simp] theorem prodEulerFactorOp_empty (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S : Finset Q) :
    prodEulerFactorOp (T := T) tower frob eulerPoly S ∅ = AddMonoidHom.id _ := by
  rw [prodEulerFactorOp, prodEulerFactorEnd]
  exact Finset.noncommProd_empty (β := AddMonoid.End (H1 (tower.subgroup S) T)) _ _

/-- A singleton product of Euler factor operators is a single `eulerFactorOp`. -/
@[simp] theorem prodEulerFactorOp_singleton (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S : Finset Q) (q : Q) :
    prodEulerFactorOp (T := T) tower frob eulerPoly S {q} =
      eulerFactorOp (tower.subgroup S) (eulerPoly q) (frob q) := by
  rw [prodEulerFactorOp, prodEulerFactorEnd]
  exact Finset.noncommProd_singleton (β := AddMonoid.End (H1 (tower.subgroup S) T)) q _

/-- Inserting a fresh prime `q ∉ D` composes `eulerFactorOp` on the left. -/
theorem prodEulerFactorOp_insert [DecidableEq Q] (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S D : Finset Q) {q : Q} (hq : q ∉ D) :
    prodEulerFactorOp (T := T) tower frob eulerPoly S (insert q D) =
      (eulerFactorOp (tower.subgroup S) (eulerPoly q) (frob q)).comp
        (prodEulerFactorOp tower frob eulerPoly S D) := by
  rw [prodEulerFactorOp, prodEulerFactorEnd]
  exact Finset.noncommProd_insert_of_notMem (β :=
    AddMonoid.End (H1 (tower.subgroup S) T)) D q _ _ hq

/-- Disjoint union of prime sets corresponds to composition of `prodEulerFactorOp`. -/
theorem prodEulerFactorOp_union [DecidableEq Q] (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) (S D₁ D₂ : Finset Q) (h : Disjoint D₁ D₂) :
    prodEulerFactorOp (T := T) tower frob eulerPoly S (D₁ ∪ D₂) =
      (prodEulerFactorOp tower frob eulerPoly S D₁).comp
        (prodEulerFactorOp tower frob eulerPoly S D₂) := by
  rw [prodEulerFactorOp, prodEulerFactorEnd]
  exact Finset.noncommProd_union_of_disjoint (β := AddMonoid.End (H1 (tower.subgroup S) T)) h _ _

/-- Corestriction commutes with `prodEulerFactorOp`. -/
theorem towerCor_prodEulerFactorOp (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂)
    (D : Finset Q) (x : H1 (tower.subgroup S₂) T) :
    tower.towerCor h (prodEulerFactorOp tower frob eulerPoly S₂ D x) =
      prodEulerFactorOp tower frob eulerPoly S₁ D (tower.towerCor h x) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert q D hq ih =>
    rw [prodEulerFactorOp_insert _ _ _ _ _ hq, prodEulerFactorOp_insert _ _ _ _ _ hq,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, eulerFactorOp_apply, eulerFactorOp_apply,
      towerCor_evalPolyConj, ih]

/-- Restriction commutes with `prodEulerFactorOp`. -/
theorem towerRes_prodEulerFactorOp (tower : AbelianPrimeTower G Q)
    (frob : Q → G) (eulerPoly : Q → O[X]) {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂)
    (D : Finset Q) (x : H1 (tower.subgroup S₁) T) :
    tower.towerRes h (prodEulerFactorOp tower frob eulerPoly S₁ D x) =
      prodEulerFactorOp tower frob eulerPoly S₂ D (tower.towerRes h x) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert q D hq ih =>
    rw [prodEulerFactorOp_insert _ _ _ _ _ hq, prodEulerFactorOp_insert _ _ _ _ _ hq,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, eulerFactorOp_apply, eulerFactorOp_apply,
      towerRes_evalPolyConj, ih]

end EulerCohomologyFamilySection

/-- An **Euler system** for `(O, T)` over an `AbelianPrimeTower G Q` with Frobenius elements
`frob : Q → G` and Euler polynomials `eulerPoly : Q → O[X]`. -/
structure EulerCohomologyFamily (O : Type*) [CommRing O]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Q : Type*} [DecidableEq Q]
    (T : Type*) [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [DistribMulAction G T] [ContinuousSMul G T]
    [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]
    (tower : AbelianPrimeTower G Q) (frob : Q → G) (eulerPoly : Q → O[X]) where
  /-- The cohomology class at level `S : Finset Q`. -/
  classAt : ∀ S : Finset Q, H1 (tower.subgroup S) T
  /-- Single-prime corestriction norm relation. -/
  norm_rel : ∀ (S : Finset Q) (q : Q) (_hq : q ∉ S),
    tower.towerCor (Finset.subset_insert q S) (classAt (insert q S)) =
      eulerFactorOp (tower.subgroup S) (eulerPoly q) (frob q) (classAt S)

namespace EulerCohomologyFamily

section EulerCohomologyFamilyOps

variable {O : Type*} [CommRing O]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Type*}
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]
  [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]

private theorem towerCor_cast {tower : AbelianPrimeTower G Q} {S₁ S₂ S₂' : Finset Q}
    (h : S₁ ⊆ S₂) (hEq : S₂ = S₂') (f : ∀ S, H1 (tower.subgroup S) T) :
    tower.towerCor h (f S₂) = tower.towerCor (hEq ▸ h) (f S₂') := by subst hEq; rfl

variable [DecidableEq Q] {tower : AbelianPrimeTower G Q} {frob : Q → G} {eulerPoly : Q → O[X]}

/-- Two Euler systems with identical cohomology classes at every finite prime set are equal. -/
@[ext] theorem ext {c₁ c₂ : EulerCohomologyFamily O T tower frob eulerPoly}
    (h : ∀ S : Finset Q, c₁.classAt S = c₂.classAt S) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact funext h

/-- **Iterated Euler system norm relation**: for any `S₁ ⊆ S₂`, corestricting `classAt S₂` to `S₁`
applies the product of Euler factor operators over `S₂ \ S₁`. -/
theorem cor_eq_prod_eulerFactor (c : EulerCohomologyFamily O T tower frob eulerPoly)
    {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) :
    tower.towerCor h (c.classAt S₂) =
      prodEulerFactorOp tower frob eulerPoly S₁ (S₂ \ S₁) (c.classAt S₁) := by
  suffices haux : ∀ (D : Finset Q), Disjoint S₁ D →
      tower.towerCor (Finset.subset_union_left (s₁ := S₁) (s₂ := D)) (c.classAt (S₁ ∪ D)) =
        prodEulerFactorOp tower frob eulerPoly S₁ D (c.classAt S₁) by
    rw [← haux (S₂ \ S₁) Finset.disjoint_sdiff]
    exact (towerCor_cast (tower := tower) Finset.subset_union_left
      (Finset.union_sdiff_of_subset h) c.classAt).symm
  intro D; induction D using Finset.induction_on with
  | empty =>
    intro _
    rw [towerCor_cast (tower := tower) Finset.subset_union_left (Finset.union_empty S₁) c.classAt,
      tower.towerCor_refl, prodEulerFactorOp_empty]
  | insert q D hqD ih =>
    intro hdisj
    have hqS₁ : q ∉ S₁ := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self q D)
    have hdisjD : Disjoint S₁ D := Disjoint.mono_right (Finset.subset_insert q D) hdisj
    have hqU : q ∉ S₁ ∪ D := by simp [hqS₁, hqD]
    have hsub1 : S₁ ⊆ S₁ ∪ D := Finset.subset_union_left
    have hsub2 : S₁ ∪ D ⊆ insert q (S₁ ∪ D) := Finset.subset_insert q (S₁ ∪ D)
    calc
      tower.towerCor (Finset.subset_union_left (s₁ := S₁) (s₂ := insert q D))
          (c.classAt (S₁ ∪ insert q D))
          = tower.towerCor (hsub1.trans hsub2) (c.classAt (insert q (S₁ ∪ D))) :=
            towerCor_cast (tower := tower) Finset.subset_union_left (Finset.union_insert q S₁ D) _
      _ = tower.towerCor hsub1 (tower.towerCor hsub2 (c.classAt (insert q (S₁ ∪ D)))) :=
            (tower.towerCor_towerCor hsub1 hsub2 _).symm
      _ = tower.towerCor hsub1 (eulerFactorOp (tower.subgroup (S₁ ∪ D)) (eulerPoly q) (frob q)
            (c.classAt (S₁ ∪ D))) := by rw [c.norm_rel (S₁ ∪ D) q hqU]
      _ = eulerFactorOp (tower.subgroup S₁) (eulerPoly q) (frob q)
            (tower.towerCor hsub1 (c.classAt (S₁ ∪ D))) :=
            towerCor_evalPolyConj tower hsub1 (eulerPoly q) (frob q)⁻¹ _
      _ = eulerFactorOp (tower.subgroup S₁) (eulerPoly q) (frob q)
            (prodEulerFactorOp tower frob eulerPoly S₁ D (c.classAt S₁)) := by rw [ih hdisjD]
      _ = prodEulerFactorOp tower frob eulerPoly S₁ (insert q D) (c.classAt S₁) := by
            rw [prodEulerFactorOp_insert tower frob eulerPoly S₁ D hqD, AddMonoidHom.comp_apply]

section MapCoeff

variable {T' : Type*} [AddCommGroup T'] [TopologicalSpace T'] [IsTopologicalAddGroup T']
  [DistribMulAction G T'] [ContinuousSMul G T']
  [Module O T'] [SMulCommClass G O T'] [ContinuousConstSMul O T']

/-- Functorial pushforward of an Euler system along a continuous `O`-linear `G`-equivariant
coefficient homomorphism `f : T →+[G] T'`. -/
noncomputable def mapCoeff (c : EulerCohomologyFamily O T tower frob eulerPoly)
    (f : T →+[G] T') (hf : Continuous f) (hO : ∀ (a : O) (t : T), f (a • t) = a • f t) :
    EulerCohomologyFamily O T' tower frob eulerPoly where
  classAt S := explicitMap1 (tower.subgroup S) T (tower.subgroup S) T'
    (ContinuousMonoidHom.id _) f.toAddMonoidHom hf (fun u t => f.map_smul (u : G) t) (c.classAt S)
  norm_rel S q hq := by
    rw [tower.towerCor_explicitCoeff1 f hf (Finset.subset_insert q S), c.norm_rel S q hq,
      eulerFactorOp_apply, eulerFactorOp_apply, evalPolyConj_map_coeff _ f hf hO]

/-- Pointwise formula for `EulerCohomologyFamily.mapCoeff`. -/
@[simp] theorem mapCoeff_classAt (c : EulerCohomologyFamily O T tower frob eulerPoly)
    (f : T →+[G] T') (hf : Continuous f) (hO : ∀ (a : O) (t : T), f (a • t) = a • f t)
    (S : Finset Q) :
    (c.mapCoeff f hf hO).classAt S = explicitMap1 (tower.subgroup S) T (tower.subgroup S) T'
      (ContinuousMonoidHom.id _) f.toAddMonoidHom hf
      (fun u t => f.map_smul (u : G) t) (c.classAt S) := by rw [mapCoeff]

end MapCoeff

/-- The zero Euler system. -/
def zero : EulerCohomologyFamily O T tower frob eulerPoly where
  classAt _ := 0
  norm_rel _ _ _ := by simp

/-- Pointwise sum of two Euler systems. -/
def add (c₁ c₂ : EulerCohomologyFamily O T tower frob eulerPoly) :
    EulerCohomologyFamily O T tower frob eulerPoly where
  classAt S := c₁.classAt S + c₂.classAt S
  norm_rel S q hq := by rw [map_add, map_add, c₁.norm_rel S q hq, c₂.norm_rel S q hq]

/-- Pointwise negation of an Euler system. -/
def neg (c : EulerCohomologyFamily O T tower frob eulerPoly)
    : EulerCohomologyFamily O T tower frob eulerPoly where
  classAt S := -c.classAt S
  norm_rel S q hq := by rw [map_neg, map_neg, c.norm_rel S q hq]

/-- Scalar multiplication of an Euler system by an element of `O`. -/
noncomputable def smul (a : O) (c : EulerCohomologyFamily O T tower frob eulerPoly) :
    EulerCohomologyFamily O T tower frob eulerPoly where
  classAt S := smulH1 a (c.classAt S)
  norm_rel S q hq := by
    rw [tower.towerCor_smulH1, c.norm_rel S q hq, eulerFactorOp_apply, eulerFactorOp_apply,
      evalPolyConj_smulH1]

/-- Additive commutative group structure on `EulerCohomologyFamily`. -/
instance instAddCommGroup : AddCommGroup (EulerCohomologyFamily O T tower frob eulerPoly) where
  zero := zero; add := add; neg := neg
  nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
  zsmul := @zsmulRec _ ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec _ ⟨zero⟩ ⟨add⟩)
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  add_assoc _ _ _ := by ext S; exact add_assoc _ _ _
  zero_add _ := by ext S; exact zero_add _
  add_zero _ := by ext S; exact add_zero _
  neg_add_cancel _ := by ext S; exact neg_add_cancel _
  add_comm _ _ := by ext S; exact add_comm _ _

/-- `O`-module structure on `EulerCohomologyFamily`. -/
noncomputable instance instModule : Module O (EulerCohomologyFamily O T tower frob eulerPoly) where
  smul := smul
  one_smul c := by ext S; exact smulH1_one (c.classAt S)
  mul_smul a b c := by ext S; exact smulH1_mul a b (c.classAt S)
  smul_zero a := by ext S; exact map_zero (smulH1 a)
  smul_add a c₁ c₂ := by ext S; exact smulH1_map_add a (c₁.classAt S) (c₂.classAt S)
  add_smul a b c := by ext S; exact smulH1_add a b (c.classAt S)
  zero_smul c := by ext S; exact smulH1_zero (c.classAt S)

/-- Evaluation of `0 : EulerCohomologyFamily` at level `S`. -/
@[simp] theorem zero_classAt (S : Finset Q) :
    (0 : EulerCohomologyFamily O T tower frob eulerPoly).classAt S = 0 := by rfl
/-- Evaluation of `c₁ + c₂` at level `S`. -/
@[simp] theorem add_classAt (c₁ c₂ : EulerCohomologyFamily O T tower frob eulerPoly)
    (S : Finset Q) : (c₁ + c₂).classAt S = c₁.classAt S + c₂.classAt S := by rfl
/-- Evaluation of `-c` at level `S`. -/
@[simp] theorem neg_classAt (c : EulerCohomologyFamily O T tower frob eulerPoly) (S : Finset Q) :
    (-c).classAt S = -c.classAt S := by rfl
/-- Evaluation of `a • c` at level `S`. -/
@[simp] theorem smul_classAt (a : O) (c : EulerCohomologyFamily O T tower frob eulerPoly)
    (S : Finset Q) : (a • c).classAt S = smulH1 a (c.classAt S) := by rfl

end EulerCohomologyFamilyOps

end EulerCohomologyFamily

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev WG30 : Type := Multiplicative (ZMod 30)
private local instance instDiscreteWG30 : TopologicalSpace WG30 := ⊥
private local instance instDiscTopWG30 : DiscreteTopology WG30 := ⟨rfl⟩
private local instance instContMulWG30 : ContinuousMul WG30 := ⟨continuous_of_discreteTopology⟩
private local instance instContInvWG30 : ContinuousInv WG30 := ⟨continuous_of_discreteTopology⟩
private local instance instTopGrpWG30 : IsTopologicalGroup WG30 := {}
private local instance instDiscreteZMod5 : TopologicalSpace (ZMod 5) := ⊥
private local instance instDiscTopZMod5 : DiscreteTopology (ZMod 5) := ⟨rfl⟩
private local instance instContAddZMod5 : ContinuousAdd (ZMod 5) := ⟨continuous_of_discreteTopology⟩
private local instance instContNegZMod5 : ContinuousNeg (ZMod 5) := ⟨continuous_of_discreteTopology⟩
private local instance instTopAddZMod5 : IsTopologicalAddGroup (ZMod 5) := {}
private local instance instTrivAct30 : DistribMulAction WG30 (ZMod 5) :=
  { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl,
    smul_zero := fun _ => rfl, smul_add := fun _ _ _ => rfl }
private local instance instContSMul30 : ContinuousSMul WG30 (ZMod 5) :=
  ⟨continuous_of_discreteTopology⟩
private local instance instSMulComm30 : SMulCommClass WG30 (ZMod 5) (ZMod 5) := ⟨fun _ _ _ => rfl⟩
private local instance instContConstSMul5 : ContinuousConstSMul (ZMod 5) (ZMod 5) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

private def modHom {n d : ℕ} (hd : d ∣ n) : Multiplicative (ZMod n) →* Multiplicative (ZMod d) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom hd (ZMod d)).toAddMonoidHom

private def modKer {n d : ℕ} (hd : d ∣ n) : Subgroup (Multiplicative (ZMod n)) := (modHom hd).ker

private theorem modKer_index {n d : ℕ} [NeZero d] (hd : d ∣ n) : (modKer hd).index = d := by
  have hsurj : Function.Surjective (modHom hd) := fun y => by
    obtain ⟨k, hk⟩ := ZMod.castHom_surjective hd (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd k, by
      change Multiplicative.ofAdd (ZMod.castHom hd (ZMod d) k) = y; rw [hk]; rfl⟩
  rw [modKer, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (modHom hd) hsurj).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private def witnessTower30 : AbelianPrimeTower WG30 (Fin 2) where
  subgroup S :=
    ⨅ q ∈ S, if q = 0 then modKer (show 2 ∣ 30 by decide) else modKer (show 3 ∣ 30 by decide)
  normal _ := ⟨fun _ hn g => by rw [mul_comm, inv_mul_cancel_left]; exact hn⟩
  isOpen _ := isOpen_discrete _
  finiteIndex _ := Subgroup.finiteIndex_of_finite
  base_eq_top := by simp only [Finset.notMem_empty, iInf_false, iInf_top]
  antitone h x hx := by simp only [Subgroup.mem_iInf] at hx ⊢; exact fun q hq => hx q (h hq)
  abelian _ g h := by
    rw [show g * h * g⁻¹ * h⁻¹ = 1 by
      rw [mul_comm g h, mul_assoc h g, mul_inv_cancel, mul_one, mul_inv_cancel]]
    exact one_mem _

private theorem modKer_mem_iff {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (x : Multiplicative (ZMod n)) : x ∈ modKer hd ↔ d ∣ (Multiplicative.toAdd x).val := by
  rw [modKer, MonoidHom.mem_ker, modHom]
  change Multiplicative.ofAdd (ZMod.castHom hd (ZMod d) (Multiplicative.toAdd x)) = 1 ↔ _
  have hcast : ZMod.castHom hd (ZMod d) (Multiplicative.toAdd x) =
      ((Multiplicative.toAdd x).val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x)]
    exact map_natCast _ _
  rw [hcast, ← ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => congrArg Multiplicative.toAdd h, fun h => congrArg Multiplicative.ofAdd h⟩

private theorem witnessTower30_subgroup_pair :
    witnessTower30.subgroup {0, 1} = modKer (show 6 ∣ 30 by decide) := by
  ext x; simp only [witnessTower30, Finset.mem_insert, Finset.mem_singleton, Subgroup.mem_iInf]
  rw [modKer_mem_iff]
  refine ⟨fun hx => ?_, fun hx q hq => ?_⟩
  · have h0 := (modKer_mem_iff (show 2 ∣ 30 by decide) x).mp (by simpa using hx 0 (Or.inl rfl))
    have h1 := (modKer_mem_iff (show 3 ∣ 30 by decide) x).mp (by simpa using hx 1 (Or.inr rfl))
    omega
  · rcases hq with rfl | rfl
    · simp only [↓reduceIte, modKer_mem_iff]; omega
    · simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, modKer_mem_iff]; omega

private theorem witnessTower30_index (T : Finset (Fin 2)) :
    (witnessTower30.subgroup T).index =
      if T = ∅ then 1 else if T = {0} then 2 else if T = {1} then 3 else 6 := by
  have hdec : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by fin_cases T <;> decide
  rcases hdec with rfl | rfl | rfl | rfl
  · rw [witnessTower30.base_eq_top, Subgroup.index_top]; rfl
  · rw [show witnessTower30.subgroup {0} = modKer (show 2 ∣ 30 by decide) by
      simp only [witnessTower30, Finset.mem_singleton, iInf_iInf_eq_left, ↓reduceIte],
      modKer_index]; decide
  · rw [show witnessTower30.subgroup {1} = modKer (show 3 ∣ 30 by decide) by
      simp only [witnessTower30, Finset.mem_singleton, iInf_iInf_eq_left, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ↓reduceIte], modKer_index]; decide
  · rw [witnessTower30_subgroup_pair, modKer_index]; decide

private theorem witnessTower30_relIndex (S : Finset (Fin 2)) (q : Fin 2) (hq : q ∉ S) :
    (witnessTower30.subgroup (insert q S)).relIndex (witnessTower30.subgroup S) =
      if q = 0 then 2 else 3 := by
  have hmul := Subgroup.relIndex_mul_index (witnessTower30.antitone (Finset.subset_insert q S))
  rw [witnessTower30_index, witnessTower30_index] at hmul
  have hdec : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by fin_cases S <;> decide
  have _h01 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = {0, 1} := by decide
  have h10 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by decide
  have h00 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have _h11 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  rcases hdec with rfl | rfl | rfl | rfl <;> fin_cases q <;> simp_all <;> omega

/-- Non-vacuity witness for `AbelianPrimeTower`: `Multiplicative (ZMod 30)` admits a nontrivial
abelian prime tower indexed by `Fin 2` with distinct proper subgroups of indices `2` and `3`. -/
theorem exists_nontrivial_abelianPrimeTower :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (tower : AbelianPrimeTower G (Fin 2)),
      tower.subgroup {0} ≠ ⊤ ∧ tower.subgroup {1} ≠ ⊤ ∧
        tower.subgroup {0} ≠ tower.subgroup {1} := by
  refine ⟨WG30, inferInstance, inferInstance, inferInstance, witnessTower30, ?_, ?_, ?_⟩
  · intro h; have hi := congrArg Subgroup.index h
    rw [witnessTower30_index, Subgroup.index_top] at hi; exact absurd hi (by decide)
  · intro h; have hi := congrArg Subgroup.index h
    rw [witnessTower30_index, Subgroup.index_top] at hi; exact absurd hi (by decide)
  · intro h; have hi := congrArg Subgroup.index h
    rw [witnessTower30_index, witnessTower30_index] at hi; exact absurd hi (by decide)

private noncomputable def witnessClass30 : H1 (witnessTower30.subgroup ∅) (ZMod 5) :=
  (H1EquivOfSmulEqSelf (G := witnessTower30.subgroup ∅) (M := ZMod 5) (fun _ _ => rfl)).symm
    (Additive.ofMul
      { toFun := fun g => Multiplicative.ofAdd (ZMod.castHom (show 5 ∣ 30 by decide) (ZMod 5)
          (Multiplicative.toAdd (g : WG30)))
        map_one' := by simp
        map_mul' := fun a b => by simp [map_add]
        continuous_toFun := continuous_of_discreteTopology })

private theorem witnessClass30_ne_zero : witnessClass30 ≠ 0 := by
  intro h0
  have h := congrArg
    (H1EquivOfSmulEqSelf (G := witnessTower30.subgroup ∅) (M := ZMod 5) (fun _ _ => rfl)) h0
  rw [witnessClass30, AddEquiv.apply_symm_apply, map_zero] at h
  have hval := congrArg
    (fun f : Additive (ContinuousMonoidHom (witnessTower30.subgroup ∅) (Multiplicative (ZMod 5))) =>
      (Additive.toMul f) ⟨Multiplicative.ofAdd (1 : ZMod 30), by
        rw [witnessTower30.base_eq_top]; exact Subgroup.mem_top _⟩) h
  exact (show (1 : ZMod 5) ≠ 0 by decide) (congrArg Multiplicative.toAdd hval)

/-- Non-vacuity witness for `EulerCohomologyFamily`: there exists a nontrivial Euler system over
`O = ZMod 5`, `T = ZMod 5`, and `Multiplicative (ZMod 30)` with `classAt ∅ ≠ 0` and degree-`1`
Euler polynomials `X + 1` and `X + 2`. -/
theorem exists_nontrivial_eulerSystem :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : DistribMulAction G (ZMod 5)) (_ : ContinuousSMul G (ZMod 5))
      (_ : SMulCommClass G (ZMod 5) (ZMod 5))
      (tower : AbelianPrimeTower G (Fin 2)) (frob : Fin 2 → G)
      (eulerPoly : Fin 2 → (ZMod 5)[X])
      (c : EulerCohomologyFamily (ZMod 5) (ZMod 5) tower frob eulerPoly),
      c.classAt ∅ ≠ 0 ∧ (eulerPoly 0).natDegree = 1 ∧ (eulerPoly 1).natDegree = 1 := by
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  let eulerPoly : Fin 2 → (ZMod 5)[X] := fun q =>
    if q = 0 then Polynomial.X + Polynomial.C 1 else Polynomial.X + Polynomial.C 2
  let frob : Fin 2 → WG30 := fun _ => 1
  let c : EulerCohomologyFamily (ZMod 5) (ZMod 5) witnessTower30 frob eulerPoly :=
    { classAt := fun S => witnessTower30.towerRes (Finset.empty_subset S) witnessClass30
      norm_rel := fun S q hq => by
        rw [← witnessTower30.towerRes_towerRes (Finset.empty_subset S) (Finset.subset_insert q S),
          witnessTower30.towerCor_comp_towerRes, witnessTower30_relIndex S q hq]
        have hinv : frob q • witnessTower30.towerRes (Finset.empty_subset S) witnessClass30 =
            witnessTower30.towerRes (Finset.empty_subset S) witnessClass30 := by simp [frob]
        rw [eulerFactorOp_of_invariant _ _ _ hinv]
        split_ifs with hq0
        · subst hq0
          rw [show (eulerPoly 0).eval (1 : ZMod 5) = (2 : ℕ) by
            simp only [eulerPoly, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C]; decide, smulH1_natCast]
        · have hq1 : q = 1 := by fin_cases q <;> simp_all
          subst hq1
          rw [show (eulerPoly 1).eval (1 : ZMod 5) = (3 : ℕ) by
            simp only [eulerPoly, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
              Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; decide, smulH1_natCast] }
  exact ⟨WG30, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, witnessTower30, frob, eulerPoly, c, by simpa [c] using witnessClass30_ne_zero,
    Polynomial.natDegree_X_add_C (1 : ZMod 5), Polynomial.natDegree_X_add_C (2 : ZMod 5)⟩

/-- Negative sharpness witness: replacing `eulerPoly 0 = X + 1` by `X` breaks the Euler system
norm relation for the same nontrivial cohomology family. -/
theorem exists_not_eulerSystem_norm_rel :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : DistribMulAction G (ZMod 5)) (_ : ContinuousSMul G (ZMod 5))
      (_ : SMulCommClass G (ZMod 5) (ZMod 5))
      (tower : AbelianPrimeTower G (Fin 2)) (frob : Fin 2 → G)
      (eulerPoly : Fin 2 → (ZMod 5)[X])
      (classAt : ∀ S : Finset (Fin 2), H1 (tower.subgroup S) (ZMod 5)),
      classAt ∅ ≠ 0 ∧
      ¬ (∀ (S : Finset (Fin 2)) (q : Fin 2) (_hq : q ∉ S),
          tower.towerCor (Finset.subset_insert q S) (classAt (insert q S)) =
            eulerFactorOp (tower.subgroup S) (eulerPoly q) (frob q) (classAt S)) := by
  let eulerPoly : Fin 2 → (ZMod 5)[X] := fun _ => Polynomial.X
  let frob : Fin 2 → WG30 := fun _ => 1
  let classAt : ∀ S : Finset (Fin 2), H1 (witnessTower30.subgroup S) (ZMod 5) :=
    fun S => witnessTower30.towerRes (Finset.empty_subset S) witnessClass30
  refine ⟨WG30, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, witnessTower30, frob, eulerPoly, classAt,
    by simpa [classAt] using witnessClass30_ne_zero, fun hrel => ?_⟩
  have h0 := hrel ∅ 0 (Finset.notMem_empty 0)
  simp only [classAt, witnessTower30.towerRes_refl, AddMonoidHom.id_apply] at h0
  rw [witnessTower30.towerCor_comp_towerRes,
    witnessTower30_relIndex ∅ 0 (Finset.notMem_empty 0)] at h0
  simp only [↓reduceIte, eulerPoly, eulerFactorOp_apply, evalPolyConj_X,
    explicitConj1_apply_eq_smul, frob, inv_one, one_smul] at h0
  exact witnessClass30_ne_zero (by
    simpa only [two_nsmul, add_sub_cancel_right, sub_self] using congrArg (· - witnessClass30) h0)

end Witnesses

end PaperLib.KolyvaginCohomologySystem

end
