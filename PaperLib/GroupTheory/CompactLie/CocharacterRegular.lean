module

public import PaperLib.GroupTheory.CompactLie.TorusNormalizers
public import Mathlib.Algebra.Module.Equiv.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

import PaperLib.Topology.Circle.MapDegree
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Torus.Centralizer
import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Cocharacter Lattices, Central Tori, and Regular Torus Normalizers in Compact Lie Groups

Building on `PaperLib.GroupTheory.CompactLie.TorusNormalizers`, this module develops
cocharacter lattices, central-torus equivariance, maximal-rank Weyl subquotient finiteness, and
regular torus normalizer reductions for compact finite-dimensional real Lie groups under standard
Lean axioms:

1. **Cocharacter lattices and central-torus equivariance**: the cocharacter abelian group
   $\Lambda(T) = \mathrm{Hom}_{\mathrm{cts}}(S^1, T)$ (with $\Lambda(S^1) \cong \mathbb{Z}$),
   functoriality along continuous homomorphisms, the central torus
   $T_z(H) = (Z(H_e))_e \le T_H$, and the injective $W_H(T_H)$-equivariant embedding
   $\Lambda(T_z(H)) \hookrightarrow \Lambda(T_H)$ whose $W_H(T_H)$-action factors through
   $\lambda \colon W_H(T_H) \to H / H_e$ and vanishes on $W_{H_e}(T_H)$.
2. **Maximal-rank subquotient finiteness and regular torus normalizer reduction**: subquotient
   realization and finiteness of $W_G(H)$ when a closed subgroup $H$ contains a maximal torus
   $T_G$ of $G$, existence of regular torus elements on compact connected Lie groups, and the
   regular normalizer reductions $N_G(T_H) \le N_G(T_G)$ and $N_G(H) \subseteq H N_G(T_G)$.

## Main declarations

- `LieGroup.CocharLattice`, `LieGroup.CocharLattice.map`, `LieGroup.CocharLattice.map_injective`,
  `LieGroup.CocharLattice.congr`, `LieGroup.cocharLatticeCircleAddEquivInt`.
- `Subgroup.weylCocharRep`, `Subgroup.centralTorus`, `Subgroup.isTorus_centralTorus`,
  `Subgroup.centralTorus_le_of_isMaximalTorus`, `Subgroup.componentCocharRep`,
  `Subgroup.centralTorusCocharIncl`, `Subgroup.centralTorusCocharIncl_injective`,
  `Subgroup.weylCentralTorusCocharRep`, `Subgroup.centralTorusCocharIncl_weylCocharRep`.
- `Subgroup.isMaximalTorus_identityComponent_of_le`,
  `Subgroup.exists_surjective_normalizerQuotient_of_isMaximalTorus_le`,
  `Subgroup.finite_normalizerQuotient_of_isMaximalTorus_le`.
- `Subgroup.IsRegularTorusElement`, `Subgroup.exists_isRegularTorusElement_of_isMaximalTorus`,
  `Subgroup.normalizer_le_normalizer_of_centralizer_identityComponent_eq`,
  `Subgroup.centralizer_identityComponent_eq_of_mem_isRegularTorusElement`,
  `Subgroup.normalizer_le_normalizer_of_mem_isRegularTorusElement`,
  `Subgroup.exists_mem_mul_mem_normalizer_of_centralizer_identityComponent_eq`,
  `Subgroup.exists_mem_mul_mem_normalizer_of_isRegularTorusElement_mem`,
  `Subgroup.exists_mem_mul_mem_normalizer_of_isRegularTorusElement_mem_connected`.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold Pointwise

/-! ### 1. Cocharacter lattices and central-torus equivariance -/

namespace LieGroup

/-- The cocharacter lattice $\Lambda(T) = \mathrm{Hom}_{\mathrm{cts}}(S^1, T)$ of a topological
group $T$, equipped with pointwise addition when $T$ is a commutative topological group. -/
structure CocharLattice (T : Type*) [Group T] [TopologicalSpace T] where
  /-- Underlying continuous homomorphism `Circle →ₜ* T`. -/
  toContinuousMonoidHom : Circle →ₜ* T

namespace CocharLattice

section Basic

variable {T : Type*} [Group T] [TopologicalSpace T]

/-- Evaluation of cocharacters on `Circle`. -/
instance instFunLike : FunLike (CocharLattice T) Circle T where
  coe α := α.toContinuousMonoidHom
  coe_injective α β h := by
    cases α; cases β; congr; exact ContinuousMonoidHom.ext (congrFun h)

/-- Multiplicative homomorphism class for cocharacters `Circle → T`. -/
noncomputable instance instMonoidHomClass : MonoidHomClass (CocharLattice T) Circle T where
  map_mul α := map_mul α.toContinuousMonoidHom
  map_one α := map_one α.toContinuousMonoidHom

/-- Continuity class for cocharacters `Circle → T`. -/
instance instContinuousMapClass : ContinuousMapClass (CocharLattice T) Circle T where
  map_continuous α := map_continuous α.toContinuousMonoidHom

@[ext]
theorem ext {α β : CocharLattice T} (h : ∀ z : Circle, α z = β z) : α = β :=
  DFunLike.ext α β h

@[simp, grind =]
theorem mk_apply (f : Circle →ₜ* T) (z : Circle) : (⟨f⟩ : CocharLattice T) z = f z := by rfl

@[simp, grind =]
theorem toContinuousMonoidHom_apply (α : CocharLattice T) (z : Circle) :
    α.toContinuousMonoidHom z = α z := by rfl

/-- Trivial cocharacter sending every element of `Circle` to `1`. -/
noncomputable instance instZero : Zero (CocharLattice T) where
  zero := ⟨1⟩

@[simp, grind =]
theorem zero_apply (z : Circle) : (0 : CocharLattice T) z = 1 := by rfl

end Basic

section AddCommGroup

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [IsMulCommutative T]

/-- Pointwise multiplication of cocharacters into a commutative topological group. -/
noncomputable instance instAdd : Add (CocharLattice T) where
  add α β := ⟨{ toFun := fun z ↦ α z * β z
                map_one' := by simp
                map_mul' := fun z w ↦ by
                  simp only [map_mul]
                  calc
                    (α z * α w) * (β z * β w) = α z * (α w * β z) * β w := by group
                    _ = α z * (β z * α w) * β w := by rw [mul_comm' (α w) (β z)]
                    _ = (α z * β z) * (α w * β w) := by group
                continuous_toFun := (map_continuous α).mul (map_continuous β) }⟩

/-- Pointwise inversion of cocharacters into a commutative topological group. -/
noncomputable instance instNeg : Neg (CocharLattice T) where
  neg α := ⟨{ toFun := fun z ↦ (α z)⁻¹
              map_one' := by simp
              map_mul' := fun z w ↦ by rw [map_mul, mul_inv_rev, mul_comm']
              continuous_toFun := (map_continuous α).inv }⟩

/-- Additive abelian group structure on `CocharLattice T` for commutative `T`. -/
noncomputable instance instAddCommGroup : AddCommGroup (CocharLattice T) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc α β γ := ext fun z ↦ mul_assoc (α z) (β z) (γ z)
  zero_add α := ext fun z ↦ one_mul (α z)
  add_zero α := ext fun z ↦ mul_one (α z)
  neg_add_cancel α := ext fun z ↦ inv_mul_cancel (α z)
  add_comm α β := ext fun z ↦ mul_comm' (α z) (β z)

@[simp, grind =]
theorem add_apply (α β : CocharLattice T) (z : Circle) : (α + β) z = α z * β z := by rfl

@[simp, grind =]
theorem neg_apply (α : CocharLattice T) (z : Circle) : (-α) z = (α z)⁻¹ := by rfl

@[simp, grind =]
theorem sub_apply (α β : CocharLattice T) (z : Circle) : (α - β) z = α z * (β z)⁻¹ := by
  rw [sub_eq_add_neg, add_apply, neg_apply]

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (α : CocharLattice T) (z : Circle) : (n • α) z = (α z) ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => rw [succ_nsmul, add_apply, ih, pow_succ]

@[simp, grind =]
theorem zsmul_apply (n : ℤ) (α : CocharLattice T) (z : Circle) : (n • α) z = (α z) ^ n := by
  cases n with
  | ofNat n => simp [nsmul_apply]
  | negSucc n => simp [zpow_negSucc, nsmul_apply]

end AddCommGroup

section Functoriality

/-- Covariant functoriality $f_* \colon \Lambda(T_1) \to \Lambda(T_2)$ along a continuous group
homomorphism $f \colon T_1 \to T_2$. -/
noncomputable def map {T₁ T₂ : Type*}
    [Group T₁] [TopologicalSpace T₁] [IsTopologicalGroup T₁] [IsMulCommutative T₁]
    [Group T₂] [TopologicalSpace T₂] [IsTopologicalGroup T₂] [IsMulCommutative T₂]
    (f : T₁ →ₜ* T₂) : CocharLattice T₁ →+ CocharLattice T₂ where
  toFun α := ⟨f.comp α.toContinuousMonoidHom⟩
  map_zero' := ext fun _ ↦ map_one f
  map_add' α β := ext fun z ↦ map_mul f (α z) (β z)

@[simp, grind =]
theorem map_apply {T₁ T₂ : Type*}
    [Group T₁] [TopologicalSpace T₁] [IsTopologicalGroup T₁] [IsMulCommutative T₁]
    [Group T₂] [TopologicalSpace T₂] [IsTopologicalGroup T₂] [IsMulCommutative T₂]
    (f : T₁ →ₜ* T₂) (α : CocharLattice T₁) (z : Circle) :
    map f α z = f (α z) := by rfl

@[simp]
theorem map_id {T₁ : Type*}
    [Group T₁] [TopologicalSpace T₁] [IsTopologicalGroup T₁] [IsMulCommutative T₁] :
    map (ContinuousMonoidHom.id T₁) = AddMonoidHom.id (CocharLattice T₁) := by
  ext α z
  rfl

/-- Composition law $(g \circ f)_* = g_* \circ f_*$ on cocharacter lattices. -/
theorem map_comp {T₁ T₂ T₃ : Type*}
    [Group T₁] [TopologicalSpace T₁] [IsTopologicalGroup T₁] [IsMulCommutative T₁]
    [Group T₂] [TopologicalSpace T₂] [IsTopologicalGroup T₂] [IsMulCommutative T₂]
    [Group T₃] [TopologicalSpace T₃] [IsTopologicalGroup T₃] [IsMulCommutative T₃]
    (g : T₂ →ₜ* T₃) (f : T₁ →ₜ* T₂) :
    map (g.comp f) = (map g).comp (map f) := by
  ext α z
  rfl

/-- An injective continuous group homomorphism induces an injective cocharacter map. -/
theorem map_injective {T₁ T₂ : Type*}
    [Group T₁] [TopologicalSpace T₁] [IsTopologicalGroup T₁] [IsMulCommutative T₁]
    [Group T₂] [TopologicalSpace T₂] [IsTopologicalGroup T₂] [IsMulCommutative T₂]
    {f : T₁ →ₜ* T₂} (hf : Injective f) : Injective (map f) := fun _ _ h ↦
  ext fun z ↦ hf (DFunLike.congr_fun h z)

/-- A topological group isomorphism induces an additive equivalence on cocharacter lattices. -/
noncomputable def congr {T₁ T₂ : Type*}
    [Group T₁] [TopologicalSpace T₁] [IsTopologicalGroup T₁] [IsMulCommutative T₁]
    [Group T₂] [TopologicalSpace T₂] [IsTopologicalGroup T₂] [IsMulCommutative T₂]
    (e : T₁ ≃ₜ* T₂) : CocharLattice T₁ ≃+ CocharLattice T₂ where
  toFun := map (e : T₁ →ₜ* T₂)
  invFun := map (e.symm : T₂ →ₜ* T₁)
  left_inv α := ext fun z ↦ e.symm_apply_apply (α z)
  right_inv α := ext fun z ↦ e.apply_symm_apply (α z)
  map_add' := map_add (map (e : T₁ →ₜ* T₂))

@[simp, grind =]
theorem congr_apply {T₁ T₂ : Type*}
    [Group T₁] [TopologicalSpace T₁] [IsTopologicalGroup T₁] [IsMulCommutative T₁]
    [Group T₂] [TopologicalSpace T₂] [IsTopologicalGroup T₂] [IsMulCommutative T₂]
    (e : T₁ ≃ₜ* T₂) (α : CocharLattice T₁) (z : Circle) :
    congr e α z = e (α z) := by
  simp [congr]

end Functoriality

end CocharLattice

/-- Canonical additive isomorphism $\Lambda(S^1) \cong \mathbb{Z}$ via mapping degree. -/
noncomputable def cocharLatticeCircleAddEquivInt : CocharLattice Circle ≃+ ℤ where
  toFun α := Multiplicative.toAdd (Circle.continuousMonoidHomMulEquivInt α.toContinuousMonoidHom)
  invFun n := ⟨Circle.zpowContinuousMonoidHom n⟩
  left_inv α := by
    apply CocharLattice.ext
    intro z
    have h := Circle.continuousMonoidHomMulEquivInt.symm_apply_apply α.toContinuousMonoidHom
    rw [Circle.continuousMonoidHomMulEquivInt_symm_apply] at h
    exact DFunLike.congr_fun h z
  right_inv n := by
    change Multiplicative.toAdd
      (Circle.continuousMonoidHomMulEquivInt (Circle.zpowContinuousMonoidHom n)) = n
    rw [Circle.continuousMonoidHomMulEquivInt_apply_zpowContinuousMonoidHom]
    rfl
  map_add' α β := by
    have hmul :
        (α + β).toContinuousMonoidHom = α.toContinuousMonoidHom * β.toContinuousMonoidHom := by
      ext z
      exact congrArg Subtype.val (CocharLattice.add_apply α β z)
    rw [hmul, map_mul, toAdd_mul]

@[simp, grind =]
theorem cocharLatticeCircleAddEquivInt_symm_apply (n : ℤ) (z : Circle) :
    cocharLatticeCircleAddEquivInt.symm n z = z ^ n :=
  Circle.zpowContinuousMonoidHom_apply n z

end LieGroup

namespace Subgroup

section CentralTorusAndCocharAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation representation of $W_H(T_H)$ by $\mathbb{Z}$-linear automorphisms on
$\Lambda(T_H)$ whenever $T_H \le H$ is commutative. -/
noncomputable def weylCocharRep {H TH : Subgroup G} (hTH : TH ≤ H) [IsMulCommutative TH] :
    (TH.subgroupOf H).normalizerQuotient →*
      (LieGroup.CocharLattice TH ≃ₗ[ℤ] LieGroup.CocharLattice TH) := by
  let actN : normalizer ((TH.subgroupOf H) : Set H) →*
      (LieGroup.CocharLattice TH ≃ₗ[ℤ] LieGroup.CocharLattice TH) :=
    { toFun := fun n ↦
        have hnG : (n.1 : G) ∈ normalizer (TH : Set G) := by
          rw [mem_normalizer_iff]
          refine fun t ↦ ⟨fun ht ↦ (mem_normalizer_iff.mp n.2 ⟨t, hTH ht⟩).mp ht, fun ht ↦ ?_⟩
          have htH : t ∈ H := by
            have : (n.1 : G)⁻¹ * ((n.1 : G) * t * (n.1 : G)⁻¹) * (n.1 : G) ∈ H :=
              H.mul_mem (H.mul_mem (H.inv_mem n.1.2) (hTH ht)) n.1.2
            simpa [mul_assoc] using this
          exact (mem_normalizer_iff.mp n.2 ⟨t, htH⟩).mpr ht
        (LieGroup.CocharLattice.congr (conjSubgroupContinuousMulEquiv TH hnG)).toIntLinearEquiv
      map_one' := by
        ext α z
        simp
      map_mul' := fun m n ↦ by
        ext α z
        simp [mul_assoc] }
  refine (TH.subgroupOf H).normalizerQuotientLift actN fun n hn ↦ ?_
  ext α z
  simp only [actN, MonoidHom.coe_mk, OneHom.coe_mk, AddEquiv.coe_toIntLinearEquiv,
    LieGroup.CocharLattice.congr_apply, coe_conjSubgroupContinuousMulEquiv_apply,
    one_apply_eq_self]
  have hval : (n.1 : G) * (α z : G) = (α z : G) * (n.1 : G) :=
    congrArg Subtype.val (mul_comm' (⟨(n.1 : G), hn⟩ : TH) (α z))
  calc
    (n.1 : G) * (α z : G) * (n.1 : G)⁻¹ = ((α z : G) * (n.1 : G)) * (n.1 : G)⁻¹ := by
      rw [hval]
    _ = (α z : G) := by group

@[simp, grind =]
theorem coe_weylCocharRep_coe_apply {H TH : Subgroup G} (hTH : TH ≤ H) [IsMulCommutative TH]
    (n : normalizer ((TH.subgroupOf H) : Set H)) (α : LieGroup.CocharLattice TH) (z : Circle) :
    ((weylCocharRep hTH (n : (TH.subgroupOf H).normalizerQuotient) α) z : G) =
      (n.1 : G) * (α z : G) * (n.1 : G)⁻¹ := by
  rw [← (TH.subgroupOf H).normalizerQuotientMk_apply, weylCocharRep,
    Subgroup.normalizerQuotientLift_mk]
  simp

/-- Evaluating `Subgroup.weylCocharRep` on a `normalizerQuotientMk` class. -/
theorem coe_weylCocharRep_mk_apply {H TH : Subgroup G} (hTH : TH ≤ H) [IsMulCommutative TH]
    (n : normalizer ((TH.subgroupOf H) : Set H)) (α : LieGroup.CocharLattice TH) (z : Circle) :
    ((weylCocharRep hTH ((TH.subgroupOf H).normalizerQuotientMk n) α) z : G) =
      (n.1 : G) * (α z : G) * (n.1 : G)⁻¹ :=
  coe_weylCocharRep_coe_apply hTH n α z

/-- The central torus $T_z(H) = (Z(H_e))_e \le H_e \le G$ of a subgroup $H \le G$. -/
def centralTorus (H : Subgroup G) : Subgroup G :=
  (center H.identityComponent).identityComponent.map H.identityComponent.subtype

/-- Definitional unfolding of `Subgroup.centralTorus`. -/
theorem centralTorus_def (H : Subgroup G) :
    H.centralTorus =
      (center H.identityComponent).identityComponent.map H.identityComponent.subtype := by rfl

@[simp]
theorem centralTorus_le_identityComponent (H : Subgroup G) :
    H.centralTorus ≤ H.identityComponent :=
  map_subtype_le _

@[simp]
theorem centralTorus_le (H : Subgroup G) : H.centralTorus ≤ H :=
  (centralTorus_le_identityComponent H).trans (identityComponent_le H)

@[simp]
theorem subgroupOf_centralTorus_identityComponent (H : Subgroup G) :
    H.centralTorus.subgroupOf H.identityComponent =
      (center H.identityComponent).identityComponent :=
  comap_map_eq_self_of_injective H.identityComponent.subtype_injective _

/-- Every element of $H_e$ commutes with every element of $T_z(H)$. -/
theorem identityComponent_le_centralizer_centralTorus (H : Subgroup G) :
    H.identityComponent ≤ centralizer (H.centralTorus : Set G) := by
  intro k hk
  rw [mem_centralizer_iff]
  rintro z ⟨u, hu, rfl⟩
  have huc : u ∈ center H.identityComponent :=
    identityComponent_le (center H.identityComponent) hu
  exact congrArg Subtype.val (mem_center_iff.mp huc ⟨k, hk⟩).symm

/-- Commutativity of the central torus $T_z(H)$. -/
instance instIsMulCommutativeCentralTorus (H : Subgroup G) :
    IsMulCommutative H.centralTorus :=
  ⟨⟨fun a b ↦ Subtype.ext <|
    mem_centralizer_iff.mp
      (identityComponent_le_centralizer_centralTorus H
        (centralTorus_le_identityComponent H b.2)) a.1 a.2⟩⟩

/-- Characteristicity of the central torus: $N_G(H) \le N_G(T_z(H))$. -/
theorem normalizer_le_normalizer_centralTorus (H : Subgroup G) :
    normalizer (H : Set G) ≤ normalizer (H.centralTorus : Set G) := by
  intro g hg
  let K := H.identityComponent
  let eK : K ≃ₜ* K :=
    conjSubgroupContinuousMulEquiv K (normalizer_le_normalizer_identityComponent H hg)
  have hcenter : (center K).map eK.toMulEquiv.toMonoidHom = center K := by
    ext x
    simp only [mem_map, MulEquiv.coe_toMonoidHom, mem_center_iff]
    refine ⟨?_, fun hx ↦ ⟨eK.symm x, fun y ↦ eK.injective (by simpa using hx (eK y)),
      eK.apply_symm_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩ z
    simpa using congrArg eK (hy (eK.symm z))
  have hid := identityComponent_map_continuousMulEquiv (center K) eK
  rw [hcenter] at hid
  rw [← map_conj_eq_self_iff_mem_normalizer]
  have hsub : K.subtype.comp eK.toMulEquiv.toMonoidHom =
      (MulAut.conj g).toMonoidHom.comp K.subtype := by
    ext x
    simp [eK, MulAut.conj_apply]
  rw [centralTorus_def, map_map, ← hsub, ← map_map, ← hid, ← centralTorus_def]

/-- Every element of $H$ normalizes $T_z(H)$. -/
theorem le_normalizer_centralTorus (H : Subgroup G) :
    H ≤ normalizer (H.centralTorus : Set G) :=
  le_normalizer.trans (normalizer_le_normalizer_centralTorus H)

/-- Representation of the component group $H / H_e$ by $\mathbb{Z}$-linear automorphisms on
$\Lambda(T_z(H))$ induced by conjugation in $H$. -/
noncomputable def componentCocharRep (H : Subgroup G) :
    H.componentGroup →*
      (LieGroup.CocharLattice H.centralTorus ≃ₗ[ℤ] LieGroup.CocharLattice H.centralTorus) :=
  QuotientGroup.lift (connectedComponentOfOne H)
    { toFun := fun h ↦
        (LieGroup.CocharLattice.congr
          (conjSubgroupContinuousMulEquiv H.centralTorus
            (le_normalizer_centralTorus H h.2))).toIntLinearEquiv
      map_one' := by
        ext α z
        simp
      map_mul' := fun g h ↦ by
        ext α z
        simp [mul_assoc] }
    fun h hh ↦ MonoidHom.mem_ker.mpr <| by
      ext α z
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, AddEquiv.coe_toIntLinearEquiv,
        LieGroup.CocharLattice.congr_apply, coe_conjSubgroupContinuousMulEquiv_apply,
        one_apply_eq_self]
      have hhHe : (h : G) ∈ H.identityComponent := by
        rw [← mem_subgroupOf (H := H.identityComponent) (K := H), subgroupOf_identityComponent]
        exact hh
      have hcomm := mem_centralizer_iff.mp
        (identityComponent_le_centralizer_centralTorus H hhHe) (α z).1 (α z).2
      calc
        (h : G) * (α z : G) * (h : G)⁻¹ = ((α z : G) * (h : G)) * (h : G)⁻¹ := by
          rw [← hcomm]
        _ = (α z : G) := by group

@[simp, grind =]
theorem coe_componentCocharRep_coe_apply (H : Subgroup G) (h : H)
    (α : LieGroup.CocharLattice H.centralTorus) (z : Circle) :
    ((componentCocharRep H (h : H.componentGroup) α) z : G) =
      (h : G) * (α z : G) * (h : G)⁻¹ := by
  rw [componentCocharRep, QuotientGroup.lift_mk]
  simp

/-- Evaluating `Subgroup.componentCocharRep` on `H.componentGroupMk h`. -/
theorem coe_componentCocharRep_mk_apply (H : Subgroup G) (h : H)
    (α : LieGroup.CocharLattice H.centralTorus) (z : Circle) :
    ((componentCocharRep H (H.componentGroupMk h) α) z : G) =
      (h : G) * (α z : G) * (h : G)⁻¹ :=
  coe_componentCocharRep_coe_apply H h α z

/-- In a Hausdorff topological group, the central torus $T_z(H)$ of any compact subgroup $H$ is
a torus. -/
theorem isTorus_centralTorus [T2Space G] {H : Subgroup G} (hHcomp : IsCompact (H : Set G)) :
    TauCeti.Lie.IsTorus H.centralTorus := by
  let _ : CompactSpace H.identityComponent :=
    isCompact_iff_compactSpace.mp (isCompact_identityComponent hHcomp)
  have hZcomp : IsCompact (center H.identityComponent : Set H.identityComponent) :=
    (isClosed_center (G := H.identityComponent)).isCompact
  refine ⟨?_, ?_, inferInstance⟩
  · rw [centralTorus_def, coe_map, coe_subtype]
    exact (isCompact_identityComponent hZcomp).image continuous_subtype_val
  · rw [centralTorus_def, coe_map, coe_subtype]
    exact (isConnected_identityComponent (center H.identityComponent)).image _
      continuous_subtype_val.continuousOn

/-- In a Hausdorff topological group, the central torus $T_z(H)$ of a compact subgroup $H$ is
contained in every maximal torus $T_H$ of $H_e$. -/
theorem centralTorus_le_of_isMaximalTorus [T2Space G] {H TH : Subgroup G}
    (hHcomp : IsCompact (H : Set G)) (hTH_le : TH ≤ H.identityComponent)
    (hTH : TauCeti.Lie.IsMaximalTorus (TH.subgroupOf H.identityComponent)) :
    H.centralTorus ≤ TH := by
  let K := H.identityComponent
  let Z₀ : Subgroup K := (center K).identityComponent
  let T₀ : Subgroup K := TH.subgroupOf K
  have hZ₀_center : Z₀ ≤ center K := identityComponent_le (center K)
  have hZ₀ : TauCeti.Lie.IsTorus Z₀ := by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_identityComponent hHcomp)
    have hZcomp : IsCompact (center K : Set K) := (isClosed_center (G := K)).isCompact
    refine ⟨isCompact_identityComponent hZcomp, isConnected_identityComponent (center K), ?_⟩
    exact ⟨⟨fun a b ↦ Subtype.ext (mem_center_iff.mp (hZ₀_center a.2) b.1).symm⟩⟩
  have hZ₀_norm : Z₀ ≤ normalizer (T₀ : Set K) := fun z hz ↦ by
    rw [mem_normalizer_iff]
    intro x
    have hcomm : z * x * z⁻¹ = x := by
      calc
        z * x * z⁻¹ = (x * z) * z⁻¹ := by rw [← mem_center_iff.mp (hZ₀_center hz) x]
        _ = x := by group
    rw [hcomm]
  have hsup_torus : TauCeti.Lie.IsTorus (Z₀ ⊔ T₀) := by
    refine ⟨isCompact_sup_of_le_normalizer hZ₀.isCompact hTH.isTorus.isCompact hZ₀_norm, ?_,
      ?_⟩
    · have hcoe : ((Z₀ ⊔ T₀ : Subgroup K) : Set K) =
          (fun p : K × K ↦ p.1 * p.2) '' ((Z₀ : Set K) ×ˢ (T₀ : Set K)) := by
        refine Subset.antisymm ?_ ?_
        · let prodSub : Subgroup K :=
            { carrier := (fun p : K × K ↦ p.1 * p.2) '' ((Z₀ : Set K) ×ˢ (T₀ : Set K))
              mul_mem' := by
                rintro _ _ ⟨⟨z₁, t₁⟩, ⟨hz₁, ht₁⟩, rfl⟩ ⟨⟨z₂, t₂⟩, ⟨hz₂, ht₂⟩, rfl⟩
                refine ⟨(z₁ * z₂, t₁ * t₂), ⟨Z₀.mul_mem hz₁ hz₂, T₀.mul_mem ht₁ ht₂⟩, ?_⟩
                dsimp only
                calc
                  z₁ * z₂ * (t₁ * t₂) = z₁ * (z₂ * t₁) * t₂ := by group
                  _ = z₁ * (t₁ * z₂) * t₂ := by
                    rw [← mem_center_iff.mp (hZ₀_center hz₂) t₁]
                  _ = (z₁ * t₁) * (z₂ * t₂) := by group
              one_mem' := ⟨(1, 1), ⟨Z₀.one_mem, T₀.one_mem⟩, mul_one 1⟩
              inv_mem' := by
                rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
                refine ⟨(z⁻¹, t⁻¹), ⟨Z₀.inv_mem hz, T₀.inv_mem ht⟩, ?_⟩
                dsimp only
                rw [← mul_inv_rev, mem_center_iff.mp (hZ₀_center hz) t] }
          have hle_prod : Z₀ ⊔ T₀ ≤ prodSub := sup_le
            (fun z hz ↦ ⟨(z, 1), ⟨hz, T₀.one_mem⟩, mul_one z⟩)
            (fun t ht ↦ ⟨(1, t), ⟨Z₀.one_mem, ht⟩, one_mul t⟩)
          exact hle_prod
        · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
          exact (Z₀ ⊔ T₀).mul_mem ((le_sup_left : Z₀ ≤ Z₀ ⊔ T₀) hz)
            ((le_sup_right : T₀ ≤ Z₀ ⊔ T₀) ht)
      rw [hcoe]
      exact (hZ₀.isConnected.prod hTH.isTorus.isConnected).image
        (fun p : K × K ↦ p.1 * p.2) continuous_mul.continuousOn
    · have _ : IsMulCommutative T₀ := hTH.isTorus.isMulCommutative
      have hcomm_sup : Z₀ ⊔ T₀ ≤ centralizer ((Z₀ ⊔ T₀ : Subgroup K) : Set K) := by
        refine sup_le (fun z hz ↦ ?_) (fun t ht ↦ ?_)
        · rw [mem_centralizer_iff]
          exact fun y _ ↦ mem_center_iff.mp (hZ₀_center hz) y
        · have hle_c : Z₀ ⊔ T₀ ≤ centralizer ({t} : Set K) := sup_le
            (fun z hz ↦ mem_centralizer_singleton_iff.mpr
              ((commute_iff_eq _ _).mpr (mem_center_iff.mp (hZ₀_center hz) t).symm))
            (fun t' ht' ↦ mem_centralizer_singleton_iff.mpr
              ((commute_iff_eq _ _).mpr
                (by simpa using congrArg Subtype.val (mul_comm' (⟨t', ht'⟩ : T₀) ⟨t, ht⟩))))
          rw [mem_centralizer_iff]
          exact fun y hy ↦ mem_centralizer_singleton_iff.mp (hle_c hy)
      exact le_centralizer_iff_isMulCommutative.mp hcomm_sup
  have hEq : T₀ = Z₀ ⊔ T₀ := hTH.eq_of_le hsup_torus le_sup_right
  have hZ₀_le : Z₀ ≤ T₀ := hEq ▸ le_sup_left
  calc
    H.centralTorus = Z₀.map K.subtype := by rw [centralTorus_def]
    _ ≤ T₀.map K.subtype := map_mono hZ₀_le
    _ = TH := map_subgroupOf_eq_of_le hTH_le

/-- Cocharacter pushforward $\Lambda(T_z(H)) \to \Lambda(T_H)$ induced by $T_z(H) \le T_H$. -/
noncomputable def centralTorusCocharIncl {H TH : Subgroup G} [IsMulCommutative TH]
    (hle : H.centralTorus ≤ TH) :
    LieGroup.CocharLattice H.centralTorus →+ LieGroup.CocharLattice TH :=
  LieGroup.CocharLattice.map (TauCeti.ContinuousMonoidHom.subgroupInclusion hle)

@[simp, grind =]
theorem coe_centralTorusCocharIncl_apply {H TH : Subgroup G} [IsMulCommutative TH]
    (hle : H.centralTorus ≤ TH) (α : LieGroup.CocharLattice H.centralTorus) (z : Circle) :
    (centralTorusCocharIncl hle α z : G) = (α z : G) := by
  rw [centralTorusCocharIncl]
  rfl

/-- The cocharacter map $\Lambda(T_z(H)) \hookrightarrow \Lambda(T_H)$ is injective. -/
theorem centralTorusCocharIncl_injective {H TH : Subgroup G} [IsMulCommutative TH]
    (hle : H.centralTorus ≤ TH) :
    Injective (centralTorusCocharIncl hle) :=
  LieGroup.CocharLattice.map_injective (inclusion_injective hle)

/-- Restriction of the $W_H(T_H)$-action to $\Lambda(T_z(H))$ via
$N_H(T_H) \le H \le N_G(T_z(H))$. -/
noncomputable def weylCentralTorusCocharRep {H TH : Subgroup G}
    (hTH : TH ≤ H.identityComponent) :
    (TH.subgroupOf H).normalizerQuotient →*
      (LieGroup.CocharLattice H.centralTorus ≃ₗ[ℤ] LieGroup.CocharLattice H.centralTorus) :=
  (componentCocharRep H).comp (weylToComponentGroup hTH)

/-- The $W_H(T_H)$-action on $\Lambda(T_z(H))$ factors through
$\lambda \colon W_H(T_H) \to H / H_e$. -/
theorem weylCocharRep_centralTorus_eq_componentCocharRep {H TH : Subgroup G}
    (hTH : TH ≤ H.identityComponent) (w : (TH.subgroupOf H).normalizerQuotient) :
    weylCentralTorusCocharRep hTH w = componentCocharRep H (weylToComponentGroup hTH w) := by
  rfl

/-- The connected Weyl group $W_{H_e}(T_H)$ acts trivially on $\Lambda(T_z(H))$. -/
@[simp]
theorem weylCocharRep_centralTorus_weylIdentityComponent_eq_one {H TH : Subgroup G}
    (hTH : TH ≤ H.identityComponent)
    (w₀ : (TH.subgroupOf H.identityComponent).normalizerQuotient) :
    weylCentralTorusCocharRep hTH (weylIdentityComponentToWeyl hTH w₀) = 1 := by
  have hmem : weylIdentityComponentToWeyl hTH w₀ ∈ (weylToComponentGroup hTH).ker := by
    rw [ker_weylToComponentGroup]
    exact ⟨w₀, rfl⟩
  rw [weylCocharRep_centralTorus_eq_componentCocharRep, MonoidHom.mem_ker.mp hmem, map_one]

/-- $W_H(T_H)$-equivariance of the cocharacter inclusion
$\Lambda(T_z(H)) \hookrightarrow \Lambda(T_H)$. -/
theorem centralTorusCocharIncl_weylCocharRep {H TH : Subgroup G} [IsMulCommutative TH]
    (hTH : TH ≤ H.identityComponent) (hle : H.centralTorus ≤ TH)
    (w : (TH.subgroupOf H).normalizerQuotient) (α : LieGroup.CocharLattice H.centralTorus) :
    centralTorusCocharIncl hle (weylCentralTorusCocharRep hTH w α) =
      weylCocharRep (hTH.trans (identityComponent_le H)) w (centralTorusCocharIncl hle α) := by
  obtain ⟨n, rfl⟩ := (TH.subgroupOf H).normalizerQuotientMk_surjective w
  ext z
  rw [coe_centralTorusCocharIncl_apply, coe_weylCocharRep_mk_apply,
    coe_centralTorusCocharIncl_apply, weylCocharRep_centralTorus_eq_componentCocharRep,
    weylToComponentGroup_mk, coe_componentCocharRep_mk_apply]

end CentralTorusAndCocharAction

/-! ### 2. Maximal-rank subquotients and regular torus normalizer reductions -/

section MaximalRankAndRegular

/-- Every connected subgroup $S \le H$ of a topological group $G$ lies inside $H_e$. -/
theorem le_identityComponent_of_isConnected_of_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {S H : Subgroup G} (hS : IsConnected (S : Set G)) (hle : S ≤ H) :
    S ≤ H.identityComponent := by
  intro s hs
  rw [mem_identityComponent_iff]
  refine ⟨hle hs, ?_⟩
  rw [mem_connectedComponentOfOne_iff]
  have hconnS : IsConnected (S.subgroupOf H : Set H) := by
    let _ : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
    have himg : (S.subgroupOf H : Set H) =
        (fun x : S ↦ (⟨x.1, hle x.2⟩ : H)) '' (Set.univ : Set S) := by
      ext y
      exact ⟨fun hy ↦ ⟨⟨y.1, hy⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
    rw [himg]
    exact isConnected_univ.image _
      (continuous_subtype_val.subtype_mk fun x ↦ hle x.2).continuousOn
  exact hconnS.isPreconnected.subset_connectedComponent (S.subgroupOf H).one_mem hs

/-- If $T_G$ is a maximal torus of $G$ contained in $H$, then $T_G \le H_e$ and $T_G$ is a
maximal torus of $H_e$. -/
theorem isMaximalTorus_identityComponent_of_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {TG H : Subgroup G}
    (hTG : TauCeti.Lie.IsMaximalTorus TG) (hle : TG ≤ H) :
    TauCeti.Lie.IsMaximalTorus (TG.subgroupOf H.identityComponent) :=
  hTG.subgroupOf (le_identityComponent_of_isConnected_of_le hTG.isTorus.isConnected hle)

section MaximalRankLie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [IsTopologicalGroup G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [CompactSpace G]

include I

/-- If a closed subgroup $H \le G$ of a compact finite-dimensional real Lie group contains a
maximal torus $T_G$ of $G$, then $W_G(H)$ is a subquotient of $W_G(T_G)$. -/
theorem exists_surjective_normalizerQuotient_of_isMaximalTorus_le {TG H : Subgroup G}
    (hTG : TauCeti.Lie.IsMaximalTorus TG) (hle : TG ≤ H) (hH : IsClosed (H : Set G)) :
    ∃ (W₀ : Subgroup TG.normalizerQuotient) (φ : W₀ →* H.normalizerQuotient),
      Surjective φ := by
  have hTG_He : TG ≤ H.identityComponent :=
    le_identityComponent_of_isConnected_of_le hTG.isTorus.isConnected hle
  have hTG_max : TauCeti.Lie.IsMaximalTorus (TG.subgroupOf H.identityComponent) :=
    hTG.subgroupOf hTG_He
  let N₀ : Subgroup (normalizer (TG : Set G)) :=
    (normalizer (H : Set G)).subgroupOf (normalizer (TG : Set G))
  let πTG : N₀ →* TG.normalizerQuotient := TG.normalizerQuotientMk.comp N₀.subtype
  let W₀ : Subgroup TG.normalizerQuotient := πTG.range
  let ψ₀ : N₀ →* H.normalizerQuotient :=
    H.normalizerQuotientMk.comp
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
  have hψ₀_surj : Surjective ψ₀ := by
    intro q
    obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective q
    obtain ⟨w, hwTG, k, hkHe, hEq⟩ :=
      exists_mem_normalizer_mul_mem_identityComponent_of_isMaximalTorus I hH hH.isCompact
        hTG_He hTG_max n.2
    have hwH : w ∈ normalizer (H : Set G) := by
      have hnk : (n : G) * k⁻¹ ∈ normalizer (H : Set G) :=
        (normalizer (H : Set G)).mul_mem n.2
          ((normalizer (H : Set G)).inv_mem (le_normalizer (identityComponent_le H hkHe)))
      have hnk_eq : (n : G) * k⁻¹ = w := by rw [hEq]; group
      rwa [hnk_eq] at hnk
    refine ⟨⟨⟨w, hwTG⟩, hwH⟩, ?_⟩
    simp only [ψ₀, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, mem_subgroupOf]
    have hinv_mul : ((⟨w, hwH⟩ : normalizer (H : Set G))⁻¹ * n : normalizer (H : Set G)).1 =
        k := by
      change w⁻¹ * (n : G) = k
      rw [hEq]
      group
    rw [hinv_mul]
    exact identityComponent_le H hkHe
  have hker_le : πTG.ker ≤ ψ₀.ker := fun x hx ↦ by
    rw [MonoidHom.mem_ker] at hx ⊢
    exact (H.normalizerQuotientMk_eq_one_iff ⟨x.1.1, x.2⟩).mpr
      (hle ((TG.normalizerQuotientMk_eq_one_iff x.1).mp hx))
  let eRange : (N₀ ⧸ πTG.ker) ≃* W₀ := QuotientGroup.quotientKerEquivRange πTG
  let φ : W₀ →* H.normalizerQuotient :=
    (QuotientGroup.lift πTG.ker ψ₀ hker_le).comp eRange.symm.toMonoidHom
  refine ⟨W₀, φ, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hψ₀_surj q
  exact ⟨eRange (QuotientGroup.mk' πTG.ker x), by simp [φ]⟩

/-- If a closed subgroup $H \le G$ of a compact finite-dimensional real Lie group contains a
maximal torus $T_G$ of $G$, then $W_G(H)$ is finite. -/
theorem finite_normalizerQuotient_of_isMaximalTorus_le {TG H : Subgroup G}
    (hTG : TauCeti.Lie.IsMaximalTorus TG) (hle : TG ≤ H) (hH : IsClosed (H : Set G)) :
    Finite H.normalizerQuotient := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : Finite TG.normalizerQuotient := hTG.finite_normalizerQuotient I
  obtain ⟨W₀, φ, hφ⟩ := exists_surjective_normalizerQuotient_of_isMaximalTorus_le I hTG hle hH
  exact Finite.of_surjective φ hφ

end MaximalRankLie

section RegularElements

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An element $t \in G$ is a regular torus element of $T_G \le G$ if $t \in T_G$ and the
identity component of its centralizer in $G$ equals $T_G$. -/
def IsRegularTorusElement (TG : Subgroup G) (t : G) : Prop :=
  t ∈ TG ∧ (centralizer ({t} : Set G)).identityComponent = TG

/-- Definitional unfolding of `Subgroup.IsRegularTorusElement`. -/
theorem isRegularTorusElement_def (TG : Subgroup G) (t : G) :
    IsRegularTorusElement TG t =
      (t ∈ TG ∧ (centralizer ({t} : Set G)).identityComponent = TG) := by rfl

@[simp, grind =]
theorem isRegularTorusElement_iff {TG : Subgroup G} {t : G} :
    IsRegularTorusElement TG t ↔
      t ∈ TG ∧ (centralizer ({t} : Set G)).identityComponent = TG := by rfl

/-- If $T_G$ is preconnected, $t \in T_G$, and $Z_G(\{t\}) = T_G$, then $t$ is a regular torus
element of $T_G$. -/
theorem isRegularTorusElement_of_centralizer_eq {TG : Subgroup G} {t : G}
    (hconn : IsPreconnected (TG : Set G)) (ht : t ∈ TG)
    (hc : centralizer ({t} : Set G) = TG) :
    IsRegularTorusElement TG t := by
  refine ⟨ht, ?_⟩
  rw [hc]
  exact identityComponent_eq_self_of_isPreconnected hconn

/-- In a topological group $G$, if $(Z_G(T_H))_e = T_G$, then $N_G(T_H) \le N_G(T_G)$. -/
theorem normalizer_le_normalizer_of_centralizer_identityComponent_eq
    {TH TG : Subgroup G} (hc : (centralizer (TH : Set G)).identityComponent = TG) :
    normalizer (TH : Set G) ≤ normalizer (TG : Set G) := by
  rw [← hc]
  refine fun g hg ↦ normalizer_le_normalizer_identityComponent (centralizer (TH : Set G)) ?_
  rw [← map_conj_eq_self_iff_mem_normalizer] at hg ⊢
  have himg : (MulAut.conj g) '' (TH : Set G) = (TH : Set G) := by
    rw [← MulEquiv.coe_toMonoidHom, ← coe_map, hg]
  rw [← centralizer_image_conj, himg]

/-- If $T_G$ is commutative, $T_H \le T_G$, and $T_H$ contains a regular torus element $t$ of
$T_G$, then $(Z_G(T_H))_e = T_G$. -/
theorem centralizer_identityComponent_eq_of_mem_isRegularTorusElement
    {TH TG : Subgroup G} [IsMulCommutative TG] (hle : TH ≤ TG) {t : G}
    (htH : t ∈ TH) (htReg : IsRegularTorusElement TG t) :
    (centralizer (TH : Set G)).identityComponent = TG := by
  have hTG_conn : IsConnected (TG : Set G) :=
    htReg.2 ▸ isConnected_identityComponent (centralizer ({t} : Set G))
  refine le_antisymm ?_ ?_
  · rw [← htReg.2]
    exact identityComponent_mono (centralizer_le (singleton_subset_iff.mpr htH))
  · have hTG_le_c : TG ≤ centralizer (TH : Set G) := fun x hx ↦ by
      rw [mem_centralizer_iff]
      exact fun y hy ↦ congrArg Subtype.val (mul_comm' (⟨y, hle hy⟩ : TG) ⟨x, hx⟩)
    calc
      TG = TG.identityComponent :=
        (identityComponent_eq_self_of_isPreconnected hTG_conn.isPreconnected).symm
      _ ≤ (centralizer (TH : Set G)).identityComponent := identityComponent_mono hTG_le_c

/-- If $T_G$ is commutative, $T_H \le T_G$, and $T_H$ contains a regular torus element $t$ of
$T_G$, then $N_G(T_H) \le N_G(T_G)$. -/
theorem normalizer_le_normalizer_of_mem_isRegularTorusElement
    {TH TG : Subgroup G} [IsMulCommutative TG] (hle : TH ≤ TG) {t : G}
    (htH : t ∈ TH) (htReg : IsRegularTorusElement TG t) :
    normalizer (TH : Set G) ≤ normalizer (TG : Set G) :=
  normalizer_le_normalizer_of_centralizer_identityComponent_eq
    (centralizer_identityComponent_eq_of_mem_isRegularTorusElement hle htH htReg)

end RegularElements

section RegularLie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [IsTopologicalGroup G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [CompactSpace G]

include I

/-- Every maximal torus $T_G$ of a compact connected finite-dimensional real Lie group $G$
contains a regular torus element $t \in T_G$ (satisfying $Z_G(\{t\}) = T_G$). -/
theorem exists_isRegularTorusElement_of_isMaximalTorus [ConnectedSpace G]
    {TG : Subgroup G} (hTG : TauCeti.Lie.IsMaximalTorus TG) :
    ∃ t : G, IsRegularTorusElement TG t := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨t, htTG, hgen⟩ := hTG.isTorus.exists_closedZpowers_eq I
  have hcEq : centralizer ({t} : Set G) = centralizer (TG : Set G) := by
    refine le_antisymm ?_ (centralizer_le (singleton_subset_iff.mpr htTG))
    intro g hg
    have hclosed_cg : IsClosed (centralizer ({g} : Set G) : Set G) := by
      have hset : (centralizer ({g} : Set G) : Set G) = {x : G | x * g = g * x} :=
        Set.ext fun _ ↦ mem_centralizer_singleton_iff
      rw [hset]
      exact isClosed_eq (continuous_id.mul continuous_const)
        (continuous_const.mul continuous_id)
    have ht_cg : t ∈ centralizer ({g} : Set G) :=
      mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp hg).symm
    have hTG_cg : TG ≤ centralizer ({g} : Set G) :=
      hgen ▸ (TauCeti.closedZpowers_le hclosed_cg).mpr ht_cg
    rw [mem_centralizer_iff]
    exact fun x hx ↦ mem_centralizer_singleton_iff.mp (hTG_cg hx)
  rw [hTG.centralizer_eq I] at hcEq
  exact ⟨t, isRegularTorusElement_of_centralizer_eq hTG.isTorus.isConnected.isPreconnected htTG
    hcEq⟩

/-- Regular torus normalizer reduction for closed subgroups: if $H \le G$ is closed in a
compact finite-dimensional real Lie group $G$ and $H_e$ has a maximal torus $T_H$ with
$(Z_G(T_H))_e = T_G$, then every $n \in N_G(H)$ factors as $n = h w$ with $h \in H$ and
$w \in N_G(T_G)$. -/
theorem exists_mem_mul_mem_normalizer_of_centralizer_identityComponent_eq
    {H TH TG : Subgroup G} (hH : IsClosed (H : Set G)) (hTH_le : TH ≤ H.identityComponent)
    (hTH : TauCeti.Lie.IsMaximalTorus (TH.subgroupOf H.identityComponent))
    (hc : (centralizer (TH : Set G)).identityComponent = TG)
    {n : G} (hn : n ∈ normalizer (H : Set G)) :
    ∃ h ∈ H, ∃ w ∈ normalizer (TG : Set G), n = h * w := by
  have hconj : ∀ g ∈ normalizer (H : Set G),
      ∃ h ∈ H, (TH.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom = TH := by
    intro g hg
    obtain ⟨k, hkHe, hkEq⟩ :=
      exists_mem_identityComponent_map_conj_eq_of_isMaximalTorus I hH hH.isCompact hTH_le
        hTH hg
    exact ⟨k, identityComponent_le H hkHe, hkEq⟩
  obtain ⟨h, hhH, w, hwTH, rfl⟩ :=
    exists_mem_mul_mem_normalizer_of_forall_exists_map_conj_eq hconj hn
  exact ⟨h, hhH, w, normalizer_le_normalizer_of_centralizer_identityComponent_eq hc hwTH, rfl⟩

/-- Regular-element normalizer reduction: if $H \le G$ is closed in a compact
finite-dimensional real Lie group $G$, $T_G \le G$ is commutative, and $H_e$ contains a regular
torus element $t$ of $T_G$, then every $n \in N_G(H)$ factors as $n = h w$ with $h \in H$ and
$w \in N_G(T_G)$. -/
theorem exists_mem_mul_mem_normalizer_of_isRegularTorusElement_mem
    {H TG : Subgroup G} [IsMulCommutative TG] (hH : IsClosed (H : Set G)) {t : G}
    (htHe : t ∈ H.identityComponent) (htReg : IsRegularTorusElement TG t)
    {n : G} (hn : n ∈ normalizer (H : Set G)) :
    ∃ h ∈ H, ∃ w ∈ normalizer (TG : Set G), n = h * w := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  let K := H.identityComponent
  have hKclosed : IsClosed (K : Set G) := isClosed_identityComponent hH
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKclosed.isCompact
  let _ : ConnectedSpace K := isConnected_iff_connectedSpace.mp (isConnected_identityComponent H)
  obtain ⟨d⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
      (I := I) hKclosed
  let L := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  let _ : ChartedSpace L K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, L) ∞ K := d.lieGroup
  obtain ⟨T₀, hT₀, htT₀⟩ := TauCeti.Lie.exists_isMaximalTorus_mem 𝓘(ℝ, L) (⟨t, htHe⟩ : K)
  let TH : Subgroup G := T₀.map K.subtype
  have hTH_le : TH ≤ K := map_subtype_le T₀
  have hTH_max : TauCeti.Lie.IsMaximalTorus (TH.subgroupOf K) := by
    have hsub : TH.subgroupOf K = T₀ := comap_map_eq_self_of_injective K.subtype_injective T₀
    rwa [hsub]
  have hTH_torus : TauCeti.Lie.IsTorus TH := hT₀.isTorus.map K.subtype continuous_subtype_val
  have htTH : t ∈ TH := ⟨⟨t, htHe⟩, htT₀, rfl⟩
  have hTH_le_ct : TH ≤ centralizer ({t} : Set G) := by
    have _ : IsMulCommutative TH := hTH_torus.isMulCommutative
    intro x hx
    rw [mem_centralizer_singleton_iff, commute_iff_eq]
    simpa using congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : TH) ⟨t, htTH⟩)
  have hTH_le_TG : TH ≤ TG := by
    rw [← htReg.2]
    calc
      TH = TH.identityComponent :=
        (identityComponent_eq_self_of_isPreconnected
          hTH_torus.isConnected.isPreconnected).symm
      _ ≤ (centralizer ({t} : Set G)).identityComponent := identityComponent_mono hTH_le_ct
  have hc : (centralizer (TH : Set G)).identityComponent = TG :=
    centralizer_identityComponent_eq_of_mem_isRegularTorusElement hTH_le_TG htTH htReg
  exact
    exists_mem_mul_mem_normalizer_of_centralizer_identityComponent_eq I hH hTH_le hTH_max hc hn

/-- Connected-subgroup specialization of the regular-element normalizer reduction: if $H \le G$
is closed and connected and contains a regular torus element $t$ of $T_G$, then every
$n \in N_G(H)$ factors as $n = h w$ with $h \in H$ and $w \in N_G(T_G)$. -/
theorem exists_mem_mul_mem_normalizer_of_isRegularTorusElement_mem_connected
    {H TG : Subgroup G} [IsMulCommutative TG] (hH : IsClosed (H : Set G))
    (hHconn : IsConnected (H : Set G)) {t : G} (htH : t ∈ H)
    (htReg : IsRegularTorusElement TG t) {n : G} (hn : n ∈ normalizer (H : Set G)) :
    ∃ h ∈ H, ∃ w ∈ normalizer (TG : Set G), n = h * w := by
  rw [← identityComponent_eq_self_of_isPreconnected hHconn.isPreconnected] at htH
  exact exists_mem_mul_mem_normalizer_of_isRegularTorusElement_mem I hH htH htReg hn

end RegularLie

end MaximalRankAndRegular

end Subgroup
