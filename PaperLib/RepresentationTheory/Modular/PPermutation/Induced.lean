module

public import PaperLib.RepresentationTheory.Modular.PPermutation.Basic
public import Mathlib.RepresentationTheory.Induced

/-!
# Induced $p$-Permutation Modules and the Universal Finite $G$-Set

This module equips induced modules `Representation.IndV` along `Subgroup.subtype` with their
distributive $R$-linear $G$-action, proves the balanced permutation isomorphism
$(R[G] \otimes_R R[Y])_H \simeq_R R[H \backslash (G \times Y)]$ intertwining `Representation.ind`
with `MulAction.permutationAction`, establishes that finite-index induction preserves equivariant
retracts and $p$-permutation modules, constructs the universal finite $G$-set
$\mathcal{U}(G) = \coprod_{H \le G} G / H$ with its injective $G$-equivariant orbit-stabilizer
embedding $X \hookrightarrow (X / G) \times \mathcal{U}(G)$, and gives the non-tautology witness
that $\mathrm{Fin}\,3$ is not universal for finite $\mathfrak{S}_3$-sets.

## Main declarations

- `MulAction.instDistribMulActionIndV`, `MulAction.instSMulCommClassIndV`,
  `MulAction.inducedBalancedMulAction`, `MulAction.finite_inducedBalancedQuotient`,
  `MulAction.indVToBalancedFinsupp`, `MulAction.balancedFinsuppToIndV`,
  `MulAction.indVBalancedFinsuppLinearEquiv`, `MulAction.indVBalancedFinsuppLinearEquiv_smul`.
- `MulAction.IsEquivariantRetract.indV`, `MulAction.IsPPermutationModule.induced`.
- `MulAction.CosetDisjointUnion`, `MulAction.CosetDisjointUnion.equivSigma`,
  `MulAction.cosetOrbitEmbedding`, `MulAction.cosetOrbitEmbedding_injective`,
  `MulAction.cosetOrbitEmbedding_smul`, `MulAction.IsUniversalFiniteGSet`,
  `MulAction.isUniversalFiniteGSet_cosetDisjointUnion`,
  `MulAction.not_isUniversalFiniteGSet_fin_three`.
-/

@[expose] public section

namespace MulAction

section InducedModulesAndUniversalGSet
open scoped MonoidAlgebra MulAction.PermFinsupp
section InducedModules
variable {R G : Type*} [CommRing R] [Group G]
variable (R) in
/-- Distributive $R$-linear $G$-action on `Representation.IndV` along `Subgroup.subtype`. -/
@[instance_reducible]
noncomputable def instDistribMulActionIndV (H : Subgroup G) (V : Type*) [AddCommGroup V]
    [Module R V] [DistribMulAction H V] [SMulCommClass H R V] :
    DistribMulAction G (Representation.IndV H.subtype (DistribMulAction.toModuleEnd R V)) where
  smul g x := Representation.ind H.subtype (DistribMulAction.toModuleEnd R V) g x
  one_smul x := LinearMap.congr_fun
    (Representation.ind H.subtype (DistribMulAction.toModuleEnd R V)).map_one x
  mul_smul g₁ g₂ x := LinearMap.congr_fun
    ((Representation.ind H.subtype (DistribMulAction.toModuleEnd R V)).map_mul g₁ g₂) x
  smul_zero g := map_zero (Representation.ind H.subtype (DistribMulAction.toModuleEnd R V) g)
  smul_add g x y := map_add (Representation.ind H.subtype (DistribMulAction.toModuleEnd R V) g) x y
scoped[MulAction.IndV] attribute [instance] instDistribMulActionIndV
open scoped MulAction.IndV
variable (R) in
/-- Scalar multiplications by $G$ and $R$ commute on `Representation.IndV`. -/
theorem instSMulCommClassIndV (H : Subgroup G) (V : Type*) [AddCommGroup V] [Module R V]
    [DistribMulAction H V] [SMulCommClass H R V] :
    SMulCommClass G R (Representation.IndV H.subtype (DistribMulAction.toModuleEnd R V)) :=
  ⟨fun g r x ↦ map_smul (Representation.ind H.subtype (DistribMulAction.toModuleEnd R V) g) r x⟩
scoped[MulAction.IndV] attribute [instance] instSMulCommClassIndV
/-- Left $G$-action on $H \backslash (G \times Y)$ via $g_1 \cdot [g, y] = [g g_1^{-1}, y]$. -/
@[instance_reducible]
def inducedBalancedMulAction (H : Subgroup G) (Y : Type*) [MulAction H Y] :
    MulAction G (Quotient (orbitRel H (G × Y))) where
  smul g₁ := Quotient.map (fun gy : G × Y ↦ (gy.1 * g₁⁻¹, gy.2)) fun ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ ⟨h, hh⟩ ↦ by
    refine ⟨h, ?_⟩; simp only [Prod.smul_mk, Subgroup.smul_def, smul_eq_mul, Prod.mk.injEq] at hh ⊢
    exact ⟨by rw [← mul_assoc, hh.1], hh.2⟩
  one_smul := Quotient.ind fun ⟨g, y⟩ ↦ by
    change Quotient.mk _ (g * (1 : G)⁻¹, y) = Quotient.mk _ (g, y); simp
  mul_smul g₁ g₂ := Quotient.ind fun ⟨g, y⟩ ↦ by
    change Quotient.mk _ (g * (g₁ * g₂)⁻¹, y) = Quotient.mk _ (g * g₂⁻¹ * g₁⁻¹, y)
    simp [mul_inv_rev, mul_assoc]
attribute [local instance] inducedBalancedMulAction
/-- When $H \le G$ has finite index and $Y$ is finite, $H \backslash (G \times Y)$ is finite. -/
theorem finite_inducedBalancedQuotient (H : Subgroup G) [H.FiniteIndex] (Y : Type*)
    [MulAction H Y] [Finite Y] : Finite (Quotient (orbitRel H (G × Y))) := by
  refine Finite.of_surjective
    (fun qy : (G ⧸ H) × Y ↦ Quotient.mk (orbitRel H (G × Y)) (qy.1.out⁻¹, qy.2))
    (Quotient.ind fun ⟨g, y⟩ ↦ ?_)
  let c : G ⧸ H := QuotientGroup.mk g⁻¹
  have hmem : g * c.out ∈ H := by
    simpa [mul_inv_rev] using H.inv_mem (QuotientGroup.eq.mp (QuotientGroup.out_eq' c))
  let h : H := ⟨g * c.out, hmem⟩
  exact ⟨(c, h⁻¹ • y), Quotient.sound ⟨h⁻¹, by simp [h, Prod.smul_mk, Subgroup.smul_def,
    mul_assoc]⟩⟩

variable (R) in
/-- Forward $R$-linear map $(R[G] \otimes_R R[Y])_H \to_R R[H \backslash (G \times Y)]$. -/
noncomputable def indVToBalancedFinsupp (H : Subgroup G) (Y : Type*) [MulAction H Y] :
    Representation.IndV H.subtype (DistribMulAction.toModuleEnd R (Y →₀ R)) →ₗ[R]
      (Quotient (orbitRel H (G × Y)) →₀ R) :=
  let raw : TensorProduct R R[G] (Y →₀ R) →ₗ[R] (Quotient (orbitRel H (G × Y)) →₀ R) :=
    TensorProduct.lift <|
      (Finsupp.lift ((Y →₀ R) →ₗ[R] (Quotient (orbitRel H (G × Y)) →₀ R)) R G
        fun g ↦ Finsupp.lmapDomain R R (fun y ↦ Quotient.mk (orbitRel H (G × Y)) (g, y))) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  Representation.Coinvariants.lift _ raw fun h ↦ by
    ext g y
    have hmk : Quotient.mk (orbitRel H (G × Y)) ((h : G) * g, h • y) =
        Quotient.mk (orbitRel H (G × Y)) (g, y) := Quotient.sound ⟨h, rfl⟩
    simp [raw, Representation.leftRegular, hmk]

@[simp, grind =] lemma indVToBalancedFinsupp_coinvariants_mk_single (H : Subgroup G) (Y : Type*)
    [MulAction H Y] (g : G) (y : Y) (r : R) : indVToBalancedFinsupp R H Y
      (Representation.Coinvariants.mk
        (Representation.tprod ((Representation.leftRegular R G).comp H.subtype)
          (DistribMulAction.toModuleEnd R (Y →₀ R)))
        (MonoidAlgebra.single g 1 ⊗ₜ[R] Finsupp.single y r)) =
      Finsupp.single (Quotient.mk (orbitRel H (G × Y)) (g, y)) r := by simp [indVToBalancedFinsupp]

variable (R) in
/-- Inverse $R$-linear map $R[H \backslash (G \times Y)] \to_R (R[G] \otimes_R R[Y])_H$. -/
noncomputable def balancedFinsuppToIndV (H : Subgroup G) (Y : Type*) [MulAction H Y] :
    (Quotient (orbitRel H (G × Y)) →₀ R) →ₗ[R]
      Representation.IndV H.subtype (DistribMulAction.toModuleEnd R (Y →₀ R)) :=
  Finsupp.lift _ R _ (Quotient.lift
    (fun gy : G × Y ↦ Representation.IndV.mk H.subtype
      (DistribMulAction.toModuleEnd R (Y →₀ R)) gy.1 (Finsupp.single gy.2 (1 : R)))
    fun ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨h, hh⟩ ↦ by
      simp only [Prod.smul_mk, Subgroup.smul_def, smul_eq_mul, Prod.mk.injEq] at hh
      rcases hh with ⟨rfl, rfl⟩
      simpa [Representation.IndV.mk, Representation.leftRegular, Subgroup.smul_def] using
        Representation.Coinvariants.mk_inv_tmul ((Representation.leftRegular R G).comp H.subtype)
          (DistribMulAction.toModuleEnd R (Y →₀ R))
          (MonoidAlgebra.single g₂ (1 : R)) (Finsupp.single (h • y₂) (1 : R)) h⁻¹)

@[simp, grind =] lemma balancedFinsuppToIndV_single_mk (H : Subgroup G) (Y : Type*) [MulAction H Y]
    (g : G) (y : Y) (r : R) : balancedFinsuppToIndV R H Y
      (Finsupp.single (Quotient.mk (orbitRel H (G × Y)) (g, y)) r) =
      Representation.IndV.mk H.subtype (DistribMulAction.toModuleEnd R (Y →₀ R)) g
        (Finsupp.single y r) := by
  rw [show Finsupp.single y r = r • Finsupp.single y (1 : R) by simp, map_smul]
  simp only [balancedFinsuppToIndV, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul]; rfl

variable (R) in
/-- Canonical isomorphism $(R[G] \otimes_R R[Y])_H \simeq_R R[H \backslash (G \times Y)]$. -/
noncomputable def indVBalancedFinsuppLinearEquiv (H : Subgroup G) (Y : Type*) [MulAction H Y] :
    Representation.IndV H.subtype (DistribMulAction.toModuleEnd R (Y →₀ R)) ≃ₗ[R]
      (Quotient (orbitRel H (G × Y)) →₀ R) :=
  LinearEquiv.ofLinearMap (indVToBalancedFinsupp R H Y) (balancedFinsuppToIndV R H Y)
    (Finsupp.lhom_ext' fun q ↦ Quotient.inductionOn q fun ⟨_, _⟩ ↦ LinearMap.ext_ring (by simp))
    (by ext g y; simp)

lemma indVBalancedFinsuppLinearEquiv_def (H : Subgroup G) (Y : Type*) [MulAction H Y] :
    (indVBalancedFinsuppLinearEquiv R H Y).toLinearMap = indVToBalancedFinsupp R H Y := rfl

@[simp, grind =] lemma indVBalancedFinsuppLinearEquiv_apply (H : Subgroup G) (Y : Type*)
    [MulAction H Y] (x : Representation.IndV H.subtype (DistribMulAction.toModuleEnd R (Y →₀ R))) :
    indVBalancedFinsuppLinearEquiv R H Y x = indVToBalancedFinsupp R H Y x := rfl

@[simp, grind =] lemma indVBalancedFinsuppLinearEquiv_symm_apply (H : Subgroup G) (Y : Type*)
    [MulAction H Y] (v : Quotient (orbitRel H (G × Y)) →₀ R) :
    (indVBalancedFinsuppLinearEquiv R H Y).symm v = balancedFinsuppToIndV R H Y v := rfl

/-- `MulAction.indVBalancedFinsuppLinearEquiv` intertwines `Representation.ind` with
`MulAction.permutationAction` on $H \backslash (G \times Y)$. -/
theorem indVBalancedFinsuppLinearEquiv_smul (H : Subgroup G) (Y : Type*) [MulAction H Y]
    (g₁ : G) (x : Representation.IndV H.subtype (DistribMulAction.toModuleEnd R (Y →₀ R))) :
    indVBalancedFinsuppLinearEquiv R H Y (g₁ • x) =
      permutationAction R G (Quotient (orbitRel H (G × Y))) g₁
        (indVBalancedFinsuppLinearEquiv R H Y x) :=
  LinearMap.congr_fun (by
    ext g y
    have hsmul : g₁ • Quotient.mk (orbitRel H (G × Y)) (g, y) =
        Quotient.mk (orbitRel H (G × Y)) (g * g₁⁻¹, y) := rfl
    simp [hsmul] :
    (indVToBalancedFinsupp R H Y).comp
      (Representation.ind H.subtype (DistribMulAction.toModuleEnd R (Y →₀ R)) g₁) =
      (permutationAction R G (Quotient (orbitRel H (G × Y))) g₁).comp
        (indVToBalancedFinsupp R H Y)) x

/-- Induction `Representation.IndV` along `Subgroup.subtype` preserves equivariant retracts. -/
theorem IsEquivariantRetract.indV (H : Subgroup G)
    {V W : Type*} [AddCommGroup V] [Module R V] [DistribMulAction H V] [SMulCommClass H R V]
    [AddCommGroup W] [Module R W] [DistribMulAction H W] [SMulCommClass H R W]
    (hVW : IsEquivariantRetract R H V W) :
    IsEquivariantRetract R G
      (Representation.IndV H.subtype (DistribMulAction.toModuleEnd R V))
      (Representation.IndV H.subtype (DistribMulAction.toModuleEnd R W)) := by
  rcases isEquivariantRetract_iff.mp hVW with ⟨i, r, hi, hr, hcomp⟩
  let mapI : Representation.IndV H.subtype (DistribMulAction.toModuleEnd R V) →ₗ[R]
      Representation.IndV H.subtype (DistribMulAction.toModuleEnd R W) :=
    Representation.Coinvariants.map _ _
      ⟨i.lTensor _, fun h ↦ by
        ext g v; simp [Representation.tprod_apply, isEquivariantLinearMap_iff.mp hi h v]⟩
  let mapR : Representation.IndV H.subtype (DistribMulAction.toModuleEnd R W) →ₗ[R]
      Representation.IndV H.subtype (DistribMulAction.toModuleEnd R V) :=
    Representation.Coinvariants.map _ _
      ⟨r.lTensor _, fun h ↦ by
        ext g w; simp [Representation.tprod_apply, isEquivariantLinearMap_iff.mp hr h w]⟩
  refine isEquivariantRetract_iff.mpr ⟨mapI, mapR,
    (isEquivariantLinearMap_iff (G := G)).mpr fun g x ↦ LinearMap.congr_fun
      (by ext g₀ v; simp [mapI] :
      mapI ∘ₗ Representation.ind H.subtype (DistribMulAction.toModuleEnd R V) g =
        Representation.ind H.subtype (DistribMulAction.toModuleEnd R W) g ∘ₗ mapI) x,
    (isEquivariantLinearMap_iff (G := G)).mpr fun g y ↦ LinearMap.congr_fun
      (by ext g₀ w; simp [mapR] :
      mapR ∘ₗ Representation.ind H.subtype (DistribMulAction.toModuleEnd R W) g =
        Representation.ind H.subtype (DistribMulAction.toModuleEnd R V) g ∘ₗ mapR) y,
    by ext g v; have hv : r (i v) = v := LinearMap.congr_fun hcomp v; simp [mapI, mapR, hv]⟩

/-- For any finite-index subgroup $H \le G$ and $p$-permutation $R[H]$-module $V$, the induced
module `Representation.IndV` is a $p$-permutation $R[G]$-module. -/
theorem IsPPermutationModule.induced (H : Subgroup G) [H.FiniteIndex]
    {V : Type*} [AddCommGroup V] [Module R V] [DistribMulAction H V] [SMulCommClass H R V]
    (hV : IsPPermutationModule R H V) :
    IsPPermutationModule R G
      (Representation.IndV H.subtype (DistribMulAction.toModuleEnd R V)) := by
  rcases isPPermutationModule_iff.mp hV with ⟨n, actH, iV, rV, hiV, hrV, hcompV⟩
  let _ : MulAction H (Fin n) := actH
  have retH : IsEquivariantRetract R H V (Fin n →₀ R) :=
    isEquivariantRetract_iff.mpr ⟨iV, rV, (isEquivariantLinearMap_iff (G := H)).mpr hiV,
      (isEquivariantLinearMap_iff (G := H)).mpr hrV, hcompV⟩
  have : Finite (Quotient (orbitRel H (G × Fin n))) := finite_inducedBalancedQuotient H (Fin n)
  let eInd := indVBalancedFinsuppLinearEquiv R H (Fin n)
  have heInd : IsEquivariantLinearMap G eInd.toLinearMap :=
    (isEquivariantLinearMap_iff (G := G)).mpr (indVBalancedFinsuppLinearEquiv_smul H (Fin n))
  exact ((isPPermutationModule_finsupp_of_finite
    (Quotient (orbitRel H (G × Fin n)))).of_retract
      (isEquivariantRetract_iff.mpr ⟨eInd.toLinearMap, eInd.symm.toLinearMap, heInd, heInd.symm,
        eInd.symm_comp⟩)).of_retract (retH.indV H)
end InducedModules

section UniversalFiniteGSet
/-- Disjoint union of left coset spaces $\mathcal{U}(G) = \coprod_{H \le G} G / H$. -/
@[ext]
structure CosetDisjointUnion (G : Type*) [Group G] where
  /-- The subgroup $H \le G$ indexing the coset space summand. -/
  subgroup : Subgroup G
  /-- The left coset $g H \in G / H$. -/
  coset : G ⧸ subgroup

namespace CosetDisjointUnion
variable {G : Type*} [Group G]
/-- Left translation action of $G$ on `MulAction.CosetDisjointUnion`. -/
instance instMulAction : MulAction G (CosetDisjointUnion G) where
  smul g y := ⟨y.subgroup, g • y.coset⟩
  one_smul := fun ⟨H, q⟩ ↦ congrArg (CosetDisjointUnion.mk H) (one_smul G q)
  mul_smul := fun g₁ g₂ ⟨H, q⟩ ↦ congrArg (CosetDisjointUnion.mk H) (mul_smul g₁ g₂ q)

lemma smul_def (g : G) (y : CosetDisjointUnion G) :
    g • y = ⟨y.subgroup, g • y.coset⟩ := rfl

@[simp, grind =] lemma smul_subgroup (g : G) (y : CosetDisjointUnion G) :
    (g • y).subgroup = y.subgroup := rfl

@[simp, grind =] lemma smul_coset (g : G) (y : CosetDisjointUnion G) :
    (g • y).coset = g • y.coset := rfl

/-- Canonical equivalence between `MulAction.CosetDisjointUnion` and $\sum_{H \le G} G / H$. -/
def equivSigma : CosetDisjointUnion G ≃ Σ H : Subgroup G, G ⧸ H :=
  ⟨fun y ↦ ⟨y.subgroup, y.coset⟩, fun s ↦ ⟨s.1, s.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

@[simp, grind =] lemma equivSigma_apply (y : CosetDisjointUnion G) :
    equivSigma y = ⟨y.subgroup, y.coset⟩ := rfl

@[simp, grind =] lemma equivSigma_symm_apply (s : Σ H : Subgroup G, G ⧸ H) :
    equivSigma.symm s = ⟨s.1, s.2⟩ := rfl

/-- When $G$ is finite, $\coprod_{H \le G} G / H$ is finite. -/
instance instFinite [Finite G] : Finite (CosetDisjointUnion G) := by
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact Finite.of_equiv (Σ H : Subgroup G, G ⧸ H) equivSigma.symm
end CosetDisjointUnion
variable {G : Type*} [Group G]
variable (G) in
/-- Canonical $G$-equivariant orbit-stabilizer embedding $X \hookrightarrow (X / G) \times
\mathcal{U}(G)$. -/
noncomputable def cosetOrbitEmbedding (X : Type*) [MulAction G X] (x : X) :
    Quotient (orbitRel G X) × CosetDisjointUnion G :=
  let ω := Quotient.mk (orbitRel G X) x
  (ω, ⟨stabilizer G ω.out,
    orbitEquivQuotientStabilizer G ω.out ⟨x, Quotient.exact (Quotient.out_eq ω).symm⟩⟩)

@[simp, grind =] lemma cosetOrbitEmbedding_fst {X : Type*} [MulAction G X] (x : X) :
    (cosetOrbitEmbedding G X x).1 = Quotient.mk (orbitRel G X) x := rfl

@[simp, grind =] lemma cosetOrbitEmbedding_snd_subgroup {X : Type*} [MulAction G X] (x : X) :
    (cosetOrbitEmbedding G X x).2.subgroup =
      stabilizer G (Quotient.out (Quotient.mk (orbitRel G X) x)) := rfl

/-- The orbit-stabilizer map `MulAction.cosetOrbitEmbedding` is injective. -/
theorem cosetOrbitEmbedding_injective {X : Type*} [MulAction G X] :
    Function.Injective (cosetOrbitEmbedding G X) := by
  intro x₁ x₂ h
  have hω : Quotient.mk (orbitRel G X) x₁ = Quotient.mk (orbitRel G X) x₂ := by
    simpa only [cosetOrbitEmbedding_fst] using congrArg Prod.fst h
  have hcoset : HEq (cosetOrbitEmbedding G X x₁).2.coset (cosetOrbitEmbedding G X x₂).2.coset :=
    (CosetDisjointUnion.ext_iff.mp (congrArg Prod.snd h)).2
  dsimp only [cosetOrbitEmbedding] at hcoset
  have haux : ∀ (ω₁ ω₂ : Quotient (orbitRel G X)) (h₁₂ : ω₁ = ω₂)
      (hx₁ : x₁ ∈ orbit G ω₁.out) (hx₂ : x₂ ∈ orbit G ω₂.out),
      HEq (orbitEquivQuotientStabilizer G ω₁.out ⟨x₁, hx₁⟩)
        (orbitEquivQuotientStabilizer G ω₂.out ⟨x₂, hx₂⟩) → x₁ = x₂ := by
    rintro ω₁ _ rfl hx₁ hx₂ hh
    exact congrArg Subtype.val ((orbitEquivQuotientStabilizer G ω₁.out).injective (eq_of_heq hh))
  exact haux _ _ hω (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) x₁)).symm)
    (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) x₂)).symm) hcoset

/-- The orbit-stabilizer map `MulAction.cosetOrbitEmbedding` is $G$-equivariant. -/
theorem cosetOrbitEmbedding_smul {X : Type*} [MulAction G X] (g : G) (x : X) :
    cosetOrbitEmbedding G X (g • x) =
      ((cosetOrbitEmbedding G X x).1, g • (cosetOrbitEmbedding G X x).2) := by
  have hω : Quotient.mk (orbitRel G X) (g • x) = Quotient.mk (orbitRel G X) x :=
    Quotient.sound ⟨g, rfl⟩
  have hsmul : ∀ (b : X) (u : orbit G b) (hgu : g • u.1 ∈ orbit G b),
      orbitEquivQuotientStabilizer G b ⟨g • u.1, hgu⟩ =
        g • orbitEquivQuotientStabilizer G b u := by
    intro b u hgu; apply (orbitEquivQuotientStabilizer G b).symm.injective
    rw [Equiv.symm_apply_apply]; apply Subtype.ext
    have hq : ((orbitEquivQuotientStabilizer G b).symm
        (orbitEquivQuotientStabilizer G b u)).1 = u.1 :=
      congrArg Subtype.val ((orbitEquivQuotientStabilizer G b).symm_apply_apply u)
    generalize orbitEquivQuotientStabilizer G b u = q at hq ⊢
    rcases QuotientGroup.mk_surjective q with ⟨g₀, rfl⟩
    rw [orbitEquivQuotientStabilizer_symm_apply] at hq
    have hsmul_mk : g • (QuotientGroup.mk g₀ : G ⧸ stabilizer G b) =
        QuotientGroup.mk (g * g₀) := rfl
    rw [hsmul_mk, orbitEquivQuotientStabilizer_symm_apply]; dsimp only; rw [← hq, mul_smul]
  refine Prod.ext (by simp [hω]) (CosetDisjointUnion.ext (by simp [hω]) ?_)
  dsimp only [cosetOrbitEmbedding, CosetDisjointUnion.smul_coset]
  have haux : ∀ (ω₁ ω₂ : Quotient (orbitRel G X)) (h₁₂ : ω₁ = ω₂)
      (hx₁ : g • x ∈ orbit G ω₁.out) (hx₂ : x ∈ orbit G ω₂.out),
      HEq (orbitEquivQuotientStabilizer G ω₁.out ⟨g • x, hx₁⟩)
        (g • orbitEquivQuotientStabilizer G ω₂.out ⟨x, hx₂⟩) := by
    rintro ω₁ _ rfl hx₁ hx₂; exact heq_of_eq (hsmul ω₁.out ⟨x, hx₂⟩ hx₁)
  exact haux _ _ hω (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) (g • x))).symm)
    (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) x)).symm)

variable (G) in
/-- A $G$-set $Y$ is universal for finite $G$-sets if every finite $G$-set $X$ embeds
$G$-equivariantly into $\mathrm{Fin}\,n \times Y$ for some $n \in \mathbb{N}$. -/
def IsUniversalFiniteGSet (Y : Type*) [MulAction G Y] : Prop :=
  ∀ (X : Type) [Finite X] [MulAction G X],
    ∃ (n : ℕ) (i : X → Fin n × Y),
      Function.Injective i ∧ ∀ (g : G) (x : X), i (g • x) = ((i x).1, g • (i x).2)

@[simp, grind =] lemma isUniversalFiniteGSet_iff {Y : Type*} [MulAction G Y] :
    IsUniversalFiniteGSet G Y ↔
      ∀ (X : Type) [Finite X] [MulAction G X],
        ∃ (n : ℕ) (i : X → Fin n × Y),
          Function.Injective i ∧ ∀ (g : G) (x : X), i (g • x) = ((i x).1, g • (i x).2) := Iff.rfl

/-- `MulAction.CosetDisjointUnion` is universal for finite $G$-sets. -/
theorem isUniversalFiniteGSet_cosetDisjointUnion :
    IsUniversalFiniteGSet G (CosetDisjointUnion G) := by
  intro X _ _; classical
  let fq : Fintype (Quotient (orbitRel G X)) := Fintype.ofFinite _
  let eFin := @Fintype.equivFin (Quotient (orbitRel G X)) fq
  refine ⟨@Fintype.card (Quotient (orbitRel G X)) fq,
    fun x ↦ (eFin (cosetOrbitEmbedding G X x).1, (cosetOrbitEmbedding G X x).2),
    fun x₁ x₂ h ↦ ?_, fun g x ↦ by dsimp only; rw [cosetOrbitEmbedding_smul]⟩
  dsimp only at h; obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact @cosetOrbitEmbedding_injective G _ X _ x₁ x₂ (Prod.ext (eFin.injective h1) h2)

/-- Non-tautology witness: $\mathrm{Fin}\,3$ under $\mathfrak{S}_3$ is not universal for finite
$\mathfrak{S}_3$-sets. -/
theorem not_isUniversalFiniteGSet_fin_three :
    ¬ IsUniversalFiniteGSet (Equiv.Perm (Fin 3)) (Fin 3) := by
  intro hU; obtain ⟨n, i, hinj, heq⟩ := hU (Equiv.Perm (Fin 3))
  rcases h1 : i 1 with ⟨k, y⟩
  have hfix : ∃ τ : Equiv.Perm (Fin 3), τ ≠ 1 ∧ τ • y = y := by
    fin_cases y
    · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  rcases hfix with ⟨τ, hτ_ne, hτ_fix⟩
  have hsmul := heq τ 1; rw [smul_eq_mul, mul_one, h1, hτ_fix] at hsmul
  exact hτ_ne (hinj (by simpa [h1] using hsmul))
end UniversalFiniteGSet
end InducedModulesAndUniversalGSet

end MulAction
