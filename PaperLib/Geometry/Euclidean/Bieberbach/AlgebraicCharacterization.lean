module

public import PaperLib.Geometry.Euclidean.Bieberbach.Theorem
public import Mathlib.GroupTheory.SemidirectProduct

import PaperLib.Geometry.Euclidean.Bieberbach.ClosedSubgroup
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.Group

/-!
# Zassenhaus's Algebraic Characterization of Crystallographic Groups

This module establishes the abstract group-theoretic characterization of Euclidean crystallographic
groups (Zassenhaus, 1948; Karel Dekimpe, *Almost Bieberbach Groups: Affine and Polynomial
Structures*, Lecture Notes in Mathematics, vol. 1639, Springer, 1996) in arbitrary dimension
$k \in \mathbb{N}$ under standard Lean axioms:

* **Abstract crystallographic group predicates**: `EuclideanGeometry.IsCrystallographicGroupOfDim`
  and `EuclideanGeometry.IsCrystallographicGroup`, together with invariance under `MulEquiv`
  (`EuclideanGeometry.IsCrystallographicGroupOfDim.of_mulEquiv`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_congr`,
  `EuclideanGeometry.isCrystallographicGroup_congr`) and canonical base witnesses in dimension $0$
  (`EuclideanGeometry.isCrystallographicGroupOfDim_of_subsingleton`) and on
  `Multiplicative (Fin k → ℤ)`
  (`EuclideanGeometry.isCrystallographicGroupOfDim_multiplicative_pi_int`).
* **Necessary algebraic conditions**: every crystallographic group $\Gamma$ of dimension $k$
  contains a normal subgroup $A \trianglelefteq \Gamma$ of finite index, isomorphic to
  $\mathbb{Z}^k$, that is maximal abelian in $\Gamma$ in the sense that its centralizer in
  $\Gamma$ equals $A$
  (`EuclideanGeometry.exists_normal_freeAbelian_maximal_of_isCrystallographicGroupOfDim`).
* **Sufficient algebraic conditions via 1-cocycle averaging**: conversely, any abstract group
  $\Gamma$ admitting a normal finite-index subgroup $A \simeq \mathbb{Z}^k$ with $C_\Gamma(A) = A$
  embeds isomorphically onto a crystallographic subgroup of $\mathrm{Isom}(\mathbb{R}^k)$
  (`EuclideanGeometry.isCrystallographicGroupOfDim_of_normal_freeAbelian_maximal`, combined into
  `EuclideanGeometry.isCrystallographicGroupOfDim_iff_exists_normal_freeAbelian_maximal`), along
  with an ergonomic finite-basis version
  (`EuclideanGeometry.isCrystallographicGroupOfDim_of_fintype_basis`) and the faithful-holonomy
  characterization of split semidirect products $N \rtimes_\varphi G$
  (`EuclideanGeometry.isCrystallographicGroupOfDim_semidirectProduct`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_semidirectProduct_iff`).

## Main declarations

* `EuclideanGeometry.IsCrystallographicGroupOfDim`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_def`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_iff`.
* `EuclideanGeometry.IsCrystallographicGroup`,
  `EuclideanGeometry.isCrystallographicGroup_def`,
  `EuclideanGeometry.isCrystallographicGroup_iff`.
* `EuclideanGeometry.IsCrystallographicGroupOfDim.of_mulEquiv`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_congr`,
  `EuclideanGeometry.isCrystallographicGroup_congr`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_of_subsingleton`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_multiplicative_pi_int`.
* `EuclideanGeometry.exists_normal_freeAbelian_maximal_of_isCrystallographicGroupOfDim`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_of_normal_freeAbelian_maximal`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_iff_exists_normal_freeAbelian_maximal`.
* `EuclideanGeometry.isCrystallographicGroupOfDim_of_fintype_basis`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_semidirectProduct`,
  `EuclideanGeometry.isCrystallographicGroupOfDim_semidirectProduct_iff`.
-/

public section

namespace EuclideanGeometry

/-! ### Abstract crystallographic group predicates and invariance -/

section Defs

/-- An abstract group $\Gamma$ is a **crystallographic group of dimension $k$** if it is
isomorphic as a group to some crystallographic subgroup $G \le \mathrm{Isom}(\mathbb{R}^k)$. -/
@[expose] def IsCrystallographicGroupOfDim (k : ℕ) (Γ : Type*) [Group Γ] : Prop :=
  ∃ G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)),
    IsCrystallographic G ∧ Nonempty (Γ ≃* G)

/-- Definitional unfolding of `EuclideanGeometry.IsCrystallographicGroupOfDim`. -/
theorem isCrystallographicGroupOfDim_def (k : ℕ) (Γ : Type*) [Group Γ] :
    IsCrystallographicGroupOfDim k Γ =
      (∃ G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)),
        IsCrystallographic G ∧ Nonempty (Γ ≃* G)) := rfl

@[simp, grind =]
theorem isCrystallographicGroupOfDim_iff {k : ℕ} {Γ : Type*} [Group Γ] :
    IsCrystallographicGroupOfDim k Γ ↔
      ∃ G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)),
        IsCrystallographic G ∧ Nonempty (Γ ≃* G) := Iff.rfl

/-- An abstract group $\Gamma$ is a **crystallographic group** if it is a crystallographic group
of dimension $k$ for some $k \in \mathbb{N}$. -/
@[expose] def IsCrystallographicGroup (Γ : Type*) [Group Γ] : Prop :=
  ∃ k : ℕ, IsCrystallographicGroupOfDim k Γ

/-- Definitional unfolding of `EuclideanGeometry.IsCrystallographicGroup`. -/
theorem isCrystallographicGroup_def (Γ : Type*) [Group Γ] :
    IsCrystallographicGroup Γ = (∃ k : ℕ, IsCrystallographicGroupOfDim k Γ) := rfl

@[simp, grind =]
theorem isCrystallographicGroup_iff {Γ : Type*} [Group Γ] :
    IsCrystallographicGroup Γ ↔ ∃ k : ℕ, IsCrystallographicGroupOfDim k Γ := Iff.rfl

/-- Being crystallographic of dimension $k$ is preserved along multiplicative group
isomorphisms. -/
theorem IsCrystallographicGroupOfDim.of_mulEquiv {k : ℕ} {Γ Γ' : Type*} [Group Γ] [Group Γ']
    (h : IsCrystallographicGroupOfDim k Γ) (e : Γ ≃* Γ') :
    IsCrystallographicGroupOfDim k Γ' := by
  obtain ⟨G, hG, ⟨f⟩⟩ := h
  exact ⟨G, hG, ⟨e.symm.trans f⟩⟩

/-- Multiplicatively isomorphic groups are simultaneously crystallographic of dimension $k$. -/
theorem isCrystallographicGroupOfDim_congr {k : ℕ} {Γ Γ' : Type*} [Group Γ] [Group Γ']
    (e : Γ ≃* Γ') :
    IsCrystallographicGroupOfDim k Γ ↔ IsCrystallographicGroupOfDim k Γ' :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Multiplicatively isomorphic groups are simultaneously crystallographic. -/
theorem isCrystallographicGroup_congr {Γ Γ' : Type*} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') :
    IsCrystallographicGroup Γ ↔ IsCrystallographicGroup Γ' :=
  exists_congr fun _ ↦ isCrystallographicGroupOfDim_congr e

/-- Every trivial group is a crystallographic group of dimension $0$. -/
theorem isCrystallographicGroupOfDim_of_subsingleton (Γ : Type*) [Group Γ] [Subsingleton Γ] :
    IsCrystallographicGroupOfDim 0 Γ := by
  refine ⟨intTranslationSubgroup 0, isCrystallographic_intTranslationSubgroup 0, ⟨?_⟩⟩
  exact
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun g ↦ Subtype.ext (IsometryEquiv.ext fun x ↦ Subsingleton.elim _ _)
      map_mul' := fun _ _ ↦ rfl }

private noncomputable def intTranslationSubgroupMulEquiv (k : ℕ) :
    Multiplicative (Fin k → ℤ) ≃* intTranslationSubgroup k where
  toFun z :=
    ⟨IsometryEquiv.addRight (WithLp.toLp 2 fun i ↦ ((Multiplicative.toAdd z i : ℤ) : ℝ)),
      addRight_mem_translationSubgroup _, fun i ↦ ⟨Multiplicative.toAdd z i, by simp⟩⟩
  invFun g := Multiplicative.ofAdd fun i ↦ Classical.choose (g.2.2 i)
  left_inv z := by
    apply Multiplicative.toAdd.injective
    ext i
    apply Int.cast_injective (α := ℝ)
    have hi := Classical.choose_spec
      ((⟨IsometryEquiv.addRight (WithLp.toLp 2 fun j ↦ ((Multiplicative.toAdd z j : ℤ) : ℝ)),
        addRight_mem_translationSubgroup _, fun j ↦ ⟨Multiplicative.toAdd z j, by simp⟩⟩ :
          intTranslationSubgroup k).2.2 i)
    exact hi.symm.trans (by simp [eucTrans_addRight])
  right_inv g := by
    apply Subtype.ext
    apply isometryEquiv_ext_eucRot_eucTrans
    · rw [eucRot_addRight, mem_translationSubgroup_iff.mp g.2.1]
    · ext i
      simpa using (Classical.choose_spec (g.2.2 i)).symm
  map_mul' z₁ z₂ := by
    apply Subtype.ext
    refine IsometryEquiv.ext fun x ↦ ?_
    ext i
    simp [IsometryEquiv.mul_apply, add_comm, add_left_comm]

/-- For every $k \in \mathbb{N}$, the free abelian group `Multiplicative (Fin k → ℤ)` of rank $k$
is crystallographic of dimension $k$, realized by the standard integer lattice
`EuclideanGeometry.intTranslationSubgroup k`. -/
theorem isCrystallographicGroupOfDim_multiplicative_pi_int (k : ℕ) :
    IsCrystallographicGroupOfDim k (Multiplicative (Fin k → ℤ)) :=
  ⟨intTranslationSubgroup k, isCrystallographic_intTranslationSubgroup k,
    ⟨intTranslationSubgroupMulEquiv k⟩⟩

end Defs

/-! ### Forward direction: Bieberbach's First Theorem implies maximal normal lattice -/

section Forward

/-- **Zassenhaus's Characterization (Necessary Direction)**: every crystallographic group $\Gamma$
of dimension $k$ contains a normal subgroup $A \trianglelefteq \Gamma$ of finite quotient
$\Gamma / A$, isomorphic to `Multiplicative (Fin k → ℤ)`, that equals its own centralizer in
$\Gamma$ ($\forall g \in \Gamma,\; (\forall a \in A,\; g a g^{-1} = a) \implies g \in A$). -/
theorem exists_normal_freeAbelian_maximal_of_isCrystallographicGroupOfDim
    {k : ℕ} {Γ : Type*} [Group Γ] (hΓ : IsCrystallographicGroupOfDim k Γ) :
    ∃ A : Subgroup Γ, A.Normal ∧ Finite (Γ ⧸ A) ∧
      Nonempty (A ≃* Multiplicative (Fin k → ℤ)) ∧
      ∀ g : Γ, (∀ a ∈ A, g * a * g⁻¹ = a) → g ∈ A := by
  obtain ⟨G, hG, ⟨e⟩⟩ := hΓ
  let : DiscreteTopology (translationSubmodule G) :=
    discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
  obtain ⟨hL_norm, hL_finIdx, _, hLat, ⟨eL⟩⟩ := bieberbach_first_theorem hG
  let L : Subgroup G := (maximalTranslationLattice G).subgroupOf G
  have hL_max : ∀ g : G, (∀ a ∈ L, g * a * g⁻¹ = a) → g ∈ L := by
    intro g hcent
    rw [Subgroup.mem_subgroupOf, mem_maximalTranslationLattice_iff]
    refine ⟨g.2, ?_⟩
    let T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      (eucRot g.1).toLinearMap - LinearMap.id
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := LinearMap.ker T
    have hsub : (translationSubmodule G : Set (EuclideanSpace ℝ (Fin k))) ⊆ (K : Set _) := by
      intro v hv
      have hvG : IsometryEquiv.addRight v ∈ G := (mem_translationSubmodule_iff).mp hv
      have hvL : (⟨IsometryEquiv.addRight v, hvG⟩ : G) ∈ L := by
        rw [Subgroup.mem_subgroupOf, mem_maximalTranslationLattice_iff]
        exact ⟨hvG, eucRot_addRight v⟩
      have hcomm := congrArg Subtype.val (hcent ⟨IsometryEquiv.addRight v, hvG⟩ hvL)
      change g.1 * IsometryEquiv.addRight v * g.1⁻¹ = IsometryEquiv.addRight v at hcomm
      rw [conj_addRight] at hcomm
      have htrans := congrArg eucTrans hcomm
      rw [eucTrans_addRight, eucTrans_addRight] at htrans
      change T v = 0
      simp [T, htrans]
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) ≤ K := by
      rw [← hLat.span_top]
      exact Submodule.span_le.mpr hsub
    refine LinearIsometryEquiv.ext fun x ↦ ?_
    have hx : x ∈ K := htop Submodule.mem_top
    change T x = 0 at hx
    simpa [T, sub_eq_zero] using hx
  let A : Subgroup Γ := L.comap e.toMonoidHom
  have hA_norm : A.Normal := L.normal_comap e.toMonoidHom
  have hQ_fin : Finite (G ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
  let eQ : (Γ ⧸ A) ≃* (G ⧸ L) :=
    QuotientGroup.congr A L e (Subgroup.map_comap_eq_self_of_surjective e.surjective L)
  have hA_fin : Finite (Γ ⧸ A) := Finite.of_equiv (G ⧸ L) eQ.symm.toEquiv
  let eAL : A ≃* L :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simp [A, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (by simp))
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul e x₁.1 x₂.1) }
  let eL_max : L ≃* maximalTranslationLattice G :=
    Subgroup.subgroupOfEquivOfLe (inf_le_left : maximalTranslationLattice G ≤ G)
  refine ⟨A, hA_norm, hA_fin, ⟨eAL.trans (eL_max.trans eL)⟩, ?_⟩
  intro γ hγ
  change e γ ∈ L
  refine hL_max (e γ) fun b hb ↦ ?_
  have hb' : e.symm b ∈ A := by simp [A, hb]
  have h1 := congrArg e (hγ (e.symm b) hb')
  simpa [map_mul, map_inv] using h1

end Forward

/-! ### Averaged invariant Euclidean metric and 1-cocycle realization -/

section AveragedMetric

private def intVec {k : ℕ} (z : Fin k → ℤ) : Fin k → ℝ :=
  fun i ↦ (z i : ℝ)

private theorem intVec_zero {k : ℕ} : intVec (0 : Fin k → ℤ) = 0 := by
  ext i; simp [intVec]

private theorem intVec_add {k : ℕ} (z₁ z₂ : Fin k → ℤ) :
    intVec (z₁ + z₂) = intVec z₁ + intVec z₂ := by
  ext i; simp [intVec]

private theorem intVec_injective {k : ℕ} : Function.Injective (intVec (k := k)) := by
  intro z₁ z₂ h
  ext i
  exact Int.cast_injective (congrFun h i)

private def linExt {k : ℕ} (φ : (Fin k → ℤ) →+ (Fin k → ℤ)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun v i := ∑ j : Fin k, v j * ((φ (Pi.single j 1) i : ℤ) : ℝ)
  map_add' u v := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    ext i
    simp [mul_assoc, Finset.mul_sum]

private theorem linExt_intVec {k : ℕ} (φ : (Fin k → ℤ) →+ (Fin k → ℤ)) (z : Fin k → ℤ) :
    linExt φ (intVec z) = intVec (φ z) := by
  have hz : z = ∑ j : Fin k, z j • Pi.single j (1 : ℤ) := by
    ext m
    simp [Pi.single_apply]
  ext i
  conv_rhs => rw [hz, map_sum]
  simp_rw [map_zsmul]
  simp [linExt, intVec]

private theorem vec_eq_sum_intVec_single {k : ℕ} (v : Fin k → ℝ) :
    v = ∑ j : Fin k, v j • intVec (Pi.single j (1 : ℤ)) := by
  ext i
  simp [intVec, Pi.single_apply]

private theorem linExt_ext_single {k : ℕ} {L₁ L₂ : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)}
    (h : ∀ j : Fin k, L₁ (intVec (Pi.single j 1)) = L₂ (intVec (Pi.single j 1))) :
    L₁ = L₂ := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  conv_lhs => rw [vec_eq_sum_intVec_single v]
  conv_rhs => rw [vec_eq_sum_intVec_single v]
  simp [map_sum, map_smul, h]

private theorem linExt_id {k : ℕ} : linExt (AddMonoidHom.id (Fin k → ℤ)) = LinearMap.id :=
  linExt_ext_single fun j ↦ by simp [linExt_intVec]

private theorem linExt_comp {k : ℕ} (φ₁ φ₂ : (Fin k → ℤ) →+ (Fin k → ℤ)) :
    linExt (φ₁.comp φ₂) = (linExt φ₁).comp (linExt φ₂) :=
  linExt_ext_single fun j ↦ by simp [linExt_intVec]

private structure AvgSpace {k : ℕ} {Q : Type*} [Group Q] [Fintype Q]
    (_ρ : Q →* ((Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))) where
  ofVec ::
  toVec : Fin k → ℝ

private instance instAddCommGroupAvgSpace {k : ℕ} {Q : Type*} [Group Q] [Fintype Q]
    (ρ : Q →* ((Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))) : AddCommGroup (AvgSpace ρ) where
  zero := ⟨0⟩
  add u v := ⟨u.toVec + v.toVec⟩
  neg u := ⟨-u.toVec⟩
  sub u v := ⟨u.toVec - v.toVec⟩
  nsmul n u := ⟨n • u.toVec⟩
  zsmul n u := ⟨n • u.toVec⟩
  add_assoc _ _ _ := congrArg AvgSpace.ofVec (add_assoc _ _ _)
  zero_add _ := congrArg AvgSpace.ofVec (zero_add _)
  add_zero _ := congrArg AvgSpace.ofVec (add_zero _)
  neg_add_cancel _ := congrArg AvgSpace.ofVec (neg_add_cancel _)
  add_comm _ _ := congrArg AvgSpace.ofVec (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg AvgSpace.ofVec (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg AvgSpace.ofVec (zero_smul _ _)
  nsmul_succ n u := congrArg AvgSpace.ofVec (succ_nsmul u.toVec n)
  zsmul_zero' _ := congrArg AvgSpace.ofVec (zero_smul _ _)
  zsmul_succ' n u := congrArg AvgSpace.ofVec (SubNegMonoid.zsmul_succ' n u.toVec)
  zsmul_neg' n u := congrArg AvgSpace.ofVec (SubNegMonoid.zsmul_neg' n u.toVec)

private instance instModuleRealAvgSpace {k : ℕ} {Q : Type*} [Group Q] [Fintype Q]
    (ρ : Q →* ((Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))) : Module ℝ (AvgSpace ρ) where
  smul r u := ⟨r • u.toVec⟩
  one_smul _ := congrArg AvgSpace.ofVec (one_smul _ _)
  mul_smul _ _ _ := congrArg AvgSpace.ofVec (mul_smul _ _ _)
  smul_zero _ := congrArg AvgSpace.ofVec (smul_zero _)
  smul_add _ _ _ := congrArg AvgSpace.ofVec (smul_add _ _ _)
  add_smul _ _ _ := congrArg AvgSpace.ofVec (add_smul _ _ _)
  zero_smul _ := congrArg AvgSpace.ofVec (zero_smul _ _)

private def avgSpaceLinearEquiv {k : ℕ} {Q : Type*} [Group Q] [Fintype Q]
    (ρ : Q →* ((Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))) : AvgSpace ρ ≃ₗ[ℝ] (Fin k → ℝ) where
  toFun := AvgSpace.toVec
  invFun := AvgSpace.ofVec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
private def avgInnerCore {k : ℕ} {Q : Type*} [Group Q] [Fintype Q]
    (ρ : Q →* ((Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))) : InnerProductSpace.Core ℝ (AvgSpace ρ) where
  inner u v := ∑ q : Q, ∑ i : Fin k, ρ q u.toVec i * ρ q v.toVec i
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  add_left u₁ u₂ v := by
    change (∑ q : Q, ∑ i : Fin k, ρ q (u₁.toVec + u₂.toVec) i * ρ q v.toVec i) = _
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left u v r := by
    change (∑ q : Q, ∑ i : Fin k, ρ q (r • u.toVec) i * ρ q v.toVec i) = _
    simp only [RCLike.conj_to_real, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
  definite u hu := by
    have hq_nonneg : ∀ q ∈ (Finset.univ : Finset Q),
        0 ≤ ∑ i : Fin k, ρ q u.toVec i * ρ q u.toVec i :=
      fun q _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hq_nonneg).mp hu 1 (Finset.mem_univ 1)
    simp only [map_one, FunLike.coe_one_eq_id, id_eq] at h1
    have hi_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ u.toVec i * u.toVec i :=
      fun i _ ↦ mul_self_nonneg _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hi_nonneg).mp h1
    cases u with
    | ofVec vec =>
      congr
      ext i
      exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private theorem exists_invariant_euclidean_equiv {k : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (ρ : Q →* ((Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))) :
    ∃ (Φ : (Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k))
      (ρEuc : Q →* (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))),
      ∀ (q : Q) (v : Fin k → ℝ), ρEuc q (Φ v) = Φ (ρ q v) := by
  let _ := Fintype.ofFinite Q
  let c : InnerProductSpace.Core ℝ (AvgSpace ρ) := avgInnerCore ρ
  let _ : InnerProductSpace.Core ℝ (AvgSpace ρ) := c
  let _ : NormedAddCommGroup (AvgSpace ρ) := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (AvgSpace ρ) := InnerProductSpace.ofCore inferInstance
  have _ : Module.Finite ℝ (AvgSpace ρ) := Module.Finite.equiv (avgSpaceLinearEquiv ρ).symm
  have hfin : Module.finrank ℝ (AvgSpace ρ) = k := by
    rw [(avgSpaceLinearEquiv ρ).finrank_eq, Module.finrank_fin_fun]
  let Φ₀ : AvgSpace ρ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((stdOrthonormalBasis ℝ (AvgSpace ρ)).reindex (finCongr hfin)).repr
  let Φ : (Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (avgSpaceLinearEquiv ρ).symm.trans Φ₀.toLinearEquiv
  have hnorm_avg : ∀ (q₀ : Q) (u : AvgSpace ρ), ‖(⟨ρ q₀ u.toVec⟩ : AvgSpace ρ)‖ = ‖u‖ := by
    intro q₀ u
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hsq : ∀ w : AvgSpace ρ, ‖w‖ ^ 2 = ∑ q : Q, ∑ i : Fin k, ρ q w.toVec i * ρ q w.toVec i :=
      fun w ↦ by
        change ‖w‖ ^ 2 = c.inner w w
        simpa only [RCLike.re_to_real] using InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) w
    rw [hsq, hsq]
    have hcomp : ∀ q : Q,
        (∑ i : Fin k, ρ q (ρ q₀ u.toVec) i * ρ q (ρ q₀ u.toVec) i) =
          ∑ i : Fin k, ρ (q * q₀) u.toVec i * ρ (q * q₀) u.toVec i := by
      intro q
      simp [map_mul]
    simp_rw [hcomp]
    exact Fintype.sum_equiv (Equiv.mulRight q₀) _ _ fun _ ↦ rfl
  let mkIso : Q → (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) := fun q ↦
    { toLinearEquiv := Φ.symm.trans ((ρ q).trans Φ)
      norm_map' := fun x ↦ by
        have hx : Φ (ρ q (Φ.symm x)) = Φ₀ ⟨ρ q (Φ₀.symm x).toVec⟩ := rfl
        change ‖Φ (ρ q (Φ.symm x))‖ = ‖x‖
        rw [hx, Φ₀.norm_map, hnorm_avg q (Φ₀.symm x), Φ₀.symm.norm_map] }
  refine ⟨Φ,
    { toFun := mkIso
      map_one' := by
        ext x i
        change Φ (ρ 1 (Φ.symm x)) i = x i
        simp
      map_mul' := fun q₁ q₂ ↦ by
        ext x i
        change Φ (ρ (q₁ * q₂) (Φ.symm x)) i = Φ (ρ q₁ (Φ.symm (Φ (ρ q₂ (Φ.symm x))))) i
        simp [map_mul] },
    fun q v ↦ ?_⟩
  change Φ (ρ q (Φ.symm (Φ v))) = Φ (ρ q v)
  simp

end AveragedMetric

/-! ### Converse direction and combined Zassenhaus theorem -/

section Converse

/-- **Zassenhaus's Characterization (Sufficient Direction)**: if an abstract group $\Gamma$
contains a normal subgroup $A \trianglelefteq \Gamma$ of finite quotient $\Gamma / A$ with
$A \simeq \mathrm{Multiplicative}(\mathrm{Fin}\,k \to \mathbb{Z})$ whose centralizer in $\Gamma$
equals $A$, then $\Gamma$ is crystallographic of dimension $k$. -/
theorem isCrystallographicGroupOfDim_of_normal_freeAbelian_maximal
    {k : ℕ} {Γ : Type*} [Group Γ] (A : Subgroup Γ) [hAnorm : A.Normal] [Finite (Γ ⧸ A)]
    (e : A ≃* Multiplicative (Fin k → ℤ))
    (hmax : ∀ g : Γ, (∀ a ∈ A, g * a * g⁻¹ = a) → g ∈ A) :
    IsCrystallographicGroupOfDim k Γ := by
  classical
  let Q := Γ ⧸ A
  let _ : Fintype Q := Fintype.ofFinite Q
  have hA_comm : ∀ a₁ a₂ : A, a₁ * a₂ = a₂ * a₁ := fun a₁ a₂ ↦
    e.injective (by simp [mul_comm])
  have hA_val_comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy ↦
    congrArg Subtype.val (hA_comm ⟨x, hx⟩ ⟨y, hy⟩)
  -- Step 1: Conjugation action on `Fin k → ℤ` descending to `Q = Γ ⧸ A`.
  let conjZ : Γ → ((Fin k → ℤ) →+ (Fin k → ℤ)) := fun g ↦
    { toFun := fun z ↦
        Multiplicative.toAdd
          (e ⟨g * (e.symm (Multiplicative.ofAdd z)).1 * g⁻¹,
            hAnorm.conj_mem _ (e.symm (Multiplicative.ofAdd z)).2 g⟩)
      map_zero' := by simp
      map_add' := fun z₁ z₂ ↦ by
        have hmul :
            (⟨g * (e.symm (Multiplicative.ofAdd (z₁ + z₂))).1 * g⁻¹,
              hAnorm.conj_mem _ (e.symm (Multiplicative.ofAdd (z₁ + z₂))).2 g⟩ : A) =
            ⟨g * (e.symm (Multiplicative.ofAdd z₁)).1 * g⁻¹,
              hAnorm.conj_mem _ (e.symm (Multiplicative.ofAdd z₁)).2 g⟩ *
            ⟨g * (e.symm (Multiplicative.ofAdd z₂)).1 * g⁻¹,
              hAnorm.conj_mem _ (e.symm (Multiplicative.ofAdd z₂)).2 g⟩ := by
          apply Subtype.ext
          simp only [ofAdd_add, map_mul, Subgroup.coe_mul]
          group
        rw [hmul, map_mul, toAdd_mul] }
  have hconjZ_one : conjZ 1 = AddMonoidHom.id (Fin k → ℤ) := by
    ext z i
    simp [conjZ]
  have hconjZ_mul : ∀ g₁ g₂ : Γ, conjZ (g₁ * g₂) = (conjZ g₁).comp (conjZ g₂) := by
    intro g₁ g₂
    refine AddMonoidHom.ext fun z ↦ congrArg Multiplicative.toAdd (congrArg e (Subtype.ext ?_))
    simp only [conjZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofAdd_toAdd, e.symm_apply_apply]
    group
  have hconjZ_ker : ∀ a ∈ A, conjZ a = AddMonoidHom.id (Fin k → ℤ) := by
    intro a ha
    refine AddMonoidHom.ext fun z ↦ funext fun i ↦ ?_
    have hcomm :
        a * (e.symm (Multiplicative.ofAdd z)).1 * a⁻¹ = (e.symm (Multiplicative.ofAdd z)).1 := by
      rw [hA_val_comm a ha _ (e.symm _).2, mul_assoc, mul_inv_cancel, mul_one]
    simp [conjZ, hcomm]
  let ρΓ : Γ →* ((Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) :=
    { toFun := fun g ↦ LinearEquiv.ofLinearMap (linExt (conjZ g)) (linExt (conjZ g⁻¹))
        (by rw [← linExt_comp, ← hconjZ_mul, mul_inv_cancel, hconjZ_one, linExt_id])
        (by rw [← linExt_comp, ← hconjZ_mul, inv_mul_cancel, hconjZ_one, linExt_id])
      map_one' := by
        ext v i
        change linExt (conjZ 1) v i = v i
        rw [hconjZ_one, linExt_id]
        rfl
      map_mul' := fun g₁ g₂ ↦ by
        ext v i
        change linExt (conjZ (g₁ * g₂)) v i = linExt (conjZ g₁) (linExt (conjZ g₂) v) i
        rw [hconjZ_mul, linExt_comp]
        rfl }
  have hρΓ_ker : A ≤ ρΓ.ker := by
    intro a ha
    rw [MonoidHom.mem_ker]
    ext v i
    change linExt (conjZ a) v i = v i
    rw [hconjZ_ker a ha, linExt_id]
    rfl
  let ρ : Q →* ((Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) := QuotientGroup.lift A ρΓ hρΓ_ker
  -- Step 2: Averaged Q-invariant Euclidean metric and orthogonal holonomy `ρEuc`.
  obtain ⟨Φ, ρEuc, hρEuc_Φ⟩ := exists_invariant_euclidean_equiv ρ
  let latVec : A → EuclideanSpace ℝ (Fin k) :=
    fun a ↦ Φ (intVec (Multiplicative.toAdd (e a)))
  have hlatVec_one : latVec 1 = 0 := by
    simp [latVec, intVec_zero]
  have hlatVec_mul : ∀ a₁ a₂ : A, latVec (a₁ * a₂) = latVec a₁ + latVec a₂ := by
    intro a₁ a₂
    simp [latVec, intVec_add]
  have hlatVec_inj : Function.Injective latVec := fun a₁ a₂ h ↦
    e.injective (Multiplicative.toAdd.injective (intVec_injective (Φ.injective h)))
  have hlatVec_conj : ∀ (g : Γ) (a : A),
      latVec ⟨g * a.1 * g⁻¹, hAnorm.conj_mem a.1 a.2 g⟩ =
        ρEuc (QuotientGroup.mk g) (latVec a) := by
    intro g a
    have hcz : Multiplicative.toAdd (e ⟨g * a.1 * g⁻¹, hAnorm.conj_mem a.1 a.2 g⟩) =
        conjZ g (Multiplicative.toAdd (e a)) := by
      simp [conjZ]
    change Φ (intVec (Multiplicative.toAdd (e ⟨g * a.1 * g⁻¹, _⟩))) =
      ρEuc (QuotientGroup.mk g) (Φ (intVec (Multiplicative.toAdd (e a))))
    rw [hcz, hρEuc_Φ]
    congr 1
    change intVec (conjZ g _) = linExt (conjZ g) (intVec _)
    exact (linExt_intVec (conjZ g) _).symm
  -- Step 3: Averaged 1-cocycle along a set-theoretic section of `Γ → Q`.
  let sec : Q → Γ := Function.surjInv QuotientGroup.mk_surjective
  have hsec : ∀ q : Q, (sec q : Q) = q := Function.surjInv_eq QuotientGroup.mk_surjective
  have hc_mem : ∀ (g : Γ) (q : Q), g * sec q * (sec ((g : Q) * q))⁻¹ ∈ A := by
    intro g q
    rw [← QuotientGroup.eq_one_iff]
    simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hsec]
  let c : Γ → Q → A := fun g q ↦ ⟨g * sec q * (sec ((g : Q) * q))⁻¹, hc_mem g q⟩
  have hc_mul : ∀ (g₁ g₂ : Γ) (q : Q),
      c (g₁ * g₂) q =
        ⟨g₁ * (c g₂ q).1 * g₁⁻¹, hAnorm.conj_mem (c g₂ q).1 (c g₂ q).2 g₁⟩ *
          c g₁ ((g₂ : Q) * q) := by
    intro g₁ g₂ q
    apply Subtype.ext
    simp only [c, Subgroup.coe_mul, QuotientGroup.mk_mul, mul_assoc]
    group
  have hc_mem_A : ∀ (a : A) (q : Q), c a.1 q = a := by
    intro a q
    apply Subtype.ext
    have hmk : (a.1 : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr a.2
    simp [c, hmk]
  let t : Γ → EuclideanSpace ℝ (Fin k) :=
    fun g ↦ (Fintype.card Q : ℝ)⁻¹ • ∑ q : Q, latVec (c g q)
  have hcardQ_ne : (Fintype.card Q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht_mem_A : ∀ a : A, t a.1 = latVec a := by
    intro a
    simp only [t, hc_mem_A a, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hcardQ_ne]
  have ht_one : t 1 = 0 := by
    simpa [hlatVec_one] using ht_mem_A 1
  have ht_mul : ∀ g₁ g₂ : Γ, t (g₁ * g₂) = ρEuc (g₁ : Q) (t g₂) + t g₁ := by
    intro g₁ g₂
    have hsum :
        (∑ q : Q, latVec (c (g₁ * g₂) q)) =
          ρEuc (g₁ : Q) (∑ q : Q, latVec (c g₂ q)) + ∑ q : Q, latVec (c g₁ q) := by
      have hterm : ∀ q : Q,
          latVec (c (g₁ * g₂) q) =
            ρEuc (g₁ : Q) (latVec (c g₂ q)) + latVec (c g₁ ((g₂ : Q) * q)) := by
        intro q
        rw [hc_mul g₁ g₂ q, hlatVec_mul, hlatVec_conj]
      simp_rw [hterm, Finset.sum_add_distrib, ← map_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft (g₂ : Q)) _ _ fun _ ↦ rfl
    simp only [t, hsum, smul_add, map_smul]
  -- Step 4: Group homomorphism `Ψ : Γ →* Isom(ℝ^k)` and injectivity.
  let Ψ : Γ →* (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :=
    { toFun := fun g ↦ (ρEuc (g : Q)).toIsometryEquiv.trans (IsometryEquiv.addRight (t g))
      map_one' := by
        refine IsometryEquiv.ext fun x ↦ ?_
        simp [ht_one]
      map_mul' := fun g₁ g₂ ↦ by
        refine IsometryEquiv.ext fun x ↦ ?_
        simp only [IsometryEquiv.mul_apply, IsometryEquiv.trans_apply,
          LinearIsometryEquiv.coe_toIsometryEquiv, IsometryEquiv.addRight_apply,
          QuotientGroup.mk_mul, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
          map_add, ht_mul]
        abel }
  have hΨ_apply : ∀ (g : Γ) (x : EuclideanSpace ℝ (Fin k)),
      Ψ g x = ρEuc (g : Q) x + t g := fun _ _ ↦ rfl
  have hΨ_mem_A : ∀ (a : A) (x : EuclideanSpace ℝ (Fin k)),
      Ψ a.1 x = x + latVec a := by
    intro a x
    have hmk : (a.1 : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr a.2
    rw [hΨ_apply, hmk, map_one, LinearIsometryEquiv.coe_one, id_eq, ht_mem_A]
  have hΨ_inj : Function.Injective Ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have ht0 : t g = 0 := by
      have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin k) ≃ᵢ _ ↦ f 0) hg
      simpa [hΨ_apply] using h0
    have hrot1 : ∀ x : EuclideanSpace ℝ (Fin k), ρEuc (g : Q) x = x := by
      intro x
      have hx := congrArg (fun f : EuclideanSpace ℝ (Fin k) ≃ᵢ _ ↦ f x) hg
      simpa [hΨ_apply, ht0] using hx
    have hg_mem_A : g ∈ A := by
      refine hmax g fun a ha ↦ ?_
      have hvec := hlatVec_conj g ⟨a, ha⟩
      rw [hrot1] at hvec
      exact congrArg Subtype.val (hlatVec_inj hvec)
    have hlat0 : latVec ⟨g, hg_mem_A⟩ = latVec 1 := by
      rw [← ht_mem_A ⟨g, hg_mem_A⟩, ht0, hlatVec_one]
    exact congrArg Subtype.val (hlatVec_inj hlat0)
  -- Step 5: Metrical properness and cocompactness of `Ψ.range`.
  let eΨ : Γ ≃* Ψ.range :=
    MulEquiv.ofBijective Ψ.rangeRestrict
      ⟨fun g₁ g₂ h ↦ hΨ_inj (congrArg Subtype.val h), fun ⟨y, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  refine ⟨Ψ.range, ⟨?_, ?_⟩, ⟨eΨ⟩⟩
  · -- Metrical properness: decompose `Γ` into `|Q|` left cosets of `A` and bound integer coords.
    intro x R
    let Lsymm : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ) :=
      Φ.symm.toLinearMap.toContinuousLinearMap
    let M_Q : ℝ := ∑ q : Q, dist ((Ψ (sec q))⁻¹ x) x
    let B : ℝ := ‖Lsymm‖ * (max R 0 + M_Q)
    let N : ℤ := ⌈B⌉
    let box : Set (Fin k → ℤ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (-N) N
    have hbox_fin : (Set.univ ×ˢ box : Set (Q × (Fin k → ℤ))).Finite :=
      Set.Finite.prod Set.finite_univ (Set.Finite.pi fun _ ↦ Set.finite_Icc (-N) N)
    let decode : Q × (Fin k → ℤ) → Ψ.range :=
      fun p ↦ ⟨Ψ (sec p.1 * (e.symm (Multiplicative.ofAdd p.2)).1),
        sec p.1 * (e.symm (Multiplicative.ofAdd p.2)).1, rfl⟩
    refine (hbox_fin.image decode).subset fun u hu ↦ ?_
    obtain ⟨g, hg⟩ := u.2
    have hu_dist : dist (Ψ g x) x ≤ R := by
      rw [hg]
      exact MulAction.mem_orbitReturnSet_iff.mp hu
    let q : Q := (g : Q)
    have ha_mem : (sec q)⁻¹ * g ∈ A := by
      rw [← QuotientGroup.eq_one_iff]
      simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hsec, q]
    let a : A := ⟨(sec q)⁻¹ * g, ha_mem⟩
    let z : Fin k → ℤ := Multiplicative.toAdd (e a)
    have hg_eq : sec q * (e.symm (Multiplicative.ofAdd z)).1 = g := by
      simp [z, a]
    refine ⟨(q, z), ⟨trivial, fun i _ ↦ ?_⟩, ?_⟩
    · have hΨg_x : Ψ g x = Ψ (sec q) (x + Φ (intVec z)) := by
        have h1 : g = sec q * a.1 := by simp [a]
        rw [h1, map_mul, IsometryEquiv.mul_apply, hΨ_mem_A]
      have hdist_inv : dist (x + Φ (intVec z)) ((Ψ (sec q))⁻¹ x) ≤ R := by
        calc dist (x + Φ (intVec z)) ((Ψ (sec q))⁻¹ x)
            = dist (Ψ (sec q) (x + Φ (intVec z))) (Ψ (sec q) ((Ψ (sec q))⁻¹ x)) :=
              ((Ψ (sec q)).dist_eq _ _).symm
          _ = dist (Ψ g x) x := by rw [IsometryEquiv.apply_inv_self, hΨg_x]
          _ ≤ R := hu_dist
      have hq_le_M : dist ((Ψ (sec q))⁻¹ x) x ≤ M_Q :=
        Finset.single_le_sum (f := fun q' ↦ dist ((Ψ (sec q'))⁻¹ x) x)
          (fun q' _ ↦ dist_nonneg) (Finset.mem_univ q)
      have hΦ_norm : ‖Φ (intVec z)‖ ≤ max R 0 + M_Q := by
        have htri : dist (x + Φ (intVec z)) x ≤
            dist (x + Φ (intVec z)) ((Ψ (sec q))⁻¹ x) + dist ((Ψ (sec q))⁻¹ x) x :=
          dist_triangle _ _ _
        have hnorm_eq : ‖Φ (intVec z)‖ = dist (x + Φ (intVec z)) x := by
          rw [dist_eq_norm, add_sub_cancel_left]
        linarith [le_max_left R 0]
      have hcoord_abs : |(z i : ℝ)| ≤ B := by
        calc |(z i : ℝ)| = ‖intVec z i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖intVec z‖ := norm_le_pi_norm (intVec z) i
          _ = ‖Lsymm (Φ (intVec z))‖ := by simp [Lsymm]
          _ ≤ ‖Lsymm‖ * ‖Φ (intVec z)‖ := Lsymm.le_opNorm _
          _ ≤ ‖Lsymm‖ * (max R 0 + M_Q) :=
            mul_le_mul_of_nonneg_left hΦ_norm (norm_nonneg Lsymm)
      have hcoord_N : |(z i : ℝ)| ≤ (N : ℝ) := hcoord_abs.trans (Int.le_ceil B)
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hcoord_N
      exact ⟨Int.cast_le.mp (by simpa using hlow), Int.cast_le.mp hhigh⟩
    · apply Subtype.ext
      change Ψ (sec q * (e.symm (Multiplicative.ofAdd z)).1) = u.1
      rw [hg_eq, hg]
  · -- Cocompactness: round coordinates in the `Φ`-basis to nearest integers below.
    let D : ℝ := ∑ i : Fin k, ‖Φ (Pi.single i (1 : ℝ))‖
    refine ⟨D, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
    let cVec : Fin k → ℝ := Φ.symm x
    let z : Fin k → ℤ := fun i ↦ ⌊cVec i⌋
    let a : A := e.symm (Multiplicative.ofAdd z)
    refine ⟨Ψ a.1, ⟨a.1, rfl⟩, ?_⟩
    have ha0 : Ψ a.1 0 = Φ (intVec z) := by
      simp [hΨ_mem_A, latVec, a]
    have hx_sub : x - Ψ a.1 0 = ∑ i : Fin k, (cVec i - (z i : ℝ)) • Φ (Pi.single i (1 : ℝ)) := by
      have hlin : cVec - intVec z = ∑ i : Fin k, (cVec i - (z i : ℝ)) • Pi.single i (1 : ℝ) := by
        ext j
        simp [intVec, Pi.single_apply]
      calc x - Ψ a.1 0 = Φ cVec - Φ (intVec z) := by rw [ha0]; simp [cVec]
        _ = Φ (cVec - intVec z) := (map_sub Φ cVec (intVec z)).symm
        _ = ∑ i : Fin k, (cVec i - (z i : ℝ)) • Φ (Pi.single i (1 : ℝ)) := by
          rw [hlin, map_sum]
          simp [map_smul]
    rw [dist_eq_norm, hx_sub]
    calc ‖∑ i : Fin k, (cVec i - (z i : ℝ)) • Φ (Pi.single i (1 : ℝ))‖
        ≤ ∑ i : Fin k, ‖(cVec i - (z i : ℝ)) • Φ (Pi.single i (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin k, ‖Φ (Pi.single i (1 : ℝ))‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        have h0 : 0 ≤ cVec i - (z i : ℝ) := sub_nonneg.mpr (Int.floor_le (cVec i))
        have h1 : cVec i - (z i : ℝ) ≤ 1 := by
          linarith [Int.lt_floor_add_one (cVec i)]
        have habs : |cVec i - (z i : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
        exact mul_le_of_le_one_left (norm_nonneg _) habs

/-- **Zassenhaus's Algebraic Characterization of Crystallographic Groups**: an abstract group
$\Gamma$ is crystallographic of dimension $k$ if and only if $\Gamma$ contains a normal subgroup
$A \trianglelefteq \Gamma$ of finite quotient $\Gamma / A$, isomorphic to
`Multiplicative (Fin k → ℤ)`, whose centralizer in $\Gamma$ equals $A$. -/
theorem isCrystallographicGroupOfDim_iff_exists_normal_freeAbelian_maximal
    {k : ℕ} {Γ : Type*} [Group Γ] :
    IsCrystallographicGroupOfDim k Γ ↔
      ∃ A : Subgroup Γ, A.Normal ∧ Finite (Γ ⧸ A) ∧
        Nonempty (A ≃* Multiplicative (Fin k → ℤ)) ∧
        ∀ g : Γ, (∀ a ∈ A, g * a * g⁻¹ = a) → g ∈ A := by
  constructor
  · exact exists_normal_freeAbelian_maximal_of_isCrystallographicGroupOfDim
  · rintro ⟨A, hAnorm, hAfin, ⟨e⟩, hmax⟩
    exact isCrystallographicGroupOfDim_of_normal_freeAbelian_maximal A e hmax

end Converse

/-! ### Finite-basis and split semidirect product corollaries -/

section Corollaries

/-- Finite-type basis version of Zassenhaus's theorem: if $A \trianglelefteq \Gamma$ has finite
quotient $\Gamma / A$, is isomorphic to `ι → Multiplicative ℤ` for a finite index type $\iota$,
and equals its own centralizer in $\Gamma$, then $\Gamma$ is crystallographic of dimension
`Fintype.card ι`. -/
theorem isCrystallographicGroupOfDim_of_fintype_basis
    {Γ : Type*} [Group Γ] {ι : Type*} [Fintype ι] (A : Subgroup Γ) [A.Normal] [Finite (Γ ⧸ A)]
    (e : A ≃* (ι → Multiplicative ℤ))
    (hmax : ∀ g : Γ, (∀ a ∈ A, g * a * g⁻¹ = a) → g ∈ A) :
    IsCrystallographicGroupOfDim (Fintype.card ι) Γ := by
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi : (ι → Multiplicative ℤ) ≃* Multiplicative (Fin (Fintype.card ι) → ℤ) :=
    { toFun := fun f ↦ Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd (f (eFin.symm i))
      invFun := fun z j ↦ Multiplicative.ofAdd (Multiplicative.toAdd z (eFin j))
      left_inv := fun f ↦ by ext j; simp
      right_inv := fun z ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        simp
      map_mul' := fun f₁ f₂ ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        simp }
  exact isCrystallographicGroupOfDim_of_normal_freeAbelian_maximal A (e.trans ePi) hmax

/-- Split semidirect product realization: if $N \simeq \mathrm{Multiplicative}(\mathrm{Fin}\,k \to
\mathbb{Z})$, $G$ is a finite group, and $\varphi : G \to \mathrm{Aut}(N)$ is injective, then the
semidirect product $N \rtimes_\varphi G$ is crystallographic of dimension $k$. -/
theorem isCrystallographicGroupOfDim_semidirectProduct
    {k : ℕ} {N G : Type*} [Group N] [Group G] [Finite G] {φ : G →* MulAut N}
    (e : N ≃* Multiplicative (Fin k → ℤ)) (hφ : Function.Injective φ) :
    IsCrystallographicGroupOfDim k (N ⋊[φ] G) := by
  have hN_comm : ∀ n₁ n₂ : N, n₁ * n₂ = n₂ * n₁ := fun n₁ n₂ ↦
    e.injective (by simp [mul_comm])
  let A : Subgroup (N ⋊[φ] G) := (SemidirectProduct.rightHom : N ⋊[φ] G →* G).ker
  let eQ : ((N ⋊[φ] G) ⧸ A) ≃* G :=
    QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom
      SemidirectProduct.rightHom_surjective
  have _ : Finite ((N ⋊[φ] G) ⧸ A) := Finite.of_equiv G eQ.symm.toEquiv
  let eAN : A ≃* N :=
    { toFun := fun x ↦ x.1.left
      invFun := fun n ↦ ⟨SemidirectProduct.inl n, by simp [A]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hx : x.1.right = 1 := x.2
        ext <;> simp [hx]
      right_inv := fun n ↦ rfl
      map_mul' := fun x y ↦ by
        have hx : x.1.right = 1 := x.2
        simp [hx] }
  refine isCrystallographicGroupOfDim_of_normal_freeAbelian_maximal A (eAN.trans e) ?_
  intro x hx
  change x.right = 1
  apply hφ
  rw [map_one]
  refine MulEquiv.ext fun n ↦ ?_
  have hinl : SemidirectProduct.inl n ∈ A := by simp [A]
  have hconj := congrArg SemidirectProduct.left (hx (SemidirectProduct.inl n) hinl)
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, mul_one, SemidirectProduct.inv_left, map_inv,
    MulAut.inv_apply, MulEquiv.apply_symm_apply] at hconj
  rw [hN_comm x.left (φ x.right n), mul_assoc, mul_inv_cancel, mul_one] at hconj
  exact hconj

/-- Sharp faithful-holonomy criterion for split semidirect products: when
$N \simeq \mathrm{Multiplicative}(\mathrm{Fin}\,k \to \mathbb{Z})$ and $G$ is finite, the
semidirect product $N \rtimes_\varphi G$ is crystallographic of dimension $k$ if and only if
$\varphi : G \to \mathrm{Aut}(N)$ is injective. -/
theorem isCrystallographicGroupOfDim_semidirectProduct_iff
    {k : ℕ} {N G : Type*} [Group N] [Group G] [Finite G] {φ : G →* MulAut N}
    (e : N ≃* Multiplicative (Fin k → ℤ)) :
    IsCrystallographicGroupOfDim k (N ⋊[φ] G) ↔ Function.Injective φ := by
  refine ⟨fun hΓ ↦ ?_, isCrystallographicGroupOfDim_semidirectProduct e⟩
  obtain ⟨L, hLnorm, _, ⟨eL⟩, hLmax⟩ :=
    exists_normal_freeAbelian_maximal_of_isCrystallographicGroupOfDim hΓ
  have hm_pos : 0 < Nat.card G := Nat.card_pos
  have hL_pow_inj : ∀ {u v : L}, u ^ Nat.card G = v ^ Nat.card G → u = v := by
    intro u v hp
    apply eL.injective
    apply Multiplicative.toAdd.injective
    ext i
    have hi := congrFun (congrArg Multiplicative.toAdd (congrArg eL hp)) i
    simp only [map_pow, toAdd_pow] at hi
    exact mul_left_cancel₀ (Int.natCast_ne_zero_iff_pos.mpr hm_pos) hi
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  let x : N ⋊[φ] G := SemidirectProduct.inr g
  have hx_mem_L : x ∈ L := by
    refine hLmax x fun l hl ↦ ?_
    let l' : L := ⟨x * l * x⁻¹, hLnorm.conj_mem l hl x⟩
    suffices h_eq : l' = ⟨l, hl⟩ from congrArg Subtype.val h_eq
    apply hL_pow_inj
    apply Subtype.ext
    change (x * l * x⁻¹) ^ Nat.card G = l ^ Nat.card G
    rw [conj_pow]
    have hl_right : (l ^ Nat.card G).right = 1 := by
      change SemidirectProduct.rightHom (l ^ Nat.card G) = 1
      rw [map_pow]
      exact pow_card_eq_one'
    have hl_inl : l ^ Nat.card G = SemidirectProduct.inl (l ^ Nat.card G).left := by
      ext <;> simp [hl_right]
    rw [hl_inl]
    change SemidirectProduct.inr g * SemidirectProduct.inl (l ^ Nat.card G).left *
        (SemidirectProduct.inr g)⁻¹ = SemidirectProduct.inl (l ^ Nat.card G).left
    rw [← map_inv SemidirectProduct.inr g, ← SemidirectProduct.inl_aut, hg, MulAut.one_apply]
  have hx_pow : (⟨x, hx_mem_L⟩ : L) ^ Nat.card G = (1 : L) ^ Nat.card G := by
    apply Subtype.ext
    simp only [Subgroup.coe_pow, OneMemClass.coe_one, one_pow, x, ← map_pow, pow_card_eq_one',
      map_one]
  have hx_one := congrArg (fun u : L ↦ u.1.right) (hL_pow_inj hx_pow)
  simpa [x] using hx_one

end Corollaries

end EuclideanGeometry
