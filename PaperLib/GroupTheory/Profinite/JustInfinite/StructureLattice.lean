module

public import PaperLib.GroupTheory.Profinite.JustInfinite.FiniteResidual
public import PaperLib.GroupTheory.Profinite.JustInfinite.HomogeneousTree
public import Mathlib.Order.Atoms
public import Mathlib.Order.BooleanAlgebra.Defs

import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Virtual Normal Subgroups and Wilson's Structure Lattice `PaperLib.Group.StructureLattice G`

This module develops virtual normal subgroups and Wilson's structure lattice
`PaperLib.Group.StructureLattice G` for arbitrary groups and non-virtually-abelian just infinite
groups, building on `PaperLib.GroupTheory.Profinite.JustInfinite.FiniteResidual`.

## Main definitions

* `PaperLib.Group.IsVirtualNormal`: predicate for subgroups whose normalizer has finite index in
  `G`.
* `PaperLib.Group.VirtualNormal`: subtype of virtual normal subgroups of `G`, equipped with
  `PaperLib.Group.VirtualNormal.normCore`, lattice operations, conjugation action, and the
  commensurability setoid `PaperLib.Group.VirtualNormal.commensurableSetoid`.
* `PaperLib.Group.StructureLattice`: Wilson's structure lattice, defined as the quotient of
  `PaperLib.Group.VirtualNormal G` modulo commensurability, with projection
  `PaperLib.Group.StructureLattice.mk`, unconditional `Lattice`, `BoundedOrder`, and `MulAction`
  instances, centralizer complement `PaperLib.Group.StructureLattice.centralizerCompl`, and
  `PaperLib.Group.StructureLattice.booleanAlgebra` for non-virtually-abelian just infinite groups.

## Main results

* Virtual normal closure and commensurability compatibility:
  `PaperLib.Group.isVirtualNormal_def`, `PaperLib.Group.isVirtualNormal_iff`,
  `PaperLib.Group.IsJustInfinite.eq_bot_of_finite_of_isVirtualNormal`,
  `PaperLib.Group.IsJustInfinite.eq_bot_of_isMulCommutative_of_isVirtualNormal`,
  `PaperLib.Group.VirtualNormal.commensurable_inf`,
  `PaperLib.Group.VirtualNormal.commensurable_sup`,
  `PaperLib.Group.VirtualNormal.commensurable_smul`.
* Lattice, modularity, and Boolean algebra structure:
  `PaperLib.Group.StructureLattice.mk_eq_bot_iff`,
  `PaperLib.Group.StructureLattice.mk_eq_bot_iff_eq_bot`,
  `PaperLib.Group.StructureLattice.mk_eq_top_iff`,
  `PaperLib.Group.StructureLattice.mk_le_mk_iff`,
  `PaperLib.Group.StructureLattice.sup_inf_assoc_of_le`,
  `PaperLib.Group.StructureLattice.sup_centralizerCompl_eq_top`,
  `PaperLib.Group.StructureLattice.inf_eq_bot_iff_le_centralizerCompl`,
  `PaperLib.Group.StructureLattice.centralizerCompl_centralizerCompl`.
* Conjugation action, fixed-point dichotomy, atomless faithfulness, and nontrivial witness:
  `PaperLib.Group.StructureLattice.eq_bot_or_eq_top_of_forall_smul_eq`,
  `PaperLib.Group.StructureLattice.ker_smul_eq_bot_of_isAtomless`,
  `PaperLib.Group.StructureLattice.rigidVertexStabilizer_mem_Ioo_treeAut_fin_two`.

## References

* J. S. Wilson, *Groups with every proper quotient finite*, Math. Proc. Cambridge Philos. Soc.
  **69** (1971), 373–391. DOI: 10.1017/S0305004100046818.
* J. S. Wilson, *On Just Infinite Abstract and Profinite Groups*, in *New Horizons in pro-p
  Groups*, Progr. Math. **184**, Birkhäuser Boston, 2000, pp. 181–203.
  DOI: 10.1007/978-1-4612-1380-2_5.
* G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011.
  DOI: 10.1007/978-3-0348-0018-1.
-/

public section

open scoped Pointwise commutatorElement

namespace PaperLib.Group

open _root_.Group

/-! ### 1. Virtual Normal Subgroups -/

section VirtualNormal

/-- A subgroup `H` of `G` is **virtually normal** (`PaperLib.Group.IsVirtualNormal G H`) if its
normalizer in `G` has finite index in `G`. -/
@[expose]
def IsVirtualNormal (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  (Subgroup.normalizer (H : Set G)).FiniteIndex

/-- Definitional unfolding of `PaperLib.Group.IsVirtualNormal`. -/
theorem isVirtualNormal_def (G : Type*) [Group G] (H : Subgroup G) :
    IsVirtualNormal G H = (Subgroup.normalizer (H : Set G)).FiniteIndex := rfl

/-- Characterization of `PaperLib.Group.IsVirtualNormal G H` via finite index of the normalizer. -/
@[simp, grind =]
theorem isVirtualNormal_iff {G : Type*} [Group G] {H : Subgroup G} :
    IsVirtualNormal G H ↔ (Subgroup.normalizer (H : Set G)).FiniteIndex := Iff.rfl

/-- Every normal subgroup of `G` is virtually normal. -/
theorem isVirtualNormal_of_normal {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    IsVirtualNormal G H := by
  rw [isVirtualNormal_iff, Subgroup.normalizer_eq_top]
  infer_instance

/-- Every finite-index subgroup of `G` is virtually normal. -/
theorem isVirtualNormal_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    IsVirtualNormal G H :=
  Subgroup.finiteIndex_of_le Subgroup.le_normalizer

/-- The trivial subgroup `⊥` is virtually normal in `G`. -/
theorem isVirtualNormal_bot (G : Type*) [Group G] : IsVirtualNormal G ⊥ :=
  isVirtualNormal_of_normal ⊥

/-- The full subgroup `⊤` is virtually normal in `G`. -/
theorem isVirtualNormal_top (G : Type*) [Group G] : IsVirtualNormal G ⊤ :=
  isVirtualNormal_of_normal ⊤

/-- Virtual normality is closed under binary intersection `⊓`. -/
theorem IsVirtualNormal.inf {G : Type*} [Group G] {H K : Subgroup G}
    (hH : IsVirtualNormal G H) (hK : IsVirtualNormal G K) :
    IsVirtualNormal G (H ⊓ K) := by
  have : (Subgroup.normalizer (H : Set G)).FiniteIndex := hH
  have : (Subgroup.normalizer (K : Set G)).FiniteIndex := hK
  exact Subgroup.finiteIndex_of_le Subgroup.inf_normalizer_le_normalizer_inf

/-- Virtual normality is closed under binary join `⊔`. -/
theorem IsVirtualNormal.sup {G : Type*} [Group G] {H K : Subgroup G}
    (hH : IsVirtualNormal G H) (hK : IsVirtualNormal G K) :
    IsVirtualNormal G (H ⊔ K) := by
  have : (Subgroup.normalizer (H : Set G)).FiniteIndex := hH
  have : (Subgroup.normalizer (K : Set G)).FiniteIndex := hK
  exact Subgroup.finiteIndex_of_le (H.inf_normalizer_le_normalizer_sup K)

/-- Virtual normality is invariant under conjugation `MulAut.conj g • H`. -/
theorem IsVirtualNormal.conj_smul {G : Type*} [Group G] (g : G) {H : Subgroup G}
    (hH : IsVirtualNormal G H) : IsVirtualNormal G (MulAut.conj g • H) := by
  have : (Subgroup.normalizer (H : Set G)).FiniteIndex := hH
  rw [isVirtualNormal_iff, normalizer_conj_smul]
  exact Subgroup.FiniteIndex.map_of_surjective _ (MulAut.conj g).surjective

/-- Virtual normality is closed under centralizer: if `H` is virtually normal, then
`Subgroup.centralizer (H : Set G)` is virtually normal. -/
theorem IsVirtualNormal.centralizer {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsVirtualNormal G H) :
    IsVirtualNormal G (Subgroup.centralizer (H : Set G)) := by
  have : (Subgroup.normalizer (H : Set G)).FiniteIndex := hH
  exact Subgroup.finiteIndex_of_le (normalizer_le_normalizer_centralizer H)

/-- In a just infinite group `G`, every finite virtually normal subgroup is trivial. -/
theorem IsJustInfinite.eq_bot_of_finite_of_isVirtualNormal {G : Type*} [Group G]
    [IsJustInfinite G] {H : Subgroup G} (hH : IsVirtualNormal G H) (hH_fin : Finite H) :
    H = ⊥ :=
  have : (Subgroup.normalizer (H : Set G)).FiniteIndex := hH
  IsJustInfinite.eq_bot_of_finite_of_finiteIndex_normalizer hH_fin

/-- In a non-virtually-abelian just infinite group `G`, every commutative virtually normal
subgroup is trivial. -/
theorem IsJustInfinite.eq_bot_of_isMulCommutative_of_isVirtualNormal {G : Type*} [Group G]
    [IsJustInfinite G] (hva : ¬ IsVirtuallyAbelian G) {H : Subgroup G}
    (hH : IsVirtualNormal G H) [IsMulCommutative H] : H = ⊥ :=
  have : (Subgroup.normalizer (H : Set G)).FiniteIndex := hH
  IsJustInfinite.eq_bot_of_isMulCommutative_of_finiteIndex_normalizer hva

/-- The type of **virtual normal subgroups** of `G`, i.e. subgroups whose normalizer has finite
index in `G`. -/
@[expose]
def VirtualNormal (G : Type*) [Group G] : Type _ :=
  { H : Subgroup G // IsVirtualNormal G H }

namespace VirtualNormal

variable {G : Type*} [Group G]

/-- Extensionality for `PaperLib.Group.VirtualNormal G`. -/
@[ext]
theorem ext {H K : VirtualNormal G} (h : H.1 = K.1) : H = K := Subtype.ext h

/-- Normal finite-index core `(Subgroup.normalizer (H.1 : Set G)).normalCore` normalizing `H`. -/
@[expose]
def normCore (H : VirtualNormal G) : Subgroup G :=
  (Subgroup.normalizer (H.1 : Set G)).normalCore

/-- Definitional unfolding of `PaperLib.Group.VirtualNormal.normCore`. -/
theorem normCore_def (H : VirtualNormal G) :
    normCore H = (Subgroup.normalizer (H.1 : Set G)).normalCore := rfl

instance instNormalNormCore (H : VirtualNormal G) : (normCore H).Normal := by
  dsimp only [normCore]; infer_instance

/-- The normal finite-index core `VirtualNormal.normCore H` is normal in `G`. -/
theorem normCore_normal (H : VirtualNormal G) : (normCore H).Normal := inferInstance

instance instFiniteIndexNormCore (H : VirtualNormal G) : (normCore H).FiniteIndex := by
  have : (Subgroup.normalizer (H.1 : Set G)).FiniteIndex := H.2
  dsimp only [normCore]; infer_instance

/-- `normCore H` is contained in the normalizer of `H`. -/
theorem normCore_le_normalizer (H : VirtualNormal G) :
    normCore H ≤ Subgroup.normalizer (H.1 : Set G) :=
  Subgroup.normalCore_le _

/-- Bottom virtual normal subgroup `⊥`. -/
instance instBot : Bot (VirtualNormal G) := ⟨⟨⊥, isVirtualNormal_bot G⟩⟩

/-- Top virtual normal subgroup `⊤`. -/
instance instTop : Top (VirtualNormal G) := ⟨⟨⊤, isVirtualNormal_top G⟩⟩

/-- Meet of virtual normal subgroups. -/
instance instMin : Min (VirtualNormal G) := ⟨fun H K ↦ ⟨H.1 ⊓ K.1, H.2.inf K.2⟩⟩

/-- Join of virtual normal subgroups. -/
instance instMax : Max (VirtualNormal G) := ⟨fun H K ↦ ⟨H.1 ⊔ K.1, H.2.sup K.2⟩⟩

/-- Conjugation action of `G` on `VirtualNormal G`. -/
instance instMulAction : MulAction G (VirtualNormal G) where
  smul g H := ⟨MulAut.conj g • H.1, H.2.conj_smul g⟩
  one_smul H := VirtualNormal.ext <| by change MulAut.conj (1 : G) • H.1 = H.1; simp
  mul_smul g₁ g₂ H := VirtualNormal.ext <| by
    change MulAut.conj (g₁ * g₂) • H.1 = MulAut.conj g₁ • (MulAut.conj g₂ • H.1)
    rw [map_mul, mul_smul]

@[simp]
theorem val_bot : (⊥ : VirtualNormal G).1 = ⊥ := rfl

@[simp]
theorem val_top : (⊤ : VirtualNormal G).1 = ⊤ := rfl

@[simp]
theorem val_inf (H K : VirtualNormal G) : (H ⊓ K).1 = H.1 ⊓ K.1 := rfl

@[simp]
theorem val_sup (H K : VirtualNormal G) : (H ⊔ K).1 = H.1 ⊔ K.1 := rfl

@[simp]
theorem val_smul (g : G) (H : VirtualNormal G) : (g • H).1 = MulAut.conj g • H.1 := rfl

variable (G) in
/-- The commensurability equivalence relation on `PaperLib.Group.VirtualNormal G`. -/
instance commensurableSetoid : Setoid (VirtualNormal G) where
  r H K := H.1.Commensurable K.1
  iseqv :=
    ⟨fun H ↦ Subgroup.Commensurable.refl H.1,
     fun h ↦ h.symm,
     fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =]
theorem equiv_iff {H K : VirtualNormal G} :
    H ≈ K ↔ H.1.Commensurable K.1 := Iff.rfl

private lemma isFiniteRelIndex_sup_right {A A' B : Subgroup G}
    (_hAA' : A ≤ A') [A.IsFiniteRelIndex A']
    (hA'_normB : A' ≤ Subgroup.normalizer (B : Set G)) :
    (A ⊔ B).IsFiniteRelIndex (A' ⊔ B) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
  have : (A.subgroupOf A').FiniteIndex := inferInstance
  have : Finite (A' ⧸ A.subgroupOf A') := Subgroup.finite_quotient_of_finiteIndex
  let f : A' → (A' ⊔ B : Subgroup G) ⧸ (A ⊔ B).subgroupOf (A' ⊔ B) :=
    fun x ↦ QuotientGroup.mk ⟨x.1, Subgroup.mem_sup_left x.2⟩
  let g_bar : A' ⧸ A.subgroupOf A' → (A' ⊔ B : Subgroup G) ⧸ (A ⊔ B).subgroupOf (A' ⊔ B) :=
    Quotient.lift f fun x y hxy ↦ QuotientGroup.eq.mpr <| Subgroup.mem_subgroupOf.mpr <|
      Subgroup.mem_sup_left
        (QuotientGroup.leftRel_apply.mp hxy : x⁻¹ * y ∈ A.subgroupOf A')
  have hg_surj : Function.Surjective g_bar := fun q ↦ by
    obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right A' B hA'_normB] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
    dsimp only [g_bar, Quotient.lift_mk, f]
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    change a⁻¹ * (a * b) ∈ A ⊔ B
    rw [inv_mul_cancel_left]
    exact Subgroup.mem_sup_right hb
  have : Finite ((A' ⊔ B : Subgroup G) ⧸ (A ⊔ B).subgroupOf (A' ⊔ B)) :=
    Finite.of_surjective g_bar hg_surj
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma commensurable_inf_sup_of_normal_finiteIndex (M : Subgroup G) [hM_norm : M.Normal]
    [M.FiniteIndex] (H K : Subgroup G)
    (hMH : M ≤ Subgroup.normalizer (H : Set G)) (hMK : M ≤ Subgroup.normalizer (K : Set G)) :
    ((M ⊓ H) ⊔ (M ⊓ K)).Commensurable (H ⊔ K) := by
  let U : Subgroup G := (M ⊓ H) ⊔ (M ⊓ K)
  let W : Subgroup G := H ⊔ K
  have hU_le_W : U ≤ W := sup_le (inf_le_right.trans le_sup_left)
    (inf_le_right.trans le_sup_right)
  have hcomm_H_M : ∀ h ∈ H, ∀ m ∈ M, h * m * h⁻¹ * m⁻¹ ∈ M ⊓ H := fun h hh m hm ↦ by
    refine ⟨M.mul_mem (hM_norm.conj_mem m hm h) (M.inv_mem hm), ?_⟩
    have hm' : m * h⁻¹ * m⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.mp (hMH hm) h⁻¹).mp (H.inv_mem hh)
    simpa [mul_assoc] using H.mul_mem hh hm'
  have hcomm_K_M : ∀ k ∈ K, ∀ m ∈ M, k * m * k⁻¹ * m⁻¹ ∈ M ⊓ K := fun k hk m hm ↦ by
    refine ⟨M.mul_mem (hM_norm.conj_mem m hm k) (M.inv_mem hm), ?_⟩
    have hm' : m * k⁻¹ * m⁻¹ ∈ K :=
      (Subgroup.mem_normalizer_iff.mp (hMK hm) k⁻¹).mp (K.inv_mem hk)
    simpa [mul_assoc] using K.mul_mem hk hm'
  have hH_norm_U : H ≤ Subgroup.normalizer (U : Set G) := fun h hh ↦ by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    have hsub : ∀ {g : G}, g ∈ H → U.map (MulAut.conj g).toMonoidHom ≤ U := fun {g} hg ↦ by
      rw [Subgroup.map_sup]
      refine sup_le (Subgroup.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
        (Subgroup.map_le_iff_le_comap.mpr fun y hy ↦ ?_)
      · exact Subgroup.mem_sup_left ⟨hM_norm.conj_mem x hx.1 g,
          H.mul_mem (H.mul_mem hg hx.2) (H.inv_mem hg)⟩
      · have hc : g * y * g⁻¹ * y⁻¹ ∈ U := Subgroup.mem_sup_left (hcomm_H_M g hg y hy.1)
        change g * y * g⁻¹ ∈ U
        rw [show g * y * g⁻¹ = (g * y * g⁻¹ * y⁻¹) * y by group]
        exact U.mul_mem hc (Subgroup.mem_sup_right hy)
    exact le_antisymm (hsub hh) fun x hx ↦
      ⟨h⁻¹ * x * h, hsub (H.inv_mem hh) ⟨x, hx, by simp⟩, by simp [MulAut.conj_apply, mul_assoc]⟩
  have hK_norm_U : K ≤ Subgroup.normalizer (U : Set G) := fun k hk ↦ by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    have hsub : ∀ {g : G}, g ∈ K → U.map (MulAut.conj g).toMonoidHom ≤ U := fun {g} hg ↦ by
      rw [Subgroup.map_sup]
      refine sup_le (Subgroup.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
        (Subgroup.map_le_iff_le_comap.mpr fun y hy ↦ ?_)
      · have hc : g * x * g⁻¹ * x⁻¹ ∈ U := Subgroup.mem_sup_right (hcomm_K_M g hg x hx.1)
        change g * x * g⁻¹ ∈ U
        rw [show g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x by group]
        exact U.mul_mem hc (Subgroup.mem_sup_left hx)
      · exact Subgroup.mem_sup_right ⟨hM_norm.conj_mem y hy.1 g,
          K.mul_mem (K.mul_mem hg hy.2) (K.inv_mem hg)⟩
    exact le_antisymm (hsub hk) fun x hx ↦
      ⟨k⁻¹ * x * k, hsub (K.inv_mem hk) ⟨x, hx, by simp⟩, by simp [MulAut.conj_apply, mul_assoc]⟩
  have hU_norm_W : (U.subgroupOf W).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hU_le_W).mpr (sup_le hH_norm_U hK_norm_U)
  let Q := W ⧸ U.subgroupOf W
  let π : W →* Q := QuotientGroup.mk' (U.subgroupOf W)
  let H_W : Subgroup W := H.subgroupOf W
  let K_W : Subgroup W := K.subgroupOf W
  have hHW_K_sup : H_W ⊔ K_W = ⊤ := by
    rw [eq_top_iff, ← Subgroup.map_subtype_le_map_subtype, Subgroup.map_sup,
      Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype, Subgroup.map_top,
      Subgroup.range_subtype, inf_eq_left.mpr le_sup_left, inf_eq_left.mpr le_sup_right]
  let S : Set Q := (H_W.map π : Set Q) ∪ (K_W.map π : Set Q)
  have hH_map_fin : Finite (H_W.map π) := by
    have : Finite (H ⧸ M.subgroupOf H) := Subgroup.finite_quotient_of_finiteIndex
    let fH : H → H_W.map π := fun x ↦
      ⟨π ⟨x.1, Subgroup.mem_sup_left x.2⟩, ⟨x.1, Subgroup.mem_sup_left x.2⟩, x.2, rfl⟩
    let gH : H ⧸ M.subgroupOf H → H_W.map π := Quotient.lift fH fun a b hab ↦ Subtype.ext <| by
      dsimp only [fH]
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      have hrel : a.1⁻¹ * b.1 ∈ M := (QuotientGroup.leftRel_apply.mp hab : a⁻¹ * b ∈ M.subgroupOf H)
      exact Subgroup.mem_sup_left ⟨hrel, H.mul_mem (H.inv_mem a.2) b.2⟩
    exact Finite.of_surjective gH fun ⟨_, ⟨w, _⟩, hwH, rfl⟩ ↦ ⟨QuotientGroup.mk ⟨w, hwH⟩, rfl⟩
  have hK_map_fin : Finite (K_W.map π) := by
    have : Finite (K ⧸ M.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
    let fK : K → K_W.map π := fun x ↦
      ⟨π ⟨x.1, Subgroup.mem_sup_right x.2⟩, ⟨x.1, Subgroup.mem_sup_right x.2⟩, x.2, rfl⟩
    let gK : K ⧸ M.subgroupOf K → K_W.map π := Quotient.lift fK fun a b hab ↦ Subtype.ext <| by
      dsimp only [fK]
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      have hrel : a.1⁻¹ * b.1 ∈ M := (QuotientGroup.leftRel_apply.mp hab : a⁻¹ * b ∈ M.subgroupOf K)
      exact Subgroup.mem_sup_right ⟨hrel, K.mul_mem (K.inv_mem a.2) b.2⟩
    exact Finite.of_surjective gK fun ⟨_, ⟨w, _⟩, hwK, rfl⟩ ↦ ⟨QuotientGroup.mk ⟨w, hwK⟩, rfl⟩
  have hS_fin : S.Finite := (Set.toFinite _).union (Set.toFinite _)
  have hS_gen : Subgroup.closure S = ⊤ := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, ← Subgroup.map_sup,
      hHW_K_sup]
    exact Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective _)
  have hS_tor : ∀ q ∈ S, IsOfFinOrder q := by
    rintro q (hq | hq)
    · exact (H_W.map π).subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨q, hq⟩ : H_W.map π))
    · exact (K_W.map π).subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨q, hq⟩ : K_W.map π))
  have hMW_map_fi : ((M.subgroupOf W).map π).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective (M.subgroupOf W) (QuotientGroup.mk'_surjective _)
  have hMW_le_Z : (M.subgroupOf W).map π ≤ Subgroup.center Q := by
    rintro _ ⟨⟨m, hmW⟩, hmM, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun q ↦ ?_
    have hq_mem : q ∈ Subgroup.centralizer {π ⟨m, hmW⟩} :=
      (Subgroup.closure_le _).mpr (fun s hs ↦ by
        change s ∈ Subgroup.centralizer {π ⟨m, hmW⟩}
        rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
        rcases hs with ⟨⟨h, hhW⟩, hhH, rfl⟩ | ⟨⟨k, hkW⟩, hkK, rfl⟩
        · rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq]
          change (⟨h, hhW⟩ * ⟨m, hmW⟩)⁻¹ * (⟨m, hmW⟩ * ⟨h, hhW⟩) ∈ U.subgroupOf W
          rw [Subgroup.mem_subgroupOf]
          change (h * m)⁻¹ * (m * h) ∈ U
          have hc : h⁻¹ * m⁻¹ * h * m ∈ U :=
            Subgroup.mem_sup_left (by simpa using hcomm_H_M h⁻¹ (H.inv_mem hhH) m⁻¹ (M.inv_mem hmM))
          have hc_inv : (h⁻¹ * m⁻¹ * h * m)⁻¹ ∈ U := U.inv_mem hc
          convert hc_inv using 1; group
        · rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq]
          change (⟨k, hkW⟩ * ⟨m, hmW⟩)⁻¹ * (⟨m, hmW⟩ * ⟨k, hkW⟩) ∈ U.subgroupOf W
          rw [Subgroup.mem_subgroupOf]
          change (k * m)⁻¹ * (m * k) ∈ U
          have hc : k⁻¹ * m⁻¹ * k * m ∈ U :=
            Subgroup.mem_sup_right
              (by simpa using hcomm_K_M k⁻¹ (K.inv_mem hkK) m⁻¹ (M.inv_mem hmM))
          have hc_inv : (k⁻¹ * m⁻¹ * k * m)⁻¹ ∈ U := U.inv_mem hc
          convert hc_inv using 1; group) (hS_gen ▸ Subgroup.mem_top q)
    exact Subgroup.mem_centralizer_singleton_iff.mp hq_mem
  have : (Subgroup.center Q).FiniteIndex := Subgroup.finiteIndex_of_le hMW_le_Z
  have : Finite Q := finite_of_fg_torsion_and_finiteIndex_center hS_fin hS_gen hS_tor
  have hU_fi : (U.subgroupOf W).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨⟨hU_fi.index_ne_zero⟩,
    ⟨by rw [Subgroup.relIndex_eq_one.mpr hU_le_W]; exact one_ne_zero⟩⟩

/-- Commensurability of virtual normal subgroups is preserved under binary meet `⊓`. -/
theorem commensurable_inf {H₁ H₂ K₁ K₂ : VirtualNormal G} (hH : H₁ ≈ H₂) (hK : K₁ ≈ K₂) :
    (H₁ ⊓ K₁ : VirtualNormal G) ≈ (H₂ ⊓ K₂ : VirtualNormal G) := by
  change (H₁.1 ⊓ K₁.1).Commensurable (H₂.1 ⊓ K₂.1)
  have h1 : (H₁.1 ⊓ K₁.1).Commensurable (H₂.1 ⊓ K₁.1) := by
    have := hH.1; have := hH.2
    exact ⟨(Subgroup.isFiniteRelIndex_of_le_right H₁.1 inf_le_left).inf
        (Subgroup.isFiniteRelIndex_of_le_right K₁.1 inf_le_right),
      (Subgroup.isFiniteRelIndex_of_le_right H₂.1 inf_le_left).inf
        (Subgroup.isFiniteRelIndex_of_le_right K₁.1 inf_le_right)⟩
  have h2 : (H₂.1 ⊓ K₁.1).Commensurable (H₂.1 ⊓ K₂.1) := by
    have := hK.1; have := hK.2
    exact ⟨(Subgroup.isFiniteRelIndex_of_le_right H₂.1 inf_le_left).inf
        (Subgroup.isFiniteRelIndex_of_le_right K₁.1 inf_le_right),
      (Subgroup.isFiniteRelIndex_of_le_right H₂.1 inf_le_left).inf
        (Subgroup.isFiniteRelIndex_of_le_right K₂.1 inf_le_right)⟩
  exact h1.trans h2

/-- Commensurability of virtual normal subgroups is preserved under binary join `⊔`. -/
theorem commensurable_sup {H₁ H₂ K₁ K₂ : VirtualNormal G} (hH : H₁ ≈ H₂) (hK : K₁ ≈ K₂) :
    (H₁ ⊔ K₁ : VirtualNormal G) ≈ (H₂ ⊔ K₂ : VirtualNormal G) := by
  let N : Subgroup G := (normCore H₁ ⊓ normCore H₂) ⊓ (normCore K₁ ⊓ normCore K₂)
  have hN_H₁ : N ≤ Subgroup.normalizer (H₁.1 : Set G) :=
    (inf_le_left.trans inf_le_left).trans H₁.normCore_le_normalizer
  have hN_H₂ : N ≤ Subgroup.normalizer (H₂.1 : Set G) :=
    (inf_le_left.trans inf_le_right).trans H₂.normCore_le_normalizer
  have hN_K₁ : N ≤ Subgroup.normalizer (K₁.1 : Set G) :=
    (inf_le_right.trans inf_le_left).trans K₁.normCore_le_normalizer
  have hN_K₂ : N ≤ Subgroup.normalizer (K₂.1 : Set G) :=
    (inf_le_right.trans inf_le_right).trans K₂.normCore_le_normalizer
  let A : Subgroup G := N ⊓ (H₁.1 ⊓ H₂.1)
  let B : Subgroup G := N ⊓ (K₁.1 ⊓ K₂.1)
  have hA_NH₁ : A.IsFiniteRelIndex (N ⊓ H₁.1) := by
    have := hH.2
    have hrel : H₂.1.IsFiniteRelIndex (N ⊓ H₁.1) :=
      Subgroup.isFiniteRelIndex_of_le_right H₂.1 inf_le_right
    have heq : A = (N ⊓ H₁.1) ⊓ H₂.1 := (inf_assoc N H₁.1 H₂.1).symm
    rw [heq]
    exact (inferInstance : (N ⊓ H₁.1).IsFiniteRelIndex (N ⊓ H₁.1)).inf hrel
  have hA_NH₂ : A.IsFiniteRelIndex (N ⊓ H₂.1) := by
    have := hH.1
    have hrel : H₁.1.IsFiniteRelIndex (N ⊓ H₂.1) :=
      Subgroup.isFiniteRelIndex_of_le_right H₁.1 inf_le_right
    have heq : A = (N ⊓ H₂.1) ⊓ H₁.1 := by
      change N ⊓ (H₁.1 ⊓ H₂.1) = (N ⊓ H₂.1) ⊓ H₁.1
      rw [← inf_assoc, inf_right_comm]
    rw [heq]
    exact (inferInstance : (N ⊓ H₂.1).IsFiniteRelIndex (N ⊓ H₂.1)).inf hrel
  have hB_NK₁ : B.IsFiniteRelIndex (N ⊓ K₁.1) := by
    have := hK.2
    have hrel : K₂.1.IsFiniteRelIndex (N ⊓ K₁.1) :=
      Subgroup.isFiniteRelIndex_of_le_right K₂.1 inf_le_right
    have heq : B = (N ⊓ K₁.1) ⊓ K₂.1 := (inf_assoc N K₁.1 K₂.1).symm
    rw [heq]
    exact (inferInstance : (N ⊓ K₁.1).IsFiniteRelIndex (N ⊓ K₁.1)).inf hrel
  have hB_NK₂ : B.IsFiniteRelIndex (N ⊓ K₂.1) := by
    have := hK.1
    have hrel : K₁.1.IsFiniteRelIndex (N ⊓ K₂.1) :=
      Subgroup.isFiniteRelIndex_of_le_right K₁.1 inf_le_right
    have heq : B = (N ⊓ K₂.1) ⊓ K₁.1 := by
      change N ⊓ (K₁.1 ⊓ K₂.1) = (N ⊓ K₂.1) ⊓ K₁.1
      rw [← inf_assoc, inf_right_comm]
    rw [heq]
    exact (inferInstance : (N ⊓ K₂.1).IsFiniteRelIndex (N ⊓ K₂.1)).inf hrel
  have hN_norm_B : N ≤ Subgroup.normalizer (B : Set G) :=
    (le_inf Subgroup.le_normalizer ((le_inf hN_K₁ hN_K₂).trans
      Subgroup.inf_normalizer_le_normalizer_inf)).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hN_norm_NH₁ : N ≤ Subgroup.normalizer ((N ⊓ H₁.1 : Subgroup G) : Set G) :=
    (le_inf Subgroup.le_normalizer hN_H₁).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hN_norm_NH₂ : N ≤ Subgroup.normalizer ((N ⊓ H₂.1 : Subgroup G) : Set G) :=
    (le_inf Subgroup.le_normalizer hN_H₂).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hAB_le_1 : A ⊔ B ≤ (N ⊓ H₁.1) ⊔ (N ⊓ K₁.1) :=
    sup_le_sup (inf_le_inf_left N inf_le_left) (inf_le_inf_left N inf_le_left)
  have hAB_le_2 : A ⊔ B ≤ (N ⊓ H₂.1) ⊔ (N ⊓ K₂.1) :=
    sup_le_sup (inf_le_inf_left N inf_le_right) (inf_le_inf_left N inf_le_right)
  have hAB_fi1 : (A ⊔ B).IsFiniteRelIndex ((N ⊓ H₁.1) ⊔ (N ⊓ K₁.1)) := by
    have h1 := isFiniteRelIndex_sup_right (B := B)
      (inf_le_inf_left N (inf_le_left : H₁.1 ⊓ H₂.1 ≤ H₁.1)) (inf_le_left.trans hN_norm_B)
    have h2 : ((N ⊓ H₁.1) ⊔ B).IsFiniteRelIndex ((N ⊓ H₁.1) ⊔ (N ⊓ K₁.1)) := by
      rw [sup_comm (N ⊓ H₁.1) B, sup_comm (N ⊓ H₁.1) (N ⊓ K₁.1)]
      exact isFiniteRelIndex_sup_right (B := N ⊓ H₁.1)
        (inf_le_inf_left N (inf_le_left : K₁.1 ⊓ K₂.1 ≤ K₁.1)) (inf_le_left.trans hN_norm_NH₁)
    exact h1.trans h2
  have hAB_fi2 : (A ⊔ B).IsFiniteRelIndex ((N ⊓ H₂.1) ⊔ (N ⊓ K₂.1)) := by
    have h1 := isFiniteRelIndex_sup_right (B := B)
      (inf_le_inf_left N (inf_le_right : H₁.1 ⊓ H₂.1 ≤ H₂.1)) (inf_le_left.trans hN_norm_B)
    have h2 : ((N ⊓ H₂.1) ⊔ B).IsFiniteRelIndex ((N ⊓ H₂.1) ⊔ (N ⊓ K₂.1)) := by
      rw [sup_comm (N ⊓ H₂.1) B, sup_comm (N ⊓ H₂.1) (N ⊓ K₂.1)]
      exact isFiniteRelIndex_sup_right (B := N ⊓ H₂.1)
        (inf_le_inf_left N (inf_le_right : K₁.1 ⊓ K₂.1 ≤ K₂.1)) (inf_le_left.trans hN_norm_NH₂)
    exact h1.trans h2
  have hc1 : (A ⊔ B).Commensurable ((N ⊓ H₁.1) ⊔ (N ⊓ K₁.1)) :=
    ⟨hAB_fi1, ⟨by rw [Subgroup.relIndex_eq_one.mpr hAB_le_1]; exact one_ne_zero⟩⟩
  have hc2 : (A ⊔ B).Commensurable ((N ⊓ H₂.1) ⊔ (N ⊓ K₂.1)) :=
    ⟨hAB_fi2, ⟨by rw [Subgroup.relIndex_eq_one.mpr hAB_le_2]; exact one_ne_zero⟩⟩
  exact (commensurable_inf_sup_of_normal_finiteIndex N H₁.1 K₁.1 hN_H₁ hN_K₁).symm.trans
    (hc1.symm.trans (hc2.trans
      (commensurable_inf_sup_of_normal_finiteIndex N H₂.1 K₂.1 hN_H₂ hN_K₂)))

/-- Commensurability of virtual normal subgroups is preserved under conjugation. -/
theorem commensurable_smul (g : G) {H K : VirtualNormal G} (h : H ≈ K) :
    (g • H : VirtualNormal G) ≈ (g • K : VirtualNormal G) :=
  h.smul (MulAut.conj g)

end VirtualNormal

end VirtualNormal

/-! ### 2. Wilson's Structure Lattice `StructureLattice G` -/

section StructureLattice

/-- Wilson's **structure lattice** `PaperLib.Group.StructureLattice G` of a group `G`, defined as
the quotient of `PaperLib.Group.VirtualNormal G` modulo subgroup commensurability. -/
@[expose]
def StructureLattice (G : Type*) [Group G] : Type _ :=
  Quotient (VirtualNormal.commensurableSetoid G)

namespace StructureLattice

variable {G : Type*} [Group G]

/-- Quotient projection sending a virtual normal subgroup `H` to its commensurability class in
`StructureLattice G`. -/
@[expose]
def mk (H : Subgroup G) (hH : IsVirtualNormal G H) : StructureLattice G :=
  Quotient.mk (VirtualNormal.commensurableSetoid G) ⟨H, hH⟩

/-- Definitional unfolding of `StructureLattice.mk`. -/
theorem mk_def (H : Subgroup G) (hH : IsVirtualNormal G H) :
    mk H hH = Quotient.mk (VirtualNormal.commensurableSetoid G) ⟨H, hH⟩ := rfl

/-- Two virtual normal subgroups define the same element of `StructureLattice G` iff they are
commensurable. -/
@[simp, grind =]
theorem mk_eq_mk_iff {H K : Subgroup G} {hH : IsVirtualNormal G H} {hK : IsVirtualNormal G K} :
    mk H hH = mk K hK ↔ H.Commensurable K :=
  Quotient.eq

/-- Surjectivity of `VirtualNormal G → StructureLattice G`. -/
theorem exists_rep (a : StructureLattice G) :
    ∃ (H : Subgroup G) (hH : IsVirtualNormal G H), mk H hH = a := by
  obtain ⟨⟨H, hH⟩, rfl⟩ := Quotient.exists_rep a
  exact ⟨H, hH, rfl⟩

instance instTop : Top (StructureLattice G) := ⟨mk ⊤ (isVirtualNormal_top G)⟩

instance instBot : Bot (StructureLattice G) := ⟨mk ⊥ (isVirtualNormal_bot G)⟩

/-- `⊤` in `StructureLattice G` is the class of `⊤ : Subgroup G`. -/
theorem top_def : (⊤ : StructureLattice G) = mk ⊤ (isVirtualNormal_top G) := rfl

/-- `⊥` in `StructureLattice G` is the class of `⊥ : Subgroup G`. -/
theorem bot_def : (⊥ : StructureLattice G) = mk ⊥ (isVirtualNormal_bot G) := rfl

/-- Unconditional `Lattice` structure on `StructureLattice G`. -/
instance instLattice : Lattice (StructureLattice G) :=
  let infOp : StructureLattice G → StructureLattice G → StructureLattice G :=
    Quotient.lift₂ (fun H K : VirtualNormal G ↦ Quotient.mk _ (H ⊓ K))
      fun _ _ _ _ hH hK ↦ Quotient.sound (VirtualNormal.commensurable_inf hH hK)
  let supOp : StructureLattice G → StructureLattice G → StructureLattice G :=
    Quotient.lift₂ (fun H K : VirtualNormal G ↦ Quotient.mk _ (H ⊔ K))
      fun _ _ _ _ hH hK ↦ Quotient.sound (VirtualNormal.commensurable_sup hH hK)
  let _ : Min (StructureLattice G) := ⟨infOp⟩
  let _ : Max (StructureLattice G) := ⟨supOp⟩
  have hmk_inf : ∀ (H K : Subgroup G) (hH : IsVirtualNormal G H) (hK : IsVirtualNormal G K),
      infOp (mk H hH) (mk K hK) = mk (H ⊓ K) (hH.inf hK) := fun _ _ _ _ ↦ rfl
  have hmk_sup : ∀ (H K : Subgroup G) (hH : IsVirtualNormal G H) (hK : IsVirtualNormal G K),
      supOp (mk H hH) (mk K hK) = mk (H ⊔ K) (hH.sup hK) := fun _ _ _ _ ↦ rfl
  let inf_comm' : ∀ a b : StructureLattice G, infOp a b = infOp b a := fun a b ↦ by
    obtain ⟨H, hH, rfl⟩ := exists_rep a; obtain ⟨K, hK, rfl⟩ := exists_rep b
    simp only [hmk_inf, mk_eq_mk_iff]; rw [inf_comm]
  let inf_assoc' : ∀ a b c : StructureLattice G, infOp (infOp a b) c = infOp a (infOp b c) :=
    fun a b c ↦ by
      obtain ⟨H, hH, rfl⟩ := exists_rep a; obtain ⟨K, hK, rfl⟩ := exists_rep b
      obtain ⟨L, hL, rfl⟩ := exists_rep c
      simp only [hmk_inf, mk_eq_mk_iff]; rw [inf_assoc]
  let sup_comm' : ∀ a b : StructureLattice G, supOp a b = supOp b a := fun a b ↦ by
    obtain ⟨H, hH, rfl⟩ := exists_rep a; obtain ⟨K, hK, rfl⟩ := exists_rep b
    simp only [hmk_sup, mk_eq_mk_iff]; rw [sup_comm]
  let sup_assoc' : ∀ a b c : StructureLattice G, supOp (supOp a b) c = supOp a (supOp b c) :=
    fun a b c ↦ by
      obtain ⟨H, hH, rfl⟩ := exists_rep a; obtain ⟨K, hK, rfl⟩ := exists_rep b
      obtain ⟨L, hL, rfl⟩ := exists_rep c
      simp only [hmk_sup, mk_eq_mk_iff]; rw [sup_assoc]
  let sup_inf_self' : ∀ a b : StructureLattice G, supOp a (infOp a b) = a := fun a b ↦ by
    obtain ⟨H, hH, rfl⟩ := exists_rep a; obtain ⟨K, hK, rfl⟩ := exists_rep b
    simp only [hmk_inf, hmk_sup, mk_eq_mk_iff]; rw [sup_inf_self]
  let inf_sup_self' : ∀ a b : StructureLattice G, infOp a (supOp a b) = a := fun a b ↦ by
    obtain ⟨H, hH, rfl⟩ := exists_rep a; obtain ⟨K, hK, rfl⟩ := exists_rep b
    simp only [hmk_inf, hmk_sup, mk_eq_mk_iff]; rw [inf_sup_self]
  @Lattice.mk' (StructureLattice G) ⟨supOp⟩ ⟨infOp⟩
    sup_comm' sup_assoc' inf_comm' inf_assoc' sup_inf_self' inf_sup_self'

@[simp, grind =]
theorem mk_inf_mk (H K : Subgroup G) (hH : IsVirtualNormal G H) (hK : IsVirtualNormal G K) :
    mk H hH ⊓ mk K hK = mk (H ⊓ K) (hH.inf hK) := rfl

@[simp, grind =]
theorem mk_sup_mk (H K : Subgroup G) (hH : IsVirtualNormal G H) (hK : IsVirtualNormal G K) :
    mk H hH ⊔ mk K hK = mk (H ⊔ K) (hH.sup hK) := rfl

@[simp, grind =]
theorem mk_eq_bot_iff {H : Subgroup G} {hH : IsVirtualNormal G H} :
    mk H hH = ⊥ ↔ Finite H := by
  rw [bot_def, mk_eq_mk_iff, Subgroup.Commensurable.bot_right_iff]

/-- In a just infinite group `G`, `mk H hH = ⊥` in `StructureLattice G` holds if and only if
`H = ⊥`. -/
theorem mk_eq_bot_iff_eq_bot [IsJustInfinite G] {H : Subgroup G} {hH : IsVirtualNormal G H} :
    mk H hH = ⊥ ↔ H = ⊥ :=
  ⟨fun h ↦ IsJustInfinite.eq_bot_of_finite_of_isVirtualNormal hH (mk_eq_bot_iff.mp h),
    fun h ↦ mk_eq_bot_iff.mpr (by subst h; infer_instance)⟩

@[simp, grind =]
theorem mk_eq_top_iff {H : Subgroup G} {hH : IsVirtualNormal G H} :
    mk H hH = ⊤ ↔ H.FiniteIndex := by
  rw [top_def, mk_eq_mk_iff, Subgroup.Commensurable.top_right_iff]

/-- Characterization of `≤` in `StructureLattice G`: `mk H hH ≤ mk K hK` iff `K` has finite
relative index in `H` (`K.IsFiniteRelIndex H`). -/
@[simp, grind =]
theorem mk_le_mk_iff {H K : Subgroup G} {hH : IsVirtualNormal G H} {hK : IsVirtualNormal G K} :
    mk H hH ≤ mk K hK ↔ K.IsFiniteRelIndex H := by
  rw [← inf_eq_left, mk_inf_mk, mk_eq_mk_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have h1 := h.1
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero] at h1 ⊢
    have heq : (H ⊓ K).relIndex H = K.relIndex H := by
      simp [Subgroup.relIndex, Subgroup.inf_subgroupOf_left]
    rwa [← heq]
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero] at h ⊢
    have heq : (H ⊓ K).relIndex H = K.relIndex H := by
      simp [Subgroup.relIndex, Subgroup.inf_subgroupOf_left]
    rwa [heq]
  · exact ⟨by rw [Subgroup.relIndex_eq_one.mpr inf_le_left]; exact one_ne_zero⟩

/-- Unconditional `BoundedOrder` structure on `StructureLattice G`. -/
instance instBoundedOrder : BoundedOrder (StructureLattice G) where
  le_top a := by
    obtain ⟨H, hH, rfl⟩ := exists_rep a
    rw [top_def, mk_le_mk_iff]
    exact Subgroup.isFiniteRelIndex_of_finiteIndex
  bot_le a := by
    obtain ⟨H, hH, rfl⟩ := exists_rep a
    rw [bot_def, mk_le_mk_iff]
    exact ⟨by rw [Subgroup.relIndex_eq_one.mpr bot_le]; exact one_ne_zero⟩

/-- **Modularity of `StructureLattice G`**: for any group `G`, if `a ≤ c` in
`StructureLattice G`, then `(a ⊔ b) ⊓ c = a ⊔ (b ⊓ c)`. -/
theorem sup_inf_assoc_of_le {a : StructureLattice G} (b : StructureLattice G)
    {c : StructureLattice G} (hac : a ≤ c) :
    (a ⊔ b) ⊓ c = a ⊔ (b ⊓ c) := by
  obtain ⟨A, hA, rfl⟩ := exists_rep a
  obtain ⟨B, hB, rfl⟩ := exists_rep b
  obtain ⟨C, hC, rfl⟩ := exists_rep c
  have hac_eq : mk (A ⊓ C) (hA.inf hC) = mk A hA := by
    rw [← mk_inf_mk, inf_eq_left]; exact hac
  let VA : VirtualNormal G := ⟨A, hA⟩
  let VB : VirtualNormal G := ⟨B, hB⟩
  let VC : VirtualNormal G := ⟨C, hC⟩
  have : VA.normCore.FiniteIndex := VirtualNormal.instFiniteIndexNormCore VA
  have : VB.normCore.FiniteIndex := VirtualNormal.instFiniteIndexNormCore VB
  have : VC.normCore.FiniteIndex := VirtualNormal.instFiniteIndexNormCore VC
  let N : Subgroup G := VA.normCore ⊓ VB.normCore ⊓ VC.normCore
  have hN_fi : N.FiniteIndex := inferInstance
  have hN_vn : IsVirtualNormal G N := isVirtualNormal_of_finiteIndex N
  have hN_top : mk N hN_vn = ⊤ := mk_eq_top_iff.mpr hN_fi
  let A' : Subgroup G := N ⊓ (A ⊓ C)
  let B' : Subgroup G := N ⊓ B
  let C' : Subgroup G := N ⊓ C
  have hA' : mk A' (hN_vn.inf (hA.inf hC)) = mk A hA := by
    rw [← mk_inf_mk N (A ⊓ C) hN_vn (hA.inf hC), hN_top, top_inf_eq, hac_eq]
  have hB' : mk B' (hN_vn.inf hB) = mk B hB := by
    rw [← mk_inf_mk N B hN_vn hB, hN_top, top_inf_eq]
  have hC' : mk C' (hN_vn.inf hC) = mk C hC := by
    rw [← mk_inf_mk N C hN_vn hC, hN_top, top_inf_eq]
  rw [← hA', ← hB', ← hC', mk_sup_mk, mk_inf_mk, mk_inf_mk, mk_sup_mk, mk_eq_mk_iff]
  have hA'_le_C' : A' ≤ C' := inf_le_inf_left N inf_le_right
  have hN_norm_B' : N ≤ Subgroup.normalizer (B' : Set G) :=
    (le_inf Subgroup.le_normalizer
      ((inf_le_left.trans inf_le_right).trans
        (VirtualNormal.normCore_le_normalizer ⟨B, hB⟩))).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hC'_norm_B' : C' ≤ Subgroup.normalizer (B' : Set G) := inf_le_left.trans hN_norm_B'
  rw [sup_inf_assoc_of_le_of_le_normalizer hA'_le_C' hC'_norm_B']

private lemma centralizer_inf_normal_eq (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G)
    (H : Subgroup G) (N : Subgroup G) [hN_norm : N.Normal] [N.FiniteIndex]
    (hNH : N ≤ Subgroup.normalizer (H : Set G)) :
    N ⊓ Subgroup.centralizer ((N ⊓ H : Subgroup G) : Set G) =
      N ⊓ Subgroup.centralizer (H : Set G) := by
  let K : Subgroup G := N ⊓ H
  let C_K : Subgroup G := N ⊓ Subgroup.centralizer (K : Set G)
  refine le_antisymm ?_ (inf_le_inf_left N (Subgroup.centralizer_le inf_le_right))
  have hK_norm_N : (K.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr <|
      (le_inf Subgroup.le_normalizer hNH).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hK_inf_CK : K ⊓ C_K = ⊥ :=
    @IsJustInfinite.inf_centralizer_in_normal_eq_bot _ _ hG hva _ _ hN_norm _ inf_le_left hK_norm_N
  have hH_CK_bot : H ⊓ C_K = ⊥ := by
    have heq : H ⊓ C_K = K ⊓ C_K := Subgroup.ext fun x ↦ by
      simp only [Subgroup.mem_inf, K, C_K]
      tauto
    exact heq.trans hK_inf_CK
  have hH_norm_K : H ≤ Subgroup.normalizer (K : Set G) :=
    (le_inf Subgroup.le_normalizer_of_normal Subgroup.le_normalizer).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hH_norm_CK : H ≤ Subgroup.normalizer (C_K : Set G) :=
    (le_inf Subgroup.le_normalizer_of_normal
      (hH_norm_K.trans (normalizer_le_normalizer_centralizer K))).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hCK_norm_H : C_K ≤ Subgroup.normalizer (H : Set G) := inf_le_left.trans hNH
  refine le_inf inf_le_left fun c hc ↦ Subgroup.mem_centralizer_iff.mpr fun h hh ↦ ?_
  have hcH : h * c * h⁻¹ * c⁻¹ ∈ H := by
    have hconj : c * h⁻¹ * c⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.mp (hCK_norm_H hc) h⁻¹).mp (H.inv_mem hh)
    rw [show h * c * h⁻¹ * c⁻¹ = h * (c * h⁻¹ * c⁻¹) by group]
    exact H.mul_mem hh hconj
  have hcCK : h * c * h⁻¹ * c⁻¹ ∈ C_K :=
    C_K.mul_mem ((Subgroup.mem_normalizer_iff.mp (hH_norm_CK hh) c).mp hc) (C_K.inv_mem hc)
  have hmem : h * c * h⁻¹ * c⁻¹ ∈ H ⊓ C_K := ⟨hcH, hcCK⟩
  rwa [hH_CK_bot, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hmem

/-- Virtual normal centralizer representative used to define `centralizerCompl`. -/
@[expose]
def complVirtualNormal (H : VirtualNormal G) : VirtualNormal G :=
  ⟨Subgroup.centralizer (H.1 : Set G), H.2.centralizer⟩

/-- Commensurability of centralizer representatives of commensurable virtual normal subgroups. -/
theorem complVirtualNormal_commensurable (hG : IsJustInfinite G)
    (hva : ¬ IsVirtuallyAbelian G) {H₁ H₂ : VirtualNormal G} (h : H₁ ≈ H₂) :
    complVirtualNormal H₁ ≈ complVirtualNormal H₂ := by
  let N : Subgroup G := VirtualNormal.normCore H₁ ⊓ VirtualNormal.normCore H₂
  have hN_norm : N.Normal := inferInstance
  have hN_fi : N.FiniteIndex := inferInstance
  have hN_vn : IsVirtualNormal G N := isVirtualNormal_of_finiteIndex N
  have hN_H₁ : N ≤ Subgroup.normalizer (H₁.1 : Set G) :=
    inf_le_left.trans H₁.normCore_le_normalizer
  have hN_H₂ : N ≤ Subgroup.normalizer (H₂.1 : Set G) :=
    inf_le_right.trans H₂.normCore_le_normalizer
  let K : Subgroup G := N ⊓ (H₁.1 ⊓ H₂.1)
  have hN_rel_H₁ : N.IsFiniteRelIndex H₁.1 := Subgroup.isFiniteRelIndex_of_finiteIndex
  have hN_rel_H₂ : N.IsFiniteRelIndex H₂.1 := Subgroup.isFiniteRelIndex_of_finiteIndex
  have hK_rel_NH₁ : K.IsFiniteRelIndex (N ⊓ H₁.1) := by
    have := h.2
    have : K.IsFiniteRelIndex H₁.1 :=
      hN_rel_H₁.inf ((inferInstance : H₁.1.IsFiniteRelIndex H₁.1).inf this)
    exact Subgroup.isFiniteRelIndex_of_le_right K inf_le_right
  have hK_rel_NH₂ : K.IsFiniteRelIndex (N ⊓ H₂.1) := by
    have := h.1
    have : K.IsFiniteRelIndex H₂.1 :=
      hN_rel_H₂.inf (this.inf (inferInstance : H₂.1.IsFiniteRelIndex H₂.1))
    exact Subgroup.isFiniteRelIndex_of_le_right K inf_le_right
  have hNH₁_norm : ((N ⊓ H₁.1).subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr <|
      (le_inf Subgroup.le_normalizer hN_H₁).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hNH₂_norm : ((N ⊓ H₂.1).subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr <|
      (le_inf Subgroup.le_normalizer hN_H₂).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hK_norm_N : (K.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr <|
      (le_inf Subgroup.le_normalizer
        ((le_inf hN_H₁ hN_H₂).trans Subgroup.inf_normalizer_le_normalizer_inf)).trans
        Subgroup.inf_normalizer_le_normalizer_inf
  have heq1 : N ⊓ Subgroup.centralizer (K : Set G) =
      N ⊓ Subgroup.centralizer ((N ⊓ H₁.1 : Subgroup G) : Set G) :=
    @IsJustInfinite.eq_inf_centralizer_of_isFiniteRelIndex _ _ hG hva _ _ _ hN_norm _
      (inf_le_inf_left N inf_le_left) inf_le_left hK_norm_N hNH₁_norm _
  have heq2 : N ⊓ Subgroup.centralizer (K : Set G) =
      N ⊓ Subgroup.centralizer ((N ⊓ H₂.1 : Subgroup G) : Set G) :=
    @IsJustInfinite.eq_inf_centralizer_of_isFiniteRelIndex _ _ hG hva _ _ _ hN_norm _
      (inf_le_inf_left N inf_le_right) inf_le_left hK_norm_N hNH₂_norm _
  have heq_N : N ⊓ Subgroup.centralizer (H₁.1 : Set G) =
      N ⊓ Subgroup.centralizer (H₂.1 : Set G) := by
    rw [← centralizer_inf_normal_eq hG hva H₁.1 N hN_H₁, ← heq1, heq2,
      centralizer_inf_normal_eq hG hva H₂.1 N hN_H₂]
  have hN_top : mk N hN_vn = ⊤ := mk_eq_top_iff.mpr hN_fi
  change (Subgroup.centralizer (H₁.1 : Set G)).Commensurable (Subgroup.centralizer (H₂.1 : Set G))
  rw [← mk_eq_mk_iff (hH := H₁.2.centralizer) (hK := H₂.2.centralizer)]
  calc
    mk (Subgroup.centralizer (H₁.1 : Set G)) H₁.2.centralizer
      = mk N hN_vn ⊓ mk (Subgroup.centralizer (H₁.1 : Set G)) H₁.2.centralizer := by
          rw [hN_top, top_inf_eq]
    _ = mk (N ⊓ Subgroup.centralizer (H₁.1 : Set G)) (hN_vn.inf H₁.2.centralizer) := rfl
    _ = mk (N ⊓ Subgroup.centralizer (H₂.1 : Set G)) (hN_vn.inf H₂.2.centralizer) := by
          rw [mk_eq_mk_iff, heq_N]
    _ = mk N hN_vn ⊓ mk (Subgroup.centralizer (H₂.1 : Set G)) H₂.2.centralizer := rfl
    _ = mk (Subgroup.centralizer (H₂.1 : Set G)) H₂.2.centralizer := by
          rw [hN_top, top_inf_eq]

/-- Centralizer complementation on `StructureLattice G` for a non-virtually-abelian just infinite
group `G`, sending `mk H hH` to `mk (Subgroup.centralizer H) hH.centralizer`. -/
@[expose]
def centralizerCompl (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G) :
    StructureLattice G → StructureLattice G :=
  Quotient.lift (fun H ↦ Quotient.mk _ (complVirtualNormal H))
    fun _ _ h ↦ Quotient.sound (complVirtualNormal_commensurable hG hva h)

@[simp, grind =]
theorem centralizerCompl_mk (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G)
    (H : Subgroup G) (hH : IsVirtualNormal G H) :
    centralizerCompl hG hva (mk H hH) =
      mk (Subgroup.centralizer (H : Set G)) hH.centralizer := rfl

/-- Identification of `centralizerCompl` with `N ⊓ Subgroup.centralizer H` for any normal
finite-index subgroup `N` of `G`. -/
theorem centralizerCompl_mk_eq_inf_normal (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G)
    (H : Subgroup G) (hH : IsVirtualNormal G H) (N : Subgroup G) [N.Normal]
    [hN_fi : N.FiniteIndex] :
    centralizerCompl hG hva (mk H hH) =
      mk (N ⊓ Subgroup.centralizer (H : Set G))
        ((isVirtualNormal_of_normal N).inf hH.centralizer) := by
  rw [centralizerCompl_mk, ← mk_inf_mk N _ (isVirtualNormal_of_normal N) hH.centralizer,
    mk_eq_top_iff.mpr hN_fi, top_inf_eq]

/-- For every `a : StructureLattice G`, `a ⊔ centralizerCompl hG hva a = ⊤`. -/
theorem sup_centralizerCompl_eq_top (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G)
    (a : StructureLattice G) :
    a ⊔ centralizerCompl hG hva a = ⊤ := by
  obtain ⟨H, hH, rfl⟩ := exists_rep a
  let VH : VirtualNormal G := ⟨H, hH⟩
  let N : Subgroup G := VH.normCore
  have hN_norm : N.Normal := VirtualNormal.instNormalNormCore VH
  have hN_fi : N.FiniteIndex := VirtualNormal.instFiniteIndexNormCore VH
  let hN_vn : IsVirtualNormal G N := isVirtualNormal_of_normal N
  have hN_top : mk N hN_vn = ⊤ := mk_eq_top_iff.mpr hN_fi
  have ha_eq : mk H hH = mk (N ⊓ H) (hN_vn.inf hH) := by
    rw [← mk_inf_mk N H hN_vn hH, hN_top, top_inf_eq]
  rw [ha_eq, centralizerCompl_mk_eq_inf_normal hG hva (N ⊓ H) (hN_vn.inf hH) N,
    mk_sup_mk, mk_eq_top_iff]
  have hNH_norm : ((N ⊓ H).subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr <|
      (le_inf Subgroup.le_normalizer VH.normCore_le_normalizer).trans
        Subgroup.inf_normalizer_le_normalizer_inf
  exact @IsJustInfinite.finiteIndex_sup_centralizer_in_normal _ _ hG _ _ hN_norm _
    inf_le_left hNH_norm

/-- Pseudocomplement characterization `a ⊓ b = ⊥ ↔ a ≤ centralizerCompl hG hva b`. -/
theorem inf_eq_bot_iff_le_centralizerCompl (hG : IsJustInfinite G)
    (hva : ¬ IsVirtuallyAbelian G) (a b : StructureLattice G) :
    a ⊓ b = ⊥ ↔ a ≤ centralizerCompl hG hva b := by
  obtain ⟨A, hA, rfl⟩ := exists_rep a
  obtain ⟨B, hB, rfl⟩ := exists_rep b
  let VA : VirtualNormal G := ⟨A, hA⟩
  let VB : VirtualNormal G := ⟨B, hB⟩
  have : VA.normCore.Normal := VirtualNormal.instNormalNormCore VA
  have : VB.normCore.Normal := VirtualNormal.instNormalNormCore VB
  have : VA.normCore.FiniteIndex := VirtualNormal.instFiniteIndexNormCore VA
  have : VB.normCore.FiniteIndex := VirtualNormal.instFiniteIndexNormCore VB
  let N : Subgroup G := VA.normCore ⊓ VB.normCore
  have hN_norm : N.Normal := inferInstance
  have hN_fi : N.FiniteIndex := inferInstance
  let hN_vn : IsVirtualNormal G N := isVirtualNormal_of_normal N
  have hN_top : mk N hN_vn = ⊤ := mk_eq_top_iff.mpr hN_fi
  have hNA_norm : ((N ⊓ A).subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr <|
      (le_inf Subgroup.le_normalizer (inf_le_left.trans VA.normCore_le_normalizer)).trans
        Subgroup.inf_normalizer_le_normalizer_inf
  have hNB_norm : ((N ⊓ B).subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr <|
      (le_inf Subgroup.le_normalizer (inf_le_right.trans VB.normCore_le_normalizer)).trans
        Subgroup.inf_normalizer_le_normalizer_inf
  have ha_eq : mk A hA = mk (N ⊓ A) (hN_vn.inf hA) := by
    rw [← mk_inf_mk N A hN_vn hA, hN_top, top_inf_eq]
  have hb_eq : mk B hB = mk (N ⊓ B) (hN_vn.inf hB) := by
    rw [← mk_inf_mk N B hN_vn hB, hN_top, top_inf_eq]
  rw [ha_eq, hb_eq, centralizerCompl_mk_eq_inf_normal hG hva (N ⊓ B) (hN_vn.inf hB) N,
    mk_inf_mk, mk_eq_bot_iff]
  refine ⟨fun hfin ↦ ?_, fun hle ↦ ?_⟩
  · have hAB_norm_N : (((N ⊓ A) ⊓ (N ⊓ B)).subgroupOf N).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer (inf_le_left.trans inf_le_left)]
      have h1 := (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mp hNA_norm
      have h2 := (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mp hNB_norm
      exact (le_inf h1 h2).trans Subgroup.inf_normalizer_le_normalizer_inf
    have hAB_bot : (N ⊓ A) ⊓ (N ⊓ B) = ⊥ :=
      @IsJustInfinite.eq_bot_of_finite_of_normal_finiteIndex _ _ hG _ _ _
        (inf_le_left.trans inf_le_left) hAB_norm_N hfin
    have hcomm : N ⊓ A ≤ Subgroup.centralizer ((N ⊓ B : Subgroup G) : Set G) :=
      le_centralizer_of_normal_subgroupOf_of_inf_eq_bot inf_le_left inf_le_left
        hNA_norm hNB_norm hAB_bot
    have hle_sub : N ⊓ A ≤ N ⊓ Subgroup.centralizer ((N ⊓ B : Subgroup G) : Set G) :=
      le_inf inf_le_left hcomm
    rw [mk_le_mk_iff]
    exact ⟨by rw [Subgroup.relIndex_eq_one.mpr hle_sub]; exact one_ne_zero⟩
  · have hbot_B : (N ⊓ B) ⊓ (N ⊓ Subgroup.centralizer ((N ⊓ B : Subgroup G) : Set G)) = ⊥ :=
      @IsJustInfinite.inf_centralizer_in_normal_eq_bot _ _ hG hva _ _ hN_norm _
        inf_le_left hNB_norm
    have hdisj : mk (N ⊓ B) (hN_vn.inf hB) ⊓
        mk (N ⊓ Subgroup.centralizer ((N ⊓ B : Subgroup G) : Set G))
          (hN_vn.inf (hN_vn.inf hB).centralizer) = ⊥ := by
      rw [mk_inf_mk, mk_eq_bot_iff, hbot_B]
      infer_instance
    have hle_bot : mk (N ⊓ A) (hN_vn.inf hA) ⊓ mk (N ⊓ B) (hN_vn.inf hB) ≤ ⊥ :=
      (inf_le_inf_right _ hle).trans_eq (inf_comm _ (mk (N ⊓ B) _) ▸ hdisj)
    rw [← mk_eq_bot_iff (hH := (hN_vn.inf hA).inf (hN_vn.inf hB)),
      ← mk_inf_mk (N ⊓ A) (N ⊓ B) (hN_vn.inf hA) (hN_vn.inf hB)]
    exact le_bot_iff.mp hle_bot

/-- Double complementation identity `centralizerCompl (centralizerCompl x) = x`. -/
@[simp, grind =]
theorem centralizerCompl_centralizerCompl (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G)
    (x : StructureLattice G) :
    centralizerCompl hG hva (centralizerCompl hG hva x) = x := by
  let c := centralizerCompl hG hva
  have hinf : ∀ u : StructureLattice G, u ⊓ c u = ⊥ := fun u ↦ by
    rw [inf_comm, inf_eq_bot_iff_le_centralizerCompl hG hva]
  have hx_le : x ≤ c (c x) :=
    (inf_eq_bot_iff_le_centralizerCompl hG hva x (c x)).mp (hinf x)
  calc
    c (c x) = ⊤ ⊓ c (c x) := (top_inf_eq _).symm
    _ = (x ⊔ c x) ⊓ c (c x) := by rw [sup_centralizerCompl_eq_top hG hva x]
    _ = x ⊔ (c x ⊓ c (c x)) := sup_inf_assoc_of_le (c x) hx_le
    _ = x ⊔ ⊥ := by rw [hinf (c x)]
    _ = x := sup_bot_eq x

/-- **Wilson's Theorem (Boolean Algebra Structure)**: if `G` is a non-virtually-abelian just
infinite group, then `PaperLib.Group.StructureLattice G` is a `BooleanAlgebra` (extending the
canonical `Lattice` and `BoundedOrder` instances, with complement `centralizerCompl hG hva`). -/
@[expose, instance_reducible]
def booleanAlgebra (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G) :
    BooleanAlgebra (StructureLattice G) :=
  have hinf_compl : ∀ x : StructureLattice G, x ⊓ centralizerCompl hG hva x = ⊥ := fun x ↦ by
    rw [inf_comm, inf_eq_bot_iff_le_centralizerCompl hG hva]
  have hinf_sup : ∀ a b d : StructureLattice G, a ⊓ (b ⊔ d) = (a ⊓ b) ⊔ (a ⊓ d) := fun a b d ↦ by
    refine le_antisymm ?_ (sup_le (inf_le_inf_left a le_sup_left) (inf_le_inf_left a le_sup_right))
    let w := (a ⊓ b) ⊔ (a ⊓ d)
    let cw := centralizerCompl hG hva w
    let q := (a ⊓ (b ⊔ d)) ⊓ cw
    have hbq : b ⊓ q = ⊥ := le_bot_iff.mp <| calc
      b ⊓ q = (b ⊓ (a ⊓ (b ⊔ d))) ⊓ cw := (inf_assoc _ _ _).symm
      _ ≤ (a ⊓ b) ⊓ cw :=
          inf_le_inf_right cw (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
      _ ≤ w ⊓ cw := inf_le_inf_right cw le_sup_left
      _ = ⊥ := hinf_compl w
    have hdq : d ⊓ q = ⊥ := le_bot_iff.mp <| calc
      d ⊓ q = (d ⊓ (a ⊓ (b ⊔ d))) ⊓ cw := (inf_assoc _ _ _).symm
      _ ≤ (a ⊓ d) ⊓ cw :=
          inf_le_inf_right cw (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
      _ ≤ w ⊓ cw := inf_le_inf_right cw le_sup_right
      _ = ⊥ := hinf_compl w
    have hbd_le : b ⊔ d ≤ centralizerCompl hG hva q := sup_le
      ((inf_eq_bot_iff_le_centralizerCompl hG hva b q).mp hbq)
      ((inf_eq_bot_iff_le_centralizerCompl hG hva d q).mp hdq)
    have hbd_q : (b ⊔ d) ⊓ q = ⊥ :=
      (inf_eq_bot_iff_le_centralizerCompl hG hva (b ⊔ d) q).mpr hbd_le
    have hq_bot : q = ⊥ := (inf_eq_right.mpr (inf_le_left.trans inf_le_right)).symm.trans hbd_q
    have hle_ccw : a ⊓ (b ⊔ d) ≤ centralizerCompl hG hva cw :=
      (inf_eq_bot_iff_le_centralizerCompl hG hva (a ⊓ (b ⊔ d)) cw).mp hq_bot
    rwa [centralizerCompl_centralizerCompl hG hva w] at hle_ccw
  have hle_sup_inf : ∀ x y z : StructureLattice G, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) :=
    fun x y z ↦ by
      rw [hinf_sup (x ⊔ y) x z, inf_comm (x ⊔ y) x, inf_sup_self, inf_comm (x ⊔ y) z,
        hinf_sup z x y, inf_comm z x, inf_comm z y, ← sup_assoc,
        sup_eq_left.mpr (inf_le_left : x ⊓ z ≤ x)]
  { instLattice, instBoundedOrder with
    le_sup_inf := hle_sup_inf
    compl := centralizerCompl hG hva
    inf_compl_le_bot := fun x ↦ (hinf_compl x).le
    top_le_sup_compl := fun x ↦ (sup_centralizerCompl_eq_top hG hva x).ge }

@[simp]
theorem booleanAlgebra_compl_eq (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G)
    (a : StructureLattice G) :
    @Compl.compl _ (booleanAlgebra hG hva).toCompl a = centralizerCompl hG hva a := rfl

/-! ### 3. Conjugation Action, Fixed-Point Dichotomy, Atomless Faithfulness, and Witness -/

/-- Conjugation action `MulAction G (StructureLattice G)`. -/
instance instMulAction : MulAction G (StructureLattice G) where
  smul g := Quotient.lift (fun H : VirtualNormal G ↦ Quotient.mk _ (g • H))
    fun _ _ h ↦ Quotient.sound (VirtualNormal.commensurable_smul g h)
  one_smul a := by
    obtain ⟨H, hH, rfl⟩ := exists_rep a
    change mk (MulAut.conj (1 : G) • H) _ = mk H hH
    simp
  mul_smul g₁ g₂ a := by
    obtain ⟨H, hH, rfl⟩ := exists_rep a
    change mk (MulAut.conj (g₁ * g₂) • H) _ = mk (MulAut.conj g₁ • (MulAut.conj g₂ • H)) _
    simp [map_mul, mul_smul]

@[simp, grind =]
theorem smul_mk (g : G) (H : Subgroup G) (hH : IsVirtualNormal G H) :
    g • mk H hH = mk (MulAut.conj g • H) (hH.conj_smul g) := rfl

@[simp, grind =]
theorem smul_bot (g : G) : g • (⊥ : StructureLattice G) = ⊥ := by
  change g • mk ⊥ (isVirtualNormal_bot G) = ⊥
  rw [smul_mk, mk_eq_bot_iff]
  simpa using (inferInstance : Finite (⊥ : Subgroup G))

@[simp, grind =]
theorem smul_top (g : G) : g • (⊤ : StructureLattice G) = ⊤ := by
  change g • mk ⊤ (isVirtualNormal_top G) = ⊤
  rw [smul_mk, mk_eq_top_iff]
  simpa using (inferInstance : (⊤ : Subgroup G).FiniteIndex)

@[simp, grind =]
theorem smul_inf (g : G) (a b : StructureLattice G) : g • (a ⊓ b) = g • a ⊓ g • b := by
  obtain ⟨H, hH, rfl⟩ := exists_rep a; obtain ⟨K, hK, rfl⟩ := exists_rep b
  simp only [mk_inf_mk, smul_mk, Subgroup.smul_inf]

@[simp, grind =]
theorem smul_sup (g : G) (a b : StructureLattice G) : g • (a ⊔ b) = g • a ⊔ g • b := by
  obtain ⟨H, hH, rfl⟩ := exists_rep a; obtain ⟨K, hK, rfl⟩ := exists_rep b
  simp only [mk_sup_mk, smul_mk, mk_eq_mk_iff]
  have heq : MulAut.conj g • (H ⊔ K) = (MulAut.conj g • H) ⊔ (MulAut.conj g • K) :=
    Subgroup.map_sup H K (MulAut.conj g).toMonoidHom
  rw [heq]

/-- Conjugation preserves the order on `StructureLattice G`. -/
theorem smul_le_smul_iff (g : G) {a b : StructureLattice G} : g • a ≤ g • b ↔ a ≤ b := by
  rw [← inf_eq_left, ← smul_inf, ← inf_eq_left]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg (fun x : StructureLattice G ↦ g⁻¹ • x) h
  simpa [← mul_smul] using h'

@[simp, grind =]
theorem smul_centralizerCompl (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G)
    (g : G) (a : StructureLattice G) :
    g • centralizerCompl hG hva a = centralizerCompl hG hva (g • a) := by
  obtain ⟨H, hH, rfl⟩ := exists_rep a
  rw [centralizerCompl_mk, smul_mk, smul_mk, centralizerCompl_mk, mk_eq_mk_iff]
  have heq : MulAut.conj g • Subgroup.centralizer (H : Set G) =
      Subgroup.centralizer ((MulAut.conj g • H : Subgroup G) : Set G) := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
    refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
    · have hy_mem : y ∈ MulAut.conj g • H := hy
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv] at hy_mem
      have hcomm := hx _ hy_mem
      calc
        y * x = g * ((g⁻¹ * y * g) * (g⁻¹ * x * g)) * g⁻¹ := by group
        _ = g * ((g⁻¹ * x * g) * (g⁻¹ * y * g)) * g⁻¹ := by rw [hcomm]
        _ = x * y := by group
    · have hy' : g * y * g⁻¹ ∈ MulAut.conj g • H :=
        Subgroup.smul_mem_pointwise_smul y (MulAut.conj g) H hy
      have hcomm := hx (g * y * g⁻¹) hy'
      calc
        y * (g⁻¹ * x * g) = g⁻¹ * ((g * y * g⁻¹) * x) * g := by group
        _ = g⁻¹ * (x * (g * y * g⁻¹)) * g := by rw [hcomm]
        _ = (g⁻¹ * x * g) * y := by group
  rw [heq]

/-- **Fixed-point dichotomy on `StructureLattice G`**: in a just infinite group `G`, any element
`a ∈ StructureLattice G` fixed by every `g ∈ G` equals `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_of_forall_smul_eq (hG : IsJustInfinite G)
    {a : StructureLattice G} (hfix : ∀ g : G, g • a = a) :
    a = ⊥ ∨ a = ⊤ := by
  classical
  by_cases ha_bot : a = ⊥
  · exact Or.inl ha_bot
  · refine Or.inr ?_
    obtain ⟨H, hH, rfl⟩ := exists_rep a
    let VH : VirtualNormal G := ⟨H, hH⟩
    let N : Subgroup G := VH.normCore
    have hN_fi : N.FiniteIndex := VirtualNormal.instFiniteIndexNormCore VH
    let T := G ⧸ N
    have : Finite T := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype T := Fintype.ofFinite T
    have hconj : ∀ g : G,
        MulAut.conj g • H = MulAut.conj (Quotient.out (QuotientGroup.mk g : T)) • H := fun g ↦ by
      let q : T := QuotientGroup.mk g
      have hrel : (Quotient.out q)⁻¹ * g ∈ N := QuotientGroup.eq.mp (Quotient.out_eq' q)
      have hfixH : MulAut.conj ((Quotient.out q)⁻¹ * g) • H = H :=
        Subgroup.mem_normalizer_iff_map_conj_eq.mp (VH.normCore_le_normalizer hrel)
      conv_lhs => rw [show g = Quotient.out q * ((Quotient.out q)⁻¹ * g) by group,
        map_mul, mul_smul, hfixH]
    let K : Subgroup G := H.normalCore
    have hK_eq_fin : K = ⨅ q ∈ (Finset.univ : Finset T), MulAut.conj (Quotient.out q) • H := by
      change H.normalCore = _
      rw [Subgroup.normalCore_eq_iInf_map_conj]
      ext x
      simp only [Subgroup.mem_iInf, Finset.mem_univ, forall_const]
      refine ⟨fun hx q ↦ hx (Quotient.out q), fun hx g ↦ ?_⟩
      change x ∈ MulAut.conj g • H
      rw [hconj g]
      exact hx _
    have hK_mk_eq : mk K (isVirtualNormal_of_normal K) = mk H hH := by
      have hfin_inf : ∀ s : Finset T,
          ∃ hsub : IsVirtualNormal G (⨅ q ∈ s, MulAut.conj (Quotient.out q) • H),
            mk (⨅ q ∈ s, MulAut.conj (Quotient.out q) • H) hsub =
              s.inf fun q ↦ Quotient.out q • mk H hH := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          have hemp : (⨅ q ∈ (∅ : Finset T), MulAut.conj (Quotient.out q) • H) = ⊤ := by simp
          refine ⟨hemp ▸ isVirtualNormal_top G, ?_⟩
          simp [top_def]
        | @insert q s _ ih =>
          obtain ⟨hsub, heq⟩ := ih
          have hins : (⨅ r ∈ insert q s, MulAut.conj (Quotient.out r) • H) =
              (MulAut.conj (Quotient.out q) • H) ⊓
                (⨅ r ∈ s, MulAut.conj (Quotient.out r) • H) := Finset.iInf_insert _ _ _
          let hsub' : IsVirtualNormal G (⨅ r ∈ insert q s, MulAut.conj (Quotient.out r) • H) :=
            hins ▸ (hH.conj_smul (Quotient.out q)).inf hsub
          refine ⟨hsub', ?_⟩
          rw [Finset.inf_insert, ← heq, smul_mk, mk_inf_mk]
          exact mk_eq_mk_iff.mpr (by rw [hins])
      obtain ⟨hsub, heq⟩ := hfin_inf Finset.univ
      have hK_eq_mk : mk K (isVirtualNormal_of_normal K) =
          mk (⨅ q ∈ (Finset.univ : Finset T), MulAut.conj (Quotient.out q) • H) hsub := by
        simp [hK_eq_fin]
      rw [hK_eq_mk, heq]
      have hconst : (Finset.univ.inf fun q : T ↦ Quotient.out q • mk H hH) =
          Finset.univ.inf fun _ : T ↦ mk H hH :=
        Finset.inf_congr rfl fun q _ ↦ hfix (Quotient.out q)
      rw [hconst, Finset.inf_const Finset.univ_nonempty]
    have hK_ne : K ≠ ⊥ := fun h0 ↦ ha_bot <| by
      rw [← hK_mk_eq, mk_eq_bot_iff, h0]
      infer_instance
    have hK_fi : K.FiniteIndex :=
      @IsJustInfinite.finiteIndex_of_normal_of_ne_bot _ _ hG _ inferInstance hK_ne
    rw [← hK_mk_eq, mk_eq_top_iff]
    exact hK_fi

/-- **Faithfulness of the action on an atomless `StructureLattice G`**: if `G` is a
non-virtually-abelian just infinite group and `StructureLattice G` has no atoms
(`∀ x : StructureLattice G, ¬ IsAtom x`), then the conjugation action
`MulAction.toPermHom G (StructureLattice G)` has trivial kernel. -/
theorem ker_smul_eq_bot_of_isAtomless (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G)
    (hatomless : ∀ x : StructureLattice G, ¬ IsAtom x) :
    (MulAction.toPermHom G (StructureLattice G)).ker = ⊥ := by
  classical
  let K := (MulAction.toPermHom G (StructureLattice G)).ker
  by_contra hK_ne
  have hK_fi : K.FiniteIndex :=
    @IsJustInfinite.finiteIndex_of_normal_of_ne_bot _ _ hG _ inferInstance hK_ne
  let T := G ⧸ K
  have : Finite T := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype T := Fintype.ofFinite T
  let c := centralizerCompl hG hva
  have hsplit : ∀ w : StructureLattice G, w ≠ ⊥ →
      ∃ w₁ w₂ : StructureLattice G, w₁ ≠ ⊥ ∧ w₂ ≠ ⊥ ∧ w₁ ≤ w ∧ w₂ ≤ w ∧ w₁ ⊓ w₂ = ⊥ :=
    fun w hw_ne ↦ by
      have hna := hatomless w
      rw [IsAtom, not_and, not_forall] at hna
      obtain ⟨w₁, hw₁⟩ := hna hw_ne
      rw [Classical.not_imp] at hw₁
      let w₂ := w ⊓ c w₁
      have hw₂_ne : w₂ ≠ ⊥ := fun hw₂_bot ↦ hw₁.1.ne <| le_antisymm hw₁.1.le <| by
        have hle := (inf_eq_bot_iff_le_centralizerCompl hG hva w (c w₁)).mp hw₂_bot
        rwa [centralizerCompl_centralizerCompl hG hva w₁] at hle
      have hdisj : w₁ ⊓ w₂ = ⊥ := by
        have hbc : w₁ ⊓ c w₁ = ⊥ := by
          rw [inf_comm, inf_eq_bot_iff_le_centralizerCompl hG hva]
        exact le_bot_iff.mp ((inf_le_inf_left w₁ inf_le_right).trans_eq hbc)
      exact ⟨w₁, w₂, hw₁.2, hw₂_ne, hw₁.1.le, inf_le_left, hdisj⟩
  have htop_ne_bot : (⊤ : StructureLattice G) ≠ ⊥ := fun h0 ↦ by
    have : Finite (⊤ : Subgroup G) := mk_eq_bot_iff.mp h0
    have : Finite G := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
    exact not_finite G
  have hex_disj_orbit : ∀ s : Finset T,
      ∃ y z : StructureLattice G, y ≠ ⊥ ∧ z ≠ ⊥ ∧ ∀ q ∈ s, (Quotient.out q • y) ⊓ z = ⊥ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨y, z, hy, hz, _, _, _⟩ := hsplit ⊤ htop_ne_bot
      exact ⟨y, z, hy, hz, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert q s _ ih =>
      obtain ⟨y, z, hy, hz, hdisj_s⟩ := ih
      by_cases hqz : (Quotient.out q • y) ⊓ z = ⊥
      · exact ⟨y, z, hy, hz, fun r hr ↦ by
          rcases Finset.mem_insert.mp hr with rfl | hrs
          · exact hqz
          · exact hdisj_s r hrs⟩
      · obtain ⟨w₁, w₂, hw₁_ne, hw₂_ne, hw₁_le, hw₂_le, hw₁₂_disj⟩ := hsplit _ hqz
        let y' := (Quotient.out q)⁻¹ • w₁
        let z' := w₂
        have hy'_ne : y' ≠ ⊥ := fun h0 ↦ hw₁_ne <| by
          have := congrArg (fun x : StructureLattice G ↦ Quotient.out q • x) h0
          simpa [y', ← mul_smul] using this
        have hy'_le : y' ≤ y := by
          have h := (smul_le_smul_iff (Quotient.out q)⁻¹).mpr (hw₁_le.trans inf_le_left)
          simpa [y', ← mul_smul] using h
        have hz'_le : z' ≤ z := hw₂_le.trans inf_le_right
        refine ⟨y', z', hy'_ne, hw₂_ne, fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hrs
        · have hqy' : Quotient.out r • y' = w₁ := by simp [y', ← mul_smul]
          rw [hqy']
          exact hw₁₂_disj
        · exact le_bot_iff.mp <| (inf_le_inf
            ((smul_le_smul_iff (Quotient.out r)).mpr hy'_le) hz'_le).trans_eq (hdisj_s r hrs)
  obtain ⟨y, z, hy_ne, hz_ne, hdisj_all⟩ := hex_disj_orbit Finset.univ
  have hsmul_out : ∀ g : G, g • y = Quotient.out (QuotientGroup.mk g : T) • y := fun g ↦ by
    let q : T := QuotientGroup.mk g
    have hrel : (Quotient.out q)⁻¹ * g ∈ K := QuotientGroup.eq.mp (Quotient.out_eq' q)
    have hfix_r : ((Quotient.out q)⁻¹ * g) • y = y := Equiv.Perm.ext_iff.mp hrel y
    calc
      g • y = (Quotient.out q * ((Quotient.out q)⁻¹ * g)) • y := by group
      _ = Quotient.out q • (((Quotient.out q)⁻¹ * g) • y) := mul_smul _ _ _
      _ = Quotient.out q • y := by rw [hfix_r]
  let orbSup : StructureLattice G := Finset.univ.sup fun q : T ↦ Quotient.out q • y
  have horb_inv : ∀ g : G, g • orbSup = orbSup := fun g ↦ by
    have hsmul_sup_finset : ∀ s : Finset T,
        g • (s.sup fun q ↦ Quotient.out q • y) = s.sup fun q ↦ g • (Quotient.out q • y) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert q s _ ih => simp [Finset.sup_insert, smul_sup, ih]
    rw [hsmul_sup_finset]
    refine le_antisymm (Finset.sup_le fun q _ ↦ ?_) (Finset.sup_le fun q _ ↦ ?_)
    · rw [← mul_smul, hsmul_out (g * Quotient.out q)]
      exact Finset.le_sup (f := fun r : T ↦ Quotient.out r • y) (Finset.mem_univ _)
    · have hq_eq : Quotient.out q • y =
          g • (Quotient.out (QuotientGroup.mk (g⁻¹ * Quotient.out q) : T) • y) := by
        rw [← hsmul_out (g⁻¹ * Quotient.out q), ← mul_smul, mul_inv_cancel_left]
      rw [hq_eq]
      exact Finset.le_sup (f := fun r : T ↦ g • (Quotient.out r • y)) (Finset.mem_univ _)
  have horb_ne_bot : orbSup ≠ ⊥ := fun h0 ↦ hy_ne <| le_bot_iff.mp <| by
    have h1 : Quotient.out (QuotientGroup.mk (1 : G) : T) • y ≤ orbSup :=
      Finset.le_sup (f := fun q : T ↦ Quotient.out q • y)
        (Finset.mem_univ (QuotientGroup.mk (1 : G)))
    rwa [← hsmul_out 1, one_smul, h0] at h1
  have horb_top : orbSup = ⊤ :=
    (eq_bot_or_eq_top_of_forall_smul_eq hG horb_inv).resolve_left horb_ne_bot
  have horb_le_cz : orbSup ≤ c z := Finset.sup_le fun q hq ↦
    (inf_eq_bot_iff_le_centralizerCompl hG hva _ z).mp (hdisj_all q hq)
  rw [horb_top] at horb_le_cz
  have hcz_top : c z = ⊤ := top_unique horb_le_cz
  have hz_bot : z = ⊥ := by
    have h1 : z ⊓ c z = ⊥ := by rw [inf_comm, inf_eq_bot_iff_le_centralizerCompl hG hva]
    rwa [hcz_top, inf_top_eq] at h1
  exact hz_ne hz_bot

/-! ### 4. Concrete Nontrivial Witness on `TreeAut (Fin 2)` -/

section TreeAutWitness

private lemma infinite_treeAut_fin_two : Infinite (TreeAut (Fin 2)) := by
  let G := TreeAut (Fin 2)
  let σ : G := TreeAut.wreathMk (Equiv.swap (0 : Fin 2) 1) 1
  have hσ_1 : σ [1] = [0] := by
    change TreeAut.wreathMk (Equiv.swap (0 : Fin 2) 1) 1 (1 :: []) = [0]
    simp
  let seq : ℕ → G := fun n ↦ TreeAut.rigidLift (List.replicate n (0 : Fin 2)) σ
  have hlt_ne : ∀ {m n : ℕ}, m < n → seq m ≠ seq n := fun {m n} hlt hmn ↦ by
    let u : List (Fin 2) := List.replicate m 0 ++ [1]
    have hm_app : seq m u = List.replicate m 0 ++ [0] := by
      dsimp only [seq, u]
      rw [TreeAut.rigidLift_apply_append, hσ_1]
    have hnot_pref : ¬ List.replicate n (0 : Fin 2) <+: u := by
      intro hp
      have hsub : List.replicate (m + 1) (0 : Fin 2) <+: List.replicate n (0 : Fin 2) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
        rw [hk, List.replicate_add (m + 1) k]
        exact List.prefix_append _ _
      have hp' : List.replicate (m + 1) (0 : Fin 2) <+: u := hsub.trans hp
      rw [List.replicate_succ', show u = List.replicate m 0 ++ [1] from rfl,
        List.prefix_append_right_inj] at hp'
      obtain ⟨_, hcons⟩ := hp'
      injection hcons with h01
      exact Fin.zero_ne_one h01
    have hn_app : seq n u = u := TreeAut.rigidLift_apply_of_not_prefix hnot_pref σ
    have heq_u : List.replicate m (0 : Fin 2) ++ [0] = List.replicate m 0 ++ [1] :=
      hm_app.symm.trans ((congrFun (congrArg DFunLike.coe hmn) u).trans hn_app)
    have h01 := List.append_cancel_left heq_u
    injection h01 with h
    exact Fin.zero_ne_one h
  refine Infinite.of_injective seq fun m n hmn ↦ ?_
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (hlt_ne hlt hmn).elim
  · rfl
  · exact (hlt_ne hgt hmn.symm).elim

/-- On the binary rooted tree automorphism group `TreeAut (Fin 2)`, the rigid vertex stabilizer
`TreeAut.rigidVertexStabilizer ⊤ [0]` is virtually normal and defines a strictly intermediate
element `⊥ < x < ⊤` of `StructureLattice (TreeAut (Fin 2))`. -/
theorem rigidVertexStabilizer_mem_Ioo_treeAut_fin_two :
    ∃ hvn : IsVirtualNormal (TreeAut (Fin 2))
        (TreeAut.rigidVertexStabilizer ⊤ ([0] : List (Fin 2))),
      ⊥ < mk (TreeAut.rigidVertexStabilizer ⊤ ([0] : List (Fin 2))) hvn ∧
        mk (TreeAut.rigidVertexStabilizer ⊤ ([0] : List (Fin 2))) hvn < ⊤ := by
  let G := TreeAut (Fin 2)
  have hG_inf : Infinite G := infinite_treeAut_fin_two
  let R₀ : Subgroup G := TreeAut.rigidVertexStabilizer ⊤ [0]
  let S₁ : Subgroup G := TreeAut.levelStabilizer ⊤ 1
  have hS₁_fi : S₁.FiniteIndex := inferInstance
  have hS₁_le_norm : S₁ ≤ Subgroup.normalizer (R₀ : Set G) := fun g hg ↦ by
    have hg0 : g [0] = [0] :=
      (TreeAut.mem_levelStabilizer_iff_forall_length_le.mp hg).2 [0] (by simp)
    have hginv0 : g⁻¹ [0] = [0] :=
      (TreeAut.mem_levelStabilizer_iff_forall_length_le.mp (S₁.inv_mem hg)).2 [0] (by simp)
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    ext x
    rw [Subgroup.mem_map]
    refine ⟨?_, fun hx ↦ ⟨g⁻¹ * x * g, ?_, by
      change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨Subgroup.mem_top _, fun u hu ↦ ?_⟩
      change g (r (g⁻¹ u)) = u
      have hu' : ¬ [0] <+: g⁻¹ u := fun hp ↦ hu <| by
        have hp' := g.isPrefix_apply hp
        rwa [hg0, TreeAut.apply_inv_self] at hp'
      rw [hr.2 (g⁻¹ u) hu', TreeAut.apply_inv_self]
    · refine ⟨Subgroup.mem_top _, fun u hu ↦ ?_⟩
      change g⁻¹ (x (g u)) = u
      have hu' : ¬ [0] <+: g u := fun hp ↦ hu <| by
        have hp' := g⁻¹.isPrefix_apply hp
        rwa [hginv0, TreeAut.inv_apply_self] at hp'
      rw [hx.2 (g u) hu', TreeAut.inv_apply_self]
  have hvn : IsVirtualNormal G R₀ := Subgroup.finiteIndex_of_le hS₁_le_norm
  refine ⟨hvn, lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne le_top ?_⟩
  · intro hbot
    have : Finite R₀ := mk_eq_bot_iff.mp hbot.symm
    have hrange : (TreeAut.rigidLift ([0] : List (Fin 2))).range = R₀ :=
      TreeAut.range_rigidLift [0]
    have : Finite G :=
      Finite.of_injective (fun g : G ↦ (⟨TreeAut.rigidLift [0] g, hrange ▸ ⟨g, rfl⟩⟩ : R₀))
        fun g₁ g₂ h ↦ TreeAut.rigidLift_injective [0] (congrArg Subtype.val h)
    exact hG_inf.false
  · intro htop
    have hR₀_fi : R₀.FiniteIndex := mk_eq_top_iff.mp htop
    let R₁ : Subgroup G := TreeAut.rigidVertexStabilizer ⊤ [1]
    have hdisj : R₀ ⊓ R₁ = ⊥ := by
      ext g
      rw [Subgroup.mem_inf, Subgroup.mem_bot]
      refine ⟨fun ⟨h0, h1⟩ ↦ TreeAut.ext fun u ↦ ?_, fun h ↦ by subst h; simp⟩
      by_cases hu : [0] <+: u
      · have hnot1 : ¬ ([1] : List (Fin 2)) <+: u := by obtain ⟨t, rfl⟩ := hu; simp
        exact h1.2 u hnot1
      · exact h0.2 u hu
    have : Finite (G ⧸ R₀) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite R₁ := Finite.of_injective (fun x : R₁ ↦ (QuotientGroup.mk x.1 : G ⧸ R₀))
      fun x y hxy ↦ Subtype.ext <| by
        have hrel : x.1⁻¹ * y.1 ∈ R₀ := QuotientGroup.eq.mp hxy
        have hmem : x.1⁻¹ * y.1 ∈ R₀ ⊓ R₁ := ⟨hrel, R₁.mul_mem (R₁.inv_mem x.2) y.2⟩
        rwa [hdisj, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    have hrange1 : (TreeAut.rigidLift ([1] : List (Fin 2))).range = R₁ :=
      TreeAut.range_rigidLift [1]
    have : Finite G :=
      Finite.of_injective (fun g : G ↦ (⟨TreeAut.rigidLift [1] g, hrange1 ▸ ⟨g, rfl⟩⟩ : R₁))
        fun g₁ g₂ h ↦ TreeAut.rigidLift_injective [1] (congrArg Subtype.val h)
    exact hG_inf.false

end TreeAutWitness

end StructureLattice

end StructureLattice

end PaperLib.Group
