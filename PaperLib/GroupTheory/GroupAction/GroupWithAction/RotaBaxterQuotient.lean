module

public import PaperLib.GroupTheory.GroupAction.GroupWithAction.RelativeRotaBaxter
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Tactic.Group

/-!
# Subgroups, Ideals, Quotients, and Centers of Relative Rota--Baxter Groups

This module develops subobjects, ideals, coset quotients, kernels, images, the first isomorphism
theorem, and centers for relative Rota--Baxter groups $(H, G, \phi, R)$:

- **Relative Rota--Baxter subgroups** (`PaperLib.GroupWithAction.RelativeRotaBaxterSubgroup`): pairs
  of subgroups $K \le H$ and $L \le G$ closed under $\phi|_L$ and $R$, automatically inheriting
  a relative Rota--Baxter group structure $(K, L, \phi|, R|)$ and canonical inclusion embedding
  without finiteness hypotheses.
- **Ideals and quotient relative Rota--Baxter groups**
  (`PaperLib.GroupWithAction.RelativeRotaBaxterIdeal`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterIdeal.Quotient`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterIdeal.mkHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterIdeal.liftHom`): normal subgroup pairs satisfying
  $\phi_g(K) \subseteq K$ and $\phi_\ell(h) h^{-1} \in K$, the induced quotient structure
  $(H/K, G/L, \overline{\phi}, \overline{R})$, canonical quotient epimorphisms, and the universal
  quotient lifting property.
- **Kernels, images, and the first isomorphism theorem**
  (`PaperLib.GroupWithAction.RelativeRotaBaxterHom.kerIdeal`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterHom.rangeSubgroup`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterHom.quotientKerEquivRange`): kernel ideals, image
  subgroups, and the canonical isomorphism $(H_1, G_1, \phi_1, R_1) / \ker(\psi, \eta) \simeq
  \mathrm{im}(\psi, \eta)$.
- **Center of a relative Rota--Baxter group**
  (`PaperLib.GroupWithAction.RelativeRotaBaxterGroup.centerLeft`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.centerIdeal`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.isTrivial_centerIdeal`): the central ideal
  $\mathrm{Z}(H, G, \phi, R) = (\mathrm{Z}(H) \cap \ker(\phi \circ R) \cap \mathrm{Fix}(\phi),
  \ker \phi, \phi|, R|)$ and its triviality.

## Main definitions

* `PaperLib.GroupWithAction.RelativeRotaBaxterSubgroup`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterSubgroup.toRelativeRotaBaxterGroup`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterSubgroup.subtypeHom`.
* `PaperLib.GroupWithAction.RelativeRotaBaxterIdeal`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterIdeal.Quotient`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterIdeal.mkHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterIdeal.liftHom`.
* `PaperLib.GroupWithAction.RelativeRotaBaxterHom.kerIdeal`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterHom.rangeSubgroup`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterHom.quotientKerEquivRange`.
* `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.centerLeft`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.centerIdeal`.

## Main results

* `PaperLib.GroupWithAction.RelativeRotaBaxterSubgroup.isEmbedding_subtypeHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterIdeal.isEpimorphism_mkHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterIdeal.liftHom_comp_mkHom`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.isTrivial_centerIdeal`,
  `PaperLib.GroupWithAction.RelativeRotaBaxterGroup.centerLeft_conjInv`.

## References

* L. Guo, H. Lang, and Y. Sheng, *Integration and geometrization of Rota--Baxter Lie algebras*,
  Adv. Math. 387 (2021), 107834, DOI: 10.1016/j.aim.2021.107834.
* J. Jiang, Y. Sheng, and C. Zhu, *Lie theory and cohomology of relative Rota--Baxter operators*,
  J. Lond. Math. Soc. 109 (2024), e12863, DOI: 10.1112/jlms.12863.
-/

public section

namespace PaperLib.GroupWithAction

universe u v u₁ v₁ u₂ v₂

/-- A *relative Rota--Baxter subgroup* $(K, L, \phi|, R|) \le (H, G, \phi, R)$ consists of subgroups
$K \le H$ and $L \le G$ such that $\phi_\ell(K) \subseteq K$ for all $\ell \in L$ and
$R(K) \subseteq L$. -/
structure RelativeRotaBaxterSubgroup {H : Type u} {G : Type v} [Group H] [Group G]
    (r : RelativeRotaBaxterGroup H G) where
  /-- The underlying subgroup $K \le H$. -/
  leftSubgroup : Subgroup H
  /-- The underlying subgroup $L \le G$. -/
  rightSubgroup : Subgroup G
  /-- Closure of $K$ under $\phi_\ell$ for $\ell \in L$. -/
  act_mem' : ∀ {l : G}, l ∈ rightSubgroup → ∀ {k : H}, k ∈ leftSubgroup → r.act l k ∈ leftSubgroup
  /-- Closure of $R(K)$ inside $L$. -/
  op_mem' : ∀ {k : H}, k ∈ leftSubgroup → r k ∈ rightSubgroup

namespace RelativeRotaBaxterSubgroup

variable {H : Type u} {G : Type v} [Group H] [Group G] {r : RelativeRotaBaxterGroup H G}

/-- Two relative Rota--Baxter subgroups are equal when their left and right subgroups agree. -/
@[ext]
theorem ext {K₁ K₂ : RelativeRotaBaxterSubgroup r} (hl : K₁.leftSubgroup = K₂.leftSubgroup)
    (hr : K₁.rightSubgroup = K₂.rightSubgroup) : K₁ = K₂ := by
  cases K₁
  cases K₂
  simp only [mk.injEq]
  exact ⟨hl, hr⟩

theorem act_mem (K : RelativeRotaBaxterSubgroup r) {l : G} (hl : l ∈ K.rightSubgroup)
    {k : H} (hk : k ∈ K.leftSubgroup) : r.act l k ∈ K.leftSubgroup :=
  K.act_mem' hl hk

theorem op_mem (K : RelativeRotaBaxterSubgroup r) {k : H} (hk : k ∈ K.leftSubgroup) :
    r k ∈ K.rightSubgroup :=
  K.op_mem' hk

/-- Restriction $\phi| : L \to^* \mathrm{MulAut}\,K$ of the action to a relative Rota--Baxter
subgroup, using $L = L^{-1}$ to obtain two-sided inverse automorphisms without finiteness. -/
@[expose] def restrictAct (K : RelativeRotaBaxterSubgroup r) :
    K.rightSubgroup →* MulAut K.leftSubgroup where
  toFun l :=
    { toFun := fun k ↦ ⟨r.act l.1 k.1, K.act_mem l.2 k.2⟩
      invFun := fun k ↦ ⟨r.act l.1⁻¹ k.1, K.act_mem (K.rightSubgroup.inv_mem l.2) k.2⟩
      left_inv := fun k ↦ by
        ext
        simp only [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      right_inv := fun k ↦ by
        ext
        simp only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      map_mul' := fun k₁ k₂ ↦ by
        ext
        simp }
  map_one' := by
    ext k
    simp
  map_mul' l₁ l₂ := by
    ext k
    simp

@[simp]
theorem restrictAct_apply_coe (K : RelativeRotaBaxterSubgroup r) (l : K.rightSubgroup)
    (k : K.leftSubgroup) : ((K.restrictAct l k : K.leftSubgroup) : H) = r.act l.1 k.1 :=
  rfl

/-- The induced relative Rota--Baxter group $(K, L, \phi|, R|)$ on a relative Rota--Baxter
subgroup. -/
@[expose] def toRelativeRotaBaxterGroup (K : RelativeRotaBaxterSubgroup r) :
    RelativeRotaBaxterGroup K.leftSubgroup K.rightSubgroup where
  act := K.restrictAct
  toFun k := ⟨r k.1, K.op_mem k.2⟩
  map_mul_act' k₁ k₂ := by
    ext
    exact r.map_mul_act k₁.1 k₂.1

@[simp]
theorem toRelativeRotaBaxterGroup_apply_coe (K : RelativeRotaBaxterSubgroup r)
    (k : K.leftSubgroup) : ((K.toRelativeRotaBaxterGroup k : K.rightSubgroup) : G) = r k.1 :=
  rfl

/-- Canonical inclusion homomorphism $(K, L, \phi|, R|) \to (H, G, \phi, R)$. -/
@[expose] def subtypeHom (K : RelativeRotaBaxterSubgroup r) :
    RelativeRotaBaxterHom K.toRelativeRotaBaxterGroup r where
  toLeftHom := K.leftSubgroup.subtype
  toRightHom := K.rightSubgroup.subtype
  map_op' _ := rfl
  map_act' _ _ := rfl

/-- The canonical inclusion of a relative Rota--Baxter subgroup is an embedding. -/
theorem isEmbedding_subtypeHom (K : RelativeRotaBaxterSubgroup r) : K.subtypeHom.IsEmbedding :=
  ⟨Subtype.val_injective, Subtype.val_injective⟩

end RelativeRotaBaxterSubgroup

/-- An *ideal* $(K, L, \phi|, R|) \trianglelefteq (H, G, \phi, R)$ is a relative Rota--Baxter
subgroup with $K \trianglelefteq H$, $L \trianglelefteq G$, $\phi_g(K) \subseteq K$ for all
$g \in G$, and $\phi_\ell(h) h^{-1} \in K$ for all $h \in H$ and $\ell \in L$. -/
structure RelativeRotaBaxterIdeal {H : Type u} {G : Type v} [Group H] [Group G]
    (r : RelativeRotaBaxterGroup H G) extends RelativeRotaBaxterSubgroup r where
  /-- Normality of $K \trianglelefteq H$. -/
  leftNormal : leftSubgroup.Normal
  /-- Normality of $L \trianglelefteq G$. -/
  rightNormal : rightSubgroup.Normal
  /-- Invariance of $K$ under the entire $G$-action. -/
  act_all_mem' : ∀ (g : G) {k : H}, k ∈ leftSubgroup → r.act g k ∈ leftSubgroup
  /-- Commutator-like ideal condition $\phi_\ell(h) h^{-1} \in K$ for $h \in H$, $\ell \in L$. -/
  comm_act_mem' : ∀ (h : H) {l : G}, l ∈ rightSubgroup → r.act l h * h⁻¹ ∈ leftSubgroup

namespace RelativeRotaBaxterIdeal

variable {H : Type u} {G : Type v} [Group H] [Group G] {r : RelativeRotaBaxterGroup H G}

/-- Two ideals of a relative Rota--Baxter group are equal when their underlying subgroups agree. -/
@[ext]
theorem ext {I₁ I₂ : RelativeRotaBaxterIdeal r} (hl : I₁.leftSubgroup = I₂.leftSubgroup)
    (hr : I₁.rightSubgroup = I₂.rightSubgroup) : I₁ = I₂ := by
  cases I₁ with
  | mk s₁ hnL₁ hnR₁ ha₁ hc₁ =>
    cases I₂ with
    | mk s₂ hnL₂ hnR₂ ha₂ hc₂ =>
      have hs : s₁ = s₂ := RelativeRotaBaxterSubgroup.ext hl hr
      subst hs
      have hL : hnL₁ = hnL₂ := Subsingleton.elim _ _
      have hR : hnR₁ = hnR₂ := Subsingleton.elim _ _
      subst hL hR
      rfl

/-- Constructor for ideals from normal subgroups $K \trianglelefteq H$ and $L \trianglelefteq G$
satisfying $G$-invariance, $R(K) \subseteq L$, and $\phi_\ell(h) h^{-1} \in K$. -/
@[expose] def mk' (K : Subgroup H) (L : Subgroup G) [hK : K.Normal] [hL : L.Normal]
    (hact : ∀ (g : G) (k : H), k ∈ K → r.act g k ∈ K)
    (hop : ∀ (k : H), k ∈ K → r k ∈ L)
    (hcomm : ∀ (h : H) (l : G), l ∈ L → r.act l h * h⁻¹ ∈ K) :
    RelativeRotaBaxterIdeal r where
  leftSubgroup := K
  rightSubgroup := L
  act_mem' {_} _ {_} hk := hact _ _ hk
  op_mem' {_} hk := hop _ hk
  leftNormal := hK
  rightNormal := hL
  act_all_mem' g {_} hk := hact g _ hk
  comm_act_mem' h {_} hl := hcomm h _ hl

theorem act_all_mem (I : RelativeRotaBaxterIdeal r) (g : G) {k : H} (hk : k ∈ I.leftSubgroup) :
    r.act g k ∈ I.leftSubgroup :=
  I.act_all_mem' g hk

theorem comm_act_mem (I : RelativeRotaBaxterIdeal r) (h : H) {l : G} (hl : l ∈ I.rightSubgroup) :
    r.act l h * h⁻¹ ∈ I.leftSubgroup :=
  I.comm_act_mem' h hl

local instance instLeftNormal (I : RelativeRotaBaxterIdeal r) : I.leftSubgroup.Normal :=
  I.leftNormal

local instance instRightNormal (I : RelativeRotaBaxterIdeal r) : I.rightSubgroup.Normal :=
  I.rightNormal

/-- The left quotient carrier $H / K$ of an ideal $I = (K, L, \phi|, R|)$. -/
abbrev LeftQuotient (I : RelativeRotaBaxterIdeal r) : Type u :=
  H ⧸ I.leftSubgroup

/-- The right quotient carrier $G / L$ of an ideal $I = (K, L, \phi|, R|)$. -/
abbrev RightQuotient (I : RelativeRotaBaxterIdeal r) : Type v :=
  G ⧸ I.rightSubgroup

/-- Canonical quotient group homomorphism $H \to^* H / K$. -/
@[expose] def mkLeftHom (I : RelativeRotaBaxterIdeal r) : H →* I.LeftQuotient :=
  QuotientGroup.mk' I.leftSubgroup

/-- Canonical quotient group homomorphism $G \to^* G / L$. -/
@[expose] def mkRightHom (I : RelativeRotaBaxterIdeal r) : G →* I.RightQuotient :=
  QuotientGroup.mk' I.rightSubgroup

private lemma quotientAct_well_defined (I : RelativeRotaBaxterIdeal r) {g₁ g₂ : G} {h₁ h₂ : H}
    (hg : g₁⁻¹ * g₂ ∈ I.rightSubgroup) (hh : h₁⁻¹ * h₂ ∈ I.leftSubgroup) :
    (r.act g₁ h₁)⁻¹ * r.act g₂ h₂ ∈ I.leftSubgroup := by
  set l := g₁⁻¹ * g₂
  set k := h₁⁻¹ * h₂
  have hg₂ : g₂ = g₁ * l := (mul_inv_cancel_left g₁ g₂).symm
  have hh₂ : h₂ = h₁ * k := (mul_inv_cancel_left h₁ h₂).symm
  rw [hg₂, hh₂, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]
  have hrew : (r.act g₁ h₁)⁻¹ * (r.act g₁ (r.act l h₁) * r.act g₁ (r.act l k)) =
      r.act g₁ ((h₁⁻¹ * (r.act l h₁ * h₁⁻¹) * h₁) * r.act l k) := by
    simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  rw [hrew]
  apply I.act_all_mem g₁
  apply I.leftSubgroup.mul_mem
  · have hconj : h₁⁻¹ * (r.act l h₁ * h₁⁻¹) * h₁ =
        h₁⁻¹ * (r.act l h₁ * h₁⁻¹) * (h₁⁻¹)⁻¹ := by simp
    rw [hconj]
    exact I.leftNormal.conj_mem _ (I.comm_act_mem h₁ hg) h₁⁻¹
  · exact I.act_all_mem l hh

private lemma quotientOp_well_defined (I : RelativeRotaBaxterIdeal r) {h₁ h₂ : H}
    (hh : h₁⁻¹ * h₂ ∈ I.leftSubgroup) :
    (r h₁)⁻¹ * r h₂ ∈ I.rightSubgroup := by
  set k := h₁⁻¹ * h₂
  have hh₂ : h₂ = h₁ * k := (mul_inv_cancel_left h₁ h₂).symm
  have hdecomp : h₁ * k = r.descendentMul h₁ (r.act (r h₁)⁻¹ k) := by
    rw [RelativeRotaBaxterGroup.descendentMul_def, ← MulAut.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, MulAut.one_apply]
  rw [hh₂, hdecomp, r.map_descendentMul, inv_mul_cancel_left]
  exact I.op_mem (I.act_all_mem (r h₁)⁻¹ hh)

/-- The descended action $\overline{\phi} : G / L \to^* \mathrm{MulAut}(H / K)$ given by
$\overline{\phi}_{gL}(hK) = \phi_g(h)K$. -/
@[expose] def quotientAct (I : RelativeRotaBaxterIdeal r) :
    I.RightQuotient →* MulAut I.LeftQuotient where
  toFun qg :=
    Quotient.liftOn' qg
      (fun g ↦
        { toFun := fun qh ↦
            Quotient.liftOn' qh (fun h ↦ I.mkLeftHom (r.act g h)) fun h₁ h₂ hrel ↦ by
              change (r.act g h₁ : I.LeftQuotient) = (r.act g h₂ : I.LeftQuotient)
              rw [QuotientGroup.eq]
              exact I.quotientAct_well_defined (by simp)
                ((QuotientGroup.leftRel_apply).mp hrel)
          invFun := fun qh ↦
            Quotient.liftOn' qh (fun h ↦ I.mkLeftHom (r.act g⁻¹ h)) fun h₁ h₂ hrel ↦ by
              change (r.act g⁻¹ h₁ : I.LeftQuotient) = (r.act g⁻¹ h₂ : I.LeftQuotient)
              rw [QuotientGroup.eq]
              exact I.quotientAct_well_defined (by simp)
                ((QuotientGroup.leftRel_apply).mp hrel)
          left_inv := fun qh ↦
            Quotient.inductionOn' qh fun h ↦ by
              change I.mkLeftHom (r.act g⁻¹ (r.act g h)) = I.mkLeftHom h
              rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
          right_inv := fun qh ↦
            Quotient.inductionOn' qh fun h ↦ by
              change I.mkLeftHom (r.act g (r.act g⁻¹ h)) = I.mkLeftHom h
              rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
          map_mul' := fun qh₁ qh₂ ↦
            Quotient.inductionOn₂' qh₁ qh₂ fun h₁ h₂ ↦ by
              change I.mkLeftHom (r.act g (h₁ * h₂)) =
                I.mkLeftHom (r.act g h₁) * I.mkLeftHom (r.act g h₂)
              rw [map_mul, map_mul] })
      fun g₁ g₂ grel ↦ by
        ext qh
        refine Quotient.inductionOn' qh fun h ↦ ?_
        change (r.act g₁ h : I.LeftQuotient) = (r.act g₂ h : I.LeftQuotient)
        rw [QuotientGroup.eq]
        exact I.quotientAct_well_defined ((QuotientGroup.leftRel_apply).mp grel)
          (by simp)
  map_one' := by
    ext qh
    refine Quotient.inductionOn' qh fun h ↦ ?_
    change I.mkLeftHom (r.act 1 h) = I.mkLeftHom h
    simp
  map_mul' qg₁ qg₂ := by
    ext qh
    refine Quotient.inductionOn₃' qg₁ qg₂ qh fun g₁ g₂ h ↦ ?_
    change I.mkLeftHom (r.act (g₁ * g₂) h) = I.mkLeftHom (r.act g₁ (r.act g₂ h))
    simp

/-- The descended relative Rota--Baxter operator $\overline{R} : H / K \to G / L$ given by
$\overline{R}(hK) = R(h)L$. -/
@[expose] def quotientOp (I : RelativeRotaBaxterIdeal r) (qh : I.LeftQuotient) : I.RightQuotient :=
  Quotient.liftOn' qh (fun h ↦ I.mkRightHom (r h)) fun h₁ h₂ hrel ↦ by
    change (r h₁ : I.RightQuotient) = (r h₂ : I.RightQuotient)
    rw [QuotientGroup.eq]
    exact I.quotientOp_well_defined ((QuotientGroup.leftRel_apply).mp hrel)

/-- The quotient relative Rota--Baxter group
$(H, G, \phi, R) / (K, L, \phi|, R|) = (H/K, G/L, \overline{\phi}, \overline{R})$. -/
@[expose] def Quotient (I : RelativeRotaBaxterIdeal r) :
    RelativeRotaBaxterGroup I.LeftQuotient I.RightQuotient where
  act := I.quotientAct
  toFun := I.quotientOp
  map_mul_act' qh₁ qh₂ :=
    Quotient.inductionOn₂' qh₁ qh₂ fun h₁ h₂ ↦ by
      change I.mkRightHom (r h₁) * I.mkRightHom (r h₂) =
        I.mkRightHom (r (h₁ * r.act (r h₁) h₂))
      rw [← map_mul, r.map_mul_act]

@[simp]
theorem quotient_apply_mk (I : RelativeRotaBaxterIdeal r) (h : H) :
    I.Quotient (I.mkLeftHom h) = I.mkRightHom (r h) :=
  rfl

@[simp]
theorem quotient_act_mk (I : RelativeRotaBaxterIdeal r) (g : G) (h : H) :
    I.Quotient.act (I.mkRightHom g) (I.mkLeftHom h) = I.mkLeftHom (r.act g h) :=
  rfl

/-- The canonical quotient homomorphism $(H, G, \phi, R) \to (H, G, \phi, R) / I$. -/
@[expose] def mkHom (I : RelativeRotaBaxterIdeal r) : RelativeRotaBaxterHom r I.Quotient where
  toLeftHom := I.mkLeftHom
  toRightHom := I.mkRightHom
  map_op' _ := rfl
  map_act' _ _ := rfl

/-- The canonical quotient homomorphism is an epimorphism. -/
theorem isEpimorphism_mkHom (I : RelativeRotaBaxterIdeal r) : I.mkHom.IsEpimorphism :=
  ⟨QuotientGroup.mk'_surjective _, QuotientGroup.mk'_surjective _⟩

/-- Universal quotient lifting property: any homomorphism $(\psi, \eta) : r \to r'$ whose kernel
contains $I$ factors uniquely through $I.\mathrm{Quotient}$. -/
@[expose] def liftHom {H' : Type u₁} {G' : Type v₁} [Group H'] [Group G']
    {r' : RelativeRotaBaxterGroup H' G'} (I : RelativeRotaBaxterIdeal r)
    (f : RelativeRotaBaxterHom r r')
    (hL : I.leftSubgroup ≤ f.toLeftHom.ker) (hR : I.rightSubgroup ≤ f.toRightHom.ker) :
    RelativeRotaBaxterHom I.Quotient r' where
  toLeftHom := QuotientGroup.lift I.leftSubgroup f.toLeftHom hL
  toRightHom := QuotientGroup.lift I.rightSubgroup f.toRightHom hR
  map_op' qh :=
    Quotient.inductionOn' qh fun h ↦ by
      change f.toRightHom (r h) = r' (f.toLeftHom h)
      exact f.map_op h
  map_act' qg qh :=
    Quotient.inductionOn₂' qg qh fun g h ↦ by
      change f.toLeftHom (r.act g h) = r'.act (f.toRightHom g) (f.toLeftHom h)
      exact f.map_act g h

@[simp]
theorem liftHom_comp_mkHom {H' : Type u₁} {G' : Type v₁} [Group H'] [Group G']
    {r' : RelativeRotaBaxterGroup H' G'} (I : RelativeRotaBaxterIdeal r)
    (f : RelativeRotaBaxterHom r r')
    (hL : I.leftSubgroup ≤ f.toLeftHom.ker) (hR : I.rightSubgroup ≤ f.toRightHom.ker) :
    (I.liftHom f hL hR).comp I.mkHom = f := by
  ext <;> rfl

end RelativeRotaBaxterIdeal

namespace RelativeRotaBaxterHom

section

variable {H₁ : Type u₁} {G₁ : Type v₁} {H₂ : Type u₂} {G₂ : Type v₂}
  [Group H₁] [Group G₁] [Group H₂] [Group G₂]
  {r₁ : RelativeRotaBaxterGroup H₁ G₁} {r₂ : RelativeRotaBaxterGroup H₂ G₂}

/-- The kernel $(\ker \psi, \ker \eta, \phi_1|, R_1|)$ of a homomorphism of relative Rota--Baxter
groups is an ideal of the domain. -/
@[expose] def kerIdeal (f : RelativeRotaBaxterHom r₁ r₂) : RelativeRotaBaxterIdeal r₁ :=
  RelativeRotaBaxterIdeal.mk' f.toLeftHom.ker f.toRightHom.ker
    (fun g k hk ↦ by
      rw [MonoidHom.mem_ker] at hk ⊢
      rw [f.map_act, hk, map_one])
    (fun k hk ↦ by
      rw [MonoidHom.mem_ker] at hk ⊢
      rw [f.map_op, hk, r₂.map_one])
    (fun h l hl ↦ by
      rw [MonoidHom.mem_ker] at hl ⊢
      rw [map_mul, map_inv, f.map_act, hl, map_one, MulAut.one_apply, mul_inv_cancel])

/-- The image $(\mathrm{im}\,\psi, \mathrm{im}\,\eta, \phi_2|, R_2|)$ of a homomorphism of
relative Rota--Baxter groups is a relative Rota--Baxter subgroup of the codomain. -/
@[expose] def rangeSubgroup (f : RelativeRotaBaxterHom r₁ r₂) : RelativeRotaBaxterSubgroup r₂ where
  leftSubgroup := f.toLeftHom.range
  rightSubgroup := f.toRightHom.range
  act_mem' := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact ⟨r₁.act g h, f.map_act g h⟩
  op_mem' := by
    rintro _ ⟨h, rfl⟩
    exact ⟨r₁ h, f.map_op h⟩

local instance instKerLeftNormal (f : RelativeRotaBaxterHom r₁ r₂) :
    f.kerIdeal.leftSubgroup.Normal :=
  f.kerIdeal.leftNormal

local instance instKerRightNormal (f : RelativeRotaBaxterHom r₁ r₂) :
    f.kerIdeal.rightSubgroup.Normal :=
  f.kerIdeal.rightNormal

/-- First isomorphism theorem: $(H_1, G_1, \phi_1, R_1) / \ker(\psi, \eta) \simeq
\mathrm{im}(\psi, \eta)$. -/
@[expose] noncomputable def quotientKerEquivRange (f : RelativeRotaBaxterHom r₁ r₂) :
    RelativeRotaBaxterEquiv f.kerIdeal.Quotient f.rangeSubgroup.toRelativeRotaBaxterGroup where
  toLeftEquiv := QuotientGroup.quotientKerEquivRange f.toLeftHom
  toRightEquiv := QuotientGroup.quotientKerEquivRange f.toRightHom
  map_op' qh :=
    Quotient.inductionOn' qh fun h ↦ by
      ext
      exact f.map_op h
  map_act' qg qh :=
    Quotient.inductionOn₂' qg qh fun g h ↦ by
      ext
      exact f.map_act g h

end

end RelativeRotaBaxterHom

namespace RelativeRotaBaxterGroup

section Center

variable {H : Type u} {G : Type v} [Group H] [Group G]

/-- The left component $\mathrm{Z}^\phi_R(H) = \mathrm{Z}(H) \cap \ker(\phi \circ R) \cap
\mathrm{Fix}(\phi)$ of the center of a relative Rota--Baxter group. -/
@[expose] def centerLeft (r : RelativeRotaBaxterGroup H G) : Subgroup H where
  carrier := {x : H | x ∈ Subgroup.center H ∧ r.act (r x) = 1 ∧ ∀ g : G, r.act g x = x}
  one_mem' := ⟨Subgroup.one_mem _, by simp, fun _ ↦ _root_.map_one _⟩
  mul_mem' {x y} hx hy := by
    refine ⟨Subgroup.mul_mem _ hx.1 hy.1, ?_, fun g ↦ by rw [_root_.map_mul, hx.2.2 g, hy.2.2 g]⟩
    have hxy : x * y = x * r.act (r x) y := by rw [hx.2.1, MulAut.one_apply]
    rw [hxy, ← r.map_mul_act, _root_.map_mul, hx.2.1, hy.2.1, one_mul]
  inv_mem' {x} hx := by
    refine ⟨Subgroup.inv_mem _ hx.1, ?_, fun g ↦ by rw [_root_.map_inv, hx.2.2 g]⟩
    have hinv : x⁻¹ = r.descendentInv x := by
      rw [descendentInv_def]
      have h1 : (r x)⁻¹ ∈ r.act.ker := Subgroup.inv_mem r.act.ker hx.2.1
      rw [MonoidHom.mem_ker] at h1
      rw [h1, MulAut.one_apply]
    rw [hinv, r.map_descendentInv, _root_.map_inv, hx.2.1, inv_one]

theorem mem_centerLeft_iff (r : RelativeRotaBaxterGroup H G) (x : H) :
    x ∈ r.centerLeft ↔ x ∈ Subgroup.center H ∧ r.act (r x) = 1 ∧ ∀ g : G, r.act g x = x := by
  change x ∈ r.centerLeft.carrier ↔ _
  rfl

/-- Normality of $\mathrm{Z}^\phi_R(H) \trianglelefteq H$. -/
instance instNormalCenterLeft (r : RelativeRotaBaxterGroup H G) : r.centerLeft.Normal where
  conj_mem x hx h := by
    rw [mem_centerLeft_iff] at hx ⊢
    have hcomm : h * x * h⁻¹ = x := by
      rw [(Subgroup.mem_center_iff.mp hx.1) h, mul_inv_cancel_right]
    rwa [hcomm]

/-- The center $\mathrm{Z}(H, G, \phi, R) = (\mathrm{Z}^\phi_R(H), \ker \phi, \phi|, R|)$ is an
ideal of $(H, G, \phi, R)$. -/
@[expose] def centerIdeal (r : RelativeRotaBaxterGroup H G) : RelativeRotaBaxterIdeal r :=
  RelativeRotaBaxterIdeal.mk' r.centerLeft r.act.ker
    (fun g x hx ↦ by
      rw [mem_centerLeft_iff] at hx ⊢
      rw [hx.2.2 g]
      exact hx)
    (fun x hx ↦ by
      rw [mem_centerLeft_iff] at hx
      exact hx.2.1)
    (fun h l hl ↦ by
      rw [MonoidHom.mem_ker] at hl
      rw [hl, MulAut.one_apply, mul_inv_cancel]
      exact r.centerLeft.one_mem)

/-- The induced relative Rota--Baxter group structure on $\mathrm{Z}(H, G, \phi, R)$ is trivial. -/
theorem isTrivial_centerIdeal (r : RelativeRotaBaxterGroup H G) :
    r.centerIdeal.toRelativeRotaBaxterGroup.IsTrivial := by
  rw [isTrivial_iff]
  intro l x
  ext
  have hl : r.act l.1 = 1 := l.2
  change r.act l.1 x.1 = x.1
  rw [hl, MulAut.one_apply]

/-- For $(G, G, \mathrm{conj}, (\cdot)^{-1})$, the left center $\mathrm{Z}^\phi_R(G)$ coincides
with the ordinary group center $\mathrm{Z}(G)$. -/
theorem centerLeft_conjInv (G' : Type*) [Group G'] :
    (conjInv G').centerLeft = Subgroup.center G' := by
  ext x
  simp only [mem_centerLeft_iff, conjInv_apply, conjInv_act_apply, Subgroup.mem_center_iff]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_, fun g ↦ ?_⟩⟩
  · ext y
    rw [MulAut.one_apply, conjInv_act_apply, inv_inv]
    have hcomm := hx y
    calc
      x⁻¹ * y * x = x⁻¹ * (y * x) := by group
      _ = x⁻¹ * (x * y) := by rw [← hcomm]
      _ = y := inv_mul_cancel_left x y
  · rw [hx g, mul_inv_cancel_right]

end Center

end RelativeRotaBaxterGroup

end PaperLib.GroupWithAction
