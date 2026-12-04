module

public import PaperLib.Geometry.Incidence.CosetGeometry.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Coset Residues, C-Groups, and Tits's Hypertope Characterization

This module develops residue coset geometries and characterizations of thinness and residual
connectivity for flag-transitive coset geometries, defines C-groups `(G, (ρ_i)_{i ∈ I})`,
constructs their coset geometries `Γ(G; (G_{I \ {i}})_{i ∈ I})`, and proves Tits's
characterization that the coset geometry of a C-group is a regular hypertope if and only if
`G` satisfies the double-coset intersection law `SatisfiesFT`.

## Main declarations

* `CosetGeometry.residue`, `CosetGeometry.residueEquiv`: the residue coset geometry `β_J` over
  `B_J` and its canonical isomorphism with `β.toIncidenceGeometry.residue (β.baseFlag J)`.
* `CosetGeometry.isThin_iff_relIndex_eq_two`: characterization of thinness via
  `[B_{I \ {i}} : B_I] = 2`.
* `CosetGeometry.isResiduallyConnected_iff_iSup_subParabolic`: characterization of residual
  connectivity via `B_J = ⨆ k ∉ J, B_{J ∪ {k}}`.
* `CGroup`, `CGroup.parabolic`, `CGroup.toCosetGeometry`: C-groups `(G, (ρ_i)_{i ∈ I})`, standard
  parabolic subgroups `G_J`, and the attached coset geometry.
* `CGroup.SatisfiesFT`, `CGroup.isRegularHypertope_iff`: Tits's flag-transitivity condition
  `G_J G_K ∩ G_L G_K = G_{J ∩ L} G_K` and hypertope equivalence.

## Source correspondence

* Coset residues (`prop:cg-coset-residues`): `CosetGeometry.residue`, `CosetGeometry.residueEquiv`,
  `CosetGeometry.isThin_iff_relIndex_eq_two`,
  `CosetGeometry.isResiduallyConnected_iff_iSup_subParabolic`.
* C-groups and regular hypertopes (`def:cg-cgroup`, `thm:cg-cgroup-hypertope`): `CGroup`,
  `CGroup.parabolic`, `CGroup.toCosetGeometry`, `CGroup.SatisfiesFT`,
  `CGroup.isFlagTransitive_toCosetGeometry_iff`, `CGroup.isThin_toCosetGeometry`,
  `CGroup.isResiduallyConnected_toCosetGeometry`, `CGroup.isRegularHypertope_iff`.
-/

public section

open scoped Pointwise

namespace PaperLib.DiagramGeometry

section CosetResidues

namespace CosetGeometry

variable {B : Type*} [Group B] {I : Type*} (β : CosetGeometry B I)

/-- The **residue coset geometry** `β_J` of a coset geometry `β` at type set `J : Set I`, over
`β.subParabolic J` with types `{k : I // k ∉ J}`. -/
@[expose] def residue (J : Set I) : CosetGeometry (β.subParabolic J) {k : I // k ∉ J} where
  parabolic k := (β.parabolic k.1).subgroupOf (β.subParabolic J)

/-- Parabolic subgroups of `β.residue J`. -/
@[simp] theorem residue_parabolic (J : Set I) (k : {k : I // k ∉ J}) :
    (β.residue J).parabolic k = (β.parabolic k.1).subgroupOf (β.subParabolic J) := rfl

/-- Membership characterization in `(β.residue J).parabolic k`. -/
theorem mem_residue_parabolic_iff (J : Set I) (k : {k : I // k ∉ J})
    (h : β.subParabolic J) :
    h ∈ (β.residue J).parabolic k ↔ (h : B) ∈ β.parabolic k.1 := Iff.rfl

/-- Canonical equivalence between `(β.residue J).toIncidenceGeometry` and
`β.toIncidenceGeometry.residue (β.baseFlag J)` when `β` is flag-transitive
(`prop:cg-coset-residues`). -/
@[expose] noncomputable def residueEquiv (hft : β.IsFlagTransitive) (J : Set I) :
    (β.residue J).toIncidenceGeometry.Equiv (β.toIncidenceGeometry.residue (β.baseFlag J)) := by
  classical
  have hcoset : ∀ (k : {k : I // k ∉ J}) (h₁ h₂ : β.subParabolic J),
      (h₁ : β.subParabolic J ⧸ (β.residue J).parabolic k) = h₂ ↔
        ((h₁ : B) : B ⧸ β.parabolic k.1) = (h₂ : B) := fun k h₁ h₂ ↦ by
    rw [QuotientGroup.eq, QuotientGroup.eq]
    rfl
  have hmem : ∀ (k : {k : I // k ∉ J}) (h : β.subParabolic J),
      (⟨k.1, ((h : B) : B ⧸ β.parabolic k.1)⟩ : β.Element) ∉ β.baseFlag J ∧
        ∀ y ∈ β.baseFlag J,
          β.toIncidenceGeometry.inc ⟨k.1, ((h : B) : B ⧸ β.parabolic k.1)⟩ y := by
    intro k h
    refine ⟨fun hx ↦ k.2 hx.1, fun y hy ↦ ?_⟩
    refine ⟨(h : B), rfl, ?_⟩
    rw [hy.2, mk_eq_one_iff]
    exact (β.mem_subParabolic_iff.mp h.2) y.1 hy.1
  have hrep : ∀ z : (β.toIncidenceGeometry.residue (β.baseFlag J)).Element,
      ∃ h : β.subParabolic J, ((h : B) : B ⧸ β.parabolic z.1.1) = z.1.2 := by
    rintro ⟨⟨k, c⟩, _, hk_inc⟩
    have hflag : β.toIncidenceGeometry.IsFlag (insert ⟨k, c⟩ (β.baseFlag J)) :=
      IncidenceGeometry.isFlag_insert.mpr ⟨β.isFlag_baseFlag J, hk_inc⟩
    obtain ⟨b, hb⟩ := hft _ hflag
    have hbJ : b ∈ β.subParabolic J := by
      rw [mem_subParabolic_iff]
      intro i hiJ
      have hbi := hb ⟨i, ((1 : B) : B ⧸ β.parabolic i)⟩
        (Set.mem_insert_of_mem _ ⟨hiJ, rfl⟩)
      rw [← mk_eq_one_iff]
      exact (eq_of_heq (Sigma.ext_iff.mp hbi).2).symm
    have hbc := eq_of_heq (Sigma.ext_iff.mp (hb ⟨k, c⟩ (Set.mem_insert _ _))).2
    exact ⟨⟨b, hbJ⟩, hbc.symm⟩
  let toFun : (β.residue J).Element → (β.toIncidenceGeometry.residue (β.baseFlag J)).Element :=
    fun ⟨k, q⟩ ↦ Quotient.liftOn q
      (fun h ↦ ⟨⟨k.1, ((h : B) : B ⧸ β.parabolic k.1)⟩, hmem k h⟩)
      fun h₁ h₂ hab ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq
        ((hcoset k h₁ h₂).mp (Quotient.sound hab))))
  let invFun : (β.toIncidenceGeometry.residue (β.baseFlag J)).Element → (β.residue J).Element :=
    fun z ↦ ⟨⟨z.1.1, fun hzJ ↦ z.2.1 ⟨hzJ, by
      obtain ⟨h, hh⟩ := hrep z
      rw [← hh, mk_eq_one_iff]
      exact (β.mem_subParabolic_iff.mp h.2) z.1.1 hzJ⟩⟩,
      ((hrep z).choose : β.subParabolic J ⧸ (β.residue J).parabolic _)⟩
  have hsigma : ∀ {k₁ k₂ : {k : I // k ∉ J}} (hk : k₁ = k₂)
      (h₁ : β.subParabolic J) (h₂ : β.subParabolic J),
      ((h₁ : B) : B ⧸ β.parabolic k₂.1) = (h₂ : B) →
        (⟨k₁, (h₁ : β.subParabolic J ⧸ (β.residue J).parabolic k₁)⟩ : (β.residue J).Element) =
          ⟨k₂, (h₂ : β.subParabolic J ⧸ (β.residue J).parabolic k₂)⟩ := by
    rintro k₁ k₂ rfl h₁ h₂ hh
    exact Sigma.ext rfl (heq_of_eq ((hcoset k₁ h₁ h₂).mpr hh))
  refine
    { toEquiv :=
        { toFun := toFun
          invFun := invFun
          left_inv := fun ⟨k, q⟩ ↦ Quotient.inductionOn' q fun h ↦
            hsigma rfl _ h (hrep (toFun ⟨k, h⟩)).choose_spec
          right_inv := fun z ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (hrep z).choose_spec)) }
      typeEquiv :=
        { toFun := fun ⟨k, hk⟩ ↦ ⟨k, fun h ↦ hk (β.type_image_baseFlag J ▸ h)⟩
          invFun := fun ⟨k, hk⟩ ↦ ⟨k, fun h ↦ hk ((β.type_image_baseFlag J).symm ▸ h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      type_apply := fun ⟨k, q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl
      inc_iff := fun {x y} ↦ by
        rcases x with ⟨k₁, q₁⟩
        rcases y with ⟨k₂, q₂⟩
        induction q₁ using Quotient.inductionOn' with
        | _ h₁ =>
          induction q₂ using Quotient.inductionOn' with
          | _ h₂ =>
            rw [IncidenceGeometry.residue_inc_iff]
            refine (toIncidenceGeometry_inc_mk_iff β k₁.1 k₂.1 h₁ h₂).trans
              (Iff.trans ?_ (toIncidenceGeometry_inc_mk_iff (β.residue J) k₁ k₂ h₁ h₂).symm)
            constructor
            · rintro ⟨b₁, hb₁, b₂, hb₂, hbb⟩
              have hxJ : (h₁ : B)⁻¹ * (h₂ : B) ∈ β.subParabolic J :=
                (β.subParabolic J).mul_mem ((β.subParabolic J).inv_mem h₁.2) h₂.2
              have hcalc : ((h₁ : B)⁻¹ * (h₂ : B)) * b₂⁻¹ = b₁ := by
                calc
                  ((h₁ : B)⁻¹ * (h₂ : B)) * b₂⁻¹ = (b₁ * b₂) * b₂⁻¹ := by rw [← hbb]
                  _ = b₁ := mul_inv_cancel_right b₁ b₂
              have hb1_inter : b₁ ∈ ((β.subParabolic J : Set B) * β.parabolic k₂.1) ∩
                  ((β.parabolic k₁.1 : Set B) * β.parabolic k₂.1) := by
                refine ⟨?_, ⟨b₁, hb₁, 1, (β.parabolic k₂.1).one_mem, mul_one b₁⟩⟩
                exact ⟨(h₁ : B)⁻¹ * (h₂ : B), hxJ, b₂⁻¹, (β.parabolic k₂.1).inv_mem hb₂, hcalc⟩
              have hft_sub := β.isFlagTransitive_mp hft J {k₂.1} {k₁.1}
              simp only [subParabolic_singleton] at hft_sub
              rw [hft_sub] at hb1_inter
              obtain ⟨u, ⟨huJ, huk₁⟩, v, hvk₂, huv⟩ := hb1_inter
              refine ⟨⟨u, huJ⟩, huk₁, ⟨u⁻¹ * ((h₁ : B)⁻¹ * (h₂ : B)),
                (β.subParabolic J).mul_mem ((β.subParabolic J).inv_mem huJ) hxJ⟩, ?_, ?_⟩
              · change u⁻¹ * ((h₁ : B)⁻¹ * (h₂ : B)) ∈ β.parabolic k₂.1
                have hprod : u⁻¹ * ((h₁ : B)⁻¹ * (h₂ : B)) = v * b₂ := by
                  have h1 : (h₁ : B)⁻¹ * (h₂ : B) = u * v * b₂ := by rw [← hbb, ← huv]
                  rw [h1]
                  group
                rw [hprod]
                exact (β.parabolic k₂.1).mul_mem hvk₂ hb₂
              · ext
                simp
            · rintro ⟨u, hu, v, hv, huv⟩
              exact ⟨(u : B), hu, (v : B), hv, congrArg Subtype.val huv⟩ }

/-- Evaluation of `β.residueEquiv hft J` on coset representatives. -/
theorem residueEquiv_apply (hft : β.IsFlagTransitive) (J : Set I)
    (k : {k : I // k ∉ J}) (h : β.subParabolic J) :
    ((β.residueEquiv hft J ⟨k, (h : β.subParabolic J ⧸ (β.residue J).parabolic k)⟩).1 :
      β.Element) = ⟨k.1, ((h : B) : B ⧸ β.parabolic k.1)⟩ := rfl

private lemma baseFlag_compl_isPanel (i : I) :
    β.toIncidenceGeometry.IsPanel (β.baseFlag {i}ᶜ) := by
  rw [IncidenceGeometry.isPanel_iff]
  exact ⟨β.isFlag_baseFlag {i}ᶜ, i, β.type_image_baseFlag {i}ᶜ⟩

private noncomputable def chamberSupersetBaseFlagComplEquiv (hft : β.IsFlagTransitive) (i : I) :
    ((β.subParabolic {i}ᶜ) ⧸ (β.parabolic i).subgroupOf (β.subParabolic {i}ᶜ)) ≃
      {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧ β.baseFlag {i}ᶜ ⊆ C} := by
  classical
  have hchamber : ∀ h : β.subParabolic {i}ᶜ,
      β.toIncidenceGeometry.IsChamber
        (insert ⟨i, ((h : B) : B ⧸ β.parabolic i)⟩ (β.baseFlag {i}ᶜ)) := by
    intro h
    rw [IncidenceGeometry.isChamber_iff]
    refine ⟨IncidenceGeometry.isFlag_insert.mpr ⟨β.isFlag_baseFlag {i}ᶜ, fun y hy ↦ ?_⟩, ?_⟩
    · refine ⟨(h : B), rfl, ?_⟩
      rw [hy.2, mk_eq_one_iff]
      exact (β.mem_subParabolic_iff.mp h.2) y.1 hy.1
    · rw [Set.image_insert_eq, toIncidenceGeometry_type, β.type_image_baseFlag {i}ᶜ]
      ext j
      by_cases hj : j = i <;> simp [hj]
  have hrep : ∀ C : {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧ β.baseFlag {i}ᶜ ⊆ C},
      ∃ h : β.subParabolic {i}ᶜ,
        C.1 = insert ⟨i, ((h : B) : B ⧸ β.parabolic i)⟩ (β.baseFlag {i}ᶜ) := by
    rintro ⟨C, hC, hsub⟩
    obtain ⟨b, hb⟩ := hft C hC.isFlag
    have hb_compl : b ∈ β.subParabolic {i}ᶜ := by
      rw [mem_subParabolic_iff]
      intro j hj
      have hbj := hb ⟨j, ((1 : B) : B ⧸ β.parabolic j)⟩ (hsub ⟨hj, rfl⟩)
      rw [← mk_eq_one_iff]
      exact (eq_of_heq (Sigma.ext_iff.mp hbj).2).symm
    refine ⟨⟨b, hb_compl⟩, Set.Subset.antisymm (fun x hxC ↦ ?_) ?_⟩
    · rcases eq_or_ne x.1 i with hxi | hne
      · left
        have hbx := hb x hxC
        rcases x with ⟨j, c⟩
        dsimp at hxi hbx ⊢
        subst hxi
        exact hbx
      · right
        have hbx := hb x hxC
        have hx_base : ⟨x.1, ((1 : B) : B ⧸ β.parabolic x.1)⟩ ∈ β.baseFlag {i}ᶜ := ⟨hne, rfl⟩
        have hbx0 := hb _ (hsub hx_base)
        exact ⟨hne, (eq_of_heq (Sigma.ext_iff.mp hbx).2).trans
          (eq_of_heq (Sigma.ext_iff.mp hbx0).2).symm⟩
    · obtain ⟨⟨j, c⟩, hjC, rfl⟩ := hC.exists_mem_type i
      have hbj := hb ⟨j, c⟩ hjC
      exact Set.insert_subset (hbj ▸ hjC) hsub
  let P₀ : Subgroup (β.subParabolic {i}ᶜ) := (β.parabolic i).subgroupOf (β.subParabolic {i}ᶜ)
  let toFun : ((β.subParabolic {i}ᶜ) ⧸ P₀) →
      {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧ β.baseFlag {i}ᶜ ⊆ C} :=
    fun q ↦ Quotient.liftOn q
      (fun h ↦ ⟨insert ⟨i, ((h : B) : B ⧸ β.parabolic i)⟩ (β.baseFlag {i}ᶜ),
        hchamber h, Set.subset_insert _ _⟩)
      fun h₁ h₂ hab ↦ by
        have hq : (h₁ : β.subParabolic {i}ᶜ ⧸ P₀) = (h₂ : β.subParabolic {i}ᶜ ⧸ P₀) :=
          Quotient.sound hab
        have hmem : h₁⁻¹ * h₂ ∈ P₀ := QuotientGroup.eq.mp hq
        have heq : ((h₁ : B) : B ⧸ β.parabolic i) = (h₂ : B) := QuotientGroup.eq.mpr hmem
        exact Subtype.ext (congrArg (fun c : B ⧸ β.parabolic i ↦
          insert ⟨i, c⟩ (β.baseFlag {i}ᶜ)) heq)
  let invFun : {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧ β.baseFlag {i}ᶜ ⊆ C} →
      ((β.subParabolic {i}ᶜ) ⧸ P₀) :=
    fun C ↦ ((hrep C).choose : (β.subParabolic {i}ᶜ) ⧸ P₀)
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun q ↦ Quotient.inductionOn' q fun h ↦ by
        have hCeq := (hrep (toFun h)).choose_spec
        have hmem : (⟨i, ((h : B) : B ⧸ β.parabolic i)⟩ : β.Element) ∈ (toFun h).1 :=
          Set.mem_insert _ _
        rw [hCeq] at hmem
        rcases Set.mem_insert_iff.mp hmem with h0 | h0
        · have hcos : ((h : B) : B ⧸ β.parabolic i) = ((hrep (toFun h)).choose : B) :=
            eq_of_heq (Sigma.ext_iff.mp h0).2
          have hmemP : (hrep (toFun h)).choose⁻¹ * h ∈ P₀ := by
            change ((hrep (toFun h)).choose : B)⁻¹ * (h : B) ∈ β.parabolic i
            exact QuotientGroup.eq.mp hcos.symm
          exact QuotientGroup.eq.mpr hmemP
        · exact False.elim (h0.1 rfl)
      right_inv := fun C ↦ Subtype.ext (hrep C).choose_spec.symm }

/-- A flag-transitive coset geometry `β` is thin if and only if `[B_{I \ {i}} : B_I] = 2` for
every type `i : I` (`prop:cg-coset-residues`(3)). -/
theorem isThin_iff_relIndex_eq_two (hft : β.IsFlagTransitive) :
    β.toIncidenceGeometry.IsThin ↔
      ∀ i : I, (β.parabolic i).relIndex (β.subParabolic {i}ᶜ) = 2 := by
  rw [IncidenceGeometry.isThin_iff]
  constructor
  · intro hthin i
    have hcard := hthin (β.baseFlag {i}ᶜ) (CosetGeometry.baseFlag_compl_isPanel β i)
    have hnat : Nat.card {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧
        β.baseFlag {i}ᶜ ⊆ C} = 2 := by
      rw [Nat.card_coe_set_eq, Set.ncard_def, hcard]
      rfl
    have hq := Nat.card_congr (CosetGeometry.chamberSupersetBaseFlagComplEquiv β hft i)
    rw [hnat] at hq
    rw [Subgroup.relIndex, Subgroup.index]
    exact hq
  · intro hidx P hP
    rw [IncidenceGeometry.isPanel_iff] at hP
    rcases hP with ⟨hP_flag, i, hPi⟩
    obtain ⟨b, hb⟩ := (β.isFlagTransitive_iff_forall_type_flag).mp hft {i}ᶜ P hP_flag hPi
    have heq_set : {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧ β.baseFlag {i}ᶜ ⊆ C} ≃
        {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧ P ⊆ C} :=
      { toFun := fun C ↦ ⟨β.leftActionHom b '' C.1,
          (β.leftActionHom b).isChamber_image.mpr C.2.1,
          hb ▸ Set.image_mono C.2.2⟩
        invFun := fun C ↦ ⟨(β.leftActionHom b).toEquiv.symm '' C.1, by
          have himg : (β.leftActionHom b).toEquiv.symm '' C.1 =
              ((β.leftActionHom b)⁻¹ : β.toIncidenceGeometry.Aut) '' C.1 := rfl
          rw [himg]
          exact (β.leftActionHom b)⁻¹.isChamber_image.mpr C.2.1,
          fun x hx ↦ ⟨β.leftActionHom b x, C.2.2 (hb ▸ ⟨x, hx, rfl⟩),
            (β.leftActionHom b).toEquiv.symm_apply_apply x⟩⟩
        left_inv := fun C ↦ Subtype.ext (by
          ext x
          exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hyx⟩ ↦ by
            have h1 : (β.leftActionHom b).toEquiv.symm (β.leftActionHom b z) = z :=
              (β.leftActionHom b).toEquiv.symm_apply_apply z
            rw [hyz, hyx] at h1
            exact h1 ▸ hz,
            fun hx ↦ ⟨β.leftActionHom b x, ⟨x, hx, rfl⟩,
              (β.leftActionHom b).toEquiv.symm_apply_apply x⟩⟩)
        right_inv := fun C ↦ Subtype.ext (by
          ext y
          exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ by
            have h1 : β.leftActionHom b ((β.leftActionHom b).toEquiv.symm z) = z :=
              (β.leftActionHom b).toEquiv.apply_symm_apply z
            rw [hzx, hxy] at h1
            exact h1 ▸ hz,
            fun hy ↦ ⟨(β.leftActionHom b).toEquiv.symm y, ⟨y, hy, rfl⟩,
              (β.leftActionHom b).toEquiv.apply_symm_apply y⟩⟩) }
    have hnat : Nat.card ((β.subParabolic {i}ᶜ) ⧸
        (β.parabolic i).subgroupOf (β.subParabolic {i}ᶜ)) = 2 := by
      have hi := hidx i
      rwa [Subgroup.relIndex, Subgroup.index] at hi
    have hnat_set :
        Nat.card {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧ P ⊆ C} = 2 := by
      rw [← Nat.card_congr heq_set,
        ← Nat.card_congr (CosetGeometry.chamberSupersetBaseFlagComplEquiv β hft i)]
      exact hnat
    have hfin_set : Finite {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧ P ⊆ C} :=
      Nat.finite_of_card_ne_zero (hnat_set ▸ by decide)
    let e := (@Finite.equivFinOfCardEq _ hfin_set 2 hnat_set).symm
    have hpair : {C : Set β.Element | β.toIncidenceGeometry.IsChamber C ∧ P ⊆ C} =
        {(e 0).1, (e 1).1} := by
      ext C
      constructor
      · intro hC
        generalize hz : e.symm ⟨C, hC⟩ = z
        have h01 : z = 0 ∨ z = 1 := by fin_cases z <;> simp
        rcases h01 with rfl | rfl
        · exact Or.inl (congrArg Subtype.val (e.symm_apply_eq.mp hz))
        · exact Or.inr (congrArg Subtype.val (e.symm_apply_eq.mp hz))
      · rintro (rfl | rfl) <;> exact (e _).2
    have hne01 : (e 0).1 ≠ (e 1).1 :=
      fun h ↦ absurd (e.injective (Subtype.ext h)) (by decide)
    rw [hpair, Set.encard_pair hne01]

private lemma coe_quotient_eq_one_iff {H : Type*} [Group H] (S : Subgroup H) (x : H) :
    (x : H ⧸ S) = ((1 : H) : H ⧸ S) ↔ x ∈ S := by
  rw [QuotientGroup.eq, mul_one, S.inv_mem_iff]

private def reachSubgroup {H : Type*} [Group H] {M : Type*} (γ : CosetGeometry H M) :
    Subgroup H where
  carrier := {x : H | ∀ m : M,
    γ.toIncidenceGeometry.incidenceGraph.Reachable
      ⟨m, ((1 : H) : H ⧸ γ.parabolic m)⟩ ⟨m, (x : H ⧸ γ.parabolic m)⟩}
  one_mem' _ := SimpleGraph.Reachable.refl _
  mul_mem' {x y} hx hy m := by
    let f : γ.toIncidenceGeometry.incidenceGraph →g γ.toIncidenceGeometry.incidenceGraph :=
      ⟨γ.leftActionHom x, fun hpq ↦
        ⟨(γ.leftActionHom x).toEquiv.injective.ne hpq.1, (γ.leftActionHom x).inc_iff.mpr hpq.2⟩⟩
    have hstep := (hy m).map f
    change γ.toIncidenceGeometry.incidenceGraph.Reachable
      ⟨m, (x * (1 : H) : H ⧸ γ.parabolic m)⟩ ⟨m, (x * y : H ⧸ γ.parabolic m)⟩ at hstep
    rw [mul_one] at hstep
    exact (hx m).trans hstep
  inv_mem' {x} hx m := by
    let f : γ.toIncidenceGeometry.incidenceGraph →g γ.toIncidenceGeometry.incidenceGraph :=
      ⟨γ.leftActionHom x⁻¹, fun hpq ↦
        ⟨(γ.leftActionHom x⁻¹).toEquiv.injective.ne hpq.1,
          (γ.leftActionHom x⁻¹).inc_iff.mpr hpq.2⟩⟩
    have hstep := (hx m).map f
    change γ.toIncidenceGeometry.incidenceGraph.Reachable
      ⟨m, (x⁻¹ * (1 : H) : H ⧸ γ.parabolic m)⟩ ⟨m, (x⁻¹ * x : H ⧸ γ.parabolic m)⟩ at hstep
    rw [mul_one, inv_mul_cancel] at hstep
    exact hstep.symm

private theorem preconnected_iff_iSup_eq_top {H : Type*} [Group H] {M : Type*}
    (γ : CosetGeometry H M) (hnt : Nontrivial M) :
    γ.toIncidenceGeometry.incidenceGraph.Preconnected ↔ ⊤ = ⨆ m : M, γ.parabolic m := by
  set K : Subgroup H := ⨆ m : M, γ.parabolic m
  constructor
  · intro hpre
    rw [eq_comm, Subgroup.eq_top_iff']
    intro h
    obtain ⟨m₀⟩ := (inferInstance : Nonempty M)
    obtain ⟨w⟩ := hpre ⟨m₀, ((1 : H) : H ⧸ γ.parabolic m₀)⟩ ⟨m₀, (h : H ⧸ γ.parabolic m₀)⟩
    have hcoset : ∀ {u v : γ.Element} (p : γ.toIncidenceGeometry.incidenceGraph.Walk u v),
        ∀ g₁ g₂ : H, (g₁ : H ⧸ γ.parabolic u.1) = u.2 → (g₂ : H ⧸ γ.parabolic v.1) = v.2 →
          (g₁ : H ⧸ K) = (g₂ : H ⧸ K) := by
      intro u v p
      induction p with
      | nil =>
        intro g₁ g₂ hg₁ hg₂
        have heq := QuotientGroup.eq.mp (hg₁.trans hg₂.symm)
        exact QuotientGroup.eq.mpr (le_iSup γ.parabolic _ heq)
      | @cons u v w hadj p ih =>
        intro g₁ g₂ hg₁ hg₂
        rcases hadj with ⟨_, b, hbu, hbv⟩
        have h1b : (g₁ : H ⧸ K) = (b : H ⧸ K) :=
          QuotientGroup.eq.mpr (le_iSup γ.parabolic u.1 (QuotientGroup.eq.mp (hg₁.trans hbu.symm)))
        exact h1b.trans (ih b g₂ hbv hg₂)
    exact (CosetGeometry.coe_quotient_eq_one_iff K h).mp (hcoset w 1 h rfl rfl).symm
  · intro htop u v
    have hle : K ≤ CosetGeometry.reachSubgroup γ := by
      refine iSup_le fun m' x hx m ↦ ?_
      rcases eq_or_ne m m' with rfl | hne
      · have hq : (x : H ⧸ γ.parabolic m) = ((1 : H) : H ⧸ γ.parabolic m) :=
          (CosetGeometry.coe_quotient_eq_one_iff (γ.parabolic m) x).mpr hx
        exact (congrArg
          (fun q : H ⧸ γ.parabolic m ↦ γ.toIncidenceGeometry.incidenceGraph.Reachable
            ⟨m, ((1 : H) : H ⧸ γ.parabolic m)⟩ ⟨m, q⟩) hq).mpr
          (SimpleGraph.Reachable.refl _)
      · have hadj₁ : γ.toIncidenceGeometry.incidenceGraph.Adj
            ⟨m, ((1 : H) : H ⧸ γ.parabolic m)⟩ ⟨m', ((1 : H) : H ⧸ γ.parabolic m')⟩ :=
          ⟨fun h ↦ hne (congrArg Sigma.fst h), ⟨1, rfl, rfl⟩⟩
        have hadj₂ : γ.toIncidenceGeometry.incidenceGraph.Adj
            ⟨m', ((1 : H) : H ⧸ γ.parabolic m')⟩ ⟨m, (x : H ⧸ γ.parabolic m)⟩ :=
          ⟨fun h ↦ hne (congrArg Sigma.fst h).symm,
            ⟨x, (CosetGeometry.coe_quotient_eq_one_iff (γ.parabolic m') x).mpr hx, rfl⟩⟩
        exact hadj₁.reachable.trans hadj₂.reachable
    have hall : ∀ (m : M) (g : H),
        γ.toIncidenceGeometry.incidenceGraph.Reachable
          ⟨m, ((1 : H) : H ⧸ γ.parabolic m)⟩ ⟨m, (g : H ⧸ γ.parabolic m)⟩ := fun m g ↦
      hle (htop.symm ▸ Subgroup.mem_top g) m
    rcases u with ⟨m₁, q₁⟩
    rcases v with ⟨m₂, q₂⟩
    induction q₁ using Quotient.inductionOn' with
    | _ g₁ =>
      induction q₂ using Quotient.inductionOn' with
      | _ g₂ =>
        have h1 : γ.toIncidenceGeometry.incidenceGraph.Reachable
            ⟨m₁, ((1 : H) : H ⧸ γ.parabolic m₁)⟩ ⟨m₂, ((1 : H) : H ⧸ γ.parabolic m₂)⟩ := by
          rcases eq_or_ne m₁ m₂ with hEq | hne
          · rw [hEq]
          · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hne (congrArg Sigma.fst h), ⟨1, rfl, rfl⟩⟩
        exact (hall m₁ g₁).symm.trans (h1.trans (hall m₂ g₂))

/-- A flag-transitive coset geometry `β` is residually connected if and only if for every
`J : Set I` with `|I \ J| ≥ 2`, `B_J = ⨆ k ∉ J, B_{J ∪ {k}}` (`prop:cg-coset-residues`(4)). -/
theorem isResiduallyConnected_iff_iSup_subParabolic (hft : β.IsFlagTransitive) :
    β.toIncidenceGeometry.IsResiduallyConnected ↔
      ∀ J : Set I, Nontrivial {k : I // k ∉ J} →
        β.subParabolic J = ⨆ k : {k : I // k ∉ J}, β.subParabolic (insert k.1 J) := by
  rw [IncidenceGeometry.isResiduallyConnected_iff]
  constructor
  · intro hrc J hnt
    have hpre := (hrc (β.baseFlag J) (β.isFlag_baseFlag J)).2
      (β.residueEquiv hft J).typeEquiv.injective.nontrivial
    have hres_pre : (β.residue J).toIncidenceGeometry.incidenceGraph.Preconnected := by
      intro u v
      obtain ⟨w⟩ := hpre (β.residueEquiv hft J u) (β.residueEquiv hft J v)
      exact ⟨(w.map (β.residueEquiv hft J).symm.incidenceGraphIso.toHom).copy
        ((β.residueEquiv hft J).toEquiv.symm_apply_apply u)
        ((β.residueEquiv hft J).toEquiv.symm_apply_apply v)⟩
    have htop := (CosetGeometry.preconnected_iff_iSup_eq_top (β.residue J) hnt).mp hres_pre
    refine le_antisymm (fun b hb ↦ ?_) (iSup_le fun k ↦ β.subParabolic_mono (Set.subset_insert _ _))
    have hle : (⨆ k : {k : I // k ∉ J}, (β.residue J).parabolic k) ≤
        Subgroup.comap (β.subParabolic J).subtype
          (⨆ k : {k : I // k ∉ J}, β.subParabolic (insert k.1 J)) := by
      refine iSup_le fun k x hx ↦ ?_
      refine le_iSup (fun k : {k : I // k ∉ J} ↦ β.subParabolic (insert k.1 J)) k ?_
      rw [subParabolic_insert]
      exact ⟨hx, x.2⟩
    exact hle (htop.symm ▸ Subgroup.mem_top (⟨b, hb⟩ : β.subParabolic J))
  · intro hsup F hF
    refine ⟨fun ⟨⟨i, hi⟩⟩ ↦ ?_, fun hnt ↦ ?_⟩
    · obtain ⟨b, hb⟩ := hft F hF
      refine ⟨⟨⟨i, (b : B ⧸ β.parabolic i)⟩, ⟨fun hiF ↦ hi ⟨_, hiF, rfl⟩, fun y hyF ↦ ?_⟩⟩⟩
      exact ⟨b, rfl, (eq_of_heq (Sigma.ext_iff.mp (hb y hyF)).2).symm⟩
    · set J : Set I := β.toIncidenceGeometry.type '' F
      obtain ⟨b, hb⟩ := (β.isFlagTransitive_iff_forall_type_flag).mp hft J F hF rfl
      have hntJ : Nontrivial {k : I // k ∉ J} := hnt
      have htop : (⊤ : Subgroup (β.subParabolic J)) =
          ⨆ k : {k : I // k ∉ J}, (β.residue J).parabolic k := by
        rw [eq_comm, Subgroup.eq_top_iff']
        rintro ⟨x, hx⟩
        have hle : (⨆ k : {k : I // k ∉ J}, β.subParabolic (insert k.1 J)) ≤
            Subgroup.map (β.subParabolic J).subtype
              (⨆ k : {k : I // k ∉ J}, (β.residue J).parabolic k) := by
          refine iSup_le fun k y hy ↦ ?_
          rw [subParabolic_insert] at hy
          exact ⟨⟨y, hy.2⟩, le_iSup (β.residue J).parabolic k hy.1, rfl⟩
        obtain ⟨⟨y, hy⟩, hy_sup, hyx⟩ := hle (hsup J hntJ ▸ hx)
        have hxy : (⟨x, hx⟩ : β.subParabolic J) = ⟨y, hy⟩ := Subtype.ext hyx.symm
        exact hxy ▸ hy_sup
      have hres_pre := (CosetGeometry.preconnected_iff_iSup_eq_top (β.residue J) hntJ).mpr htop
      have hbase_pre : (β.toIncidenceGeometry.residue (β.baseFlag J)).incidenceGraph.Preconnected :=
        fun u v ↦ by
          obtain ⟨w⟩ := hres_pre ((β.residueEquiv hft J).symm u) ((β.residueEquiv hft J).symm v)
          exact ⟨(w.map (β.residueEquiv hft J).incidenceGraphIso.toHom).copy
            ((β.residueEquiv hft J).toEquiv.apply_symm_apply u)
            ((β.residueEquiv hft J).toEquiv.apply_symm_apply v)⟩
      let eF := (β.leftActionHom b).toEquiv
      let φ : β.toIncidenceGeometry.Equiv β.toIncidenceGeometry :=
        { toEquiv := eF
          typeEquiv := Equiv.refl I
          type_apply := fun _ ↦ rfl
          inc_iff := (β.leftActionHom b).inc_iff }
      let rEquiv := φ.residueEquiv (β.baseFlag J)
      clear hF
      rw [← hb]
      intro u v
      obtain ⟨w⟩ := hbase_pre (rEquiv.symm u) (rEquiv.symm v)
      exact ⟨(w.map rEquiv.incidenceGraphIso.toHom).copy
        (rEquiv.toEquiv.apply_symm_apply u) (rEquiv.toEquiv.apply_symm_apply v)⟩

end CosetGeometry

end CosetResidues

section CGroupCore

/-- A **C-group** `(G, (ρ_i)_{i ∈ I})` is a group `G` generated by a family `gen : I → G` of
non-trivial involutions satisfying the parabolic intersection law `G_J ⊓ G_K = G_{J ∩ K}`. -/
@[ext] structure CGroup (G : Type*) [Group G] (I : Type*) where
  /-- The distinguished involution generators `(ρ_i)_{i ∈ I}`. -/
  gen : I → G
  /-- Each generator squares to `1`. -/
  gen_sq : ∀ i : I, gen i * gen i = 1
  /-- Each generator is nontrivial. -/
  gen_ne_one : ∀ i : I, gen i ≠ 1
  /-- The generators generate `G`. -/
  closure_gen : Subgroup.closure (Set.range gen) = ⊤
  /-- The C-group parabolic intersection condition `G_J ⊓ G_K = G_{J ∩ K}`. -/
  parabolic_inf : ∀ J K : Set I,
    Subgroup.closure (gen '' J) ⊓ Subgroup.closure (gen '' K) =
      Subgroup.closure (gen '' (J ∩ K))

namespace CGroup

variable {G : Type*} [Group G] {I : Type*} (C : CGroup G I)

/-- The standard parabolic subgroup `G_J = ⟨ρ_j | j ∈ J⟩` of a C-group `C`. -/
@[expose] def parabolic (J : Set I) : Subgroup G := Subgroup.closure (C.gen '' J)

/-- Unfolding characterization of `C.parabolic J`. -/
theorem parabolic_def (J : Set I) : C.parabolic J = Subgroup.closure (C.gen '' J) := rfl

/-- Each generator `C.gen i` belongs to `C.parabolic J` whenever `i ∈ J`. -/
theorem gen_mem_parabolic {J : Set I} {i : I} (hi : i ∈ J) : C.gen i ∈ C.parabolic J :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

/-- `C.gen i` equals its own inverse. -/
@[simp] theorem inv_gen (i : I) : (C.gen i)⁻¹ = C.gen i :=
  inv_eq_of_mul_eq_one_right (C.gen_sq i)

/-- The map `C.gen : I → G` is injective. -/
theorem gen_injective : Function.Injective C.gen := by
  intro i j hij
  by_contra hne
  have h1 : C.gen i ∈ C.parabolic {i} ⊓ C.parabolic {j} :=
    ⟨C.gen_mem_parabolic rfl, hij ▸ C.gen_mem_parabolic rfl⟩
  rw [parabolic_def, parabolic_def, C.parabolic_inf {i} {j}, Set.singleton_inter_eq_empty.mpr hne,
    Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at h1
  exact C.gen_ne_one i h1

/-- Parabolic intersection law `C.parabolic J ⊓ C.parabolic K = C.parabolic (J ∩ K)`. -/
@[simp] theorem parabolic_inf_eq (J K : Set I) :
    C.parabolic J ⊓ C.parabolic K = C.parabolic (J ∩ K) :=
  C.parabolic_inf J K

/-- The empty parabolic subgroup is trivial. -/
@[simp] theorem parabolic_empty : C.parabolic ∅ = ⊥ := by
  simp [parabolic]

/-- The full parabolic subgroup is `⊤`. -/
@[simp] theorem parabolic_univ : C.parabolic Set.univ = ⊤ := by
  simpa [parabolic] using C.closure_gen

/-- Monotonicity of `C.parabolic` with respect to subset inclusion. -/
theorem parabolic_mono {J K : Set I} (h : J ⊆ K) : C.parabolic J ≤ C.parabolic K :=
  Subgroup.closure_mono (Set.image_mono h)

/-- Binary join of standard parabolic subgroups. -/
@[simp] theorem parabolic_sup (J K : Set I) :
    C.parabolic (J ∪ K) = C.parabolic J ⊔ C.parabolic K := by
  rw [parabolic_def, parabolic_def, parabolic_def, Set.image_union, Subgroup.closure_union]

/-- Arbitrary indexed join of standard parabolic subgroups. -/
theorem parabolic_iSup {ι : Sort*} (s : ι → Set I) :
    C.parabolic (⋃ k, s k) = ⨆ k, C.parabolic (s k) := by
  simp only [parabolic_def, Set.image_iUnion, Subgroup.closure_iUnion]

/-- Every element of `C.parabolic {i}` is either `1` or `C.gen i`. -/
theorem mem_parabolic_singleton_iff (i : I) (g : G) :
    g ∈ C.parabolic {i} ↔ g = 1 ∨ g = C.gen i := by
  rw [parabolic_def, Set.image_singleton, ← Subgroup.zpowers_eq_closure, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
    have h2 : (C.gen i) ^ (2 : ℤ) = 1 := by simpa [sq] using C.gen_sq i
    rw [hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

/-- Every rank-1 parabolic subgroup `C.parabolic {i}` has cardinality `2`. -/
theorem natCard_parabolic_singleton (i : I) : Nat.card (C.parabolic {i}) = 2 := by
  classical
  have hne : (1 : G) ≠ C.gen i := (C.gen_ne_one i).symm
  have hdec : decide ((1 : G) = C.gen i) = false := decide_eq_false hne
  have heq : Bool ≃ C.parabolic {i} :=
    { toFun := fun
        | false => ⟨1, (C.parabolic {i}).one_mem⟩
        | true => ⟨C.gen i, C.gen_mem_parabolic rfl⟩
      invFun := fun x ↦ decide (x.1 = C.gen i)
      left_inv := fun
        | false => hdec
        | true => decide_eq_true rfl
      right_inv := fun x ↦ by
        rcases (C.mem_parabolic_singleton_iff i x.1).mp x.2 with h0 | hg
        · ext; simp [h0, hdec]
        · ext; simp [hg] }
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The **coset geometry** `Γ(G; (G_{I \ {i}})_{i ∈ I})` attached to a C-group `C`. -/
@[expose] def toCosetGeometry : CosetGeometry G I where
  parabolic i := C.parabolic {i}ᶜ

/-- Maximal parabolic subgroups of `C.toCosetGeometry`. -/
@[simp] theorem toCosetGeometry_parabolic (i : I) :
    C.toCosetGeometry.parabolic i = C.parabolic {i}ᶜ := rfl

private lemma iInf_finset_parabolic_compl (S : Finset I) :
    (⨅ i ∈ S, C.parabolic {i}ᶜ) = C.parabolic (S : Set I)ᶜ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hcompl : ((insert i S : Finset I) : Set I)ᶜ = {i}ᶜ ∩ (S : Set I)ᶜ := by
      ext z
      simp only [Set.mem_compl_iff, Finset.coe_insert, Set.mem_insert_iff, Set.mem_inter_iff,
        not_or]
      rfl
    rw [Finset.iInf_insert, ih, C.parabolic_inf_eq, hcompl]

/-- For a finite type set `I`, the parabolic intersection `B_J` in `C.toCosetGeometry` equals
`C.parabolic Jᶜ`. -/
@[simp] theorem subParabolic_toCosetGeometry [Finite I] (J : Set I) :
    C.toCosetGeometry.subParabolic J = C.parabolic Jᶜ := by
  classical
  have hfin : J.Finite := Set.toFinite J
  rw [CosetGeometry.subParabolic_def]
  simp only [toCosetGeometry_parabolic]
  have h1 : (⨅ i ∈ J, C.parabolic {i}ᶜ) = ⨅ i ∈ hfin.toFinset, C.parabolic {i}ᶜ := by
    simp only [Set.Finite.mem_toFinset]
  rw [h1, C.iInf_finset_parabolic_compl, hfin.coe_toFinset]

/-- Every C-group over a finite type set acts faithfully on `C.toCosetGeometry`. -/
theorem isFaithful_toCosetGeometry [Finite I] : C.toCosetGeometry.IsFaithful := by
  rw [CosetGeometry.isFaithful_iff_ker_eq_bot, eq_bot_iff]
  intro g hg
  have hsub : g ∈ C.toCosetGeometry.subParabolic Set.univ := by
    rw [CosetGeometry.mem_subParabolic_iff]
    intro i _
    exact C.toCosetGeometry.ker_leftActionHom_le_parabolic i hg
  rwa [C.subParabolic_toCosetGeometry Set.univ, Set.compl_univ, C.parabolic_empty] at hsub

/-- Tits's double-coset intersection property `G_J G_K ∩ G_L G_K = G_{J ∩ L} G_K` for a
C-group `C`. -/
@[expose] def SatisfiesFT : Prop :=
  ∀ J K L : Set I,
    ((C.parabolic J : Set G) * C.parabolic K) ∩ ((C.parabolic L : Set G) * C.parabolic K) =
      (C.parabolic (J ∩ L) : Set G) * C.parabolic K

/-- Unfolding characterization of `C.SatisfiesFT`. -/
theorem satisfiesFT_iff :
    C.SatisfiesFT ↔ ∀ J K L : Set I,
      ((C.parabolic J : Set G) * C.parabolic K) ∩ ((C.parabolic L : Set G) * C.parabolic K) =
        (C.parabolic (J ∩ L) : Set G) * C.parabolic K :=
  Iff.rfl

/-- `C.toCosetGeometry` is flag-transitive if and only if `C.SatisfiesFT` holds. -/
theorem isFlagTransitive_toCosetGeometry_iff [Finite I] :
    C.toCosetGeometry.IsFlagTransitive ↔ C.SatisfiesFT := by
  rw [C.toCosetGeometry.isFlagTransitive_iff_mul_inter]
  simp only [C.subParabolic_toCosetGeometry]
  constructor
  · intro h J K L
    have h1 := h Jᶜ Kᶜ Lᶜ
    rw [compl_compl, compl_compl, compl_compl, C.parabolic_inf_eq] at h1
    exact h1
  · intro h H J K
    rw [C.parabolic_inf_eq]
    exact h Hᶜ Jᶜ Kᶜ

/-- When `C.toCosetGeometry` is flag-transitive (for finite `I`), it is thin. -/
theorem isThin_toCosetGeometry [Finite I] (hft : C.toCosetGeometry.IsFlagTransitive) :
    C.toCosetGeometry.toIncidenceGeometry.IsThin := by
  rw [C.toCosetGeometry.isThin_iff_relIndex_eq_two hft]
  intro i
  have h1 : C.toCosetGeometry.subParabolic {i}ᶜ = C.parabolic {i} := by
    rw [C.subParabolic_toCosetGeometry {i}ᶜ, compl_compl]
  have hsub_bot : (C.parabolic {i}ᶜ).subgroupOf (C.parabolic {i}) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, hx₁⟩ hx₂
    have hx : x ∈ C.parabolic {i} ⊓ C.parabolic {i}ᶜ := ⟨hx₁, hx₂⟩
    rw [C.parabolic_inf_eq, Set.inter_compl_self, C.parabolic_empty, Subgroup.mem_bot] at hx
    exact Subtype.ext hx
  have hrel : (C.toCosetGeometry.parabolic i).relIndex (C.toCosetGeometry.subParabolic {i}ᶜ) =
      (C.parabolic {i}ᶜ).relIndex (C.parabolic {i}) := by
    rw [h1, toCosetGeometry_parabolic]
  rw [hrel, Subgroup.relIndex, hsub_bot, Subgroup.index_bot]
  exact C.natCard_parabolic_singleton i

/-- When `C.toCosetGeometry` is flag-transitive (for finite `I`), it is residually connected. -/
theorem isResiduallyConnected_toCosetGeometry [Finite I]
    (hft : C.toCosetGeometry.IsFlagTransitive) :
    C.toCosetGeometry.toIncidenceGeometry.IsResiduallyConnected := by
  rw [C.toCosetGeometry.isResiduallyConnected_iff_iSup_subParabolic hft]
  intro J hnt
  rw [C.subParabolic_toCosetGeometry J]
  obtain ⟨a, b, hab⟩ := hnt
  have hcompl : Jᶜ = ⋃ k : {k : I // k ∉ J}, (insert k.1 J)ᶜ := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_insert_iff, not_or]
    refine ⟨fun hm ↦ ?_, fun ⟨⟨k, _⟩, _, hm⟩ ↦ hm⟩
    by_cases hma : m = a.1
    · exact ⟨b, fun hmb ↦ hab (Subtype.ext (hma.symm.trans hmb)), hm⟩
    · exact ⟨a, hma, hm⟩
  rw [hcompl, C.parabolic_iSup]
  congr 1
  ext k x
  rw [C.subParabolic_toCosetGeometry (insert k.1 J)]

/-- Tits's hypertope characterization (`thm:regular-hypertope-cgroup`(2)): for a C-group `C` over
a finite type set, `C.toCosetGeometry` is a regular hypertope if and only if `C.SatisfiesFT`
holds. -/
theorem isRegularHypertope_iff [Finite I] :
    C.toCosetGeometry.IsRegularHypertope ↔ C.SatisfiesFT := by
  rw [CosetGeometry.isRegularHypertope_iff C.toCosetGeometry,
    C.isFlagTransitive_toCosetGeometry_iff]
  refine ⟨fun h1 ↦ h1.1, fun hft ↦ ⟨hft,
    C.isThin_toCosetGeometry (C.isFlagTransitive_toCosetGeometry_iff.mpr hft),
    C.isResiduallyConnected_toCosetGeometry (C.isFlagTransitive_toCosetGeometry_iff.mpr hft)⟩⟩

end CGroup

end CGroupCore

end PaperLib.DiagramGeometry
