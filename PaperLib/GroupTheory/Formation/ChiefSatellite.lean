module

public import PaperLib.GroupTheory.FiniteSimpleGroup.JordanHolder
public import PaperLib.GroupTheory.Formation.Basic

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Chief-Factor Satellites, Composition Multiplicities, and Finite Chief Extension Formations

This module develops normal-subgroup closure (`IsNormalSubgroupClosed`), the finite solvable
formation (`finiteSolvableClass`, `finiteSolvableFormation`), chief-factor satellites
(`chiefFactorSatellite`, `chiefFactorSatelliteFormation`), their Jordan–Hölder factor-multiplicity
characterization via `Group.compositionMultiplicity`, unconditional formation and extension closure
for arbitrary defining classes $s$, finite chief extension formations
(`nonAbelianCompositionFactors`, `chiefExtensionClassOf`, `chiefExtensionFormationOf`), and the
`[Nontrivial]` separation witness on $A_6$ separating `chiefFactorSatellite` from
`nonAbelianSimpleSubquotientClass`.

## Main declarations

- **Normal-subgroup closure and finite solvable formation**:
  `IsNormalSubgroupClosed`, `isNormalSubgroupClosed_def`, `isNormalSubgroupClosed_iff`,
  `IsSubgroupClosed.isNormalSubgroupClosed`, `IsNormalSubgroupClosed.inf`,
  `isNormalSubgroupClosed_top`, `IsExtensionClosed.isSubdirectClosed_of_isNormalSubgroupClosed`,
  `finiteSolvableClass`, `finiteSolvableClass_def`, `finiteSolvableClass_apply`,
  `isGroupClass_finiteSolvableClass`, `isSubgroupClosed_finiteSolvableClass`,
  `isNormalSubgroupClosed_finiteSolvableClass`, `isQuotientClosed_finiteSolvableClass`,
  `isExtensionClosed_finiteSolvableClass`, `isSubdirectClosed_finiteSolvableClass`,
  `isFormation_finiteSolvableClass`, `finiteSolvableFormation`,
  `finiteSolvableFormation_carrier`, `mem_finiteSolvableFormation_iff`,
  `finiteSolvableFormation_le_solvableFormation`.
- **Chief-factor satellites and multiplicity equivalence**:
  `chiefFactorSatellite`, `chiefFactorSatellite_def`, `chiefFactorSatellite_apply`,
  `chiefFactorSatellite_mono`, `chiefFactorSatellite.finite`,
  `chiefFactorSatellite_iff_forall_compositionMultiplicity_exists_mulEquiv`,
  `chiefFactorSatellite_iff_forall_compositionMultiplicity`,
  `isGroupClass_chiefFactorSatellite`, `isNormalSubgroupClosed_chiefFactorSatellite`,
  `isQuotientClosed_chiefFactorSatellite`, `isExtensionClosed_chiefFactorSatellite`,
  `isSubdirectClosed_chiefFactorSatellite`, `isFormation_chiefFactorSatellite`,
  `chiefFactorSatellite_normal_iff`, `chiefFactorSatellite.prod`, `chiefFactorSatellite.pi`,
  `chiefFactorSatellite_bot_iff`, `chiefFactorSatellite_bot_eq_finiteSolvableClass`,
  `finiteSolvableClass_le_chiefFactorSatellite`,
  `chiefFactorSatellite_of_nonAbelianSimpleSubquotientClass`,
  `chiefFactorSatelliteFormation`, `chiefFactorSatelliteFormation_carrier`,
  `mem_chiefFactorSatelliteFormation_iff`, `chiefFactorSatelliteFormation_mono`,
  `chiefFactorSatelliteFormation_bot_eq_finiteSolvableFormation`,
  `finiteSolvableFormation_le_chiefFactorSatelliteFormation`.
- **Non-abelian composition factors and finite chief extension formations**:
  `nonAbelianCompositionFactors`, `nonAbelianCompositionFactors_def`,
  `nonAbelianCompositionFactors_apply`, `nonAbelianCompositionFactors_mono`,
  `nonAbelianCompositionFactors_of_mulEquiv`, `chiefExtensionClassOf`,
  `chiefExtensionClassOf_def`, `chiefExtensionClassOf_apply`, `chiefExtensionClassOf_mono`,
  `chiefExtensionClassOf_iff_forall_compositionMultiplicity`,
  `isGroupClass_chiefExtensionClassOf`, `isNormalSubgroupClosed_chiefExtensionClassOf`,
  `isQuotientClosed_chiefExtensionClassOf`, `isExtensionClosed_chiefExtensionClassOf`,
  `isSubdirectClosed_chiefExtensionClassOf`, `isFormation_chiefExtensionClassOf`,
  `finiteSolvableClass_le_chiefExtensionClassOf`, `mem_chiefExtensionClassOf_of_mem`,
  `le_chiefExtensionClassOf_of_forall_finite`, `chiefExtensionFormationOf`,
  `chiefExtensionFormationOf_carrier`, `mem_chiefExtensionFormationOf_iff`,
  `chiefExtensionFormationOf_mono`, `finiteSolvableFormation_le_chiefExtensionFormationOf`.
- **Separation witness on $A_6$**:
  `chiefFactorSatellite_and_not_nonAbelianSimpleSubquotientClass_alternatingGroup_fin_six`,
  `not_isSubgroupClosed_chiefFactorSatellite_alternatingGroup_fin_six`.
-/

public section

open PaperLib
open scoped IsMulCommutative

universe u

/-! ### 1. Normal-subgroup closure and the finite solvable formation -/

section NormalSubgroupClosureAndFiniteSolvable

variable {ℭ ℭ₁ ℭ₂ : GroupClass.{u}}

private lemma finite_of_normal_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : Finite N) (hQ : Finite (G ⧸ N)) : Finite G :=
  (QuotientGroup.mk' N).finite_iff_finite_ker_range.mpr
    ⟨by rw [QuotientGroup.ker_mk']; exact hN,
      by rw [QuotientGroup.range_mk']; exact @Finite.of_equiv _ _ hQ Subgroup.topEquiv.symm.toEquiv⟩

private lemma isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [IsMulCommutative G] (e : G ≃* H) : IsMulCommutative H :=
  .of_comm fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])

private lemma mulEquiv_isSolvable {G H : Type*} [Group G] [Group H] [Group.IsSolvable G]
    (e : G ≃* H) : Group.IsSolvable H :=
  Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective

/-- A `GroupClass` is *normal-subgroup-closed* ($S_n$-closed) if $G \in \mathfrak{C} \implies
N \in \mathfrak{C}$ for every normal subgroup $N \trianglelefteq G$. -/
def IsNormalSubgroupClosed (ℭ : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], ℭ G → ℭ N

theorem isNormalSubgroupClosed_def (ℭ : GroupClass.{u}) :
    IsNormalSubgroupClosed ℭ =
      (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], ℭ G → ℭ N) := by rfl

@[simp, grind =]
theorem isNormalSubgroupClosed_iff :
    IsNormalSubgroupClosed ℭ ↔
      ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], ℭ G → ℭ N := Iff.rfl

/-- Every subgroup-closed group class is normal-subgroup-closed. -/
theorem IsSubgroupClosed.isNormalSubgroupClosed (h : IsSubgroupClosed ℭ) :
    IsNormalSubgroupClosed ℭ :=
  isNormalSubgroupClosed_iff.mpr fun G _ N _ hG ↦ isSubgroupClosed_iff.mp h G N hG

/-- Intersection of two normal-subgroup-closed group classes is normal-subgroup-closed. -/
theorem IsNormalSubgroupClosed.inf (h₁ : IsNormalSubgroupClosed ℭ₁)
    (h₂ : IsNormalSubgroupClosed ℭ₂) : IsNormalSubgroupClosed (ℭ₁ ⊓ ℭ₂) :=
  isNormalSubgroupClosed_iff.mpr fun G _ N _ ⟨hG₁, hG₂⟩ ↦
    ⟨isNormalSubgroupClosed_iff.mp h₁ G N hG₁, isNormalSubgroupClosed_iff.mp h₂ G N hG₂⟩

/-- The universal group class $\top$ is normal-subgroup-closed. -/
theorem isNormalSubgroupClosed_top : IsNormalSubgroupClosed (⊤ : GroupClass.{u}) :=
  isNormalSubgroupClosed_iff.mpr fun _ _ _ _ _ ↦ trivial

/-- Any isomorphism-, normal-subgroup-, and extension-closed group class is $R_0$-closed. -/
theorem IsExtensionClosed.isSubdirectClosed_of_isNormalSubgroupClosed (hE : IsExtensionClosed ℭ)
    (hG : IsGroupClass ℭ) (hSn : IsNormalSubgroupClosed ℭ) : IsSubdirectClosed ℭ := by
  rw [isSubdirectClosed_iff]
  intro G _ N₁ N₂ _ _ hQ₁ hQ₂
  let N := N₁ ⊓ N₂
  let π₁ : G ⧸ N →* G ⧸ N₁ := QuotientGroup.map N N₁ (MonoidHom.id G) inf_le_left
  let π₂ : G ⧸ N →* G ⧸ N₂ := QuotientGroup.map N N₂ (MonoidHom.id G) inf_le_right
  have hπ₁_surj : Function.Surjective π₁ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N₁ q
    exact ⟨QuotientGroup.mk' N g, rfl⟩
  have hQ_ker : ℭ ((G ⧸ N) ⧸ π₁.ker) :=
    hG.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective π₁ hπ₁_surj).symm hQ₁
  let ι : π₁.ker →* G ⧸ N₂ := π₂.domRestrict π₁.ker
  have hι_inj : Function.Injective ι := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨q, hq₁⟩ hq₂
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hg₁ : g ∈ N₁ := (QuotientGroup.eq_one_iff g).mp (MonoidHom.mem_ker.mp hq₁)
    have hg₂ : g ∈ N₂ := (QuotientGroup.eq_one_iff g).mp (MonoidHom.mem_ker.mp hq₂)
    exact Subgroup.mem_bot.mpr (Subtype.ext ((QuotientGroup.eq_one_iff g).mpr ⟨hg₁, hg₂⟩))
  have hrange : ι.range = N₁.map (QuotientGroup.mk' N₂) := by
    ext y
    constructor
    · rintro ⟨⟨q, hq₁⟩, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      exact ⟨g, (QuotientGroup.eq_one_iff g).mp (MonoidHom.mem_ker.mp hq₁), rfl⟩
    · rintro ⟨g, hg₁, rfl⟩
      refine ⟨⟨QuotientGroup.mk' N g, ?_⟩, rfl⟩
      exact MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff g).mpr hg₁)
  have hNormMap : (N₁.map (QuotientGroup.mk' N₂)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N₂)
  let eKer : π₁.ker ≃* N₁.map (QuotientGroup.mk' N₂) :=
    (MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hι_inj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hrange)
  have hK_mem : ℭ π₁.ker :=
    hG.of_mulEquiv eKer.symm
      (isNormalSubgroupClosed_iff.mp hSn (G ⧸ N₂) (N₁.map (QuotientGroup.mk' N₂)) hQ₂)
  exact isExtensionClosed_iff.mp hE (G ⧸ N) π₁.ker hK_mem hQ_ker

/-- The group class $\mathfrak{F} \cap \mathfrak{S}$ of all finite solvable groups in universe
`u`. -/
def finiteSolvableClass : GroupClass.{u} := fun G _ ↦ Finite G ∧ Group.IsSolvable G

theorem finiteSolvableClass_def :
    finiteSolvableClass.{u} =
      fun (G : Type u) [Group G] ↦ Finite G ∧ Group.IsSolvable G := by rfl

@[simp, grind =]
theorem finiteSolvableClass_apply (G : Type u) [Group G] :
    finiteSolvableClass G ↔ Finite G ∧ Group.IsSolvable G := Iff.rfl

/-- The class of finite solvable groups is isomorphism-closed. -/
theorem isGroupClass_finiteSolvableClass : IsGroupClass finiteSolvableClass.{u} :=
  isGroupClass_iff.mpr
    ⟨fun G _ _ ↦ (finiteSolvableClass_apply G).mpr
        ⟨Finite.of_subsingleton, Group.isSolvable_of_comm fun _ _ ↦ Subsingleton.elim _ _⟩,
      fun e hG ↦ by
        obtain ⟨hFin, hSolv⟩ := (finiteSolvableClass_apply _).mp hG
        exact (finiteSolvableClass_apply _).mpr
          ⟨@Finite.of_equiv _ _ hFin e.toEquiv, @mulEquiv_isSolvable _ _ _ _ hSolv e⟩⟩

/-- The class of finite solvable groups is subgroup-closed. -/
theorem isSubgroupClosed_finiteSolvableClass : IsSubgroupClosed finiteSolvableClass.{u} :=
  isSubgroupClosed_iff.mpr fun G _ H hG ↦ by
    obtain ⟨hFin, hSolv⟩ := (finiteSolvableClass_apply G).mp hG
    exact (finiteSolvableClass_apply H).mpr ⟨inferInstance, inferInstance⟩

/-- The class of finite solvable groups is normal-subgroup-closed. -/
theorem isNormalSubgroupClosed_finiteSolvableClass :
    IsNormalSubgroupClosed finiteSolvableClass.{u} :=
  _root_.IsSubgroupClosed.isNormalSubgroupClosed isSubgroupClosed_finiteSolvableClass

/-- The class of finite solvable groups is quotient-closed. -/
theorem isQuotientClosed_finiteSolvableClass : IsQuotientClosed finiteSolvableClass.{u} :=
  isQuotientClosed_iff.mpr fun G _ N _ hG ↦ by
    obtain ⟨hFin, hSolv⟩ := (finiteSolvableClass_apply G).mp hG
    exact (finiteSolvableClass_apply (G ⧸ N)).mpr
      ⟨Finite.of_surjective _ (QuotientGroup.mk'_surjective N), inferInstance⟩

/-- The class of finite solvable groups is extension-closed. -/
theorem isExtensionClosed_finiteSolvableClass : IsExtensionClosed finiteSolvableClass.{u} :=
  isExtensionClosed_iff.mpr fun G _ N _ hN hQ ↦ by
    obtain ⟨hFinN, hSolvN⟩ := (finiteSolvableClass_apply N).mp hN
    obtain ⟨hFinQ, hSolvQ⟩ := (finiteSolvableClass_apply (G ⧸ N)).mp hQ
    exact (finiteSolvableClass_apply G).mpr
      ⟨finite_of_normal_quotient N hFinN hFinQ,
        @Group.isSolvable_of_subgroup_quotient _ _ N _ hSolvN hSolvQ⟩

/-- The class of finite solvable groups is $R_0$-closed. -/
theorem isSubdirectClosed_finiteSolvableClass : IsSubdirectClosed finiteSolvableClass.{u} :=
  _root_.IsExtensionClosed.isSubdirectClosed_of_isNormalSubgroupClosed
    isExtensionClosed_finiteSolvableClass isGroupClass_finiteSolvableClass
    isNormalSubgroupClosed_finiteSolvableClass

/-- The class of finite solvable groups is a formation. -/
theorem isFormation_finiteSolvableClass : IsFormation finiteSolvableClass.{u} :=
  isFormation_iff.mpr
    ⟨isGroupClass_finiteSolvableClass, isQuotientClosed_finiteSolvableClass,
      isSubdirectClosed_finiteSolvableClass⟩

/-- The bundled formation of all finite solvable groups in universe `u`. -/
@[expose] def finiteSolvableFormation : Formation.{u} :=
  ⟨finiteSolvableClass, isFormation_finiteSolvableClass⟩

@[simp]
theorem finiteSolvableFormation_carrier :
    finiteSolvableFormation.{u}.carrier = finiteSolvableClass.{u} := rfl

@[simp, grind =]
theorem mem_finiteSolvableFormation_iff (G : Type u) [Group G] :
    (finiteSolvableFormation.{u} : GroupClass.{u}) G ↔ Finite G ∧ Group.IsSolvable G := Iff.rfl

/-- The finite solvable formation is contained in the solvable formation $\mathfrak{S}$. -/
theorem finiteSolvableFormation_le_solvableFormation :
    finiteSolvableFormation.{u} ≤ solvableFormation.{u} :=
  Formation.le_iff.mpr fun G _ hG ↦ by
    rw [coe_solvableFormation, solvableClass_apply]
    exact ((finiteSolvableClass_apply G).mp hG).2

end NormalSubgroupClosureAndFiniteSolvable

/-! ### 2. Chief-factor satellites and Jordan–Hölder factor multiplicities -/

section ChiefFactorSatellite

/-- The *chief-factor satellite* of a group class $s$: finite groups whose every non-abelian chief
factor $M$ (realized as a minimal normal subgroup $M \le G / N$ for $N \trianglelefteq G$) is a
nonempty finite direct power of a finite simple group in $s$. -/
def chiefFactorSatellite (s : GroupClass.{u}) : GroupClass.{u} :=
  fun G _ ↦ Finite G ∧
    ∀ (N : Subgroup G) [N.Normal] (M : Subgroup (G ⧸ N)),
      PaperLib.Subgroup.IsMinimalNormal M → ¬ IsMulCommutative M →
      ∃ (n : ℕ) (A : Type u) (_ : Group A),
        0 < n ∧ Finite A ∧ IsSimpleGroup A ∧ s A ∧ Nonempty (M ≃* (Fin n → A))

theorem chiefFactorSatellite_def (s : GroupClass.{u}) :
    chiefFactorSatellite s = fun (G : Type u) [Group G] ↦ Finite G ∧
      ∀ (N : Subgroup G) [N.Normal] (M : Subgroup (G ⧸ N)),
        PaperLib.Subgroup.IsMinimalNormal M → ¬ IsMulCommutative M →
        ∃ (n : ℕ) (A : Type u) (_ : Group A),
          0 < n ∧ Finite A ∧ IsSimpleGroup A ∧ s A ∧ Nonempty (M ≃* (Fin n → A)) := by rfl

@[simp, grind =]
theorem chiefFactorSatellite_apply (s : GroupClass.{u}) (G : Type u) [Group G] :
    chiefFactorSatellite s G ↔ Finite G ∧
      ∀ (N : Subgroup G) [N.Normal] (M : Subgroup (G ⧸ N)),
        PaperLib.Subgroup.IsMinimalNormal M → ¬ IsMulCommutative M →
        ∃ (n : ℕ) (A : Type u) (_ : Group A),
          0 < n ∧ Finite A ∧ IsSimpleGroup A ∧ s A ∧ Nonempty (M ≃* (Fin n → A)) := Iff.rfl

/-- The chief-factor satellite operator is monotone with respect to class inclusion. -/
theorem chiefFactorSatellite_mono : Monotone chiefFactorSatellite.{u} :=
  fun _ _ hle _ _ ⟨hFin, hall⟩ ↦
    ⟨hFin, fun N _ M hM hNA ↦
      let ⟨n, A, instA, hn, hFinA, hSimpA, hsA, hEqv⟩ := hall N M hM hNA
      ⟨n, A, instA, hn, hFinA, hSimpA, hle A instA hsA, hEqv⟩⟩

/-- Every group in `chiefFactorSatellite s` is finite. -/
theorem chiefFactorSatellite.finite {s : GroupClass.{u}} {G : Type u} [Group G]
    (h : chiefFactorSatellite s G) : Finite G := h.1

private lemma compositionMultiplicity_eq_zero_of_subsingleton (A G : Type*) [Group A] [Group G]
    [Subsingleton G] : Group.compositionMultiplicity A G = 0 := by
  let s0 : CompositionSeries (Subgroup G) := RelSeries.singleton _ ⊥
  have hs0 : Subgroup.IsCompositionSeries s0 :=
    Subgroup.isCompositionSeries_iff.mpr ⟨rfl, Subsingleton.elim _ _⟩
  rw [← s0.factorMultiplicity_eq_compositionMultiplicity A hs0]
  exact Nat.eq_zero_of_le_zero (s0.factorMultiplicity_le_length A)

private lemma compositionMultiplicity_pos_iff_of_isSimpleGroup {A B : Type*} [Group A] [Group B]
    [IsSimpleGroup B] :
    0 < Group.compositionMultiplicity A B ↔ Nonempty (B ≃* A) := by
  let sB : CompositionSeries (Subgroup B) :=
    ⟨1, ![⊥, ⊤], fun i ↦ by fin_cases i; exact Subgroup.isCompositionStep_bot_top_iff.mpr ‹_›⟩
  have hsB : Subgroup.IsCompositionSeries sB := Subgroup.isCompositionSeries_iff.mpr ⟨rfl, rfl⟩
  let i0 : Fin sB.length := ⟨0, Nat.zero_lt_one⟩
  let eTop : sB.StepFactor i0 ≃* B :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf ⊤)).trans
      (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
  rw [← sB.factorMultiplicity_eq_compositionMultiplicity A hsB,
    CompositionSeries.factorMultiplicity_def]
  constructor
  · intro hpos
    obtain ⟨⟨i, ⟨e⟩⟩⟩ := Nat.card_pos_iff.mp hpos
    have hi : i = i0 := Subsingleton.elim i i0
    subst hi
    exact ⟨eTop.symm.trans e⟩
  · rintro ⟨e⟩
    have : Nonempty { i : Fin sB.length // Nonempty (sB.StepFactor i ≃* A) } :=
      ⟨⟨i0, ⟨eTop.trans e⟩⟩⟩
    exact Nat.card_pos

private lemma compositionMultiplicity_prod_of_finite (A G H : Type*) [Group A] [Group G] [Group H]
    [Finite G] [Finite H] :
    Group.compositionMultiplicity A (G × H) =
      Group.compositionMultiplicity A G + Group.compositionMultiplicity A H := by
  let N : Subgroup (G × H) := (MonoidHom.snd G H).ker
  let eN : G ≃* N :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      invFun := fun x ↦ x.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hh⟩ ↦ Subtype.ext (Prod.ext rfl (Eq.symm hh))
      map_mul' := fun _ _ ↦ by ext <;> simp }
  let eQ : (G × H) ⧸ N ≃* H :=
    QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G H) Prod.snd_surjective
  rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite A N,
    ← Group.compositionMultiplicity_congr_right A eN,
    Group.compositionMultiplicity_congr_right A eQ]

private lemma compositionMultiplicity_finPi_of_finite (A B : Type*) [Group A] [Group B] [Finite B]
    (n : ℕ) :
    Group.compositionMultiplicity A (Fin n → B) = n * Group.compositionMultiplicity A B := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact compositionMultiplicity_eq_zero_of_subsingleton A (Fin 0 → B)
  | succ k ih =>
    let e : (Fin (k + 1) → B) ≃* (B × (Fin k → B)) :=
      { (Fin.consEquiv (fun _ : Fin (k + 1) ↦ B)).symm with map_mul' := fun _ _ ↦ rfl }
    rw [Group.compositionMultiplicity_congr_right A e, compositionMultiplicity_prod_of_finite, ih,
      Nat.succ_mul, add_comm]

private lemma exists_stepFactor_mulEquiv_of_compositionMultiplicity_pos {A G : Type*} [Group A]
    [Group G] {sG : CompositionSeries (Subgroup G)} (hsG : Subgroup.IsCompositionSeries sG)
    (hpos : 0 < Group.compositionMultiplicity A G) :
    ∃ i : Fin sG.length, Nonempty (sG.StepFactor i ≃* A) := by
  rw [← sG.factorMultiplicity_eq_compositionMultiplicity A hsG,
    CompositionSeries.factorMultiplicity_def] at hpos
  obtain ⟨⟨i, hi⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨i, hi⟩

private lemma finite_and_isSimpleSubquotient_of_compositionMultiplicity_pos {A G : Type*} [Group A]
    [Group G] [Finite G] (hpos : 0 < Group.compositionMultiplicity A G) :
    Finite A ∧ IsSimpleGroup A ∧ IsSimpleSubquotient A G := by
  obtain ⟨sG, hsG⟩ := Group.hasCompositionSeries_of_finite G
  obtain ⟨i, ⟨e⟩⟩ := exists_stepFactor_mulEquiv_of_compositionMultiplicity_pos hsG hpos
  have hSimpA : IsSimpleGroup A := e.symm.isSimpleGroup
  have hFinStep : Finite (sG.StepFactor i) := by
    rw [sG.stepFactor_def]
    exact Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  have hFinA : Finite A := @Finite.of_equiv _ _ hFinStep e.toEquiv
  refine ⟨hFinA, hSimpA, isSimpleSubquotient_iff.mpr
    ⟨hSimpA, sG i.succ, (sG i.castSucc).subgroupOf (sG i.succ),
      sG.instNormalSubgroupOfStep i, ⟨e.symm⟩⟩⟩

private lemma chiefFactorSatellite_quotient_aux {s : GroupClass.{u}} {G : Type u} [Group G]
    (K : Subgroup G) [K.Normal] (hG : chiefFactorSatellite s G) :
    chiefFactorSatellite s (G ⧸ K) := by
  have hFinG : Finite G := hG.1
  refine ⟨Finite.of_surjective _ (QuotientGroup.mk'_surjective K), fun N _ M hM hNA ↦ ?_⟩
  let L : Subgroup G := N.comap (QuotientGroup.mk' K)
  let φ : G →* (G ⧸ K) ⧸ N := (QuotientGroup.mk' N).comp (QuotientGroup.mk' K)
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective N).comp (QuotientGroup.mk'_surjective K)
  have hker : φ.ker = L := by rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let qEquiv : G ⧸ L ≃* (G ⧸ K) ⧸ N :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  let M₀ : Subgroup (G ⧸ L) := M.map qEquiv.symm.toMonoidHom
  let eM : M ≃* M₀ := M.equivMapOfInjective qEquiv.symm.toMonoidHom qEquiv.symm.injective
  have hNA₀ : ¬ IsMulCommutative M₀ :=
    fun hC ↦ hNA (@isMulCommutative_of_mulEquiv _ _ _ _ hC eM.symm)
  obtain ⟨n, B, instB, hn, hFinB, hSimpB, hsB, ⟨eMB⟩⟩ :=
    hG.2 L M₀ (hM.map_mulEquiv qEquiv.symm) hNA₀
  exact ⟨n, B, instB, hn, hFinB, hSimpB, hsB, ⟨eM.trans eMB⟩⟩

/-- **Jordan–Hölder factor-multiplicity characterization of `chiefFactorSatellite`** (general form
for an arbitrary group class $s$): $G$ belongs to `chiefFactorSatellite s` if and only if $G$ is
finite and every non-abelian factor $A$ with positive Jordan–Hölder multiplicity $\mu_A(G) > 0$ is
isomorphic to a finite simple group in $s$. -/
theorem chiefFactorSatellite_iff_forall_compositionMultiplicity_exists_mulEquiv
    {s : GroupClass.{u}} {G : Type u} [Group G] :
    chiefFactorSatellite s G ↔
      Finite G ∧
        ∀ (A : Type u) [Group A],
          0 < Group.compositionMultiplicity A G → ¬ IsMulCommutative A →
          ∃ (B : Type u) (_ : Group B),
            Finite B ∧ IsSimpleGroup B ∧ s B ∧ Nonempty (B ≃* A) := by
  constructor
  · intro hG
    refine ⟨hG.1, ?_⟩
    suffices ∀ (m : ℕ) (H : Type u) [Group H],
        chiefFactorSatellite s H → Nat.card H = m →
        ∀ (A : Type u) [Group A],
          0 < Group.compositionMultiplicity A H → ¬ IsMulCommutative A →
          ∃ (B : Type u) (_ : Group B),
            Finite B ∧ IsSimpleGroup B ∧ s B ∧ Nonempty (B ≃* A) from
      this (Nat.card G) G hG rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro H _ hH hcard A _ hpos hNA
      have hFinH : Finite H := hH.1
      rcases subsingleton_or_nontrivial H with _ | _
      · rw [compositionMultiplicity_eq_zero_of_subsingleton A H] at hpos
        exact (lt_irrefl 0 hpos).elim
      · obtain ⟨M, hM, _⟩ :=
          Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (K := (⊤ : Subgroup H)) top_ne_bot
        have hM_norm : M.Normal := hM.normal
        rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite A M] at hpos
        have hpos_or : 0 < Group.compositionMultiplicity A M ∨
            0 < Group.compositionMultiplicity A (H ⧸ M) := by omega
        rcases hpos_or with hposM | hposQ
        · have hNotCommM : ¬ IsMulCommutative M := by
            intro hCommM
            have hSolvM : Group.IsSolvable M := inferInstance
            obtain ⟨sM, hsM⟩ := Group.hasCompositionSeries_of_finite M
            obtain ⟨i, ⟨eA⟩⟩ := exists_stepFactor_mulEquiv_of_compositionMultiplicity_pos hsM hposM
            have hCommStep : IsMulCommutative (sM.StepFactor i) :=
              sM.isMulCommutative_stepFactor_of_isSolvable i
            exact hNA (isMulCommutative_of_mulEquiv eA)
          let eBot : H ≃* H ⧸ (⊥ : Subgroup H) := QuotientGroup.quotientBot.symm
          let M' : Subgroup (H ⧸ (⊥ : Subgroup H)) := M.map eBot.toMonoidHom
          let eMM' : M ≃* M' := M.equivMapOfInjective eBot.toMonoidHom eBot.injective
          have hNotCommM' : ¬ IsMulCommutative M' :=
            fun hC ↦ hNotCommM (@isMulCommutative_of_mulEquiv _ _ _ _ hC eMM'.symm)
          obtain ⟨n, B, instB, _, hFinB, hSimpB, hsB, ⟨eM'B⟩⟩ :=
            hH.2 ⊥ M' (hM.map_mulEquiv eBot) hNotCommM'
          let eMB : M ≃* (Fin n → B) := eMM'.trans eM'B
          rw [Group.compositionMultiplicity_congr_right A eMB,
            compositionMultiplicity_finPi_of_finite A B n] at hposM
          have hposB : 0 < Group.compositionMultiplicity A B :=
            Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hposM
          exact ⟨B, instB, hFinB, hSimpB, hsB,
            compositionMultiplicity_pos_iff_of_isSimpleGroup.mp hposB⟩
        · have hM_gt : 1 < Nat.card M := M.one_lt_card_iff_ne_bot.mpr hM.ne_bot
          have hQ_lt : Nat.card (H ⧸ M) < m := by
            have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup M
            have hQ_pos : 0 < Nat.card (H ⧸ M) := Nat.card_pos
            rw [hcard] at hmul
            nlinarith
          exact ih (Nat.card (H ⧸ M)) hQ_lt (H ⧸ M) (chiefFactorSatellite_quotient_aux M hH) rfl A
            hposQ hNA
  · rintro ⟨hFin, hall⟩
    refine ⟨hFin, fun N _ M hM hNotComm ↦ ?_⟩
    have hFinQ : Finite (G ⧸ N) := Finite.of_surjective _ (QuotientGroup.mk'_surjective N)
    obtain ⟨n, T, hn, hT, ⟨eM⟩⟩ := Subgroup.exists_isNonabelianSimple_finPi_of_isMinimalNormal hM
      hNotComm
    have hSimpT : IsSimpleGroup T := hT.toIsSimpleGroup
    have hposTT : 0 < Group.compositionMultiplicity T T :=
      compositionMultiplicity_pos_iff_of_isSimpleGroup.mpr ⟨MulEquiv.refl T⟩
    have hposM : 0 < Group.compositionMultiplicity T M := by
      rw [Group.compositionMultiplicity_congr_right T eM,
        compositionMultiplicity_finPi_of_finite T T n]
      exact Nat.mul_pos hn hposTT
    have hM_norm : M.Normal := hM.normal
    have hposQ : 0 < Group.compositionMultiplicity T (G ⧸ N) := by
      rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite T M]
      omega
    have hposG : 0 < Group.compositionMultiplicity T G := by
      rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite T N]
      omega
    obtain ⟨B, instB, hFinB, hSimpB, hsB, ⟨eBT⟩⟩ := hall T hposG hT.not_isMulCommutative
    exact ⟨n, B, instB, hn, hFinB, hSimpB, hsB,
      ⟨eM.trans (MulEquiv.piCongrRight fun _ ↦ eBT.symm)⟩⟩

/-- **Jordan–Hölder factor-multiplicity characterization of `chiefFactorSatellite`** for a group
class $s$ closed under group isomorphisms: $G \in \mathrm{chiefFactorSatellite}(s)$ if and only if
$G$ is finite and every non-abelian factor $A$ with $\mu_A(G) > 0$ belongs to $s$. -/
theorem chiefFactorSatellite_iff_forall_compositionMultiplicity {s : GroupClass.{u}}
    (hs : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → s A → s B)
    {G : Type u} [Group G] :
    chiefFactorSatellite s G ↔
      Finite G ∧
        ∀ (A : Type u) [Group A],
          0 < Group.compositionMultiplicity A G → ¬ IsMulCommutative A → s A := by
  rw [chiefFactorSatellite_iff_forall_compositionMultiplicity_exists_mulEquiv]
  refine and_congr_right fun hFin ↦ forall₂_congr fun A _ ↦
    forall_congr' fun hpos ↦ forall_congr' fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨B, _, _, _, hsB, ⟨eBA⟩⟩
    exact hs eBA hsB
  · intro hsA
    obtain ⟨hFinA, hSimpA, _⟩ := finite_and_isSimpleSubquotient_of_compositionMultiplicity_pos hpos
    exact ⟨A, inferInstance, hFinA, hSimpA, hsA, ⟨MulEquiv.refl A⟩⟩

/-! ### 3. Unconditional formation and closure properties of `chiefFactorSatellite` -/

/-- For any group class $s$, `chiefFactorSatellite s` is an isomorphism-closed group class. -/
theorem isGroupClass_chiefFactorSatellite (s : GroupClass.{u}) :
    IsGroupClass (chiefFactorSatellite s) := by
  refine isGroupClass_iff.mpr ⟨fun G _ _ ↦ ?_, fun e hG ↦ ?_⟩
  · rw [chiefFactorSatellite_iff_forall_compositionMultiplicity_exists_mulEquiv]
    refine ⟨Finite.of_subsingleton, fun A _ hpos _ ↦ ?_⟩
    rw [compositionMultiplicity_eq_zero_of_subsingleton A G] at hpos
    exact (lt_irrefl 0 hpos).elim
  · rw [chiefFactorSatellite_iff_forall_compositionMultiplicity_exists_mulEquiv] at hG ⊢
    refine ⟨@Finite.of_equiv _ _ hG.1 e.toEquiv, fun A _ hpos hNA ↦ hG.2 A ?_ hNA⟩
    rwa [Group.compositionMultiplicity_congr_right A e]

/-- For any group class $s$, `chiefFactorSatellite s` is normal-subgroup-closed. -/
theorem isNormalSubgroupClosed_chiefFactorSatellite (s : GroupClass.{u}) :
    IsNormalSubgroupClosed (chiefFactorSatellite s) := by
  rw [isNormalSubgroupClosed_iff]
  intro G _ N _ hG
  rw [chiefFactorSatellite_iff_forall_compositionMultiplicity_exists_mulEquiv] at hG ⊢
  have hFinG : Finite G := hG.1
  refine ⟨inferInstance, fun A _ hpos hNA ↦ hG.2 A ?_ hNA⟩
  rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite A N]
  omega

/-- For any group class $s$, `chiefFactorSatellite s` is quotient-closed. -/
theorem isQuotientClosed_chiefFactorSatellite (s : GroupClass.{u}) :
    IsQuotientClosed (chiefFactorSatellite s) :=
  isQuotientClosed_iff.mpr fun _ _ N _ hG ↦ chiefFactorSatellite_quotient_aux N hG

/-- For any group class $s$, `chiefFactorSatellite s` is extension-closed. -/
theorem isExtensionClosed_chiefFactorSatellite (s : GroupClass.{u}) :
    IsExtensionClosed (chiefFactorSatellite s) := by
  rw [isExtensionClosed_iff]
  intro G _ N _ hN hQ
  rw [chiefFactorSatellite_iff_forall_compositionMultiplicity_exists_mulEquiv] at hN hQ ⊢
  have hFinG : Finite G := finite_of_normal_quotient N hN.1 hQ.1
  refine ⟨hFinG, fun A _ hpos hNA ↦ ?_⟩
  rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite A N] at hpos
  have hpos_or : 0 < Group.compositionMultiplicity A N ∨
      0 < Group.compositionMultiplicity A (G ⧸ N) := by omega
  exact hpos_or.elim (fun h ↦ hN.2 A h hNA) (fun h ↦ hQ.2 A h hNA)

/-- For any group class $s$, `chiefFactorSatellite s` is $R_0$-closed. -/
theorem isSubdirectClosed_chiefFactorSatellite (s : GroupClass.{u}) :
    IsSubdirectClosed (chiefFactorSatellite s) :=
  _root_.IsExtensionClosed.isSubdirectClosed_of_isNormalSubgroupClosed
    (isExtensionClosed_chiefFactorSatellite s) (isGroupClass_chiefFactorSatellite s)
    (isNormalSubgroupClosed_chiefFactorSatellite s)

/-- For any group class $s$, `chiefFactorSatellite s` is a formation. -/
theorem isFormation_chiefFactorSatellite (s : GroupClass.{u}) :
    IsFormation (chiefFactorSatellite s) :=
  isFormation_iff.mpr
    ⟨isGroupClass_chiefFactorSatellite s, isQuotientClosed_chiefFactorSatellite s,
      isSubdirectClosed_chiefFactorSatellite s⟩

/-- For any normal subgroup $N \trianglelefteq G$, $G$ lies in `chiefFactorSatellite s` if and only
if both $N$ and $G / N$ lie in `chiefFactorSatellite s`. -/
theorem chiefFactorSatellite_normal_iff {s : GroupClass.{u}} {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] :
    chiefFactorSatellite s G ↔ chiefFactorSatellite s N ∧ chiefFactorSatellite s (G ⧸ N) :=
  ⟨fun hG ↦ ⟨isNormalSubgroupClosed_iff.mp (isNormalSubgroupClosed_chiefFactorSatellite s) G N hG,
      isQuotientClosed_iff.mp (isQuotientClosed_chiefFactorSatellite s) G N hG⟩,
    fun ⟨hN, hQ⟩ ↦ isExtensionClosed_iff.mp (isExtensionClosed_chiefFactorSatellite s) G N hN hQ⟩

/-- `chiefFactorSatellite s` is closed under binary direct products. -/
theorem chiefFactorSatellite.prod {s : GroupClass.{u}} {G H : Type u} [Group G] [Group H]
    (hG : chiefFactorSatellite s G) (hH : chiefFactorSatellite s H) :
    chiefFactorSatellite s (G × H) :=
  _root_.IsExtensionClosed.prod
    (isGroupClass_chiefFactorSatellite s) (isExtensionClosed_chiefFactorSatellite s) hG hH

/-- `chiefFactorSatellite s` is closed under finite indexed direct products. -/
theorem chiefFactorSatellite.pi {s : GroupClass.{u}} {ι : Type u} [Finite ι]
    {F : ι → Type u} [∀ i, Group (F i)] (hF : ∀ i, chiefFactorSatellite s (F i)) :
    chiefFactorSatellite s (∀ i, F i) := by
  have key : ∀ (n : ℕ) (L : Fin n → Type u) [∀ i, Group (L i)],
      (∀ i, chiefFactorSatellite s (L i)) → chiefFactorSatellite s (∀ i, L i) := by
    intro n
    induction n with
    | zero => intro L _ _; exact (isGroupClass_chiefFactorSatellite s).of_subsingleton _
    | succ n ih =>
      intro L _ hL
      let e : (∀ i, L i) ≃* (L 0 × ∀ i : Fin n, L i.succ) :=
        { (Fin.consEquiv L).symm with map_mul' := fun _ _ ↦ rfl }
      exact (isGroupClass_chiefFactorSatellite s).of_mulEquiv e.symm
        ((hL 0).prod (ih _ fun i ↦ hL i.succ))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : (∀ i, F i) ≃* (∀ j : Fin n, F (e.symm j)) :=
    { Equiv.piCongrLeft' F e with map_mul' := fun _ _ ↦ rfl }
  exact (isGroupClass_chiefFactorSatellite s).of_mulEquiv f.symm (key n _ fun _ ↦ hF _)

/-- The empty chief-factor satellite `chiefFactorSatellite ⊥` characterizes finite solvable
groups. -/
theorem chiefFactorSatellite_bot_iff {G : Type u} [Group G] :
    chiefFactorSatellite (⊥ : GroupClass.{u}) G ↔ Finite G ∧ Group.IsSolvable G := by
  rw [chiefFactorSatellite_iff_forall_compositionMultiplicity (s := ⊥) (fun _ h ↦ h)]
  refine and_congr_right fun hFin ↦ ?_
  obtain ⟨sG, hsG⟩ := Group.hasCompositionSeries_of_finite G
  rw [hsG.isSolvable_iff_forall_isMulCommutative_stepFactor]
  constructor
  · intro hall i
    by_contra hNotComm
    have hpos : 0 < Group.compositionMultiplicity (sG.StepFactor i) G := by
      rw [← sG.factorMultiplicity_eq_compositionMultiplicity (sG.StepFactor i) hsG,
        CompositionSeries.factorMultiplicity_def]
      have : Nonempty { j : Fin sG.length // Nonempty (sG.StepFactor j ≃* sG.StepFactor i) } :=
        ⟨⟨i, ⟨MulEquiv.refl _⟩⟩⟩
      exact Nat.card_pos
    exact hall (sG.StepFactor i) hpos hNotComm
  · intro hcomm A _ hpos hNA
    obtain ⟨i, ⟨e⟩⟩ := exists_stepFactor_mulEquiv_of_compositionMultiplicity_pos hsG hpos
    have : IsMulCommutative (sG.StepFactor i) := hcomm i
    exact hNA (isMulCommutative_of_mulEquiv e)

/-- The empty chief-factor satellite equals `finiteSolvableClass`. -/
theorem chiefFactorSatellite_bot_eq_finiteSolvableClass :
    chiefFactorSatellite (⊥ : GroupClass.{u}) = finiteSolvableClass.{u} := by
  ext G _
  exact chiefFactorSatellite_bot_iff

/-- Every finite solvable group belongs to `chiefFactorSatellite s` for every group class $s$. -/
theorem finiteSolvableClass_le_chiefFactorSatellite (s : GroupClass.{u}) :
    finiteSolvableClass.{u} ≤ chiefFactorSatellite s := by
  rw [← chiefFactorSatellite_bot_eq_finiteSolvableClass]
  exact chiefFactorSatellite_mono bot_le

/-- On finite groups, membership in `nonAbelianSimpleSubquotientClass s` implies membership in
`chiefFactorSatellite s`. -/
theorem chiefFactorSatellite_of_nonAbelianSimpleSubquotientClass {s : GroupClass.{u}}
    {G : Type u} [Group G] [Finite G] (h : nonAbelianSimpleSubquotientClass s G) :
    chiefFactorSatellite s G := by
  rw [chiefFactorSatellite_iff_forall_compositionMultiplicity_exists_mulEquiv]
  refine ⟨inferInstance, fun A _ hpos hNA ↦ ?_⟩
  obtain ⟨hFinA, hSimpA, hSubA⟩ :=
    finite_and_isSimpleSubquotient_of_compositionMultiplicity_pos hpos
  exact ⟨A, inferInstance, hFinA, hSimpA,
    (nonAbelianSimpleSubquotientClass_apply s G).mp h A hSubA hNA, ⟨MulEquiv.refl A⟩⟩

/-- The bundled formation associated to `chiefFactorSatellite s`. -/
@[expose] def chiefFactorSatelliteFormation (s : GroupClass.{u}) : Formation.{u} :=
  ⟨chiefFactorSatellite s, isFormation_chiefFactorSatellite s⟩

@[simp]
theorem chiefFactorSatelliteFormation_carrier (s : GroupClass.{u}) :
    (chiefFactorSatelliteFormation s).carrier = chiefFactorSatellite s := rfl

@[simp, grind =]
theorem mem_chiefFactorSatelliteFormation_iff (s : GroupClass.{u}) (G : Type u) [Group G] :
    (chiefFactorSatelliteFormation s : GroupClass.{u}) G ↔ chiefFactorSatellite s G := Iff.rfl

/-- `chiefFactorSatelliteFormation` is monotone with respect to class inclusion. -/
theorem chiefFactorSatelliteFormation_mono : Monotone chiefFactorSatelliteFormation.{u} :=
  fun _ _ hle ↦ chiefFactorSatellite_mono hle

/-- At $s = \bot$, `chiefFactorSatelliteFormation` equals `finiteSolvableFormation`. -/
theorem chiefFactorSatelliteFormation_bot_eq_finiteSolvableFormation :
    chiefFactorSatelliteFormation (⊥ : GroupClass.{u}) = finiteSolvableFormation.{u} :=
  Formation.ext chiefFactorSatellite_bot_eq_finiteSolvableClass

/-- `finiteSolvableFormation` is contained in `chiefFactorSatelliteFormation s` for every $s$. -/
theorem finiteSolvableFormation_le_chiefFactorSatelliteFormation (s : GroupClass.{u}) :
    finiteSolvableFormation.{u} ≤ chiefFactorSatelliteFormation s :=
  finiteSolvableClass_le_chiefFactorSatellite s

end ChiefFactorSatellite

/-! ### 4. Non-abelian composition factors and finite chief extension formations -/

section ChiefExtensionFormation

/-- The class of finite non-abelian simple groups that occur with positive Jordan–Hölder
multiplicity in some finite group of $\mathfrak{C}$. -/
def nonAbelianCompositionFactors (ℭ : GroupClass.{u}) : GroupClass.{u} :=
  fun A _ ↦ Finite A ∧ IsSimpleGroup A ∧ ¬ IsMulCommutative A ∧
    ∃ (G : Type u) (_ : Group G), Finite G ∧ ℭ G ∧ 0 < Group.compositionMultiplicity A G

theorem nonAbelianCompositionFactors_def (ℭ : GroupClass.{u}) :
    nonAbelianCompositionFactors ℭ = fun (A : Type u) [Group A] ↦
      Finite A ∧ IsSimpleGroup A ∧ ¬ IsMulCommutative A ∧
        ∃ (G : Type u) (_ : Group G), Finite G ∧ ℭ G ∧
          0 < Group.compositionMultiplicity A G := by rfl

@[simp, grind =]
theorem nonAbelianCompositionFactors_apply (ℭ : GroupClass.{u}) (A : Type u) [Group A] :
    nonAbelianCompositionFactors ℭ A ↔
      Finite A ∧ IsSimpleGroup A ∧ ¬ IsMulCommutative A ∧
        ∃ (G : Type u) (_ : Group G), Finite G ∧ ℭ G ∧
          0 < Group.compositionMultiplicity A G := Iff.rfl

/-- `nonAbelianCompositionFactors` is monotone with respect to class inclusion. -/
theorem nonAbelianCompositionFactors_mono : Monotone nonAbelianCompositionFactors.{u} :=
  fun _ _ hle _ _ ⟨hFinA, hSimpA, hNA, G, instG, hFinG, hG, hpos⟩ ↦
    ⟨hFinA, hSimpA, hNA, G, instG, hFinG, hle G instG hG, hpos⟩

/-- `nonAbelianCompositionFactors ℭ` is closed under group isomorphisms. -/
theorem nonAbelianCompositionFactors_of_mulEquiv {ℭ : GroupClass.{u}} {A B : Type u}
    [Group A] [Group B] (e : A ≃* B) (hA : nonAbelianCompositionFactors ℭ A) :
    nonAbelianCompositionFactors ℭ B := by
  obtain ⟨hFinA, hSimpA, hNA, G, instG, hFinG, hG, hpos⟩ := hA
  refine ⟨@Finite.of_equiv _ _ hFinA e.toEquiv, e.symm.isSimpleGroup,
    fun hCB ↦ hNA (@isMulCommutative_of_mulEquiv _ _ _ _ hCB e.symm), G, instG, hFinG, hG, ?_⟩
  rwa [← Group.compositionMultiplicity_congr_left G e]

/-- The *finite chief extension class* of $\mathfrak{C}$, defined as the chief-factor satellite of
`nonAbelianCompositionFactors ℭ`. -/
def chiefExtensionClassOf (ℭ : GroupClass.{u}) : GroupClass.{u} :=
  chiefFactorSatellite (nonAbelianCompositionFactors ℭ)

theorem chiefExtensionClassOf_def (ℭ : GroupClass.{u}) :
    chiefExtensionClassOf ℭ = chiefFactorSatellite (nonAbelianCompositionFactors ℭ) := by rfl

theorem chiefExtensionClassOf_apply (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    chiefExtensionClassOf ℭ G ↔ chiefFactorSatellite (nonAbelianCompositionFactors ℭ) G := Iff.rfl

/-- `chiefExtensionClassOf` is monotone with respect to class inclusion. -/
theorem chiefExtensionClassOf_mono : Monotone chiefExtensionClassOf.{u} :=
  fun _ _ hle ↦ chiefFactorSatellite_mono (nonAbelianCompositionFactors_mono hle)

/-- Jordan–Hölder factor-multiplicity characterization of `chiefExtensionClassOf ℭ`. -/
theorem chiefExtensionClassOf_iff_forall_compositionMultiplicity {ℭ : GroupClass.{u}}
    {G : Type u} [Group G] :
    chiefExtensionClassOf ℭ G ↔
      Finite G ∧
        ∀ (A : Type u) [Group A],
          0 < Group.compositionMultiplicity A G → ¬ IsMulCommutative A →
          nonAbelianCompositionFactors ℭ A :=
  chiefFactorSatellite_iff_forall_compositionMultiplicity
    fun e h ↦ nonAbelianCompositionFactors_of_mulEquiv e h

/-- `chiefExtensionClassOf ℭ` is an isomorphism-closed group class. -/
theorem isGroupClass_chiefExtensionClassOf (ℭ : GroupClass.{u}) :
    IsGroupClass (chiefExtensionClassOf ℭ) :=
  isGroupClass_chiefFactorSatellite (nonAbelianCompositionFactors ℭ)

/-- `chiefExtensionClassOf ℭ` is normal-subgroup-closed. -/
theorem isNormalSubgroupClosed_chiefExtensionClassOf (ℭ : GroupClass.{u}) :
    IsNormalSubgroupClosed (chiefExtensionClassOf ℭ) :=
  isNormalSubgroupClosed_chiefFactorSatellite (nonAbelianCompositionFactors ℭ)

/-- `chiefExtensionClassOf ℭ` is quotient-closed. -/
theorem isQuotientClosed_chiefExtensionClassOf (ℭ : GroupClass.{u}) :
    IsQuotientClosed (chiefExtensionClassOf ℭ) :=
  isQuotientClosed_chiefFactorSatellite (nonAbelianCompositionFactors ℭ)

/-- `chiefExtensionClassOf ℭ` is extension-closed. -/
theorem isExtensionClosed_chiefExtensionClassOf (ℭ : GroupClass.{u}) :
    IsExtensionClosed (chiefExtensionClassOf ℭ) :=
  isExtensionClosed_chiefFactorSatellite (nonAbelianCompositionFactors ℭ)

/-- `chiefExtensionClassOf ℭ` is $R_0$-closed. -/
theorem isSubdirectClosed_chiefExtensionClassOf (ℭ : GroupClass.{u}) :
    IsSubdirectClosed (chiefExtensionClassOf ℭ) :=
  isSubdirectClosed_chiefFactorSatellite (nonAbelianCompositionFactors ℭ)

/-- `chiefExtensionClassOf ℭ` is a formation. -/
theorem isFormation_chiefExtensionClassOf (ℭ : GroupClass.{u}) :
    IsFormation (chiefExtensionClassOf ℭ) :=
  isFormation_chiefFactorSatellite (nonAbelianCompositionFactors ℭ)

/-- Every finite solvable group belongs to `chiefExtensionClassOf ℭ`. -/
theorem finiteSolvableClass_le_chiefExtensionClassOf (ℭ : GroupClass.{u}) :
    finiteSolvableClass.{u} ≤ chiefExtensionClassOf ℭ :=
  finiteSolvableClass_le_chiefFactorSatellite (nonAbelianCompositionFactors ℭ)

/-- Every finite group in $\mathfrak{C}$ belongs to `chiefExtensionClassOf ℭ`. -/
theorem mem_chiefExtensionClassOf_of_mem {ℭ : GroupClass.{u}} {G : Type u} [Group G] [Finite G]
    (hG : ℭ G) : chiefExtensionClassOf ℭ G := by
  rw [chiefExtensionClassOf_iff_forall_compositionMultiplicity]
  refine ⟨inferInstance, fun A _ hpos hNA ↦ ?_⟩
  obtain ⟨hFinA, hSimpA, _⟩ := finite_and_isSimpleSubquotient_of_compositionMultiplicity_pos hpos
  exact ⟨hFinA, hSimpA, hNA, G, inferInstance, inferInstance, hG, hpos⟩

/-- If every group in $\mathfrak{C}$ is finite, then $\mathfrak{C} \le
\mathrm{chiefExtensionClassOf}(\mathfrak{C})$. -/
theorem le_chiefExtensionClassOf_of_forall_finite {ℭ : GroupClass.{u}}
    (hfin : ∀ (G : Type u) [Group G], ℭ G → Finite G) :
    ℭ ≤ chiefExtensionClassOf ℭ :=
  fun G _ hG ↦ by
    have := hfin G hG
    exact mem_chiefExtensionClassOf_of_mem hG

/-- The bundled finite chief extension formation of $\mathfrak{C}$. -/
@[expose] def chiefExtensionFormationOf (ℭ : GroupClass.{u}) : Formation.{u} :=
  chiefFactorSatelliteFormation (nonAbelianCompositionFactors ℭ)

@[simp]
theorem chiefExtensionFormationOf_carrier (ℭ : GroupClass.{u}) :
    (chiefExtensionFormationOf ℭ).carrier = chiefExtensionClassOf ℭ := by rfl

@[simp, grind =]
theorem mem_chiefExtensionFormationOf_iff (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    (chiefExtensionFormationOf ℭ : GroupClass.{u}) G ↔ chiefExtensionClassOf ℭ G := Iff.rfl

/-- `chiefExtensionFormationOf` is monotone with respect to class inclusion. -/
theorem chiefExtensionFormationOf_mono : Monotone chiefExtensionFormationOf.{u} :=
  fun _ _ hle ↦ chiefExtensionClassOf_mono hle

/-- `finiteSolvableFormation` is contained in `chiefExtensionFormationOf ℭ` for every
$\mathfrak{C}$. -/
theorem finiteSolvableFormation_le_chiefExtensionFormationOf (ℭ : GroupClass.{u}) :
    finiteSolvableFormation.{u} ≤ chiefExtensionFormationOf ℭ :=
  finiteSolvableClass_le_chiefExtensionClassOf ℭ

end ChiefExtensionFormation

/-! ### 5. Concrete `[Nontrivial]` separation witness on $A_6$ -/

section AlternatingGroupFinSixWitness

private noncomputable def alternatingGroupFinFiveToSixHom :
    alternatingGroup (Fin 5) →* alternatingGroup (Fin 6) where
  toFun g := ⟨Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb g.1, by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.viaEmbeddingHom_apply,
      Equiv.Perm.viaEmbedding, Equiv.Perm.sign_extendDomain]
    exact Equiv.Perm.mem_alternatingGroup.mp g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)

private lemma alternatingGroupFinFiveToSixHom_injective :
    Function.Injective alternatingGroupFinFiveToSixHom :=
  fun _ _ hxy ↦ Subtype.ext
    (Equiv.Perm.viaEmbeddingHom_injective Fin.castSuccEmb (congrArg Subtype.val hxy))

private lemma isEmpty_alternatingGroup_fin_five_mulEquiv_six :
    IsEmpty (alternatingGroup (Fin 5) ≃* alternatingGroup (Fin 6)) := by
  refine ⟨fun e ↦ ?_⟩
  have h5 := two_mul_nat_card_alternatingGroup (α := Fin 5)
  have h6 := two_mul_nat_card_alternatingGroup (α := Fin 6)
  rw [Nat.card_perm, Nat.card_fin] at h5 h6
  change 2 * Nat.card (alternatingGroup (Fin 5)) = Nat.factorial 5 at h5
  change 2 * Nat.card (alternatingGroup (Fin 6)) = Nat.factorial 6 at h6
  rw [Nat.card_congr e.toEquiv] at h5
  have hpos : 0 < Nat.factorial 5 := Nat.factorial_pos 5
  have hsucc : Nat.factorial 6 = 6 * Nat.factorial 5 := Nat.factorial_succ 5
  omega

/-- **Separation witness on $A_6$**: for the isomorphism class $s$ of $A_6$, the nontrivial
simple group $A_6$ belongs to `chiefFactorSatellite s` (since its unique composition factor is
$A_6$), yet does *not* belong to `nonAbelianSimpleSubquotientClass s` (since
$A_5 \hookrightarrow A_6$ is a non-abelian simple subquotient not isomorphic to $A_6$). -/
theorem chiefFactorSatellite_and_not_nonAbelianSimpleSubquotientClass_alternatingGroup_fin_six :
    chiefFactorSatellite (fun A _ ↦ Nonempty (A ≃* alternatingGroup (Fin 6)))
        (alternatingGroup (Fin 6)) ∧
      ¬ nonAbelianSimpleSubquotientClass
          (fun A _ ↦ Nonempty (A ≃* alternatingGroup (Fin 6)))
          (alternatingGroup (Fin 6)) := by
  let A6 := alternatingGroup (Fin 6)
  let A5 := alternatingGroup (Fin 5)
  have hSimp6 : IsSimpleGroup A6 := alternatingGroup.isSimpleGroup (by simp)
  have hSimp5 : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  constructor
  · rw [chiefFactorSatellite_iff_forall_compositionMultiplicity
      (fun e ⟨f⟩ ↦ ⟨e.symm.trans f⟩)]
    refine ⟨inferInstance, fun A _ hpos _ ↦ ?_⟩
    obtain ⟨e⟩ := compositionMultiplicity_pos_iff_of_isSimpleGroup.mp hpos
    exact ⟨e.symm⟩
  · intro hComp
    have hSub : IsSimpleSubquotient A5 A6 :=
      (IsSimpleSubquotient.self A5).of_injective alternatingGroupFinFiveToSixHom_injective
    have hNotComm5 : ¬ IsMulCommutative A5 :=
      Group.IsNonabelianSimple.not_isMulCommutative (G := A5)
    obtain ⟨e⟩ := (nonAbelianSimpleSubquotientClass_apply _ A6).mp hComp A5 hSub hNotComm5
    exact isEmpty_alternatingGroup_fin_five_mulEquiv_six.false e

/-- For the isomorphism class of $A_6$, `chiefFactorSatellite` is not subgroup-closed (even though
it is normal-subgroup-closed). -/
theorem not_isSubgroupClosed_chiefFactorSatellite_alternatingGroup_fin_six :
    ¬ IsSubgroupClosed
      (chiefFactorSatellite (fun (A : Type) _ ↦ Nonempty (A ≃* alternatingGroup (Fin 6)))) := by
  intro hSub
  obtain ⟨hA6, _⟩ :=
    chiefFactorSatellite_and_not_nonAbelianSimpleSubquotientClass_alternatingGroup_fin_six
  let H := alternatingGroupFinFiveToSixHom.range
  have hH : chiefFactorSatellite (fun A _ ↦ Nonempty (A ≃* alternatingGroup (Fin 6))) H :=
    isSubgroupClosed_iff.mp hSub ↥(alternatingGroup (Fin 6)) H hA6
  let e5 : alternatingGroup (Fin 5) ≃* H :=
    MulEquiv.ofBijective alternatingGroupFinFiveToSixHom.rangeRestrict
      ⟨fun _ _ h ↦ alternatingGroupFinFiveToSixHom_injective (congrArg Subtype.val h),
        alternatingGroupFinFiveToSixHom.rangeRestrict_surjective⟩
  have hA5 := (isGroupClass_chiefFactorSatellite _).of_mulEquiv e5.symm hH
  rw [chiefFactorSatellite_iff_forall_compositionMultiplicity
    (fun e ⟨f⟩ ↦ ⟨e.symm.trans f⟩)] at hA5
  have hSimp5 : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hpos5 : 0 < Group.compositionMultiplicity (alternatingGroup (Fin 5))
      (alternatingGroup (Fin 5)) :=
    compositionMultiplicity_pos_iff_of_isSimpleGroup.mpr ⟨MulEquiv.refl _⟩
  obtain ⟨e⟩ := hA5.2 (alternatingGroup (Fin 5)) hpos5
    (Group.IsNonabelianSimple.not_isMulCommutative (G := alternatingGroup (Fin 5)))
  exact isEmpty_alternatingGroup_fin_five_mulEquiv_six.false e

end AlternatingGroupFinSixWitness

end
