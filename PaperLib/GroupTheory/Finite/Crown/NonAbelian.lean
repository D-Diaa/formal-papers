module

public import PaperLib.GroupTheory.Finite.Crown.CrownBasedPower

import PaperLib.GroupTheory.Finite.OreTheorem

/-!
# Jiménez-Seral–Lafuente $G$-Equivalence and Split Non-Abelian Crowns

This module develops Jiménez-Seral–Lafuente $G$-equivalence of multiplicative $G$-groups (via split
semidirect-product diagrams and $1$-cocycle inner perturbations) together with the existence and
non-generation lifting theorem for split non-abelian crowns in nontrivial finite groups with
trivial solvable radical.

## Main declarations

- `Group.AreGEquivalent`, `Group.areGEquivalent_def`, `Group.areGEquivalent_iff`,
  `Group.AreGEquivalent.refl`, `Group.AreGEquivalent.symm`, `Group.AreGEquivalent.trans`,
  `Group.areGEquivalent_iff_exists_cocycle`, `Group.AreGEquivalent.of_equivariant`,
  `Group.areGEquivalent_iff_exists_equivariant_of_commGroup`.
- `Group.IsMonolithicNonabelianSocle.not_isSolvable`,
  `Group.not_exists_normal_isMonolithicNonabelianSocle_of_isSolvable`,
  `Group.exists_split_nonAbelianCrown_of_solvableRadical_eq_bot`.
- Concrete `[Nontrivial]` positive, negative, and hypothesis-sharpness witnesses:
  `Group.areGEquivalent_top_alternatingGroup_fin_five`,
  `Group.not_areGEquivalent_alternatingGroup_perm_fin_three`,
  `Group.exists_split_nonAbelianCrown_alternatingGroup_fin_five`,
  `Group.not_exists_split_nonAbelianCrown_multiplicative_zmod_two`.
-/

@[expose] public section

open scoped IsMulCommutative commutatorElement Pointwise

namespace Group

/-! ### 1. Jiménez-Seral–Lafuente $G$-Equivalence of $G$-Groups -/

section GEquivalenceDefs
variable (G A B : Type*) [Group G] [Group A] [Group B]
  [MulDistribMulAction G A] [MulDistribMulAction G B]

/-- **Jiménez-Seral–Lafuente $G$-Equivalence**: two multiplicative $G$-groups `A` and `B` are
$G$-equivalent if there exist group isomorphisms `φ : A ≃* B` and
`Φ : A ⋊[MulDistribMulAction.toMulAut G A] G ≃* B ⋊[MulDistribMulAction.toMulAut G B] G` making
the canonical split short exact sequence diagram commute. -/
def AreGEquivalent : Prop :=
  ∃ (φ : A ≃* B)
    (Φ : A ⋊[MulDistribMulAction.toMulAut G A] G ≃* B ⋊[MulDistribMulAction.toMulAut G B] G),
    (∀ a : A, Φ (SemidirectProduct.inl a) = SemidirectProduct.inl (φ a)) ∧
    ∀ x : A ⋊[MulDistribMulAction.toMulAut G A] G,
      SemidirectProduct.rightHom (Φ x) = SemidirectProduct.rightHom x

/-- Definitional formula for `Group.AreGEquivalent`. -/
theorem areGEquivalent_def :
    AreGEquivalent G A B =
      ∃ (φ : A ≃* B)
        (Φ : A ⋊[MulDistribMulAction.toMulAut G A] G ≃* B ⋊[MulDistribMulAction.toMulAut G B] G),
        (∀ a : A, Φ (SemidirectProduct.inl a) = SemidirectProduct.inl (φ a)) ∧
        ∀ x : A ⋊[MulDistribMulAction.toMulAut G A] G,
          SemidirectProduct.rightHom (Φ x) = SemidirectProduct.rightHom x := rfl

@[simp, grind =] theorem areGEquivalent_iff :
    AreGEquivalent G A B ↔
      ∃ (φ : A ≃* B)
        (Φ : A ⋊[MulDistribMulAction.toMulAut G A] G ≃* B ⋊[MulDistribMulAction.toMulAut G B] G),
        (∀ a : A, Φ (SemidirectProduct.inl a) = SemidirectProduct.inl (φ a)) ∧
        ∀ x : A ⋊[MulDistribMulAction.toMulAut G A] G,
          SemidirectProduct.rightHom (Φ x) = SemidirectProduct.rightHom x := Iff.rfl

end GEquivalenceDefs

section GEquivalenceRefl
variable (G A : Type*) [Group G] [Group A] [MulDistribMulAction G A]

/-- Every $G$-group is $G$-equivalent to itself. -/
@[refl] theorem AreGEquivalent.refl : AreGEquivalent G A A :=
  ⟨MulEquiv.refl A, MulEquiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩

end GEquivalenceRefl

section GEquivalenceLemmas
variable {G A B : Type*} [Group G] [Group A] [Group B]
  [MulDistribMulAction G A] [MulDistribMulAction G B]

/-- Symmetry of `Group.AreGEquivalent`. -/
@[symm] theorem AreGEquivalent.symm (h : AreGEquivalent G A B) : AreGEquivalent G B A := by
  obtain ⟨φ, Φ, hinl, hright⟩ := h
  exact ⟨φ.symm, Φ.symm,
    fun b ↦ Φ.injective (by rw [Φ.apply_symm_apply, hinl, φ.apply_symm_apply]),
    fun y ↦ (hright (Φ.symm y)).symm.trans (by rw [Φ.apply_symm_apply])⟩

/-- Transitivity of `Group.AreGEquivalent`. -/
@[trans] theorem AreGEquivalent.trans {C : Type*} [Group C] [MulDistribMulAction G C]
    (h₁ : AreGEquivalent G A B) (h₂ : AreGEquivalent G B C) : AreGEquivalent G A C := by
  obtain ⟨φ₁, Φ₁, hinl₁, hright₁⟩ := h₁; obtain ⟨φ₂, Φ₂, hinl₂, hright₂⟩ := h₂
  exact ⟨φ₁.trans φ₂, Φ₁.trans Φ₂, fun a ↦ by simp [hinl₁, hinl₂],
    fun x ↦ by simp [hright₁, hright₂]⟩

/-- **1-Cocycle Characterization of `Group.AreGEquivalent`**: two $G$-groups `A` and `B` are
$G$-equivalent if and only if there exist a group isomorphism `φ : A ≃* B` and a $1$-cocycle
`c : G → B` intertwining the $G$-actions up to inner conjugation by `c g`. -/
theorem areGEquivalent_iff_exists_cocycle :
    AreGEquivalent G A B ↔
      ∃ (φ : A ≃* B) (c : G → B),
        (∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ * g₁ • c g₂) ∧
        ∀ (g : G) (a : A), φ (g • a) = c g * (g • φ a) * (c g)⁻¹ := by
  refine ⟨fun ⟨φ, Φ, hinl, hright⟩ ↦ ?_, fun ⟨φ, c, hcoc, hconj⟩ ↦ ?_⟩
  · refine ⟨φ, fun g ↦ (Φ (SemidirectProduct.inr g)).left, fun g₁ g₂ ↦ ?_, fun g a ↦ ?_⟩
    · have hm : Φ (SemidirectProduct.inr (g₁ * g₂)) =
          Φ (SemidirectProduct.inr g₁) * Φ (SemidirectProduct.inr g₂) := by rw [map_mul, map_mul]
      have hr₁ : (Φ (SemidirectProduct.inr g₁)).right = g₁ := hright (SemidirectProduct.inr g₁)
      have hl := congr_arg SemidirectProduct.left hm; rwa [SemidirectProduct.mul_left, hr₁] at hl
    · have hrel : SemidirectProduct.inr g *
          (SemidirectProduct.inl a : A ⋊[MulDistribMulAction.toMulAut G A] G) *
          (SemidirectProduct.inr g)⁻¹ = SemidirectProduct.inl (g • a) := by ext <;> simp
      have hΦ := congr_arg Φ hrel; rw [hinl (g • a), map_mul, map_mul, map_inv, hinl a] at hΦ
      have hr : (Φ (SemidirectProduct.inr g)).right = g := hright (SemidirectProduct.inr g)
      have hl := congr_arg SemidirectProduct.left hΦ.symm
      simp only [SemidirectProduct.left_inl, SemidirectProduct.mul_left,
        SemidirectProduct.inv_left, SemidirectProduct.right_inl, SemidirectProduct.mul_right,
        mul_one, hr, MulDistribMulAction.toMulAut_apply] at hl
      rw [hl]; change (Φ (SemidirectProduct.inr g)).left * (g • φ a) *
        (g • (g⁻¹ • (Φ (SemidirectProduct.inr g)).left⁻¹)) = _; rw [smul_inv_smul]
  · have hc1 : c 1 = 1 := by
      have h := hcoc 1 1; rw [mul_one, one_smul] at h
      simpa using congr_arg ((c 1)⁻¹ * ·) h.symm
    let toFun : A ⋊[MulDistribMulAction.toMulAut G A] G →
        B ⋊[MulDistribMulAction.toMulAut G B] G := fun x ↦ ⟨φ x.left * c x.right, x.right⟩
    let invFun : B ⋊[MulDistribMulAction.toMulAut G B] G →
        A ⋊[MulDistribMulAction.toMulAut G A] G :=
      fun y ↦ ⟨φ.symm (y.left * (c y.right)⁻¹), y.right⟩
    let Φ : A ⋊[MulDistribMulAction.toMulAut G A] G ≃* B ⋊[MulDistribMulAction.toMulAut G B] G :=
      { toFun := toFun, invFun := invFun
        left_inv := fun x ↦ SemidirectProduct.ext
          (by dsimp only [toFun, invFun]; rw [mul_inv_cancel_right, φ.symm_apply_apply]) rfl
        right_inv := fun y ↦ SemidirectProduct.ext
          (by dsimp only [toFun, invFun]; rw [φ.apply_symm_apply, inv_mul_cancel_right]) rfl
        map_mul' := fun x y ↦ SemidirectProduct.ext (by
          dsimp only [toFun]; simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            MulDistribMulAction.toMulAut_apply, map_mul, hcoc]
          change φ x.left * φ (x.right • y.left) * (c x.right * x.right • c y.right) =
            φ x.left * c x.right * (x.right • φ y.left * x.right • c y.right)
          rw [hconj x.right y.left]; group) rfl }
    exact ⟨φ, Φ, fun a ↦ SemidirectProduct.ext (by dsimp only [Φ, toFun]; simp [hc1]) rfl,
      fun _ ↦ rfl⟩

/-- Any $G$-equivariant isomorphism `φ : A ≃* B` induces `Group.AreGEquivalent G A B`. -/
theorem AreGEquivalent.of_equivariant (φ : A ≃* B) (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) :
    AreGEquivalent G A B :=
  areGEquivalent_iff_exists_cocycle.mpr
    ⟨φ, fun _ ↦ 1, fun _ _ ↦ by simp, fun g a ↦ by simp [hφ g a]⟩

end GEquivalenceLemmas

section GEquivalenceAbelian
variable {G A B : Type*} [Group G] [Group A] [CommGroup B]
  [MulDistribMulAction G A] [MulDistribMulAction G B]

/-- When `B` is commutative, `Group.AreGEquivalent G A B` reduces to $G$-equivariant isomorphism. -/
theorem areGEquivalent_iff_exists_equivariant_of_commGroup :
    AreGEquivalent G A B ↔ ∃ φ : A ≃* B, ∀ (g : G) (a : A), φ (g • a) = g • φ a := by
  rw [areGEquivalent_iff_exists_cocycle]
  exact ⟨fun ⟨φ, c, _, hconj⟩ ↦ ⟨φ, fun g a ↦ by rw [hconj g a, mul_right_comm, mul_inv_cancel,
      one_mul]⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ, fun _ ↦ 1, fun _ _ ↦ by simp, fun g a ↦ by simp [hφ g a]⟩⟩

end GEquivalenceAbelian

/-! ### 2. Split Non-Abelian Crowns Under Trivial Solvable Radical -/

/-- No monolithic group with non-abelian socle is solvable. -/
theorem IsMonolithicNonabelianSocle.not_isSolvable {L : Type*} [Group L]
    [hL : IsMonolithicNonabelianSocle L] : ¬ IsSolvable L := fun _ ↦ by
  have hcomm_min : ∀ M : Subgroup L, PaperLib.Subgroup.IsMinimalNormal M → IsMulCommutative M :=
    fun M hM ↦
      hM.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_right fun ⟨hperf, _⟩ ↦ by
        have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM.ne_bot
        exact IsPerfect.not_isSolvable M (isSolvable_of_isSolvable_injective M.subtype_injective)
  have hpair : ∀ M N : Subgroup L,
      PaperLib.Subgroup.IsMinimalNormal M → PaperLib.Subgroup.IsMinimalNormal N →
      N ≤ Subgroup.centralizer (M : Set L) := fun M N hM hN ↦ by
    have := hM.normal; have := hN.normal
    by_cases hMN : N = M
    · subst hMN; have := hcomm_min N hN
      exact Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
    · refine Subgroup.commutator_eq_bot_iff_le_centralizer.mp (le_bot_iff.mp ?_)
      rw [← hN.inf_eq_bot_of_ne hM hMN]
      exact le_inf (Subgroup.commutator_le_left N M) (Subgroup.commutator_le_right N M)
  have hleN : ∀ N : Subgroup L, PaperLib.Subgroup.IsMinimalNormal N →
      Subgroup.socle L ≤ Subgroup.centralizer (N : Set L) :=
    fun N hN ↦ Subgroup.socle_le_iff.mpr fun M hM ↦ hpair N M hN hM
  have hsoc_le : Subgroup.socle L ≤ Subgroup.centralizer (Subgroup.socle L : Set L) :=
    Subgroup.socle_le_iff.mpr fun N hN x hx ↦ Subgroup.mem_centralizer_iff.mpr fun s hs ↦
      (Subgroup.mem_centralizer_iff.mp (hleN N hN hs) x hx).symm
  exact hL.not_isMulCommutative_socle (Subgroup.le_centralizer_iff_isMulCommutative.mp hsoc_le)

/-- No normal quotient of a solvable group can be monolithic with non-abelian socle. -/
theorem not_exists_normal_isMonolithicNonabelianSocle_of_isSolvable
    (G : Type*) [Group G] [IsSolvable G] :
    ¬ ∃ (K₀ : Subgroup G) (hK₀ : K₀.Normal),
      @IsMonolithicNonabelianSocle (G ⧸ K₀) (@QuotientGroup.Quotient.group _ _ K₀ hK₀) := by
  rintro ⟨K₀, hK₀, hL₀⟩
  have := hK₀
  exact @IsMonolithicNonabelianSocle.not_isSolvable (G ⧸ K₀) _ hL₀ inferInstance

section SplitNonAbelianCrowns

private def IsMonolithicKernel {G : Type*} [Group G] (K : Subgroup G) : Prop :=
  ∃ h : K.Normal, @IsMonolithicNonabelianSocle (G ⧸ K) (@QuotientGroup.Quotient.group _ _ K h)

private def monolithicPreimage {G : Type*} [Group G] (K : Subgroup G) [K.Normal] : Subgroup G :=
  (Subgroup.socle (G ⧸ K)).comap (QuotientGroup.mk' K)

private def MonolithicRel {G : Type*} [Group G] (K₁ K₂ : Subgroup G) [K₁.Normal] [K₂.Normal] :
    Prop :=
  ∃ e : G ⧸ K₁ ≃* G ⧸ K₂, ∀ g : G,
    QuotientGroup.mk (s := Subgroup.socle (G ⧸ K₂)) (e (QuotientGroup.mk' K₁ g)) =
      QuotientGroup.mk (QuotientGroup.mk' K₂ g)

private lemma MonolithicRel.refl {G : Type*} [Group G] (K : Subgroup G) [K.Normal] :
    MonolithicRel K K := ⟨MulEquiv.refl _, fun _ ↦ rfl⟩

private lemma MonolithicRel.symm {G : Type*} [Group G] {K₁ K₂ : Subgroup G} [K₁.Normal] [K₂.Normal]
    (h : MonolithicRel K₁ K₂) : MonolithicRel K₂ K₁ := by
  obtain ⟨e, he⟩ := h; refine ⟨e.symm, fun g ↦ QuotientGroup.eq.mpr ?_⟩
  have h1 := Subgroup.mem_map_of_mem (e.symm : G ⧸ K₂ →* G ⧸ K₁) (QuotientGroup.eq.mp (he g).symm)
  simpa [e.symm.map_socle] using h1

private lemma MonolithicRel.trans {G : Type*} [Group G] {K₁ K₂ K₃ : Subgroup G}
    [K₁.Normal] [K₂.Normal] [K₃.Normal]
    (h₁ : MonolithicRel K₁ K₂) (h₂ : MonolithicRel K₂ K₃) : MonolithicRel K₁ K₃ := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.trans e₂, fun g ↦ (QuotientGroup.eq.mpr ?_).trans (he₂ g)⟩
  have h1 := Subgroup.mem_map_of_mem (e₂ : G ⧸ K₂ →* G ⧸ K₃) (QuotientGroup.eq.mp (he₁ g))
  rwa [e₂.map_socle, map_mul, map_inv] at h1

private lemma MonolithicRel.monolithicPreimage_eq {G : Type*} [Group G] {K₁ K₂ : Subgroup G}
    [K₁.Normal] [K₂.Normal] (h : MonolithicRel K₁ K₂) :
    monolithicPreimage K₁ = monolithicPreimage K₂ := by
  obtain ⟨e, he⟩ := h; ext g
  change QuotientGroup.mk' K₁ g ∈ Subgroup.socle (G ⧸ K₁) ↔
    QuotientGroup.mk' K₂ g ∈ Subgroup.socle (G ⧸ K₂)
  have hmem : QuotientGroup.mk' K₁ g ∈ Subgroup.socle (G ⧸ K₁) ↔
      e (QuotientGroup.mk' K₁ g) ∈ Subgroup.socle (G ⧸ K₂) :=
    ⟨fun hg ↦ e.map_socle ▸ Subgroup.mem_map_of_mem (e : G ⧸ K₁ →* G ⧸ K₂) hg,
      fun hg ↦ by
        have h1 := Subgroup.mem_map_of_mem (e.symm : G ⧸ K₂ →* G ⧸ K₁) hg
        simpa [e.symm.map_socle] using h1⟩
  rw [hmem, ← QuotientGroup.eq_one_iff, he g, QuotientGroup.eq_one_iff]

private lemma commutatorElement_mem_of_normal {G : Type*} [Group G] {H : Subgroup G} [hH : H.Normal]
    {a : G} (ha : a ∈ H) (g : G) : ⁅a, g⁆ ∈ H := by
  have heq : ⁅a, g⁆ = a * (g * a⁻¹ * g⁻¹) := by rw [commutatorElement_def]; group
  rw [heq]; exact mul_mem ha (hH.conj_mem _ (inv_mem ha) g)

private lemma isMinimalNormal_map_mk'_of_inf_eq_bot {G : Type*} [Group G]
    {A K : Subgroup G} [K.Normal] (hA : PaperLib.Subgroup.IsMinimalNormal A) (hAK : A ⊓ K = ⊥) :
    PaperLib.Subgroup.IsMinimalNormal (A.map (QuotientGroup.mk' K)) := by
  have := hA.normal
  have hnorm : (A.map (QuotientGroup.mk' K)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective K)
  have hne : A.map (QuotientGroup.mk' K) ≠ ⊥ := fun hbot ↦
    hA.ne_bot <| eq_bot_iff.mpr fun a ha ↦ by
      have hm : QuotientGroup.mk' K a ∈ (⊥ : Subgroup (G ⧸ K)) :=
        hbot ▸ Subgroup.mem_map_of_mem _ ha
      exact Subgroup.mem_bot.mp (hAK ▸ ⟨ha, (QuotientGroup.eq_one_iff a).mp hm⟩)
  refine ⟨hnorm, hne, fun N hN hNA ↦ ?_⟩
  rcases hA.eq_bot_or_eq_self
      (@Subgroup.normal_inf_normal _ _ (N.comap (QuotientGroup.mk' K)) A (hN.comap _) hA.normal)
      inf_le_right with hbot | hself
  · left; refine eq_bot_iff.mpr fun q hq ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp (hNA hq)
    have haN₀ : a ∈ N.comap (QuotientGroup.mk' K) ⊓ A := ⟨hq, ha⟩
    rw [hbot] at haN₀; simp [Subgroup.mem_bot.mp haN₀]
  · right; refine le_antisymm hNA ?_
    rintro _ ⟨a, ha, rfl⟩
    have haN₀ : a ∈ N.comap (QuotientGroup.mk' K) ⊓ A := by rw [hself]; exact ha
    exact haN₀.1

private lemma isMonolithicKernel_centralizer_of_solvableRadical_eq_bot
    {G : Type*} [Group G] [Finite G] (hsol : Subgroup.solvableRadical G = ⊥)
    {A : Subgroup G} (hA : PaperLib.Subgroup.IsMinimalNormal A) :
    IsMonolithicKernel (Subgroup.centralizer (A : Set G)) ∧
      A ⊓ Subgroup.centralizer (A : Set G) = ⊥ := by
  have := hA.normal; let C := Subgroup.centralizer (A : Set G)
  have hAC : A ⊓ C = ⊥ := eq_bot_iff.mpr fun x ⟨hxA, hxC⟩ ↦ by
    have hZ : (⟨x, hxA⟩ : A) ∈ Subgroup.center A := Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC y.1 y.2)
    rw [hA.center_eq_bot_of_solvableRadical_eq_bot hsol, Subgroup.mem_bot] at hZ
    exact Subgroup.mem_bot.mpr (congr_arg Subtype.val hZ)
  refine ⟨⟨inferInstance, ?_⟩, hAC⟩
  have hNmin : PaperLib.Subgroup.IsMinimalNormal (A.map (QuotientGroup.mk' C)) :=
    isMinimalNormal_map_mk'_of_inf_eq_bot hA hAC
  have := hNmin.normal
  have hcent : Subgroup.centralizer (A.map (QuotientGroup.mk' C) : Set (G ⧸ C)) = ⊥ := by
    refine eq_bot_iff.mpr fun q hq ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C q
    refine (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_centralizer_iff.mpr fun a ha ↦ ?_)
    have hc : ⁅QuotientGroup.mk' C a, QuotientGroup.mk' C g⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_centralizer_iff.mp hq _ (Subgroup.mem_map_of_mem _ ha))
    rw [← map_commutatorElement, QuotientGroup.mk'_apply] at hc
    have hmem : ⁅a, g⁆ ∈ A ⊓ C :=
      ⟨commutatorElement_mem_of_normal ha g, (QuotientGroup.eq_one_iff _).mp hc⟩
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hAC ▸ hmem))
  have hle_all : ∀ K : Subgroup (G ⧸ C), K.Normal → K ≠ ⊥ → A.map (QuotientGroup.mk' C) ≤ K :=
    fun K hKn hKne ↦ by
      rcases hNmin.eq_bot_or_eq_self (Subgroup.normal_inf_normal K _) inf_le_right with hbot | heq
      · exfalso; apply hKne
        rw [← le_bot_iff, ← hcent, ← Subgroup.commutator_eq_bot_iff_le_centralizer, ← le_bot_iff,
          ← hbot]
        exact le_inf (Subgroup.commutator_le_left _ _) (Subgroup.commutator_le_right _ _)
      · exact inf_eq_right.mp heq
  have hmon : IsMonolithic (G ⧸ C) :=
    ⟨ne_bot_of_le_ne_bot hNmin.ne_bot (le_monolith_iff.mpr fun K hKn hKne ↦ hle_all K hKn hKne)⟩
  have hsoc_eq : Subgroup.socle (G ⧸ C) = A.map (QuotientGroup.mk' C) :=
    le_antisymm (Subgroup.socle_le_iff.mpr fun M hM ↦
      ((hM.eq_bot_or_eq_self hNmin.normal (hle_all M hM.normal hM.ne_bot)).resolve_left
        hNmin.ne_bot).symm.le)
      (Subgroup.le_socle_of_isMinimalNormal hNmin)
  refine @IsMonolithicNonabelianSocle.mk _ _ hmon fun _ ↦ ?_
  have hAperf := hA.isPerfect_of_solvableRadical_eq_bot hsol
  have : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr hA.ne_bot
  let ψ : A →* Subgroup.socle (G ⧸ C) :=
    ((QuotientGroup.mk' C).comp A.subtype).codRestrict _ fun a ↦
      hsoc_eq ▸ Subgroup.mem_map_of_mem _ a.2
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ Subtype.ext <| mul_inv_eq_one.mp <| by
    have hmk : QuotientGroup.mk' C ((x : G) * (y : G)⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one]; exact congr_arg Subtype.val hxy
    rw [QuotientGroup.mk'_apply] at hmk
    exact Subgroup.mem_bot.mp (hAC ▸ ⟨mul_mem x.2 (Subgroup.inv_mem A y.2),
      (QuotientGroup.eq_one_iff _).mp hmk⟩)
  have : IsMulCommutative A := ⟨⟨fun x y ↦ hψ_inj (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  exact IsPerfect.not_isSolvable A (isSolvable_of_comm IsMulCommutative.is_comm.comm)

private lemma socle_le_map_finset_inf_of_forall {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} [K.Normal] [IsMonolithicNonabelianSocle (G ⧸ K)]
    (S : Finset (Subgroup G)) (hS_norm : ∀ A ∈ S, A.Normal) (hS_not_le : ∀ A ∈ S, ¬ A ≤ K) :
    Subgroup.socle (G ⧸ K) ≤ ((S.inf id ⊓ monolithicPreimage K).map (QuotientGroup.mk' K)) := by
  classical
  have hperf := IsMonolithicNonabelianSocle.isPerfect_socle (L := G ⧸ K)
  have hNN : ⁅Subgroup.socle (G ⧸ K), Subgroup.socle (G ⧸ K)⁆ = Subgroup.socle (G ⧸ K) := by
    have hm := congrArg (Subgroup.map (Subgroup.socle (G ⧸ K)).subtype) hperf.commutator_eq_top
    rwa [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top,
      Subgroup.range_subtype] at hm
  have hI_map : (monolithicPreimage K).map (QuotientGroup.mk' K) = Subgroup.socle (G ⧸ K) :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) _
  have hI_norm : (monolithicPreimage K).Normal :=
    (Subgroup.instNormalSocle (G := G ⧸ K)).comap (QuotientGroup.mk' K)
  suffices ∀ T : Finset (Subgroup G), (∀ A ∈ T, A.Normal) → (∀ A ∈ T, ¬ A ≤ K) →
      (T.inf id).Normal ∧ Subgroup.socle (G ⧸ K) ≤ (T.inf id).map (QuotientGroup.mk' K) by
    obtain ⟨hSn, hSle⟩ := this S hS_norm hS_not_le
    calc Subgroup.socle (G ⧸ K)
        = ⁅Subgroup.socle (G ⧸ K), Subgroup.socle (G ⧸ K)⁆ := hNN.symm
      _ ≤ ⁅(S.inf id).map (QuotientGroup.mk' K),
            (monolithicPreimage K).map (QuotientGroup.mk' K)⁆ := by
          rw [hI_map]; exact Subgroup.commutator_mono hSle le_rfl
      _ = ⁅S.inf id, monolithicPreimage K⁆.map (QuotientGroup.mk' K) :=
          (Subgroup.map_commutator _ _ _).symm
      _ ≤ (S.inf id ⊓ monolithicPreimage K).map (QuotientGroup.mk' K) :=
          Subgroup.map_mono (le_inf (Subgroup.commutator_le_left _ _)
            (Subgroup.commutator_le_right _ _))
  intro T; induction T using Finset.induction_on with
  | empty =>
    intro _ _; rw [Finset.inf_empty]
    refine ⟨inferInstance, ?_⟩
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective K)]; exact le_top
  | insert A T _ ih =>
    intro hTn hTle
    have hAn : A.Normal := hTn A (Finset.mem_insert_self A T)
    obtain ⟨hBn, hBle⟩ := ih (fun B hB ↦ hTn B (Finset.mem_insert_of_mem hB))
      (fun B hB ↦ hTle B (Finset.mem_insert_of_mem hB))
    have hAmap_norm : (A.map (QuotientGroup.mk' K)).Normal :=
      Subgroup.Normal.map hAn _ (QuotientGroup.mk'_surjective K)
    have hAmap_ne : A.map (QuotientGroup.mk' K) ≠ ⊥ := fun hbot ↦
      hTle A (Finset.mem_insert_self A T) fun a ha ↦ (QuotientGroup.eq_one_iff a).mp <|
        Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem _ ha)
    have hAle : Subgroup.socle (G ⧸ K) ≤ A.map (QuotientGroup.mk' K) :=
      IsMonolithicNonabelianSocle.le_of_normal_of_ne_bot hAmap_ne
    rw [Finset.inf_insert, id_eq]
    refine ⟨@Subgroup.normal_inf_normal _ _ A (T.inf id) hAn hBn, ?_⟩
    calc Subgroup.socle (G ⧸ K)
        = ⁅Subgroup.socle (G ⧸ K), Subgroup.socle (G ⧸ K)⁆ := hNN.symm
      _ ≤ ⁅A.map (QuotientGroup.mk' K), (T.inf id).map (QuotientGroup.mk' K)⁆ :=
          Subgroup.commutator_mono hAle hBle
      _ = ⁅A, T.inf id⁆.map (QuotientGroup.mk' K) := (Subgroup.map_commutator _ _ _).symm
      _ ≤ (A ⊓ T.inf id).map (QuotientGroup.mk' K) := Subgroup.map_mono
          (le_inf (@Subgroup.commutator_le_left _ _ A _ hAn)
            (@Subgroup.commutator_le_right _ _ A _ hBn))

private lemma not_le_of_not_monolithicRel_of_card_le {G : Type*} [Group G] [Finite G]
    {K₀ K K' : Subgroup G} [K₀.Normal] [K.Normal] [K'.Normal]
    [IsMonolithicNonabelianSocle (G ⧸ K)] [IsMonolithicNonabelianSocle (G ⧸ K')]
    (hrel : MonolithicRel K K₀) (hnot : ¬ MonolithicRel K' K₀)
    (hcard : Nat.card (monolithicPreimage K₀) ≤ Nat.card (monolithicPreimage K')) :
    ¬ K' ≤ K := fun hle ↦ by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hnot hrel
  · obtain ⟨x, hxK, hxK'⟩ := Set.exists_of_ssubset hlt
    have hKmap_norm : (K.map (QuotientGroup.mk' K')).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective K')
    have hKmap_ne : K.map (QuotientGroup.mk' K') ≠ ⊥ := fun hb ↦
      hxK' ((QuotientGroup.eq_one_iff x).mp
        (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem _ hxK)))
    have hsoc_le : Subgroup.socle (G ⧸ K') ≤ K.map (QuotientGroup.mk' K') :=
      IsMonolithicNonabelianSocle.le_of_normal_of_ne_bot hKmap_ne
    have hpre_le : monolithicPreimage K' ≤ K := fun g hg ↦ by
      obtain ⟨k, hk, hkg⟩ := Subgroup.mem_map.mp (hsoc_le hg)
      simpa using mul_mem hk (hle (QuotientGroup.eq.mp hkg))
    have hIK_eq : monolithicPreimage K = monolithicPreimage K₀ :=
      MonolithicRel.monolithicPreimage_eq hrel
    have hK_lt_I₀ : K < monolithicPreimage K₀ := by
      rw [← hIK_eq]; refine lt_of_le_of_ne (fun k hk ↦ by
        change QuotientGroup.mk' K k ∈ Subgroup.socle (G ⧸ K)
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff k).mpr hk]; exact one_mem _)
        fun heq ↦ ?_
      obtain ⟨q, hq, hq1⟩ := (Subgroup.socle (G ⧸ K)).bot_or_exists_ne_one.resolve_left
        (IsMonolithicNonabelianSocle.isMinimalNormal_socle (L := G ⧸ K)).ne_bot
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
      exact hq1 ((QuotientGroup.eq_one_iff g).mpr (heq ▸ hq))
    have hlt_I : monolithicPreimage K' < monolithicPreimage K₀ := lt_of_le_of_lt hpre_le hK_lt_I₀
    exact hlt_I.ne (Subgroup.eq_of_le_of_card_ge hlt_I.le hcard)

private lemma isMinimalNormal_comap_crownSocleSingle {G L : Type*} [Group G] [Group L] [Finite L]
    [hL : IsMonolithicNonabelianSocle L] {δ : ℕ} {j₀ : Fin δ}
    {U C : Subgroup G} [U.Normal] [C.Normal]
    {φ : G →* crownBasedPower L δ} (hφ_surj : Function.Surjective φ) (hRU : φ.ker ⊓ U = ⊥)
    (hSingle_le : (crownSocleSingle L j₀).range ≤ U.map φ)
    (hj₀_not : ¬ (crownSocleSingle L j₀).range ≤ (U ⊓ C).map φ) :
    (((crownSocleSingle L j₀).range.comap φ ⊓ U).map φ = (crownSocleSingle L j₀).range) ∧
      PaperLib.Subgroup.IsMinimalNormal ((crownSocleSingle L j₀).range.comap φ ⊓ U) ∧
      ((crownSocleSingle L j₀).range.comap φ ⊓ U) ⊓ C = ⊥ ∧
      PaperLib.Subgroup.IsMinimalNormal
          (((crownSocleSingle L j₀).range.comap φ ⊓ U).map (QuotientGroup.mk' C)) ∧
      ¬ IsMulCommutative
          (((crownSocleSingle L j₀).range.comap φ ⊓ U).map (QuotientGroup.mk' C)) := by
  let U₀ : Subgroup G := (crownSocleSingle L j₀).range.comap φ ⊓ U
  have hS₀_min := isMinimalNormal_range_crownSocleSingle (L := L) j₀
  have hU₀_norm : U₀.Normal :=
    @Subgroup.normal_inf_normal _ _ _ U (hS₀_min.normal.comap φ) inferInstance
  have hU₀_map : U₀.map φ = (crownSocleSingle L j₀).range := le_antisymm
    (by rintro _ ⟨u, ⟨huS₀, _⟩, rfl⟩; exact huS₀)
    (fun s hs ↦ by obtain ⟨u, huU, rfl⟩ := Subgroup.mem_map.mp (hSingle_le hs)
                   exact ⟨u, ⟨hs, huU⟩, rfl⟩)
  have hU₀_min : PaperLib.Subgroup.IsMinimalNormal U₀ := by
    refine ⟨hU₀_norm, fun hb ↦ hS₀_min.ne_bot (by rw [← hU₀_map, hb, Subgroup.map_bot]),
      fun N hN hNU₀ ↦ ?_⟩
    have hNmap_norm : (N.map φ).Normal := Subgroup.Normal.map hN φ hφ_surj
    rcases hS₀_min.eq_bot_or_eq_self hNmap_norm (hU₀_map ▸ Subgroup.map_mono hNU₀) with hb | hs
    · left; refine eq_bot_iff.mpr fun n hn ↦ Subgroup.mem_bot.mp <| hRU ▸ ⟨?_, (hNU₀ hn).2⟩
      exact Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem φ hn)
    · right; refine le_antisymm hNU₀ fun u hu ↦ ?_
      have hφu : φ u ∈ N.map φ := by
        rw [hs, ← hU₀_map]; exact Subgroup.mem_map_of_mem φ hu
      obtain ⟨n, hn, hnu⟩ := Subgroup.mem_map.mp hφu
      have hmul : n⁻¹ * u ∈ φ.ker ⊓ U :=
        ⟨show φ (n⁻¹ * u) = 1 by rw [map_mul, map_inv, hnu, inv_mul_cancel],
          mul_mem (Subgroup.inv_mem U (hNU₀ hn).2) hu.2⟩
      exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hRU ▸ hmul)) : n = u) ▸ hn
  have hU₀_inf_C : U₀ ⊓ C = ⊥ := by
    rcases hU₀_min.eq_bot_or_eq_self (Subgroup.normal_inf_normal U₀ C) inf_le_left with hb | hs
    · exact hb
    · exfalso; apply hj₀_not; rw [← hU₀_map, ← hs]
      exact Subgroup.map_mono (inf_le_inf_right C inf_le_right)
  let πC := QuotientGroup.mk' C
  let V₀ := U₀.map πC
  have hV₀_min : PaperLib.Subgroup.IsMinimalNormal V₀ :=
    isMinimalNormal_map_mk'_of_inf_eq_bot hU₀_min hU₀_inf_C
  refine ⟨hU₀_map, hU₀_min, hU₀_inf_C, hV₀_min, fun _ ↦ ?_⟩
  have hinj_C : Function.Injective ((πC.comp U₀.subtype).codRestrict V₀
      fun u ↦ Subgroup.mem_map_of_mem πC u.2) := fun x y hxy ↦ Subtype.ext <| mul_inv_eq_one.mp <|
    Subgroup.mem_bot.mp <| hU₀_inf_C ▸ ⟨mul_mem x.2 (Subgroup.inv_mem U₀ y.2), by
      have hmk : πC ((x : G) * (y : G)⁻¹) = 1 := by
        rw [map_mul, map_inv, mul_inv_eq_one]; exact congr_arg Subtype.val hxy
      rw [QuotientGroup.mk'_apply] at hmk; exact (QuotientGroup.eq_one_iff _).mp hmk⟩
  have : IsMulCommutative U₀ := ⟨⟨fun x y ↦ hinj_C (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  have hsurj_S₀ : Function.Surjective
      ((φ.comp U₀.subtype).codRestrict (crownSocleSingle L j₀).range fun u ↦ u.2.1) := fun s ↦ by
    have hs' : (s : crownBasedPower L δ) ∈ U₀.map φ := by rw [hU₀_map]; exact s.2
    obtain ⟨u, hu, hus⟩ := Subgroup.mem_map.mp hs'
    exact ⟨⟨u, hu⟩, Subtype.ext hus⟩
  have : IsMulCommutative (crownSocleSingle L j₀).range := hsurj_S₀.isMulCommutative
  have hinj_S₀ : Function.Injective ((crownSocleSingle L j₀).rangeRestrict) :=
    fun _ _ hxy ↦ crownSocleSingle_injective L j₀ (congr_arg Subtype.val hxy)
  exact hL.not_isMulCommutative_socle ⟨⟨fun x y ↦ hinj_S₀ (by rw [map_mul, map_mul, mul_comm'])⟩⟩

private lemma centralizer_comap_eq_of_crownSocleSingle {G L : Type*} [Group G] [Group L]
    [Finite L] [IsMonolithicNonabelianSocle L] {δ : ℕ} {j₀ : Fin δ}
    {K₁ U C U₀ : Subgroup G} [K₁.Normal] [U.Normal] [C.Normal] [U₀.Normal]
    {φ : G →* crownBasedPower L δ} (hRU : φ.ker ⊓ U = ⊥)
    {e₁ : G ⧸ K₁ ≃* L} (hφ₁ : ∀ g : G, (φ g).1 j₀ = e₁ (QuotientGroup.mk' K₁ g))
    (hU₀_sub : U₀ ≤ (crownSocleSingle L j₀).range.comap φ ⊓ U)
    (hU₀_map : U₀.map φ = (crownSocleSingle L j₀).range) (hU₀_inf_C : U₀ ⊓ C = ⊥) :
    (Subgroup.centralizer ((U₀.map (QuotientGroup.mk' C)) : Set (G ⧸ C))).comap
      (QuotientGroup.mk' C) = K₁ := by
  let πC := QuotientGroup.mk' C
  ext g; simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
  refine ⟨fun hg ↦ ?_, fun hg q hq ↦ ?_⟩
  · suffices e₁ (QuotientGroup.mk' K₁ g) ∈ Subgroup.centralizer (Subgroup.socle L : Set L) by
      rw [IsMonolithicNonabelianSocle.centralizer_socle_eq_bot, Subgroup.mem_bot,
        map_eq_one_iff _ e₁.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
      exact this
    refine Subgroup.mem_centralizer_iff.mpr fun m hm ↦ ?_
    have hm_in : crownSocleSingle L j₀ ⟨m, hm⟩ ∈ U₀.map φ := by rw [hU₀_map]; exact ⟨⟨m, hm⟩, rfl⟩
    obtain ⟨u, huU₀, hu_eq⟩ := Subgroup.mem_map.mp hm_in
    have hcC : ⁅πC u, πC g⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (hg (πC u) (Subgroup.mem_map_of_mem πC huU₀))
    rw [← map_commutatorElement, QuotientGroup.mk'_apply] at hcC
    have hc1 : ⁅u, g⁆ = 1 := Subgroup.mem_bot.mp <| hU₀_inf_C ▸
      ⟨commutatorElement_mem_of_normal huU₀ g, (QuotientGroup.eq_one_iff _).mp hcC⟩
    have hφc := congr_fun (congr_arg Subtype.val (congr_arg φ hc1)) j₀
    rw [map_commutatorElement, map_one] at hφc
    change ⁅(φ u).1 j₀, (φ g).1 j₀⁆ = 1 at hφc
    have hφu : (φ u).1 j₀ = m := by simpa using congr_fun (congr_arg Subtype.val hu_eq) j₀
    rw [hφu, hφ₁ g] at hφc; exact commutatorElement_eq_one_iff_mul_comm.mp hφc
  · obtain ⟨u, huU₀, rfl⟩ := Subgroup.mem_map.mp hq
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    suffices ⁅u, g⁆ = 1 by rw [this, map_one]
    have hφg0 : (φ g).1 j₀ = 1 := by
      rw [hφ₁ g, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg, map_one]
    obtain ⟨m, hm_eq⟩ := (hU₀_sub huU₀).1
    have hφ_ug : φ ⁅u, g⁆ = 1 := Subtype.ext <| funext fun r ↦ by
      rw [map_commutatorElement]
      change ⁅(φ u).1 r, (φ g).1 r⁆ = 1
      rw [← hm_eq, crownSocleSingle_apply]
      by_cases hr : r = j₀
      · subst hr; rw [hφg0, commutatorElement_one_right]
      · rw [Pi.mulSingle_eq_of_ne hr, commutatorElement_one_left]
    exact Subgroup.mem_bot.mp <| hRU ▸ ⟨hφ_ug, commutatorElement_mem_of_normal (hU₀_sub huU₀).2 g⟩

private lemma monolithicRel_comap_of_two_minimalNormal {G : Type*} [Group G] [Finite G]
    {C K₁ : Subgroup G} [C.Normal] [hK₁_norm : K₁.Normal]
    [hK₁_mon : IsMonolithicNonabelianSocle (G ⧸ K₁)]
    {Mbar V₀ V₂ : Subgroup (G ⧸ C)}
    (hMbar : IsCoatom Mbar) (hcore_bar : Mbar.normalCore = ⊥)
    (hV₀_min : PaperLib.Subgroup.IsMinimalNormal V₀)
    (hV₂_min : PaperLib.Subgroup.IsMinimalNormal V₂) (hV₂_ne : V₂ ≠ V₀)
    (hCV₀_eq_K₁ : (Subgroup.centralizer (V₀ : Set (G ⧸ C))).comap (QuotientGroup.mk' C) = K₁) :
    K₁ ⊓ V₀.comap (QuotientGroup.mk' C) = C ∧
      ∃ hK₂_norm : (V₀.comap (QuotientGroup.mk' C)).Normal,
        @IsMonolithicNonabelianSocle (G ⧸ V₀.comap (QuotientGroup.mk' C))
          (@QuotientGroup.Quotient.group _ _ _ hK₂_norm) ∧
        @MonolithicRel G _ K₁ (V₀.comap (QuotientGroup.mk' C)) hK₁_norm hK₂_norm := by
  let πC := QuotientGroup.mk' C
  have := hV₀_min.normal; have := hV₂_min.normal
  have : Nontrivial ((G ⧸ C) ⧸ Mbar) := Subgroup.nontrivial_quotient_of_ne_top hMbar.1
  have : FaithfulSMul (G ⧸ C) ((G ⧸ C) ⧸ Mbar) :=
    (Subgroup.faithfulSMul_quotient_iff_normalCore_eq_bot Mbar).mpr hcore_bar
  have : MulAction.IsPreprimitive (G ⧸ C) ((G ⧸ C) ⧸ Mbar) :=
    (Subgroup.isPreprimitive_quotient_iff_isCoatom hMbar.1).mpr hMbar
  have hCV₀_eq_V₂ : Subgroup.centralizer (V₀ : Set (G ⧸ C)) = V₂ :=
    MulAction.centralizer_eq_of_isMinimalNormal_of_ne ((G ⧸ C) ⧸ Mbar) hV₀_min hV₂_min hV₂_ne.symm
  have hV₂_comap : V₂.comap πC = K₁ := hCV₀_eq_V₂ ▸ hCV₀_eq_K₁
  let K₂ : Subgroup G := V₀.comap πC
  have hK₂_norm : K₂.Normal := hV₀_min.normal.comap πC
  have hCK₁ : C ≤ K₁ := by
    rw [← hV₂_comap]; exact fun c hc ↦ by
      simp [πC, Subgroup.mem_comap, (QuotientGroup.eq_one_iff c).mpr hc]
  have hCK₂ : C ≤ K₂ := fun c hc ↦ by
    simp [K₂, πC, Subgroup.mem_comap, (QuotientGroup.eq_one_iff c).mpr hc]
  have hK₁_inf_K₂ : K₁ ⊓ K₂ = C := by
    refine le_antisymm (fun g ⟨hg1, hg0⟩ ↦ ?_) (le_inf hCK₁ hCK₂)
    rw [← hV₂_comap] at hg1
    have hmem : πC g ∈ V₂ ⊓ V₀ := ⟨hg1, hg0⟩
    rw [hV₂_min.inf_eq_bot_of_ne hV₀_min hV₂_ne, Subgroup.mem_bot, QuotientGroup.mk'_apply] at hmem
    exact (QuotientGroup.eq_one_iff g).mp hmem
  let ω₀ : (G ⧸ C) ⧸ Mbar := QuotientGroup.mk (1 : G ⧸ C)
  have hstab : MulAction.stabilizer (G ⧸ C) ω₀ = Mbar := Subgroup.stabilizer_quotient_mk_one Mbar
  have hcomp₀ : Mbar.IsComplement' V₀ := hstab ▸
    (MulAction.isRegular_of_isMinimalNormal_of_ne (Ω := (G ⧸ C) ⧸ Mbar)
      hV₀_min hV₂_min hV₂_ne.symm).isComplement'_stabilizer ω₀ |>.symm
  have hcomp₂ : Mbar.IsComplement' V₂ := hstab ▸
    (MulAction.isRegular_of_isMinimalNormal_of_ne (Ω := (G ⧸ C) ⧸ Mbar)
      hV₂_min hV₀_min hV₂_ne).isComplement'_stabilizer ω₀ |>.symm
  let ebar : (G ⧸ C) ⧸ V₂ ≃* (G ⧸ C) ⧸ V₀ :=
    hcomp₂.QuotientMulEquiv.trans hcomp₀.QuotientMulEquiv.symm
  have hebar_m : ∀ m : Mbar, ebar (QuotientGroup.mk' V₂ m.1) = QuotientGroup.mk' V₀ m.1 :=
    fun m ↦ by
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply]
      have h1 : hcomp₂.QuotientMulEquiv (QuotientGroup.mk m.1) = m :=
        hcomp₂.QuotientMulEquiv.symm.injective
          (hcomp₂.QuotientMulEquiv.symm_apply_apply (QuotientGroup.mk m.1))
      exact (congr_arg hcomp₀.QuotientMulEquiv.symm h1).trans rfl
  have hmap_K₁ : K₁.map πC = V₂ := by
    rw [← hV₂_comap]
    exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C) _
  have hmap_K₂ : K₂.map πC = V₀ :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C) _
  let eq₁ : G ⧸ K₁ ≃* (G ⧸ C) ⧸ V₂ :=
    (QuotientGroup.quotientQuotientEquivQuotient C K₁ hCK₁).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hmap_K₁)
  let eq₂ : (G ⧸ C) ⧸ V₀ ≃* G ⧸ K₂ :=
    (QuotientGroup.quotientMulEquivOfEq hmap_K₂.symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient C K₂ hCK₂)
  let e₁₂ : G ⧸ K₁ ≃* G ⧸ K₂ := (eq₁.trans ebar).trans eq₂
  have hK₂_mon : IsMonolithicNonabelianSocle (G ⧸ K₂) :=
    (MulEquiv.isMonolithicNonabelianSocle_iff e₁₂).mp hK₁_mon
  have hVbar_mon : IsMonolithicNonabelianSocle ((G ⧸ C) ⧸ V₂) :=
    (MulEquiv.isMonolithicNonabelianSocle_iff eq₁).mp hK₁_mon
  have hV₀_le_soc : V₀.map (QuotientGroup.mk' V₂) = Subgroup.socle ((G ⧸ C) ⧸ V₂) := by
    have hmin_bar : PaperLib.Subgroup.IsMinimalNormal (V₀.map (QuotientGroup.mk' V₂)) :=
      isMinimalNormal_map_mk'_of_inf_eq_bot hV₀_min (hV₀_min.inf_eq_bot_of_ne hV₂_min hV₂_ne.symm)
    exact ((hmin_bar.eq_bot_or_eq_self Subgroup.instNormalSocle
      (@IsMonolithicNonabelianSocle.le_of_normal_of_ne_bot _ _ _ hVbar_mon _ hmin_bar.normal
        hmin_bar.ne_bot)).resolve_left
      (@IsMonolithicNonabelianSocle.isMinimalNormal_socle _ _ _ hVbar_mon).ne_bot).symm
  refine ⟨hK₁_inf_K₂, hK₂_norm, hK₂_mon, e₁₂, fun g ↦ QuotientGroup.eq.mpr ?_⟩
  obtain ⟨v₀, hv₀, m, hm, hvm⟩ := Set.mem_mul.mp (hcomp₀.symm.mul_eq ▸ Set.mem_univ (πC g))
  have hmk_g : QuotientGroup.mk' K₂ g = eq₂ (QuotientGroup.mk' V₀ m) := by
    have h1 : QuotientGroup.mk' V₀ (πC g) = QuotientGroup.mk' V₀ m := by
      rw [← hvm, map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff v₀).mpr hv₀, one_mul]
    calc QuotientGroup.mk' K₂ g = eq₂ (QuotientGroup.mk' V₀ (πC g)) := rfl
      _ = eq₂ (QuotientGroup.mk' V₀ m) := by rw [h1]
  have he₁₂_g : e₁₂ (QuotientGroup.mk' K₁ g) =
      eq₂ (ebar (QuotientGroup.mk' V₂ v₀)) * eq₂ (QuotientGroup.mk' V₀ m) := by
    calc e₁₂ (QuotientGroup.mk' K₁ g)
        = eq₂ (ebar (QuotientGroup.mk' V₂ (πC g))) := rfl
      _ = eq₂ (ebar (QuotientGroup.mk' V₂ v₀ * QuotientGroup.mk' V₂ m)) := by rw [← hvm, map_mul]
      _ = eq₂ (ebar (QuotientGroup.mk' V₂ v₀)) * eq₂ (ebar (QuotientGroup.mk' V₂ m)) := by
          rw [map_mul, map_mul]
      _ = eq₂ (ebar (QuotientGroup.mk' V₂ v₀)) * eq₂ (QuotientGroup.mk' V₀ m) := by
          rw [hebar_m ⟨m, hm⟩]
  rw [he₁₂_g, hmk_g, mul_inv_rev]
  have hv_soc : QuotientGroup.mk' V₂ v₀ ∈ Subgroup.socle ((G ⧸ C) ⧸ V₂) :=
    hV₀_le_soc ▸ Subgroup.mem_map_of_mem _ hv₀
  have hv_soc2 : eq₂ (ebar (QuotientGroup.mk' V₂ v₀)) ∈ Subgroup.socle (G ⧸ K₂) := by
    rw [← (ebar.trans eq₂).map_socle]; exact Subgroup.mem_map_of_mem _ hv_soc
  exact Subgroup.instNormalSocle.conj_mem' _ (inv_mem hv_soc2) _

private lemma normal_finset_inf {G : Type*} [Group G] (T : Finset (Subgroup G))
    (hT : ∀ K ∈ T, K.Normal) : (T.inf id).Normal := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; infer_instance
  | insert K T _ ih =>
    rw [Finset.inf_insert, id_eq]
    exact @Subgroup.normal_inf_normal _ _ K (T.inf id) (hT K (Finset.mem_insert_self K T))
      (ih fun B hB ↦ hT B (Finset.mem_insert_of_mem hB))

private lemma eq_top_of_sup_eq_top_of_crownBasedPower {G : Type*} [Group G] [Finite G]
    {K₀ : Subgroup G} [hK₀ : K₀.Normal] [hL₀ : IsMonolithicNonabelianSocle (G ⧸ K₀)]
    {δ : ℕ} {R U : Subgroup G} [hU_norm : U.Normal]
    {Kfam : Fin δ → Subgroup G} [hKfam_norm : ∀ j, (Kfam j).Normal]
    [hKfam_mon : ∀ j, IsMonolithicNonabelianSocle (G ⧸ Kfam j)]
    (hKfam_rel : ∀ j, MonolithicRel (Kfam j) K₀)
    (efam : ∀ j, G ⧸ Kfam j ≃* G ⧸ K₀)
    {φ : G →* crownBasedPower (G ⧸ K₀) δ}
    (hφ_apply : ∀ (j : Fin δ) (g : G), (φ g).1 j = efam j (QuotientGroup.mk' (Kfam j) g))
    (hφ_surj : Function.Surjective φ) (hker_φ : φ.ker = R) (hRU : R ⊓ U = ⊥)
    (hU_map : U.map φ = crownBasedPowerSocle (G ⧸ K₀) δ)
    (hSingle_le_Umap : ∀ j : Fin δ, (crownSocleSingle (G ⧸ K₀) j).range ≤ U.map φ)
    (hR_le_Kfam : ∀ j : Fin δ, R ≤ Kfam j)
    (hR_le_of_rel : ∀ (K₂ : Subgroup G) (hK₂_norm : K₂.Normal),
      @IsMonolithicNonabelianSocle (G ⧸ K₂) (@QuotientGroup.Quotient.group _ _ K₂ hK₂_norm) →
      @MonolithicRel G _ K₂ K₀ hK₂_norm hK₀ → R ≤ K₂)
    {H : Subgroup G} (hHR : H ⊔ R = ⊤) (hHU : H ⊔ U = ⊤) : H = ⊤ := by
  by_contra hH_ne
  obtain ⟨M, hM, hHM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hH_ne
  have hMR : M ⊔ R = ⊤ := top_unique (hHR ▸ sup_le_sup_right hHM R)
  have hMU : M ⊔ U = ⊤ := top_unique (hHU ▸ sup_le_sup_right hHM U)
  let C := M.normalCore; let πC := QuotientGroup.mk' C; let Mbar := M.map πC
  have hMbar : IsCoatom Mbar := Subgroup.isCoatom_map_mk'_of_le M.normalCore_le hM
  have hcore_bar : Mbar.normalCore = ⊥ := Subgroup.normalCore_map_mk'_eq_bot M
  have hUC_lt : U ⊓ C < U := lt_of_le_of_ne inf_le_left fun heq ↦
    hM.1 (by rw [← hMU, sup_eq_left.mpr ((inf_eq_left.mp heq).trans M.normalCore_le)])
  have hex_j₀ : ∃ j₀ : Fin δ, ¬ (crownSocleSingle (G ⧸ K₀) j₀).range ≤ (U ⊓ C).map φ := by
    by_contra! hall
    have hsoc_le : crownBasedPowerSocle (G ⧸ K₀) δ ≤ (U ⊓ C).map φ :=
      fun x hx ↦ mem_of_forall_range_crownSocleSingle_le hx fun j _ ↦ hall j
    apply hUC_lt.ne; refine le_antisymm inf_le_left fun u hu ↦ ?_
    obtain ⟨v, hvUC, hvu⟩ := Subgroup.mem_map.mp (hsoc_le (hU_map ▸ Subgroup.mem_map_of_mem φ hu))
    have hmul : v⁻¹ * u ∈ R ⊓ U :=
      ⟨hker_φ ▸ by simp [map_mul, hvu], mul_mem (Subgroup.inv_mem U hvUC.1) hu⟩
    exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hRU ▸ hmul)) : v = u) ▸ hvUC
  obtain ⟨j₀, hj₀_not⟩ := hex_j₀
  obtain ⟨hU₀_map, hU₀_min, hU₀_inf_C, hV₀_min, hV₀_noncomm⟩ :=
    isMinimalNormal_comap_crownSocleSingle hφ_surj (hker_φ ▸ hRU) (hSingle_le_Umap j₀) hj₀_not
  let U₀ : Subgroup G := (crownSocleSingle (G ⧸ K₀) j₀).range.comap φ ⊓ U
  let V₀ := U₀.map πC; have := hU₀_min.normal; have := hV₀_min.normal
  have hCV₀_eq_Kj₀ : (Subgroup.centralizer (V₀ : Set (G ⧸ C))).comap πC = Kfam j₀ :=
    @centralizer_comap_eq_of_crownSocleSingle G (G ⧸ K₀) _ _ _ hL₀ δ j₀ (Kfam j₀) U C U₀
      (hKfam_norm j₀) hU_norm _ hU₀_min.normal φ (hker_φ ▸ hRU) (efam j₀) (hφ_apply j₀) le_rfl
      hU₀_map hU₀_inf_C
  by_cases huniq : ∀ V : Subgroup (G ⧸ C), PaperLib.Subgroup.IsMinimalNormal V → V = V₀
  · have hCV₀_bot : Subgroup.centralizer (V₀ : Set (G ⧸ C)) = ⊥ := by
      by_contra hne
      obtain ⟨V, hVmin, hVle⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hne
      rw [huniq V hVmin] at hVle
      exact hV₀_noncomm (.of_comm fun a b ↦ Subtype.ext
        (Subgroup.mem_centralizer_iff.mp (hVle b.2) a.1 a.2))
    rw [hCV₀_bot] at hCV₀_eq_Kj₀
    have hKj₀_C : Kfam j₀ = C := by rw [← hCV₀_eq_Kj₀]; ext g; simp [πC]
    exact hM.1 (by rw [← hMR, sup_eq_left.mpr ((hR_le_Kfam j₀).trans (hKj₀_C ▸ M.normalCore_le))])
  · push Not at huniq; obtain ⟨V₂, hV₂_min, hV₂_ne⟩ := huniq
    obtain ⟨hKj₀_inf_K₂, hK₂_norm, hK₂_mon, hrel₁₂⟩ :=
      @monolithicRel_comap_of_two_minimalNormal G _ _ C (Kfam j₀) _ (hKfam_norm j₀)
        (hKfam_mon j₀) Mbar V₀ V₂ hMbar hcore_bar hV₀_min hV₂_min hV₂_ne hCV₀_eq_Kj₀
    have hR_le_K₂ : R ≤ V₀.comap πC := hR_le_of_rel _ hK₂_norm hK₂_mon
      (@MonolithicRel.trans G _ _ _ _ hK₂_norm (hKfam_norm j₀) hK₀
        (@MonolithicRel.symm G _ _ _ (hKfam_norm j₀) hK₂_norm hrel₁₂) (hKfam_rel j₀))
    have hR_le_C : R ≤ C := hKj₀_inf_K₂ ▸ le_inf (hR_le_Kfam j₀) hR_le_K₂
    exact hM.1 (by rw [← hMR, sup_eq_left.mpr (hR_le_C.trans M.normalCore_le)])

private lemma surjective_of_crownBasedPowerSocle_le_map {G L : Type*} [Group G] [Group L]
    {δ : ℕ} (hδ : 1 ≤ δ) {U : Subgroup G} {φ : G →* crownBasedPower L δ}
    (hcoord : Function.Surjective fun g ↦ (φ g).1 ⟨0, hδ⟩)
    (hU_map : crownBasedPowerSocle L δ ≤ U.map φ) : Function.Surjective φ := fun y ↦ by
  let j₀ : Fin δ := ⟨0, hδ⟩
  obtain ⟨g, hgy0⟩ := hcoord (y.1 j₀)
  change (φ g).1 j₀ = y.1 j₀ at hgy0
  have hz_soc : (φ g)⁻¹ * y ∈ crownBasedPowerSocle L δ := fun j ↦ by
    have h0 : ((φ g)⁻¹ * y).1 j₀ = 1 := by
      change ((φ g).1 j₀)⁻¹ * y.1 j₀ = 1; rw [hgy0, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp ((((φ g)⁻¹ * y).2 j j₀).trans (by simp [h0]))
  obtain ⟨u, _, hu⟩ := Subgroup.mem_map.mp (hU_map hz_soc)
  exact ⟨g * u, by rw [map_mul, hu, mul_inv_cancel_left]⟩

private lemma ne_bot_of_map_eq_crownBasedPowerSocle {G L : Type*} [Group G] [Group L] [Finite L]
    [IsMonolithicNonabelianSocle L] {δ : ℕ} (hδ : 1 ≤ δ) {U : Subgroup G}
    {φ : G →* crownBasedPower L δ} (hU_map : U.map φ = crownBasedPowerSocle L δ) : U ≠ ⊥ :=
  fun hbot ↦ by
    rw [hbot, Subgroup.map_bot] at hU_map
    obtain ⟨n, hn, hn1⟩ := (Subgroup.socle L).bot_or_exists_ne_one.resolve_left
      (IsMonolithicNonabelianSocle.isMinimalNormal_socle (L := L)).ne_bot
    let j₀ : Fin δ := ⟨0, hδ⟩
    have hmem : crownSocleSingle L j₀ ⟨n, hn⟩ ∈ crownBasedPowerSocle L δ := by
      rw [crownBasedPowerSocle_eq_socle]
      exact Subgroup.le_socle_of_isMinimalNormal (isMinimalNormal_range_crownSocleSingle j₀)
        (Set.mem_range_self _)
    rw [← hU_map, Subgroup.mem_bot] at hmem
    exact hn1 (by simpa using congr_fun (congr_arg Subtype.val hmem) j₀)

/-- **Split Non-Abelian Crown Existence & Lifting Theorem**: every nontrivial finite group `G`
with `Subgroup.solvableRadical G = ⊥` admits a normal kernel `K₀ ⊴ G` with
`IsMonolithicNonabelianSocle (G ⧸ K₀)`, positive rank `δ ≥ 1`, disjoint normal subgroups
`R, U ⊴ G` (`U ≠ ⊥`, `R ⊓ U = ⊥`), and a surjection `φ : G →* crownBasedPower (G ⧸ K₀) δ` with
`φ.ker = R`, `U.map φ = crownBasedPowerSocle (G ⧸ K₀) δ`, and
`∀ H : Subgroup G, H ⊔ R = ⊤ → H ⊔ U = ⊤ → H = ⊤`. -/
theorem exists_split_nonAbelianCrown_of_solvableRadical_eq_bot
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hsol : Subgroup.solvableRadical G = ⊥) :
    ∃ (K₀ : Subgroup G) (hK₀ : K₀.Normal),
      @IsMonolithicNonabelianSocle (G ⧸ K₀) (@QuotientGroup.Quotient.group _ _ K₀ hK₀) ∧
      ∃ (δ : ℕ) (R U : Subgroup G) (φ : G →* crownBasedPower (G ⧸ K₀) δ),
        1 ≤ δ ∧ R.Normal ∧ U.Normal ∧ U ≠ ⊥ ∧ R ⊓ U = ⊥ ∧
        Function.Surjective φ ∧
        φ.ker = R ∧
        U.map φ = crownBasedPowerSocle (G ⧸ K₀) δ ∧
        ∀ H : Subgroup G, H ⊔ R = ⊤ → H ⊔ U = ⊤ → H = ⊤ := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective (SetLike.coe : Subgroup G → Set G)
    SetLike.coe_injective
  let _ := Fintype.ofFinite (Subgroup G)
  let AllK : Finset (Subgroup G) := Finset.univ.filter IsMonolithicKernel
  have hAllK_inf : AllK.inf id = ⊥ := by
    by_contra hne
    have : (AllK.inf id).Normal := normal_finset_inf AllK fun K hK ↦ (Finset.mem_filter.mp hK).2.1
    obtain ⟨A, hAmin, hAle⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hne
    obtain ⟨hCA, hA_inf_CA⟩ := isMonolithicKernel_centralizer_of_solvableRadical_eq_bot hsol hAmin
    have hCA_mem : Subgroup.centralizer (A : Set G) ∈ AllK := Finset.mem_filter.mpr ⟨by simp, hCA⟩
    exact hAmin.ne_bot (eq_bot_iff.mpr ((le_inf le_rfl (hAle.trans (Finset.inf_le hCA_mem))).trans
      hA_inf_CA.le))
  have hAllK_nonempty : AllK.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.inf_empty] at hAllK_inf; exact top_ne_bot hAllK_inf
  let preCard : Subgroup G → ℕ := fun K ↦
    if hK : K.Normal then Nat.card (@monolithicPreimage G _ K hK) else 0
  obtain ⟨K₀, hK₀_mem, hK₀_min⟩ := AllK.exists_min_image preCard hAllK_nonempty
  obtain ⟨hK₀, hL₀⟩ := (Finset.mem_filter.mp hK₀_mem).2
  let EqK : Finset (Subgroup G) := AllK.filter fun K ↦
    ∃ hKn : K.Normal, @MonolithicRel G _ K K₀ hKn hK₀
  let NeqK : Finset (Subgroup G) := AllK.filter fun K ↦
    ¬ ∃ hKn : K.Normal, @MonolithicRel G _ K K₀ hKn hK₀
  have hK₀_in_EqK : K₀ ∈ EqK := Finset.mem_filter.mpr ⟨hK₀_mem, hK₀, MonolithicRel.refl K₀⟩
  let R : Subgroup G := EqK.inf id; let W : Subgroup G := NeqK.inf id
  have hR_norm : R.Normal := normal_finset_inf EqK fun K hK ↦ (Finset.mem_filter.mp hK).2.1
  have hW_norm : W.Normal := normal_finset_inf NeqK fun K hK ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2.1
  have hRW_bot : R ⊓ W = ⊥ := by
    have hunion : EqK ∪ NeqK = AllK := by
      ext K; simp only [Finset.mem_union, EqK, NeqK, Finset.mem_filter]; tauto
    rw [← Finset.inf_union, hunion, hAllK_inf]
  obtain ⟨s, hs_mem, hs_min⟩ := (EqK.powerset.filter fun s ↦ s.inf id = R).exists_min_image
    Finset.card ⟨EqK, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun _ h ↦ h, rfl⟩⟩
  obtain ⟨hs_sub_pow, hs_inf⟩ := Finset.mem_filter.mp hs_mem
  have hs_sub : s ⊆ EqK := Finset.mem_powerset.mp hs_sub_pow
  have hs_nonempty : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.inf_empty] at hs_inf
    have hK₀_top : K₀ = ⊤ := top_unique (hs_inf ▸ Finset.inf_le hK₀_in_EqK)
    have : Subsingleton (G ⧸ K₀) := ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      exact QuotientGroup.eq.mpr (hK₀_top ▸ Subgroup.mem_top _)⟩
    exact not_subsingleton (G ⧸ K₀) inferInstance
  let δ := s.card; have hδ : 1 ≤ δ := Finset.card_pos.mpr hs_nonempty
  let es : Fin δ ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let Kfam : Fin δ → Subgroup G := fun j ↦ (es j).1
  have hKfam_in : ∀ j : Fin δ, Kfam j ∈ EqK := fun j ↦ hs_sub (es j).2
  have hKfam_norm : ∀ j : Fin δ, (Kfam j).Normal := fun j ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hKfam_in j)).1).2.1
  have hKfam_mon : ∀ j : Fin δ, IsMonolithicNonabelianSocle (G ⧸ Kfam j) := fun j ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hKfam_in j)).1).2.2
  have hKfam_rel : ∀ j : Fin δ, @MonolithicRel G _ (Kfam j) K₀ (hKfam_norm j) hK₀ := fun j ↦
    (Finset.mem_filter.mp (hKfam_in j)).2.2
  have hKfam_rel' := hKfam_rel; choose efam hefam using hKfam_rel'
  have hR_eq_iInf : (⨅ j : Fin δ, Kfam j) = R := by
    rw [← hs_inf]; refine le_antisymm ?_ (le_iInf fun j ↦ Finset.inf_le (es j).2)
    refine Finset.le_inf_iff.mpr fun K hKs ↦ iInf_le Kfam (es.symm ⟨K, hKs⟩) |> fun h ↦ by
      simpa [Kfam, es.apply_symm_apply] using h
  let φ : G →* crownBasedPower (G ⧸ K₀) δ :=
    { toFun := fun g ↦ ⟨fun j ↦ efam j (QuotientGroup.mk' (Kfam j) g), fun i j ↦
        (hefam i g).trans (hefam j g).symm⟩
      map_one' := Subtype.ext <| funext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp }
  have hker_φ : φ.ker = R := by
    rw [← hR_eq_iInf]; ext g
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, funext_iff, Subgroup.mem_iInf, φ,
      MonoidHom.coe_mk, OneHom.coe_mk, OneMemClass.coe_one, Pi.one_apply,
      map_eq_one_iff _ (efam _).injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  let I₀ := monolithicPreimage K₀
  have hI₀_norm : I₀.Normal :=
    (Subgroup.instNormalSocle (G := G ⧸ K₀)).comap (QuotientGroup.mk' K₀)
  let U : Subgroup G := W ⊓ I₀; have hU_norm : U.Normal := Subgroup.normal_inf_normal W I₀
  have hRU : R ⊓ U = ⊥ := eq_bot_iff.mpr ((inf_assoc R W I₀).symm.le.trans
    (by rw [hRW_bot, bot_inf_eq]))
  have hSingle_le_Umap : ∀ j : Fin δ, (crownSocleSingle (G ⧸ K₀) j).range ≤ U.map φ := fun j ↦ by
    let Sj : Finset (Subgroup G) := NeqK ∪ (Finset.univ.erase j).image Kfam
    have hSj_norm : ∀ A ∈ Sj, A.Normal := fun A hA ↦ by
      rcases Finset.mem_union.mp hA with h1 | h2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2; exact hKfam_norm i
    have hSj_not : ∀ A ∈ Sj, ¬ A ≤ Kfam j := fun A hA ↦ by
      rcases Finset.mem_union.mp hA with h1 | h2
      · obtain ⟨hK'_all, hK'_not⟩ := Finset.mem_filter.mp h1
        obtain ⟨hK'n, hK'm⟩ := (Finset.mem_filter.mp hK'_all).2
        have hmin_le : preCard K₀ ≤ preCard A := hK₀_min A hK'_all
        simp only [preCard, hK₀, hK'n, ↓reduceDIte] at hmin_le
        exact @not_le_of_not_monolithicRel_of_card_le G _ _ K₀ (Kfam j) A hK₀ (hKfam_norm j)
          hK'n (hKfam_mon j) hK'm (hKfam_rel j) (fun hr ↦ hK'_not ⟨hK'n, hr⟩) hmin_le
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
        intro hle; let s' := s.erase (Kfam j)
        have hs'_inf : s'.inf id = R := le_antisymm
          (by rw [← hs_inf]; refine Finset.le_inf fun K hKs ↦ ?_
              rcases eq_or_ne K (Kfam j) with rfl | hne
              · refine (Finset.inf_le (Finset.mem_erase.mpr ⟨?_, (es i).2⟩)).trans hle
                exact fun heq ↦ (Finset.mem_erase.mp hi).1 (es.injective (Subtype.ext heq))
              · exact Finset.inf_le (Finset.mem_erase.mpr ⟨hne, hKs⟩))
          (hs_inf ▸ Finset.inf_mono (Finset.erase_subset _ s))
        exact not_lt_of_ge (hs_min s' (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ s).trans hs_sub), hs'_inf⟩))
          (Finset.card_erase_lt_of_mem (es j).2)
    have hsoc_le := @socle_le_map_finset_inf_of_forall G _ _ (Kfam j) (hKfam_norm j)
      (hKfam_mon j) Sj hSj_norm hSj_not
    have hIj_eq : monolithicPreimage (Kfam j) = I₀ :=
      MonolithicRel.monolithicPreimage_eq (hKfam_rel j)
    rintro _ ⟨m, rfl⟩
    have hm_pre : (efam j).symm m.1 ∈ Subgroup.socle (G ⧸ Kfam j) := by
      rw [← (efam j).symm.map_socle]; exact Subgroup.mem_map_of_mem _ m.2
    obtain ⟨u, hu_mem, hu_mk⟩ := Subgroup.mem_map.mp (hsoc_le hm_pre)
    have huW : u ∈ W := (Finset.inf_mono Finset.subset_union_left : Sj.inf id ≤ W) hu_mem.1
    have huI₀ : u ∈ I₀ := hIj_eq ▸ hu_mem.2
    refine ⟨u, ⟨huW, huI₀⟩, Subtype.ext <| funext fun r ↦ ?_⟩
    rw [crownSocleSingle_apply]
    change efam r (QuotientGroup.mk' (Kfam r) u) =
      Pi.mulSingle (M := fun _ : Fin δ ↦ G ⧸ K₀) j (m : G ⧸ K₀) r
    by_cases hr : r = j
    · subst hr; rw [Pi.mulSingle_eq_same, hu_mk, (efam r).apply_symm_apply]
    · rw [Pi.mulSingle_eq_of_ne hr]
      have hur : u ∈ Kfam r := (Finset.inf_le (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩, rfl⟩)) :
          Sj.inf id ≤ Kfam r) hu_mem.1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).mpr hur, map_one]
  have hU_map : U.map φ = crownBasedPowerSocle (G ⧸ K₀) δ := le_antisymm
    (by rintro _ ⟨u, huU, rfl⟩ j
        change efam j (QuotientGroup.mk' (Kfam j) u) ∈ Subgroup.socle (G ⧸ K₀)
        rw [← (efam j).map_socle]; refine Subgroup.mem_map_of_mem _ ?_
        have huI₀ : u ∈ I₀ := huU.2
        change u ∈ monolithicPreimage (Kfam j)
        rwa [MonolithicRel.monolithicPreimage_eq (hKfam_rel j)])
    (fun x hx ↦ mem_of_forall_range_crownSocleSingle_le hx fun j _ ↦ hSingle_le_Umap j)
  have hφ_surj : Function.Surjective φ := surjective_of_crownBasedPowerSocle_le_map hδ
    ((efam ⟨0, hδ⟩).surjective.comp (QuotientGroup.mk'_surjective (Kfam ⟨0, hδ⟩))) hU_map.ge
  have hUne : U ≠ ⊥ := @ne_bot_of_map_eq_crownBasedPowerSocle G (G ⧸ K₀) _ _ _ hL₀ δ hδ U φ hU_map
  refine ⟨K₀, hK₀, hL₀, δ, R, U, φ, hδ, hR_norm, hU_norm, hUne, hRU, hφ_surj, hker_φ, hU_map,
    fun H hHR hHU ↦ @eq_top_of_sup_eq_top_of_crownBasedPower G _ _ K₀ hK₀ hL₀ δ R U hU_norm
      Kfam hKfam_norm hKfam_mon hKfam_rel efam φ (fun _ _ ↦ rfl) hφ_surj hker_φ hRU hU_map
      hSingle_le_Umap (fun j ↦ Finset.inf_le (hKfam_in j))
      (fun K₂ hK₂n hK₂m hrel₂ ↦ Finset.inf_le (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hK₂n, hK₂m⟩⟩, ⟨hK₂n, hrel₂⟩⟩)) H hHR hHU⟩

end SplitNonAbelianCrowns

/-! ### 3. Concrete `[Nontrivial]` Positive, Negative, and Sharpness Witnesses -/

section Witnesses

/-- `ConjAct (alternatingGroup (Fin 5))`, `(⊤ : Subgroup (alternatingGroup (Fin 5)))`, and
`alternatingGroup (Fin 5)` are nontrivial groups such that `⊤` and `alternatingGroup (Fin 5)` are
`ConjAct (alternatingGroup (Fin 5))`-equivalent. -/
theorem areGEquivalent_top_alternatingGroup_fin_five :
    Nontrivial (ConjAct (alternatingGroup (Fin 5))) ∧
      Nontrivial (⊤ : Subgroup (alternatingGroup (Fin 5))) ∧
      Nontrivial (alternatingGroup (Fin 5)) ∧
      AreGEquivalent (ConjAct (alternatingGroup (Fin 5)))
        (⊤ : Subgroup (alternatingGroup (Fin 5))) (alternatingGroup (Fin 5)) :=
  ⟨ConjAct.toConjAct.symm.surjective.nontrivial, Subgroup.topEquiv.symm.nontrivial, inferInstance,
    AreGEquivalent.of_equivariant Subgroup.topEquiv fun _ _ ↦ rfl⟩

/-- `ConjAct (Equiv.Perm (Fin 3))`, `alternatingGroup (Fin 3)`, and `Equiv.Perm (Fin 3)` are
nontrivial finite groups such that `alternatingGroup (Fin 3)` and `Equiv.Perm (Fin 3)` are **not**
`ConjAct (Equiv.Perm (Fin 3))`-equivalent. -/
theorem not_areGEquivalent_alternatingGroup_perm_fin_three :
    Nontrivial (ConjAct (Equiv.Perm (Fin 3))) ∧
      Nontrivial (alternatingGroup (Fin 3)) ∧
      Nontrivial (Equiv.Perm (Fin 3)) ∧
      ¬ AreGEquivalent (ConjAct (Equiv.Perm (Fin 3)))
        (alternatingGroup (Fin 3)) (Equiv.Perm (Fin 3)) := by
  let c₃ : alternatingGroup (Fin 3) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  refine ⟨ConjAct.toConjAct.symm.surjective.nontrivial, ⟨1, c₃, by decide⟩, inferInstance, ?_⟩
  rintro ⟨φ, _, _, _⟩
  exact absurd (Fintype.card_congr φ.toEquiv) (by decide)

/-- Active `[Nontrivial]` witness instantiating
`Group.exists_split_nonAbelianCrown_of_solvableRadical_eq_bot` on `alternatingGroup (Fin 5)`. -/
theorem exists_split_nonAbelianCrown_alternatingGroup_fin_five :
    ∃ (K₀ : Subgroup (alternatingGroup (Fin 5))) (hK₀ : K₀.Normal),
      @IsMonolithicNonabelianSocle (alternatingGroup (Fin 5) ⧸ K₀)
        (@QuotientGroup.Quotient.group _ _ K₀ hK₀) ∧
      ∃ (δ : ℕ) (R U : Subgroup (alternatingGroup (Fin 5)))
        (φ : alternatingGroup (Fin 5) →* crownBasedPower (alternatingGroup (Fin 5) ⧸ K₀) δ),
        1 ≤ δ ∧ R.Normal ∧ U.Normal ∧ U ≠ ⊥ ∧ R ⊓ U = ⊥ ∧
        Function.Surjective φ ∧
        φ.ker = R ∧
        U.map φ = crownBasedPowerSocle (alternatingGroup (Fin 5) ⧸ K₀) δ ∧
        ∀ H : Subgroup (alternatingGroup (Fin 5)), H ⊔ R = ⊤ → H ⊔ U = ⊤ → H = ⊤ :=
  exists_split_nonAbelianCrown_of_solvableRadical_eq_bot
    (IsMonolithicNonabelianSocle.solvableRadical_eq_bot (L := alternatingGroup (Fin 5)))

/-- `Multiplicative (ZMod 2)` is a nontrivial finite group admitting no monolithic quotient with
non-abelian socle, witnessing that `Subgroup.solvableRadical G = ⊥` cannot be omitted from
`Group.exists_split_nonAbelianCrown_of_solvableRadical_eq_bot`. -/
theorem not_exists_split_nonAbelianCrown_multiplicative_zmod_two :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      ¬ ∃ (K₀ : Subgroup (Multiplicative (ZMod 2))) (hK₀ : K₀.Normal),
        @IsMonolithicNonabelianSocle (Multiplicative (ZMod 2) ⧸ K₀)
          (@QuotientGroup.Quotient.group _ _ K₀ hK₀) :=
  ⟨inferInstance,
    not_exists_normal_isMonolithicNonabelianSocle_of_isSolvable (Multiplicative (ZMod 2))⟩

end Witnesses

end Group
