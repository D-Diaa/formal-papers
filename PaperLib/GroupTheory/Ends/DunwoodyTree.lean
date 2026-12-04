module

public import PaperLib.GroupTheory.Ends.NestedCut
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Torsion
public import TauCeti.GroupTheory.GTree.Basic

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Dunwoody Structure Trees and Stallings' Torsion-Free Splitting Theorem

This module constructs Dunwoody's structure `G`-tree `𝒯(A)` for a nested minimal proper cut `A` and
proves Stallings' one-edge free-product splitting theorem for torsion-free finitely generated groups
admitting a proper almost-invariant cut.

## Main declarations

* `Group.dunwoodyDirectedCut`, `Group.DunwoodyConsistentOrientation`, `Group.dunwoodySerreGraph`,
  `Group.dunwoodySerreGraph_isTree`, `Group.dunwoodyGTree`: Dunwoody's structure tree `𝒯(A)` as a
  `TauCeti.GTree G`.
* `Group.stabilizer_dunwoodyGTree_dart_eq_bot`, `Group.not_isEllipticSubgroup_top_dunwoodyGTree`:
  triviality of dart stabilizers and absence of global fixed vertices on `𝒯(A)`.
* `Group.coprod_lift_injective_of_ping_pong`,
  `Group.exists_coprod_splitting_of_properAlmostInvariant`: binary ping-pong lemma on
  `Monoid.Coprod` and Stallings' torsion-free splitting theorem (`G ≃* H₁ ∗ H₂` with `H₁, H₂`
  nontrivial, or `G ≃* H₁ ∗ Multiplicative ℤ`).
-/

public section

open scoped Pointwise Cardinal Function

universe u

namespace Group

section CoprodBridge

/-- `Bool`-indexed group family instance for `cond b B A`. -/
instance instGroupCondBool.{w} (A B : Type w) [Group A] [Group B] (b : Bool) :
    Group (cond b B A) := Bool.rec ‹Group A› ‹Group B› b

/-- Canonical isomorphism between `Monoid.Coprod A B` and the `Bool`-indexed coproduct
`Monoid.CoprodI (fun b : Bool ↦ cond b B A)` when `A, B : Type w`. -/
@[expose] def coprodEquivCoprodIBool.{w} (A B : Type w) [Group A] [Group B] :
    Monoid.Coprod A B ≃* Monoid.CoprodI (fun b : Bool ↦ cond b B A) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (@Monoid.CoprodI.of Bool (fun b ↦ cond b B A) _ false)
      (@Monoid.CoprodI.of Bool (fun b ↦ cond b B A) _ true))
    (Monoid.CoprodI.lift (Bool.rec Monoid.Coprod.inl Monoid.Coprod.inr))
    (Monoid.Coprod.hom_ext (by ext; simp) (by ext; simp))
    (Monoid.CoprodI.ext_hom _ _ fun b ↦ by cases b <;> ext <;> simp)

@[simp]
theorem coprodEquivCoprodIBool_inl.{w} (A B : Type w) [Group A] [Group B] (a : A) :
    coprodEquivCoprodIBool A B (.inl a) =
      @Monoid.CoprodI.of Bool (fun b ↦ cond b B A) _ false a := by
  simp [coprodEquivCoprodIBool]

@[simp]
theorem coprodEquivCoprodIBool_inr.{w} (A B : Type w) [Group A] [Group B] (b : B) :
    coprodEquivCoprodIBool A B (.inr b) =
      @Monoid.CoprodI.of Bool (fun b ↦ cond b B A) _ true b := by
  simp [coprodEquivCoprodIBool]

@[simp]
theorem coprodEquivCoprodIBool_symm_of_false.{w} (A B : Type w) [Group A] [Group B] (a : A) :
    (coprodEquivCoprodIBool A B).symm
      (@Monoid.CoprodI.of Bool (fun b ↦ cond b B A) _ false a) = .inl a := by
  simp [coprodEquivCoprodIBool]

@[simp]
theorem coprodEquivCoprodIBool_symm_of_true.{w} (A B : Type w) [Group A] [Group B] (b : B) :
    (coprodEquivCoprodIBool A B).symm
      (@Monoid.CoprodI.of Bool (fun b ↦ cond b B A) _ true b) = .inr b := by
  simp [coprodEquivCoprodIBool]

/-- Binary ping-pong lemma for `Monoid.Coprod`: if `f₁ : H₁ →* G` and `f₂ : H₂ →* G` act on `α`
sending two nonempty disjoint subsets `X₁, X₂ ⊆ α` into each other (`f₁ h₁ • X₂ ⊆ X₁` for
`h₁ ≠ 1` and `f₂ h₂ • X₁ ⊆ X₂` for `h₂ ≠ 1`) and `3 ≤ #H₁`, then `Monoid.Coprod.lift f₁ f₂` is
injective. -/
theorem coprod_lift_injective_of_ping_pong.{v₁, v₂} {G α : Type*}
    {H₁ : Type v₁} {H₂ : Type v₂} [Group G] [Group H₁] [Group H₂]
    [MulAction G α] (f₁ : H₁ →* G) (f₂ : H₂ →* G) (hcard : 3 ≤ #H₁)
    (X₁ X₂ : Set α) (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty) (hdisj : Disjoint X₁ X₂)
    (hpp₁ : ∀ h : H₁, h ≠ 1 → f₁ h • X₂ ⊆ X₁)
    (hpp₂ : ∀ h : H₂, h ≠ 1 → f₂ h • X₁ ⊆ X₂) :
    Function.Injective (Monoid.Coprod.lift f₁ f₂) := by
  let U₁ := ULift.{v₂} H₁; let U₂ := ULift.{v₁} H₂
  let eU : Monoid.Coprod H₁ H₂ ≃* Monoid.Coprod U₁ U₂ :=
    MonoidHom.toMulEquiv
      (Monoid.Coprod.map MulEquiv.ulift.symm.toMonoidHom MulEquiv.ulift.symm.toMonoidHom)
      (Monoid.Coprod.map MulEquiv.ulift.toMonoidHom MulEquiv.ulift.toMonoidHom)
      (Monoid.Coprod.hom_ext (by ext; simp) (by ext; simp))
      (Monoid.Coprod.hom_ext (by ext; simp) (by ext; simp))
  let f : ∀ b : Bool, cond b U₂ U₁ →* G :=
    Bool.rec (f₁.comp MulEquiv.ulift.toMonoidHom) (f₂.comp MulEquiv.ulift.toMonoidHom)
  have hcardU : 3 ≤ #U₁ := by rw [Cardinal.mk_uLift, Cardinal.ofNat_le_lift_iff]; exact hcard
  have hinj : Function.Injective (Monoid.CoprodI.lift f) := by
    refine Monoid.CoprodI.lift_injective_of_ping_pong f (.inr ⟨false, hcardU⟩)
      (fun b ↦ cond b X₂ X₁) (Bool.rec hX₁ hX₂) (fun b₁ b₂ hne ↦ ?_) (fun b₁ b₂ hne ↦ ?_)
    · cases b₁ <;> cases b₂
      exacts [absurd rfl hne, hdisj, hdisj.symm, absurd rfl hne]
    · cases b₁ <;> cases b₂
      · exact absurd rfl hne
      · exact fun h hh ↦ hpp₁ h.down fun heq ↦ hh (ULift.ext heq)
      · exact fun h hh ↦ hpp₂ h.down fun heq ↦ hh (ULift.ext heq)
      · exact absurd rfl hne
  have hcomp : Monoid.Coprod.lift f₁ f₂ =
      (Monoid.CoprodI.lift f).comp
        ((coprodEquivCoprodIBool U₁ U₂).toMonoidHom.comp eU.toMonoidHom) :=
    Monoid.Coprod.hom_ext
      (by ext; simp [f, coprodEquivCoprodIBool, eU])
      (by ext; simp [f, coprodEquivCoprodIBool, eU])
  rw [hcomp]
  exact hinj.comp ((coprodEquivCoprodIBool U₁ U₂).injective.comp eU.injective)

end CoprodBridge

section DunwoodyTreeAndSplitting

variable {G : Type u} [Group G]

private theorem injective_pow_of_isMulTorsionFree [IsMulTorsionFree G] {g : G} (hg : g ≠ 1) :
    Function.Injective (fun n : ℕ ↦ g ^ n) := fun m n hmn ↦ by
  dsimp only at hmn; by_contra hne
  obtain ⟨d, hd_pos, hd_eq⟩ : ∃ d : ℕ, 0 < d ∧ g ^ d = 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨n - m, Nat.sub_pos_of_lt hlt, mul_left_cancel (a := g ^ m)
        (by rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hmn])⟩
    · exact ⟨m - n, Nat.sub_pos_of_lt hgt, mul_left_cancel (a := g ^ n)
        (by rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hmn])⟩
  exact hg (eq_of_pow_eq_pow_of_commute hd_pos.ne' (Commute.one_right g) (by simpa using hd_eq))

/-- Every nontrivial torsion-free group is infinite. -/
theorem infinite_of_nontrivial_of_isMulTorsionFree [Nontrivial G] [IsMulTorsionFree G] :
    Infinite G :=
  let ⟨_, hg⟩ := exists_ne (1 : G); Infinite.of_injective _ (injective_pow_of_isMulTorsionFree hg)

/-- In a torsion-free group with connected Cayley graph, only `1` maps a proper `S`-almost
invariant cut to itself or to its complement. -/
theorem eq_one_of_smul_eq_or_compl_of_isMulTorsionFree [IsMulTorsionFree G]
    {S A : Set G} (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsProperAlmostInvariant S A) {g : G} (hg : g • A = A ∨ g • A = Aᶜ) : g = 1 := by
  by_contra hg_ne
  have hmem : ∀ n : ℕ, g ^ n ∈ {h : G | h • A = A ∨ h • A = Aᶜ} := fun n ↦ by
    induction n with
    | zero => left; simp
    | succ k ih =>
      rw [pow_succ']
      have hc : g • Aᶜ = (g • A)ᶜ := by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
      rcases ih with hk | hk <;> rcases hg with hg₀ | hg₀
      · exact .inl (by rw [mul_smul, hk, hg₀])
      · exact .inr (by rw [mul_smul, hk, hg₀])
      · exact .inr (by rw [mul_smul, hk, hc, hg₀])
      · exact .inl (by rw [mul_smul, hk, hc, hg₀, compl_compl])
  exact Set.infinite_of_injective_forall_mem (injective_pow_of_isMulTorsionFree hg_ne) hmem
    (finite_smul_eq_or_compl hS_symm hS_gen hA)

/-- The Dunwoody directed cut set `ℰ(A) = {E ⊆ G | ∃ g : G, E = g • A ∨ E = g • Aᶜ}`. -/
@[expose] def dunwoodyDirectedCut (A : Set G) : Set (Set G) :=
  {E : Set G | ∃ g : G, E = g • A ∨ E = g • Aᶜ}

theorem mem_dunwoodyDirectedCut_self (A : Set G) : A ∈ dunwoodyDirectedCut A :=
  ⟨1, .inl (one_smul G A).symm⟩

theorem mem_dunwoodyDirectedCut_compl {A E : Set G} (hE : E ∈ dunwoodyDirectedCut A) :
    Eᶜ ∈ dunwoodyDirectedCut A := by
  rcases hE with ⟨g, rfl | rfl⟩
  · exact ⟨g, .inr (by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem])⟩
  · exact ⟨g, .inl (by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem])⟩

theorem mem_dunwoodyDirectedCut_smul (g : G) {A E : Set G} (hE : E ∈ dunwoodyDirectedCut A) :
    g • E ∈ dunwoodyDirectedCut A := by
  rcases hE with ⟨h, rfl | rfl⟩
  exacts [⟨g * h, .inl (mul_smul g h A).symm⟩, ⟨g * h, .inr (mul_smul g h Aᶜ).symm⟩]

/-- Pairwise nesting of all cuts in `dunwoodyDirectedCut A` when `A` is nested with translates. -/
theorem areNestedCuts_of_mem_dunwoodyDirectedCut {A : Set G}
    (hnested : ∀ g : G, AreNestedCuts A (g • A))
    {E F : Set G} (hE : E ∈ dunwoodyDirectedCut A) (hF : F ∈ dunwoodyDirectedCut A) :
    AreNestedCuts E F := by
  have hc : ∀ h : G, h • Aᶜ = (h • A)ᶜ := fun h ↦ by
    ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
  rcases hE with ⟨g₁, rfl | rfl⟩ <;> rcases hF with ⟨g₂, rfl | rfl⟩
  · rw [← areNestedCuts_smul_iff g₁⁻¹, inv_smul_smul, ← mul_smul]; exact hnested _
  · rw [hc, areNestedCuts_compl_right_iff, ← areNestedCuts_smul_iff g₁⁻¹, inv_smul_smul, ← mul_smul]
    exact hnested _
  · rw [hc, areNestedCuts_compl_left_iff, ← areNestedCuts_smul_iff g₁⁻¹, inv_smul_smul, ← mul_smul]
    exact hnested _
  · rw [hc, hc, areNestedCuts_compl_left_iff, areNestedCuts_compl_right_iff,
      ← areNestedCuts_smul_iff g₁⁻¹, inv_smul_smul, ← mul_smul]; exact hnested _

/-- Every cut in `dunwoodyDirectedCut A` is a minimal proper `S`-cut when `A` is. -/
theorem isMinimalProperCut_of_mem_dunwoodyDirectedCut {S A E : Set G}
    (hA : IsMinimalProperCut S A) (hE : E ∈ dunwoodyDirectedCut A) : IsMinimalProperCut S E := by
  rcases hE with ⟨g, rfl | rfl⟩
  exacts [(isMinimalProperCut_smul_iff g).mpr hA,
    (isMinimalProperCut_smul_iff g).mpr (isMinimalProperCut_compl_iff.mpr hA)]

theorem isProperCut_of_mem_dunwoodyDirectedCut {S A E : Set G}
    (hA : IsMinimalProperCut S A) (hE : E ∈ dunwoodyDirectedCut A) : IsProperCut E :=
  ((isProperAlmostInvariant_iff S E).mp
    ((isMinimalProperCut_iff S E).mp (isMinimalProperCut_of_mem_dunwoodyDirectedCut hA hE)).1).2

/-- The reversal involution `E ↦ Eᶜ` on `dunwoodyDirectedCut A`. -/
@[expose] def dunwoodyRev {A : Set G} (E : dunwoodyDirectedCut A) : dunwoodyDirectedCut A :=
  ⟨E.1ᶜ, mem_dunwoodyDirectedCut_compl E.2⟩

@[simp] theorem dunwoodyRev_val {A : Set G} (E : dunwoodyDirectedCut A) :
    (dunwoodyRev E).1 = E.1ᶜ := rfl

@[simp] theorem dunwoodyRev_dunwoodyRev {A : Set G} (E : dunwoodyDirectedCut A) :
    dunwoodyRev (dunwoodyRev E) = E := Subtype.ext (compl_compl E.1)

/-- Left translation `g • E` on `dunwoodyDirectedCut A`. -/
@[expose] def dunwoodySmulDart {A : Set G} (g : G) (E : dunwoodyDirectedCut A) :
    dunwoodyDirectedCut A := ⟨g • E.1, mem_dunwoodyDirectedCut_smul g E.2⟩

@[simp] theorem dunwoodySmulDart_val {A : Set G} (g : G) (E : dunwoodyDirectedCut A) :
    (dunwoodySmulDart g E).1 = g • E.1 := rfl

@[simp] theorem dunwoodySmulDart_one {A : Set G} (E : dunwoodyDirectedCut A) :
    dunwoodySmulDart (1 : G) E = E := Subtype.ext (one_smul G E.1)

@[simp] theorem dunwoodySmulDart_mul {A : Set G} (g h : G) (E : dunwoodyDirectedCut A) :
    dunwoodySmulDart (g * h) E = dunwoodySmulDart g (dunwoodySmulDart h E) :=
  Subtype.ext (mul_smul g h E.1)

@[simp] theorem dunwoodySmulDart_rev {A : Set G} (g : G) (E : dunwoodyDirectedCut A) :
    dunwoodySmulDart g (dunwoodyRev E) = dunwoodyRev (dunwoodySmulDart g E) := by
  ext x; simp [dunwoodySmulDart, Set.mem_smul_set_iff_inv_smul_mem]

/-- The principal orientation `𝓞_x = {E ∈ ℰ(A) | x ∈ E}` pointed toward `x ∈ G`. -/
@[expose] def dunwoodyPrincipalSet (A : Set G) (x : G) : Set (dunwoodyDirectedCut A) :=
  {E | x ∈ E.1}

/-- A consistent orientation on `dunwoodyDirectedCut A` (a vertex of Dunwoody's structure tree
`𝒯(A)`): chooses one cut from each `{E, Eᶜ}` pair, is upward closed, and differs finitely from
`dunwoodyPrincipalSet A 1`. -/
structure DunwoodyConsistentOrientation (A : Set G) where
  /-- Underlying set of chosen directed cuts. -/
  carrier : Set (dunwoodyDirectedCut A)
  /-- Antisymmetry / totality on each `{E, Eᶜ}` pair. -/
  mem_iff_notMem_rev : ∀ E : dunwoodyDirectedCut A, E ∈ carrier ↔ dunwoodyRev E ∉ carrier
  /-- Upward closure under subset inclusion on `G`. -/
  upper : ∀ ⦃E F : dunwoodyDirectedCut A⦄, E ∈ carrier → E.1 ⊆ F.1 → F ∈ carrier
  /-- Finite difference from the basepoint principal orientation `𝓞_1`. -/
  finite_sdiff_one : (carrier \ dunwoodyPrincipalSet A 1).Finite

@[ext] theorem DunwoodyConsistentOrientation.ext {A : Set G}
    {O₁ O₂ : DunwoodyConsistentOrientation A} (h : O₁.carrier = O₂.carrier) : O₁ = O₂ := by
  cases O₁; cases O₂; congr

/-- If two consistent orientations satisfy `O₁ ⊆ O₂`, they are equal. -/
theorem DunwoodyConsistentOrientation.eq_of_subset {A : Set G}
    {O₁ O₂ : DunwoodyConsistentOrientation A} (hsub : O₁.carrier ⊆ O₂.carrier) : O₁ = O₂ := by
  ext E; refine ⟨fun h ↦ hsub h, fun h₂ ↦ by_contra fun h₁ ↦ (O₂.mem_iff_notMem_rev E).mp h₂ ?_⟩
  exact hsub (by_contra fun hn ↦ h₁ ((O₁.mem_iff_notMem_rev E).mpr hn))

/-- For any two consistent orientations `O₁, O₂`, the difference `O₂ \ O₁` is finite. -/
theorem DunwoodyConsistentOrientation.finite_sdiff {A : Set G}
    (O₁ O₂ : DunwoodyConsistentOrientation A) : (O₂.carrier \ O₁.carrier).Finite := by
  refine (O₂.finite_sdiff_one.union (O₁.finite_sdiff_one.image dunwoodyRev)).subset fun E ⟨h₂, h₁⟩ ↦
    ?_
  by_cases h1 : E ∈ dunwoodyPrincipalSet A 1
  · exact .inr ⟨dunwoodyRev E,
      ⟨by_contra fun hn ↦ h₁ ((O₁.mem_iff_notMem_rev E).mpr hn), fun hr ↦ hr h1⟩,
      dunwoodyRev_dunwoodyRev E⟩
  · exact .inl ⟨h₂, h1⟩

/-- For any `x, y ∈ G`, finitely many cuts in `dunwoodyDirectedCut A` separate `x` from `y`. -/
theorem finite_dunwoodyDirectedCut_separating {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (x y : G) :
    ({E : dunwoodyDirectedCut A | x ∈ E.1 ∧ y ∉ E.1} : Set (dunwoodyDirectedCut A)).Finite := by
  refine ((finite_separatingMinimalCuts hS_fin hS_symm hS_gen x y).subset ?_).of_finite_image
    Subtype.val_injective.injOn
  rintro _ ⟨E, ⟨hxE, hyE⟩, rfl⟩
  exact ⟨isMinimalProperCut_of_mem_dunwoodyDirectedCut hA E.2, hxE, hyE⟩

/-- Every `x ∈ G` determines a consistent orientation `𝓞_x = {E | x ∈ E}`. -/
@[expose] def dunwoodyPrincipalOrientation {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (x : G) : DunwoodyConsistentOrientation A where
  carrier := dunwoodyPrincipalSet A x
  mem_iff_notMem_rev E := by simp [dunwoodyPrincipalSet]
  upper _ _ hE hsub := hsub hE
  finite_sdiff_one := finite_dunwoodyDirectedCut_separating hS_fin hS_symm hS_gen hA x 1

/-- Left translation `g • O` on consistent orientations. -/
@[expose] def dunwoodySmulOrientation {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (g : G) (O : DunwoodyConsistentOrientation A) :
    DunwoodyConsistentOrientation A where
  carrier := {E | dunwoodySmulDart g⁻¹ E ∈ O.carrier}
  mem_iff_notMem_rev E := by
    simp only [Set.mem_ofPred_eq, dunwoodySmulDart_rev]
    exact O.mem_iff_notMem_rev (dunwoodySmulDart g⁻¹ E)
  upper _ _ hE hsub := O.upper hE (Set.image_mono hsub)
  finite_sdiff_one := by
    refine ((O.finite_sdiff_one.image (dunwoodySmulDart g)).union
      (finite_dunwoodyDirectedCut_separating hS_fin hS_symm hS_gen hA g 1)).subset
      fun E ⟨hgO, hn1⟩ ↦ ?_
    by_cases hgE : g ∈ E.1
    · exact .inr ⟨hgE, hn1⟩
    · refine .inl ⟨dunwoodySmulDart g⁻¹ E, ⟨hgO, fun h1 ↦ hgE ?_⟩, ?_⟩
      · simpa [dunwoodyPrincipalSet, Set.mem_smul_set_iff_inv_smul_mem] using h1
      · rw [← dunwoodySmulDart_mul, mul_inv_cancel, dunwoodySmulDart_one]

@[simp] theorem dunwoodySmulOrientation_one {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (O : DunwoodyConsistentOrientation A) :
    dunwoodySmulOrientation hS_fin hS_symm hS_gen hA 1 O = O := by
  ext E; simp [dunwoodySmulOrientation]

@[simp] theorem dunwoodySmulOrientation_mul {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (g h : G) (O : DunwoodyConsistentOrientation A) :
    dunwoodySmulOrientation hS_fin hS_symm hS_gen hA (g * h) O =
      dunwoodySmulOrientation hS_fin hS_symm hS_gen hA g
        (dunwoodySmulOrientation hS_fin hS_symm hS_gen hA h O) := by
  ext E; simp [dunwoodySmulOrientation, mul_inv_rev, dunwoodySmulDart_mul]

/-- The source orientation `src(E) = {F ∈ ℰ(A) | E ⊂ F ∨ Eᶜ ⊆ F}` of a directed cut `E`. -/
@[expose] def dunwoodySrcOrientation {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (E : dunwoodyDirectedCut A) : DunwoodyConsistentOrientation A where
  carrier := {F : dunwoodyDirectedCut A | E.1 ⊂ F.1 ∨ E.1ᶜ ⊆ F.1}
  mem_iff_notMem_rev F := by
    have hE_prop := (isProperCut_iff E.1).mp (isProperCut_of_mem_dunwoodyDirectedCut hA E.2)
    constructor
    · rintro (hss | hsub) (hss_c | hsub_c)
      · obtain ⟨z, hzE⟩ := hE_prop.1.nonempty; exact (hss_c.1 hzE) (hss.1 hzE)
      · exact hss.2 (Set.compl_subset_compl.mp hsub_c)
      · rw [dunwoodyRev_val] at hss_c; exact hss_c.2 (Set.compl_subset_comm.mp hsub)
      · obtain ⟨z, hzEc⟩ := hE_prop.2.nonempty; exact (hsub_c hzEc) (hsub hzEc)
    · intro hnot
      simp only [Set.mem_ofPred_eq, dunwoodyRev_val, not_or] at hnot
      rcases (areNestedCuts_iff E.1 F.1).mp
          (areNestedCuts_of_mem_dunwoodyDirectedCut hnested E.2 F.2) with h | h | h | h
      · exact if heq : E.1 = F.1 then absurd (by rw [heq]) hnot.2 else .inl (lt_of_le_of_ne h heq)
      · exact if heq : E.1 = F.1ᶜ then .inr (by rw [heq, compl_compl])
          else absurd (lt_of_le_of_ne h heq) hnot.1
      · exact absurd (Set.compl_subset_compl.mpr h) hnot.2
      · exact .inr (Set.compl_subset_comm.mp h)
  upper _ _ hF₁ hsub := hF₁.elim (fun h ↦ .inl (h.trans_subset hsub)) (fun h ↦ .inr (h.trans hsub))
  finite_sdiff_one := by
    have hE_prop := (isProperCut_iff E.1).mp (isProperCut_of_mem_dunwoodyDirectedCut hA E.2)
    obtain ⟨x₁, hx₁⟩ := hE_prop.1.nonempty; obtain ⟨x₀, hx₀⟩ := hE_prop.2.nonempty
    refine ((finite_dunwoodyDirectedCut_separating hS_fin hS_symm hS_gen hA x₁ 1).union
      (finite_dunwoodyDirectedCut_separating hS_fin hS_symm hS_gen hA x₀ 1)).subset ?_
    rintro F ⟨hss | hsub, hn1⟩
    exacts [.inl ⟨hss.1 hx₁, hn1⟩, .inr ⟨hsub hx₀, hn1⟩]

@[simp] theorem dunwoodySrcOrientation_smul {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (g : G) (E : dunwoodyDirectedCut A) :
    dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested (dunwoodySmulDart g E) =
      dunwoodySmulOrientation hS_fin hS_symm hS_gen hA g
        (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested E) := by
  ext F
  have hcompl : (g • E.1)ᶜ = g • E.1ᶜ := by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
  have hsub : ∀ X Y : Set G, g • X ⊆ Y ↔ X ⊆ g⁻¹ • Y := fun X Y ↦
    ⟨fun h x hx ↦ by simpa [Set.mem_smul_set_iff_inv_smul_mem] using h (Set.smul_mem_smul_set hx),
     fun h ↦ by rintro y ⟨x, hx, rfl⟩; simpa [Set.mem_smul_set_iff_inv_smul_mem] using h hx⟩
  have hssub : g • E.1 ⊂ F.1 ↔ E.1 ⊂ g⁻¹ • F.1 := by
    rw [Set.ssubset_iff_subset_ne, Set.ssubset_iff_subset_ne, hsub]
    exact and_congr_right fun _ ↦ not_congr ⟨fun heq ↦ by rw [← heq]; simp,
      fun heq ↦ by rw [heq]; simp⟩
  simp only [dunwoodySrcOrientation, dunwoodySmulOrientation, dunwoodySmulDart_val,
    Set.mem_ofPred_eq, hcompl, hsub, hssub]

theorem notMem_dunwoodySrcOrientation {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (E : dunwoodyDirectedCut A) :
    E ∉ (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested E).carrier := by
  rintro (hss | hsub)
  · exact hss.ne rfl
  · obtain ⟨z, hzEc⟩ := ((isProperCut_iff E.1).mp
      (isProperCut_of_mem_dunwoodyDirectedCut hA E.2)).2.nonempty
    exact hzEc (hsub hzEc)

/-- `tgt(E) = src(Eᶜ)` differs from `src(E)` only by flipping `{Eᶜ}` to `{E}`. -/
theorem dunwoodySrcOrientation_rev_carrier {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (E F : dunwoodyDirectedCut A) :
    F ∈ (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested (dunwoodyRev E)).carrier ↔
      F = E ∨ (F ≠ dunwoodyRev E ∧
        F ∈ (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested E).carrier) := by
  have hnotEc := notMem_dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested (dunwoodyRev E)
  constructor
  · intro hF
    by_cases hFE : F = E
    · exact .inl hFE
    · refine .inr ⟨fun hFEc ↦ hnotEc (hFEc ▸ hF), ?_⟩
      rcases hF with hss | hsub
      · exact .inr hss.le
      · rw [dunwoodyRev_val, compl_compl] at hsub
        exact .inl (lt_of_le_of_ne hsub (Subtype.coe_ne_coe.mpr hFE).symm)
  · rintro (rfl | ⟨hFEc, hss | hsub⟩)
    · right; rw [dunwoodyRev_val, compl_compl]
    · right; rw [dunwoodyRev_val, compl_compl]; exact hss.le
    · exact .inl (lt_of_le_of_ne hsub (Subtype.coe_ne_coe.mpr hFEc).symm)

/-- Two distinct darts `E ≠ F` sharing the same source vertex in Dunwoody's graph are disjoint. -/
theorem disjoint_of_dunwoodySrcOrientation_eq {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    {E F : dunwoodyDirectedCut A}
    (hsrc : dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested E =
      dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested F)
    (hne : E ≠ F) : E.1 ⊆ F.1ᶜ := by
  have hnotF := notMem_dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested F
  have hFc_in : dunwoodyRev F ∈
      (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested E).carrier := by
    rw [hsrc]
    exact by_contra fun hn ↦ hnotF
      (((dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested F).mem_iff_notMem_rev F).mpr hn)
  rcases hFc_in with hss | hsub
  · exact hss.le
  · exfalso
    have hE_in : E ∈ (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested F).carrier :=
      .inl (lt_of_le_of_ne (Set.compl_subset_compl.mp hsub) (Subtype.coe_ne_coe.mpr hne.symm))
    rw [← hsrc] at hE_in
    exact notMem_dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested E hE_in

/-- Dunwoody's Serre graph `𝒯(A)` associated to a nested minimal proper `S`-cut `A`. -/
@[expose] def dunwoodySerreGraph {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A)) :
    TauCeti.SerreGraph where
  V := DunwoodyConsistentOrientation A
  E := dunwoodyDirectedCut A
  src := dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested
  rev := dunwoodyRev
  rev_rev := dunwoodyRev_dunwoodyRev
  rev_ne E heq := by
    have hval : E.1ᶜ = E.1 := congrArg Subtype.val heq
    obtain ⟨z, hz⟩ := ((isProperCut_iff E.1).mp
      (isProperCut_of_mem_dunwoodyDirectedCut hA E.2)).1.nonempty
    exact (hval.symm ▸ hz : z ∈ E.1ᶜ) hz

/-- Dunwoody's Serre graph `𝒯(A)` is a Serre tree (`Connected` and `IsAcyclic`). -/
theorem dunwoodySerreGraph_isTree {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A)) :
    (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).IsTree := by
  classical
  set Γ := dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested
  rw [TauCeti.SerreGraph.isTree_iff, TauCeti.SerreGraph.connected_iff,
    TauCeti.SerreGraph.isAcyclic_iff]
  refine ⟨⟨⟨dunwoodyPrincipalOrientation hS_fin hS_symm hS_gen hA 1⟩, ?_⟩, ?_⟩
  · rw [TauCeti.SerreGraph.preconnected_iff]
    suffices hconn : ∀ n : ℕ, ∀ O₁ O₂ : Γ.V,
        (O₂.carrier \ O₁.carrier).ncard = n → Nonempty (Γ.Path O₁ O₂) from
      fun O₁ O₂ ↦ hconn _ O₁ O₂ rfl
    intro n; induction n with
    | zero =>
      intro O₁ O₂ h0
      have hemp : O₂.carrier \ O₁.carrier = ∅ := (Set.ncard_eq_zero (O₁.finite_sdiff O₂)).mp h0
      have heq : O₂ = O₁ := DunwoodyConsistentOrientation.eq_of_subset fun x hx ↦
        by_contra fun hxnot ↦ (hemp ▸ ⟨hx, hxnot⟩ : x ∈ (∅ : Set _))
      subst heq; exact ⟨Quiver.Path.nil⟩
    | succ k ih =>
      intro O₁ O₂ hcard
      obtain ⟨FS, hFS⟩ := (O₁.finite_sdiff O₂).exists_finset_coe
      have hFS_card : FS.card = k + 1 := by rw [← Set.ncard_coe_finset, hFS, hcard]
      let score : dunwoodyDirectedCut A → ℕ :=
        fun X ↦ (FS.filter fun Y : dunwoodyDirectedCut A ↦ X.1 ⊆ Y.1).card
      obtain ⟨E, hE_FS, hE_min⟩ := FS.exists_min_image score (Finset.card_pos.mp (by omega))
      have hE_mem : E ∈ O₂.carrier \ O₁.carrier := hFS ▸ Finset.mem_coe.mpr hE_FS
      have hE_max : ∀ F ∈ O₂.carrier \ O₁.carrier, E.1 ⊂ F.1 → False := fun F hF hss ↦ by
        have hF_FS : F ∈ FS := Finset.mem_coe.mp (hFS.symm ▸ hF)
        have hsub_flt : FS.filter (fun Y : dunwoodyDirectedCut A ↦ F.1 ⊆ Y.1) ⊂
            FS.filter (fun Y : dunwoodyDirectedCut A ↦ E.1 ⊆ Y.1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun Y hY ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter] at hY ⊢; exact ⟨hY.1, hss.le.trans hY.2⟩
          · have hE_in_E : E ∈ FS.filter (fun Y : dunwoodyDirectedCut A ↦ E.1 ⊆ Y.1) :=
              Finset.mem_filter.mpr ⟨hE_FS, Set.Subset.rfl⟩
            rw [← heq, Finset.mem_filter] at hE_in_E
            exact hss.ne (Set.Subset.antisymm hss.le hE_in_E.2)
        exact not_lt_of_ge (hE_min F hF_FS) (Finset.card_lt_card hsub_flt)
      have hO₁_eq : O₁ = Γ.src E := by
        symm; refine DunwoodyConsistentOrientation.eq_of_subset fun F hF_src ↦ ?_
        rcases hF_src with hss | hsub
        · exact by_contra fun hn ↦ hE_max F ⟨O₂.upper hE_mem.1 hss.le, hn⟩ hss
        · exact by_contra fun hn ↦ hE_mem.2 (O₁.upper
            (by_contra fun hrc ↦ hn ((O₁.mem_iff_notMem_rev F).mpr hrc))
            (Set.compl_subset_comm.mp hsub))
      have hO₁_src : (O₁ : DunwoodyConsistentOrientation A) =
          dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested E := hO₁_eq
      have hsdiff_tgt : O₂.carrier \ (Γ.tgt E).carrier = (O₂.carrier \ O₁.carrier) \ {E} := by
        ext F; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        have hlhs : F ∉ (Γ.tgt E : DunwoodyConsistentOrientation A).carrier ↔
            ¬ (F = E ∨ (F ≠ dunwoodyRev E ∧
              F ∈ (O₁ : DunwoodyConsistentOrientation A).carrier)) := by
          change F ∉ (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested
            (dunwoodyRev E)).carrier ↔ _
          rw [dunwoodySrcOrientation_rev_carrier hS_fin hS_symm hS_gen hA hnested E F, ← hO₁_src]
        rw [hlhs]
        constructor
        · rintro ⟨hFO₂, hnot⟩; rw [not_or] at hnot
          refine ⟨⟨hFO₂, fun hFO₁ ↦ hnot.2 ⟨?_, hFO₁⟩⟩, hnot.1⟩
          rintro rfl; exact (O₂.mem_iff_notMem_rev E).mp hE_mem.1 hFO₂
        · rintro ⟨⟨hFO₂, hFO₁⟩, hFE⟩
          exact ⟨hFO₂, fun h ↦ h.elim hFE (fun h' ↦ hFO₁ h'.2)⟩
      have hcard_tgt : (O₂.carrier \ (Γ.tgt E).carrier).ncard = k := by
        rw [hsdiff_tgt]
        have h1 := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hE_mem)
          (O₁.finite_sdiff O₂)
        rw [Set.ncard_singleton, hcard] at h1; omega
      obtain ⟨q⟩ := ih (Γ.tgt E) O₂ hcard_tgt
      exact ⟨((Γ.dart E).toPath.cast hO₁_eq.symm rfl).comp q⟩
  · intro u p hp_red
    suffices hno : ∀ n : ℕ, ∀ v : Γ.V, ∀ q : Γ.Path v v,
        q.length = n → TauCeti.SerreGraph.Path.IsReduced Γ q → q = Quiver.Path.nil from
      hno p.length u p rfl hp_red
    intro n; refine Nat.strong_induction_on n fun n ih v q hlen hq_red ↦ ?_
    cases q with
    | nil => rfl
    | cons q₀ f_last =>
      exfalso
      have hpersist : ∀ {a b : Γ.V} (r : Γ.Path a b) (D : Γ.E),
          (D : dunwoodyDirectedCut A) ∈ (a : DunwoodyConsistentOrientation A).carrier →
          Γ.rev D ∉ TauCeti.SerreGraph.Path.darts Γ r →
          (D : dunwoodyDirectedCut A) ∈ (b : DunwoodyConsistentOrientation A).carrier := by
        intro a b r D hDa hnot_rev; induction r with
        | nil => exact hDa
        | @cons c d r₀ g_hom ihr =>
          rw [TauCeti.SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton,
            not_or] at hnot_rev
          rcases g_hom with ⟨g_dart, rfl, rfl⟩
          have hne_rev : (D : dunwoodyDirectedCut A) ≠ dunwoodyRev g_dart := fun heq ↦
            hnot_rev.2 ((congrArg dunwoodyRev heq).trans (dunwoodyRev_dunwoodyRev g_dart) :
              (Γ.rev D : dunwoodyDirectedCut A) = (g_dart : dunwoodyDirectedCut A))
          exact (dunwoodySrcOrientation_rev_carrier hS_fin hS_symm hS_gen hA hnested
            g_dart D).mpr (.inr ⟨hne_rev, ihr hnot_rev.1⟩)
      have hfirst : ∀ {a b : Γ.V} (r : Γ.Path a b), 0 < r.length →
          ∃ (e₁ : Γ.E) (hs : Γ.src e₁ = a) (r' : Γ.Path (Γ.tgt e₁) b),
            r = ((Γ.dart e₁).toPath.cast hs rfl).comp r' := by
        intro a b r hr_pos; induction r with
        | nil => simp at hr_pos
        | @cons c d r₀ g_hom ihr =>
          cases r₀ with
          | nil =>
            rcases g_hom with ⟨e₁, rfl, rfl⟩
            refine ⟨e₁, rfl, .nil, ?_⟩
            simp only [Quiver.Path.comp_nil, Quiver.Hom.toPath]
            congr 1; exact Subtype.ext (by simp)
          | cons _ _ =>
            obtain ⟨e₁, hs, r', hr_eq⟩ := ihr (by simp)
            exact ⟨e₁, hs, r'.cons g_hom, by rw [hr_eq]; rfl⟩
      obtain ⟨e₁, hs₁, r', hq_eq⟩ := hfirst (q₀.cons f_last) (by simp)
      have he₁_tgt :
          (e₁ : dunwoodyDirectedCut A) ∈ (Γ.tgt e₁ : DunwoodyConsistentOrientation A).carrier :=
        (dunwoodySrcOrientation_rev_carrier hS_fin hS_symm hS_gen hA hnested e₁ e₁).mpr (.inl rfl)
      have he₁_not_v :
          (e₁ : dunwoodyDirectedCut A) ∉ (v : DunwoodyConsistentOrientation A).carrier := by
        rw [← hs₁]; exact notMem_dunwoodySrcOrientation hS_fin hS_symm hS_gen hA hnested e₁
      obtain ⟨p_mid, p_rest, hr'_eq⟩ := TauCeti.SerreGraph.Path.exists_eq_cons_comp_of_mem_darts
        Γ r' (by_contra fun hn ↦ he₁_not_v (hpersist r' e₁ he₁_tgt hn))
      have hq_red' : TauCeti.SerreGraph.Path.IsReduced Γ
          (((Γ.dart e₁).toPath.cast hs₁ rfl).comp
            ((p_mid.cons (Γ.dart (Γ.rev e₁))).comp p_rest)) := by rwa [← hr'_eq, ← hq_eq]
      have hred_mid : TauCeti.SerreGraph.Path.IsReduced Γ p_mid :=
        ((hq_red'.of_comp_right Γ).of_comp_left Γ).of_cons
      have hp_mid_ne : p_mid ≠ Quiver.Path.nil := by
        rintro rfl
        have hcomp_iff := (TauCeti.SerreGraph.Path.isReduced_comp_iff Γ
          ((Γ.dart e₁).toPath.cast hs₁ rfl)
          ((Quiver.Path.nil.cons (Γ.dart (Γ.rev e₁))).comp p_rest)).mp hq_red'
        have hhead : Γ.rev e₁ ∈ (TauCeti.SerreGraph.Path.darts Γ
            ((Quiver.Path.nil.cons (Γ.dart (Γ.rev e₁))).comp p_rest)).head? := by
          rw [TauCeti.SerreGraph.Path.darts_comp, TauCeti.SerreGraph.Path.darts_cons,
            TauCeti.SerreGraph.Path.darts_nil]
          simp
        exact hcomp_iff.2.2 e₁ (by simp) (Γ.rev e₁) hhead rfl
      have hlen_lt : p_mid.length < n := by
        have hlen_eq := congrArg (fun x ↦ (TauCeti.SerreGraph.Path.darts Γ x).length) hq_eq
        rw [hr'_eq] at hlen_eq
        simp only [TauCeti.SerreGraph.Path.darts_comp, TauCeti.SerreGraph.Path.darts_cast,
          TauCeti.SerreGraph.Path.darts_toPath, TauCeti.SerreGraph.Path.darts_cons,
          TauCeti.SerreGraph.Path.length_darts, List.length_append,
          List.length_singleton] at hlen_eq
        rw [Quiver.Path.length_cons] at hlen; omega
      exact hp_mid_ne (ih p_mid.length hlen_lt (Γ.tgt e₁) p_mid rfl hred_mid)

/-- Equivalence of consistent orientations induced by left translation by `g ∈ G`. -/
@[expose] def dunwoodyOrientationEquiv {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (g : G) :
    DunwoodyConsistentOrientation A ≃ DunwoodyConsistentOrientation A where
  toFun := dunwoodySmulOrientation hS_fin hS_symm hS_gen hA g
  invFun := dunwoodySmulOrientation hS_fin hS_symm hS_gen hA g⁻¹
  left_inv O := by rw [← dunwoodySmulOrientation_mul, inv_mul_cancel, dunwoodySmulOrientation_one]
  right_inv O := by rw [← dunwoodySmulOrientation_mul, mul_inv_cancel, dunwoodySmulOrientation_one]

/-- Equivalence of Dunwoody directed cuts induced by left translation by `g ∈ G`. -/
@[expose] def dunwoodyDartEquiv {A : Set G} (g : G) :
    dunwoodyDirectedCut A ≃ dunwoodyDirectedCut A where
  toFun := dunwoodySmulDart g
  invFun := dunwoodySmulDart g⁻¹
  left_inv E := by rw [← dunwoodySmulDart_mul, inv_mul_cancel, dunwoodySmulDart_one]
  right_inv E := by rw [← dunwoodySmulDart_mul, mul_inv_cancel, dunwoodySmulDart_one]

/-- Group action homomorphism `G →* (dunwoodySerreGraph ...).Aut` by left translation. -/
@[expose] def dunwoodyAction {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A)) :
    G →* (dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested).Aut where
  toFun g :=
    { equivV := dunwoodyOrientationEquiv hS_fin hS_symm hS_gen hA g
      equivE := dunwoodyDartEquiv g
      map_src := dunwoodySrcOrientation_smul hS_fin hS_symm hS_gen hA hnested g
      map_rev := dunwoodySmulDart_rev g }
  map_one' := TauCeti.SerreGraph.Iso.ext
    (dunwoodySmulOrientation_one hS_fin hS_symm hS_gen hA) dunwoodySmulDart_one
  map_mul' g h := TauCeti.SerreGraph.Iso.ext
    (dunwoodySmulOrientation_mul hS_fin hS_symm hS_gen hA g h) (dunwoodySmulDart_mul g h)

/-- Dunwoody's structure `G`-tree `𝒯(A)` (`TauCeti.GTree G`) for a nested minimal proper `S`-cut
`A` in a torsion-free group `G`. -/
@[expose] def dunwoodyGTree [IsMulTorsionFree G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A)) :
    TauCeti.GTree G where
  toSerreGraph := dunwoodySerreGraph hS_fin hS_symm hS_gen hA hnested
  isTree := dunwoodySerreGraph_isTree hS_fin hS_symm hS_gen hA hnested
  action := dunwoodyAction hS_fin hS_symm hS_gen hA hnested
  action_smul_ne_rev g E heq := by
    have hE_prop := ((isMinimalProperCut_iff S E.1).mp
      (isMinimalProperCut_of_mem_dunwoodyDirectedCut hA E.2)).1
    have hval : g • E.1 = E.1ᶜ := congrArg (fun d : dunwoodyDirectedCut A ↦ d.1) heq
    have hg1 := eq_one_of_smul_eq_or_compl_of_isMulTorsionFree hS_symm hS_gen hE_prop (.inr hval)
    rw [hg1, one_smul] at hval
    obtain ⟨z, hz⟩ := ((isProperCut_iff E.1).mp
      ((isProperAlmostInvariant_iff S E.1).mp hE_prop).2).1.nonempty
    exact (hval ▸ hz : z ∈ E.1ᶜ) hz

private theorem dunwoodyGTree_smul_dart_eq [IsMulTorsionFree G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (g : G) (e : (dunwoodyGTree hS_fin hS_symm hS_gen hA hnested).E) :
    (g • e : dunwoodyDirectedCut A) = dunwoodySmulDart g e := by
  rw [TauCeti.GTree.smul_dart_def, TauCeti.SerreGraph.Aut.smul_dart_def]; rfl

private theorem dunwoodyGTree_smul_vertex_eq [IsMulTorsionFree G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (g : G) (O : (dunwoodyGTree hS_fin hS_symm hS_gen hA hnested).V) :
    (g • O : DunwoodyConsistentOrientation A) =
      dunwoodySmulOrientation hS_fin hS_symm hS_gen hA g O := by
  rw [TauCeti.GTree.smul_vertex_def, TauCeti.SerreGraph.Aut.smul_vertex_def]; rfl

/-- Every dart stabilizer in `dunwoodyGTree` is trivial when `G` is torsion-free. -/
theorem stabilizer_dunwoodyGTree_dart_eq_bot [IsMulTorsionFree G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A))
    (e : (dunwoodyGTree hS_fin hS_symm hS_gen hA hnested).E) :
    MulAction.stabilizer G e = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rw [MulAction.mem_stabilizer_iff] at hg
  have hg' : (g • e : dunwoodyDirectedCut A) = (e : dunwoodyDirectedCut A) := hg
  rw [dunwoodyGTree_smul_dart_eq] at hg'
  have hE_prop := ((isMinimalProperCut_iff S e.1).mp
    (isMinimalProperCut_of_mem_dunwoodyDirectedCut hA e.2)).1
  exact Subgroup.mem_bot.mpr (eq_one_of_smul_eq_or_compl_of_isMulTorsionFree hS_symm hS_gen
    hE_prop (.inl (congrArg Subtype.val hg')))

/-- `dunwoodyGTree` has no global fixed vertex (`¬ T.IsEllipticSubgroup ⊤`). -/
theorem not_isEllipticSubgroup_top_dunwoodyGTree [IsMulTorsionFree G] {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) (hnested : ∀ g : G, AreNestedCuts A (g • A)) :
    ¬ (dunwoodyGTree hS_fin hS_symm hS_gen hA hnested).IsEllipticSubgroup ⊤ := by
  rw [TauCeti.GTree.isEllipticSubgroup_iff_forall]; rintro ⟨O, hO_fix⟩
  let e₀ : dunwoodyDirectedCut A := ⟨A, mem_dunwoodyDirectedCut_self A⟩
  have hA_prop := ((isMinimalProperCut_iff S A).mp hA).1
  obtain ⟨E, hE_prop, hE_in⟩ :
      ∃ E : dunwoodyDirectedCut A, IsProperAlmostInvariant S E.1 ∧ E ∈ O.carrier := by
    by_cases he₀ : e₀ ∈ O.carrier
    · exact ⟨e₀, hA_prop, he₀⟩
    · refine ⟨dunwoodyRev e₀, isProperAlmostInvariant_compl_iff.mpr hA_prop, ?_⟩
      exact by_contra fun hn ↦
        he₀ (((O : DunwoodyConsistentOrientation A).mem_iff_notMem_rev e₀).mpr hn)
  have hE_cuts := (isProperCut_iff E.1).mp ((isProperAlmostInvariant_iff S E.1).mp hE_prop).2
  have hmap_mem : ∀ x ∈ E.1ᶜ,
      dunwoodySmulDart x⁻¹ E ∈
        (O : DunwoodyConsistentOrientation A).carrier \ dunwoodyPrincipalSet A 1 := fun x hxEc ↦ by
    refine ⟨?_, fun h1 ↦ hxEc ?_⟩
    · have hfix : (x • O : DunwoodyConsistentOrientation A) = O := hO_fix x (Subgroup.mem_top x)
      rw [dunwoodyGTree_smul_vertex_eq] at hfix
      exact (hfix.symm ▸ hE_in : E ∈ (dunwoodySmulOrientation hS_fin hS_symm hS_gen hA x O).carrier)
    · have h1' : (1 : G) ∈ x⁻¹ • E.1 := h1
      rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, mul_one] at h1'
  have hinj : Function.Injective (fun x : G ↦ dunwoodySmulDart x⁻¹ E) := fun x y hxy ↦ by
    have hval : x⁻¹ • E.1 = y⁻¹ • E.1 := congrArg Subtype.val hxy
    have hmul : (y * x⁻¹) • E.1 = E.1 := by rw [mul_smul, hval, smul_inv_smul]
    exact (mul_inv_eq_one.mp
      (eq_one_of_smul_eq_or_compl_of_isMulTorsionFree hS_symm hS_gen hE_prop (.inl hmul))).symm
  exact hE_cuts.2 (((O : DunwoodyConsistentOrientation A).finite_sdiff_one.subset
    (Set.image_subset_iff.mpr hmap_mem)).of_finite_image hinj.injOn)

/-- **Stallings' Torsion-Free One-Edge Splitting Theorem**: if `G` is a torsion-free group with a
finite symmetric generating set `S` and admits a proper `S`-almost invariant cut, then either `G`
is isomorphic to `H₁ ∗ H₂` for two nontrivial subgroups `H₁, H₂ ≤ G`, or `G` is isomorphic to
`H₁ ∗ Multiplicative ℤ` for a subgroup `H₁ ≤ G`. -/
theorem exists_coprod_splitting_of_properAlmostInvariant [IsMulTorsionFree G] {S : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hex : ∃ A : Set G, IsProperAlmostInvariant S A) :
    (∃ H₁ H₂ : Subgroup G, Nontrivial H₁ ∧ Nontrivial H₂ ∧
      Nonempty (G ≃* Monoid.Coprod H₁ H₂)) ∨
    (∃ H₁ : Subgroup G, Nonempty (G ≃* Monoid.Coprod H₁ (Multiplicative ℤ))) := by
  classical
  obtain ⟨A, hA_min, hnested, _⟩ := exists_nested_minimalProperCut hS_fin hS_symm hS_gen hex
  have hA_prop := ((isMinimalProperCut_iff S A).mp hA_min).1
  have hA_cuts := (isProperCut_iff A).mp ((isProperAlmostInvariant_iff S A).mp hA_prop).2
  set T := dunwoodyGTree hS_fin hS_symm hS_gen hA_min hnested
  let d₀ : dunwoodyDirectedCut A := ⟨A, mem_dunwoodyDirectedCut_self A⟩
  set e₀ : T.E := d₀; set v₀ : T.V := T.src e₀; set v₁ : T.V := T.tgt e₀
  have hnot_ell := not_isEllipticSubgroup_top_dunwoodyGTree hS_fin hS_symm hS_gen hA_min hnested
  have hsmul_ne_compl : ∀ g : G, g • A ≠ Aᶜ := fun g heq ↦ by
    have hg1 := eq_one_of_smul_eq_or_compl_of_isMulTorsionFree hS_symm hS_gen hA_prop (.inr heq)
    rw [hg1, one_smul] at heq
    obtain ⟨z, hz⟩ := hA_cuts.1.nonempty; exact (heq ▸ hz : z ∈ Aᶜ) hz
  have hdart_orb : ∀ e : T.E, ∃ g : G, e = g • e₀ ∨ e = g • T.rev e₀ := fun e ↦ by
    rcases e.2 with ⟨g, he | he⟩
    · exact ⟨g, .inl ((Subtype.ext he.symm : (g • e₀ : dunwoodyDirectedCut A) = e).symm)⟩
    · exact ⟨g, .inr ((Subtype.ext he.symm : (g • T.rev e₀ : dunwoodyDirectedCut A) = e).symm)⟩
  have hcard_of_nt : ∀ H : Subgroup G, Nontrivial H → 3 ≤ #H := fun H hnt ↦
    let hinf : Infinite H := @infinite_of_nontrivial_of_isMulTorsionFree H _ hnt _
    ((Cardinal.natCast_lt_aleph0 (n := 3)).le).trans (@Cardinal.aleph0_le_mk H hinf)
  have hnt_of_ne_bot : ∀ H : Subgroup G, H ≠ ⊥ → Nontrivial H := fun H hne ↦ by
    obtain ⟨h, hhH, hh1⟩ : ∃ h ∈ H, h ≠ 1 := by_contra fun hall ↦
      hne ((Subgroup.eq_bot_iff_forall H).mpr fun x hx ↦ by_contra fun hx1 ↦ hall ⟨x, hx, hx1⟩)
    exact ⟨⟨⟨h, hhH⟩, 1, fun heq ↦ hh1 (congrArg Subtype.val heq)⟩⟩
  by_cases hloop : ∃ t : G, t • v₁ = v₀
  · right
    rcases hloop with ⟨t, ht_v⟩
    set G₀ : Subgroup G := MulAction.stabilizer G v₀; refine ⟨G₀, ?_⟩
    set φZ : Multiplicative ℤ →* G := zpowersHom G t
    set ψ : Monoid.Coprod G₀ (Multiplicative ℤ) →* G := Monoid.Coprod.lift G₀.subtype φZ
    have hψ_surj : Function.Surjective ψ := by
      have hrange_G₀ : ∀ h : G₀, (h : G) ∈ ψ.range := fun h ↦ ⟨Monoid.Coprod.inl h, rfl⟩
      have hrange_t : t ∈ ψ.range := ⟨Monoid.Coprod.inr (.ofAdd 1), by simp [ψ, φZ]⟩
      suffices hpath : ∀ (n : ℕ) (w : T.V) (p : T.Path v₀ w), p.length = n →
          ∀ g : G, w = g • v₀ → g ∈ ψ.range from fun g ↦
        let ⟨p⟩ := T.isTree.nonempty_path v₀ (g • v₀); hpath p.length (g • v₀) p rfl g rfl
      intro n; induction n with
      | zero =>
        intro w p hlen g hgw; cases p with
        | nil => exact hrange_G₀ ⟨g, hgw.symm⟩
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro w p hlen g hgw; cases p with
        | nil => simp at hlen
        | @cons u w p₀ d_hom =>
          rcases d_hom with ⟨d, rfl, rfl⟩
          have ihm := ih (T.src d) p₀ (by simp at hlen; omega)
          rcases hdart_orb d with ⟨h, rfl | rfl⟩
          · have htgt_d : T.tgt (h • e₀) = (h * t⁻¹) • v₀ := by
              change T.src (T.rev (h • e₀)) = (h * t⁻¹) • v₀
              rw [T.rev_smul, T.src_smul, mul_smul]
              change h • v₁ = h • t⁻¹ • v₀; rw [← ht_v, inv_smul_smul]
            have hht_in : h * t⁻¹ ∈ ψ.range :=
              mul_mem (ihm h (T.src_smul h e₀)) (inv_mem hrange_t)
            have hstab : g⁻¹ * (h * t⁻¹) ∈ G₀ := by
              rw [MulAction.mem_stabilizer_iff, mul_smul, ← htgt_d, hgw, inv_smul_smul]
            simpa using inv_mem (by
              simpa [mul_assoc] using mul_mem (hrange_G₀ ⟨_, hstab⟩) (inv_mem hht_in) :
              g⁻¹ ∈ ψ.range)
          · have hsrc_d : T.src (h • T.rev e₀) = (h * t⁻¹) • v₀ := by
              rw [T.src_smul, mul_smul]; change h • v₁ = h • t⁻¹ • v₀; rw [← ht_v, inv_smul_smul]
            have htgt_d : T.tgt (h • T.rev e₀) = h • v₀ := by
              change T.src (T.rev (h • T.rev e₀)) = h • v₀
              rw [T.rev_smul, T.rev_rev, T.src_smul]
            have hh_in : h ∈ ψ.range := by
              simpa [mul_assoc] using mul_mem (ihm (h * t⁻¹) hsrc_d) hrange_t
            have hstab : g⁻¹ * h ∈ G₀ := by
              rw [MulAction.mem_stabilizer_iff, mul_smul, ← htgt_d, hgw, inv_smul_smul]
            simpa using inv_mem (by
              simpa [mul_assoc] using mul_mem (hrange_G₀ ⟨_, hstab⟩) (inv_mem hh_in) :
              g⁻¹ ∈ ψ.range)
    have ht_v_eq : dunwoodySmulOrientation hS_fin hS_symm hS_gen hA_min t
        (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested (dunwoodyRev d₀)) =
        dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀ := by
      have h : (t • v₁ : DunwoodyConsistentOrientation A) = v₀ := ht_v
      rwa [dunwoodyGTree_smul_vertex_eq] at h
    have hsrc_tAc : dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested
        (dunwoodySmulDart t (dunwoodyRev d₀)) =
        dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀ := by
      rw [dunwoodySrcOrientation_smul, ht_v_eq]
    have hA_ssub_tA : A ⊂ t • A := by
      have hA_in_v₁ : d₀ ∈
          (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested (dunwoodyRev d₀)).carrier :=
        (dunwoodySrcOrientation_rev_carrier hS_fin hS_symm hS_gen hA_min hnested d₀ d₀).mpr
          (.inl rfl)
      have htA_in_v₀ : dunwoodySmulDart t d₀ ∈
          (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀).carrier := by
        rw [← ht_v_eq]
        exact (by rwa [← dunwoodySmulDart_mul, inv_mul_cancel, dunwoodySmulDart_one] :
          dunwoodySmulDart t⁻¹ (dunwoodySmulDart t d₀) ∈
            (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested (dunwoodyRev d₀)).carrier)
      rcases htA_in_v₀ with hss | hsub
      · exact hss
      · exfalso
        have hsub' : t • Aᶜ ⊆ A := by
          rintro x ⟨y, hyAc, rfl⟩
          exact by_contra fun hxA ↦ hyAc (by
            have h2 : t • y ∈ t • A := hsub hxA
            rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul] at h2)
        have hne_tAc : t • Aᶜ ≠ A := fun heq ↦ hsmul_ne_compl t (by
          have hc : (t • Aᶜ)ᶜ = t • A := by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
          rw [← hc, heq])
        have he₀_in : d₀ ∈ (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested
            (dunwoodySmulDart t (dunwoodyRev d₀))).carrier := .inl (lt_of_le_of_ne hsub' hne_tAc)
        rw [hsrc_tAc] at he₀_in
        exact notMem_dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀ he₀_in
    have htAc_ssub_Ac : t • Aᶜ ⊂ Aᶜ := by
      have hc : t • Aᶜ = (t • A)ᶜ := by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
      rw [hc, Set.ssubset_iff_subset_ne]
      exact ⟨Set.compl_subset_compl.mpr hA_ssub_tA.le,
        fun heq ↦ hA_ssub_tA.ne (compl_inj_iff.mp heq).symm⟩
    have ht_inv_A_ssub : t⁻¹ • A ⊂ A := by
      rw [Set.ssubset_iff_subset_ne]
      refine ⟨?_, fun heq ↦ hA_ssub_tA.ne ((smul_inv_smul t A).symm.trans (congrArg (t • ·) heq))⟩
      rintro x ⟨y, hyA, rfl⟩; simpa [Set.mem_smul_set_iff_inv_smul_mem] using hA_ssub_tA.1 hyA
    have hψ_inj : Function.Injective ψ := by
      by_cases hG₀_bot : G₀ = ⊥
      · have hpow_Ac : ∀ k : ℕ, 1 ≤ k → (t ^ k) • Aᶜ ⊂ Aᶜ := fun k hk ↦ by
          induction k with
          | zero => omega
          | succ m ihm =>
            cases m with
            | zero => simpa using htAc_ssub_Ac
            | succ _ =>
              rw [pow_succ', mul_smul]
              exact (Set.image_mono (ihm (by omega)).le).trans_ssubset htAc_ssub_Ac
        have hφZ_inj : Function.Injective φZ := by
          rw [injective_iff_map_eq_one]; intro z hz; change t ^ z.toAdd = 1 at hz
          suffices hz0 : z.toAdd = 0 from Multiplicative.toAdd.injective hz0
          by_contra hne0
          obtain ⟨k, hk_pos, htk⟩ : ∃ k : ℕ, 1 ≤ k ∧ t ^ k = 1 := by
            rcases lt_or_gt_of_ne hne0 with hneg | hpos
            · refine ⟨(-z.toAdd).toNat, by omega, ?_⟩
              have h1 : t ^ (-z.toAdd) = 1 := by rw [zpow_neg, hz, inv_one]
              have hk_eq : -z.toAdd = (-z.toAdd).toNat := by omega
              rwa [hk_eq, zpow_natCast] at h1
            · refine ⟨z.toAdd.toNat, by omega, ?_⟩
              have hk_eq : z.toAdd = z.toAdd.toNat := by omega
              rwa [← zpow_natCast, ← hk_eq]
          have hss := hpow_Ac k hk_pos; rw [htk, one_smul] at hss; exact hss.ne rfl
        have hsub_G₀ : Subsingleton G₀ := (Subgroup.eq_bot_iff_forall G₀).mp hG₀_bot |> fun hall ↦
          ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((hall a ha).trans (hall b hb).symm)⟩
        have hψ_eq : ψ = φZ.comp Monoid.Coprod.snd :=
          Monoid.Coprod.hom_ext (by ext x; simp [ψ, @Subsingleton.elim G₀ hsub_G₀ x 1])
            (by ext; simp [ψ])
        have heq : (Monoid.Coprod.inr : Multiplicative ℤ →*
            Monoid.Coprod G₀ (Multiplicative ℤ)).comp Monoid.Coprod.snd = .id _ :=
          Monoid.Coprod.hom_ext (by ext x; simp [@Subsingleton.elim G₀ hsub_G₀ x 1]) (by ext; simp)
        rw [hψ_eq]
        exact hφZ_inj.comp (Function.LeftInverse.injective (g := Monoid.Coprod.inr)
          fun w ↦ congr($heq w))
      · have hnt : Nontrivial G₀ := hnt_of_ne_bot G₀ hG₀_bot
        set X₁ : Set G := Aᶜ ∩ (t • A); set X₂ : Set G := A ∪ (t • Aᶜ)
        have hdisj : Disjoint X₁ X₂ := Set.disjoint_left.mpr fun x ⟨hxAc, hxtA⟩ hx2 ↦
          hx2.elim hxAc fun hxtAc ↦ by
            rw [Set.mem_smul_set_iff_inv_smul_mem] at hxtA hxtAc; exact hxtAc hxtA
        have hpp₁ : ∀ h : G₀, h ≠ 1 → G₀.subtype h • X₂ ⊆ X₁ := by
          intro ⟨h, hh_v₀⟩ hh_ne
          have hh_ne1 : h ≠ 1 := fun heq ↦ hh_ne (Subtype.ext heq)
          let d₁ : dunwoodyDirectedCut A := dunwoodySmulDart t (dunwoodyRev d₀)
          have hhv₀' : dunwoodySmulOrientation hS_fin hS_symm hS_gen hA_min h
              (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀) =
              dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀ := by
            have h0 : (h • v₀ : DunwoodyConsistentOrientation A) = v₀ := hh_v₀
            rwa [dunwoodyGTree_smul_vertex_eq] at h0
          have hsrc_hd₀ : dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested
              (dunwoodySmulDart h d₀) =
              dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀ := by
            rw [dunwoodySrcOrientation_smul, hhv₀']
          have hsrc_hd₁ : dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested
              (dunwoodySmulDart h d₁) =
              dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀ := by
            rw [dunwoodySrcOrientation_smul, hsrc_tAc, hhv₀']
          have h1 : h • A ⊆ Aᶜ :=
            disjoint_of_dunwoodySrcOrientation_eq hS_fin hS_symm hS_gen hA_min hnested hsrc_hd₀
              fun heq ↦ hh_ne1 (eq_one_of_smul_eq_or_compl_of_isMulTorsionFree hS_symm hS_gen
                hA_prop (.inl (congrArg Subtype.val heq)))
          have h2 : h • A ⊆ (t • Aᶜ)ᶜ :=
            disjoint_of_dunwoodySrcOrientation_eq hS_fin hS_symm hS_gen hA_min hnested
              (hsrc_hd₀.trans hsrc_tAc.symm) fun heq ↦ by
                have hval : h • A = t • Aᶜ := congrArg Subtype.val heq
                exact hsmul_ne_compl (t⁻¹ * h) (by rw [mul_smul, hval, inv_smul_smul])
          have h3 : h • (t • Aᶜ) ⊆ Aᶜ :=
            disjoint_of_dunwoodySrcOrientation_eq hS_fin hS_symm hS_gen hA_min hnested hsrc_hd₁
              fun heq ↦ by
                have hval : h • (t • Aᶜ) = A := congrArg Subtype.val heq
                have hc : (h • (t • Aᶜ))ᶜ = (h * t) • A := by
                  ext x; simp [mul_smul, Set.mem_smul_set_iff_inv_smul_mem]
                exact hsmul_ne_compl (h * t) (by rw [← hc, hval])
          have h4 : h • (t • Aᶜ) ⊆ (t • Aᶜ)ᶜ :=
            disjoint_of_dunwoodySrcOrientation_eq hS_fin hS_symm hS_gen hA_min hnested
              (hsrc_hd₁.trans hsrc_tAc.symm) fun heq ↦ hh_ne1 (by
                have hval : h • (t • Aᶜ) = t • Aᶜ := congrArg Subtype.val heq
                have hval' : (t⁻¹ * h * t) • Aᶜ = Aᶜ := by
                  rw [mul_smul, mul_smul, hval, inv_smul_smul]
                have htht1 := eq_one_of_smul_eq_or_compl_of_isMulTorsionFree hS_symm hS_gen
                  (isProperAlmostInvariant_compl_iff.mpr hA_prop) (.inl hval')
                simpa [mul_assoc] using congrArg (fun x ↦ t * x * t⁻¹) htht1)
          have hc_eq : (t • Aᶜ)ᶜ = t • A := by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
          rw [hc_eq] at h2 h4
          rintro y ⟨x, hxA | hxtAc, rfl⟩
          · exact ⟨h1 (Set.smul_mem_smul_set hxA), h2 (Set.smul_mem_smul_set hxA)⟩
          · exact ⟨h3 (Set.smul_mem_smul_set hxtAc), h4 (Set.smul_mem_smul_set hxtAc)⟩
        obtain ⟨h_wit, hh_wit⟩ := @exists_ne G₀ hnt 1; obtain ⟨a_wit, ha_wit⟩ := hA_cuts.1.nonempty
        have hX₁ : X₁.Nonempty :=
          ⟨(h_wit : G) • a_wit, hpp₁ h_wit hh_wit (Set.smul_mem_smul_set (.inl ha_wit))⟩
        have hX₂ : X₂.Nonempty := hA_cuts.1.nonempty.mono Set.subset_union_left
        have hpp₂ : ∀ z : Multiplicative ℤ, z ≠ 1 → φZ z • X₁ ⊆ X₂ := fun z hz_ne ↦ by
          have hz0 : z.toAdd ≠ 0 := fun h0 ↦ hz_ne (Multiplicative.toAdd.injective h0)
          change (t ^ z.toAdd) • X₁ ⊆ X₂
          rcases lt_or_gt_of_ne hz0 with hneg | hpos
          · obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, z.toAdd = -(k + 1 : ℕ) :=
              ⟨(-z.toAdd - 1).toNat, by omega⟩
            rw [hk_eq, zpow_neg, zpow_natCast]
            have hpow_neg : ∀ m : ℕ, ((t ^ m)⁻¹) • A ⊆ A := fun m ↦ by
              induction m with
              | zero => simp
              | succ _ ihm =>
                rw [pow_succ, mul_inv_rev, mul_smul]
                exact (Set.image_mono ihm).trans ht_inv_A_ssub.le
            rintro y ⟨x, ⟨_, a, haA, rfl⟩, rfl⟩; left
            change (t ^ (k + 1))⁻¹ * (t * a) ∈ A
            rw [pow_succ', mul_inv_rev, mul_assoc, inv_mul_cancel_left]
            exact hpow_neg k (Set.smul_mem_smul_set haA)
          · obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, z.toAdd = (k + 1 : ℕ) := ⟨(z.toAdd - 1).toNat, by omega⟩
            rw [hk_eq, zpow_natCast]
            have hpow_pos : ∀ m : ℕ, (t ^ (m + 1)) • Aᶜ ⊆ t • Aᶜ := fun m ↦ by
              induction m with
              | zero => simp
              | succ m' ihm =>
                rw [pow_succ t (m' + 1), mul_smul]
                exact (Set.image_mono htAc_ssub_Ac.le).trans ihm
            rintro y ⟨x, ⟨hxAc, _⟩, rfl⟩; exact .inr (hpow_pos k (Set.smul_mem_smul_set hxAc))
        exact coprod_lift_injective_of_ping_pong G₀.subtype φZ (hcard_of_nt G₀ hnt) X₁ X₂ hX₁ hX₂
          hdisj hpp₁ hpp₂
    exact ⟨(MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm⟩
  · left
    have hloop' : ∀ t : G, t • v₁ ≠ v₀ := fun t ht ↦ hloop ⟨t, ht⟩
    set G₀ : Subgroup G := MulAction.stabilizer G v₀
    set G₁ : Subgroup G := MulAction.stabilizer G v₁
    set ψ : Monoid.Coprod G₀ G₁ →* G := Monoid.Coprod.lift G₀.subtype G₁.subtype
    have hψ_surj : Function.Surjective ψ := by
      have hrange_G₀ : ∀ h : G₀, (h : G) ∈ ψ.range := fun h ↦ ⟨Monoid.Coprod.inl h, rfl⟩
      have hrange_G₁ : ∀ k : G₁, (k : G) ∈ ψ.range := fun k ↦ ⟨Monoid.Coprod.inr k, rfl⟩
      suffices hpath : ∀ (n : ℕ) (w : T.V) (p : T.Path v₀ w), p.length = n →
          (∀ g : G, w = g • v₀ → g ∈ ψ.range) ∧ (∀ g : G, w = g • v₁ → g ∈ ψ.range) from
        fun g ↦ let ⟨p⟩ := T.isTree.nonempty_path v₀ (g • v₀); (hpath p.length _ p rfl).1 g rfl
      intro n; induction n with
      | zero =>
        intro w p hlen; cases p with
        | nil => exact ⟨fun g hgw ↦ hrange_G₀ ⟨g, hgw.symm⟩, fun g hgw ↦ absurd hgw.symm (hloop' g)⟩
        | cons _ _ => simp at hlen
      | succ m ih =>
        intro w p hlen; cases p with
        | nil => simp at hlen
        | @cons u w p₀ d_hom =>
          rcases d_hom with ⟨d, rfl, rfl⟩
          have ihm := ih (T.src d) p₀ (by simp at hlen; omega)
          rcases hdart_orb d with ⟨h, rfl | rfl⟩
          · have hh_in : h ∈ ψ.range := ihm.1 h (T.src_smul h e₀)
            have htgt_d : T.tgt (h • e₀) = h • v₁ := by
              change T.src (T.rev (h • e₀)) = h • v₁; rw [T.rev_smul, T.src_smul]; rfl
            refine ⟨fun g hgw ↦ ?_, fun g hgw ↦ ?_⟩
            · exfalso
              have hmv : (h⁻¹ * g) • v₀ = v₁ := by rw [mul_smul, ← hgw, htgt_d, inv_smul_smul]
              exact hloop' (h⁻¹ * g)⁻¹ (by rw [← hmv, inv_smul_smul])
            · have hstab : g⁻¹ * h ∈ G₁ := by
                rw [MulAction.mem_stabilizer_iff, mul_smul, ← htgt_d, hgw, inv_smul_smul]
              simpa using inv_mem (by
                simpa [mul_assoc] using mul_mem (hrange_G₁ ⟨_, hstab⟩) (inv_mem hh_in) :
                g⁻¹ ∈ ψ.range)
          · have hh_in : h ∈ ψ.range := ihm.2 h (T.src_smul h (T.rev e₀))
            have htgt_d : T.tgt (h • T.rev e₀) = h • v₀ := by
              change T.src (T.rev (h • T.rev e₀)) = h • v₀
              rw [T.rev_smul, T.rev_rev, T.src_smul]
            refine ⟨fun g hgw ↦ ?_, fun g hgw ↦ ?_⟩
            · have hstab : g⁻¹ * h ∈ G₀ := by
                rw [MulAction.mem_stabilizer_iff, mul_smul, ← htgt_d, hgw, inv_smul_smul]
              simpa using inv_mem (by
                simpa [mul_assoc] using mul_mem (hrange_G₀ ⟨_, hstab⟩) (inv_mem hh_in) :
                g⁻¹ ∈ ψ.range)
            · exfalso
              have hmv : (g⁻¹ * h) • v₀ = v₁ := by rw [mul_smul, ← htgt_d, hgw, inv_smul_smul]
              exact hloop' (g⁻¹ * h)⁻¹ (by rw [← hmv, inv_smul_smul])
    have hsup_top : G₀ ⊔ G₁ = ⊤ := by
      rw [eq_top_iff]; intro g _; obtain ⟨w, rfl⟩ := hψ_surj g
      have hcomp : ψ = (G₀ ⊔ G₁).subtype.comp
          (Monoid.Coprod.lift (Subgroup.inclusion le_sup_left)
            (Subgroup.inclusion le_sup_right)) :=
        Monoid.Coprod.hom_ext (by ext; rfl) (by ext; rfl)
      rw [hcomp]
      exact ((Monoid.Coprod.lift (Subgroup.inclusion le_sup_left)
        (Subgroup.inclusion le_sup_right)) w).2
    have hnt₀ : Nontrivial G₀ := hnt_of_ne_bot G₀ fun hbot ↦ by
      rw [hbot, bot_sup_eq] at hsup_top
      exact hnot_ell (TauCeti.GTree.isEllipticSubgroup_iff.mpr ⟨v₁, hsup_top ▸ le_rfl⟩)
    have hnt₁ : Nontrivial G₁ := hnt_of_ne_bot G₁ fun hbot ↦ by
      rw [hbot, sup_bot_eq] at hsup_top
      exact hnot_ell (TauCeti.GTree.isEllipticSubgroup_iff.mpr ⟨v₀, hsup_top ▸ le_rfl⟩)
    have hpp₁ : ∀ h : G₀, h ≠ 1 → G₀.subtype h • A ⊆ Aᶜ := by
      intro ⟨h, hh_v₀⟩ hh_ne
      have hh_ne1 : h ≠ 1 := fun heq ↦ hh_ne (Subtype.ext heq)
      have hhv₀' : dunwoodySmulOrientation hS_fin hS_symm hS_gen hA_min h
          (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀) =
          dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀ := by
        have h0 : (h • v₀ : DunwoodyConsistentOrientation A) = v₀ := hh_v₀
        rwa [dunwoodyGTree_smul_vertex_eq] at h0
      have hsrc_hd₀ : dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested
          (dunwoodySmulDart h d₀) =
          dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested d₀ := by
        rw [dunwoodySrcOrientation_smul, hhv₀']
      exact disjoint_of_dunwoodySrcOrientation_eq hS_fin hS_symm hS_gen hA_min hnested hsrc_hd₀
        fun heq ↦ hh_ne1 (eq_one_of_smul_eq_or_compl_of_isMulTorsionFree hS_symm hS_gen hA_prop
          (.inl (congrArg Subtype.val heq)))
    have hpp₂ : ∀ k : G₁, k ≠ 1 → G₁.subtype k • Aᶜ ⊆ A := by
      intro ⟨k, hk_v₁⟩ hk_ne
      have hk_ne1 : k ≠ 1 := fun heq ↦ hk_ne (Subtype.ext heq)
      have hkv₁' : dunwoodySmulOrientation hS_fin hS_symm hS_gen hA_min k
          (dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested (dunwoodyRev d₀)) =
          dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested (dunwoodyRev d₀) := by
        have h0 : (k • v₁ : DunwoodyConsistentOrientation A) = v₁ := hk_v₁
        rwa [dunwoodyGTree_smul_vertex_eq] at h0
      have hsrc_kd₀c : dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested
          (dunwoodySmulDart k (dunwoodyRev d₀)) =
          dunwoodySrcOrientation hS_fin hS_symm hS_gen hA_min hnested (dunwoodyRev d₀) := by
        rw [dunwoodySrcOrientation_smul, hkv₁']
      have hsub := disjoint_of_dunwoodySrcOrientation_eq hS_fin hS_symm hS_gen hA_min hnested
        hsrc_kd₀c fun heq ↦ hk_ne1 (eq_one_of_smul_eq_or_compl_of_isMulTorsionFree hS_symm hS_gen
          (isProperAlmostInvariant_compl_iff.mpr hA_prop) (.inl (congrArg Subtype.val heq)))
      change k • Aᶜ ⊆ Aᶜᶜ at hsub; rwa [compl_compl] at hsub
    have hψ_inj := coprod_lift_injective_of_ping_pong G₀.subtype G₁.subtype (hcard_of_nt G₀ hnt₀)
      Aᶜ A hA_cuts.2.nonempty hA_cuts.1.nonempty disjoint_compl_left hpp₁ hpp₂
    exact ⟨G₀, G₁, hnt₀, hnt₁, ⟨(MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm⟩⟩

end DunwoodyTreeAndSplitting

end Group
end
