module

public import PaperLib.Algebra.Tropical.Valuation
public import PaperLib.AlgebraicGeometry.Berkovich.ValuativeTree.ValueGroup

/-!
# Value-Group Equivalence, Pullback Embeddings, and Valuation Subrings

This module develops equivalence of additive valuations via value-group isomorphisms, pushforward
rigidity via convex kernels, pullback value-group embeddings, and field valuation-subring residue
criteria for `AddValuation A (WithTop Λ)`:

1. **Value-group equivalence (`AddValuation.IsValueGroupEquiv`, `AddValuation.IsEquiv`)**:
   equality of support ideals (`IsEquiv.supp_eq`), the equivalence relation `IsValueGroupEquiv`,
   the canonical ordered group isomorphism `IsEquiv.valueGroupOrderIso`, uniqueness
   `existsUnique_valueGroupOrderIso_of_isEquiv`, equivalence with Mathlib's `AddValuation.IsEquiv`
   (`isValueGroupEquiv_iff_isEquiv`), and pushforward characterization
   `isEquiv_map_toValueGroup_iff_ker_eq_bot`.
2. **Pullback value-group homomorphisms (`AddValuation.comapValueGroupHom`)**:
   the canonical injective ordered homomorphism `(μ.comap f).valueGroup →+o μ.valueGroup`,
   characterization of `(μ.comap f).IsEquiv v` via value-group embeddings
   (`isEquiv_comap_iff_exists_valueGroupHom`), and uniqueness
   `orderAddMonoidHom_unique_of_map_toValueGroup`.
3. **Field valuation subrings and residue-field criteria**:
   `ne_zero_of_eq_coe`, `map_inv_eq_neg_of_eq_coe`, `mem_maximalIdeal_iff`,
   `notMem_maximalIdeal_iff`, `residue_eq_zero_iff`, and `residue_ne_zero_iff`.

## Main declarations

- `AddValuation.IsEquiv.supp_eq`: equivalent additive valuations have equal support ideals.
- `AddValuation.IsValueGroupEquiv`, `AddValuation.IsEquiv.valueGroupOrderIso`,
  `AddValuation.existsUnique_valueGroupOrderIso_of_isEquiv`,
  `AddValuation.isValueGroupEquiv_iff_isEquiv`: value-group equivalence and canonical isomorphisms.
- `AddValuation.isEquiv_map_toValueGroup_iff_ker_eq_bot`: pushforward equivalence iff trivial
  kernel.
- `AddValuation.comapValueGroupHom`, `AddValuation.isEquiv_comap_iff_exists_valueGroupHom`,
  `AddValuation.orderAddMonoidHom_unique_of_map_toValueGroup`: pullback value-group embeddings.
- `AddValuation.ne_zero_of_eq_coe`, `AddValuation.map_inv_eq_neg_of_eq_coe`,
  `AddValuation.residue_eq_zero_iff`, `AddValuation.residue_ne_zero_iff`: valuation-subring
  residue criteria.
-/

public section

namespace AddValuation

section GeneralEquiv
variable {R Γ₀ Γ'₀ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]
  [LinearOrderedAddCommMonoidWithTop Γ'₀]

private theorem isEquiv_iff_forall_le_iff {S : Type*} [Ring S] {v₁ : AddValuation S Γ₀}
    {v₂ : AddValuation S Γ'₀} : v₁.IsEquiv v₂ ↔ ∀ a b : S, v₁ a ≤ v₁ b ↔ v₂ a ≤ v₂ b :=
  ⟨fun h a b ↦ h b a, fun h a b ↦ h b a⟩

/-- Equivalent additive valuations on a commutative ring have equal support ideals. -/
theorem IsEquiv.supp_eq {v₁ : AddValuation R Γ₀} {v₂ : AddValuation R Γ'₀} (h : v₁.IsEquiv v₂) :
    v₁.supp = v₂.supp := Ideal.ext fun _ ↦ not_iff_not.mp h.ne_top
end GeneralEquiv

section Equivalence
variable {A B Λ Λ₀ Λ₁ Λ₂ Λ₃ : Type*} [CommRing A] [CommRing B]
  [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  [AddCommGroup Λ₀] [LinearOrder Λ₀] [IsOrderedAddMonoid Λ₀]
  [AddCommGroup Λ₁] [LinearOrder Λ₁] [IsOrderedAddMonoid Λ₁]
  [AddCommGroup Λ₂] [LinearOrder Λ₂] [IsOrderedAddMonoid Λ₂]
  [AddCommGroup Λ₃] [LinearOrder Λ₃] [IsOrderedAddMonoid Λ₃]

/-- Value-group equivalence of `μ` and `ν` via an isomorphism `μ.valueGroup ≃+o ν.valueGroup`
intertwining `μ.toValueGroup` and `ν.toValueGroup`. -/
def IsValueGroupEquiv (μ : AddValuation A (WithTop Λ₁)) (ν : AddValuation A (WithTop Λ₂)) : Prop :=
  ∃ φ : μ.valueGroup ≃+o ν.valueGroup, ∀ a : A, WithTop.map φ (μ.toValueGroup a) = ν.toValueGroup a

/-- Definitional unfolding of `μ.IsValueGroupEquiv ν`. -/
theorem isValueGroupEquiv_def (μ : AddValuation A (WithTop Λ₁)) (ν : AddValuation A (WithTop Λ₂)) :
    μ.IsValueGroupEquiv ν = ∃ φ : μ.valueGroup ≃+o ν.valueGroup,
      ∀ a : A, WithTop.map φ (μ.toValueGroup a) = ν.toValueGroup a := (rfl)

/-- `μ` and `ν` are value-group equivalent iff some `φ : μ.valueGroup ≃+o ν.valueGroup`
intertwines `μ.toValueGroup` and `ν.toValueGroup`. -/
@[grind =]
theorem isValueGroupEquiv_iff (μ : AddValuation A (WithTop Λ₁))
    (ν : AddValuation A (WithTop Λ₂)) :
    μ.IsValueGroupEquiv ν ↔ ∃ φ : μ.valueGroup ≃+o ν.valueGroup,
      ∀ a : A, WithTop.map φ (μ.toValueGroup a) = ν.toValueGroup a := Iff.rfl

/-- Value-group equivalence of additive valuations is reflexive. -/
@[refl]
theorem IsValueGroupEquiv.refl (μ : AddValuation A (WithTop Λ)) : μ.IsValueGroupEquiv μ :=
  ⟨OrderAddMonoidIso.refl μ.valueGroup, fun a ↦ by cases μ.toValueGroup a <;> rfl⟩

/-- Value-group equivalence of additive valuations is symmetric. -/
@[symm]
theorem IsValueGroupEquiv.symm {μ : AddValuation A (WithTop Λ₁)}
    {ν : AddValuation A (WithTop Λ₂)} (h : μ.IsValueGroupEquiv ν) : ν.IsValueGroupEquiv μ := by
  rcases h with ⟨φ, hφ⟩; refine ⟨φ.symm, fun a ↦ ?_⟩
  rw [← hφ a, WithTop.map_map]; cases μ.toValueGroup a <;> simp

/-- Value-group equivalence of additive valuations is transitive. -/
@[trans]
theorem IsValueGroupEquiv.trans {μ : AddValuation A (WithTop Λ₁)}
    {ν : AddValuation A (WithTop Λ₂)} {ω : AddValuation A (WithTop Λ₃)}
    (h₁ : μ.IsValueGroupEquiv ν) (h₂ : ν.IsValueGroupEquiv ω) : μ.IsValueGroupEquiv ω := by
  rcases h₁ with ⟨φ, hφ⟩; rcases h₂ with ⟨ψ, hψ⟩
  exact ⟨φ.trans ψ, fun a ↦ by rw [← hψ a, ← hφ a, WithTop.map_map]; rfl⟩

section IsoOfEquiv
variable {μ : AddValuation A (WithTop Λ₁)} {ν : AddValuation A (WithTop Λ₂)}

private def castPrimeComplPair (h : μ.IsEquiv ν)
    (p : ↥μ.supp.primeCompl × ↥μ.supp.primeCompl) : ↥ν.supp.primeCompl × ↥ν.supp.primeCompl :=
  (⟨p.1.1, mt (ν.mem_supp_iff _).mpr (h.ne_top.mp (mt (μ.mem_supp_iff _).mp p.1.2))⟩,
    ⟨p.2.1, mt (ν.mem_supp_iff _).mpr (h.ne_top.mp (mt (μ.mem_supp_iff _).mp p.2.2))⟩)

private theorem pairDiff_castPrimeComplPair_le_iff (h : μ.IsEquiv ν)
    (p q : ↥μ.supp.primeCompl × ↥μ.supp.primeCompl) :
    ν.pairDiff (castPrimeComplPair h p) ≤ ν.pairDiff (castPrimeComplPair h q) ↔
      μ.pairDiff p ≤ μ.pairDiff q := by
  rw [pairDiff_le_iff, pairDiff_le_iff]; exact (isEquiv_iff_forall_le_iff.mp h _ _).symm

private noncomputable def valueGroupFunOfIsEquiv (h : μ.IsEquiv ν) (x : μ.valueGroup) :
    ν.valueGroup :=
  ν.pairDiff (castPrimeComplPair h (Function.surjInv μ.pairDiff_surjective x))

private theorem valueGroupFunOfIsEquiv_pairDiff (h : μ.IsEquiv ν)
    (p : ↥μ.supp.primeCompl × ↥μ.supp.primeCompl) :
    valueGroupFunOfIsEquiv h (μ.pairDiff p) = ν.pairDiff (castPrimeComplPair h p) := by
  have heq := Function.surjInv_eq μ.pairDiff_surjective (μ.pairDiff p)
  exact le_antisymm ((pairDiff_castPrimeComplPair_le_iff h _ _).mpr heq.le)
    ((pairDiff_castPrimeComplPair_le_iff h _ _).mpr heq.ge)

/-- Canonical ordered group isomorphism `μ.valueGroup ≃+o ν.valueGroup` from `h : μ.IsEquiv ν`,
sending `μ(a) - μ(b)` to `ν(a) - ν(b)` for `a, b ∉ μ.supp`. -/
noncomputable def IsEquiv.valueGroupOrderIso (h : μ.IsEquiv ν) : μ.valueGroup ≃+o ν.valueGroup where
  toFun := valueGroupFunOfIsEquiv h
  invFun := valueGroupFunOfIsEquiv h.symm
  left_inv x := by
    obtain ⟨p, rfl⟩ := μ.pairDiff_surjective x
    rw [valueGroupFunOfIsEquiv_pairDiff, valueGroupFunOfIsEquiv_pairDiff]; rfl
  right_inv y := by
    obtain ⟨q, rfl⟩ := ν.pairDiff_surjective y
    rw [valueGroupFunOfIsEquiv_pairDiff, valueGroupFunOfIsEquiv_pairDiff]; rfl
  map_add' x y := by
    obtain ⟨p, rfl⟩ := μ.pairDiff_surjective x; obtain ⟨q, rfl⟩ := μ.pairDiff_surjective y
    rw [← pairDiff_mul, valueGroupFunOfIsEquiv_pairDiff, valueGroupFunOfIsEquiv_pairDiff,
      valueGroupFunOfIsEquiv_pairDiff, ← pairDiff_mul]; rfl
  map_le_map_iff' {x y} := by
    obtain ⟨p, rfl⟩ := μ.pairDiff_surjective x; obtain ⟨q, rfl⟩ := μ.pairDiff_surjective y
    rw [valueGroupFunOfIsEquiv_pairDiff, valueGroupFunOfIsEquiv_pairDiff,
      pairDiff_castPrimeComplPair_le_iff]

/-- Action of `h.valueGroupOrderIso` on a pairwise difference `μ.pairDiff (a, b)`. -/
theorem IsEquiv.valueGroupOrderIso_pairDiff (h : μ.IsEquiv ν) (a b : ↥μ.supp.primeCompl) :
    h.valueGroupOrderIso (μ.pairDiff (a, b)) =
      ν.pairDiff (⟨a.1, mt (ν.mem_supp_iff _).mpr (h.ne_top.mp (mt (μ.mem_supp_iff _).mp a.2))⟩,
        ⟨b.1, mt (ν.mem_supp_iff _).mpr (h.ne_top.mp (mt (μ.mem_supp_iff _).mp b.2))⟩) :=
  valueGroupFunOfIsEquiv_pairDiff h (a, b)

/-- `h.valueGroupOrderIso` intertwines `μ.toValueGroup` and `ν.toValueGroup`. -/
@[simp]
theorem IsEquiv.map_valueGroupOrderIso_toValueGroup (h : μ.IsEquiv ν) (a : A) :
    WithTop.map h.valueGroupOrderIso (μ.toValueGroup a) = ν.toValueGroup a := by
  by_cases ha : a ∈ μ.supp
  · rw [(μ.toValueGroup_eq_top_iff a).mpr ((μ.mem_supp_iff a).mp ha),
      (ν.toValueGroup_eq_top_iff a).mpr ((ν.mem_supp_iff a).mp (h.supp_eq ▸ ha)), WithTop.map_top]
  · have ha' : a ∈ μ.supp.primeCompl := ha
    have haν' : a ∈ ν.supp.primeCompl :=
      mt (ν.mem_supp_iff a).mpr (h.ne_top.mp (mt (μ.mem_supp_iff a).mp ha))
    have h1 : μ.untopValueGroup ⟨a, ha'⟩ = μ.pairDiff (⟨a, ha'⟩, 1) := by simp
    have h2 : ν.untopValueGroup ⟨a, haν'⟩ = ν.pairDiff (⟨a, haν'⟩, 1) := by simp
    rw [← μ.coe_toValueGroup_untopValueGroup ⟨a, ha'⟩,
      ← ν.coe_toValueGroup_untopValueGroup ⟨a, haν'⟩, h1, h2, WithTop.map_coe, WithTop.coe_inj]
    exact h.valueGroupOrderIso_pairDiff ⟨a, ha'⟩ 1

/-- `h.valueGroupOrderIso` sends `μ.untopValueGroup a` to the corresponding finite value of `ν`. -/
@[simp]
theorem IsEquiv.valueGroupOrderIso_untopValueGroup (h : μ.IsEquiv ν)
    (a : ↥μ.supp.primeCompl) :
    h.valueGroupOrderIso (μ.untopValueGroup a) =
      ν.untopValueGroup
        ⟨a.1, mt (ν.mem_supp_iff _).mpr (h.ne_top.mp (mt (μ.mem_supp_iff _).mp a.2))⟩ := by
  rw [← WithTop.coe_inj, coe_toValueGroup_untopValueGroup, ← WithTop.map_coe,
    coe_toValueGroup_untopValueGroup, h.map_valueGroupOrderIso_toValueGroup]

/-- Value-group equivalence `μ.IsValueGroupEquiv ν` holds iff `∀ a b, μ a ≤ μ b ↔ ν a ≤ ν b`. -/
@[grind =]
theorem isValueGroupEquiv_iff_forall_le_iff :
    μ.IsValueGroupEquiv ν ↔ ∀ a b : A, μ a ≤ μ b ↔ ν a ≤ ν b := by
  refine ⟨fun ⟨φ, hφ⟩ a b ↦ ?_, fun h ↦ ?_⟩
  · rw [← μ.toValueGroup_le_toValueGroup_iff, ← ν.toValueGroup_le_toValueGroup_iff, ← hφ a, ← hφ b]
    cases μ.toValueGroup a <;> cases μ.toValueGroup b <;> simp
  · let heq : μ.IsEquiv ν := isEquiv_iff_forall_le_iff.mpr h
    exact ⟨heq.valueGroupOrderIso, heq.map_valueGroupOrderIso_toValueGroup⟩

/-- `μ.IsValueGroupEquiv ν` coincides with Mathlib's preorder equivalence `μ.IsEquiv ν`. -/
theorem isValueGroupEquiv_iff_isEquiv : μ.IsValueGroupEquiv ν ↔ μ.IsEquiv ν :=
  isValueGroupEquiv_iff_forall_le_iff.trans isEquiv_iff_forall_le_iff.symm
end IsoOfEquiv

/-- Two additive homomorphisms out of `μ.valueGroup` agreeing on `μ.toValueGroup` are equal. -/
theorem addMonoidHom_ext_of_map_toValueGroup {H : Type*} [AddCommGroup H]
    (μ : AddValuation A (WithTop Λ)) {φ ψ : μ.valueGroup →+ H}
    (h : ∀ a : A, WithTop.map φ (μ.toValueGroup a) = WithTop.map ψ (μ.toValueGroup a)) :
    φ = ψ := by
  ext x; obtain ⟨p, rfl⟩ := μ.pairDiff_surjective x
  have huntop (a : ↥μ.supp.primeCompl) : φ (μ.untopValueGroup a) = ψ (μ.untopValueGroup a) := by
    have h1 := h a.1
    rwa [← μ.coe_toValueGroup_untopValueGroup a, WithTop.map_coe, WithTop.map_coe,
      WithTop.coe_inj] at h1
  rw [pairDiff_apply, _root_.map_sub, _root_.map_sub, huntop p.1, huntop p.2]

/-- Any ordered group isomorphism intertwining `μ.toValueGroup` and `ν.toValueGroup` equals
`h.valueGroupOrderIso`. -/
theorem IsEquiv.valueGroupOrderIso_eq_of_map_toValueGroup {μ : AddValuation A (WithTop Λ₁)}
    {ν : AddValuation A (WithTop Λ₂)} (h : μ.IsEquiv ν) {φ : μ.valueGroup ≃+o ν.valueGroup}
    (hφ : ∀ a : A, WithTop.map φ (μ.toValueGroup a) = ν.toValueGroup a) :
    φ = h.valueGroupOrderIso :=
  DFunLike.ext φ h.valueGroupOrderIso fun x ↦ DFunLike.congr_fun
    (μ.addMonoidHom_ext_of_map_toValueGroup (φ := φ.toAddMonoidHom)
      (ψ := h.valueGroupOrderIso.toAddMonoidHom)
      fun a ↦ (hφ a).trans (h.map_valueGroupOrderIso_toValueGroup a).symm) x

/-- The inverse of `h.valueGroupOrderIso` is `h.symm.valueGroupOrderIso`. -/
@[simp]
theorem IsEquiv.valueGroupOrderIso_symm {μ : AddValuation A (WithTop Λ₁)}
    {ν : AddValuation A (WithTop Λ₂)} (h : μ.IsEquiv ν) :
    h.valueGroupOrderIso.symm = h.symm.valueGroupOrderIso :=
  h.symm.valueGroupOrderIso_eq_of_map_toValueGroup fun a ↦ by
    rw [← h.map_valueGroupOrderIso_toValueGroup a, WithTop.map_map]
    cases μ.toValueGroup a <;> simp

/-- `IsEquiv.refl.valueGroupOrderIso` is the identity isomorphism on `μ.valueGroup`. -/
@[simp]
theorem IsEquiv.valueGroupOrderIso_refl (μ : AddValuation A (WithTop Λ)) :
    (IsEquiv.refl : μ.IsEquiv μ).valueGroupOrderIso = OrderAddMonoidIso.refl μ.valueGroup :=
  ((IsEquiv.refl : μ.IsEquiv μ).valueGroupOrderIso_eq_of_map_toValueGroup fun a ↦ by
    cases μ.toValueGroup a <;> rfl).symm

/-- `valueGroupOrderIso` is functorial with respect to transitivity of `IsEquiv`. -/
theorem IsEquiv.valueGroupOrderIso_trans {μ : AddValuation A (WithTop Λ₁)}
    {ν : AddValuation A (WithTop Λ₂)} {ω : AddValuation A (WithTop Λ₃)}
    (h₁ : μ.IsEquiv ν) (h₂ : ν.IsEquiv ω) :
    (h₁.trans h₂).valueGroupOrderIso = h₁.valueGroupOrderIso.trans h₂.valueGroupOrderIso :=
  ((h₁.trans h₂).valueGroupOrderIso_eq_of_map_toValueGroup fun a ↦ by
    rw [OrderAddMonoidIso.coe_trans, ← WithTop.map_map, h₁.map_valueGroupOrderIso_toValueGroup,
      h₂.map_valueGroupOrderIso_toValueGroup]).symm

/-- If `μ.IsEquiv ν`, there exists a unique `φ : μ.valueGroup ≃+o ν.valueGroup` intertwining
`μ.toValueGroup` and `ν.toValueGroup`. -/
theorem existsUnique_valueGroupOrderIso_of_isEquiv {μ : AddValuation A (WithTop Λ₁)}
    {ν : AddValuation A (WithTop Λ₂)} (h : μ.IsEquiv ν) :
    ∃! φ : μ.valueGroup ≃+o ν.valueGroup,
      ∀ a : A, WithTop.map φ (μ.toValueGroup a) = ν.toValueGroup a :=
  ⟨h.valueGroupOrderIso, h.map_valueGroupOrderIso_toValueGroup,
    fun _ hψ ↦ h.valueGroupOrderIso_eq_of_map_toValueGroup hψ⟩

private theorem isEquiv_map_withTopMap_of_injective {φ : Λ₁ →+o Λ₂} (hφ : Function.Injective φ)
    (μ : AddValuation A (WithTop Λ₁)) : (μ.map φ.withTopMap φ.withTopMap_top).IsEquiv μ := by
  refine isEquiv_iff_forall_le_iff.mpr fun a b ↦ ?_
  have hstrict : StrictMono φ := (OrderHomClass.mono φ).strictMono_of_injective hφ
  simp only [map_apply, OrderAddMonoidHom.withTopMap_apply]
  cases μ a <;> cases μ b <;> simp [hstrict.le_iff_le]

/-- Pushforward of `μ.toValueGroup` along `φ : μ.valueGroup →+o Λ₂` is equivalent to `μ` iff
`φ.toAddMonoidHom.ker = ⊥`. -/
theorem isEquiv_map_toValueGroup_iff_ker_eq_bot (μ : AddValuation A (WithTop Λ₁))
    (φ : μ.valueGroup →+o Λ₂) :
    (μ.toValueGroup.map φ.withTopMap φ.withTopMap_top).IsEquiv μ ↔ φ.toAddMonoidHom.ker = ⊥ := by
  refine ⟨fun heq ↦ (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_, fun hker ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := μ.pairDiff_surjective x
    rw [pairDiff_apply] at hx
    have hx' : φ (μ.untopValueGroup p.1) = φ (μ.untopValueGroup p.2) :=
      sub_eq_zero.mp ((_root_.map_sub φ _ _).symm.trans (AddMonoidHom.mem_ker.mp hx))
    have hmap : (μ.toValueGroup.map φ.withTopMap φ.withTopMap_top) p.1.1 =
        (μ.toValueGroup.map φ.withTopMap φ.withTopMap_top) p.2.1 := by
      simp only [map_apply, OrderAddMonoidHom.withTopMap_apply,
        ← μ.coe_toValueGroup_untopValueGroup, WithTop.map_coe, hx']
    rw [pairDiff_apply, sub_eq_zero]; ext
    rw [← WithTop.coe_inj, coe_untopValueGroup, coe_untopValueGroup, heq.val_eq.mp hmap]
  · exact (isEquiv_map_withTopMap_of_injective
      ((AddMonoidHom.ker_eq_bot_iff φ.toAddMonoidHom).mp hker) μ.toValueGroup).trans
      (isEquiv_iff_forall_le_iff.mpr fun a b ↦ μ.toValueGroup_le_toValueGroup_iff a b)

section ComapValueGroupHom
variable (f : A →+* B) (μ : AddValuation B (WithTop Λ))

/-- Canonical injective `(μ.comap f).valueGroup →+o μ.valueGroup` induced by `f : A →+* B`. -/
def comapValueGroupHom : (μ.comap f).valueGroup →+o μ.valueGroup where
  toAddMonoidHom := AddSubgroup.inclusion (valueGroup_comap_le f μ)
  monotone' _ _ h := h

/-- The underlying additive homomorphism of `comapValueGroupHom f μ` is subgroup inclusion. -/
theorem comapValueGroupHom_def :
    (comapValueGroupHom f μ).toAddMonoidHom = AddSubgroup.inclusion (valueGroup_comap_le f μ) :=
  (rfl)

/-- Coercing `comapValueGroupHom f μ x` to `Λ` returns `x`. -/
@[simp, grind =]
theorem coe_comapValueGroupHom (x : (μ.comap f).valueGroup) :
    ((comapValueGroupHom f μ x : μ.valueGroup) : Λ) = x := (rfl)

/-- `comapValueGroupHom f μ` is injective. -/
theorem comapValueGroupHom_injective : Function.Injective (comapValueGroupHom f μ) :=
  Set.inclusion_injective (valueGroup_comap_le f μ)

/-- `comapValueGroupHom f μ` intertwines `(μ.comap f).toValueGroup` with `μ.toValueGroup ∘ f`. -/
@[simp]
theorem map_comapValueGroupHom_toValueGroup (a : A) :
    WithTop.map (comapValueGroupHom f μ) ((μ.comap f).toValueGroup a) = μ.toValueGroup (f a) := by
  have hval : ∀ x y : WithTop μ.valueGroup,
      WithTop.map (Subtype.val : μ.valueGroup → Λ) x = WithTop.map Subtype.val y ↔ x = y := by
    intro x y; cases x <;> cases y <;> simp
  rw [← hval, μ.map_subtype_toValueGroup (f a), WithTop.map_map]
  exact (μ.comap f).map_subtype_toValueGroup a

/-- The range of `comapValueGroupHom f μ` consists of elements lying in `(μ.comap f).valueGroup`. -/
theorem range_comapValueGroupHom :
    Set.range (comapValueGroupHom f μ) =
      {x : μ.valueGroup | (x : Λ) ∈ (μ.comap f).valueGroup} := by
  ext ⟨x, hx⟩; simp only [Set.mem_range, Subtype.ext_iff, coe_comapValueGroupHom]
  exact ⟨fun ⟨⟨y, hy⟩, hxy⟩ ↦ hxy ▸ hy, fun hx' ↦ ⟨⟨x, hx'⟩, rfl⟩⟩
end ComapValueGroupHom

/-- `(μ.comap f).IsEquiv v` iff there exists an injective `ι : v.valueGroup →+o μ.valueGroup`
intertwining `v.toValueGroup` and `μ.toValueGroup ∘ f`. -/
theorem isEquiv_comap_iff_exists_valueGroupHom (f : A →+* B) (v : AddValuation A (WithTop Λ₀))
    (μ : AddValuation B (WithTop Λ)) :
    (μ.comap f).IsEquiv v ↔ ∃ ι : v.valueGroup →+o μ.valueGroup, Function.Injective ι ∧
      ∀ a : A, WithTop.map ι (v.toValueGroup a) = μ.toValueGroup (f a) := by
  refine ⟨fun h ↦ ?_, fun ⟨ι, hι, hcomm⟩ ↦ ?_⟩
  · let φ := h.symm.valueGroupOrderIso
    refine ⟨(comapValueGroupHom f μ).comp (φ : v.valueGroup →+o (μ.comap f).valueGroup),
      (comapValueGroupHom_injective f μ).comp φ.injective, fun a ↦ ?_⟩
    have hcomp : ⇑((comapValueGroupHom f μ).comp (φ : v.valueGroup →+o (μ.comap f).valueGroup)) =
        comapValueGroupHom f μ ∘ φ := rfl
    rw [hcomp, ← WithTop.map_map, h.symm.map_valueGroupOrderIso_toValueGroup a,
      map_comapValueGroupHom_toValueGroup]
  · have hstrict : StrictMono ι := (OrderHomClass.mono ι).strictMono_of_injective hι
    have hle_map (x y : WithTop v.valueGroup) : WithTop.map ι x ≤ WithTop.map ι y ↔ x ≤ y := by
      cases x <;> cases y <;> simp [hstrict.le_iff_le]
    refine (isEquiv_iff_forall_le_iff.mpr fun a b ↦ ?_).symm
    change v a ≤ v b ↔ μ (f a) ≤ μ (f b)
    rw [← v.toValueGroup_le_toValueGroup_iff, ← μ.toValueGroup_le_toValueGroup_iff,
      ← hcomm a, ← hcomm b, hle_map]

/-- Two ordered homomorphisms `v.valueGroup →+o μ.valueGroup` both intertwining `v.toValueGroup`
and `μ.toValueGroup ∘ f` are equal. -/
theorem orderAddMonoidHom_unique_of_map_toValueGroup (f : A →+* B) (v : AddValuation A (WithTop Λ₀))
    (μ : AddValuation B (WithTop Λ)) {ι₁ ι₂ : v.valueGroup →+o μ.valueGroup}
    (h₁ : ∀ a : A, WithTop.map ι₁ (v.toValueGroup a) = μ.toValueGroup (f a))
    (h₂ : ∀ a : A, WithTop.map ι₂ (v.toValueGroup a) = μ.toValueGroup (f a)) : ι₁ = ι₂ :=
  DFunLike.ext ι₁ ι₂ fun x ↦ DFunLike.congr_fun
    (v.addMonoidHom_ext_of_map_toValueGroup fun a ↦ (h₁ a).trans (h₂ a).symm) x
end Equivalence

section ValuationSubring
variable {F Λ : Type*} [Field F] [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  (w : AddValuation F (WithTop Λ))

/-- If `w : AddValuation F (WithTop Λ)` takes a finite value `γ : Λ` at `x : F`, then `x ≠ 0`. -/
theorem ne_zero_of_eq_coe {x : F} {γ : Λ} (hx : w x = (γ : WithTop Λ)) : x ≠ 0 :=
  w.ne_top_iff.mp (hx ▸ WithTop.coe_ne_top)

/-- If `w x = (γ : WithTop Λ)` over a field `F`, then `w x⁻¹ = -γ`. -/
theorem map_inv_eq_neg_of_eq_coe {x : F} {γ : Λ} (hx : w x = (γ : WithTop Λ)) :
    w x⁻¹ = ((-γ : Λ) : WithTop Λ) := by rw [w.map_inv, hx]; rfl

/-- An element `x` of `w.valuationSubring` lies in the maximal ideal iff `0 < w x.1`. -/
@[grind =]
theorem mem_maximalIdeal_iff (x : w.valuationSubring) :
    x ∈ IsLocalRing.maximalIdeal w.valuationSubring ↔ 0 < w x.1 :=
  w.mem_maximalIdeal_valuationSubring_iff

/-- An element `x` of `w.valuationSubring` lies outside the maximal ideal iff `w x.1 = 0`. -/
theorem notMem_maximalIdeal_iff (x : w.valuationSubring) :
    x ∉ IsLocalRing.maximalIdeal w.valuationSubring ↔ w x.1 = 0 :=
  IsLocalRing.notMem_maximalIdeal.trans w.isUnit_valuationSubring_iff

/-- Under `IsLocalRing.residue w.valuationSubring`, `x` maps to `0` iff `0 < w x.1`. -/
theorem residue_eq_zero_iff (x : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring x = 0 ↔ 0 < w x.1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff]

/-- Under `IsLocalRing.residue w.valuationSubring`, `x` is nonzero iff `w x.1 = 0`. -/
theorem residue_ne_zero_iff (x : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring x ≠ 0 ↔ w x.1 = 0 := by
  rw [Ne, residue_eq_zero_iff, not_lt]
  exact ⟨fun hle ↦ le_antisymm hle (w.mem_valuationSubring_iff.mp x.2), fun h0 ↦ h0.le⟩
end ValuationSubring

end AddValuation
