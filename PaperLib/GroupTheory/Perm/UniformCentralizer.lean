module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Centralizer Decompositions and Cycle Actions in Finite Symmetric Groups

Subgroup and centralizer structure of finite symmetric groups `Equiv.Perm α`
(`([Fintype α] [DecidableEq α])`) built on `Mathlib.GroupTheory.Perm.Centralizer`
(`Equiv.Perm.OnCycleFactors` and `Equiv.Perm.Basis`):

1. **Support subgroups and $\mathrm{Cent}_0(\sigma)$**: `supportSubgroup`,
   `ofSubtypeSupportMulEquiv`, `restrictSupport`, `isConj_coe_supportSubgroup_iff`,
   `nontrivialCentralizer`, and `nontrivialCentralizerMulEquiv`.
2. **Isotypic decomposition and direct product**: `cyclesOfLength`, `isotypicPart`,
   `prod_isotypicPart`, `centralizerFixedSupportHom`, `centralizerFixedPermHom`,
   `centralizerIsotypicHom`, `centralizerDirectProdMulEquiv`, and `isConj_centralizer_iff`.
3. **Uniform $d$-cycle decompositions and quotient $S_k$**: `IsUniformCycleDecomp`,
   `exists_isUniformCycleDecomp_isotypicPart`, `cyclePermHom`, `basis`, `cyclePermSection`,
   `cycleSubgroup`, `cycleProdHom` (via `OnCycleFactors.kerParam`), `ker_cyclePermHom`,
   `quotientCycleSubgroupMulEquiv`, `isConj_pair_cycleType_cyclePermHom_eq`, and `Fin 8` witnesses.
-/

public section

namespace Equiv.Perm

section GeneralPerm

variable {α : Type*}

private theorem noncommProd_perm_apply_of_forall_eq {ι : Type*} (s : Finset ι) (g : ι → Perm α)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute g)) {x : α}
    (hfix : ∀ j ∈ s, g j x = x) : s.noncommProd g comm x = x :=
  Finset.noncommProd_induction s g comm (fun τ ↦ τ x = x)
    (fun _ _ h₁ h₂ ↦ by rw [mul_apply, h₂, h₁]) rfl hfix

private theorem noncommProd_perm_apply_of_mem {ι : Type*} (s : Finset ι) (g : ι → Perm α)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute g)) {i : ι} (hi : i ∈ s) {x : α}
    (hfix : ∀ j ∈ s, j ≠ i → g j x = x) : s.noncommProd g comm x = g i x := by
  classical
  rw [← Finset.mul_noncommProd_erase s hi g comm, mul_apply]
  exact congrArg (g i) (noncommProd_perm_apply_of_forall_eq (s.erase i) g _ fun j hj ↦
    hfix j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)

private lemma apply_mem_iff_of_mapsTo {s : Finset α} {π : Perm α} (hs : ∀ x ∈ s, π x ∈ s)
    (x : α) : π x ∈ s ↔ x ∈ s := by
  classical
  have himg : s.image π = s := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hs) (Finset.card_image_of_injective s π.injective).ge
  refine ⟨fun hx ↦ ?_, hs x⟩
  rw [← himg, Finset.mem_image] at hx; obtain ⟨y, hy, hyx⟩ := hx; exact π.injective hyx ▸ hy

/-- Homomorphism restricting `π ∈ Subgroup.centralizer {σ}` to `{x : α // σ x = x}`. -/
def centralizerFixedPermHom (σ : Perm α) :
    Subgroup.centralizer {σ} →* Perm {x : α // σ x = x} where
  toFun π := (π : Perm α).subtypePerm fun _ ↦
    apply_mem_fixedPoints_iff_mem_of_mem_centralizer π.2
  map_one' := by ext ⟨x, hx⟩; rfl
  map_mul' _ _ := by ext ⟨x, hx⟩; rfl

@[simp] theorem coe_centralizerFixedPermHom_apply (σ : Perm α) (π : Subgroup.centralizer {σ})
    (x : {x : α // σ x = x}) : (centralizerFixedPermHom σ π x : α) = (π : Perm α) x := by rfl

end GeneralPerm

section RestrictSupport

variable {α : Type*} [DecidableEq α]

/-- Restriction of a permutation `π` to a `π`-invariant finset `s`, extended by `1` outside `s`. -/
def restrictSupport (s : Finset α) (π : Perm α) (hs : ∀ x ∈ s, π x ∈ s) : Perm α :=
  ofSubtype (π.subtypePerm (apply_mem_iff_of_mapsTo hs))

theorem restrictSupport_apply {s : Finset α} {π : Perm α} (hs : ∀ x ∈ s, π x ∈ s) (x : α) :
    restrictSupport s π hs x = if x ∈ s then π x else x := by
  unfold restrictSupport; split_ifs with hx
  · exact ofSubtype_subtypePerm_of_mem (apply_mem_iff_of_mapsTo hs) hx
  · exact ofSubtype_apply_of_not_mem (p := (· ∈ s)) _ hx

theorem restrictSupport_eq_ofSubtype {s : Finset α} {π : Perm α} (hs : ∀ x ∈ s, π x ∈ s)
    (h : ∀ x, π x ∈ s ↔ x ∈ s) : restrictSupport s π hs = ofSubtype (π.subtypePerm h) := by
  ext x; rw [restrictSupport_apply]; split_ifs with hx
  · exact (ofSubtype_subtypePerm_of_mem h hx).symm
  · exact (ofSubtype_apply_of_not_mem (p := (· ∈ s)) _ hx).symm

@[simp, grind =] theorem restrictSupport_apply_of_mem {s : Finset α} {π : Perm α}
    (hs : ∀ x ∈ s, π x ∈ s) {x : α} (hx : x ∈ s) : restrictSupport s π hs x = π x :=
  ofSubtype_subtypePerm_of_mem (apply_mem_iff_of_mapsTo hs) hx

@[simp, grind =] theorem restrictSupport_apply_of_notMem {s : Finset α} {π : Perm α}
    (hs : ∀ x ∈ s, π x ∈ s) {x : α} (hx : x ∉ s) : restrictSupport s π hs x = x :=
  ofSubtype_apply_of_not_mem (p := (· ∈ s)) _ hx

@[simp] theorem restrictSupport_one (s : Finset α) :
    restrictSupport s (1 : Perm α) (by simp) = 1 := Equiv.ext fun x ↦ by
  by_cases hx : x ∈ s <;> simp [hx]

/-- `restrictSupport` preserves multiplication of permutations stabilizing `s`. -/
theorem restrictSupport_mul (s : Finset α) {π₁ π₂ : Perm α}
    (h₁ : ∀ x ∈ s, π₁ x ∈ s) (h₂ : ∀ x ∈ s, π₂ x ∈ s) :
    restrictSupport s (π₁ * π₂) (fun x hx ↦ by rw [mul_apply]; exact h₁ _ (h₂ x hx)) =
      restrictSupport s π₁ h₁ * restrictSupport s π₂ h₂ := Equiv.ext fun x ↦ by
  by_cases hx : x ∈ s
  · rw [restrictSupport_apply_of_mem _ hx, mul_apply, mul_apply,
      restrictSupport_apply_of_mem _ hx, restrictSupport_apply_of_mem _ (h₂ x hx)]
  · rw [restrictSupport_apply_of_notMem _ hx, mul_apply,
      restrictSupport_apply_of_notMem _ hx, restrictSupport_apply_of_notMem _ hx]

/-- Restrictions to disjoint finsets are disjoint permutations. -/
theorem disjoint_restrictSupport {s₁ s₂ : Finset α} (hd : _root_.Disjoint s₁ s₂)
    {π₁ π₂ : Perm α} (h₁ : ∀ x ∈ s₁, π₁ x ∈ s₁) (h₂ : ∀ x ∈ s₂, π₂ x ∈ s₂) :
    (restrictSupport s₁ π₁ h₁).Disjoint (restrictSupport s₂ π₂ h₂) := fun x ↦ by
  by_cases hx : x ∈ s₁
  · exact Or.inr (restrictSupport_apply_of_notMem h₂ (Finset.disjoint_left.mp hd hx))
  · exact Or.inl (restrictSupport_apply_of_notMem h₁ hx)

/-- Restrictions to disjoint finsets commute. -/
theorem commute_restrictSupport {s₁ s₂ : Finset α} (hd : _root_.Disjoint s₁ s₂)
    {π₁ π₂ : Perm α} (h₁ : ∀ x ∈ s₁, π₁ x ∈ s₁) (h₂ : ∀ x ∈ s₂, π₂ x ∈ s₂) :
    Commute (restrictSupport s₁ π₁ h₁) (restrictSupport s₂ π₂ h₂) :=
  (disjoint_restrictSupport hd h₁ h₂).commute

/-- Pairwise commutativity of `restrictSupport (s j) π` across a pairwise disjoint family `s`. -/
theorem pairwise_commute_restrictSupport {ι : Type*} {t : Finset ι} {s : ι → Finset α}
    (hd : (t : Set ι).PairwiseDisjoint s) (π : Perm α) (hs : ∀ i, ∀ x ∈ s i, π x ∈ s i) :
    (t : Set ι).Pairwise (Function.onFun Commute fun j ↦ restrictSupport (s j) π (hs j)) :=
  fun _ hj₁ _ hj₂ hne ↦ commute_restrictSupport (hd hj₁ hj₂ hne) (hs _) (hs _)

/-- Outside a pairwise disjoint union of `π`-invariant blocks, the product of block restrictions
fixes `x`. -/
theorem noncommProd_restrictSupport_apply_of_notMem {ι : Type*} (t : Finset ι)
    (s : ι → Finset α) (hd : (t : Set ι).PairwiseDisjoint s) (π : Perm α)
    (hs : ∀ i, ∀ x ∈ s i, π x ∈ s i) {x : α} (hx : x ∉ t.biUnion s) :
    t.noncommProd (fun j ↦ restrictSupport (s j) π (hs j))
      (pairwise_commute_restrictSupport hd π hs) x = x :=
  noncommProd_perm_apply_of_forall_eq t _ _ fun j hj ↦
    restrictSupport_apply_of_notMem (hs j) fun hxj ↦ hx (Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩)

/-- On a block `s i` (`i ∈ t`) of a pairwise disjoint family of `π`-invariant finsets, the product
of block restrictions agrees with `π`. -/
theorem noncommProd_restrictSupport_apply_of_mem {ι : Type*} (t : Finset ι)
    (s : ι → Finset α) (hd : (t : Set ι).PairwiseDisjoint s) (π : Perm α)
    (hs : ∀ i, ∀ x ∈ s i, π x ∈ s i) {i : ι} (hi : i ∈ t) {x : α} (hx : x ∈ s i) :
    t.noncommProd (fun j ↦ restrictSupport (s j) π (hs j))
      (pairwise_commute_restrictSupport hd π hs) x = π x :=
  (noncommProd_perm_apply_of_mem t _ _ hi fun j hj hji ↦
    restrictSupport_apply_of_notMem (hs j) fun hxj ↦
      Finset.disjoint_left.mp (hd hj hi hji) hxj hx).trans (restrictSupport_apply_of_mem (hs i) hx)

end RestrictSupport

section SupportSubgroup

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The subgroup of permutations of `α` whose support is contained in `s`. -/
def supportSubgroup (s : Finset α) : Subgroup (Perm α) where
  carrier := {π | π.support ⊆ s}
  mul_mem' {π₁ π₂} h₁ h₂ := (support_mul_le π₁ π₂).trans (Finset.union_subset h₁ h₂)
  one_mem' := by simp
  inv_mem' {π} h := by simpa [Set.mem_ofPred_eq, support_inv] using h

theorem supportSubgroup_def (s : Finset α) :
    (supportSubgroup s : Set (Perm α)) = {π | π.support ⊆ s} := by rfl

@[simp, grind =] theorem mem_supportSubgroup_iff {s : Finset α} {π : Perm α} :
    π ∈ supportSubgroup s ↔ π.support ⊆ s := by rfl

private theorem mem_supportSubgroup_iff_forall_notMem {s : Finset α} {π : Perm α} :
    π ∈ supportSubgroup s ↔ ∀ x ∉ s, π x = x := by
  rw [mem_supportSubgroup_iff, Finset.subset_iff]
  exact ⟨fun h x hx ↦ notMem_support.mp fun hxs ↦ hx (h hxs),
    fun h x hx ↦ by_contra fun hxs ↦ mem_support.mp hx (h x hxs)⟩

@[simp] theorem supportSubgroup_univ : supportSubgroup (Finset.univ : Finset α) = ⊤ := by
  ext π; simp [Finset.subset_univ]

/-- Canonical isomorphism between `Perm s` and `supportSubgroup s`. -/
def ofSubtypeSupportMulEquiv (s : Finset α) : Perm s ≃* supportSubgroup s where
  toFun π := ⟨ofSubtype π, mem_supportSubgroup_iff.mpr fun x hx ↦
    ((mem_support_ofSubtype x π).mp hx).1⟩
  invFun π := (π : Perm α).subtypePerm (isInvariant_of_support_le (mem_supportSubgroup_iff.mp π.2))
  left_inv π := by ext ⟨x, hx⟩; simp
  right_inv π := Subtype.ext <| ofSubtype_subtypePerm _ fun _ hx ↦
    mem_supportSubgroup_iff.mp π.2 (mem_support.mpr hx)
  map_mul' π₁ π₂ := Subtype.ext (map_mul ofSubtype π₁ π₂)

@[simp] theorem coe_ofSubtypeSupportMulEquiv_apply (s : Finset α) (π : Perm s) :
    (ofSubtypeSupportMulEquiv s π : Perm α) = ofSubtype π := by rfl

@[simp] theorem ofSubtypeSupportMulEquiv_symm_apply (s : Finset α) (π : supportSubgroup s) :
    (ofSubtypeSupportMulEquiv s).symm π = (π : Perm α).subtypePerm
      (isInvariant_of_support_le (mem_supportSubgroup_iff.mp π.2)) := by rfl

/-- Permutations in support subgroups of disjoint finsets have disjoint supports. -/
theorem disjoint_of_mem_supportSubgroup {s₁ s₂ : Finset α} (hs : _root_.Disjoint s₁ s₂)
    {π₁ π₂ : Perm α} (h₁ : π₁ ∈ supportSubgroup s₁) (h₂ : π₂ ∈ supportSubgroup s₂) :
    π₁.Disjoint π₂ :=
  disjoint_iff_disjoint_support.mpr
    (hs.mono (mem_supportSubgroup_iff.mp h₁) (mem_supportSubgroup_iff.mp h₂))

/-- Permutations in support subgroups of disjoint finsets commute. -/
theorem commute_of_mem_supportSubgroup {s₁ s₂ : Finset α} (hs : _root_.Disjoint s₁ s₂)
    {π₁ π₂ : Perm α} (h₁ : π₁ ∈ supportSubgroup s₁) (h₂ : π₂ ∈ supportSubgroup s₂) :
    Commute π₁ π₂ := (disjoint_of_mem_supportSubgroup hs h₁ h₂).commute

/-- `restrictSupport s π hs` belongs to `supportSubgroup s`. -/
theorem restrictSupport_mem_supportSubgroup (s : Finset α) (π : Perm α)
    (hs : ∀ x ∈ s, π x ∈ s) : restrictSupport s π hs ∈ supportSubgroup s :=
  mem_supportSubgroup_iff_forall_notMem.mpr fun _ hx ↦ restrictSupport_apply_of_notMem hs hx

@[simp] theorem support_restrictSupport (s : Finset α) (π : Perm α) (hs : ∀ x ∈ s, π x ∈ s) :
    (restrictSupport s π hs).support = π.support ∩ s := by
  ext x; by_cases hx : x ∈ s <;> simp [hx]

/-- If `π.support` is covered by pairwise disjoint `π`-invariant finsets `s i` (`i ∈ t`), then `π`
equals the product of its restrictions to `s i`. -/
theorem noncommProd_restrictSupport_eq_self {ι : Type*} (t : Finset ι)
    (s : ι → Finset α) (hd : (t : Set ι).PairwiseDisjoint s) (π : Perm α)
    (hs : ∀ i, ∀ x ∈ s i, π x ∈ s i) (hsupp : π.support ⊆ t.biUnion s) :
    t.noncommProd (fun j ↦ restrictSupport (s j) π (hs j))
      (pairwise_commute_restrictSupport hd π hs) = π := by
  ext x; by_cases hx : x ∈ t.biUnion s
  · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact noncommProd_restrictSupport_apply_of_mem t s hd π hs hi hxi
  · rw [noncommProd_restrictSupport_apply_of_notMem t s hd π hs hx,
      notMem_support.mp fun hxp ↦ hx (hsupp hxp)]

/-- For a partition of `Finset.univ` into pairwise disjoint `π`-invariant finsets `s i` (`i ∈ t`),
`π` equals the product of its restrictions `restrictSupport (s i) π (hs i)`. -/
theorem noncommProd_restrictSupport_of_biUnion_eq_univ {ι : Type*} (t : Finset ι)
    (s : ι → Finset α) (hd : (t : Set ι).PairwiseDisjoint s)
    (huniv : t.biUnion s = Finset.univ) (π : Perm α) (hs : ∀ i, ∀ x ∈ s i, π x ∈ s i) :
    t.noncommProd (fun j ↦ restrictSupport (s j) π (hs j))
      (pairwise_commute_restrictSupport hd π hs) = π :=
  noncommProd_restrictSupport_eq_self t s hd π hs (huniv ▸ Finset.subset_univ _)

/-- Two elements of `supportSubgroup s` are conjugate in `Perm α` if and only if they are conjugate
inside `supportSubgroup s`. -/
@[grind =] theorem isConj_coe_supportSubgroup_iff {s : Finset α}
    {π₁ π₂ : supportSubgroup s} : IsConj (π₁ : Perm α) (π₂ : Perm α) ↔ IsConj π₁ π₂ := by
  have hm : IsConj (ofSubtype ((ofSubtypeSupportMulEquiv s).symm π₁))
      (ofSubtype ((ofSubtypeSupportMulEquiv s).symm π₂)) ↔ IsConj (π₁ : Perm α) (π₂ : Perm α) := by
    rw [← coe_ofSubtypeSupportMulEquiv_apply, ← coe_ofSubtypeSupportMulEquiv_apply,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rw [← hm, isConj_iff_cycleType_eq, cycleType_ofSubtype, cycleType_ofSubtype,
    ← isConj_iff_cycleType_eq]
  refine ⟨fun h ↦ ?_, (ofSubtypeSupportMulEquiv s).symm.toMonoidHom.map_isConj⟩
  have h' := (ofSubtypeSupportMulEquiv s).toMonoidHom.map_isConj h
  rwa [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h'

/-! ### Non-trivial centralizer $\mathrm{Cent}_0(\sigma)$ -/

/-- The non-trivial centralizer $\mathrm{Cent}_0(\sigma)$ of `σ : Perm α`, consisting of
permutations commuting with `σ` and supported inside `σ.support`. -/
def nontrivialCentralizer (σ : Perm α) : Subgroup (Perm α) :=
  Subgroup.centralizer {σ} ⊓ supportSubgroup σ.support

theorem nontrivialCentralizer_def (σ : Perm α) :
    σ.nontrivialCentralizer = Subgroup.centralizer {σ} ⊓ supportSubgroup σ.support := by rfl

@[simp, grind =] theorem mem_nontrivialCentralizer_iff {σ π : Perm α} :
    π ∈ σ.nontrivialCentralizer ↔ π * σ = σ * π ∧ π.support ⊆ σ.support := by
  rw [nontrivialCentralizer_def, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    commute_iff_eq, mem_supportSubgroup_iff]

/-- Every element of `σ.nontrivialCentralizer` commutes with `σ`. -/
theorem commute_of_mem_nontrivialCentralizer {σ π : Perm α}
    (hπ : π ∈ σ.nontrivialCentralizer) : Commute π σ := (mem_nontrivialCentralizer_iff.mp hπ).1

/-- Multiplication identity `π * σ = σ * π` for `π ∈ σ.nontrivialCentralizer`. -/
theorem mul_self_of_mem_nontrivialCentralizer {σ π : Perm α}
    (hπ : π ∈ σ.nontrivialCentralizer) : π * σ = σ * π := (mem_nontrivialCentralizer_iff.mp hπ).1

/-- Every element of `σ.nontrivialCentralizer` has support contained in `σ.support`. -/
theorem support_subset_of_mem_nontrivialCentralizer {σ π : Perm α}
    (hπ : π ∈ σ.nontrivialCentralizer) : π.support ⊆ σ.support :=
  (mem_nontrivialCentralizer_iff.mp hπ).2

/-- Any element of `σ.nontrivialCentralizer` fixes every fixed point of `σ`. -/
theorem apply_eq_self_of_mem_nontrivialCentralizer {σ π : Perm α}
    (hπ : π ∈ σ.nontrivialCentralizer) {x : α} (hx : x ∉ σ.support) : π x = x :=
  notMem_support.mp fun hpx ↦ hx (support_subset_of_mem_nontrivialCentralizer hπ hpx)

/-- When `σ.support = Finset.univ`, `σ.nontrivialCentralizer` equals `Subgroup.centralizer {σ}`. -/
theorem nontrivialCentralizer_eq_centralizer_of_support_eq_univ {σ : Perm α}
    (h : σ.support = Finset.univ) : σ.nontrivialCentralizer = Subgroup.centralizer {σ} := by
  rw [nontrivialCentralizer_def, h, supportSubgroup_univ, inf_top_eq]

/-- Canonical isomorphism between `σ.nontrivialCentralizer` and the centralizer of `σ|_{σ.support}`
in `Perm σ.support`. -/
def nontrivialCentralizerMulEquiv (σ : Perm α) :
    σ.nontrivialCentralizer ≃*
      Subgroup.centralizer {(σ.subtypePerm (fun x ↦ by simp) : Perm σ.support)} where
  toFun π :=
    ⟨(π : Perm α).subtypePerm (isInvariant_of_support_le (mem_nontrivialCentralizer_iff.mp π.2).2),
      Subgroup.mem_centralizer_singleton_iff.mpr <| by
        ext ⟨x, hx⟩; exact congr(($((mem_nontrivialCentralizer_iff.mp π.2).1)) x)⟩
  invFun π :=
    ⟨ofSubtype (π : Perm σ.support), mem_nontrivialCentralizer_iff.mpr ⟨Equiv.ext fun x ↦ by
        by_cases hx : x ∈ σ.support
        · have hval := congrArg Subtype.val
            (DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp π.2) ⟨x, hx⟩)
          rw [mul_apply, mul_apply, ofSubtype_apply_of_mem _ hx]
          exact (ofSubtype_apply_of_mem _ (by simpa using hx)).trans hval
        · simp [mul_apply, notMem_support.mp hx,
            ofSubtype_apply_of_not_mem (p := (· ∈ σ.support)) _ hx],
      fun x hx ↦ ((mem_support_ofSubtype x (π : Perm σ.support)).mp hx).1⟩⟩
  left_inv π := Subtype.ext <|
    ofSubtype_subtypePerm (isInvariant_of_support_le (mem_nontrivialCentralizer_iff.mp π.2).2)
      fun _ hx ↦ (mem_nontrivialCentralizer_iff.mp π.2).2 (mem_support.mpr hx)
  right_inv π := Subtype.ext (by ext ⟨x, hx⟩; simp)
  map_mul' _ _ := Subtype.ext (by ext ⟨x, hx⟩; rfl)

@[simp] theorem coe_nontrivialCentralizerMulEquiv_apply (σ : Perm α) (π : σ.nontrivialCentralizer) :
    (nontrivialCentralizerMulEquiv σ π : Perm σ.support) = (π : Perm α).subtypePerm
      (isInvariant_of_support_le (mem_nontrivialCentralizer_iff.mp π.2).2) := by rfl

@[simp] theorem coe_nontrivialCentralizerMulEquiv_symm_apply (σ : Perm α)
    (π : Subgroup.centralizer {(σ.subtypePerm (fun x ↦ by simp) : Perm σ.support)}) :
    ((nontrivialCentralizerMulEquiv σ).symm π : Perm α) = ofSubtype (π : Perm σ.support) := by rfl

end SupportSubgroup

/-! ### Isotypic cycle-length decomposition and direct product of the centralizer -/

section IsotypicCentralizer

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finset of disjoint cycle factors of `σ` whose support has cardinality `d`. -/
noncomputable def cyclesOfLength (σ : Perm α) (d : ℕ) : Finset (Perm α) :=
  {c ∈ σ.cycleFactorsFinset | c.support.card = d}

theorem cyclesOfLength_def (σ : Perm α) (d : ℕ) :
    σ.cyclesOfLength d = {c ∈ σ.cycleFactorsFinset | c.support.card = d} := by rfl

@[simp, grind =] theorem mem_cyclesOfLength_iff {σ : Perm α} {d : ℕ} {c : Perm α} :
    c ∈ σ.cyclesOfLength d ↔ c ∈ σ.cycleFactorsFinset ∧ c.support.card = d := by
  rw [cyclesOfLength_def, Finset.mem_filter]

/-- `σ.cyclesOfLength d` is nonempty if and only if `d ∈ σ.cycleType.toFinset`. -/
theorem cyclesOfLength_nonempty_iff {σ : Perm α} {d : ℕ} :
    (σ.cyclesOfLength d).Nonempty ↔ d ∈ σ.cycleType.toFinset := by
  rw [Multiset.mem_toFinset, cycleType_def, Multiset.mem_map]
  exact ⟨fun ⟨c, hc⟩ ↦ let ⟨h₁, h₂⟩ := mem_cyclesOfLength_iff.mp hc; ⟨c, h₁, h₂⟩,
    fun ⟨c, hc, hcd⟩ ↦ ⟨c, mem_cyclesOfLength_iff.mpr ⟨hc, hcd⟩⟩⟩

/-- The length-`d` isotypic part of `σ`, defined as the product of all `d`-cycles of `σ`. -/
noncomputable def isotypicPart (σ : Perm α) (d : ℕ) : Perm α :=
  (σ.cyclesOfLength d).noncommProd id
    (σ.cycleFactorsFinset_mem_commute.mono fun _ hc ↦ (mem_cyclesOfLength_iff.mp hc).1)

theorem isotypicPart_def (σ : Perm α) (d : ℕ) :
    σ.isotypicPart d = (σ.cyclesOfLength d).noncommProd id
      (σ.cycleFactorsFinset_mem_commute.mono fun _ hc ↦ (mem_cyclesOfLength_iff.mp hc).1) := by rfl

@[simp] theorem cycleFactorsFinset_isotypicPart (σ : Perm α) (d : ℕ) :
    (σ.isotypicPart d).cycleFactorsFinset = σ.cyclesOfLength d := by
  rw [isotypicPart_def, cycleFactorsFinset_eq_finset]
  exact ⟨fun c hc ↦ (mem_cycleFactorsFinset_iff.mp (mem_cyclesOfLength_iff.mp hc).1).1,
    σ.cycleFactorsFinset_pairwise_disjoint.mono fun _ hc ↦ (mem_cyclesOfLength_iff.mp hc).1, rfl⟩

@[grind =] theorem mem_support_isotypicPart_iff {σ : Perm α} {d : ℕ} {x : α} :
    x ∈ (σ.isotypicPart d).support ↔ x ∈ σ.support ∧ (σ.cycleOf x).support.card = d := by
  rw [mem_support_iff_mem_support_of_mem_cycleFactorsFinset, cycleFactorsFinset_isotypicPart]
  exact ⟨fun ⟨c, hc, hx⟩ ↦ let ⟨hc₁, hd⟩ := mem_cyclesOfLength_iff.mp hc
      ⟨mem_cycleFactorsFinset_support_le hc₁ hx, (cycle_is_cycleOf hx hc₁).symm ▸ hd⟩,
    fun ⟨hx, hd⟩ ↦ ⟨σ.cycleOf x, mem_cyclesOfLength_iff.mpr
      ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr hx, hd⟩,
      mem_support_cycleOf_iff.mpr ⟨SameCycle.refl σ x, hx⟩⟩⟩

/-- Distinct cycle-length isotypic parts of `σ` have disjoint supports. -/
theorem disjoint_isotypicPart {σ : Perm α} {d₁ d₂ : ℕ} (h : d₁ ≠ d₂) :
    (σ.isotypicPart d₁).Disjoint (σ.isotypicPart d₂) := by
  rw [disjoint_iff_disjoint_support, Finset.disjoint_left]; intro x hx₁ hx₂
  exact h ((mem_support_isotypicPart_iff.mp hx₁).2.symm.trans
    (mem_support_isotypicPart_iff.mp hx₂).2)

/-- Pairwise commutativity of `σ.isotypicPart` on any finset of cycle lengths. -/
theorem pairwise_commute_isotypicPart (σ : Perm α) (s : Finset ℕ) :
    (s : Set ℕ).Pairwise (Function.onFun Commute σ.isotypicPart) :=
  fun _ _ _ _ h ↦ (σ.disjoint_isotypicPart h).commute

/-- `σ.isotypicPart d` agrees with `σ` at every point whose `σ`-cycle has length `d`. -/
theorem apply_isotypicPart_of_card_cycleOf_eq {σ : Perm α} {d : ℕ} {x : α}
    (hx : (σ.cycleOf x).support.card = d) : σ.isotypicPart d x = σ x := by
  by_cases hxs : x ∈ σ.support
  · have hc : σ.cycleOf x ∈ (σ.isotypicPart d).cycleFactorsFinset := by
      rw [cycleFactorsFinset_isotypicPart, mem_cyclesOfLength_iff]
      exact ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr hxs, hx⟩
    rw [← (mem_cycleFactorsFinset_iff.mp hc).2 x
      (mem_support_cycleOf_iff.mpr ⟨SameCycle.refl σ x, hxs⟩), cycleOf_apply_self]
  · rw [notMem_support.mp (by rw [mem_support_isotypicPart_iff]; exact fun h ↦ hxs h.1),
      notMem_support.mp hxs]

/-- `σ.isotypicPart d` fixes every point whose `σ`-cycle does not have length `d`. -/
theorem apply_isotypicPart_of_card_cycleOf_ne {σ : Perm α} {d : ℕ} {x : α}
    (hx : (σ.cycleOf x).support.card ≠ d) : σ.isotypicPart d x = x :=
  notMem_support.mp (by rw [mem_support_isotypicPart_iff]; exact fun h ↦ hx h.2)

/-- `σ` is the commuting product of its non-trivial isotypic parts over `σ.cycleType.toFinset`. -/
theorem prod_isotypicPart (σ : Perm α) :
    σ.cycleType.toFinset.noncommProd σ.isotypicPart
      (σ.pairwise_commute_isotypicPart σ.cycleType.toFinset) = σ := by
  ext x; by_cases hxs : x ∈ σ.support
  · have hd : (σ.cycleOf x).support.card ∈ σ.cycleType.toFinset := Multiset.mem_toFinset.mpr
      (cycleType_def σ ▸ Multiset.mem_map.mpr
        ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr hxs, rfl⟩)
    exact (noncommProd_perm_apply_of_mem _ _ _ hd fun _ _ hne ↦
      apply_isotypicPart_of_card_cycleOf_ne hne.symm).trans
        (apply_isotypicPart_of_card_cycleOf_eq rfl)
  · exact (noncommProd_perm_apply_of_forall_eq _ _ _ fun _ _ ↦ notMem_support.mp
      (by rw [mem_support_isotypicPart_iff]; exact fun h ↦ hxs h.1)).trans
        (notMem_support.mp hxs).symm

private lemma cycleOf_apply_of_mem_centralizer {σ π : Perm α}
    (hπ : π ∈ Subgroup.centralizer {σ}) (x : α) : σ.cycleOf (π x) = π * σ.cycleOf x * π⁻¹ := by
  have hconj : π * σ * π⁻¹ = σ :=
    mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_singleton_iff.mp hπ)
  by_cases hxs : x ∈ σ.support
  · have hc := (mem_cycleFactorsFinset_conj σ π (σ.cycleOf x)).mpr
      (cycleOf_mem_cycleFactorsFinset_iff.mpr hxs)
    rw [hconj] at hc
    exact (cycle_is_cycleOf (by
      rw [support_conj, Finset.mem_map_equiv]
      simpa using mem_support_cycleOf_iff.mpr ⟨SameCycle.refl σ x, hxs⟩) hc).symm
  · have hpx : π x ∉ σ.support := by
      rwa [mem_support_iff_of_commute (Subgroup.mem_centralizer_singleton_iff.mp hπ)]
    rw [(cycleOf_eq_one_iff σ).mpr (notMem_support.mp hxs),
      (cycleOf_eq_one_iff σ).mpr (notMem_support.mp hpx), mul_one, mul_inv_cancel]

private lemma card_support_cycleOf_apply_of_mem_centralizer {σ π : Perm α}
    (hπ : π ∈ Subgroup.centralizer {σ}) (x : α) :
    (σ.cycleOf (π x)).support.card = (σ.cycleOf x).support.card := by
  rw [cycleOf_apply_of_mem_centralizer hπ x, card_support_conj]

private lemma mem_support_iff_of_mem_centralizer {σ π : Perm α}
    (hπ : π ∈ Subgroup.centralizer {σ}) (x : α) : x ∈ σ.support ↔ π x ∈ σ.support :=
  (mem_support_iff_of_commute (Subgroup.mem_centralizer_singleton_iff.mp hπ) x).symm

private lemma mapsTo_compl_support_of_mem_centralizer {σ π : Perm α}
    (hπ : π ∈ Subgroup.centralizer {σ}) : ∀ x ∈ σ.supportᶜ, π x ∈ σ.supportᶜ := fun x hx ↦
  Finset.mem_compl.mpr fun hpx ↦
    Finset.mem_compl.mp hx ((mem_support_iff_of_mem_centralizer hπ x).mpr hpx)

/-- Any `π` centralizing `σ` stabilizes `(σ.isotypicPart d).support`. -/
theorem mem_support_isotypicPart_iff_of_mem_centralizer {σ π : Perm α}
    (hπ : π ∈ Subgroup.centralizer {σ}) (d : ℕ) (x : α) :
    π x ∈ (σ.isotypicPart d).support ↔ x ∈ (σ.isotypicPart d).support := by
  rw [mem_support_isotypicPart_iff, mem_support_isotypicPart_iff,
    ← mem_support_iff_of_mem_centralizer hπ, card_support_cycleOf_apply_of_mem_centralizer hπ]

/-- Any `π` centralizing `σ` commutes with every isotypic part `σ.isotypicPart d`. -/
theorem commute_isotypicPart_of_mem_centralizer {σ π : Perm α}
    (hπ : π ∈ Subgroup.centralizer {σ}) (d : ℕ) : Commute π (σ.isotypicPart d) := by
  have hcomm := Subgroup.mem_centralizer_singleton_iff.mp hπ
  ext x; by_cases hx : (σ.cycleOf x).support.card = d
  · rw [mul_apply, mul_apply, apply_isotypicPart_of_card_cycleOf_eq hx,
      apply_isotypicPart_of_card_cycleOf_eq
        (by rwa [card_support_cycleOf_apply_of_mem_centralizer hπ])]; exact congr(($hcomm) x)
  · rw [mul_apply, mul_apply, apply_isotypicPart_of_card_cycleOf_ne hx,
      apply_isotypicPart_of_card_cycleOf_ne
        (by rwa [card_support_cycleOf_apply_of_mem_centralizer hπ])]

/-- Homomorphism restricting `π ∈ Subgroup.centralizer {σ}` to `supportSubgroup σ.supportᶜ`. -/
def centralizerFixedSupportHom (σ : Perm α) :
    Subgroup.centralizer {σ} →* supportSubgroup σ.supportᶜ where
  toFun π := ⟨restrictSupport σ.supportᶜ (π : Perm α) (mapsTo_compl_support_of_mem_centralizer π.2),
    restrictSupport_mem_supportSubgroup _ _ _⟩
  map_one' := Subtype.ext (restrictSupport_one _)
  map_mul' π₁ π₂ := Subtype.ext <| restrictSupport_mul _
    (mapsTo_compl_support_of_mem_centralizer π₁.2) (mapsTo_compl_support_of_mem_centralizer π₂.2)

@[simp] theorem coe_centralizerFixedSupportHom_apply_of_notMem {σ : Perm α}
    (π : Subgroup.centralizer {σ}) {x : α} (hx : x ∉ σ.support) :
    (centralizerFixedSupportHom σ π : Perm α) x = (π : Perm α) x :=
  restrictSupport_apply_of_mem (mapsTo_compl_support_of_mem_centralizer π.2)
    (Finset.mem_compl.mpr hx)

@[simp] theorem coe_centralizerFixedSupportHom_apply_of_mem {σ : Perm α}
    (π : Subgroup.centralizer {σ}) {x : α} (hx : x ∈ σ.support) :
    (centralizerFixedSupportHom σ π : Perm α) x = x :=
  restrictSupport_apply_of_notMem (mapsTo_compl_support_of_mem_centralizer π.2)
    (Finset.notMem_compl.mpr hx)

private lemma mapsTo_isotypic_support_of_mem_centralizer {σ π : Perm α}
    (hπ : π ∈ Subgroup.centralizer {σ}) (d : ℕ) :
    ∀ x ∈ (σ.isotypicPart d).support, π x ∈ (σ.isotypicPart d).support :=
  fun x hx ↦ (mem_support_isotypicPart_iff_of_mem_centralizer hπ d x).mpr hx

/-- Homomorphism restricting `π ∈ Subgroup.centralizer {σ}` to
`(σ.isotypicPart d).nontrivialCentralizer`. -/
noncomputable def centralizerIsotypicHom (σ : Perm α) (d : ℕ) :
    Subgroup.centralizer {σ} →* (σ.isotypicPart d).nontrivialCentralizer where
  toFun π :=
    ⟨restrictSupport (σ.isotypicPart d).support (π : Perm α)
      (mapsTo_isotypic_support_of_mem_centralizer π.2 d),
      mem_nontrivialCentralizer_iff.mpr ⟨Equiv.ext fun x ↦ by
        by_cases hx : x ∈ (σ.isotypicPart d).support
        · rw [mul_apply, restrictSupport_apply_of_mem _ (apply_mem_support.mpr hx),
            mul_apply, restrictSupport_apply_of_mem _ hx]
          exact congr(($(commute_isotypicPart_of_mem_centralizer π.2 d)) x)
        · have hσx : σ.isotypicPart d x = x := notMem_support.mp hx
          rw [mul_apply, hσx, restrictSupport_apply_of_notMem _ hx,
            mul_apply, restrictSupport_apply_of_notMem _ hx, hσx],
        mem_supportSubgroup_iff.mp (restrictSupport_mem_supportSubgroup _ _ _)⟩⟩
  map_one' := Subtype.ext (restrictSupport_one _)
  map_mul' π₁ π₂ := Subtype.ext <| restrictSupport_mul _
    (mapsTo_isotypic_support_of_mem_centralizer π₁.2 d)
    (mapsTo_isotypic_support_of_mem_centralizer π₂.2 d)

@[simp] theorem coe_centralizerIsotypicHom_apply_of_mem {σ : Perm α} {d : ℕ}
    (π : Subgroup.centralizer {σ}) {x : α} (hx : x ∈ (σ.isotypicPart d).support) :
    (centralizerIsotypicHom σ d π : Perm α) x = (π : Perm α) x :=
  restrictSupport_apply_of_mem (mapsTo_isotypic_support_of_mem_centralizer π.2 d) hx

@[simp] theorem coe_centralizerIsotypicHom_apply_of_notMem {σ : Perm α} {d : ℕ}
    (π : Subgroup.centralizer {σ}) {x : α} (hx : x ∉ (σ.isotypicPart d).support) :
    (centralizerIsotypicHom σ d π : Perm α) x = x :=
  restrictSupport_apply_of_notMem (mapsTo_isotypic_support_of_mem_centralizer π.2 d) hx

/-- Isotypic centralizer components of distinct cycle lengths commute in `Perm α`. -/
theorem commute_centralizerIsotypicHom {σ : Perm α} {d₁ d₂ : ℕ} (h : d₁ ≠ d₂)
    (π₁ π₂ : Subgroup.centralizer {σ}) :
    Commute (centralizerIsotypicHom σ d₁ π₁ : Perm α)
      (centralizerIsotypicHom σ d₂ π₂ : Perm α) :=
  ((disjoint_isotypicPart h).mono
    (support_subset_of_mem_nontrivialCentralizer (centralizerIsotypicHom σ d₁ π₁).2)
    (support_subset_of_mem_nontrivialCentralizer (centralizerIsotypicHom σ d₂ π₂).2)).commute

/-- Pairwise commutativity of `(centralizerIsotypicHom σ d π : Perm α)` on a finset `s`. -/
theorem pairwise_commute_centralizerIsotypicHom (σ : Perm α) (π : Subgroup.centralizer {σ})
    (s : Finset ℕ) :
    (s : Set ℕ).Pairwise
      (Function.onFun Commute fun d ↦ (centralizerIsotypicHom σ d π : Perm α)) :=
  fun _ _ _ _ h ↦ commute_centralizerIsotypicHom h π π

/-- Internal product identity in `Perm α` for `π ∈ Subgroup.centralizer {σ}`. -/
theorem centralizer_eq_fixed_mul_noncommProd_isotypic (σ : Perm α)
    (π : Subgroup.centralizer {σ}) :
    (π : Perm α) = (centralizerFixedSupportHom σ π : Perm α) *
      σ.cycleType.toFinset.noncommProd (fun d ↦ (centralizerIsotypicHom σ d π : Perm α))
        (pairwise_commute_centralizerIsotypicHom σ π σ.cycleType.toFinset) := by
  ext x; rw [mul_apply]; by_cases hxs : x ∈ σ.support
  · set d := (σ.cycleOf x).support.card
    have hd : d ∈ σ.cycleType.toFinset := Multiset.mem_toFinset.mpr (cycleType_def σ ▸
      Multiset.mem_map.mpr ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr hxs, rfl⟩)
    rw [noncommProd_perm_apply_of_mem _ _ _ hd fun d' _ hne ↦
        coe_centralizerIsotypicHom_apply_of_notMem π
          (by rw [mem_support_isotypicPart_iff]; exact fun ⟨_, heq⟩ ↦ hne heq.symm),
      coe_centralizerIsotypicHom_apply_of_mem π (mem_support_isotypicPart_iff.mpr ⟨hxs, rfl⟩),
      coe_centralizerFixedSupportHom_apply_of_mem π
        ((mem_support_iff_of_mem_centralizer π.2 x).mp hxs)]
  · rw [noncommProd_perm_apply_of_forall_eq _ _ _ fun d _ ↦
        coe_centralizerIsotypicHom_apply_of_notMem π
          (by rw [mem_support_isotypicPart_iff]; exact fun h ↦ hxs h.1),
      coe_centralizerFixedSupportHom_apply_of_notMem π hxs]

private theorem mem_centralizer_of_mem_nontrivialCentralizer_isotypicPart {σ : Perm α} {d : ℕ}
    {π : Perm α} (hπ : π ∈ (σ.isotypicPart d).nontrivialCentralizer) :
    π ∈ Subgroup.centralizer {σ} := by
  rw [Subgroup.mem_centralizer_singleton_iff, ← σ.prod_isotypicPart]
  refine Finset.noncommProd_commute _ _ _ π fun d' _ ↦ ?_
  rcases eq_or_ne d d' with rfl | hne
  · exact commute_of_mem_nontrivialCentralizer hπ
  · exact ((disjoint_isotypicPart hne).mono
      (support_subset_of_mem_nontrivialCentralizer hπ) le_rfl).commute

private theorem pairwise_commute_isotypicElem {σ : Perm α}
    (v : (d : σ.cycleType.toFinset) → (σ.isotypicPart d.1).nontrivialCentralizer) :
    ((Finset.univ : Finset σ.cycleType.toFinset) : Set σ.cycleType.toFinset).Pairwise
      (Function.onFun Commute fun d ↦ (v d : Perm α)) :=
  fun _ _ _ _ h ↦ ((disjoint_isotypicPart (Subtype.coe_ne_coe.mpr h)).mono
    (support_subset_of_mem_nontrivialCentralizer (v _).2)
    (support_subset_of_mem_nontrivialCentralizer (v _).2)).commute

private noncomputable def centralizerDirectProdInv (σ : Perm α) (u : Perm {x : α // σ x = x})
    (v : (d : σ.cycleType.toFinset) → (σ.isotypicPart d.1).nontrivialCentralizer) :
    Subgroup.centralizer {σ} :=
  ⟨ofSubtype u * Finset.univ.noncommProd (fun d : σ.cycleType.toFinset ↦ (v d : Perm α))
      (pairwise_commute_isotypicElem v),
    mul_mem (Subgroup.mem_centralizer_singleton_iff.mpr
        (disjoint_ofSubtype_of_memFixedPoints_self u).commute)
      (Subgroup.noncommProd_mem _ _ fun d _ ↦
        mem_centralizer_of_mem_nontrivialCentralizer_isotypicPart (v d).2)⟩

private theorem coe_centralizerDirectProdInv_apply_of_mem {σ : Perm α}
    (u : Perm {x : α // σ x = x})
    (v : (d : σ.cycleType.toFinset) → (σ.isotypicPart d.1).nontrivialCentralizer)
    (d : σ.cycleType.toFinset) {x : α} (hx : x ∈ (σ.isotypicPart d.1).support) :
    (centralizerDirectProdInv σ u v : Perm α) x = (v d : Perm α) x := by
  change (ofSubtype u * Finset.univ.noncommProd _ (pairwise_commute_isotypicElem v)) x = _
  rw [mul_apply, noncommProd_perm_apply_of_mem _ _ _ (Finset.mem_univ d) fun d' _ hne ↦
    apply_eq_self_of_mem_nontrivialCentralizer (v d').2 fun hx' ↦ Finset.disjoint_left.mp
      (disjoint_isotypicPart (Subtype.coe_ne_coe.mpr hne)).disjoint_support hx' hx]
  have hvx : (v d : Perm α) x ∈ (σ.isotypicPart d.1).support :=
    (isInvariant_of_support_le (support_subset_of_mem_nontrivialCentralizer (v d).2) x).mpr hx
  exact ofSubtype_apply_of_not_mem (p := fun y ↦ σ y = y) u
    (mem_support.mp (mem_support_isotypicPart_iff.mp hvx).1)

private theorem coe_centralizerDirectProdInv_apply_of_fixed {σ : Perm α}
    (u : Perm {x : α // σ x = x})
    (v : (d : σ.cycleType.toFinset) → (σ.isotypicPart d.1).nontrivialCentralizer)
    {x : α} (hx : σ x = x) :
    (centralizerDirectProdInv σ u v : Perm α) x = (u ⟨x, hx⟩ : α) := by
  change (ofSubtype u * Finset.univ.noncommProd _ (pairwise_commute_isotypicElem v)) x = _
  rw [mul_apply, noncommProd_perm_apply_of_forall_eq _ _ _ fun d' _ ↦
    apply_eq_self_of_mem_nontrivialCentralizer (v d').2
      (by rw [mem_support_isotypicPart_iff]; exact fun h ↦ notMem_support.mpr hx h.1),
    ofSubtype_apply_of_mem (p := fun y ↦ σ y = y) u hx]

/-- External direct product decomposition of `Subgroup.centralizer {σ}` into permutations of the
fixed points `{x : α // σ x = x}` and the non-trivial centralizers of `σ.isotypicPart d` across
`d ∈ σ.cycleType.toFinset`. -/
noncomputable def centralizerDirectProdMulEquiv (σ : Perm α) :
    Subgroup.centralizer {σ} ≃*
      Perm {x : α // σ x = x} ×
        ((d : σ.cycleType.toFinset) → (σ.isotypicPart d.1).nontrivialCentralizer) where
  toFun π := (centralizerFixedPermHom σ π, fun d ↦ centralizerIsotypicHom σ d.1 π)
  invFun uv := centralizerDirectProdInv σ uv.1 uv.2
  left_inv π := Subtype.ext <| Equiv.ext fun x ↦ by
    by_cases hxs : x ∈ σ.support
    · set d : σ.cycleType.toFinset := ⟨(σ.cycleOf x).support.card, by
        rw [Multiset.mem_toFinset, cycleType_def, Multiset.mem_map]
        exact ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr hxs, rfl⟩⟩
      have hxd : x ∈ (σ.isotypicPart d.1).support := mem_support_isotypicPart_iff.mpr ⟨hxs, rfl⟩
      rw [coe_centralizerDirectProdInv_apply_of_mem _ _ d hxd,
        coe_centralizerIsotypicHom_apply_of_mem π hxd]
    · rw [coe_centralizerDirectProdInv_apply_of_fixed _ _ (notMem_support.mp hxs),
        coe_centralizerFixedPermHom_apply]
  right_inv := fun ⟨u, v⟩ ↦ Prod.ext
    (by ext ⟨x, hx⟩; rw [coe_centralizerFixedPermHom_apply,
      coe_centralizerDirectProdInv_apply_of_fixed u v hx])
    (funext fun d ↦ Subtype.ext <| Equiv.ext fun x ↦ by
      by_cases hx : x ∈ (σ.isotypicPart d.1).support
      · rw [coe_centralizerIsotypicHom_apply_of_mem _ hx,
          coe_centralizerDirectProdInv_apply_of_mem u v d hx]
      · rw [coe_centralizerIsotypicHom_apply_of_notMem _ hx,
          apply_eq_self_of_mem_nontrivialCentralizer (v d).2 hx])
  map_mul' _ _ := Prod.ext (map_mul _ _ _) (funext fun _ ↦ map_mul _ _ _)

@[simp] theorem centralizerDirectProdMulEquiv_apply_fst (σ : Perm α)
    (π : Subgroup.centralizer {σ}) :
    (centralizerDirectProdMulEquiv σ π).1 = centralizerFixedPermHom σ π := by rfl

@[simp] theorem centralizerDirectProdMulEquiv_apply_snd (σ : Perm α)
    (π : Subgroup.centralizer {σ}) (d : σ.cycleType.toFinset) :
    (centralizerDirectProdMulEquiv σ π).2 d = centralizerIsotypicHom σ d.1 π := by rfl

/-- Two elements of `Subgroup.centralizer {σ}` are conjugate inside `Subgroup.centralizer {σ}` if
and only if their restrictions to `{x : α // σ x = x}` have equal cycle types and their
`d`-isotypic components are conjugate in `(σ.isotypicPart d.1).nontrivialCentralizer` for every
`d : σ.cycleType.toFinset`. -/
theorem isConj_centralizer_iff (σ : Perm α) (π₁ π₂ : Subgroup.centralizer {σ}) :
    IsConj π₁ π₂ ↔
      (centralizerFixedPermHom σ π₁).cycleType = (centralizerFixedPermHom σ π₂).cycleType ∧
        ∀ d : σ.cycleType.toFinset,
          IsConj (centralizerIsotypicHom σ d.1 π₁) (centralizerIsotypicHom σ d.1 π₂) := by
  have heq : IsConj π₁ π₂ ↔
      IsConj (centralizerDirectProdMulEquiv σ π₁) (centralizerDirectProdMulEquiv σ π₂) :=
    ⟨(centralizerDirectProdMulEquiv σ).toMonoidHom.map_isConj, fun h ↦ by
      simpa using (centralizerDirectProdMulEquiv σ).symm.toMonoidHom.map_isConj h⟩
  rw [heq, isConj_iff]; refine ⟨fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨isConj_iff_cycleType_eq.mp
    (isConj_iff.mpr ⟨u, congrArg Prod.fst huv⟩),
    fun d ↦ isConj_iff.mpr ⟨v d, congrFun (congrArg Prod.snd huv) d⟩⟩, fun ⟨hfix, hiso⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr hfix)
  choose v hv using fun d ↦ isConj_iff.mp (hiso d); exact ⟨(u, v), Prod.ext hu (funext hv)⟩

end IsotypicCentralizer

/-! ### Uniform $d$-cycle decompositions, transitive action on cycles, and normal cycle subgroup -/

section UniformCycleDecomp

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem noncommProd_univ_fin_eq_prod_ofFn {M : Type*} [Monoid M] {k : ℕ} (f : Fin k → M)
    (comm : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise (Function.onFun Commute f)) :
    Finset.univ.noncommProd f comm = (List.ofFn f).prod := by
  have key := Finset.noncommProd_toFinset (List.finRange k) f
    (fun _ _ _ _ h ↦ comm (Finset.mem_univ _) (Finset.mem_univ _) h) (List.nodup_finRange k)
  rw [List.ofFn_eq_map, ← key]
  exact Finset.noncommProd_congr (List.toFinset_finRange k).symm (fun _ _ ↦ rfl) _

/-- `IsUniformCycleDecomp σ d τ` states that `σ : Perm α` factors as the product of `k` pairwise
disjoint `d`-cycles `τ : Fin k → Perm α` with `2 ≤ d`. -/
def IsUniformCycleDecomp (σ : Perm α) (d : ℕ) {k : ℕ} (τ : Fin k → Perm α) : Prop :=
  2 ≤ d ∧ (∀ i, (τ i).IsCycle) ∧ (∀ i, (τ i).support.card = d) ∧
    Pairwise (fun i j ↦ (τ i).Disjoint (τ j)) ∧ σ = (List.ofFn τ).prod

@[grind =] theorem isUniformCycleDecomp_iff {σ : Perm α} {d k : ℕ} {τ : Fin k → Perm α} :
    σ.IsUniformCycleDecomp d τ ↔
      2 ≤ d ∧ (∀ i, (τ i).IsCycle) ∧ (∀ i, (τ i).support.card = d) ∧
        Pairwise (fun i j ↦ (τ i).Disjoint (τ j)) ∧ σ = (List.ofFn τ).prod := by rfl

namespace IsUniformCycleDecomp

variable {σ : Perm α} {d k : ℕ} {τ : Fin k → Perm α}

theorem two_le (hτ : σ.IsUniformCycleDecomp d τ) : 2 ≤ d := (isUniformCycleDecomp_iff.mp hτ).1

theorem pos (hτ : σ.IsUniformCycleDecomp d τ) : 0 < d := Nat.zero_lt_two.trans_le hτ.two_le

theorem ne_zero (hτ : σ.IsUniformCycleDecomp d τ) : d ≠ 0 := hτ.pos.ne'

theorem isCycle (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) : (τ i).IsCycle :=
  (isUniformCycleDecomp_iff.mp hτ).2.1 i

theorem card_support (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) : (τ i).support.card = d :=
  (isUniformCycleDecomp_iff.mp hτ).2.2.1 i

theorem orderOf_cycle (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) : orderOf (τ i) = d := by
  rw [(hτ.isCycle i).orderOf, hτ.card_support i]

theorem pow_cycle_eq_one (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) : τ i ^ d = 1 := by
  rw [← hτ.orderOf_cycle i, pow_orderOf_eq_one]

theorem disjoint (hτ : σ.IsUniformCycleDecomp d τ) : Pairwise (fun i j ↦ (τ i).Disjoint (τ j)) :=
  (isUniformCycleDecomp_iff.mp hτ).2.2.2.1

theorem commute (hτ : σ.IsUniformCycleDecomp d τ) (i j : Fin k) : Commute (τ i) (τ j) := by
  rcases eq_or_ne i j with rfl | hij <;> [exact Commute.refl _; exact (hτ.disjoint hij).commute]

theorem prod_eq (hτ : σ.IsUniformCycleDecomp d τ) : σ = (List.ofFn τ).prod :=
  (isUniformCycleDecomp_iff.mp hτ).2.2.2.2

theorem noncommProd_eq (hτ : σ.IsUniformCycleDecomp d τ) :
    Finset.univ.noncommProd τ (fun _ _ _ _ h ↦ (hτ.disjoint h).commute) = σ :=
  (noncommProd_univ_fin_eq_prod_ofFn τ _).trans hτ.prod_eq.symm

/-- The cycle-indexing map `τ : Fin k → Perm α` is injective. -/
theorem injective (hτ : σ.IsUniformCycleDecomp d τ) : Function.Injective τ := fun i j hij ↦ by
  by_contra hne
  have hdisj := (hτ.disjoint hne).disjoint_support
  rw [hij, disjoint_self, Finset.bot_eq_empty] at hdisj
  exact (hτ.isCycle j).ne_one (support_eq_empty_iff.mp hdisj)

theorem pairwiseDisjoint_support (hτ : σ.IsUniformCycleDecomp d τ) :
    ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun i ↦ (τ i).support) :=
  fun _ _ _ _ hij ↦ (hτ.disjoint hij).disjoint_support

/-- `σ.support` is the disjoint union of `(τ i).support` over `i : Fin k`. -/
theorem support_eq_biUnion (hτ : σ.IsUniformCycleDecomp d τ) :
    σ.support = Finset.univ.biUnion (fun i ↦ (τ i).support) := by
  rw [← hτ.noncommProd_eq, support_noncommProd (fun _ _ _ _ h ↦ hτ.disjoint h)]

/-- `σ.support` has cardinality `k * d`. -/
theorem card_support_eq (hτ : σ.IsUniformCycleDecomp d τ) : σ.support.card = k * d := by
  rw [hτ.support_eq_biUnion, Finset.card_biUnion hτ.pairwiseDisjoint_support]
  simp [hτ.card_support]

/-- `σ.cycleFactorsFinset` is the image of `Finset.univ` under `τ`. -/
theorem cycleFactorsFinset_eq (hτ : σ.IsUniformCycleDecomp d τ) :
    σ.cycleFactorsFinset = Finset.univ.image τ := by
  rw [cycleFactorsFinset_eq_finset]
  refine ⟨fun c hc ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hc; hi ▸ hτ.isCycle i,
    fun c₁ hc₁ c₂ hc₂ hne ↦ ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc₁; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc₂
    exact hτ.disjoint (ne_of_apply_ne τ hne)
  · have htf : (List.ofFn τ).toFinset = Finset.univ.image τ := by ext c; simp [List.ofFn_eq_map]
    have key := Finset.noncommProd_toFinset (List.ofFn τ) id (fun _ hc₁ _ hc₂ hne ↦ by
      rw [htf] at hc₁ hc₂; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc₂
      exact (hτ.disjoint (ne_of_apply_ne τ hne)).commute)
      (by rw [List.ofFn_eq_map]; exact (List.nodup_finRange k).map hτ.injective)
    rw [List.map_id, ← hτ.prod_eq] at key
    exact (Finset.noncommProd_congr htf.symm (fun _ _ ↦ rfl) _).trans key

theorem cycle_mem_cycleFactorsFinset (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) :
    τ i ∈ σ.cycleFactorsFinset := by
  rw [hτ.cycleFactorsFinset_eq]; exact Finset.mem_image_of_mem τ (Finset.mem_univ i)

/-- The cycle type of `σ` is `Multiset.replicate k d`. -/
theorem cycleType_eq (hτ : σ.IsUniformCycleDecomp d τ) :
    σ.cycleType = Multiset.replicate k d := by
  rw [cycleType_def, hτ.cycleFactorsFinset_eq, Finset.image_val_of_injOn hτ.injective.injOn,
    Multiset.map_map]; simp [Function.comp_def, hτ.card_support]

/-- For any `x ∈ (τ i).support`, `σ.cycleOf x = τ i`. -/
theorem cycleOf_eq_of_mem_support (hτ : σ.IsUniformCycleDecomp d τ) {i : Fin k} {x : α}
    (hx : x ∈ (τ i).support) : σ.cycleOf x = τ i :=
  (cycle_is_cycleOf hx (hτ.cycle_mem_cycleFactorsFinset i)).symm

private theorem lcm_replicate_succ (m d : ℕ) : (Multiset.replicate (m + 1) d).lcm = d := by
  induction m with
  | zero => simp
  | succ _ ih => rw [Multiset.replicate_succ, Multiset.lcm_cons, ih]; simp

/-- When `0 < k`, `σ` has order `d`. -/
theorem orderOf_eq (hτ : σ.IsUniformCycleDecomp d τ) (hk : 0 < k) : orderOf σ = d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [← lcm_cycleType, hτ.cycleType_eq, lcm_replicate_succ]

end IsUniformCycleDecomp

/-- Every cycle length `d ∈ σ.cycleType.toFinset` yields a uniform $d$-cycle decomposition of
`σ.isotypicPart d` into `k > 0` disjoint `d`-cycles. -/
theorem exists_isUniformCycleDecomp_isotypicPart (σ : Perm α) {d : ℕ}
    (hd : d ∈ σ.cycleType.toFinset) :
    ∃ (k : ℕ) (τ : Fin k → Perm α), 0 < k ∧ (σ.isotypicPart d).IsUniformCycleDecomp d τ := by
  set k := (σ.cyclesOfLength d).card
  let e : Fin k ≃ σ.cyclesOfLength d := (σ.cyclesOfLength d).equivFin.symm
  let τ : Fin k → Perm α := fun i ↦ (e i).1
  have hτ0 : ((List.ofFn τ).prod).IsUniformCycleDecomp d τ := isUniformCycleDecomp_iff.mpr
    ⟨two_le_of_mem_cycleType (Multiset.mem_toFinset.mp hd),
      fun i ↦ (mem_cycleFactorsFinset_iff.mp (mem_cyclesOfLength_iff.mp (e i).2).1).1,
      fun i ↦ (mem_cyclesOfLength_iff.mp (e i).2).2, fun i j hij ↦
        σ.cycleFactorsFinset_pairwise_disjoint (mem_cyclesOfLength_iff.mp (e i).2).1
          (mem_cyclesOfLength_iff.mp (e j).2).1 fun heq ↦ hij (e.injective (Subtype.ext heq)), rfl⟩
  have hprod : σ.isotypicPart d = (List.ofFn τ).prod := cycleFactorsFinset_injective <| by
    rw [cycleFactorsFinset_isotypicPart, hτ0.cycleFactorsFinset_eq]; ext c; rw [Finset.mem_image]
    exact ⟨fun hc ↦ ⟨e.symm ⟨c, hc⟩, Finset.mem_univ _, by simp [τ]⟩, fun ⟨i, _, hi⟩ ↦ hi ▸ (e i).2⟩
  exact ⟨k, τ, Finset.Nonempty.card_pos (cyclesOfLength_nonempty_iff.mpr hd), hprod.symm ▸ hτ0⟩

/-! ### Conjugation action of `nontrivialCentralizer` on cycles and quotient isomorphism -/

section CycleAction

open scoped OnCycleFactors

/-- Every element of `σ.nontrivialCentralizer` belongs to `Subgroup.centralizer {σ}`. -/
theorem nontrivialCentralizer_le_centralizer (σ : Perm α) :
    σ.nontrivialCentralizer ≤ Subgroup.centralizer {σ} := fun _ h ↦
  Subgroup.mem_centralizer_singleton_iff.mpr (mul_self_of_mem_nontrivialCentralizer h)

/-- Conjugation by `π ∈ σ.nontrivialCentralizer` preserves `σ.cycleFactorsFinset`. -/
theorem conj_mem_cycleFactorsFinset_of_mem_nontrivialCentralizer {σ π c : Perm α}
    (hπ : π ∈ σ.nontrivialCentralizer) (hc : c ∈ σ.cycleFactorsFinset) :
    π * c * π⁻¹ ∈ σ.cycleFactorsFinset :=
  OnCycleFactors.Subgroup.Centralizer.conj_smul_mem_cycleFactorsFinset
    (nontrivialCentralizer_le_centralizer σ hπ) hc

/-- Canonical conjugation action of `σ.nontrivialCentralizer` on `σ.cycleFactorsFinset`,
obtained by restricting `OnCycleFactors.Subgroup.Centralizer.cycleFactorsFinset_mulAction`. -/
noncomputable instance instMulActionNontrivialCentralizerCycleFactorsFinset (σ : Perm α) :
    MulAction σ.nontrivialCentralizer σ.cycleFactorsFinset :=
  MulAction.compHom σ.cycleFactorsFinset
    (Subgroup.inclusion (nontrivialCentralizer_le_centralizer σ))

@[simp] theorem coe_smul_cycleFactorsFinset {σ : Perm α} (π : σ.nontrivialCentralizer)
    (c : σ.cycleFactorsFinset) :
    ((π • c : σ.cycleFactorsFinset) : Perm α) = (π : Perm α) * c.1 * (π : Perm α)⁻¹ := by
  change ((Subgroup.inclusion (nontrivialCentralizer_le_centralizer σ) π • c :
    σ.cycleFactorsFinset) : Perm α) = _
  exact OnCycleFactors.val_centralizer_smul σ _ c

namespace IsUniformCycleDecomp

variable {σ : Perm α} {d k : ℕ} {τ : Fin k → Perm α}

/-- Each constituent cycle `τ i` belongs to `σ.nontrivialCentralizer`. -/
theorem cycleMem (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) : τ i ∈ σ.nontrivialCentralizer :=
  mem_nontrivialCentralizer_iff.mpr
    ⟨self_mem_cycle_factors_commute (hτ.cycle_mem_cycleFactorsFinset i),
      mem_cycleFactorsFinset_support_le (hτ.cycle_mem_cycleFactorsFinset i)⟩

/-- Constituent cycle `τ i` bundled as an element of `σ.nontrivialCentralizer`. -/
def cycleElem (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) : σ.nontrivialCentralizer :=
  ⟨τ i, hτ.cycleMem i⟩

@[simp] theorem coe_cycleElem (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) :
    (hτ.cycleElem i : Perm α) = τ i := by rfl

/-- Bijection between `Fin k` and `σ.cycleFactorsFinset` induced by `τ`. -/
noncomputable def equivCycleFactorsFinset (hτ : σ.IsUniformCycleDecomp d τ) :
    Fin k ≃ σ.cycleFactorsFinset :=
  Equiv.ofBijective (fun i ↦ ⟨τ i, hτ.cycle_mem_cycleFactorsFinset i⟩)
    ⟨fun _ _ hij ↦ hτ.injective (congrArg Subtype.val hij), fun ⟨c, hc⟩ ↦ by
      rw [hτ.cycleFactorsFinset_eq, Finset.mem_image] at hc
      obtain ⟨i, -, rfl⟩ := hc; exact ⟨i, rfl⟩⟩

/-- Conjugating `τ i` by `π ∈ σ.nontrivialCentralizer` produces a unique cycle `τ j`. -/
theorem existsUnique_conj_cycle_eq (hτ : σ.IsUniformCycleDecomp d τ)
    (π : σ.nontrivialCentralizer) (i : Fin k) :
    ∃! j : Fin k, (π : Perm α) * τ i * (π : Perm α)⁻¹ = τ j := by
  have hmem := conj_mem_cycleFactorsFinset_of_mem_nontrivialCentralizer
    π.2 (hτ.cycle_mem_cycleFactorsFinset i)
  rw [hτ.cycleFactorsFinset_eq, Finset.mem_image] at hmem; obtain ⟨j, -, hj⟩ := hmem
  exact ⟨j, hj.symm, fun _ hj' ↦ hτ.injective (hj'.symm.trans hj.symm)⟩

/-- Permutation representation `σ.nontrivialCentralizer →* Perm (Fin k)` of the conjugation action
on the cycles `τ 0, ..., τ (k - 1)`, induced by `OnCycleFactors.toPermHom`. -/
noncomputable def cyclePermHom (hτ : σ.IsUniformCycleDecomp d τ) :
    σ.nontrivialCentralizer →* Perm (Fin k) :=
  hτ.equivCycleFactorsFinset.symm.permCongrHom.toMonoidHom.comp
    ((OnCycleFactors.toPermHom σ).comp
      (Subgroup.inclusion (nontrivialCentralizer_le_centralizer σ)))

/-- Transporting `hτ.cyclePermHom π` along `hτ.equivCycleFactorsFinset` agrees with
`OnCycleFactors.toPermHom σ` applied to `π`. -/
theorem equivCycleFactorsFinset_permCongrHom_cyclePermHom (hτ : σ.IsUniformCycleDecomp d τ)
    (π : σ.nontrivialCentralizer) :
    hτ.equivCycleFactorsFinset.permCongrHom (hτ.cyclePermHom π) =
      OnCycleFactors.toPermHom σ
        ⟨(π : Perm α), Subgroup.mem_centralizer_singleton_iff.mpr
          (mul_self_of_mem_nontrivialCentralizer π.2)⟩ :=
  Equiv.ext fun c ↦ by simp [cyclePermHom]; rfl

/-- Conjugating `τ i` by `π` yields `τ (hτ.cyclePermHom π i)`. -/
theorem conj_cycle_eq (hτ : σ.IsUniformCycleDecomp d τ) (π : σ.nontrivialCentralizer)
    (i : Fin k) : (π : Perm α) * τ i * (π : Perm α)⁻¹ = τ (hτ.cyclePermHom π i) := by
  have hcoe := OnCycleFactors.coe_toPermHom σ ⟨(π : Perm α),
    nontrivialCentralizer_le_centralizer σ π.2⟩ (hτ.equivCycleFactorsFinset i)
  rw [← hτ.equivCycleFactorsFinset_permCongrHom_cyclePermHom π] at hcoe
  change ((hτ.equivCycleFactorsFinset.permCongr (hτ.cyclePermHom π)
    (hτ.equivCycleFactorsFinset i) : σ.cycleFactorsFinset) : Perm α) = _ at hcoe
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hcoe; exact hcoe.symm

@[simp] theorem cyclePermHom_apply_eq_iff (hτ : σ.IsUniformCycleDecomp d τ)
    (π : σ.nontrivialCentralizer) (i j : Fin k) :
    hτ.cyclePermHom π i = j ↔ (π : Perm α) * τ i * (π : Perm α)⁻¹ = τ j := by
  rw [hτ.conj_cycle_eq π i, hτ.injective.eq_iff]

/-- Every `π : σ.nontrivialCentralizer` maps `(τ i).support` onto
`(τ (hτ.cyclePermHom π i)).support`. -/
theorem map_cycle_support (hτ : σ.IsUniformCycleDecomp d τ) (π : σ.nontrivialCentralizer)
    (i : Fin k) :
    (τ i).support.map (π : Perm α).toEmbedding = (τ (hτ.cyclePermHom π i)).support := by
  rw [← support_conj, hτ.conj_cycle_eq]

@[simp] theorem cyclePermHom_cycleElem (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) :
    hτ.cyclePermHom (hτ.cycleElem i) = 1 := Equiv.ext fun j ↦ by
  rw [one_apply, hτ.cyclePermHom_apply_eq_iff, coe_cycleElem, (hτ.commute i j).eq,
    mul_inv_cancel_right]

private theorem pow_mod_eq_pow {G : Type*} [Monoid G] {g : G} {m : ℕ} (hgm : g ^ m = 1)
    (a : ℕ) : g ^ (a % m) = g ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hgm, one_pow, one_mul]

private theorem pow_zmod_intCast_eq_zpow {G : Type*} [Group G] {g : G} {m : ℕ}
    (hm2 : 2 ≤ m) (hgm : g ^ m = 1) (n : ℤ) : g ^ (n : ZMod m).val = g ^ n := by
  have : NeZero m := ⟨by omega⟩; have : Fact (1 < m) := ⟨hm2⟩
  have hmul : ∀ x y : ZMod m, g ^ (x + y).val = g ^ x.val * g ^ y.val := fun x y ↦ by
    rw [ZMod.val_add, pow_mod_eq_pow hgm, pow_add]
  induction n using Int.induction_on with
  | zero => simp
  | succ r ih => rw [Int.cast_add, Int.cast_one, hmul, ZMod.val_one, ih, pow_one, zpow_add_one]
  | pred r ih =>
    have h0 : g ^ (1 : ZMod m).val * g ^ (-1 : ZMod m).val = 1 := by
      rw [← hmul, add_neg_cancel, ZMod.val_zero, pow_zero]
    have hneg : g ^ (-1 : ZMod m).val = g⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by simpa [ZMod.val_one] using h0)).symm
    rw [show (-(r : ℤ) - 1 : ℤ) = -(r : ℤ) + (-1 : ℤ) by omega, Int.cast_add, hmul, ih,
      (by simp : ((-1 : ℤ) : ZMod m) = -1), hneg, zpow_add, zpow_neg_one]

/-- Homomorphism `Multiplicative (ZMod d) →* σ.nontrivialCentralizer` sending `z` to
`(hτ.cycleElem i) ^ (Multiplicative.toAdd z).val`. -/
def singleCycleHom (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) :
    Multiplicative (ZMod d) →* σ.nontrivialCentralizer where
  toFun z := (hτ.cycleElem i) ^ (Multiplicative.toAdd z).val
  map_one' := by have : NeZero d := ⟨hτ.ne_zero⟩; simp
  map_mul' x y := by
    have : NeZero d := ⟨hτ.ne_zero⟩
    have hd1 : (hτ.cycleElem i) ^ d = 1 := Subtype.ext (by simp [hτ.pow_cycle_eq_one i])
    rw [toAdd_mul, ZMod.val_add, pow_mod_eq_pow hd1, pow_add]

@[simp] theorem coe_singleCycleHom_apply (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k)
    (z : Multiplicative (ZMod d)) :
    (hτ.singleCycleHom i z : Perm α) = τ i ^ (Multiplicative.toAdd z).val := by rfl

theorem singleCycleHom_ofAdd_intCast (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) (n : ℤ) :
    hτ.singleCycleHom i (Multiplicative.ofAdd (n : ZMod d)) = (hτ.cycleElem i) ^ n :=
  Subtype.ext <| by
    rw [coe_singleCycleHom_apply, Subgroup.coe_zpow, coe_cycleElem, toAdd_ofAdd]
    exact pow_zmod_intCast_eq_zpow hτ.two_le (hτ.pow_cycle_eq_one i) n

/-- `hτ.singleCycleHom i` is injective. -/
theorem singleCycleHom_injective (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) :
    Function.Injective (hτ.singleCycleHom i) := by
  have : NeZero d := ⟨hτ.ne_zero⟩
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro z hz
  have hdvd := orderOf_dvd_iff_pow_eq_one.mpr
    ((hτ.coe_singleCycleHom_apply i z).symm.trans (congrArg Subtype.val hz))
  rw [hτ.orderOf_cycle i] at hdvd
  exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective (ZMod.val_injective d
    ((Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd z).val_lt).trans ZMod.val_zero.symm)))

/-- Canonical `Equiv.Perm.Basis σ` associated to basepoints `p : Fin k → α` in a uniform
$d$-cycle decomposition `hτ : σ.IsUniformCycleDecomp d τ`. -/
noncomputable def basis (hτ : σ.IsUniformCycleDecomp d τ)
    (p : Fin k → α) (hp : ∀ i, p i ∈ (τ i).support) : Equiv.Perm.Basis σ where
  toFun c := p (hτ.equivCycleFactorsFinset.symm c)
  mem_support_self' c :=
    (congrArg Subtype.val (hτ.equivCycleFactorsFinset.apply_symm_apply c) :
      (hτ.equivCycleFactorsFinset (hτ.equivCycleFactorsFinset.symm c)).1 = c.1) ▸
      hp (hτ.equivCycleFactorsFinset.symm c)

@[simp] theorem basis_apply_equivCycleFactorsFinset (hτ : σ.IsUniformCycleDecomp d τ)
    (p : Fin k → α) (hp : ∀ i, p i ∈ (τ i).support) (i : Fin k) :
    hτ.basis p hp (hτ.equivCycleFactorsFinset i) = p i :=
  congrArg p (hτ.equivCycleFactorsFinset.symm_apply_apply i)

private noncomputable def permCongrToRange (hτ : σ.IsUniformCycleDecomp d τ) :
    Perm (Fin k) →* OnCycleFactors.range_toPermHom' σ where
  toFun α_perm := ⟨hτ.equivCycleFactorsFinset.permCongrHom α_perm,
    OnCycleFactors.mem_range_toPermHom'_iff.mpr fun c ↦ by
      have h2 : (c : Perm α) = τ (hτ.equivCycleFactorsFinset.symm c) :=
        (congrArg Subtype.val (hτ.equivCycleFactorsFinset.apply_symm_apply c)).symm
      rw [show (hτ.equivCycleFactorsFinset.permCongrHom α_perm c : Perm α) =
        τ (α_perm (hτ.equivCycleFactorsFinset.symm c)) from rfl, h2,
        hτ.card_support, hτ.card_support]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' α₁ α₂ := Subtype.ext (map_mul _ α₁ α₂)

private lemma sigma_zpow_apply_of_mem_cycle (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k)
    {y : α} (hy : y ∈ (τ i).support) (r : ℤ) : (σ ^ r) y = (τ i ^ r) y := by
  have hs : ∀ u ∈ (τ i).support, σ u = τ i u := fun u hu ↦
    ((mem_cycleFactorsFinset_iff.mp (hτ.cycle_mem_cycleFactorsFinset i)).2 u hu).symm
  have him : ∀ u ∈ (τ i).support, (τ i)⁻¹ u ∈ (τ i).support := fun u hu ↦ by
    rwa [← support_inv (τ i), apply_mem_support, support_inv]
  have hi : ∀ u ∈ (τ i).support, σ⁻¹ u = (τ i)⁻¹ u := fun u hu ↦ σ.injective <| by
    rw [← mul_apply, mul_inv_cancel, one_apply, hs _ (him u hu), ← mul_apply, mul_inv_cancel]; rfl
  induction r using Int.induction_on generalizing y with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, mul_apply, zpow_add_one, mul_apply, hs y hy, ih (apply_mem_support.mpr hy)]
  | pred m ih =>
    rw [show (-(m : ℤ) - 1 : ℤ) = -(m : ℤ) + (-1 : ℤ) by omega, zpow_add, zpow_neg_one,
      mul_apply, zpow_add, zpow_neg_one, mul_apply, hi y hy, ih (him y hy)]

/-- Given basepoints `p : Fin k → α` with `p i ∈ (τ i).support`, constructs an explicit splitting
homomorphism `Perm (Fin k) →* σ.nontrivialCentralizer` of `hτ.cyclePermHom` via
`Equiv.Perm.Basis.toCentralizer`, sending `(τ i ^ r) (p i)` to `(τ (α_perm i) ^ r) (p (α_perm i))`
and fixing `σ.supportᶜ`. -/
noncomputable def cyclePermSection (hτ : σ.IsUniformCycleDecomp d τ)
    (p : Fin k → α) (hp : ∀ i, p i ∈ (τ i).support) :
    Perm (Fin k) →* σ.nontrivialCentralizer where
  toFun α_perm :=
    ⟨((hτ.basis p hp).toCentralizer (hτ.permCongrToRange α_perm) : Perm α),
      Subgroup.mem_inf.mpr ⟨((hτ.basis p hp).toCentralizer _).2, mem_supportSubgroup_iff.mpr <| by
        change ((hτ.basis p hp).ofPermHom _).support ⊆ σ.support; rw [Basis.ofPermHom_support]
        exact Finset.biUnion_subset.mpr fun c _ ↦ mem_cycleFactorsFinset_support_le c.2⟩⟩
  map_one' := Subtype.ext (by simp only [map_one, Subgroup.coe_one])
  map_mul' _ _ := Subtype.ext (by simp only [map_mul, Subgroup.coe_mul])

/-- `hτ.cyclePermSection p hp α_perm` maps `(τ i ^ r) (p i)` to
`(τ (α_perm i) ^ r) (p (α_perm i))` for every `r : ℤ`. -/
theorem coe_cyclePermSection_zpow_apply (hτ : σ.IsUniformCycleDecomp d τ)
    (p : Fin k → α) (hp : ∀ i, p i ∈ (τ i).support) (α_perm : Perm (Fin k))
    (i : Fin k) (r : ℤ) :
    (hτ.cyclePermSection p hp α_perm : Perm α) ((τ i ^ r) (p i)) =
      (τ (α_perm i) ^ r) (p (α_perm i)) := by
  have hm : (σ ^ r) (hτ.basis p hp (hτ.equivCycleFactorsFinset i)) = (τ i ^ r) (p i) := by
    rw [hτ.basis_apply_equivCycleFactorsFinset]; exact hτ.sigma_zpow_apply_of_mem_cycle i (hp i) r
  have hx : (τ i ^ r) (p i) ∈ (hτ.equivCycleFactorsFinset i : Perm α).support :=
    zpow_apply_mem_support.mpr (hp i)
  change ((hτ.basis p hp).toCentralizer (hτ.permCongrToRange α_perm) : Perm α) _ = _
  rw [Basis.toCentralizer_apply, Basis.ofPermHomFun_apply_of_cycleOf_mem (hτ.basis p hp) _ hx hm]
  have hp' : (hτ.permCongrToRange α_perm : Perm σ.cycleFactorsFinset)
      (hτ.equivCycleFactorsFinset i) = hτ.equivCycleFactorsFinset (α_perm i) := by
    simp [permCongrToRange]
  rw [hp', hτ.basis_apply_equivCycleFactorsFinset p hp (α_perm i)]
  exact hτ.sigma_zpow_apply_of_mem_cycle (α_perm i) (hp (α_perm i)) r

theorem coe_cyclePermSection_pow_apply (hτ : σ.IsUniformCycleDecomp d τ)
    (p : Fin k → α) (hp : ∀ i, p i ∈ (τ i).support) (α_perm : Perm (Fin k))
    (i : Fin k) (r : ℕ) :
    (hτ.cyclePermSection p hp α_perm : Perm α) ((τ i ^ r) (p i)) =
      (τ (α_perm i) ^ r) (p (α_perm i)) := by
  simpa using hτ.coe_cyclePermSection_zpow_apply p hp α_perm i (r : ℤ)

theorem coe_cyclePermSection_apply_of_notMem (hτ : σ.IsUniformCycleDecomp d τ)
    (p : Fin k → α) (hp : ∀ i, p i ∈ (τ i).support) (α_perm : Perm (Fin k))
    {x : α} (hx : x ∉ σ.support) : (hτ.cyclePermSection p hp α_perm : Perm α) x = x :=
  apply_eq_self_of_mem_nontrivialCentralizer (hτ.cyclePermSection p hp α_perm).2 hx

/-- On any cycle `τ i` fixed by `α_perm`, `hτ.cyclePermSection p hp α_perm` fixes
`(τ i).support`. -/
theorem coe_cyclePermSection_apply_of_fix (hτ : σ.IsUniformCycleDecomp d τ)
    (p : Fin k → α) (hp : ∀ i, p i ∈ (τ i).support) (α_perm : Perm (Fin k))
    {i : Fin k} (hi : α_perm i = i) {x : α} (hx : x ∈ (τ i).support) :
    (hτ.cyclePermSection p hp α_perm : Perm α) x = x := by
  obtain ⟨r, rfl⟩ := (hτ.isCycle i).sameCycle (mem_support.mp (hp i)) (mem_support.mp hx)
  rw [hτ.coe_cyclePermSection_zpow_apply p hp α_perm i r, hi]

@[simp] theorem cyclePermHom_cyclePermSection (hτ : σ.IsUniformCycleDecomp d τ)
    (p : Fin k → α) (hp : ∀ i, p i ∈ (τ i).support) (α_perm : Perm (Fin k)) :
    hτ.cyclePermHom (hτ.cyclePermSection p hp α_perm) = α_perm := by
  rw [cyclePermHom, MonoidHom.comp_apply, MonoidHom.comp_apply]
  change hτ.equivCycleFactorsFinset.symm.permCongrHom
    (OnCycleFactors.toPermHom σ
      ((hτ.basis p hp).toCentralizer (hτ.permCongrToRange α_perm))) = α_perm
  rw [Basis.toPermHom_apply_toCentralizer]; ext i; simp [permCongrToRange]

/-- The cycle permutation homomorphism `hτ.cyclePermHom` is surjective. -/
theorem cyclePermHom_surjective (hτ : σ.IsUniformCycleDecomp d τ) :
    Function.Surjective hτ.cyclePermHom := fun α_perm ↦
  let p : Fin k → α := fun i ↦ (hτ.isCycle i).nonempty_support.choose
  ⟨hτ.cyclePermSection p (fun i ↦ (hτ.isCycle i).nonempty_support.choose_spec) α_perm,
    hτ.cyclePermHom_cyclePermSection _ _ α_perm⟩

/-- `σ.nontrivialCentralizer` acts transitively by conjugation on the cycles `τ i`. -/
theorem exists_conj_cycle_eq (hτ : σ.IsUniformCycleDecomp d τ) (i j : Fin k) :
    ∃ π : σ.nontrivialCentralizer, (π : Perm α) * τ i * (π : Perm α)⁻¹ = τ j := by
  obtain ⟨π, hπ⟩ := hτ.cyclePermHom_surjective (Equiv.swap i j)
  exact ⟨π, by rw [hτ.conj_cycle_eq, hπ, Equiv.swap_apply_left]⟩

/-- Pretransitivity of the conjugation action of `σ.nontrivialCentralizer` on
`σ.cycleFactorsFinset` for a uniform $d$-cycle decomposition. -/
theorem isPretransitive_cycleFactorsFinset (hτ : σ.IsUniformCycleDecomp d τ) :
    MulAction.IsPretransitive σ.nontrivialCentralizer σ.cycleFactorsFinset := ⟨fun c₁ c₂ ↦ by
  obtain ⟨i, rfl⟩ := hτ.equivCycleFactorsFinset.surjective c₁
  obtain ⟨j, rfl⟩ := hτ.equivCycleFactorsFinset.surjective c₂
  obtain ⟨π, hπ⟩ := hτ.exists_conj_cycle_eq i j
  exact ⟨π, Subtype.ext ((coe_smul_cycleFactorsFinset π _).trans hπ)⟩⟩

/-! ### Normal cycle subgroup $K = \langle \tau_1, \dots, \tau_k \rangle$ and quotient $S_k$ -/

/-- The subgroup $K \le \mathrm{Cent}_0(\sigma)$ generated by `hτ.cycleElem i`. -/
def cycleSubgroup (hτ : σ.IsUniformCycleDecomp d τ) : Subgroup σ.nontrivialCentralizer :=
  Subgroup.closure (Set.range hτ.cycleElem)

theorem cycleSubgroup_def (hτ : σ.IsUniformCycleDecomp d τ) :
    hτ.cycleSubgroup = Subgroup.closure (Set.range hτ.cycleElem) := by rfl

theorem cycleElem_mem_cycleSubgroup (hτ : σ.IsUniformCycleDecomp d τ) (i : Fin k) :
    hτ.cycleElem i ∈ hτ.cycleSubgroup := Subgroup.subset_closure ⟨i, rfl⟩

private noncomputable def cycleKerCoordHom (hτ : σ.IsUniformCycleDecomp d τ) :
    (Fin k → Multiplicative (ZMod d)) →*
      Perm (Function.fixedPoints σ) × ((c : σ.cycleFactorsFinset) → Subgroup.zpowers c.val) where
  toFun z := (1, fun c ↦
    ⟨(c : Perm α) ^ (Multiplicative.toAdd (z (hτ.equivCycleFactorsFinset.symm c))).val,
      ⟨((Multiplicative.toAdd (z (hτ.equivCycleFactorsFinset.symm c))).val : ℤ),
        zpow_natCast _ _⟩⟩)
  map_one' := by have : NeZero d := ⟨hτ.ne_zero⟩; exact Prod.ext (by simp) (funext fun _ ↦ by simp)
  map_mul' z₁ z₂ := by
    have : NeZero d := ⟨hτ.ne_zero⟩
    refine Prod.ext (by simp) (funext fun c ↦ Subtype.ext ?_)
    have hcd : (c : Perm α) ^ d = 1 :=
      (congrArg Subtype.val (hτ.equivCycleFactorsFinset.apply_symm_apply c)).symm ▸
        hτ.pow_cycle_eq_one _
    dsimp only; rw [Pi.mul_apply, toAdd_mul, ZMod.val_add, pow_mod_eq_pow hcd, pow_add]
    rw [Prod.snd_mul, Pi.mul_apply, Subgroup.coe_mul]

/-- Parameterization homomorphism `(Fin k → Multiplicative (ZMod d)) →* σ.nontrivialCentralizer`
sending `z` to $\prod_{i=0}^{k-1} \tau_i^{z_i}$, constructed via `OnCycleFactors.kerParam`. -/
noncomputable def cycleProdHom (hτ : σ.IsUniformCycleDecomp d τ) :
    (Fin k → Multiplicative (ZMod d)) →* σ.nontrivialCentralizer where
  toFun z := ⟨OnCycleFactors.kerParam σ (hτ.cycleKerCoordHom z),
    Subgroup.mem_inf.mpr ⟨OnCycleFactors.kerParam_range_le_centralizer ⟨_, rfl⟩,
      mem_supportSubgroup_iff_forall_notMem.mpr fun x hx ↦ by
        rw [OnCycleFactors.kerParam_apply]; split_ifs with h
        · exact absurd h (mt cycleOf_mem_cycleFactorsFinset_iff.mp hx)
        · change (ofSubtype (1 : Perm (Function.fixedPoints σ))) x = x; simp⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

/-- Relates `(hτ.cycleProdHom z : Perm α)` directly to `OnCycleFactors.kerParam σ`. -/
theorem coe_cycleProdHom_eq_kerParam (hτ : σ.IsUniformCycleDecomp d τ)
    (z : Fin k → Multiplicative (ZMod d)) :
    (hτ.cycleProdHom z : Perm α) = OnCycleFactors.kerParam σ
      (1, fun c ↦ ⟨(c : Perm α) ^
        (Multiplicative.toAdd (z (hτ.equivCycleFactorsFinset.symm c))).val,
        ⟨((Multiplicative.toAdd (z (hτ.equivCycleFactorsFinset.symm c))).val : ℤ),
          zpow_natCast _ _⟩⟩) := by rfl

theorem coe_cycleProdHom_apply_of_mem (hτ : σ.IsUniformCycleDecomp d τ) {i : Fin k}
    {x : α} (hx : x ∈ (τ i).support) (z : Fin k → Multiplicative (ZMod d)) :
    (hτ.cycleProdHom z : Perm α) x = (τ i ^ (Multiplicative.toAdd (z i)).val) x := by
  rw [hτ.coe_cycleProdHom_eq_kerParam z, OnCycleFactors.kerParam_apply]; split_ifs with h
  · rw [show (⟨σ.cycleOf x, h⟩ : σ.cycleFactorsFinset) = hτ.equivCycleFactorsFinset i from
      Subtype.ext (hτ.cycleOf_eq_of_mem_support hx)]
    simp only [Equiv.symm_apply_apply]; rfl
  · exact absurd (hτ.cycleOf_eq_of_mem_support hx ▸ hτ.cycle_mem_cycleFactorsFinset i) h

theorem coe_cycleProdHom_apply_of_notMem (hτ : σ.IsUniformCycleDecomp d τ) {x : α}
    (hx : x ∉ σ.support) (z : Fin k → Multiplicative (ZMod d)) :
    (hτ.cycleProdHom z : Perm α) x = x :=
  apply_eq_self_of_mem_nontrivialCentralizer (hτ.cycleProdHom z).2 hx

/-- Explicit list-product formula for `(hτ.cycleProdHom z : Perm α)`. -/
theorem coe_cycleProdHom_eq_prod (hτ : σ.IsUniformCycleDecomp d τ)
    (z : Fin k → Multiplicative (ZMod d)) :
    (hτ.cycleProdHom z : Perm α) =
      (List.ofFn fun i ↦ τ i ^ (Multiplicative.toAdd (z i)).val).prod := by
  rw [← noncommProd_univ_fin_eq_prod_ofFn _
    (fun _ _ _ _ h ↦ (hτ.disjoint h).commute.pow_pow _ _)]
  ext x; by_cases hxs : x ∈ σ.support
  · rw [hτ.support_eq_biUnion, Finset.mem_biUnion] at hxs; obtain ⟨i, -, hxi⟩ := hxs
    rw [hτ.coe_cycleProdHom_apply_of_mem hxi z]
    exact (noncommProd_perm_apply_of_mem Finset.univ
      (fun j ↦ τ j ^ (Multiplicative.toAdd (z j)).val) _ (Finset.mem_univ i)
      fun j _ hji ↦ notMem_support.mp fun hxj ↦ Finset.disjoint_left.mp
        (hτ.disjoint hji).disjoint_support (support_pow_le (τ j) _ hxj) hxi).symm
  · rw [hτ.coe_cycleProdHom_apply_of_notMem hxs z]
    exact (noncommProd_perm_apply_of_forall_eq Finset.univ
      (fun j ↦ τ j ^ (Multiplicative.toAdd (z j)).val) _ fun i _ ↦ notMem_support.mp
        fun hxi ↦ hxs (mem_cycleFactorsFinset_support_le (hτ.cycle_mem_cycleFactorsFinset i)
          (support_pow_le (τ i) _ hxi))).symm

theorem coe_cycleProdHom_ofAdd_intCast_eq_prod (hτ : σ.IsUniformCycleDecomp d τ) (z : Fin k → ℤ) :
    (hτ.cycleProdHom (fun i ↦ Multiplicative.ofAdd (z i : ZMod d)) : Perm α) =
      (List.ofFn fun i ↦ τ i ^ z i).prod := by
  rw [hτ.coe_cycleProdHom_eq_prod]
  exact congrArg List.prod <| List.ofFn_inj.mpr <| funext fun i ↦
    pow_zmod_intCast_eq_zpow hτ.two_le (hτ.pow_cycle_eq_one i) (z i)

/-- The exponent parameterization `hτ.cycleProdHom` is injective. -/
theorem cycleProdHom_injective (hτ : σ.IsUniformCycleDecomp d τ) :
    Function.Injective hτ.cycleProdHom := fun z₁ z₂ h ↦ by
  have hk := congrArg Subtype.val h
  rw [hτ.coe_cycleProdHom_eq_kerParam z₁, hτ.coe_cycleProdHom_eq_kerParam z₂] at hk
  refine funext fun i ↦ hτ.singleCycleHom_injective i (Subtype.ext ?_)
  have hi : (hτ.equivCycleFactorsFinset i : Perm α) ^ (Multiplicative.toAdd (z₁ i)).val =
      (hτ.equivCycleFactorsFinset i : Perm α) ^ (Multiplicative.toAdd (z₂ i)).val := by
    simpa only [Equiv.symm_apply_apply] using congrArg Subtype.val
      (congrFun (congrArg Prod.snd (OnCycleFactors.kerParam_injective σ hk))
        (hτ.equivCycleFactorsFinset i))
  rw [coe_singleCycleHom_apply, coe_singleCycleHom_apply]; exact hi

/-- The range of `hτ.cycleProdHom` is `hτ.cycleSubgroup`. -/
theorem range_cycleProdHom (hτ : σ.IsUniformCycleDecomp d τ) :
    hτ.cycleProdHom.range = hτ.cycleSubgroup := by
  rw [cycleSubgroup_def]; apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hprod : hτ.cycleProdHom z = Finset.univ.noncommProd (fun i ↦ hτ.singleCycleHom i (z i))
        (fun _ _ _ _ h ↦ Subtype.ext ((hτ.disjoint h).commute.pow_pow _ _).eq) :=
      Subtype.ext <| (hτ.coe_cycleProdHom_eq_prod z).trans <| by
        rw [← noncommProd_univ_fin_eq_prod_ofFn _
          (fun _ _ _ _ h ↦ (hτ.disjoint h).commute.pow_pow _ _)]
        exact (Finset.map_noncommProd (Finset.univ : Finset (Fin k))
          (fun i ↦ hτ.singleCycleHom i (z i)) _ σ.nontrivialCentralizer.subtype).symm
    exact hprod ▸ Subgroup.noncommProd_mem _ _ fun i _ ↦
      pow_mem (hτ.cycleElem_mem_cycleSubgroup i) _
  · rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; classical
    refine ⟨Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod d)), Subtype.ext <| Equiv.ext fun x ↦ ?_⟩
    by_cases hxs : x ∈ σ.support
    · rw [hτ.support_eq_biUnion, Finset.mem_biUnion] at hxs; obtain ⟨j, -, hxj⟩ := hxs
      rw [hτ.coe_cycleProdHom_apply_of_mem hxj]
      rcases eq_or_ne j i with rfl | hji
      · have : NeZero d := ⟨hτ.ne_zero⟩; have : Fact (1 < d) := ⟨hτ.two_le⟩; simp [ZMod.val_one]
      · simp [Pi.mulSingle_eq_of_ne hji, notMem_support.mp fun hxi ↦
          Finset.disjoint_left.mp (hτ.disjoint hji).disjoint_support hxj hxi]
    · rw [hτ.coe_cycleProdHom_apply_of_notMem hxs, coe_cycleElem,
        notMem_support.mp fun hxi ↦ hxs (mem_cycleFactorsFinset_support_le
          (hτ.cycle_mem_cycleFactorsFinset i) hxi)]

/-- Canonical isomorphism `(Fin k → Multiplicative (ZMod d)) ≃* hτ.cycleSubgroup`. -/
noncomputable def cycleSubgroupMulEquiv (hτ : σ.IsUniformCycleDecomp d τ) :
    (Fin k → Multiplicative (ZMod d)) ≃* hτ.cycleSubgroup :=
  (MulEquiv.ofBijective hτ.cycleProdHom.rangeRestrict
    ⟨fun _ _ h ↦ hτ.cycleProdHom_injective (congrArg Subtype.val h),
      hτ.cycleProdHom.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr hτ.range_cycleProdHom)

@[simp] theorem coe_cycleSubgroupMulEquiv_apply (hτ : σ.IsUniformCycleDecomp d τ)
    (z : Fin k → Multiplicative (ZMod d)) :
    (hτ.cycleSubgroupMulEquiv z : σ.nontrivialCentralizer) = hτ.cycleProdHom z := by rfl

/-- Characterization of `hτ.cycleSubgroup` as integer-exponent products of the cycles `τ i`. -/
theorem mem_cycleSubgroup_iff (hτ : σ.IsUniformCycleDecomp d τ) {μ : σ.nontrivialCentralizer} :
    μ ∈ hτ.cycleSubgroup ↔ ∃ z : Fin k → ℤ, (μ : Perm α) = (List.ofFn fun i ↦ τ i ^ z i).prod := by
  rw [← hτ.range_cycleProdHom, MonoidHom.mem_range]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨fun i ↦ ((Multiplicative.toAdd (w i)).val : ℤ),
      by simpa [← hw] using hτ.coe_cycleProdHom_eq_prod w⟩,
    fun ⟨z, hz⟩ ↦ ⟨fun i ↦ Multiplicative.ofAdd (z i : ZMod d),
      Subtype.ext ((hτ.coe_cycleProdHom_ofAdd_intCast_eq_prod z).trans hz.symm)⟩⟩

/-- Conjugating `hτ.cycleProdHom z` by `π` permutes `z` by `(hτ.cyclePermHom π)⁻¹`. -/
theorem conj_cycleProdHom (hτ : σ.IsUniformCycleDecomp d τ)
    (π : σ.nontrivialCentralizer) (z : Fin k → Multiplicative (ZMod d)) :
    π * hτ.cycleProdHom z * π⁻¹ = hτ.cycleProdHom (fun i ↦ z ((hτ.cyclePermHom π)⁻¹ i)) := by
  apply Subtype.ext; ext x; by_cases hxs : x ∈ σ.support
  · rw [hτ.support_eq_biUnion, Finset.mem_biUnion] at hxs; obtain ⟨i, -, hxi⟩ := hxs
    set j := (hτ.cyclePermHom π)⁻¹ i
    have hij : hτ.cyclePermHom π j = i := Equiv.apply_symm_apply _ i
    have hπinvx : (π : Perm α)⁻¹ x ∈ (τ j).support := by
      have hm := hτ.map_cycle_support π j; rw [hij] at hm; rwa [← hm, Finset.mem_map_equiv] at hxi
    have hconj_pow : (π : Perm α) * τ j ^ (Multiplicative.toAdd (z j)).val * (π : Perm α)⁻¹ =
        τ i ^ (Multiplicative.toAdd (z j)).val := by
      simpa [MulAut.conj_apply, hτ.conj_cycle_eq π j, hij] using
        map_pow (MulAut.conj (π : Perm α)) (τ j) (Multiplicative.toAdd (z j)).val
    change (π : Perm α) ((hτ.cycleProdHom z : Perm α) ((π : Perm α)⁻¹ x)) = _
    rw [hτ.coe_cycleProdHom_apply_of_mem hπinvx, hτ.coe_cycleProdHom_apply_of_mem hxi,
      ← hconj_pow]
    rfl
  · rw [apply_eq_self_of_mem_nontrivialCentralizer (π * hτ.cycleProdHom z * π⁻¹).2 hxs,
      hτ.coe_cycleProdHom_apply_of_notMem hxs]

/-- The kernel of `hτ.cyclePermHom` is `hτ.cycleSubgroup`, proved via
`OnCycleFactors.kerParam_range_eq`. -/
theorem ker_cyclePermHom (hτ : σ.IsUniformCycleDecomp d τ) :
    hτ.cyclePermHom.ker = hτ.cycleSubgroup := le_antisymm (fun π hπ ↦ by
  have hker : (⟨(π : Perm α), nontrivialCentralizer_le_centralizer σ π.2⟩ :
      Subgroup.centralizer {σ}) ∈ (OnCycleFactors.toPermHom σ).ker := by
    have h1 := hτ.equivCycleFactorsFinset_permCongrHom_cyclePermHom π
    rw [MonoidHom.mem_ker.mp hπ, map_one] at h1; exact MonoidHom.mem_ker.mpr h1.symm
  have hmem : (π : Perm α) ∈ (OnCycleFactors.kerParam σ).range :=
    (OnCycleFactors.kerParam_range_eq (g := σ)).symm ▸ Subgroup.mem_map.mpr ⟨_, hker, rfl⟩
  obtain ⟨⟨u, v⟩, huv⟩ := hmem
  choose m hm using fun i : Fin k ↦ Subgroup.mem_zpowers_iff.mp (v (hτ.equivCycleFactorsFinset i)).2
  have hm' : ∀ i : Fin k, τ i ^ m i = (v (hτ.equivCycleFactorsFinset i) : Perm α) := hm
  rw [← hτ.range_cycleProdHom]
  refine ⟨fun i ↦ Multiplicative.ofAdd (m i : ZMod d), Subtype.ext <| Equiv.ext fun x ↦ ?_⟩
  by_cases hxs : x ∈ σ.support
  · rw [hτ.support_eq_biUnion, Finset.mem_biUnion] at hxs; obtain ⟨i, -, hxi⟩ := hxs
    rw [hτ.coe_cycleProdHom_apply_of_mem hxi, toAdd_ofAdd,
      pow_zmod_intCast_eq_zpow hτ.two_le (hτ.pow_cycle_eq_one i) (m i), hm' i, ← huv,
      OnCycleFactors.kerParam_apply]; split_ifs with h
    · rw [show (⟨σ.cycleOf x, h⟩ : σ.cycleFactorsFinset) = hτ.equivCycleFactorsFinset i from
        Subtype.ext (hτ.cycleOf_eq_of_mem_support hxi)]
    · exact absurd (hτ.cycleOf_eq_of_mem_support hxi ▸ hτ.cycle_mem_cycleFactorsFinset i) h
  · rw [hτ.coe_cycleProdHom_apply_of_notMem hxs,
      apply_eq_self_of_mem_nontrivialCentralizer π.2 hxs])
  (by rw [cycleSubgroup_def, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
      exact MonoidHom.mem_ker.mpr (hτ.cyclePermHom_cycleElem i))

/-- The cycle subgroup $K = \langle \tau_1, \dots, \tau_k \rangle$ is normal in
`σ.nontrivialCentralizer`. -/
theorem normal_cycleSubgroup (hτ : σ.IsUniformCycleDecomp d τ) : hτ.cycleSubgroup.Normal :=
  hτ.ker_cyclePermHom ▸ hτ.cyclePermHom.normal_ker

/-- Typeclass instance registering normality of `hτ.cycleSubgroup` in `σ.nontrivialCentralizer`. -/
instance instNormalCycleSubgroup (hτ : σ.IsUniformCycleDecomp d τ) :
    hτ.cycleSubgroup.Normal := hτ.normal_cycleSubgroup

/-- Canonical isomorphism $\mathrm{Cent}_0(\sigma) / K \simeq^* \mathrm{Perm}(\mathrm{Fin}\,k)$
induced by `hτ.cyclePermHom`. -/
noncomputable def quotientCycleSubgroupMulEquiv (hτ : σ.IsUniformCycleDecomp d τ) :
    (σ.nontrivialCentralizer ⧸ hτ.cycleSubgroup) ≃* Perm (Fin k) :=
  (QuotientGroup.quotientMulEquivOfEq hτ.ker_cyclePermHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective hτ.cyclePermHom hτ.cyclePermHom_surjective)

@[simp] theorem quotientCycleSubgroupMulEquiv_mk (hτ : σ.IsUniformCycleDecomp d τ)
    (π : σ.nontrivialCentralizer) :
    hτ.quotientCycleSubgroupMulEquiv (π : σ.nontrivialCentralizer ⧸ hτ.cycleSubgroup) =
      hτ.cyclePermHom π := by rfl

/-- Conjugate elements in `σ.nontrivialCentralizer` have equal cycle types under
`hτ.cyclePermHom`. -/
theorem cycleType_cyclePermHom_eq_of_isConj (hτ : σ.IsUniformCycleDecomp d τ)
    {π₁ π₂ : σ.nontrivialCentralizer} (h : IsConj π₁ π₂) :
    (hτ.cyclePermHom π₁).cycleType = (hτ.cyclePermHom π₂).cycleType :=
  isConj_iff_cycleType_eq.mp (hτ.cyclePermHom.map_isConj h)

end IsUniformCycleDecomp

end CycleAction

/-! ### Degree-`8` centralizer conjugacy separation benchmark -/

/-- The four disjoint adjacent transpositions $(0\,1), (2\,3), (4\,5), (6\,7)$ on `Fin 8`. -/
def finEightSwapCycle (i : Fin 4) : Perm (Fin 8) :=
  Equiv.swap ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩

/-- The product $\sigma = (0\,1)(2\,3)(4\,5)(6\,7) \in \mathrm{Perm}(\mathrm{Fin}\,8)$. -/
def finEightFourSwapPerm : Perm (Fin 8) := (List.ofFn finEightSwapCycle).prod

/-- `finEightFourSwapPerm` is a uniform `2`-cycle decomposition into `finEightSwapCycle`. -/
theorem isUniformCycleDecomp_finEightFourSwapPerm :
    finEightFourSwapPerm.IsUniformCycleDecomp 2 finEightSwapCycle := by
  rw [isUniformCycleDecomp_iff]
  refine ⟨le_rfl, fun _ ↦ isCycle_swap (by simp [Fin.ext_iff]),
    fun _ ↦ card_support_swap (by simp [Fin.ext_iff]), fun i j hij x ↦ ?_, rfl⟩
  revert i j x; decide

/-- The centralizer element $\pi = (0\,2\,1\,3)(4\,6\,5\,7) \in \mathrm{Cent}_0(\sigma)$. -/
def finEightCentralizerPairElem : finEightFourSwapPerm.nontrivialCentralizer :=
  ⟨([0, 2, 1, 3] : List (Fin 8)).formPerm * ([4, 6, 5, 7] : List (Fin 8)).formPerm,
    mem_nontrivialCentralizer_iff.mpr ⟨Equiv.ext (by decide), by decide⟩⟩

/-- The centralizer element $\pi' = (0\,2\,4\,6)(1\,3\,5\,7) \in \mathrm{Cent}_0(\sigma)$. -/
def finEightCentralizerQuadElem : finEightFourSwapPerm.nontrivialCentralizer :=
  ⟨([0, 2, 4, 6] : List (Fin 8)).formPerm * ([1, 3, 5, 7] : List (Fin 8)).formPerm,
    mem_nontrivialCentralizer_iff.mpr ⟨Equiv.ext (by decide), by decide⟩⟩

private theorem cycleType_formPerm_mul_four {l₁ l₂ : List (Fin 8)} (hnd₁ : l₁.Nodup)
    (hnd₂ : l₂.Nodup) (hl₁ : l₁.length = 4) (hl₂ : l₂.length = 4)
    (hd : l₁.formPerm.Disjoint l₂.formPerm) :
    (l₁.formPerm * l₂.formPerm).cycleType = {4, 4} := by
  have hs : ∀ l : List (Fin 8), l.Nodup → l.length = 4 → l.formPerm.support.card = 4 :=
    fun l hnd hl ↦ by
      rw [List.support_formPerm_of_nodup l hnd (fun _ h ↦ by simp [h] at hl),
        List.card_toFinset, hnd.dedup, hl]
  rw [hd.cycleType_mul, (List.isCycle_formPerm hnd₁ (by omega)).cycleType,
    (List.isCycle_formPerm hnd₂ (by omega)).cycleType, hs l₁ hnd₁ hl₁, hs l₂ hnd₂ hl₂]; rfl

/-- `finEightCentralizerPairElem` and `finEightCentralizerQuadElem` are conjugate in
`Perm (Fin 8)` (both have cycle type `{4, 4}`). -/
theorem isConj_coe_finEightCentralizerPair_quad :
    IsConj (finEightCentralizerPairElem : Perm (Fin 8))
      (finEightCentralizerQuadElem : Perm (Fin 8)) :=
  isConj_iff_cycleType_eq.mpr <|
    (cycleType_formPerm_mul_four (by decide) (by decide) rfl rfl
      (disjoint_iff_disjoint_support.mpr (by decide))).trans
      (cycleType_formPerm_mul_four (by decide) (by decide) rfl rfl
        (disjoint_iff_disjoint_support.mpr (by decide))).symm

/-- The image of `finEightCentralizerPairElem` in `Perm (Fin 4)` has cycle type `{2, 2}`. -/
theorem cycleType_cyclePermHom_finEightCentralizerPairElem :
    (isUniformCycleDecomp_finEightFourSwapPerm.cyclePermHom
      finEightCentralizerPairElem).cycleType = {2, 2} := by
  have heq : isUniformCycleDecomp_finEightFourSwapPerm.cyclePermHom finEightCentralizerPairElem =
      Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 := Equiv.ext fun i ↦ by
    rw [isUniformCycleDecomp_finEightFourSwapPerm.cyclePermHom_apply_eq_iff]; revert i; decide
  rw [heq, (disjoint_iff_disjoint_support.mpr (by decide) :
      (Equiv.swap (0 : Fin 4) 1).Disjoint _).cycleType_mul,
    (isCycle_swap (by decide : (0 : Fin 4) ≠ 1)).cycleType,
    (isCycle_swap (by decide : (2 : Fin 4) ≠ 3)).cycleType,
    card_support_swap (by decide), card_support_swap (by decide)]; rfl

/-- The image of `finEightCentralizerQuadElem` in `Perm (Fin 4)` has cycle type `{4}`. -/
theorem cycleType_cyclePermHom_finEightCentralizerQuadElem :
    (isUniformCycleDecomp_finEightFourSwapPerm.cyclePermHom
      finEightCentralizerQuadElem).cycleType = {4} := by
  have heq : isUniformCycleDecomp_finEightFourSwapPerm.cyclePermHom finEightCentralizerQuadElem =
      ([0, 1, 2, 3] : List (Fin 4)).formPerm := Equiv.ext fun i ↦ by
    rw [isUniformCycleDecomp_finEightFourSwapPerm.cyclePermHom_apply_eq_iff]; revert i; decide
  rw [heq, (List.isCycle_formPerm (by decide) (by decide)).cycleType,
    (by decide : ([0, 1, 2, 3] : List (Fin 4)).formPerm.support.card = 4)]

/-- Although `finEightCentralizerPairElem` and `finEightCentralizerQuadElem` are conjugate in
`Perm (Fin 8)`, they are not conjugate inside `finEightFourSwapPerm.nontrivialCentralizer`. -/
theorem not_isConj_finEightCentralizerPair_quad :
    ¬ IsConj finEightCentralizerPairElem finEightCentralizerQuadElem := fun h ↦ by
  have hct := isUniformCycleDecomp_finEightFourSwapPerm.cycleType_cyclePermHom_eq_of_isConj h
  rw [cycleType_cyclePermHom_finEightCentralizerPairElem,
    cycleType_cyclePermHom_finEightCentralizerQuadElem] at hct
  exact absurd (hct ▸ (by simp : (2 : ℕ) ∈ ({2, 2} : Multiset ℕ))) (by simp)

/-- If `π₁, π₂ ∈ Subgroup.centralizer {σ}` are conjugated simultaneously by a permutation `g`
fixing `σ` under conjugation, then their fixed-point restrictions have equal cycle types and, for
every `d` and uniform decomposition `hτ : (σ.isotypicPart d).IsUniformCycleDecomp d τ`, the
images of their `d`-isotypic components under `hτ.cyclePermHom` have equal cycle types. -/
theorem isConj_pair_cycleType_cyclePermHom_eq {σ : Perm α} {π₁ π₂ : Subgroup.centralizer {σ}}
    (h : ∃ g : Perm α, g * σ * g⁻¹ = σ ∧ g * (π₁ : Perm α) * g⁻¹ = (π₂ : Perm α)) :
    (centralizerFixedPermHom σ π₁).cycleType = (centralizerFixedPermHom σ π₂).cycleType ∧
      ∀ (d k : ℕ) (τ : Fin k → Perm α) (hτ : (σ.isotypicPart d).IsUniformCycleDecomp d τ),
        (hτ.cyclePermHom (centralizerIsotypicHom σ d π₁)).cycleType =
          (hτ.cyclePermHom (centralizerIsotypicHom σ d π₂)).cycleType := by
  obtain ⟨g, hgσ, hgπ⟩ := h
  have hsplit := (isConj_centralizer_iff σ π₁ π₂).mp (isConj_iff.mpr
    ⟨⟨g, Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hgσ)⟩,
      Subtype.ext hgπ⟩)
  refine ⟨hsplit.1, fun d k τ hτ ↦ ?_⟩
  by_cases hd : d ∈ σ.cycleType.toFinset
  · exact hτ.cycleType_cyclePermHom_eq_of_isConj (hsplit.2 ⟨d, hd⟩)
  · have hcard : (σ.isotypicPart d).support.card = 0 := Finset.card_eq_zero.mpr <|
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hd <| Multiset.mem_toFinset.mpr <|
        let hx' := mem_support_isotypicPart_iff.mp hx
        cycleType_def σ ▸ Multiset.mem_map.mpr
          ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr hx'.1, hx'.2⟩
    have hk : k = 0 := (Nat.mul_eq_zero.mp (hτ.card_support_eq ▸ hcard)).resolve_right hτ.ne_zero
    subst hk
    simp [Subsingleton.elim (hτ.cyclePermHom (centralizerIsotypicHom σ d π₁))
      (hτ.cyclePermHom (centralizerIsotypicHom σ d π₂))]

/-- Although `finEightCentralizerPairElem` and `finEightCentralizerQuadElem` are conjugate in
`Perm (Fin 8)`, no permutation `g : Perm (Fin 8)` conjugates `(finEightFourSwapPerm,
finEightCentralizerPairElem)` simultaneously to `(finEightFourSwapPerm,
finEightCentralizerQuadElem)`. -/
theorem not_exists_conj_finEightFourSwapPerm_pair_quad :
    ¬ ∃ g : Perm (Fin 8),
      g * finEightFourSwapPerm * g⁻¹ = finEightFourSwapPerm ∧
      g * (finEightCentralizerPairElem : Perm (Fin 8)) * g⁻¹ =
        (finEightCentralizerQuadElem : Perm (Fin 8)) := fun ⟨g, hgσ, hgπ⟩ ↦ by
  have hsupp : finEightFourSwapPerm.support = Finset.univ := Finset.eq_univ_of_card _
    (isUniformCycleDecomp_finEightFourSwapPerm.card_support_eq.trans (by decide))
  exact not_isConj_finEightCentralizerPair_quad <| isConj_iff.mpr ⟨⟨g, by
    rw [nontrivialCentralizer_eq_centralizer_of_support_eq_univ hsupp,
      Subgroup.mem_centralizer_singleton_iff]; exact mul_inv_eq_iff_eq_mul.mp hgσ⟩,
    Subtype.ext hgπ⟩

end UniformCycleDecomp

end Equiv.Perm
