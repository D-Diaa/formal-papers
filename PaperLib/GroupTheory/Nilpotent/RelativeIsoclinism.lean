module

public import PaperLib.GroupTheory.Commutator.RelativeProbability
public import PaperLib.GroupTheory.Nilpotent.Isoclinism
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Relative $n$-Isoclinism of Groups and Subgroup Pairs

This module develops relative $n$-isoclinism of subgroup pairs $(H_1, G_1)$ and $(H_2, G_2)$,
generalizing Bioch--Hekster's $n$-isoclinism of groups by restricting the first $n$ commutator
slots to the distinguished subgroups $H_1 \le G_1$ and $H_2 \le G_2$.

## Main definitions

- `QuotientGroup.subgroupQuotUpperToQuot`: the canonical embedding
  $H / (H \cap Z_n(G)) \hookrightarrow G / Z_n(G)$ with range $H Z_n(G) / Z_n(G)$.
- `QuotientGroup.relIteratedCommMap`: the well-defined relative $n$-fold commutator map
  $(H / (H \cap Z_n(G)))^n \times (G / Z_n(G)) \to [H, \dots, H, G]$.
- `Group.RelNIsoclinism` and `Group.IsRelNIsoclinic`: relative $n$-isoclinism between subgroup
  pairs $(H_1, G_1)$ and $(H_2, G_2)$.
- `Group.RelNIsoclinism.subgroupQuotEquiv`: the induced isomorphism
  $H_1 / (H_1 \cap Z_n(G_1)) \xrightarrow{\sim} H_2 / (H_2 \cap Z_n(G_2))$.
- `Group.RelNIsoclinism.ofDiagram`: diagram constructor from isomorphisms on $G_i / Z_n(G_i)$,
  $H_i / (H_i \cap Z_n(G_i))$, and $[H_i, \dots, H_i, G_i]$.
- `Group.relNIsoclinismTopEquivNIsoclinism`: canonical identification of relative $n$-isoclinism
  for $(\top, G_1)$ and $(\top, G_2)$ with `Group.NIsoclinism n G₁ G₂`.

## Main results

- `Group.IsRelNIsoclinic.{refl, symm, trans, of_mulEquiv}`: equivalence relation and isomorphism
  invariance of relative $n$-isoclinism.
- `Group.isRelNIsoclinic_top_iff_isNIsoclinic`: specialization at $H_1 = \top, H_2 = \top$.
- `Group.RelNIsoclinism.normal_sup_upperCentralSeries_iff` and
  `Group.IsRelNIsoclinic.normal_sup_center_of_normal`: normality-invariance criteria.
- `Group.RelNIsoclinism.supUpperCentralSeriesLeft` and
  `Group.RelNIsoclinism.ofLeUpperCentralSeries`: absorption of $Z_n(G)$ and central-subgroup
  relative $n$-isoclinisms.
- `Group.exists_isRelNIsoclinic_one_not_isIsoclinic`: finite non-degenerate witness of relatively
  $1$-isoclinic subgroup pairs in non-isoclinic groups.

All proofs use only standard Lean axioms.
-/

public section

open scoped commutatorElement

universe u v w

/-! ### Canonical Subgroup Quotient Embedding and Relative Commutator Map -/

namespace QuotientGroup

variable {G : Type u} [Group G]

/-- The canonical injective homomorphism `H ⧸ (Z_n(G)).subgroupOf H →* G ⧸ Z_n(G)`. -/
def subgroupQuotUpperToQuot (n : ℕ) (H : Subgroup G) :
    ↥H ⧸ (Subgroup.upperCentralSeries G n).subgroupOf H →*
      G ⧸ Subgroup.upperCentralSeries G n :=
  QuotientGroup.map ((Subgroup.upperCentralSeries G n).subgroupOf H)
    (Subgroup.upperCentralSeries G n) H.subtype le_rfl

/-- Definitional unfolding of `QuotientGroup.subgroupQuotUpperToQuot`. -/
theorem subgroupQuotUpperToQuot_def (n : ℕ) (H : Subgroup G) :
    subgroupQuotUpperToQuot n H =
      QuotientGroup.map ((Subgroup.upperCentralSeries G n).subgroupOf H)
        (Subgroup.upperCentralSeries G n) H.subtype le_rfl := by
  rfl

/-- Evaluation of `QuotientGroup.subgroupQuotUpperToQuot` on a coset representative. -/
@[simp]
theorem subgroupQuotUpperToQuot_mk (n : ℕ) (H : Subgroup G) (h : H) :
    subgroupQuotUpperToQuot n H (QuotientGroup.mk h) =
      ((h : G) : G ⧸ Subgroup.upperCentralSeries G n) := by
  rfl

/-- `QuotientGroup.subgroupQuotUpperToQuot` is injective. -/
theorem subgroupQuotUpperToQuot_injective (n : ℕ) (H : Subgroup G) :
    Function.Injective (subgroupQuotUpperToQuot n H) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  refine QuotientGroup.induction_on x (fun h hh ↦ ?_) hx
  rw [MonoidHom.mem_ker, subgroupQuotUpperToQuot_mk, QuotientGroup.eq_one_iff] at hh
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hh

/-- The range of `QuotientGroup.subgroupQuotUpperToQuot` is the image of `H` in `G ⧸ Z_n(G)`. -/
theorem range_subgroupQuotUpperToQuot (n : ℕ) (H : Subgroup G) :
    (subgroupQuotUpperToQuot n H).range =
      H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n)) := by
  ext q
  simp only [MonoidHom.mem_range, Subgroup.mem_map, QuotientGroup.mk'_apply]
  constructor
  · rintro ⟨x, rfl⟩
    refine QuotientGroup.induction_on x fun h ↦ ⟨h.1, h.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨QuotientGroup.mk ⟨h, hh⟩, rfl⟩

/-- Canonical isomorphism `H ⧸ (Z_n(G)).subgroupOf H ≃* H.map (mk' (Z_n(G)))`. -/
noncomputable def subgroupQuotUpperEquivMap (n : ℕ) (H : Subgroup G) :
    ↥H ⧸ (Subgroup.upperCentralSeries G n).subgroupOf H ≃*
      ↥(H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n))) :=
  (MulEquiv.ofBijective (subgroupQuotUpperToQuot n H).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (subgroupQuotUpperToQuot_injective n H),
      MonoidHom.rangeRestrict_surjective _⟩).trans
    (MulEquiv.subgroupCongr (range_subgroupQuotUpperToQuot n H))

/-- Coercion to `G ⧸ Z_n(G)` of `QuotientGroup.subgroupQuotUpperEquivMap`. -/
@[simp]
theorem coe_subgroupQuotUpperEquivMap (n : ℕ) (H : Subgroup G)
    (x : ↥H ⧸ (Subgroup.upperCentralSeries G n).subgroupOf H) :
    (subgroupQuotUpperEquivMap n H x : G ⧸ Subgroup.upperCentralSeries G n) =
      subgroupQuotUpperToQuot n H x := by
  simp only [subgroupQuotUpperEquivMap, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
  rfl

/-- Applying `subgroupQuotUpperToQuot` to `(subgroupQuotUpperEquivMap n H).symm y` gives `y.1`. -/
@[simp]
theorem subgroupQuotUpperToQuot_subgroupQuotUpperEquivMap_symm (n : ℕ) (H : Subgroup G)
    (y : ↥(H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n)))) :
    subgroupQuotUpperToQuot n H ((subgroupQuotUpperEquivMap n H).symm y) = y.1 := by
  have h := congrArg Subtype.val ((subgroupQuotUpperEquivMap n H).apply_symm_apply y)
  simpa only [coe_subgroupQuotUpperEquivMap] using h

/-- The well-defined relative $n$-fold iterated commutator map
`(Fin n → ↥H ⧸ (Z_n(G)).subgroupOf H) → (G ⧸ Z_n(G)) → ↥([H, ..., H, ⊤])`. -/
noncomputable def relIteratedCommMap (n : ℕ) (H : Subgroup G) :
    (Fin n → ↥H ⧸ (Subgroup.upperCentralSeries G n).subgroupOf H) →
      (G ⧸ Subgroup.upperCentralSeries G n) →
        ↥(Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : Subgroup G)) :=
  fun f g ↦
    ⟨Group.iteratedElemCommutator n (fun i ↦ ((Quotient.out (f i) : H) : G)) (Quotient.out g),
      Group.iteratedElemCommutator_mem_iteratedCommutator
        (fun i ↦ (Quotient.out (f i)).2) (Subgroup.mem_top _)⟩

/-- Definitional unfolding of `QuotientGroup.relIteratedCommMap`. -/
theorem relIteratedCommMap_def (n : ℕ) (H : Subgroup G) :
    relIteratedCommMap n H = fun f g ↦
      ⟨Group.iteratedElemCommutator n (fun i ↦ ((Quotient.out (f i) : H) : G)) (Quotient.out g),
        Group.iteratedElemCommutator_mem_iteratedCommutator
          (fun i ↦ (Quotient.out (f i)).2) (Subgroup.mem_top _)⟩ := by
  rfl

/-- Evaluating `QuotientGroup.relIteratedCommMap` on coset representatives. -/
@[simp]
theorem relIteratedCommMap_mk (n : ℕ) (H : Subgroup G) (h : Fin n → H) (g : G) :
    relIteratedCommMap n H
        (fun i ↦ (h i : ↥H ⧸ (Subgroup.upperCentralSeries G n).subgroupOf H))
        (g : G ⧸ Subgroup.upperCentralSeries G n) =
      ⟨Group.iteratedElemCommutator n (fun i ↦ (h i : G)) g,
        Group.iteratedElemCommutator_mem_iteratedCommutator
          (fun i ↦ (h i).2) (Subgroup.mem_top g)⟩ := by
  ext
  rw [relIteratedCommMap_def]
  apply Group.iteratedElemCommutator_congr_upperCentralSeries n
  · intro i
    have hq := congrArg (subgroupQuotUpperToQuot n H)
      (Quotient.out_eq (h i : ↥H ⧸ (Subgroup.upperCentralSeries G n).subgroupOf H))
    simpa only [subgroupQuotUpperToQuot_mk] using hq
  · exact Quotient.out_eq (g : G ⧸ Subgroup.upperCentralSeries G n)

/-- Coercion to `G` of `QuotientGroup.relIteratedCommMap` evaluated on coset representatives. -/
theorem coe_relIteratedCommMap_mk (n : ℕ) (H : Subgroup G) (h : Fin n → H) (g : G) :
    (relIteratedCommMap n H
        (fun i ↦ (h i : ↥H ⧸ (Subgroup.upperCentralSeries G n).subgroupOf H))
        (g : G ⧸ Subgroup.upperCentralSeries G n) : G) =
      Group.iteratedElemCommutator n (fun i ↦ (h i : G)) g := by
  rw [relIteratedCommMap_mk]

end QuotientGroup

/-! ### Relative $n$-Isoclinism of Subgroup Pairs -/

namespace Group

/-- A relative $n$-isoclinism between subgroup pairs `(H₁, G₁)` and `(H₂, G₂)`: an isomorphism
`G₁ ⧸ Z_n(G₁) ≃* G₂ ⧸ Z_n(G₂)` mapping `H₁ Z_n(G₁) / Z_n(G₁)` onto `H₂ Z_n(G₂) / Z_n(G₂)`,
together with an isomorphism `[H₁, ..., H₁, G₁] ≃* [H₂, ..., H₂, G₂]` intertwining the $n$-fold
relative commutator maps. -/
@[ext]
structure RelNIsoclinism (n : ℕ) {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) where
  /-- Isomorphism between $n$-th upper central quotients. -/
  quotUpperEquiv : G₁ ⧸ Subgroup.upperCentralSeries G₁ n ≃* G₂ ⧸ Subgroup.upperCentralSeries G₂ n
  /-- `quotUpperEquiv` maps the image of `H₁` onto the image of `H₂`. -/
  map_subgroup :
    (H₁.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n))).map
        quotUpperEquiv.toMonoidHom =
      H₂.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₂ n))
  /-- Isomorphism between $n$-fold relative iterated commutator subgroups. -/
  relCommEquiv :
    ↥(Subgroup.iteratedCommutator n (fun _ ↦ H₁) (⊤ : Subgroup G₁)) ≃*
      ↥(Subgroup.iteratedCommutator n (fun _ ↦ H₂) (⊤ : Subgroup G₂))
  /-- Elementwise compatibility with the $n$-fold iterated commutator. -/
  comm_diag :
    ∀ (f : Fin n → H₁) (g₁ : G₁) (k : Fin n → H₂) (g₂ : G₂),
      (∀ i, quotUpperEquiv ((f i : G₁) : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) =
        ((k i : G₂) : G₂ ⧸ Subgroup.upperCentralSeries G₂ n)) →
      quotUpperEquiv (g₁ : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) =
        (g₂ : G₂ ⧸ Subgroup.upperCentralSeries G₂ n) →
      (relCommEquiv
        ⟨Group.iteratedElemCommutator n (fun i ↦ (f i : G₁)) g₁,
          Group.iteratedElemCommutator_mem_iteratedCommutator
            (fun i ↦ (f i).2) (Subgroup.mem_top g₁)⟩ : G₂) =
        Group.iteratedElemCommutator n (fun i ↦ (k i : G₂)) g₂

/-- Two subgroup pairs `(H₁, G₁)` and `(H₂, G₂)` are relatively $n$-isoclinic if there exists a
`RelNIsoclinism n H₁ H₂`. -/
def IsRelNIsoclinic (n : ℕ) {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) : Prop :=
  Nonempty (RelNIsoclinism n H₁ H₂)

/-- Definitional unfolding of `Group.IsRelNIsoclinic`. -/
theorem isRelNIsoclinic_def (n : ℕ) {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    IsRelNIsoclinic n H₁ H₂ = Nonempty (RelNIsoclinism n H₁ H₂) := by
  rfl

/-- Characterization of `Group.IsRelNIsoclinic` as nonemptiness of `Group.RelNIsoclinism`. -/
@[simp]
theorem isRelNIsoclinic_iff (n : ℕ) {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    IsRelNIsoclinic n H₁ H₂ ↔ Nonempty (RelNIsoclinism n H₁ H₂) := by
  rfl

namespace RelNIsoclinism

section Diagram

variable {n : ℕ} {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
  {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}

/-- The isomorphism `H₁ ⧸ (Z_n(G₁)).subgroupOf H₁ ≃* H₂ ⧸ (Z_n(G₂)).subgroupOf H₂` induced by
restricting `e.quotUpperEquiv`. -/
noncomputable def subgroupQuotEquiv (e : RelNIsoclinism n H₁ H₂) :
    ↥H₁ ⧸ (Subgroup.upperCentralSeries G₁ n).subgroupOf H₁ ≃*
      ↥H₂ ⧸ (Subgroup.upperCentralSeries G₂ n).subgroupOf H₂ :=
  (((QuotientGroup.subgroupQuotUpperEquivMap n H₁).trans
    (e.quotUpperEquiv.subgroupMap
      (H₁.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n))))).trans
    (MulEquiv.subgroupCongr e.map_subgroup)).trans
    (QuotientGroup.subgroupQuotUpperEquivMap n H₂).symm

/-- `e.subgroupQuotEquiv` commutes with the canonical inclusions into `Gᵢ ⧸ Z_n(Gᵢ)`. -/
theorem subgroupQuotUpperToQuot_subgroupQuotEquiv (e : RelNIsoclinism n H₁ H₂)
    (x : ↥H₁ ⧸ (Subgroup.upperCentralSeries G₁ n).subgroupOf H₁) :
    QuotientGroup.subgroupQuotUpperToQuot n H₂ (e.subgroupQuotEquiv x) =
      e.quotUpperEquiv (QuotientGroup.subgroupQuotUpperToQuot n H₁ x) := by
  simp only [subgroupQuotEquiv, MulEquiv.trans_apply,
    QuotientGroup.subgroupQuotUpperToQuot_subgroupQuotUpperEquivMap_symm]
  rw [← QuotientGroup.coe_subgroupQuotUpperEquivMap]
  rfl

/-- Diagram compatibility of a relative $n$-isoclinism with `QuotientGroup.relIteratedCommMap`. -/
theorem relIteratedCommMap_comp (e : RelNIsoclinism n H₁ H₂)
    (f : Fin n → ↥H₁ ⧸ (Subgroup.upperCentralSeries G₁ n).subgroupOf H₁)
    (g : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) :
    e.relCommEquiv (QuotientGroup.relIteratedCommMap n H₁ f g) =
      QuotientGroup.relIteratedCommMap n H₂ (fun i ↦ e.subgroupQuotEquiv (f i))
        (e.quotUpperEquiv g) := by
  choose f' hf' using fun i ↦ QuotientGroup.mk_surjective (f i)
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective g
  choose k hk using fun i ↦ QuotientGroup.mk_surjective (e.subgroupQuotEquiv (f i))
  obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective
    (e.quotUpperEquiv (g₁ : G₁ ⧸ Subgroup.upperCentralSeries G₁ n))
  have hf_eq : f = fun i ↦ (f' i : ↥H₁ ⧸ (Subgroup.upperCentralSeries G₁ n).subgroupOf H₁) :=
    funext fun i ↦ (hf' i).symm
  have hk_eq : (fun i ↦ e.subgroupQuotEquiv (f i)) =
      fun i ↦ (k i : ↥H₂ ⧸ (Subgroup.upperCentralSeries G₂ n).subgroupOf H₂) :=
    funext fun i ↦ (hk i).symm
  rw [hk_eq, ← hg₂, QuotientGroup.relIteratedCommMap_mk, hf_eq,
    QuotientGroup.relIteratedCommMap_mk]
  apply Subtype.ext
  refine e.comm_diag f' g₁ k g₂ (fun i ↦ ?_) hg₂.symm
  have hsub := e.subgroupQuotUpperToQuot_subgroupQuotEquiv (f i)
  rw [← hk i, ← hf' i, QuotientGroup.subgroupQuotUpperToQuot_mk,
    QuotientGroup.subgroupQuotUpperToQuot_mk] at hsub
  exact hsub.symm

/-- Construct a `RelNIsoclinism` from isomorphisms on `Gᵢ ⧸ Z_n(Gᵢ)`,
`Hᵢ ⧸ (Z_n(Gᵢ)).subgroupOf Hᵢ`, and `[Hᵢ, ..., Hᵢ, Gᵢ]` satisfying the inclusion compatibility
and the `QuotientGroup.relIteratedCommMap` diagram. -/
def ofDiagram
    (quotUpperEquiv :
      G₁ ⧸ Subgroup.upperCentralSeries G₁ n ≃* G₂ ⧸ Subgroup.upperCentralSeries G₂ n)
    (subgroupQuotEquiv :
      ↥H₁ ⧸ (Subgroup.upperCentralSeries G₁ n).subgroupOf H₁ ≃*
        ↥H₂ ⧸ (Subgroup.upperCentralSeries G₂ n).subgroupOf H₂)
    (relCommEquiv :
      ↥(Subgroup.iteratedCommutator n (fun _ ↦ H₁) (⊤ : Subgroup G₁)) ≃*
        ↥(Subgroup.iteratedCommutator n (fun _ ↦ H₂) (⊤ : Subgroup G₂)))
    (hcompat :
      ∀ x : ↥H₁ ⧸ (Subgroup.upperCentralSeries G₁ n).subgroupOf H₁,
        QuotientGroup.subgroupQuotUpperToQuot n H₂ (subgroupQuotEquiv x) =
          quotUpperEquiv (QuotientGroup.subgroupQuotUpperToQuot n H₁ x))
    (hdiag :
      ∀ (f : Fin n → ↥H₁ ⧸ (Subgroup.upperCentralSeries G₁ n).subgroupOf H₁)
        (g : G₁ ⧸ Subgroup.upperCentralSeries G₁ n),
        relCommEquiv (QuotientGroup.relIteratedCommMap n H₁ f g) =
          QuotientGroup.relIteratedCommMap n H₂ (fun i ↦ subgroupQuotEquiv (f i))
            (quotUpperEquiv g)) :
    RelNIsoclinism n H₁ H₂ where
  quotUpperEquiv := quotUpperEquiv
  map_subgroup := by
    rw [← QuotientGroup.range_subgroupQuotUpperToQuot n H₁,
      ← QuotientGroup.range_subgroupQuotUpperToQuot n H₂]
    ext q
    simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨subgroupQuotEquiv x, hcompat x⟩
    · rintro ⟨y, rfl⟩
      refine ⟨QuotientGroup.subgroupQuotUpperToQuot n H₁ (subgroupQuotEquiv.symm y),
        ⟨subgroupQuotEquiv.symm y, rfl⟩, ?_⟩
      rw [← hcompat, MulEquiv.apply_symm_apply]
  relCommEquiv := relCommEquiv
  comm_diag f g₁ k g₂ hf hg := by
    have hsub : ∀ i,
        subgroupQuotEquiv (f i : ↥H₁ ⧸ (Subgroup.upperCentralSeries G₁ n).subgroupOf H₁) =
          (k i : ↥H₂ ⧸ (Subgroup.upperCentralSeries G₂ n).subgroupOf H₂) := fun i ↦ by
      apply QuotientGroup.subgroupQuotUpperToQuot_injective n H₂
      rw [hcompat, QuotientGroup.subgroupQuotUpperToQuot_mk,
        QuotientGroup.subgroupQuotUpperToQuot_mk, hf i]
    have h := congrArg Subtype.val
      (hdiag (fun i ↦ (f i : ↥H₁ ⧸ (Subgroup.upperCentralSeries G₁ n).subgroupOf H₁))
        (g₁ : G₁ ⧸ Subgroup.upperCentralSeries G₁ n))
    rw [QuotientGroup.relIteratedCommMap_mk, funext hsub, hg,
      QuotientGroup.coe_relIteratedCommMap_mk] at h
    exact h

end Diagram

/-! ### Equivalence Relation and Isomorphism Invariance -/

section EquivRel

variable {G₁ : Type u} {G₂ : Type v} {G₃ : Type w} [Group G₁] [Group G₂] [Group G₃]

/-- Identity relative $n$-isoclinism on a subgroup pair `(H, G₁)`. -/
def refl (n : ℕ) (H : Subgroup G₁) : RelNIsoclinism n H H where
  quotUpperEquiv := MulEquiv.refl _
  map_subgroup := Subgroup.map_id _
  relCommEquiv := MulEquiv.refl _
  comm_diag _ _ _ _ hf hg := Group.iteratedElemCommutator_congr_upperCentralSeries n hf hg

/-- The upper-central-quotient component of `RelNIsoclinism.refl` is the identity. -/
@[simp]
theorem refl_quotUpperEquiv (n : ℕ) (H : Subgroup G₁) :
    (refl n H).quotUpperEquiv = MulEquiv.refl _ := by
  rfl

/-- The relative-commutator component of `RelNIsoclinism.refl` is the identity. -/
@[simp]
theorem refl_relCommEquiv (n : ℕ) (H : Subgroup G₁) :
    (refl n H).relCommEquiv = MulEquiv.refl _ := by
  rfl

/-- The induced subgroup-quotient isomorphism of `RelNIsoclinism.refl` is the identity. -/
@[simp]
theorem refl_subgroupQuotEquiv (n : ℕ) (H : Subgroup G₁) :
    (refl n H).subgroupQuotEquiv = MulEquiv.refl _ := by
  ext x
  apply QuotientGroup.subgroupQuotUpperToQuot_injective n H
  rw [subgroupQuotUpperToQuot_subgroupQuotEquiv]
  rfl

variable {n : ℕ} {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {H₃ : Subgroup G₃}

/-- Inverse of a relative $n$-isoclinism. -/
def symm (e : RelNIsoclinism n H₁ H₂) : RelNIsoclinism n H₂ H₁ where
  quotUpperEquiv := e.quotUpperEquiv.symm
  map_subgroup := by
    rw [← e.map_subgroup, Subgroup.map_map]
    have hcomp :
        e.quotUpperEquiv.symm.toMonoidHom.comp e.quotUpperEquiv.toMonoidHom = MonoidHom.id _ := by
      ext x; exact e.quotUpperEquiv.symm_apply_apply x
    rw [hcomp, Subgroup.map_id]
  relCommEquiv := e.relCommEquiv.symm
  comm_diag f g₂ k g₁ hf hg := by
    have hf' : ∀ i, e.quotUpperEquiv ((k i : G₁) : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) =
        ((f i : G₂) : G₂ ⧸ Subgroup.upperCentralSeries G₂ n) := fun i ↦ by
      rw [← hf i, MulEquiv.apply_symm_apply]
    have hg' : e.quotUpperEquiv (g₁ : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) =
        (g₂ : G₂ ⧸ Subgroup.upperCentralSeries G₂ n) := by
      rw [← hg, MulEquiv.apply_symm_apply]
    have hsub :
        e.relCommEquiv
            ⟨Group.iteratedElemCommutator n (fun i ↦ (k i : G₁)) g₁,
              Group.iteratedElemCommutator_mem_iteratedCommutator
                (fun i ↦ (k i).2) (Subgroup.mem_top g₁)⟩ =
          ⟨Group.iteratedElemCommutator n (fun i ↦ (f i : G₂)) g₂,
            Group.iteratedElemCommutator_mem_iteratedCommutator
              (fun i ↦ (f i).2) (Subgroup.mem_top g₂)⟩ :=
      Subtype.ext (e.comm_diag k g₁ f g₂ hf' hg')
    have hinv := congrArg e.relCommEquiv.symm hsub
    rw [MulEquiv.symm_apply_apply] at hinv
    exact congrArg Subtype.val hinv.symm

/-- The upper-central-quotient component of `RelNIsoclinism.symm` is the inverse isomorphism. -/
@[simp]
theorem symm_quotUpperEquiv (e : RelNIsoclinism n H₁ H₂) :
    e.symm.quotUpperEquiv = e.quotUpperEquiv.symm := by
  rfl

/-- The relative-commutator component of `RelNIsoclinism.symm` is the inverse isomorphism. -/
@[simp]
theorem symm_relCommEquiv (e : RelNIsoclinism n H₁ H₂) :
    e.symm.relCommEquiv = e.relCommEquiv.symm := by
  rfl

/-- The induced subgroup-quotient isomorphism of `RelNIsoclinism.symm` is the inverse. -/
@[simp]
theorem symm_subgroupQuotEquiv (e : RelNIsoclinism n H₁ H₂) :
    e.symm.subgroupQuotEquiv = e.subgroupQuotEquiv.symm := by
  ext x
  apply QuotientGroup.subgroupQuotUpperToQuot_injective n H₁
  rw [subgroupQuotUpperToQuot_subgroupQuotEquiv, symm_quotUpperEquiv]
  apply e.quotUpperEquiv.injective
  rw [MulEquiv.apply_symm_apply, ← subgroupQuotUpperToQuot_subgroupQuotEquiv,
    MulEquiv.apply_symm_apply]

/-- Composition of two relative $n$-isoclinisms. -/
def trans (e₁ : RelNIsoclinism n H₁ H₂) (e₂ : RelNIsoclinism n H₂ H₃) :
    RelNIsoclinism n H₁ H₃ where
  quotUpperEquiv := e₁.quotUpperEquiv.trans e₂.quotUpperEquiv
  map_subgroup := by
    have hcomp :
        (e₁.quotUpperEquiv.trans e₂.quotUpperEquiv).toMonoidHom =
          e₂.quotUpperEquiv.toMonoidHom.comp e₁.quotUpperEquiv.toMonoidHom := rfl
    rw [hcomp, ← Subgroup.map_map, e₁.map_subgroup, e₂.map_subgroup]
  relCommEquiv := e₁.relCommEquiv.trans e₂.relCommEquiv
  comm_diag f g₁ k g₃ hf hg := by
    have hmid : ∀ i, ∃ h₂ : H₂,
        e₁.quotUpperEquiv ((f i : G₁) : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) =
          ((h₂ : G₂) : G₂ ⧸ Subgroup.upperCentralSeries G₂ n) := fun i ↦ by
      have hmem : e₁.quotUpperEquiv ((f i : G₁) : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) ∈
          H₂.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₂ n)) := by
        rw [← e₁.map_subgroup]
        exact Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ (f i).2)
      rcases Subgroup.mem_map.mp hmem with ⟨x, hx, hxq⟩
      exact ⟨⟨x, hx⟩, hxq.symm⟩
    choose m hm using hmid
    obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective
      (e₁.quotUpperEquiv (g₁ : G₁ ⧸ Subgroup.upperCentralSeries G₁ n))
    have h1 :
        e₁.relCommEquiv
            ⟨Group.iteratedElemCommutator n (fun i ↦ (f i : G₁)) g₁,
              Group.iteratedElemCommutator_mem_iteratedCommutator
                (fun i ↦ (f i).2) (Subgroup.mem_top g₁)⟩ =
          ⟨Group.iteratedElemCommutator n (fun i ↦ (m i : G₂)) g₂,
            Group.iteratedElemCommutator_mem_iteratedCommutator
              (fun i ↦ (m i).2) (Subgroup.mem_top g₂)⟩ :=
      Subtype.ext (e₁.comm_diag f g₁ m g₂ hm hg₂.symm)
    simp only [MulEquiv.trans_apply, h1]
    exact e₂.comm_diag m g₂ k g₃ (fun i ↦ (hm i) ▸ hf i) (hg₂ ▸ hg)

/-- The upper-central-quotient component of `RelNIsoclinism.trans` is the composite. -/
@[simp]
theorem trans_quotUpperEquiv (e₁ : RelNIsoclinism n H₁ H₂) (e₂ : RelNIsoclinism n H₂ H₃) :
    (e₁.trans e₂).quotUpperEquiv = e₁.quotUpperEquiv.trans e₂.quotUpperEquiv := by
  rfl

/-- The relative-commutator component of `RelNIsoclinism.trans` is the composite. -/
@[simp]
theorem trans_relCommEquiv (e₁ : RelNIsoclinism n H₁ H₂) (e₂ : RelNIsoclinism n H₂ H₃) :
    (e₁.trans e₂).relCommEquiv = e₁.relCommEquiv.trans e₂.relCommEquiv := by
  rfl

/-- The induced subgroup-quotient isomorphism of `RelNIsoclinism.trans` is the composite. -/
@[simp]
theorem trans_subgroupQuotEquiv (e₁ : RelNIsoclinism n H₁ H₂) (e₂ : RelNIsoclinism n H₂ H₃) :
    (e₁.trans e₂).subgroupQuotEquiv = e₁.subgroupQuotEquiv.trans e₂.subgroupQuotEquiv := by
  ext x
  apply QuotientGroup.subgroupQuotUpperToQuot_injective n H₃
  rw [subgroupQuotUpperToQuot_subgroupQuotEquiv, trans_quotUpperEquiv, MulEquiv.trans_apply,
    MulEquiv.trans_apply, subgroupQuotUpperToQuot_subgroupQuotEquiv,
    subgroupQuotUpperToQuot_subgroupQuotEquiv]

/-- Every group isomorphism mapping `H₁` onto `H₂` induces a relative $n$-isoclinism. -/
def ofMulEquiv (n : ℕ) (e : G₁ ≃* G₂) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (hH : H₁.map (e : G₁ →* G₂) = H₂) : RelNIsoclinism n H₁ H₂ where
  quotUpperEquiv :=
    QuotientGroup.congr (Subgroup.upperCentralSeries G₁ n) (Subgroup.upperCentralSeries G₂ n) e
      (Subgroup.map_upperCentralSeries_mulEquiv e n)
  map_subgroup := by
    ext q
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨e h, hH ▸ Subgroup.mem_map_of_mem _ hh, rfl⟩
    · rintro ⟨h₂, hh₂, rfl⟩
      rw [← hH, Subgroup.mem_map] at hh₂
      rcases hh₂ with ⟨h₁, hh₁, rfl⟩
      exact ⟨(h₁ : G₁ ⧸ Subgroup.upperCentralSeries G₁ n), ⟨h₁, hh₁, rfl⟩, rfl⟩
  relCommEquiv :=
    (e.subgroupMap (Subgroup.iteratedCommutator n (fun _ ↦ H₁) (⊤ : Subgroup G₁))).trans
      (MulEquiv.subgroupCongr (by
        rw [Subgroup.map_iteratedCommutator, ← MonoidHom.range_eq_map,
          MonoidHom.range_eq_top.mpr e.surjective]
        simp only [hH]))
  comm_diag f g₁ k g₂ hf hg := by
    change e (Group.iteratedElemCommutator n (fun i ↦ (f i : G₁)) g₁) = _
    rw [MonoidHom.map_iteratedElemCommutator]
    exact Group.iteratedElemCommutator_congr_upperCentralSeries n hf hg

end EquivRel

end RelNIsoclinism

namespace IsRelNIsoclinic

variable {G₁ : Type u} {G₂ : Type v} {G₃ : Type w} [Group G₁] [Group G₂] [Group G₃]

/-- Reflexivity of `Group.IsRelNIsoclinic`. -/
theorem refl (n : ℕ) (H : Subgroup G₁) : IsRelNIsoclinic n H H :=
  ⟨RelNIsoclinism.refl n H⟩

variable {n : ℕ} {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {H₃ : Subgroup G₃}

/-- Symmetry of `Group.IsRelNIsoclinic`. -/
theorem symm (h : IsRelNIsoclinic n H₁ H₂) : IsRelNIsoclinic n H₂ H₁ :=
  h.map RelNIsoclinism.symm

/-- Transitivity of `Group.IsRelNIsoclinic`. -/
theorem trans (h₁ : IsRelNIsoclinic n H₁ H₂) (h₂ : IsRelNIsoclinic n H₂ H₃) :
    IsRelNIsoclinic n H₁ H₃ :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- Group isomorphisms preserving distinguished subgroups induce relative $n$-isoclinisms. -/
theorem of_mulEquiv (n : ℕ) (e : G₁ ≃* G₂) (hH : H₁.map (e : G₁ →* G₂) = H₂) :
    IsRelNIsoclinic n H₁ H₂ :=
  ⟨RelNIsoclinism.ofMulEquiv n e hH⟩

end IsRelNIsoclinic

/-! ### Specialization to Top Subgroups (`NIsoclinism`) -/

section TopSpecialization

variable (n : ℕ) (G₁ : Type u) (G₂ : Type v) [Group G₁] [Group G₂]

/-- Canonical identification of `RelNIsoclinism n ⊤ ⊤` with `NIsoclinism n G₁ G₂`. -/
def relNIsoclinismTopEquivNIsoclinism :
    RelNIsoclinism n (⊤ : Subgroup G₁) (⊤ : Subgroup G₂) ≃ NIsoclinism n G₁ G₂ where
  toFun e :=
    { quotUpperEquiv := e.quotUpperEquiv
      lowerCentralEquiv :=
        ((MulEquiv.subgroupCongr
            (Subgroup.iteratedCommutator_const_self_eq_lowerCentralSeries
              (⊤ : Subgroup G₁) n)).symm.trans
          e.relCommEquiv).trans
          (MulEquiv.subgroupCongr
            (Subgroup.iteratedCommutator_const_self_eq_lowerCentralSeries (⊤ : Subgroup G₂) n))
      comm_diag f := by
        choose f' hf' using fun i ↦ QuotientGroup.mk_surjective (f i)
        choose k' hk' using fun i ↦ QuotientGroup.mk_surjective (e.quotUpperEquiv (f i))
        have hf : f = fun i ↦ (f' i : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) :=
          funext fun i ↦ (hf' i).symm
        have hk : (fun i ↦ e.quotUpperEquiv (f i)) =
            fun i ↦ (k' i : G₂ ⧸ Subgroup.upperCentralSeries G₂ n) :=
          funext fun i ↦ (hk' i).symm
        rw [hf, QuotientGroup.iteratedCommMap_mk, ← hf, hk, QuotientGroup.iteratedCommMap_mk]
        apply Subtype.ext
        have hsnoc₁ : Group.leftIteratedComm n f' =
            Group.iteratedElemCommutator n (fun i ↦ f' i.castSucc) (f' (Fin.last n)) := by
          rw [Group.iteratedElemCommutator_eq_leftIteratedComm_snoc]
          congr 1; ext i; cases i using Fin.lastCases <;> simp
        have hsnoc₂ : Group.leftIteratedComm n k' =
            Group.iteratedElemCommutator n (fun i ↦ k' i.castSucc) (k' (Fin.last n)) := by
          rw [Group.iteratedElemCommutator_eq_leftIteratedComm_snoc]
          congr 1; ext i; cases i using Fin.lastCases <;> simp
        have hstep := e.comm_diag (fun i ↦ ⟨f' i.castSucc, Subgroup.mem_top _⟩) (f' (Fin.last n))
          (fun i ↦ ⟨k' i.castSucc, Subgroup.mem_top _⟩) (k' (Fin.last n))
          (fun i ↦ by rw [hf' i.castSucc, hk' i.castSucc])
          (by rw [hf' (Fin.last n), hk' (Fin.last n)])
        have hval :
            ((((MulEquiv.subgroupCongr
                (Subgroup.iteratedCommutator_const_self_eq_lowerCentralSeries
                  (⊤ : Subgroup G₁) n)).symm.trans e.relCommEquiv).trans
              (MulEquiv.subgroupCongr
                (Subgroup.iteratedCommutator_const_self_eq_lowerCentralSeries
                  (⊤ : Subgroup G₂) n)))
              ⟨Group.leftIteratedComm n f', Group.leftIteratedComm_mem_lowerCentralSeries n f'⟩ :
                G₂) =
              (e.relCommEquiv
                ⟨Group.iteratedElemCommutator n (fun i ↦ f' i.castSucc) (f' (Fin.last n)),
                  Group.iteratedElemCommutator_mem_iteratedCommutator
                    (fun _ ↦ Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : G₂) := by
          simp only [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
          refine congrArg (fun x ↦ (e.relCommEquiv x : G₂)) (Subtype.ext ?_)
          simpa only [MulEquiv.subgroupCongr_symm_apply] using hsnoc₁
        simpa only [hval, hstep] using hsnoc₂.symm }
  invFun e :=
    { quotUpperEquiv := e.quotUpperEquiv
      map_subgroup := by
        have h1 : (⊤ : Subgroup G₁).map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n)) =
            ⊤ := by
          rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr QuotientGroup.mk_surjective]
        have h2 : (⊤ : Subgroup G₂).map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₂ n)) =
            ⊤ := by
          rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr QuotientGroup.mk_surjective]
        rw [h1, h2, ← MonoidHom.range_eq_map,
          MonoidHom.range_eq_top.mpr e.quotUpperEquiv.surjective]
      relCommEquiv :=
        ((MulEquiv.subgroupCongr
            (Subgroup.iteratedCommutator_const_self_eq_lowerCentralSeries
              (⊤ : Subgroup G₁) n)).trans
          e.lowerCentralEquiv).trans
          (MulEquiv.subgroupCongr
            (Subgroup.iteratedCommutator_const_self_eq_lowerCentralSeries
              (⊤ : Subgroup G₂) n)).symm
      comm_diag f g₁ k g₂ hf hg := by
        have hstep := e.coe_lowerCentralEquiv_leftIteratedComm
          (Fin.snoc (fun i ↦ (f i : G₁)) g₁) (Fin.snoc (fun i ↦ (k i : G₂)) g₂) fun i ↦ by
            cases i using Fin.lastCases with
            | last => simpa using hg
            | cast j => simpa using hf j
        have hval :
            ((((MulEquiv.subgroupCongr
                (Subgroup.iteratedCommutator_const_self_eq_lowerCentralSeries
                  (⊤ : Subgroup G₁) n)).trans e.lowerCentralEquiv).trans
              (MulEquiv.subgroupCongr
                (Subgroup.iteratedCommutator_const_self_eq_lowerCentralSeries
                  (⊤ : Subgroup G₂) n)).symm)
              ⟨Group.iteratedElemCommutator n (fun i ↦ (f i : G₁)) g₁,
                Group.iteratedElemCommutator_mem_iteratedCommutator
                  (fun i ↦ (f i).2) (Subgroup.mem_top g₁)⟩ : G₂) =
              (e.lowerCentralEquiv
                ⟨Group.leftIteratedComm n (Fin.snoc (fun i ↦ (f i : G₁)) g₁),
                  Group.leftIteratedComm_mem_lowerCentralSeries n _⟩ : G₂) := by
          simp only [MulEquiv.trans_apply, MulEquiv.subgroupCongr_symm_apply]
          refine congrArg (fun x ↦ (e.lowerCentralEquiv x : G₂)) (Subtype.ext ?_)
          simpa only [MulEquiv.subgroupCongr_apply] using
            Group.iteratedElemCommutator_eq_leftIteratedComm_snoc n (fun i ↦ (f i : G₁)) g₁
        rw [hval, hstep, ← Group.iteratedElemCommutator_eq_leftIteratedComm_snoc] }
  left_inv e := by
    ext x
    · rfl
    · simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  right_inv e := by
    ext x
    · rfl
    · simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

/-- Relative $n$-isoclinism at `⊤` coincides with Bioch--Hekster $n$-isoclinism. -/
theorem isRelNIsoclinic_top_iff_isNIsoclinic :
    IsRelNIsoclinic n (⊤ : Subgroup G₁) (⊤ : Subgroup G₂) ↔ IsNIsoclinic n G₁ G₂ := by
  rw [isRelNIsoclinic_iff, isNIsoclinic_iff]
  exact (relNIsoclinismTopEquivNIsoclinism n G₁ G₂).nonempty_congr

end TopSpecialization

/-! ### Normality Invariance and Upper Central Series Absorption -/

section Invariants

variable {n : ℕ} {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
  {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}

/-- For a normal subgroup `N`, `H ⊔ N` is normal in `G` iff `H.map (mk' N)` is normal in `G ⧸ N`.
-/
private lemma normal_sup_iff_normal_map_mk' {G : Type u} [Group G] (H N : Subgroup G) [N.Normal] :
    (H ⊔ N).Normal ↔ (H.map (QuotientGroup.mk' N)).Normal := by
  constructor
  · intro hnorm
    have hmap : H.map (QuotientGroup.mk' N) = (H ⊔ N).map (QuotientGroup.mk' N) := by
      rw [Subgroup.map_sup]
      have hN : N.map (QuotientGroup.mk' N) = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        exact (QuotientGroup.eq_one_iff x).mpr hx
      rw [hN, sup_bot_eq]
    rw [hmap]
    exact hnorm.map (QuotientGroup.mk' N) QuotientGroup.mk_surjective
  · intro hnorm
    have hcomap : (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H ⊔ N := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
    rw [← hcomap]
    exact hnorm.comap (QuotientGroup.mk' N)

/-- Relative $n$-isoclinism preserves normality of `H ⊔ Z_n(G)`. -/
theorem RelNIsoclinism.normal_sup_upperCentralSeries_iff (e : RelNIsoclinism n H₁ H₂) :
    (H₁ ⊔ Subgroup.upperCentralSeries G₁ n).Normal ↔
      (H₂ ⊔ Subgroup.upperCentralSeries G₂ n).Normal := by
  rw [normal_sup_iff_normal_map_mk', normal_sup_iff_normal_map_mk', ← e.map_subgroup]
  constructor
  · intro h
    exact h.map e.quotUpperEquiv.toMonoidHom e.quotUpperEquiv.surjective
  · intro h
    have hcomap :
        ((H₁.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n))).map
            e.quotUpperEquiv.toMonoidHom).comap e.quotUpperEquiv.toMonoidHom =
          H₁.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n)) := by
      rw [Subgroup.comap_map_eq_self_of_injective e.quotUpperEquiv.injective]
    rw [← hcomap]
    exact h.comap e.quotUpperEquiv.toMonoidHom

/-- Relative $n$-isoclinism preserves normality of `H ⊔ Z_n(G)` (propositional form). -/
theorem IsRelNIsoclinic.normal_sup_upperCentralSeries_iff (h : IsRelNIsoclinic n H₁ H₂) :
    (H₁ ⊔ Subgroup.upperCentralSeries G₁ n).Normal ↔
      (H₂ ⊔ Subgroup.upperCentralSeries G₂ n).Normal :=
  h.elim fun e ↦ e.normal_sup_upperCentralSeries_iff

/-- If `(H₁, G₁)` is relatively $1$-isoclinic to `(H₂, G₂)` and `H₂` is normal in `G₂`, then
`H₁ ⊔ Z(G₁)` is normal in `G₁`. -/
theorem IsRelNIsoclinic.normal_sup_center_of_normal (h : IsRelNIsoclinic 1 H₁ H₂) [H₂.Normal] :
    (H₁ ⊔ Subgroup.center G₁).Normal := by
  rw [← Subgroup.upperCentralSeries_one]
  refine h.normal_sup_upperCentralSeries_iff.mpr ?_
  rw [Subgroup.upperCentralSeries_one]
  infer_instance

/-- Adding `Z_n(G)` to `H` does not change `[H, ..., H, ⊤]`. -/
private lemma iteratedCommutator_sup_upperCentralSeries_eq (n : ℕ) (H : Subgroup G₁) :
    Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : Subgroup G₁) =
      Subgroup.iteratedCommutator n (fun _ ↦ H ⊔ Subgroup.upperCentralSeries G₁ n)
        (⊤ : Subgroup G₁) := by
  rw [Subgroup.iteratedCommutator_const_top_eq_closure,
    Subgroup.iteratedCommutator_const_top_eq_closure]
  apply le_antisymm
  · refine Subgroup.closure_mono ?_
    rintro _ ⟨f, g, rfl⟩
    exact ⟨fun i ↦ ⟨(f i : G₁), Subgroup.mem_sup_left (f i).2⟩, g, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨f, g, rfl⟩
    have hmap : (H ⊔ Subgroup.upperCentralSeries G₁ n).map
        (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n)) =
        H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n)) := by
      rw [Subgroup.map_sup]
      have hZ : (Subgroup.upperCentralSeries G₁ n).map
          (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n)) = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        exact (QuotientGroup.eq_one_iff x).mpr hx
      rw [hZ, sup_bot_eq]
    have hex : ∀ i, ∃ h : H,
        ((f i : G₁) : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) =
          ((h : G₁) : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) := fun i ↦ by
      have hmem : ((f i : G₁) : G₁ ⧸ Subgroup.upperCentralSeries G₁ n) ∈
          H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n)) := by
        rw [← hmap]
        exact Subgroup.mem_map_of_mem _ (f i).2
      rcases Subgroup.mem_map.mp hmem with ⟨x, hx, hxq⟩
      exact ⟨⟨x, hx⟩, hxq.symm⟩
    choose h hh using hex
    rw [Group.iteratedElemCommutator_congr_upperCentralSeries n hh rfl]
    exact Subgroup.subset_closure ⟨h, g, rfl⟩

/-- Every subgroup pair `(H, G₁)` is canonically relatively $n$-isoclinic to `(H ⊔ Z_n(G₁), G₁)`.
-/
def RelNIsoclinism.supUpperCentralSeriesLeft (n : ℕ) (H : Subgroup G₁) :
    RelNIsoclinism n H (H ⊔ Subgroup.upperCentralSeries G₁ n) where
  quotUpperEquiv := MulEquiv.refl _
  map_subgroup := by
    have hid : (MulEquiv.refl (G₁ ⧸ Subgroup.upperCentralSeries G₁ n)).toMonoidHom =
        MonoidHom.id _ := rfl
    rw [hid, Subgroup.map_id, Subgroup.map_sup]
    have hZ : (Subgroup.upperCentralSeries G₁ n).map
        (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n)) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq_one_iff x).mpr hx
    rw [hZ, sup_bot_eq]
  relCommEquiv := MulEquiv.subgroupCongr (iteratedCommutator_sup_upperCentralSeries_eq n H)
  comm_diag _ _ _ _ hf hg :=
    Group.iteratedElemCommutator_congr_upperCentralSeries n hf hg

/-- Propositional form of `RelNIsoclinism.supUpperCentralSeriesLeft`. -/
theorem IsRelNIsoclinic.sup_upperCentralSeries_left (n : ℕ) (H : Subgroup G₁) :
    IsRelNIsoclinic n H (H ⊔ Subgroup.upperCentralSeries G₁ n) :=
  ⟨RelNIsoclinism.supUpperCentralSeriesLeft n H⟩

/-- A left-normed commutator of `1`s is `1`. -/
private lemma leftIteratedComm_ones {G : Type u} [Group G] :
    ∀ m : ℕ, Group.leftIteratedComm m (fun _ : Fin (m + 1) ↦ (1 : G)) = 1
  | 0 => Group.leftIteratedComm_zero _
  | m + 1 => by
      rw [Group.leftIteratedComm_succ]
      change ⁅Group.leftIteratedComm m (fun _ : Fin (m + 1) ↦ (1 : G)), 1⁆ = 1
      rw [leftIteratedComm_ones m, commutatorElement_one_left]

/-- For `n = m + 1` and `H ≤ Z_{m+1}(G)`, the relative commutator `[H, ..., H, ⊤]` is trivial. -/
private lemma iteratedCommutator_succ_eq_bot_of_le_upperCentralSeries {G : Type u} [Group G]
    (m : ℕ) {H : Subgroup G} (hH : H ≤ Subgroup.upperCentralSeries G (m + 1)) :
    Subgroup.iteratedCommutator (m + 1) (fun _ ↦ H) (⊤ : Subgroup G) = ⊥ := by
  rw [Subgroup.iteratedCommutator_const_top_eq_closure, eq_bot_iff, Subgroup.closure_le]
  rintro _ ⟨f, g, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_bot]
  have hf : ∀ i : Fin (m + 1),
      ((f i : G) : G ⧸ Subgroup.upperCentralSeries G (m + 1)) =
        ((1 : G) : G ⧸ Subgroup.upperCentralSeries G (m + 1)) := fun i ↦
    (QuotientGroup.eq_one_iff (f i : G)).mpr (hH (f i).2)
  rw [Group.iteratedElemCommutator_congr_upperCentralSeries (m + 1) hf rfl,
    Group.iteratedElemCommutator_succ, leftIteratedComm_ones m, commutatorElement_one_left]

/-- Any two subgroups `H₁ ≤ Z_n(G₁)` and `H₂ ≤ Z_n(G₂)` are relatively $n$-isoclinic whenever
`G₁ ⧸ Z_n(G₁) ≃* G₂ ⧸ Z_n(G₂)`. -/
def RelNIsoclinism.ofLeUpperCentralSeries {n : ℕ} {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (h₁ : H₁ ≤ Subgroup.upperCentralSeries G₁ n)
    (h₂ : H₂ ≤ Subgroup.upperCentralSeries G₂ n)
    (α : G₁ ⧸ Subgroup.upperCentralSeries G₁ n ≃* G₂ ⧸ Subgroup.upperCentralSeries G₂ n) :
    RelNIsoclinism n H₁ H₂ := by
  have hmap₁ : H₁.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₁ n)) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).mpr (h₁ hx)
  have hmap₂ : H₂.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G₂ n)) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).mpr (h₂ hx)
  cases n with
  | zero =>
      let e₁ : G₁ ≃* G₁ ⧸ Subgroup.upperCentralSeries G₁ 0 :=
        (QuotientGroup.quotientBot (G := G₁)).symm.trans
          (QuotientGroup.quotientMulEquivOfEq (Subgroup.upperCentralSeries_zero (G := G₁)).symm)
      let e₂ : G₂ ⧸ Subgroup.upperCentralSeries G₂ 0 ≃* G₂ :=
        (QuotientGroup.quotientMulEquivOfEq (Subgroup.upperCentralSeries_zero (G := G₂))).trans
          (QuotientGroup.quotientBot (G := G₂))
      let eG : G₁ ≃* G₂ := (e₁.trans α).trans e₂
      refine
        { quotUpperEquiv := α
          map_subgroup := by rw [hmap₁, hmap₂, Subgroup.map_bot]
          relCommEquiv :=
            (MulEquiv.subgroupCongr (Subgroup.iteratedCommutator_zero _ _)).trans
              (((Subgroup.topEquiv.trans eG).trans Subgroup.topEquiv.symm).trans
                (MulEquiv.subgroupCongr (Subgroup.iteratedCommutator_zero _ _)).symm)
          comm_diag := fun f g₁ k g₂ _ hg ↦ ?_ }
      have he₁ : e₁ g₁ = (g₁ : G₁ ⧸ Subgroup.upperCentralSeries G₁ 0) := rfl
      have he₂ : e₂ (g₂ : G₂ ⧸ Subgroup.upperCentralSeries G₂ 0) = g₂ := rfl
      change eG g₁ = g₂
      simp only [eG, MulEquiv.trans_apply, he₁, hg, he₂]
  | succ m =>
      have hbot₁ : Subgroup.iteratedCommutator (m + 1) (fun _ ↦ H₁) (⊤ : Subgroup G₁) = ⊥ :=
        iteratedCommutator_succ_eq_bot_of_le_upperCentralSeries m h₁
      have hbot₂ : Subgroup.iteratedCommutator (m + 1) (fun _ ↦ H₂) (⊤ : Subgroup G₂) = ⊥ :=
        iteratedCommutator_succ_eq_bot_of_le_upperCentralSeries m h₂
      have _ : Subsingleton ↥(Subgroup.iteratedCommutator (m + 1) (fun _ ↦ H₁) (⊤ : Subgroup G₁)) :=
        by rw [hbot₁]; infer_instance
      have _ : Subsingleton ↥(Subgroup.iteratedCommutator (m + 1) (fun _ ↦ H₂) (⊤ : Subgroup G₂)) :=
        by rw [hbot₂]; infer_instance
      refine
        { quotUpperEquiv := α
          map_subgroup := by rw [hmap₁, hmap₂, Subgroup.map_bot]
          relCommEquiv :=
            { toFun := fun _ ↦ 1
              invFun := fun _ ↦ 1
              left_inv := fun _ ↦ Subsingleton.elim _ _
              right_inv := fun _ ↦ Subsingleton.elim _ _
              map_mul' := fun _ _ ↦ (one_mul 1).symm }
          comm_diag := fun f g₁ k g₂ _ _ ↦ ?_ }
      have hmem₂ := Group.iteratedElemCommutator_mem_iteratedCommutator (n := m + 1)
        (L := fun _ ↦ H₂) (K := ⊤) (fun i ↦ (k i).2) (Subgroup.mem_top g₂)
      rw [hbot₂, Subgroup.mem_bot] at hmem₂
      exact hmem₂.symm

/-- Propositional form of `RelNIsoclinism.ofLeUpperCentralSeries`. -/
theorem IsRelNIsoclinic.of_le_upperCentralSeries {n : ℕ} {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (h₁ : H₁ ≤ Subgroup.upperCentralSeries G₁ n)
    (h₂ : H₂ ≤ Subgroup.upperCentralSeries G₂ n)
    (α : G₁ ⧸ Subgroup.upperCentralSeries G₁ n ≃* G₂ ⧸ Subgroup.upperCentralSeries G₂ n) :
    IsRelNIsoclinic n H₁ H₂ :=
  ⟨RelNIsoclinism.ofLeUpperCentralSeries h₁ h₂ α⟩

end Invariants

/-! ### Non-Isoclinic Relatively $1$-Isoclinic Witness -/

section Witness

private lemma mem_center_dihedralFour_iff (g : DihedralGroup 4) :
    g ∈ Subgroup.center (DihedralGroup 4) ↔
      g = DihedralGroup.r 0 ∨ g = DihedralGroup.r 2 := by
  rw [Subgroup.mem_center_iff]; revert g; decide

private lemma mem_commutator_dihedralFour_iff (g : DihedralGroup 4) :
    g ∈ _root_.commutator (DihedralGroup 4) ↔
      g = DihedralGroup.r 0 ∨ g = DihedralGroup.r 2 := by
  constructor
  · intro hg
    have hle : _root_.commutator (DihedralGroup 4) ≤ Subgroup.center (DihedralGroup 4) := by
      rw [← Subgroup.top_lowerCentralSeries_one,
        DihedralGroup.lowerCentralSeries_one_four_eq_zpowers_r_two, Subgroup.zpowers_le]
      exact (mem_center_dihedralFour_iff _).mpr (Or.inr rfl)
    exact (mem_center_dihedralFour_iff g).mp (hle hg)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [show DihedralGroup.r (2 : ZMod 4) =
        ⁅DihedralGroup.r (1 : ZMod 4), DihedralGroup.sr (0 : ZMod 4)⁆ by decide]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma mem_zpowers_diag_r_two_iff (p : DihedralGroup 4 × DihedralGroup 4) :
    p ∈ Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4), DihedralGroup.r (2 : ZMod 4)) ↔
      p = (DihedralGroup.r 0, DihedralGroup.r 0) ∨
        p = (DihedralGroup.r 2, DihedralGroup.r 2) := by
  set z : DihedralGroup 4 × DihedralGroup 4 := (DihedralGroup.r 2, DihedralGroup.r 2)
  have hz2 : z ^ (2 : ℤ) = 1 := by decide
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      have h : z ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by omega, zpow_mul, hz2, one_zpow]
      exact h
    · right
      have h : z ^ (2 * m + 1) = z := by
        rw [zpow_add, zpow_mul, hz2, one_zpow, one_mul, zpow_one]
      exact h
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers z

/-- There exist finite groups `G₁`, `G₂` and subgroups `H₁ ≤ G₁`, `H₂ ≤ G₂` such that `H₁` is
non-central with `[H₁, G₁] ≠ ⊥`, `(H₁, G₁)` and `(H₂, G₂)` are relatively $1$-isoclinic (as are
`(Z(G₁), G₁)` and `(⊥, G₂)`), yet `G₁` and `G₂` are not isoclinic.

Explicitly, `G₁ = D₈ × D₈`, `G₂ = (D₈ × D₈) / ⟨(r², r²)⟩` (the central product `D₈ ∘ D₈`),
`H₁ = D₈ × 1`, and `H₂ = H₁ N / N`: both groups have central quotient `C₂⁴` and isomorphic relative
commutator subgroups `[H₁, G₁] ≃* [H₂, G₂]` of order `2`, while `|[G₁, G₁]| = 4` and
`|[G₂, G₂]| = 2`. -/
theorem exists_isRelNIsoclinic_one_not_isIsoclinic :
    ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂)
      (_ : Finite G₁) (_ : Finite G₂)
      (H₁ : Subgroup G₁) (H₂ : Subgroup G₂),
      ¬ H₁ ≤ Subgroup.center G₁ ∧
      Subgroup.iteratedCommutator 1 (fun _ ↦ H₁) (⊤ : Subgroup G₁) ≠ ⊥ ∧
      IsRelNIsoclinic 1 H₁ H₂ ∧
      IsRelNIsoclinic 1 (Subgroup.center G₁) (⊥ : Subgroup G₂) ∧
      ¬ IsIsoclinic G₁ G₂ := by
  let G₁ := DihedralGroup 4 × DihedralGroup 4
  let N : Subgroup G₁ := Subgroup.zpowers (DihedralGroup.r 2, DihedralGroup.r 2)
  have hN_le_center : N ≤ Subgroup.center G₁ := by
    rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
    rintro ⟨a, b⟩
    exact Prod.ext
      (Subgroup.mem_center_iff.mp ((mem_center_dihedralFour_iff _).mpr (Or.inr rfl)) a)
      (Subgroup.mem_center_iff.mp ((mem_center_dihedralFour_iff _).mpr (Or.inr rfl)) b)
  have _ : N.Normal := Subgroup.normal_of_le_center hN_le_center
  let G₂ := G₁ ⧸ N
  let H₁ : Subgroup G₁ := (⊤ : Subgroup (DihedralGroup 4)).prod ⊥
  let H₂ : Subgroup G₂ := H₁.map (QuotientGroup.mk' N)
  have hZ₂ : (Subgroup.center G₁).map (QuotientGroup.mk' N) = Subgroup.center G₂ := by
    ext q
    refine QuotientGroup.induction_on q fun ⟨a, b⟩ ↦ ?_
    rw [Subgroup.mem_map, Subgroup.mem_center_iff]
    constructor
    · rintro ⟨x, hx, hxq⟩ w
      refine QuotientGroup.induction_on w fun y ↦ ?_
      rw [← hxq, QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        Subgroup.mem_center_iff.mp hx y]
    · intro hab
      have hcomm : ∀ u v : DihedralGroup 4, (⁅a, u⁆, ⁅b, v⁆) ∈ N := fun u v ↦ by
        have h1 : ⁅((a, b) : G₂), ((u, v) : G₂)⁆ = 1 :=
          commutatorElement_eq_one_iff_mul_comm.mpr (hab ((u, v) : G₂)).symm
        change ⁅(a, b), (u, v)⁆ ∈ N
        rw [← QuotientGroup.eq_one_iff]
        simpa only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using h1
      have ha : a ∈ Subgroup.center (DihedralGroup 4) := Subgroup.mem_center_iff.mpr fun u ↦ by
        rcases (mem_zpowers_diag_r_two_iff _).mp (hcomm u 1) with h | h
        · exact (commutatorElement_eq_one_iff_mul_comm.mp
            (by simpa using congrArg Prod.fst h)).symm
        · exact absurd (by simpa using congrArg Prod.snd h : (1 : DihedralGroup 4) =
            DihedralGroup.r 2) (by decide)
      have hb : b ∈ Subgroup.center (DihedralGroup 4) := Subgroup.mem_center_iff.mpr fun v ↦ by
        rcases (mem_zpowers_diag_r_two_iff _).mp (hcomm 1 v) with h | h
        · exact (commutatorElement_eq_one_iff_mul_comm.mp
            (by simpa using congrArg Prod.snd h)).symm
        · exact absurd (by simpa using congrArg Prod.fst h : (1 : DihedralGroup 4) =
            DihedralGroup.r 2) (by decide)
      exact ⟨(a, b), Subgroup.mem_center_iff.mpr fun ⟨u, v⟩ ↦
        Prod.ext (Subgroup.mem_center_iff.mp ha u) (Subgroup.mem_center_iff.mp hb v), rfl⟩
  let α : G₁ ⧸ Subgroup.upperCentralSeries G₁ 1 ≃* G₂ ⧸ Subgroup.upperCentralSeries G₂ 1 :=
    (((QuotientGroup.quotientMulEquivOfEq (Subgroup.upperCentralSeries_one (G := G₁))).trans
      (QuotientGroup.quotientQuotientEquivQuotient N (Subgroup.center G₁) hN_le_center).symm).trans
      (QuotientGroup.quotientMulEquivOfEq hZ₂)).trans
      (QuotientGroup.quotientMulEquivOfEq (Subgroup.upperCentralSeries_one (G := G₂))).symm
  have htop_prod : (⊤ : Subgroup G₁) =
      (⊤ : Subgroup (DihedralGroup 4)).prod (⊤ : Subgroup (DihedralGroup 4)) := by
    ext ⟨a, b⟩; simp
  have hC₁ : Subgroup.iteratedCommutator 1 (fun _ ↦ H₁) (⊤ : Subgroup G₁) =
      (_root_.commutator (DihedralGroup 4)).prod ⊥ := by
    rw [htop_prod]
    simpa [H₁, Subgroup.iteratedCommutator_one, _root_.commutator] using
      Subgroup.iteratedCommutator_prod 1 (fun _ ↦ (⊤ : Subgroup (DihedralGroup 4)))
        (fun _ ↦ (⊥ : Subgroup (DihedralGroup 4))) ⊤ ⊤
  have hC₂ :
      (Subgroup.iteratedCommutator 1 (fun _ ↦ H₁) (⊤ : Subgroup G₁)).map (QuotientGroup.mk' N) =
        Subgroup.iteratedCommutator 1 (fun _ ↦ H₂) (⊤ : Subgroup G₂) := by
    rw [Subgroup.map_iteratedCommutator, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr QuotientGroup.mk_surjective]
  have hC_inj : Function.Injective ((QuotientGroup.mk' N).domRestrict
      (Subgroup.iteratedCommutator 1 (fun _ ↦ H₁) (⊤ : Subgroup G₁))) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨⟨a, b⟩, hab⟩ hker
    rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hker
    have hb : b = 1 := (hC₁ ▸ hab).2
    have hker' : (a, (1 : DihedralGroup 4)) ∈ N := hb ▸ hker
    rcases (mem_zpowers_diag_r_two_iff _).mp hker' with h | h
    · have ha : a = 1 := congrArg Prod.fst h
      exact Subgroup.mem_bot.mpr (Subtype.ext (Prod.ext ha hb))
    · exact ((by decide : (1 : DihedralGroup 4) ≠ DihedralGroup.r 2) (congrArg Prod.snd h)).elim
  let β :
      ↥(Subgroup.iteratedCommutator 1 (fun _ ↦ H₁) (⊤ : Subgroup G₁)) ≃*
        ↥(Subgroup.iteratedCommutator 1 (fun _ ↦ H₂) (⊤ : Subgroup G₂)) :=
    (MulEquiv.ofBijective (((QuotientGroup.mk' N).domRestrict _).rangeRestrict)
      ⟨MonoidHom.rangeRestrict_injective_iff.mpr hC_inj,
        MonoidHom.rangeRestrict_surjective _⟩).trans
      (MulEquiv.subgroupCongr (by
        rw [← hC₂]; ext x
        exact ⟨fun ⟨⟨y, hy⟩, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, h⟩⟩))
  have hRel : RelNIsoclinism 1 H₁ H₂ :=
    { quotUpperEquiv := α
      map_subgroup := by
        ext q
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply]
        constructor
        · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
          exact ⟨QuotientGroup.mk' N h, Subgroup.mem_map_of_mem _ hh, rfl⟩
        · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
          exact ⟨(h : G₁ ⧸ Subgroup.upperCentralSeries G₁ 1), ⟨h, hh, rfl⟩, rfl⟩
      relCommEquiv := β
      comm_diag := fun f g₁ k g₂ hf hg ↦ by
        have hβ : (β ⟨Group.iteratedElemCommutator 1 (fun i ↦ (f i : G₁)) g₁,
            Group.iteratedElemCommutator_mem_iteratedCommutator
              (fun i ↦ (f i).2) (Subgroup.mem_top g₁)⟩ : G₂) =
            QuotientGroup.mk' N (Group.iteratedElemCommutator 1 (fun i ↦ (f i : G₁)) g₁) := by
          simp only [β, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
          rfl
        rw [hβ, MonoidHom.map_iteratedElemCommutator]
        exact Group.iteratedElemCommutator_congr_upperCentralSeries 1 hf hg }
  refine ⟨G₁, G₂, inferInstance, inferInstance, inferInstance, inferInstance, H₁, H₂, ?_, ?_,
    ⟨hRel⟩, IsRelNIsoclinic.of_le_upperCentralSeries
      (by rw [Subgroup.upperCentralSeries_one]) bot_le α, ?_⟩
  · intro hle
    have hmem : (DihedralGroup.r (1 : ZMod 4), (1 : DihedralGroup 4)) ∈ H₁ := ⟨trivial, rfl⟩
    have hcomm := congrArg Prod.fst
      (Subgroup.mem_center_iff.mp (hle hmem) (DihedralGroup.sr (0 : ZMod 4), 1))
    exact absurd hcomm (by decide)
  · intro hbot
    have hmem : (DihedralGroup.r (2 : ZMod 4), (1 : DihedralGroup 4)) ∈
        Subgroup.iteratedCommutator 1 (fun _ ↦ H₁) (⊤ : Subgroup G₁) := by
      rw [hC₁]; exact ⟨(mem_commutator_dihedralFour_iff _).mpr (Or.inr rfl), rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (by decide : (DihedralGroup.r (2 : ZMod 4), (1 : DihedralGroup 4)) ≠ 1) hmem
  · rw [isIsoclinic_iff]
    rintro ⟨e⟩
    have hG₁_comm : _root_.commutator G₁ =
        (_root_.commutator (DihedralGroup 4)).prod (_root_.commutator (DihedralGroup 4)) := by
      change Subgroup.iteratedCommutator 1 (fun _ ↦ (⊤ : Subgroup G₁)) (⊤ : Subgroup G₁) = _
      rw [htop_prod]
      exact Subgroup.iteratedCommutator_prod 1 (fun _ ↦ ⊤) (fun _ ↦ ⊤) ⊤ ⊤
    have hG₂_comm : _root_.commutator G₂ = (_root_.commutator G₁).map (QuotientGroup.mk' N) := by
      rw [← Subgroup.top_lowerCentralSeries_one, ← Subgroup.top_lowerCentralSeries_one]
      exact (Subgroup.map_top_lowerCentralSeries_of_surjective
        QuotientGroup.mk_surjective 1).symm
    have htwo : ∀ y : ↥(_root_.commutator G₂),
        y.1 = QuotientGroup.mk' N (DihedralGroup.r 0, DihedralGroup.r 0) ∨
          y.1 = QuotientGroup.mk' N (DihedralGroup.r 2, DihedralGroup.r 0) := by
      rintro ⟨y, hy⟩
      rw [hG₂_comm, Subgroup.mem_map] at hy
      rcases hy with ⟨⟨a, b⟩, hab, rfl⟩
      rw [hG₁_comm] at hab
      rcases (mem_commutator_dihedralFour_iff a).mp hab.1 with rfl | rfl <;>
        rcases (mem_commutator_dihedralFour_iff b).mp hab.2 with rfl | rfl
      · left; rfl
      · right; dsimp only; rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        exact (mem_zpowers_diag_r_two_iff _).mpr (Or.inr (by decide))
      · right; rfl
      · left; dsimp only; rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        exact (mem_zpowers_diag_r_two_iff _).mpr (Or.inr (by decide))
    let p₀ : ↥(_root_.commutator G₁) :=
      ⟨(DihedralGroup.r 0, DihedralGroup.r 0), hG₁_comm ▸
        ⟨(mem_commutator_dihedralFour_iff _).mpr (Or.inl rfl),
          (mem_commutator_dihedralFour_iff _).mpr (Or.inl rfl)⟩⟩
    let p₁ : ↥(_root_.commutator G₁) :=
      ⟨(DihedralGroup.r 2, DihedralGroup.r 0), hG₁_comm ▸
        ⟨(mem_commutator_dihedralFour_iff _).mpr (Or.inr rfl),
          (mem_commutator_dihedralFour_iff _).mpr (Or.inl rfl)⟩⟩
    let p₂ : ↥(_root_.commutator G₁) :=
      ⟨(DihedralGroup.r 0, DihedralGroup.r 2), hG₁_comm ▸
        ⟨(mem_commutator_dihedralFour_iff _).mpr (Or.inl rfl),
          (mem_commutator_dihedralFour_iff _).mpr (Or.inr rfl)⟩⟩
    have hneq : ∀ {x y : ↥(_root_.commutator G₁)},
        (e.commutatorEquiv x).1 = (e.commutatorEquiv y).1 → x.1 = y.1 := fun h ↦
      congrArg Subtype.val (e.commutatorEquiv.injective (Subtype.ext h))
    have h01 : p₀.1 ≠ p₁.1 := by dsimp only [p₀, p₁]; decide
    have h02 : p₀.1 ≠ p₂.1 := by dsimp only [p₀, p₂]; decide
    have h12 : p₁.1 ≠ p₂.1 := by dsimp only [p₁, p₂]; decide
    rcases htwo (e.commutatorEquiv p₀) with h₀ | h₀ <;>
      rcases htwo (e.commutatorEquiv p₁) with h₁ | h₁ <;>
      rcases htwo (e.commutatorEquiv p₂) with h₂ | h₂
    · exact h01 (hneq (h₀.trans h₁.symm))
    · exact h01 (hneq (h₀.trans h₁.symm))
    · exact h02 (hneq (h₀.trans h₂.symm))
    · exact h12 (hneq (h₁.trans h₂.symm))
    · exact h12 (hneq (h₁.trans h₂.symm))
    · exact h02 (hneq (h₀.trans h₂.symm))
    · exact h01 (hneq (h₀.trans h₁.symm))
    · exact h01 (hneq (h₀.trans h₁.symm))

end Witness

end Group
