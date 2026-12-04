module

public import PaperLib.Algebra.SchurRing.BasicExt

/-!
# Schur Rings: Left Stabilizers of Finite Subsets and Group-Algebra Elements

This module develops the theory of left stabilizers in a Schur ring `Algebra.SchurRing F G` over an
arbitrary group `G` and field `F` (Wielandt 1964, Proposition 23.2; Bastian--Brewer--Humphries--
Misseldine--Thompson 2020):

* For any finite subset `S : Finset G`, `Algebra.SchurRing.finsetLeftStabilizer S` is the subgroup
  `{g : G | ∀ x ∈ S, g * x ∈ S}` of elements leaving `S` invariant under left translation. When `S`
  is nonempty, `Algebra.SchurRing.finsetLeftStabilizer S` is finite
  (`Algebra.SchurRing.finite_finsetLeftStabilizer`), and in characteristic `0`, if `S` is an
  `A`-set then `Algebra.SchurRing.finsetLeftStabilizer S` is an `A`-subgroup
  (`Algebra.SchurRing.isASubgroup_finsetLeftStabilizer`).
* For any group-algebra element `α : MonoidAlgebra F G`,
  `Algebra.SchurRing.algebraLeftStabilizer F G α` is the subgroup
  `{g : G | MonoidAlgebra.single g 1 * α = α}`. When `α ≠ 0`,
  `Algebra.SchurRing.algebraLeftStabilizer F G α` is finite
  (`Algebra.SchurRing.finite_algebraLeftStabilizer`); for simple quantities it coincides with
  `Algebra.SchurRing.finsetLeftStabilizer`
  (`Algebra.SchurRing.algebraLeftStabilizer_simpleQuantity`); and in characteristic `0`, if
  `α ∈ A` then `Algebra.SchurRing.algebraLeftStabilizer F G α` is an `A`-subgroup
  (`Algebra.SchurRing.isASubgroup_algebraLeftStabilizer`).

## Main declarations

* `Algebra.SchurRing.finsetLeftStabilizer`, `Algebra.SchurRing.finsetLeftStabilizer_def`,
  `Algebra.SchurRing.mem_finsetLeftStabilizer`,
  `Algebra.SchurRing.map_mulLeft_eq_self_of_mem_finsetLeftStabilizer`,
  `Algebra.SchurRing.finite_finsetLeftStabilizer`,
  `Algebra.SchurRing.isASubgroup_finsetLeftStabilizer`
* `Algebra.SchurRing.algebraLeftStabilizer`, `Algebra.SchurRing.algebraLeftStabilizer_def`,
  `Algebra.SchurRing.mem_algebraLeftStabilizer`,
  `Algebra.SchurRing.algebraLeftStabilizer_simpleQuantity`,
  `Algebra.SchurRing.finite_algebraLeftStabilizer`,
  `Algebra.SchurRing.isASubgroup_algebraLeftStabilizer`
-/

public section

namespace Algebra.SchurRing

section FinsetStabilizer

variable {G : Type*} [Group G]

private lemma map_mulLeft_eq_self_aux (S : Finset G) {g : G} (hg : ∀ x ∈ S, g * x ∈ S) :
    S.map (Equiv.mulLeft g).toEmbedding = S := by
  refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_map _).ge
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  exact hg x hx

/-- The left stabilizer subgroup `{g : G | ∀ x ∈ S, g * x ∈ S}` of a finite subset `S : Finset G`.
-/
@[expose] def finsetLeftStabilizer (S : Finset G) : Subgroup G where
  carrier := {g : G | ∀ x ∈ S, g * x ∈ S}
  one_mem' x hx := by simpa using hx
  mul_mem' {a b} ha hb x hx := by rw [mul_assoc]; exact ha (b * x) (hb x hx)
  inv_mem' {a} ha x hx := by
    have hmap : S.map (Equiv.mulLeft a).toEmbedding = S := map_mulLeft_eq_self_aux S ha
    have hx' : x ∈ S.map (Equiv.mulLeft a).toEmbedding := by rw [hmap]; exact hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx'
    have hy_eq : a⁻¹ * x = y := by
      calc a⁻¹ * x = a⁻¹ * (a * y) := by rw [← hyx]; rfl
        _ = y := inv_mul_cancel_left a y
    exact hy_eq ▸ hy

/-- Definitional unfolding of `Algebra.SchurRing.finsetLeftStabilizer`. -/
theorem finsetLeftStabilizer_def (S : Finset G) :
    (finsetLeftStabilizer S : Set G) = {g : G | ∀ x ∈ S, g * x ∈ S} := rfl

theorem mem_finsetLeftStabilizer {S : Finset G} {g : G} :
    g ∈ finsetLeftStabilizer S ↔ ∀ x ∈ S, g * x ∈ S := Iff.rfl

/-- Left multiplication by an element of `finsetLeftStabilizer S` permutes `S`. -/
theorem map_mulLeft_eq_self_of_mem_finsetLeftStabilizer {S : Finset G} {g : G}
    (hg : g ∈ finsetLeftStabilizer S) :
    S.map (Equiv.mulLeft g).toEmbedding = S :=
  map_mulLeft_eq_self_aux S hg

/-- The left stabilizer of any nonempty finite subset `S : Finset G` is finite. -/
theorem finite_finsetLeftStabilizer {S : Finset G} (hne : S.Nonempty) :
    Finite (finsetLeftStabilizer S) := by
  obtain ⟨x₀, hx₀⟩ := hne
  let f : finsetLeftStabilizer S → S := fun g ↦ ⟨g.1 * x₀, g.2 x₀ hx₀⟩
  have hf : Function.Injective f := fun g₁ g₂ hEq ↦
    Subtype.ext (mul_right_cancel (congr_arg Subtype.val hEq))
  exact Finite.of_injective f hf

/-- Over a field `F` of characteristic `0`, the left stabilizer of any nonempty finite `A`-set `S`
is an `A`-subgroup. -/
theorem isASubgroup_finsetLeftStabilizer {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F G) {S : Finset G} (hne : S.Nonempty) (hS : A.IsASet (S : Set G)) :
    A.IsASubgroup (finsetLeftStabilizer S) := by
  classical
  let σ : MonoidAlgebra F G := simpleQuantity F S
  let τ : MonoidAlgebra F G := invMap σ
  have hσ : σ ∈ A := (A.isASet_finset_iff_simpleQuantity_mem S).mp hS
  have hτ : τ ∈ A := A.invMap_mem hσ
  have hστ : σ * τ ∈ A := A.mul_mem hσ hτ
  have hcoeff : ∀ g : G,
      (σ * τ).coeff g = ((S.filter fun x ↦ g * x ∈ S).card : F) := by
    intro g
    rw [show τ = simpleQuantity F (dual S) from invMap_simpleQuantity S, simpleQuantity_mul_coeff]
    congr 1
    refine Finset.card_bij (fun p _ ↦ p.2⁻¹) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      rw [Finset.mem_filter, Finset.mem_product, mem_dual] at hp
      refine Finset.mem_filter.mpr ⟨hp.1.2, ?_⟩
      have huv : g * v⁻¹ = u := by
        calc g * v⁻¹ = (u * v) * v⁻¹ := by rw [hp.2]
          _ = u := mul_inv_cancel_right u v
      exact huv ▸ hp.1.1
    · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hv
      rw [Finset.mem_filter] at hp₁ hp₂
      have hv_eq : v₁ = v₂ := inv_inj.mp hv
      have hu_eq : u₁ = u₂ := mul_right_cancel (hp₁.2.trans (hv_eq ▸ hp₂.2.symm))
      exact Prod.ext hu_eq hv_eq
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨(g * x, x⁻¹), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx.2, by simpa using hx.1⟩, mul_inv_cancel_right g x⟩,
        inv_inv x⟩
  have hset_eq : (finsetLeftStabilizer S : Set G) =
      {g : G | (σ * τ).coeff g = (S.card : F)} := by
    ext g
    simp only [SetLike.mem_coe, mem_finsetLeftStabilizer, Set.mem_ofPred_eq, hcoeff g,
      Nat.cast_inj]
    constructor
    · intro hg
      have hfilt : S.filter (fun x ↦ g * x ∈ S) = S := Finset.filter_eq_self.mpr hg
      rw [hfilt]
    · intro hcard
      have hfilt : S.filter (fun x ↦ g * x ∈ S) = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
      exact Finset.filter_eq_self.mp hfilt
  have hcard_ne : (S.card : F) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [isASubgroup_def, hset_eq]
  exact A.isASet_coeff_eq hστ hcard_ne

end FinsetStabilizer

section AlgebraStabilizer

variable {F G : Type*} [Field F] [Group G]

private lemma coeff_single_one_mul (g : G) (α : MonoidAlgebra F G) (x : G) :
    (MonoidAlgebra.single g (1 : F) * α).coeff x = α.coeff (g⁻¹ * x) := by
  classical
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [mul_add, hu, hv]
  | single b r =>
    simp only [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, eq_inv_mul_iff_mul_eq]

variable (F G) in
/-- The left stabilizer subgroup `{g : G | MonoidAlgebra.single g 1 * α = α}` of an element
`α : MonoidAlgebra F G`. -/
@[expose] def algebraLeftStabilizer (α : MonoidAlgebra F G) : Subgroup G where
  carrier := {g : G | MonoidAlgebra.single g (1 : F) * α = α}
  one_mem' := by
    change MonoidAlgebra.single 1 (1 : F) * α = α
    rw [← MonoidAlgebra.one_def, one_mul]
  mul_mem' {a b} ha hb := by
    change MonoidAlgebra.single (a * b) (1 : F) * α = α
    rw [← mul_one (1 : F), ← MonoidAlgebra.single_mul_single, mul_assoc, hb, ha]
  inv_mem' {a} ha := by
    change MonoidAlgebra.single a⁻¹ (1 : F) * α = α
    calc MonoidAlgebra.single a⁻¹ (1 : F) * α
        = MonoidAlgebra.single a⁻¹ (1 : F) * (MonoidAlgebra.single a (1 : F) * α) := by rw [ha]
      _ = (MonoidAlgebra.single a⁻¹ (1 : F) * MonoidAlgebra.single a (1 : F)) * α :=
        (mul_assoc _ _ _).symm
      _ = α := by rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one,
          ← MonoidAlgebra.one_def, one_mul]

variable (F G) in
/-- Definitional unfolding of `Algebra.SchurRing.algebraLeftStabilizer`. -/
theorem algebraLeftStabilizer_def (α : MonoidAlgebra F G) :
    (algebraLeftStabilizer F G α : Set G) = {g : G | MonoidAlgebra.single g (1 : F) * α = α} := rfl

@[simp]
theorem mem_algebraLeftStabilizer {α : MonoidAlgebra F G} {g : G} :
    g ∈ algebraLeftStabilizer F G α ↔ MonoidAlgebra.single g (1 : F) * α = α := Iff.rfl

private lemma mem_algebraLeftStabilizer_iff_forall_coeff {α : MonoidAlgebra F G} {g : G} :
    g ∈ algebraLeftStabilizer F G α ↔ ∀ x : G, α.coeff (g * x) = α.coeff x := by
  have hinv_iff : g ∈ algebraLeftStabilizer F G α ↔ g⁻¹ ∈ algebraLeftStabilizer F G α :=
    ⟨fun h ↦ (algebraLeftStabilizer F G α).inv_mem h,
      fun h ↦ by simpa using (algebraLeftStabilizer F G α).inv_mem h⟩
  rw [hinv_iff, mem_algebraLeftStabilizer]
  constructor
  · intro h x
    have hc := congrArg (fun β : MonoidAlgebra F G ↦ β.coeff x) h
    simpa [coeff_single_one_mul] using hc
  · intro h
    ext x
    simpa [coeff_single_one_mul] using h x

/-- For a simple quantity `simpleQuantity F S`, `algebraLeftStabilizer F G (simpleQuantity F S)`
coincides with `finsetLeftStabilizer S`. -/
theorem algebraLeftStabilizer_simpleQuantity (S : Finset G) :
    algebraLeftStabilizer F G (simpleQuantity F S) = finsetLeftStabilizer S := by
  classical
  ext g
  rw [mem_algebraLeftStabilizer_iff_forall_coeff, mem_finsetLeftStabilizer]
  constructor
  · intro h x hx
    have hcoeff := h x
    rw [coeff_simpleQuantity_of_mem hx] at hcoeff
    by_contra hnot
    rw [coeff_simpleQuantity_of_notMem hnot] at hcoeff
    exact zero_ne_one hcoeff
  · intro hg x
    have hmap : S.map (Equiv.mulLeft g).toEmbedding = S := map_mulLeft_eq_self_aux S hg
    have hiff : g * x ∈ S ↔ x ∈ S := by
      have hm : g * x ∈ S.map (Equiv.mulLeft g).toEmbedding ↔ x ∈ S := by simp
      rwa [hmap] at hm
    simp only [coeff_simpleQuantity, hiff]

/-- The left stabilizer of any nonzero element `α : MonoidAlgebra F G` is finite. -/
theorem finite_algebraLeftStabilizer {α : MonoidAlgebra F G} (hα : α ≠ 0) :
    Finite (algebraLeftStabilizer F G α) := by
  classical
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr
    (show α.coeff ≠ 0 from fun h ↦ hα (MonoidAlgebra.ext (by simp [h])))
  let c₀ : F := α.coeff x₀
  have hc₀ : c₀ ≠ 0 := Finsupp.mem_support_iff.mp hx₀
  let S₀ : Finset G := α.coeff.support.filter fun x ↦ α.coeff x = c₀
  have hne : S₀.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
  have hle : algebraLeftStabilizer F G α ≤ finsetLeftStabilizer S₀ := by
    intro g hg x hx
    rw [Finset.mem_filter] at hx
    have hcoeff : α.coeff (g * x) = c₀ :=
      (mem_algebraLeftStabilizer_iff_forall_coeff.mp hg x).trans hx.2
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (hcoeff ▸ hc₀), hcoeff⟩
  have _ : Finite (finsetLeftStabilizer S₀) := finite_finsetLeftStabilizer hne
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

private lemma mem_finset_inf_subgroup {ι : Type*}
    (s : Finset ι) (H : ι → Subgroup G) (g : G) :
    g ∈ s.inf H ↔ ∀ i ∈ s, g ∈ H i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Subgroup.mem_inf, ih]
    exact ⟨fun ⟨ha', hs'⟩ i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ ha') (hs' i),
      fun h ↦ ⟨h a (Finset.mem_insert_self a s), fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩⟩

private lemma isASubgroup_finset_inf {ι : Type*}
    (A : SchurRing F G) (s : Finset ι) (H : ι → Subgroup G)
    (hH : ∀ i ∈ s, A.IsASubgroup (H i)) :
    A.IsASubgroup (s.inf H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert]
    exact A.isASubgroup_inf (hH a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- Over a field `F` of characteristic `0`, the left stabilizer `algebraLeftStabilizer F G α` of
any element `α ∈ A` is an `A`-subgroup. -/
theorem isASubgroup_algebraLeftStabilizer [CharZero F]
    (A : SchurRing F G) {α : MonoidAlgebra F G} (hα : α ∈ A) :
    A.IsASubgroup (algebraLeftStabilizer F G α) := by
  classical
  let V : Finset F := α.coeff.support.image α.coeff
  let S (c : F) : Finset G := α.coeff.support.filter fun x ↦ α.coeff x = c
  have hEq : algebraLeftStabilizer F G α = V.inf fun c ↦ finsetLeftStabilizer (S c) := by
    ext g
    rw [mem_algebraLeftStabilizer_iff_forall_coeff, mem_finset_inf_subgroup]
    constructor
    · intro hg c hcV x hx
      rw [Finset.mem_filter] at hx
      have hcoeff : α.coeff (g * x) = c := (hg x).trans hx.2
      have hc0 : c ≠ 0 := by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcV
        exact Finsupp.mem_support_iff.mp hy
      exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (hcoeff ▸ hc0), hcoeff⟩
    · intro hg x
      by_cases hx0 : α.coeff x = 0
      · by_contra hne
        let c : F := α.coeff (g * x)
        have hc0 : c ≠ 0 := by rw [hx0] at hne; exact hne
        have hcV : c ∈ V :=
          Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hc0)
        have hg_inv : g⁻¹ ∈ finsetLeftStabilizer (S c) :=
          (finsetLeftStabilizer (S c)).inv_mem (hg c hcV)
        have hgx_mem : g * x ∈ S c :=
          Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hc0, rfl⟩
        have hx_mem : x ∈ S c := by
          have hmem := hg_inv (g * x) hgx_mem
          simpa using hmem
        exact hc0 ((Finset.mem_filter.mp hx_mem).2.symm.trans hx0)
      · have hcV : α.coeff x ∈ V :=
          Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hx0)
        have hx_mem : x ∈ S (α.coeff x) :=
          Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hx0, rfl⟩
        exact (Finset.mem_filter.mp (hg (α.coeff x) hcV x hx_mem)).2
  rw [hEq]
  refine isASubgroup_finset_inf A V (fun c ↦ finsetLeftStabilizer (S c)) fun c hcV ↦ ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcV
  have hy0 : α.coeff y ≠ 0 := Finsupp.mem_support_iff.mp hy
  have hne : (S (α.coeff y)).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  have hSet_eq : (S (α.coeff y) : Set G) = {x : G | α.coeff x = α.coeff y} := by
    ext x
    rw [Finset.mem_coe, Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy0, h⟩⟩
  have hASet : A.IsASet (S (α.coeff y) : Set G) := by
    rw [hSet_eq]
    exact A.isASet_coeff_eq hα hy0
  exact A.isASubgroup_finsetLeftStabilizer hne hASet

end AlgebraStabilizer

end Algebra.SchurRing

end
