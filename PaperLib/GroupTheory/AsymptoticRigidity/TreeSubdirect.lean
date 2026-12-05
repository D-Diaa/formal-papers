module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeLocalGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Local-to-Global Rigidity of Closed Subgroups of `AltTreeGroup`

This file proves the Ribet--Goursat subdirect product lemma for finite products of non-abelian
simple groups, properties of point stabilizers in `alternatingGroup`, and the Burger--Mozes
local-to-global theorem (`eq_top_of_alt_local_nondiscrete`, Proposition 3.3.1 of Burger--Mozes,
*Publ. Math. IHÉS* 92, 2000) for closed subgroups of `AltTreeGroup X` (`3 ≤ Fintype.card X`).

## Main results
- `Group.BurgerMozes.subdirect_eq_top_of_pairwise_surj`: Ribet--Goursat lemma.
- `Group.BurgerMozes.altPointStab`: point stabilizer in `alternatingGroup`, simplicity,
  transitivity, and 3-cycle generation.
- `Group.BurgerMozes.AltTreeGroup.eq_top_of_alt_local_nondiscrete`: any closed,
  `conjLeftTrans`-invariant, even-vertex-transitive subgroup `H ≤ AltTreeGroup X` with
  surjective alternating local action at `1` and infinite stabilizer at `1` equals `⊤`.
-/

@[expose] public section

open scoped Topology commutatorElement

namespace Group.BurgerMozes

/-! ### 1. Ribet--Goursat Subdirect Product Lemma -/

section SubdirectSimple

/-- For a subgroup `K ≤ A × B` of a product of two simple groups with surjective projections,
either `K = ⊤` or the two coordinates are coupled (`a = 1 ↔ b = 1` for `(a, b) ∈ K`). -/
lemma subdirect_pair_eq_top_or_coupled {A B : Type*} [Group A] [Group B]
    [IsSimpleGroup A] [IsSimpleGroup B] {K : Subgroup (A × B)}
    (hA : K.map (MonoidHom.fst A B) = ⊤) (hB : K.map (MonoidHom.snd A B) = ⊤) :
    K = ⊤ ∨ ∀ a b, (a, b) ∈ K → (a = 1 ↔ b = 1) := by
  let N₁ : Subgroup A :=
    { carrier := {a | (a, (1 : B)) ∈ K}
      one_mem' := K.one_mem
      mul_mem' := fun {x y} hx hy ↦ by simpa using K.mul_mem hx hy
      inv_mem' := fun {x} hx ↦ by simpa using K.inv_mem hx }
  have hN₁_norm : N₁.Normal :=
    { conj_mem := fun a ha g ↦ by
        have hg : g ∈ K.map (MonoidHom.fst A B) := by rw [hA]; trivial
        rcases hg with ⟨⟨g', b⟩, hgb, rfl⟩
        have hc : (g', b) * (a, 1) * (g', b)⁻¹ ∈ K :=
          K.mul_mem (K.mul_mem hgb ha) (K.inv_mem hgb)
        simpa [N₁] using hc }
  let N₂ : Subgroup B :=
    { carrier := {b | ((1 : A), b) ∈ K}
      one_mem' := K.one_mem
      mul_mem' := fun {x y} hx hy ↦ by simpa using K.mul_mem hx hy
      inv_mem' := fun {x} hx ↦ by simpa using K.inv_mem hx }
  have hN₂_norm : N₂.Normal :=
    { conj_mem := fun b hb g ↦ by
        have hg : g ∈ K.map (MonoidHom.snd A B) := by rw [hB]; trivial
        rcases hg with ⟨⟨a, g'⟩, hag, rfl⟩
        have hc : (a, g') * (1, b) * (a, g')⁻¹ ∈ K :=
          K.mul_mem (K.mul_mem hag hb) (K.inv_mem hag)
        simpa [N₂] using hc }
  rcases hN₁_norm.eq_bot_or_eq_top with h1bot | h1top
  · rcases hN₂_norm.eq_bot_or_eq_top with h2bot | h2top
    · right
      intro a b hab
      constructor
      · rintro rfl
        have hb : b ∈ N₂ := hab
        rw [h2bot] at hb
        exact hb
      · rintro rfl
        have ha : a ∈ N₁ := hab
        rw [h1bot] at ha
        exact ha
    · left
      rw [eq_top_iff]
      rintro ⟨a, b⟩ _
      have ha : a ∈ K.map (MonoidHom.fst A B) := by rw [hA]; trivial
      rcases ha with ⟨⟨a', b'⟩, hab', rfl⟩
      have hb : (1, b * b'⁻¹) ∈ K := by
        change b * b'⁻¹ ∈ N₂; rw [h2top]; trivial
      simpa using K.mul_mem hb hab'
  · left
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have hb : b ∈ K.map (MonoidHom.snd A B) := by rw [hB]; trivial
    rcases hb with ⟨⟨a', b'⟩, hab', rfl⟩
    have ha : (a * a'⁻¹, 1) ∈ K := by
      change a * a'⁻¹ ∈ N₁; rw [h1top]; trivial
    simpa using K.mul_mem ha hab'

/-- **Ribet--Goursat Lemma**: a subgroup `K ≤ ∀ i : ι, G i` of a finite product of non-abelian
simple groups is `⊤` whenever every single projection and every pairwise projection (`i ≠ j`) is
surjective. -/
theorem subdirect_eq_top_of_pairwise_surj {ι : Type*} [Finite ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, IsSimpleGroup (G i)]
    (hnonab : ∀ i, ∃ x y : G i, ⁅x, y⁆ ≠ 1)
    {K : Subgroup (∀ i, G i)}
    (h1 : ∀ i (a : G i), ∃ k ∈ K, k i = a)
    (h2 : ∀ i j, i ≠ j → ∀ (a : G i) (b : G j), ∃ k ∈ K, k i = a ∧ k j = b) :
    K = ⊤ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsingle : ∀ (i₀ : ι) (S : Finset ι), i₀ ∉ S →
      ∀ a : G i₀, ∃ k ∈ K, k i₀ = a ∧ ∀ j ∈ S, k j = 1 := by
    intro i₀ S
    induction S using Finset.induction_on with
    | empty =>
      intro _ a
      obtain ⟨k, hk, hki⟩ := h1 i₀ a
      exact ⟨k, hk, hki, fun _ hj ↦ False.elim (Finset.notMem_empty _ hj)⟩
    | @insert j₀ S hj₀ ih =>
      intro hi₀
      have hi₀_ne : i₀ ≠ j₀ := fun h ↦ hi₀ (h ▸ Finset.mem_insert_self j₀ S)
      have hi₀S : i₀ ∉ S := fun h ↦ hi₀ (Finset.mem_insert_of_mem h)
      let N : Subgroup (G i₀) :=
        { carrier := {a | ∃ k ∈ K, k i₀ = a ∧ ∀ j ∈ insert j₀ S, k j = 1}
          one_mem' := ⟨1, K.one_mem, rfl, fun _ _ ↦ rfl⟩
          mul_mem' := by
            rintro a b ⟨k₁, hk₁, h1i, h1S⟩ ⟨k₂, hk₂, h2i, h2S⟩
            exact ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, by simp [h1i, h2i],
              fun j hj ↦ by simp [h1S j hj, h2S j hj]⟩
          inv_mem' := by
            rintro a ⟨k, hk, hki, hkS⟩
            exact ⟨k⁻¹, K.inv_mem hk, by simp [hki], fun j hj ↦ by simp [hkS j hj]⟩ }
      have hN_norm : N.Normal :=
        { conj_mem := by
            rintro a ⟨k, hk, hki, hkS⟩ g
            obtain ⟨c, hc, hci⟩ := h1 i₀ g
            exact ⟨c * k * c⁻¹, K.mul_mem (K.mul_mem hc hk) (K.inv_mem hc),
              by simp [hci, hki], fun j hj ↦ by simp [hkS j hj]⟩ }
      have hN_ne_bot : N ≠ ⊥ := by
        obtain ⟨x, y, hxy⟩ := hnonab i₀
        obtain ⟨k₁, hk₁, h1i, h1S⟩ := ih hi₀S x
        obtain ⟨k₂, hk₂, h2i, h2j⟩ := h2 i₀ j₀ hi₀_ne y 1
        have hcomm : ⁅k₁, k₂⁆ ∈ K :=
          K.mul_mem (K.mul_mem (K.mul_mem hk₁ hk₂) (K.inv_mem hk₁)) (K.inv_mem hk₂)
        have hmem : ⁅x, y⁆ ∈ N := by
          refine ⟨⁅k₁, k₂⁆, hcomm, ?_, fun j hj ↦ ?_⟩
          · change k₁ i₀ * k₂ i₀ * (k₁ i₀)⁻¹ * (k₂ i₀)⁻¹ = x * y * x⁻¹ * y⁻¹
            rw [h1i, h2i]
          · rcases Finset.mem_insert.mp hj with hj0 | hjS
            · subst hj0
              change k₁ j * k₂ j * (k₁ j)⁻¹ * (k₂ j)⁻¹ = 1
              rw [h2j]; group
            · change k₁ j * k₂ j * (k₁ j)⁻¹ * (k₂ j)⁻¹ = 1
              rw [h1S j hjS]; group
        intro hbot
        rw [hbot] at hmem
        exact hxy hmem
      have hN_top : N = ⊤ := (hN_norm.eq_bot_or_eq_top).resolve_left hN_ne_bot
      intro a
      have ha : a ∈ N := by rw [hN_top]; trivial
      exact ha
  have hupd : ∀ (i₀ : ι) (a : G i₀), Function.update (1 : ∀ i, G i) i₀ a ∈ K := by
    intro i₀ a
    obtain ⟨k, hk, hki, hkS⟩ := hsingle i₀ (Finset.univ.erase i₀) (Finset.notMem_erase i₀ _) a
    have heq : k = Function.update (1 : ∀ i, G i) i₀ a := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [hki]
      · simp [hj, hkS j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
    exact heq ▸ hk
  rw [eq_top_iff]
  intro f _
  suffices ∀ (S : Finset ι), (fun i ↦ if i ∈ S then f i else 1) ∈ K by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h1 : (fun _ : ι ↦ (1 : G _)) = (1 : ∀ i, G i) := rfl
    simp [h1]
  | @insert i₀ S hi₀ ih =>
    have hmul := K.mul_mem (hupd i₀ (f i₀)) ih
    have heq : Function.update (1 : ∀ i, G i) i₀ (f i₀) *
        (fun i ↦ if i ∈ S then f i else 1) =
        (fun i ↦ if i ∈ insert i₀ S then f i else 1) := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [hi₀]
      · simp [hj]
    exact heq ▸ hmul

end SubdirectSimple

/-! ### 2. Alternating Point Stabilizers and Transitivity -/

section AltPointStab

/-- The point stabilizer of `c : α` inside `alternatingGroup α`. -/
def altPointStab {α : Type*} [Fintype α] [DecidableEq α] (c : α) :
    Subgroup (alternatingGroup α) where
  carrier := {σ | σ.1 c = c}
  one_mem' := rfl
  mul_mem' {σ τ} hσ hτ := by
    change σ.1 (τ.1 c) = c
    rw [hτ, hσ]
  inv_mem' {σ} hσ := by
    change σ.1⁻¹ c = c
    simpa using congrArg (fun x ↦ σ.1⁻¹ x) hσ.symm

@[simp] lemma mem_altPointStab {α : Type*} [Fintype α] [DecidableEq α] {c : α}
    {σ : alternatingGroup α} : σ ∈ altPointStab c ↔ σ.1 c = c := Iff.rfl

/-- Isomorphism `alternatingGroup (Finset.univ.erase c) ≃* altPointStab c`. -/
noncomputable def altPointStabEquiv {α : Type*} [Fintype α] [DecidableEq α] (c : α) :
    alternatingGroup (Finset.univ.erase c) ≃* altPointStab c :=
  MulEquiv.ofBijective
    ({ toFun := fun σ ↦
         ⟨alternatingGroup.ofSubtype (Finset.univ.erase c) σ, by
           change Equiv.Perm.ofSubtype σ.1 c = c
           exact Equiv.Perm.ofSubtype_apply_of_not_mem σ.1 (Finset.notMem_erase c _)⟩
       map_one' := by apply Subtype.ext; exact map_one _
       map_mul' := fun x y ↦ by apply Subtype.ext; exact map_mul _ x y } :
      alternatingGroup (Finset.univ.erase c) →* altPointStab c)
    ⟨fun x y h ↦ alternatingGroup.ofSubtype_injective (congrArg Subtype.val h), fun ⟨k, hk⟩ ↦ by
      have hsupp : (k : Equiv.Perm α).support ⊆ Finset.univ.erase c := by
        intro x hx
        rw [Finset.mem_erase]
        refine ⟨fun hxc ↦ ?_, Finset.mem_univ x⟩
        subst hxc
        exact (Equiv.Perm.mem_support.mp hx) hk
      obtain ⟨σ, hσ⟩ := (alternatingGroup.mem_range_ofSubtype_iff _ k).mpr hsupp
      exact ⟨σ, Subtype.ext hσ⟩⟩

lemma card_erase_ge_five {α : Type*} [Fintype α] [DecidableEq α] (hα : 6 ≤ Fintype.card α)
    (c : α) : 5 ≤ Nat.card (Finset.univ.erase c) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ]
  omega

lemma isSimpleGroup_altPointStab {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 6 ≤ Fintype.card α) (c : α) : IsSimpleGroup (altPointStab c) := by
  have _ : IsSimpleGroup (alternatingGroup (Finset.univ.erase c)) :=
    alternatingGroup.isSimpleGroup (card_erase_ge_five hα c)
  exact (altPointStabEquiv c).symm.isSimpleGroup

lemma altPointStab_nonabelian {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 6 ≤ Fintype.card α) (c : α) :
    ∃ a b : altPointStab c, ⁅a, b⁆ ≠ 1 := by
  by_contra h
  push Not at h
  have hcomm : IsMulCommutative (altPointStab c) :=
    ⟨⟨fun a b ↦ by
      have hab : a * b * a⁻¹ * b⁻¹ = 1 := h a b
      calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
        _ = 1 * (b * a) := by rw [hab]
        _ = b * a := one_mul _⟩⟩
  have hcomm' : IsMulCommutative (alternatingGroup (Finset.univ.erase c)) :=
    ⟨⟨fun a b ↦ (altPointStabEquiv c).injective (by
      rw [map_mul, map_mul]; exact hcomm.is_comm.comm _ _)⟩⟩
  have hle : Nat.card (Finset.univ.erase c) ≤ 3 :=
    alternatingGroup.isMulCommutative_iff_card_le_three.mp hcomm'
  have hge := card_erase_ge_five hα c
  omega

lemma altPointStab_eq_top_of_commutators {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 6 ≤ Fintype.card α) (c : α) {S : Subgroup (altPointStab c)}
    (hS : ∀ a b : altPointStab c, ⁅a, b⁆ ∈ S) : S = ⊤ := by
  have _ : IsSimpleGroup (altPointStab c) := isSimpleGroup_altPointStab hα c
  let T : Subgroup (altPointStab c) := ⊤
  have hcomm_ne : ⁅T, T⁆ ≠ ⊥ := by
    obtain ⟨a, b, hab⟩ := altPointStab_nonabelian hα c
    intro hbot
    have hmem : ⁅a, b⁆ ∈ ⁅T, T⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hbot] at hmem
    exact hab hmem
  have hcomm_top : ⁅T, T⁆ = ⊤ :=
    (Subgroup.Normal.eq_bot_or_eq_top _).resolve_left hcomm_ne
  rw [eq_top_iff, ← hcomm_top, Subgroup.commutator_le]
  intro a _ b _
  exact hS a b

lemma swap_mul_swap_mem_alt {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap b c ∈ alternatingGroup α :=
  Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨b, c, hbc, rfl⟩

lemma exists_not_mem_finset_of_card_lt {α : Type*} [Fintype α] {s : Finset α}
    (hs : s.card < Fintype.card α) : ∃ x : α, x ∉ s := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset α) ⊆ s := fun x _ ↦ h x
  have hle : Fintype.card α ≤ s.card := Finset.card_le_card hsub
  omega

lemma exists_alt_map_one {α : Type*} [Fintype α] [DecidableEq α] (hα : 3 ≤ Fintype.card α)
    (a b : α) : ∃ σ : alternatingGroup α, σ.1 a = b := by
  by_cases hab : a = b
  · subst hab; exact ⟨1, rfl⟩
  · have hcard : ({a, b} : Finset α).card < Fintype.card α := by
      have hle : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨c, hc⟩ := exists_not_mem_finset_of_card_lt hcard
    have hca : c ≠ a := fun h ↦ hc (by simp [h])
    have hcb : c ≠ b := fun h ↦ hc (by simp [h])
    refine ⟨⟨Equiv.swap b c * Equiv.swap c a, swap_mul_swap_mem_alt hcb.symm hca⟩, ?_⟩
    change Equiv.swap b c (Equiv.swap c a a) = b
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]

lemma exists_alt_map_two {α : Type*} [Fintype α] [DecidableEq α] (hα : 4 ≤ Fintype.card α)
    {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : alternatingGroup α, σ.1 a₁ = b₁ ∧ σ.1 a₂ = b₂ := by
  obtain ⟨σ₁, hσ₁⟩ := exists_alt_map_one (by omega) a₁ b₁
  set y := σ₁.1 a₂
  have hyb₁ : y ≠ b₁ := fun h ↦ ha (σ₁.1.injective (hσ₁.trans h.symm))
  by_cases hyb₂ : y = b₂
  · exact ⟨σ₁, hσ₁, hyb₂⟩
  · have hcard : ({b₁, b₂, y} : Finset α).card < Fintype.card α := by
      have hle : ({b₁, b₂, y} : Finset α).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      omega
    obtain ⟨c, hc⟩ := exists_not_mem_finset_of_card_lt hcard
    have hcb₁ : c ≠ b₁ := fun h ↦ hc (by simp [h])
    have hcb₂ : c ≠ b₂ := fun h ↦ hc (by simp [h])
    have hcy : c ≠ y := fun h ↦ hc (by simp [h])
    let σ₂ : alternatingGroup α :=
      ⟨Equiv.swap b₂ c * Equiv.swap c y, swap_mul_swap_mem_alt hcb₂.symm hcy⟩
    refine ⟨σ₂ * σ₁, ?_, ?_⟩
    · change Equiv.swap b₂ c (Equiv.swap c y (σ₁.1 a₁)) = b₁
      rw [hσ₁, Equiv.swap_apply_of_ne_of_ne hcb₁.symm hyb₁.symm,
        Equiv.swap_apply_of_ne_of_ne hb hcb₁.symm]
    · change Equiv.swap b₂ c (Equiv.swap c y y) = b₂
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]

lemma exists_altPointStab_map {α : Type*} [Fintype α] [DecidableEq α] (hα : 4 ≤ Fintype.card α)
    {c a b : α} (ha : a ≠ c) (hb : b ≠ c) :
    ∃ σ : altPointStab c, σ.1.1 a = b := by
  obtain ⟨σ, h1, h2⟩ := exists_alt_map_two hα ha.symm hb.symm
  exact ⟨⟨σ, h1⟩, h2⟩

lemma iSup_altPointStab_eq_top {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 4 ≤ Fintype.card α) : ⨆ c : α, altPointStab c = ⊤ := by
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  rintro σ hσ
  have hcard : σ.1.support.card < Fintype.card α := by
    have h3 : σ.1.support.card = 3 := hσ.card_support
    omega
  obtain ⟨c, hc⟩ := exists_not_mem_finset_of_card_lt hcard
  have hfix : σ.1 c = c := Equiv.Perm.notMem_support.mp hc
  exact le_iSup altPointStab c hfix

end AltPointStab

/-! ### 3. Sphere Local-Permutation Homomorphism and Base Case (`r = 1`) -/

section LocalToGlobal

namespace AltTreeGroup

lemma card_prod_bool_ge {X : Type*} [Fintype X] (hX : 3 ≤ Fintype.card X) :
    6 ≤ Fintype.card (X × Bool) := by
  rw [Fintype.card_prod, Fintype.card_bool]
  omega

lemma invLetterPerm_apply_apply {X : Type*} (l : X × Bool) :
    invLetterPerm X (invLetterPerm X l) = l := by
  rcases l with ⟨x, b⟩
  exact Prod.ext rfl (Bool.not_not b)

lemma invLetterPerm_mul_self {X : Type*} : invLetterPerm X * invLetterPerm X = 1 :=
  Equiv.ext invLetterPerm_apply_apply

lemma wordDist_mul_left_self {X : Type*} [DecidableEq X] (p z : FreeGroup X) :
    wordDist p (p * z) = FreeGroup.norm z := by
  have h := wordDist_mul_left p 1 z
  rw [mul_one, wordDist_one_left] at h
  exact h

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma invLetterPerm_conj_mem_alt {τ : Equiv.Perm (X × Bool)}
    (hτ : τ ∈ alternatingGroup (X × Bool)) :
    invLetterPerm X * τ * invLetterPerm X ∈ alternatingGroup (X × Bool) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul,
    Equiv.Perm.mem_alternatingGroup.mp hτ, mul_one]
  exact Int.units_mul_self _

lemma ne_one_of_mem_sphere {r : ℕ} (hr : 1 ≤ r) {u : FreeGroup X} (hu : u ∈ sphere X r) :
    u ≠ 1 := by
  intro h
  have hn : FreeGroup.norm u = r := mem_sphere_iff.mp hu
  subst h
  rw [FreeGroup.norm_one] at hn
  omega

lemma norm_eq_of_mem_ballStab_zero {g : AltTreeGroup X} (hg : g ∈ ballStab X 0)
    (u : FreeGroup X) : FreeGroup.norm (g u) = FreeGroup.norm u := by
  have h1 : g 1 = 1 := mem_ballStab_zero_iff.mp hg
  have hd := wordDist_map g.toIso 1 u
  rw [wordDist_one_left] at hd
  change wordDist (g 1) (g u) = FreeGroup.norm u at hd
  rw [h1, wordDist_one_left] at hd
  exact hd

lemma ballStab_conj_mem {r : ℕ} {k g : AltTreeGroup X} (hk : k ∈ ballStab X 0)
    (hg : g ∈ ballStab X r) : k * g * k⁻¹ ∈ ballStab X r := by
  rw [mem_ballStab_iff]
  intro u hu
  have hkinv : k⁻¹ ∈ ballStab X 0 := inv_mem hk
  have hku : k⁻¹ u ∈ ball X r := by
    rw [mem_ball_iff, norm_eq_of_mem_ballStab_zero hkinv u]
    exact mem_ball_iff.mp hu
  change k (g (k⁻¹ u)) = u
  rw [mem_ballStab_iff.mp hg (k⁻¹ u) hku, k.apply_inv_apply]

lemma locPerm_conj {k g : AltTreeGroup X} {u : FreeGroup X}
    (hg : g (k⁻¹ u) = k⁻¹ u) :
    locPerm (k * g * k⁻¹) u =
      locPerm k (k⁻¹ u) * locPerm g (k⁻¹ u) * (locPerm k (k⁻¹ u))⁻¹ := by
  rw [locPerm_mul, locPerm_mul, hg, locPerm_inv]

omit [Fintype X] [DecidableEq X] in
lemma freeCayleyColor_congr {u₁ u₂ w₁ w₂ : FreeGroup X}
    (h₁ : (freeCayleyTree X).Adj u₁ w₁) (h₂ : (freeCayleyTree X).Adj u₂ w₂)
    (hu : u₁ = u₂) (hw : w₁ = w₂) :
    freeCayleyColor X u₁ ⟨w₁, h₁⟩ = freeCayleyColor X u₂ ⟨w₂, h₂⟩ := by
  subst hu; subst hw; rfl

lemma apply_eq_of_freeCayleyColor_eq {g : AltTreeGroup X} {u w z : FreeGroup X}
    (hadj : (freeCayleyTree X).Adj u w) (hadjz : (freeCayleyTree X).Adj u z)
    (hu : g u = u) (hc : locPerm g u (freeCayleyColor X u ⟨w, hadj⟩) =
      freeCayleyColor X u ⟨z, hadjz⟩) : g w = z := by
  have h := freeCayleyColor_apply g hadj
  have h' : freeCayleyColor X u ⟨g w, hu ▸ (g.map_adj).mpr hadj⟩ =
      freeCayleyColor X u ⟨z, hadjz⟩ := by
    rw [← hc, ← h]
    exact freeCayleyColor_congr _ _ hu.symm rfl
  exact congrArg Subtype.val ((freeCayleyColor X u).injective h')

lemma apply_adj_eq_of_locPerm {g₁ g₂ : AltTreeGroup X} {u w : FreeGroup X}
    (hadj : (freeCayleyTree X).Adj u w) (hu : g₁ u = g₂ u) (hloc : locPerm g₁ u = locPerm g₂ u) :
    g₁ w = g₂ w := by
  have h1 := freeCayleyColor_apply g₁ hadj
  have h2 := freeCayleyColor_apply g₂ hadj
  have h3 : freeCayleyColor X (g₁ u) ⟨g₁ w, (g₁.map_adj).mpr hadj⟩ =
      freeCayleyColor X (g₁ u) ⟨g₂ w, hu ▸ (g₂.map_adj).mpr hadj⟩ := by
    rw [h1, hloc, ← h2]
    exact freeCayleyColor_congr _ _ hu.symm rfl
  exact congrArg Subtype.val ((freeCayleyColor X (g₁ u)).injective h3)

lemma eq_on_ball_succ_of_locPerm {r : ℕ} {g₁ g₂ : AltTreeGroup X}
    (h1 : g₁ 1 = g₂ 1) (hloc : ∀ u ∈ ball X r, locPerm g₁ u = locPerm g₂ u) :
    ∀ u ∈ ball X (r + 1), g₁ u = g₂ u := by
  intro u hu
  have hnorm : FreeGroup.norm u ≤ r + 1 := mem_ball_iff.mp hu
  suffices ∀ n ≤ r + 1, ∀ v : FreeGroup X, FreeGroup.norm v = n → g₁ v = g₂ v from
    this (FreeGroup.norm u) hnorm u rfl
  intro n
  induction n with
  | zero =>
    intro _ v hv
    rw [FreeGroup.norm_eq_zero.mp hv]
    exact h1
  | succ k ih =>
    intro hk v hv
    have hvne : v ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hv; omega
    have hpn : FreeGroup.norm (parent v) = k := by
      have h := norm_parent_add_one hvne; omega
    have hp_ball : parent v ∈ ball X r := mem_ball_iff.mpr (by omega)
    have hp_eq : g₁ (parent v) = g₂ (parent v) := ih (by omega) (parent v) hpn
    exact apply_adj_eq_of_locPerm (adj_parent hvne).symm hp_eq (hloc (parent v) hp_ball)

lemma locPerm_eq_one_of_fix_neighbors {g : AltTreeGroup X} {u : FreeGroup X}
    (hu : g u = u) (hnb : ∀ w, (freeCayleyTree X).Adj u w → g w = w) :
    locPerm g u = 1 := by
  apply Equiv.ext
  intro l
  let w := ((freeCayleyColor X u).symm l).1
  have hadj : (freeCayleyTree X).Adj u w := ((freeCayleyColor X u).symm l).2
  have hc := freeCayleyColor_apply g hadj
  have hcl : freeCayleyColor X u ⟨w, hadj⟩ = l := (freeCayleyColor X u).apply_symm_apply l
  rw [hcl] at hc
  rw [← hc]
  have hgw : g w = w := hnb w hadj
  have h' : freeCayleyColor X (g u) ⟨g w, (g.map_adj).mpr hadj⟩ =
      freeCayleyColor X u ⟨w, hadj⟩ :=
    freeCayleyColor_congr _ _ hu hgw
  rw [h', hcl]; rfl

lemma mem_ballStab_succ_iff {r : ℕ} {g : AltTreeGroup X} :
    g ∈ ballStab X (r + 1) ↔ g ∈ ballStab X r ∧ ∀ u ∈ sphere X r, locPerm g u = 1 := by
  constructor
  · intro hg
    refine ⟨ballStab_antitone (Nat.le_succ r) hg, fun u hu ↦ ?_⟩
    have hun : FreeGroup.norm u = r := mem_sphere_iff.mp hu
    apply locPerm_eq_one_of_fix_neighbors
      (mem_ballStab_iff.mp hg u (mem_ball_iff.mpr (by omega)))
    intro w hadj
    have hwn : FreeGroup.norm w ≤ r + 1 := by
      have hd := wordDist_adj_diff_one hadj 1
      rw [wordDist_one_right, wordDist_one_right] at hd
      omega
    exact mem_ballStab_iff.mp hg w (mem_ball_iff.mpr hwn)
  · rintro ⟨hg, hsp⟩
    rw [mem_ballStab_iff]
    apply eq_on_ball_succ_of_locPerm (g₁ := g) (g₂ := 1)
      (mem_ballStab_zero_iff.mp (ballStab_antitone (Nat.zero_le r) hg))
    intro u hu
    rw [locPerm_one]
    have hun : FreeGroup.norm u ≤ r := mem_ball_iff.mp hu
    rcases lt_or_eq_of_le hun with hlt | heq
    · apply locPerm_eq_one_of_fix_neighbors (mem_ballStab_iff.mp hg u hu)
      intro w hadj
      have hwn : FreeGroup.norm w ≤ r := by
        have hd := wordDist_adj_diff_one hadj 1
        rw [wordDist_one_right, wordDist_one_right] at hd
        omega
      exact mem_ballStab_iff.mp hg w (mem_ball_iff.mpr hwn)
    · exact hsp u (mem_sphere_iff.mpr heq)

lemma locPerm_eq_one_of_mem_ballStab_succ {r : ℕ} {g : AltTreeGroup X}
    (hg : g ∈ ballStab X (r + 1)) {u : FreeGroup X} (hu : u ∈ ball X r) :
    locPerm g u = 1 := by
  apply locPerm_eq_one_of_fix_neighbors
    (mem_ballStab_iff.mp hg u (mem_ball_iff.mpr ((mem_ball_iff.mp hu).trans (Nat.le_succ r))))
  intro w hadj
  have hwn : FreeGroup.norm w ≤ r + 1 := by
    have hd := wordDist_adj_diff_one hadj 1
    rw [wordDist_one_right, wordDist_one_right] at hd
    have := mem_ball_iff.mp hu
    omega
  exact mem_ballStab_iff.mp hg w (mem_ball_iff.mpr hwn)

lemma locPerm_mem_altPointStab {r : ℕ} (hr : 1 ≤ r) {g : AltTreeGroup X}
    (hg : g ∈ ballStab X r) {u : FreeGroup X} (hu : u ∈ sphere X r) :
    (⟨locPerm g u, g.locPerm_mem u⟩ : alternatingGroup (X × Bool)) ∈
      altPointStab (parentColor u (ne_one_of_mem_sphere hr hu)) := by
  have hne := ne_one_of_mem_sphere hr hu
  have hun : FreeGroup.norm u = r := mem_sphere_iff.mp hu
  have hpn : FreeGroup.norm (parent u) ≤ r := by
    have := norm_parent_add_one hne; omega
  have hgu : g u = u := mem_ballStab_iff.mp hg u (mem_ball_iff.mpr hun.le)
  have hgp : g (parent u) = parent u := mem_ballStab_iff.mp hg (parent u) (mem_ball_iff.mpr hpn)
  change locPerm g u (parentColor u hne) = parentColor u hne
  rw [parentColor_def, ← freeCayleyColor_apply g (adj_parent hne)]
  exact freeCayleyColor_congr _ _ hgu hgp

/-- If `H ⊓ ballStab X 0` is infinite, then `H ⊓ ballStab X r` is infinite for every radius `r`. -/
lemma infinite_inf_ballStab {H : Subgroup (AltTreeGroup X)}
    (hinf : Infinite ↥(H ⊓ ballStab X 0)) (r : ℕ) :
    Infinite ↥(H ⊓ ballStab X r) := by
  by_contra hfin
  have hfin' : Finite ↥(H ⊓ ballStab X r) := not_infinite_iff_finite.mp hfin
  let rest : ↥(H ⊓ ballStab X 0) → (ball X r → ball X r) := fun g u ↦
    ⟨g.1 u.1, mem_ball_iff.mpr (by
      rw [norm_eq_of_mem_ballStab_zero g.2.2 u.1]
      exact mem_ball_iff.mp u.2)⟩
  have hfin_cod : Finite (ball X r → ball X r) := inferInstance
  have hfib_fin : ∀ f : ball X r → ball X r, Finite {g : ↥(H ⊓ ballStab X 0) // rest g = f} := by
    intro f
    by_cases hne : Nonempty {g : ↥(H ⊓ ballStab X 0) // rest g = f}
    · rcases hne with ⟨⟨g₀, hg₀⟩⟩
      let toStab : {g : ↥(H ⊓ ballStab X 0) // rest g = f} → ↥(H ⊓ ballStab X r) :=
        fun ⟨g, hg⟩ ↦
          ⟨g₀.1⁻¹ * g.1, H.mul_mem (H.inv_mem g₀.2.1) g.2.1, mem_ballStab_iff.mpr fun u hu ↦ by
            have hgf : g.1 u = g₀.1 u := by
              have h1 := congrArg (fun φ ↦ (φ ⟨u, hu⟩).1) (hg.trans hg₀.symm)
              exact h1
            change g₀.1⁻¹ (g.1 u) = u
            rw [hgf, g₀.1.inv_apply_apply]⟩
      have hinj : Function.Injective toStab := by
        rintro ⟨g₁, _⟩ ⟨g₂, _⟩ h
        have hval : g₀.1⁻¹ * g₁.1 = g₀.1⁻¹ * g₂.1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (mul_left_cancel hval))
      exact @Finite.of_injective _ _ hfin' toStab hinj
    · exact @Finite.of_subsingleton _ ⟨fun a _ ↦ False.elim (hne ⟨a⟩)⟩
  have hfin0 : Finite ↥(H ⊓ ballStab X 0) := by
    let e : ↥(H ⊓ ballStab X 0) ≃ Σ f : ball X r → ball X r,
        {g : ↥(H ⊓ ballStab X 0) // rest g = f} :=
      (Equiv.sigmaFiberEquiv rest).symm
    have _ := hfin_cod
    have _ := hfib_fin
    exact Finite.of_equiv _ e.symm
  exact not_finite ↥(H ⊓ ballStab X 0)

/-- The sphere local-permutation homomorphism `Φ_r` on `H ⊓ ballStab X r` for `r ≥ 1`. -/
noncomputable def spherePhi (H : Subgroup (AltTreeGroup X)) {r : ℕ} (hr : 1 ≤ r) :
    ↥(H ⊓ ballStab X r) →*
      ∀ u : sphere X r, altPointStab (parentColor u.1 (ne_one_of_mem_sphere hr u.2)) where
  toFun g u := ⟨⟨locPerm g.1 u.1, g.1.locPerm_mem u.1⟩, locPerm_mem_altPointStab hr g.2.2 u.2⟩
  map_one' := by
    funext u
    apply Subtype.ext; apply Subtype.ext
    exact locPerm_one u.1
  map_mul' g₁ g₂ := by
    funext u
    apply Subtype.ext; apply Subtype.ext
    have hu : g₂.1 u.1 = u.1 :=
      mem_ballStab_iff.mp g₂.2.2 u.1 (mem_ball_iff.mpr (mem_sphere_iff.mp u.2).le)
    change locPerm (g₁.1 * g₂.1) u.1 = locPerm g₁.1 u.1 * locPerm g₂.1 u.1
    rw [locPerm_mul, hu]

lemma spherePhi_apply (H : Subgroup (AltTreeGroup X)) {r : ℕ} (hr : 1 ≤ r)
    (g : ↥(H ⊓ ballStab X r)) (u : sphere X r) :
    (spherePhi H hr g u).1.1 = locPerm g.1 u.1 := rfl

/-- For `k ∈ ballStab X 0` and `u ≠ 1`, the local permutation `locPerm k u` maps `parentColor u`
to `parentColor (k u)`. -/
lemma parentColor_apply_of_mem_ballStab_zero {k : AltTreeGroup X} (hk : k ∈ ballStab X 0)
    {u : FreeGroup X} (hu : u ≠ 1) :
    locPerm k u (parentColor u hu) =
      parentColor (k u)
        (fun h ↦ hu (k.toIso.injective (h.trans (mem_ballStab_zero_iff.mp hk).symm))) := by
  have hk1 : k 1 = 1 := mem_ballStab_zero_iff.mp hk
  have hkne : k u ≠ 1 := fun h ↦ hu (k.toIso.injective (h.trans hk1.symm))
  have hpar : k (parent u) = parent (k u) := by
    apply parent_unique ((k.map_adj).mpr (adj_parent hu))
    rw [norm_eq_of_mem_ballStab_zero hk (parent u), norm_eq_of_mem_ballStab_zero hk u]
    have := norm_parent_add_one hu
    omega
  rw [parentColor_def, ← freeCayleyColor_apply k (adj_parent hu), parentColor_def]
  congr 1
  exact Subtype.ext hpar

lemma firstStep_map_of_mem_ballStab_zero {k : AltTreeGroup X} (hk : k ∈ ballStab X 0)
    {u : FreeGroup X} (hu : u ≠ 1) :
    firstStep (k u) (fun h ↦ hu (k.toIso.injective (h.trans (mem_ballStab_zero_iff.mp hk).symm))) =
      k (firstStep u hu) := by
  have hk1 : k 1 = 1 := mem_ballStab_zero_iff.mp hk
  have hkne : k u ≠ 1 := fun h ↦ hu (k.toIso.injective (h.trans hk1.symm))
  apply (firstStep_unique hkne _ _).symm
  · rw [← hk1]; exact (k.map_adj).mpr (adj_one_firstStep hu)
  · rw [wordDist_map k.toIso, norm_eq_of_mem_ballStab_zero hk u]
    have := wordDist_firstStep_add_one hu; omega

lemma parent_mul_firstStep {r : ℕ} (hr : 1 ≤ r) {w : FreeGroup X} (hw : w ∈ sphere X (r + 1)) :
    parent w = firstStep w (ne_one_of_mem_sphere (by omega) hw) *
      parent ((firstStep w (ne_one_of_mem_sphere (by omega) hw))⁻¹ * w) := by
  have hwne := ne_one_of_mem_sphere (by omega) hw
  set v₀ := firstStep w hwne
  set w' := v₀⁻¹ * w
  have hw_norm : FreeGroup.norm w = r + 1 := mem_sphere_iff.mp hw
  have hw'_norm : FreeGroup.norm w' = r := by
    have h1 := wordDist_firstStep_add_one hwne
    change wordDist v₀ w + 1 = FreeGroup.norm w at h1
    have h2 : FreeGroup.norm w' = wordDist v₀ w := by
      rw [← wordDist_one_left, ← wordDist_mul_left v₀, mul_one, mul_inv_cancel_left]
    omega
  have hw'ne : w' ≠ 1 := by intro h; rw [h, FreeGroup.norm_one] at hw'_norm; omega
  have hv₀_norm : FreeGroup.norm v₀ = 1 := by
    rw [← wordDist_one_left, wordDist_eq_one_iff_adj]
    exact adj_one_firstStep hwne
  have hadj : (freeCayleyTree X).Adj w (v₀ * parent w') := by
    have h := (leftTrans v₀).map_adj_iff.mpr (adj_parent hw'ne)
    simpa [leftTrans_apply, w'] using h
  apply (parent_unique hadj _).symm
  have htri : wordDist 1 (v₀ * parent w') ≤ wordDist 1 v₀ + wordDist v₀ (v₀ * parent w') :=
    wordDist_triangle 1 v₀ (v₀ * parent w')
  rw [wordDist_one_left, wordDist_one_left] at htri
  have hd : wordDist v₀ (v₀ * parent w') = FreeGroup.norm (parent w') :=
    wordDist_mul_left_self v₀ (parent w')
  have hp' : FreeGroup.norm (parent w') + 1 = r := by
    rw [← hw'_norm]; exact norm_parent_add_one hw'ne
  omega

lemma parentColor_mul_firstStep {r : ℕ} (hr : 1 ≤ r) {w : FreeGroup X}
    (hw : w ∈ sphere X (r + 1)) :
    parentColor w (ne_one_of_mem_sphere (by omega) hw) =
      invLetterPerm X (parentColor ((firstStep w (ne_one_of_mem_sphere (by omega) hw))⁻¹ * w)
        (by
          have hwne := ne_one_of_mem_sphere (by omega) hw
          have h1 := wordDist_firstStep_add_one hwne
          have hwn : FreeGroup.norm w = r + 1 := mem_sphere_iff.mp hw
          intro h
          have h2 : FreeGroup.norm ((firstStep w hwne)⁻¹ * w) = wordDist (firstStep w hwne) w := by
            rw [← wordDist_one_left, ← wordDist_mul_left (firstStep w hwne), mul_one,
              mul_inv_cancel_left]
          rw [h, FreeGroup.norm_one] at h2
          omega)) := by
  have hwne := ne_one_of_mem_sphere (by omega) hw
  set v₀ := firstStep w hwne
  set w' := v₀⁻¹ * w
  have hw'_norm : FreeGroup.norm w' = r := by
    have h1 : wordDist v₀ w + 1 = FreeGroup.norm w := wordDist_firstStep_add_one hwne
    have hwn : FreeGroup.norm w = r + 1 := mem_sphere_iff.mp hw
    have h2 : FreeGroup.norm w' = wordDist v₀ w := by
      rw [← wordDist_one_left, ← wordDist_mul_left v₀, mul_one, mul_inv_cancel_left]
    omega
  have hw'ne : w' ≠ 1 := by intro h; rw [h, FreeGroup.norm_one] at hw'_norm; omega
  have hv₀_norm : FreeGroup.norm v₀ = 1 := by
    rw [← wordDist_one_left, wordDist_eq_one_iff_adj]
    exact adj_one_firstStep hwne
  have hv₀_odd : freeGroupParity X v₀ ≠ 1 := by
    rw [freeGroupParity_ne_one_iff_odd_norm, hv₀_norm]
    exact odd_one
  have hpar : parent w = v₀ * parent w' := parent_mul_firstStep hr hw
  have hloc : localPerm (freeCayleyColor X) (leftTrans v₀) w' = invLetterPerm X := by
    rw [localPerm_freeCayleyColor_leftTrans]
    simp only [hv₀_odd, ↓reduceIte]
  have hc' : localPerm (freeCayleyColor X) (leftTrans v₀) w' (parentColor w' hw'ne) =
      parentColor w hwne := by
    rw [parentColor_def, parentColor_def]
    change freeCayleyColor X (leftTrans v₀ w')
      ⟨leftTrans v₀ (((freeCayleyColor X w').symm
        (freeCayleyColor X w' ⟨parent w', adj_parent hw'ne⟩)).1), _⟩ = _
    simp only [Equiv.symm_apply_apply]
    have hvw : leftTrans v₀ w' = w := mul_inv_cancel_left v₀ w
    have hvp : leftTrans v₀ (parent w') = parent w := hpar.symm
    exact freeCayleyColor_congr _ _ hvw hvp
  rw [hloc] at hc'
  exact hc'.symm

/-- Surjectivity of `spherePhi H` at radius `r = 1`, the base case of the Burger--Mozes
local-to-global induction. -/
lemma spherePhi_one_surj (hX : 3 ≤ Fintype.card X) {H : Subgroup (AltTreeGroup X)}
    (hconj : ∀ v : FreeGroup X, ∀ g ∈ H, conjLeftTrans v g ∈ H)
    (hloc : ∀ σ : alternatingGroup (X × Bool), ∃ g ∈ H ⊓ ballStab X 0, locPerm g 1 = σ.1)
    (hinf : Infinite ↥(H ⊓ ballStab X 0)) :
    Function.Surjective (spherePhi H (le_refl 1)) := by
  have h6 : 6 ≤ Fintype.card (X × Bool) := card_prod_bool_ge hX
  have _ : ∀ u : sphere X 1,
      IsSimpleGroup (altPointStab (parentColor u.1 (ne_one_of_mem_sphere le_rfl u.2))) :=
    fun u ↦ isSimpleGroup_altPointStab h6 _
  -- Step 1: Produce `u₀ ∈ sphere X 1` and `h ∈ H ⊓ ballStab X 1` with `locPerm h u₀ ≠ 1`.
  have hex_nontriv : ∃ u₀ : sphere X 1, ∃ h : ↥(H ⊓ ballStab X 1),
      spherePhi H le_rfl h u₀ ≠ 1 := by
    have hinf1 := infinite_inf_ballStab hinf 1
    obtain ⟨g, hg_ne⟩ := exists_ne (1 : ↥(H ⊓ ballStab X 1))
    have hg1_ne : g.1 ≠ 1 := fun h ↦ hg_ne (Subtype.ext h)
    have hex_w : ∃ n : ℕ, ∃ w : FreeGroup X, FreeGroup.norm w = n ∧ locPerm g.1 w ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hg1_ne
      apply eq_of_one_and_locPerm
      · exact mem_ballStab_zero_iff.mp (ballStab_antitone (Nat.zero_le 1) g.2.2)
      · intro w; rw [locPerm_one]; exact hall (FreeGroup.norm w) w rfl
    classical
    let n₀ := Nat.find hex_w
    have hn₀ : ∃ w : FreeGroup X, FreeGroup.norm w = n₀ ∧ locPerm g.1 w ≠ 1 :=
      Nat.find_spec hex_w
    have hmin : ∀ m < n₀, ∀ w : FreeGroup X, FreeGroup.norm w = m → locPerm g.1 w = 1 := by
      intro m hm w hwn
      by_contra hne
      exact Nat.find_min hex_w hm ⟨w, hwn, hne⟩
    obtain ⟨w, hwn, hwloc⟩ := hn₀
    have hn₀_pos : 1 ≤ n₀ := by
      by_contra h0
      have h0' : n₀ = 0 := by omega
      rw [h0'] at hwn
      rw [FreeGroup.norm_eq_zero.mp hwn] at hwloc
      exact hwloc (locPerm_eq_one_of_mem_ballStab_succ g.2.2 (mem_ball_iff.mpr (by simp)))
    have hwne : w ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hwn; omega
    have hg_ball : g.1 ∈ ballStab X n₀ := by
      rw [mem_ballStab_iff]
      have h1 : g.1 1 = (1 : AltTreeGroup X) 1 :=
        mem_ballStab_zero_iff.mp (ballStab_antitone (Nat.zero_le 1) g.2.2)
      have hloc_lt : ∀ y ∈ ball X (n₀ - 1), locPerm g.1 y = locPerm (1 : AltTreeGroup X) y := by
        intro y hy
        rw [locPerm_one]
        exact hmin (FreeGroup.norm y) (by have := mem_ball_iff.mp hy; omega) y rfl
      have heq := eq_on_ball_succ_of_locPerm h1 hloc_lt
      have hsub : n₀ - 1 + 1 = n₀ := by omega
      rw [hsub] at heq
      exact heq
    let p := parent w
    have hpn : FreeGroup.norm p = n₀ - 1 := by
      dsimp only [p]; have h1 := norm_parent_add_one hwne; rw [hwn] at h1; omega
    let h := conjLeftTrans p⁻¹ g.1
    have hhH : h ∈ H := hconj p⁻¹ g.1 g.2.1
    have hh_ball1 : h ∈ ballStab X 1 := by
      rw [mem_ballStab_iff]
      intro z hz
      have hzn : FreeGroup.norm z ≤ 1 := mem_ball_iff.mp hz
      have hpzn : FreeGroup.norm (p * z) ≤ n₀ := by
        have htri := wordDist_triangle 1 p (p * z)
        rw [wordDist_one_left, wordDist_one_left] at htri
        have hd : wordDist p (p * z) = FreeGroup.norm z := wordDist_mul_left_self p z
        omega
      change p⁻¹ * g.1 (p⁻¹⁻¹ * z) = z
      rw [inv_inv, mem_ballStab_iff.mp hg_ball (p * z) (mem_ball_iff.mpr hpzn),
        inv_mul_cancel_left]
    let u₀ : FreeGroup X := p⁻¹ * w
    have hu₀_norm : FreeGroup.norm u₀ = 1 := by
      rw [← wordDist_one_left, ← wordDist_mul_left p, mul_one, mul_inv_cancel_left,
        wordDist_eq_one_iff_adj]
      exact (adj_parent hwne).symm
    refine ⟨⟨u₀, mem_sphere_iff.mpr hu₀_norm⟩, ⟨h, hhH, hh_ball1⟩, ?_⟩
    intro htriv
    have hloc_h : locPerm h u₀ = 1 := congrArg (fun x ↦ x.1.1) htriv
    rw [locPerm_conjLeftTrans] at hloc_h
    have hpu₀ : p⁻¹⁻¹ * u₀ = w := by simp [u₀]
    rw [hpu₀] at hloc_h
    split_ifs at hloc_h with hp
    · exact hwloc hloc_h
    · apply hwloc
      calc locPerm g.1 w = invLetterPerm X * (invLetterPerm X * locPerm g.1 w *
            invLetterPerm X) * invLetterPerm X := by
            rw [← mul_assoc, ← mul_assoc, invLetterPerm_mul_self, one_mul, mul_assoc,
              invLetterPerm_mul_self, mul_one]
        _ = invLetterPerm X * 1 * invLetterPerm X := by rw [hloc_h]
        _ = 1 := by rw [mul_one, invLetterPerm_mul_self]
  -- Step 2: Single-coordinate surjectivity at `u₀`, then at every `u ∈ sphere X 1`.
  obtain ⟨u₀, h₀, hh₀_ne⟩ := hex_nontriv
  have hsurj_u₀ : ∀ τ : altPointStab (parentColor u₀.1 (ne_one_of_mem_sphere le_rfl u₀.2)),
      ∃ h : ↥(H ⊓ ballStab X 1), spherePhi H le_rfl h u₀ = τ := by
    let P : Subgroup (altPointStab (parentColor u₀.1 (ne_one_of_mem_sphere le_rfl u₀.2))) :=
      ((Pi.evalMonoidHom _ u₀).comp (spherePhi H le_rfl)).range
    have hP_ne : P ≠ ⊥ := by
      intro hbot
      have hmem : spherePhi H le_rfl h₀ u₀ ∈ P := ⟨h₀, rfl⟩
      rw [hbot] at hmem
      exact hh₀_ne hmem
    have hP_norm : P.Normal :=
      { conj_mem := by
          rintro _ ⟨h, rfl⟩ τ
          have hu₀_ne := ne_one_of_mem_sphere le_rfl u₀.2
          have hu₀_norm : FreeGroup.norm u₀.1 = 1 := mem_sphere_iff.mp u₀.2
          have hu₀_odd : freeGroupParity X u₀.1 ≠ 1 := by
            rw [freeGroupParity_ne_one_iff_odd_norm, hu₀_norm]; exact odd_one
          let σ : alternatingGroup (X × Bool) :=
            ⟨invLetterPerm X * τ.1.1 * invLetterPerm X, invLetterPerm_conj_mem_alt τ.1.2⟩
          obtain ⟨k₀, hk₀, hk₀_loc⟩ := hloc σ
          let k := conjLeftTrans u₀.1 k₀
          have hkH : k ∈ H := hconj u₀.1 k₀ hk₀.1
          have hku₀ : k u₀.1 = u₀.1 := by
            change u₀.1 * k₀ (u₀.1⁻¹ * u₀.1) = u₀.1
            rw [inv_mul_cancel, mem_ballStab_zero_iff.mp hk₀.2, mul_one]
          have hkloc : locPerm k u₀.1 = τ.1.1 := by
            rw [locPerm_conjLeftTrans]
            simp only [hu₀_odd, ↓reduceIte, inv_mul_cancel, hk₀_loc]
            change invLetterPerm X * (invLetterPerm X * τ.1.1 * invLetterPerm X) *
              invLetterPerm X = τ.1.1
            rw [← mul_assoc, ← mul_assoc, invLetterPerm_mul_self, one_mul, mul_assoc,
              invLetterPerm_mul_self, mul_one]
          have hpar1 : parent u₀.1 = 1 := by
            have := norm_parent_add_one hu₀_ne
            exact FreeGroup.norm_eq_zero.mp (by omega)
          have hk1 : k 1 = 1 := by
            have hadj : (freeCayleyTree X).Adj u₀.1 1 := hpar1 ▸ adj_parent hu₀_ne
            have hpc : freeCayleyColor X u₀.1 ⟨1, hadj⟩ = parentColor u₀.1 hu₀_ne := by
              rw [parentColor_def]; congr 1; exact Subtype.ext hpar1.symm
            exact apply_eq_of_freeCayleyColor_eq hadj hadj hku₀
              (by rw [hpc, hkloc, τ.2])
          have hk_ball0 : k ∈ ballStab X 0 := mem_ballStab_zero_iff.mpr hk1
          have hkh_mem : k * h.1 * k⁻¹ ∈ H ⊓ ballStab X 1 :=
            ⟨H.mul_mem (H.mul_mem hkH h.2.1) (H.inv_mem hkH), ballStab_conj_mem hk_ball0 h.2.2⟩
          refine ⟨⟨k * h.1 * k⁻¹, hkh_mem⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          change locPerm (k * h.1 * k⁻¹) u₀.1 = τ.1.1 * locPerm h.1 u₀.1 * (τ.1.1)⁻¹
          have hkinv : k⁻¹ u₀.1 = u₀.1 := by
            calc k⁻¹ u₀.1 = k⁻¹ (k u₀.1) := by rw [hku₀]
              _ = u₀.1 := k.inv_apply_apply u₀.1
          have hhu₀ : h.1 u₀.1 = u₀.1 :=
            mem_ballStab_iff.mp h.2.2 u₀.1 (mem_ball_iff.mpr hu₀_norm.le)
          rw [locPerm_conj (hkinv.symm ▸ hhu₀), hkinv, hkloc] }
    have hP_top : P = ⊤ := (hP_norm.eq_bot_or_eq_top).resolve_left hP_ne
    intro τ
    have hmem : τ ∈ P := by rw [hP_top]; trivial
    exact hmem
  have hsurj_all : ∀ u : sphere X 1,
      ∀ τ : altPointStab (parentColor u.1 (ne_one_of_mem_sphere le_rfl u.2)),
        ∃ h : ↥(H ⊓ ballStab X 1), spherePhi H le_rfl h u = τ := by
    intro u τ
    have hu₀_adj : (freeCayleyTree X).Adj 1 u₀.1 :=
      wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact mem_sphere_iff.mp u₀.2)
    have hu_adj : (freeCayleyTree X).Adj 1 u.1 :=
      wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact mem_sphere_iff.mp u.2)
    obtain ⟨σ, hσ⟩ := exists_alt_map_one (by omega)
      (freeCayleyColor X 1 ⟨u₀.1, hu₀_adj⟩) (freeCayleyColor X 1 ⟨u.1, hu_adj⟩)
    obtain ⟨k, hk, hkloc1⟩ := hloc σ
    have hk1 : k 1 = 1 := mem_ballStab_zero_iff.mp hk.2
    have hku₀ : k u₀.1 = u.1 :=
      apply_eq_of_freeCayleyColor_eq hu₀_adj hu_adj hk1 (by rw [hkloc1, hσ])
    have hku₀_inv : k⁻¹ u.1 = u₀.1 := by rw [← hku₀, k.inv_apply_apply]
    have hpc := parentColor_apply_of_mem_ballStab_zero hk.2 (ne_one_of_mem_sphere le_rfl u₀.2)
    have hpc' : locPerm k u₀.1 (parentColor u₀.1 (ne_one_of_mem_sphere le_rfl u₀.2)) =
        parentColor u.1 (ne_one_of_mem_sphere le_rfl u.2) := by
      rw [hpc]; congr 1
    let ρ : alternatingGroup (X × Bool) := ⟨locPerm k u₀.1, k.locPerm_mem u₀.1⟩
    let τ₀ : altPointStab (parentColor u₀.1 (ne_one_of_mem_sphere le_rfl u₀.2)) :=
      ⟨ρ⁻¹ * τ.1 * ρ, by
        change (locPerm k u₀.1)⁻¹ (τ.1.1 (locPerm k u₀.1
          (parentColor u₀.1 (ne_one_of_mem_sphere le_rfl u₀.2)))) = _
        rw [hpc', τ.2, ← hpc']
        exact (locPerm k u₀.1).symm_apply_apply _⟩
    obtain ⟨h, hh⟩ := hsurj_u₀ τ₀
    have hkh_mem : k * h.1 * k⁻¹ ∈ H ⊓ ballStab X 1 :=
      ⟨H.mul_mem (H.mul_mem hk.1 h.2.1) (H.inv_mem hk.1), ballStab_conj_mem hk.2 h.2.2⟩
    refine ⟨⟨k * h.1 * k⁻¹, hkh_mem⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have hhu₀ : h.1 u₀.1 = u₀.1 :=
      mem_ballStab_iff.mp h.2.2 u₀.1 (mem_ball_iff.mpr (mem_sphere_iff.mp u₀.2).le)
    change locPerm (k * h.1 * k⁻¹) u.1 = τ.1.1
    rw [locPerm_conj (hku₀_inv.symm ▸ hhu₀), hku₀_inv]
    have hh_eq : locPerm h.1 u₀.1 = (locPerm k u₀.1)⁻¹ * τ.1.1 * locPerm k u₀.1 :=
      congrArg (fun x ↦ x.1.1) hh
    rw [hh_eq]
    group
  -- Step 3: Pairwise surjectivity for all `u ≠ v ∈ sphere X 1`.
  have hpair : ∀ u v : sphere X 1, u ≠ v →
      ∀ (τ₁ : altPointStab (parentColor u.1 (ne_one_of_mem_sphere le_rfl u.2)))
        (τ₂ : altPointStab (parentColor v.1 (ne_one_of_mem_sphere le_rfl v.2))),
        ∃ h : ↥(H ⊓ ballStab X 1), spherePhi H le_rfl h u = τ₁ ∧ spherePhi H le_rfl h v = τ₂ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u₁, v₁, huv₁, τ₁, τ₂, hno⟩ := hnot
    let pairHom : ↥(H ⊓ ballStab X 1) →*
        altPointStab (parentColor u₁.1 (ne_one_of_mem_sphere le_rfl u₁.2)) ×
        altPointStab (parentColor v₁.1 (ne_one_of_mem_sphere le_rfl v₁.2)) :=
      MonoidHom.prod ((Pi.evalMonoidHom _ u₁).comp (spherePhi H le_rfl))
        ((Pi.evalMonoidHom _ v₁).comp (spherePhi H le_rfl))
    have hfst : pairHom.range.map (MonoidHom.fst _ _) = ⊤ := by
      rw [eq_top_iff]; intro a _; obtain ⟨h, hh⟩ := hsurj_all u₁ a
      exact ⟨pairHom h, ⟨h, rfl⟩, hh⟩
    have hsnd : pairHom.range.map (MonoidHom.snd _ _) = ⊤ := by
      rw [eq_top_iff]; intro b _; obtain ⟨h, hh⟩ := hsurj_all v₁ b
      exact ⟨pairHom h, ⟨h, rfl⟩, hh⟩
    have hnot_top : pairHom.range ≠ ⊤ := by
      intro htop
      have hmem : (τ₁, τ₂) ∈ pairHom.range := by rw [htop]; trivial
      rcases hmem with ⟨h, hh⟩
      exact hno h (congrArg Prod.fst hh) (congrArg Prod.snd hh)
    have hcoupled₁ : ∀ h : ↥(H ⊓ ballStab X 1),
        locPerm h.1 u₁.1 = 1 ↔ locPerm h.1 v₁.1 = 1 := by
      have hc := (subdirect_pair_eq_top_or_coupled hfst hsnd).resolve_left hnot_top
      intro h
      have hiff := hc (spherePhi H le_rfl h u₁) (spherePhi H le_rfl h v₁) ⟨h, rfl⟩
      constructor <;> intro heq
      · exact congrArg (fun x ↦ x.1.1) (hiff.mp (Subtype.ext (Subtype.ext heq)))
      · exact congrArg (fun x ↦ x.1.1) (hiff.mpr (Subtype.ext (Subtype.ext heq)))
    -- 2-transitivity of `Alt(X × Bool)` propagates coupling to EVERY distinct pair `(u, v)`.
    have hcoupled : ∀ u v : sphere X 1, ∀ h : ↥(H ⊓ ballStab X 1),
        locPerm h.1 u.1 = 1 → locPerm h.1 v.1 = 1 := by
      intro u v h hlu
      by_cases huv : u = v
      · subst huv; exact hlu
      · have hu₁_adj : (freeCayleyTree X).Adj 1 u₁.1 :=
          wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact mem_sphere_iff.mp u₁.2)
        have hv₁_adj : (freeCayleyTree X).Adj 1 v₁.1 :=
          wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact mem_sphere_iff.mp v₁.2)
        have hu_adj : (freeCayleyTree X).Adj 1 u.1 :=
          wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact mem_sphere_iff.mp u.2)
        have hv_adj : (freeCayleyTree X).Adj 1 v.1 :=
          wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact mem_sphere_iff.mp v.2)
        have hne1 : freeCayleyColor X 1 ⟨u₁.1, hu₁_adj⟩ ≠ freeCayleyColor X 1 ⟨v₁.1, hv₁_adj⟩ :=
          fun heq ↦ huv₁ (Subtype.ext (congrArg (fun x : (freeCayleyTree X).neighborSet 1 ↦ x.1)
            ((freeCayleyColor X 1).injective heq)))
        have hne2 : freeCayleyColor X 1 ⟨u.1, hu_adj⟩ ≠ freeCayleyColor X 1 ⟨v.1, hv_adj⟩ :=
          fun heq ↦ huv (Subtype.ext (congrArg (fun x : (freeCayleyTree X).neighborSet 1 ↦ x.1)
            ((freeCayleyColor X 1).injective heq)))
        obtain ⟨σ, hσ1, hσ2⟩ := exists_alt_map_two (by omega) hne1 hne2
        obtain ⟨k, hk, hkloc1⟩ := hloc σ
        have hk1 : k 1 = 1 := mem_ballStab_zero_iff.mp hk.2
        have hku : k u₁.1 = u.1 :=
          apply_eq_of_freeCayleyColor_eq hu₁_adj hu_adj hk1 (by rw [hkloc1, hσ1])
        have hkv : k v₁.1 = v.1 :=
          apply_eq_of_freeCayleyColor_eq hv₁_adj hv_adj hk1 (by rw [hkloc1, hσ2])
        let h' : ↥(H ⊓ ballStab X 1) :=
          ⟨k⁻¹ * h.1 * k, H.mul_mem (H.mul_mem (H.inv_mem hk.1) h.2.1) hk.1,
            ballStab_conj_mem (inv_mem hk.2) h.2.2⟩
        have hhu : h.1 u.1 = u.1 :=
          mem_ballStab_iff.mp h.2.2 u.1 (mem_ball_iff.mpr (mem_sphere_iff.mp u.2).le)
        have hhv : h.1 v.1 = v.1 :=
          mem_ballStab_iff.mp h.2.2 v.1 (mem_ball_iff.mpr (mem_sphere_iff.mp v.2).le)
        have h'u₁ : locPerm h'.1 u₁.1 = 1 := by
          have h1 := locPerm_conj (k := k⁻¹) (g := h.1) (u := u₁.1) (by simpa [hku] using hhu)
          have h2 : k⁻¹ * h.1 * k = k⁻¹ * h.1 * (k⁻¹)⁻¹ := by simp
          change locPerm (k⁻¹ * h.1 * k) u₁.1 = 1
          rw [h2, h1, inv_inv, hku, hlu, mul_one, mul_inv_cancel]
        have h'v₁ : locPerm h'.1 v₁.1 = 1 := (hcoupled₁ h').mp h'u₁
        have h1 := locPerm_conj (k := k⁻¹) (g := h.1) (u := v₁.1) (by simpa [hkv] using hhv)
        have h2 : k⁻¹ * h.1 * k = k⁻¹ * h.1 * (k⁻¹)⁻¹ := by simp
        change locPerm (k⁻¹ * h.1 * k) v₁.1 = 1 at h'v₁
        rw [h2, h1, inv_inv, hkv] at h'v₁
        calc locPerm h.1 v.1 = (locPerm k⁻¹ v.1)⁻¹ * (locPerm k⁻¹ v.1 * locPerm h.1 v.1 *
              (locPerm k⁻¹ v.1)⁻¹) * locPerm k⁻¹ v.1 := by group
          _ = (locPerm k⁻¹ v.1)⁻¹ * 1 * locPerm k⁻¹ v.1 := by rw [h'v₁]
          _ = 1 := by group
    -- Coupling forces `H ⊓ ballStab X 2 = ⊥`, contradicting `infinite_inf_ballStab hinf 2`.
    have hstep : ∀ g ∈ H ⊓ ballStab X 2, ∀ v : FreeGroup X, FreeGroup.norm v = 1 →
        conjLeftTrans v⁻¹ g ∈ H ⊓ ballStab X 2 := by
      intro g hg v hvn
      have hv_adj : (freeCayleyTree X).Adj 1 v :=
        wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact hvn)
      have hconj_H : conjLeftTrans v⁻¹ g ∈ H := hconj v⁻¹ g hg.1
      have hconj_b1 : conjLeftTrans v⁻¹ g ∈ ballStab X 1 := by
        rw [mem_ballStab_iff]
        intro z hz
        have hzn : FreeGroup.norm z ≤ 1 := mem_ball_iff.mp hz
        have hvzn : FreeGroup.norm (v * z) ≤ 2 := by
          have htri := wordDist_triangle 1 v (v * z)
          rw [wordDist_one_left, wordDist_one_left] at htri
          have hd : wordDist v (v * z) = FreeGroup.norm z := wordDist_mul_left_self v z
          omega
        change v⁻¹ * g (v⁻¹⁻¹ * z) = z
        rw [inv_inv, mem_ballStab_iff.mp hg.2 (v * z) (mem_ball_iff.mpr hvzn), inv_mul_cancel_left]
      have hloc_vinv : locPerm (conjLeftTrans v⁻¹ g) v⁻¹ = 1 := by
        rw [locPerm_conjLeftTrans]
        have hv1 : v⁻¹⁻¹ * v⁻¹ = 1 := by simp
        rw [hv1, locPerm_eq_one_of_mem_ballStab_succ hg.2 (mem_ball_iff.mpr (by simp))]
        split_ifs
        · rfl
        · rw [mul_one, invLetterPerm_mul_self]
      have hvinv_sp : v⁻¹ ∈ sphere X 1 := mem_sphere_iff.mpr (by simpa using hvn)
      refine ⟨hconj_H, mem_ballStab_succ_iff.mpr ⟨hconj_b1, fun u hu ↦ ?_⟩⟩
      exact hcoupled ⟨v⁻¹, hvinv_sp⟩ ⟨u, hu⟩ ⟨conjLeftTrans v⁻¹ g, hconj_H, hconj_b1⟩ hloc_vinv
    have hall_ball2 : ∀ g ∈ H ⊓ ballStab X 2, ∀ w : FreeGroup X,
        conjLeftTrans w⁻¹ g ∈ H ⊓ ballStab X 2 := by
      intro g hg w
      suffices ∀ n, ∀ z : FreeGroup X, FreeGroup.norm z = n →
          conjLeftTrans z⁻¹ g ∈ H ⊓ ballStab X 2 from this (FreeGroup.norm w) w rfl
      intro n
      induction n with
      | zero =>
        intro z hz
        rw [FreeGroup.norm_eq_zero.mp hz, inv_one]
        have heq : conjLeftTrans (1 : FreeGroup X) g = g := by ext u; simp
        rwa [heq]
      | succ k ih =>
        intro z hz
        have hzne : z ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hz; omega
        have hpn : FreeGroup.norm (parent z) = k := by have := norm_parent_add_one hzne; omega
        have hstep1 := ih (parent z) hpn
        let s : FreeGroup X := (parent z)⁻¹ * z
        have hsn : FreeGroup.norm s = 1 := by
          rw [← wordDist_one_left, ← wordDist_mul_left (parent z), mul_one, mul_inv_cancel_left,
            wordDist_eq_one_iff_adj]
          exact (adj_parent hzne).symm
        have hstep2 := hstep _ hstep1 s hsn
        have hcomp : conjLeftTrans s⁻¹ (conjLeftTrans (parent z)⁻¹ g) = conjLeftTrans z⁻¹ g := by
          ext u
          change s⁻¹ * ((parent z)⁻¹ * g ((parent z)⁻¹⁻¹ * (s⁻¹⁻¹ * u))) = z⁻¹ * g (z⁻¹⁻¹ * u)
          have h1 : s⁻¹ * (parent z)⁻¹ = z⁻¹ := by simp [s]
          have h2 : (parent z)⁻¹⁻¹ * (s⁻¹⁻¹ * u) = z⁻¹⁻¹ * u := by simp [s, mul_assoc]
          rw [← mul_assoc, h1, h2]
        exact hcomp ▸ hstep2
    have hinf2 := infinite_inf_ballStab hinf 2
    obtain ⟨g, hg_ne⟩ := exists_ne (1 : ↥(H ⊓ ballStab X 2))
    apply hg_ne
    apply Subtype.ext
    apply eq_of_one_and_locPerm
    · exact mem_ballStab_zero_iff.mp (ballStab_antitone (Nat.zero_le 2) g.2.2)
    · intro w
      change locPerm g.1 w = locPerm (1 : AltTreeGroup X) w
      rw [locPerm_one]
      have hcw := hall_ball2 g.1 g.2 w
      have hloc1 : locPerm (conjLeftTrans w⁻¹ g.1) 1 = 1 :=
        locPerm_eq_one_of_mem_ballStab_succ hcw.2 (mem_ball_iff.mpr (by simp))
      rw [locPerm_conjLeftTrans] at hloc1
      simp only [inv_inv, mul_one] at hloc1
      split_ifs at hloc1 with hw
      · exact hloc1
      · calc locPerm g.1 w = invLetterPerm X * (invLetterPerm X * locPerm g.1 w *
              invLetterPerm X) * invLetterPerm X := by
              rw [← mul_assoc, ← mul_assoc, invLetterPerm_mul_self, one_mul, mul_assoc,
                invLetterPerm_mul_self, mul_one]
          _ = invLetterPerm X * 1 * invLetterPerm X := by rw [hloc1]
          _ = 1 := by rw [mul_one, invLetterPerm_mul_self]
  -- Step 4: Apply Ribet--Goursat.
  have hrange : (spherePhi H le_rfl).range = ⊤ :=
    subdirect_eq_top_of_pairwise_surj (fun u ↦ altPointStab_nonabelian h6 _)
      (fun u a ↦ by obtain ⟨h, hh⟩ := hsurj_all u a; exact ⟨spherePhi H le_rfl h, ⟨h, rfl⟩, hh⟩)
      (fun u v huv a b ↦ by
        obtain ⟨h, h1, h2⟩ := hpair u v huv a b
        exact ⟨spherePhi H le_rfl h, ⟨h, rfl⟩, h1, h2⟩)
  intro f
  have hf : f ∈ (spherePhi H le_rfl).range := by rw [hrange]; trivial
  exact hf


end AltTreeGroup

end LocalToGlobal

end Group.BurgerMozes
