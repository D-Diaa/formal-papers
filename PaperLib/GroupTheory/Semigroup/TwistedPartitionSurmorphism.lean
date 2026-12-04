module

public import PaperLib.GroupTheory.Semigroup.TwistedPartitionMonoid

import PaperLib.GroupTheory.Semigroup.GrahamHoughton

/-!
# Idempotent-Generated Submonoid and Surmorphisms of $\mathcal{P}_n^\Phi$

Formalizes the idempotent-generated submonoid characterization
$\langle E(\mathcal{P}_n^\Phi)\rangle = \{1\} \cup \{(i, a) : \mathrm{rank}(a) \le n - 1\}$
for $n \ge 2$ and the resulting surjective homomorphisms from the maximal subgroups of the free
idempotent-generated semigroup $\mathrm{IG}(E(\mathcal{P}_n))$ onto
$\mathbb{Z} \times \mathcal{S}_r$ for $r < n$.

## Main declarations

- `Semigroup.TwistedPartition.subsemigroupClosure_idempotents_eq`:
  characterization of `<E(TwistedPartition (Fin n))>` for `2 ≤ n`.
- `Semigroup.TwistedPartition.igToTwistedHom`,
  `Semigroup.TwistedPartition.igMaximalSubgroupToProdPermHom`,
  `Semigroup.TwistedPartition.igMaximalSubgroupToProdPermHom_surjective`:
  canonical homomorphism from `FreeIdempotentSemigroup (PartitionDiagram (Fin n))` to
  `TwistedPartition (Fin n)` and surjectivity of the induced maximal-subgroup homomorphism onto
  `Multiplicative ℤ × Equiv.Perm (Fin e₀.val.rank)` when `e₀.val.rank ≤ n - 1`.
- `Semigroup.TwistedPartition.exists_nontrivial_surmorphism_fin3`:
  `[Nontrivial]` non-vacuity witness on `Fin 3` at rank 2.
-/

@[expose] public section

universe u

namespace Semigroup

namespace TwistedPartition

/-! ### 1. Idempotent-Generated Submonoid of $\mathcal{P}_n^\Phi$ and Surmorphisms -/

section IdempotentGenerated

open PartitionDiagram

private lemma prodGraphSetoid_le_ker {X : Type u} {α : Type*} (a b : PartitionDiagram X)
    (φ : Fin 3 × X → α)
    (ha : ∀ u v : X ⊕ X, a.Rel u v →
      φ (Sum.elim (0, ·) (1, ·) u) = φ (Sum.elim (0, ·) (1, ·) v))
    (hb : ∀ u v : X ⊕ X, b.Rel u v →
      φ (Sum.elim (1, ·) (2, ·) u) = φ (Sum.elim (1, ·) (2, ·) v)) :
    PartitionDiagram.prodGraphSetoid a b ≤ Setoid.ker φ := by
  rw [PartitionDiagram.prodGraphSetoid_def]
  exact sup_le (Setoid.gc_map_comap.le_iff_le.mpr ha) (Setoid.gc_map_comap.le_iff_le.mpr hb)

private lemma ext_rel_upper_lower_iff {X : Type u} {a b : PartitionDiagram X}
    (h1 : ∀ x y, a.Rel (Sum.inl x) (Sum.inl y) ↔ b.Rel (Sum.inl x) (Sum.inl y))
    (h2 : ∀ x y, a.Rel (Sum.inr x) (Sum.inr y) ↔ b.Rel (Sum.inr x) (Sum.inr y))
    (h3 : ∀ x y, a.Rel (Sum.inl x) (Sum.inr y) ↔ b.Rel (Sum.inl x) (Sum.inr y)) :
    a = b := by
  apply PartitionDiagram.ext_rel_iff.mpr; rintro (x | x) (y | y)
  · exact h1 x y
  · exact h3 x y
  · exact ⟨fun h ↦ b.rel_symm ((h3 y x).mp (a.rel_symm h)),
      fun h ↦ a.rel_symm ((h3 y x).mpr (b.rel_symm h))⟩
  · exact h2 x y

private lemma eq_one_of_isIdempotentElem_of_rank_eq {n : ℕ} {e : PartitionDiagram (Fin n)}
    (he : IsIdempotentElem e) (hr : e.rank = n) : e = 1 := by
  classical
  have univ_of_ge : ∀ s : Set (Fin n), n ≤ Nat.card s → s = Set.univ := fun s hs ↦ by
    rw [Nat.card_eq_fintype_card] at hs
    have hle : Fintype.card s ≤ n := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val : s → Fin n) Subtype.val_injective
    rw [← Set.toFinset_inj, Set.toFinset_univ]
    exact Finset.eq_univ_of_card _
      (by simpa only [Set.toFinset_card, Fintype.card_fin] using le_antisymm hle hs)
  have hdom_univ : e.dom = Set.univ := univ_of_ge e.dom <| by
    have hq : Fintype.card (Quotient (e.ker.comap (Subtype.val : e.dom → Fin n))) = n := by
      rw [← Nat.card_eq_fintype_card, ← rank_eq_natCard_dom_quotKer, hr]
    rw [Nat.card_eq_fintype_card]
    exact hq.symm.trans_le (Fintype.card_le_of_surjective
      (Quotient.mk'' : e.dom → Quotient (e.ker.comap (Subtype.val : e.dom → Fin n)))
      Quotient.mk''_surjective)
  have hcod_univ : e.codom = Set.univ := univ_of_ge e.codom <| by
    have hq : Fintype.card (Quotient (e.coker.comap (Subtype.val : e.codom → Fin n))) = n := by
      rw [← Nat.card_eq_fintype_card, ← rank_eq_natCard_codom_quotCoker, hr]
    rw [Nat.card_eq_fintype_card]
    exact hq.symm.trans_le (Fintype.card_le_of_surjective
      (Quotient.mk'' : e.codom → Quotient (e.coker.comap (Subtype.val : e.codom → Fin n)))
      Quotient.mk''_surjective)
  have hcok_bot : e.coker = ⊥ := by
    have hcard_eq : Fintype.card (Quotient (e.coker.comap (Subtype.val : e.codom → Fin n))) =
        Fintype.card e.codom := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← rank_eq_natCard_codom_quotCoker, hr, hcod_univ,
        Nat.card_congr (Equiv.Set.univ (Fin n)), Nat.card_eq_fintype_card, Fintype.card_fin]
    have hinj := ((Fintype.bijective_iff_surjective_and_card
      (Quotient.mk (e.coker.comap (Subtype.val : e.codom → Fin n)))).mpr
      ⟨Quotient.mk_surjective, hcard_eq.symm⟩).1
    exact Setoid.ext fun y₁ y₂ ↦ ⟨fun h ↦ congrArg Subtype.val (hinj (@Quotient.sound _
      (e.coker.comap (Subtype.val : e.codom → Fin n)) ⟨y₁, hcod_univ.symm ▸ trivial⟩
      ⟨y₂, hcod_univ.symm ▸ trivial⟩ h)), fun h ↦ h ▸ e.coker.refl' y₁⟩
  obtain ⟨f, hf⟩ := mem_range_ofFun_iff.mpr ⟨hdom_univ, hcok_bot⟩
  have hsurj : Function.Surjective f := Set.range_eq_univ.mp <| univ_of_ge (Set.range f) <| by
    rw [← rank_ofFun, hf, hr]
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  have hf2 : f ∘ f = f := ofFun_mem_idempotents_iff.mp
    (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr (hf.symm ▸ he))
  rw [← hf, show f = id from funext fun x ↦ hinj (congrFun hf2 x), ofFun_id]

private noncomputable def blockIdem {X : Type u} (r : Setoid X) (A : Set X) :
    PartitionDiagram X :=
  let _ := Classical.decPred (· ∈ A)
  ⟨Setoid.ker fun
    | Sum.inl x => Sum.inl (Quotient.mk r x)
    | Sum.inr y => if y ∈ A then Sum.inl (Quotient.mk r y) else Sum.inr y⟩

private lemma blockIdem_rel {X : Type u} (r : Setoid X) (A : Set X)
    (hA : ∀ x ∈ A, ∀ y ∈ A, r x y → x = y) :
    (∀ x y, (blockIdem r A).Rel (Sum.inl x) (Sum.inl y) ↔ r x y) ∧
    (∀ x y, (blockIdem r A).Rel (Sum.inr x) (Sum.inr y) ↔ x = y) ∧
    (∀ x y, (blockIdem r A).Rel (Sum.inl x) (Sum.inr y) ↔ y ∈ A ∧ r x y) := by
  classical
  refine ⟨fun x y ↦ ⟨fun h ↦ Quotient.exact (Sum.inl.inj h),
      fun h ↦ congrArg Sum.inl (Quotient.sound h)⟩,
    fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩, fun x y ↦ ⟨fun h ↦ ?_, fun ⟨hy, hxy⟩ ↦ ?_⟩⟩
  · change (if x ∈ A then Sum.inl (Quotient.mk r x) else Sum.inr x) =
      (if y ∈ A then Sum.inl (Quotient.mk r y) else Sum.inr y : Quotient r ⊕ X) at h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx, hy, ↓reduceIte] at h
    · exact hA x hx y hy (Quotient.exact (Sum.inl.inj h))
    · cases h
    · cases h
    · exact Sum.inr.inj h
  · change Sum.inl (Quotient.mk r x) =
      (if y ∈ A then Sum.inl (Quotient.mk r y) else Sum.inr y : Quotient r ⊕ X) at h
    by_cases hy : y ∈ A <;> simp only [hy, ↓reduceIte] at h
    · exact ⟨hy, Quotient.exact (Sum.inl.inj h)⟩
    · cases h
  · change Sum.inl (Quotient.mk r x) =
      (if y ∈ A then Sum.inl (Quotient.mk r y) else Sum.inr y : Quotient r ⊕ X)
    simp only [hy, ↓reduceIte, Quotient.sound hxy]

private lemma blockIdem_isIdem {X : Type u} (r : Setoid X) (A : Set X)
    (hA : ∀ x ∈ A, ∀ y ∈ A, r x y → x = y) : IsIdempotentElem (blockIdem r A) := by
  classical
  have hr := blockIdem_rel r A hA
  let d := blockIdem r A
  let α : Fin 3 × X → Quotient r ⊕ Fin 2 × Quotient r ⊕ X := fun p ↦ match p.1 with
    | 0 => if ∃ s ∈ A, r p.2 s then Sum.inl ⟦p.2⟧ else Sum.inr (Sum.inl (0, ⟦p.2⟧))
    | 1 => if ∃ s ∈ A, r p.2 s then Sum.inl ⟦p.2⟧ else Sum.inr (Sum.inl (1, ⟦p.2⟧))
    | 2 => if p.2 ∈ A then Sum.inl ⟦p.2⟧ else Sum.inr (Sum.inr p.2)
  have hstep : ∀ k : Fin 3, k = 0 ∨ k = 1 → ∀ u v : X, r u v → α (k, u) = α (k, v) := by
    rintro k (rfl | rfl) u v hru
    all_goals
      have hex : (∃ s ∈ A, r u s) ↔ (∃ s ∈ A, r v s) :=
        ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, r.trans' (r.symm' hru) h⟩,
         fun ⟨s, hs, h⟩ ↦ ⟨s, hs, r.trans' hru h⟩⟩
      by_cases h1 : ∃ s ∈ A, r u s
      · simp only [α, h1, hex.mp h1, ↓reduceIte, Quotient.sound hru]
      · have h2 : ¬ ∃ s ∈ A, r v s := fun h ↦ h1 (hex.mpr h)
        simp only [α, h1, h2, ↓reduceIte, Quotient.sound hru]
  have hle : prodGraphSetoid d d ≤ Setoid.ker α := by
    refine prodGraphSetoid_le_ker d d α ?_ ?_ <;> rintro (u | u) (v | v) huv
    · exact hstep 0 (Or.inl rfl) u v ((hr.1 u v).mp huv)
    · obtain ⟨hv, hru⟩ := (hr.2.2 u v).mp huv; change α (0, u) = α (1, v)
      simp only [α, show ∃ s ∈ A, r u s from ⟨v, hv, hru⟩,
        show ∃ s ∈ A, r v s from ⟨v, hv, r.refl' v⟩, ↓reduceIte, Quotient.sound hru]
    · obtain ⟨hu, hrv⟩ := (hr.2.2 v u).mp (d.rel_symm huv); change α (1, u) = α (0, v)
      simp only [α, show ∃ s ∈ A, r u s from ⟨u, hu, r.refl' u⟩,
        show ∃ s ∈ A, r v s from ⟨u, hu, hrv⟩, ↓reduceIte, Quotient.sound (r.symm' hrv)]
    · rw [(hr.2.1 u v).mp huv]
    · exact hstep 1 (Or.inr rfl) u v ((hr.1 u v).mp huv)
    · obtain ⟨hv, hru⟩ := (hr.2.2 u v).mp huv; change α (1, u) = α (2, v)
      simp only [α, show ∃ s ∈ A, r u s from ⟨v, hv, hru⟩, hv, ↓reduceIte, Quotient.sound hru]
    · obtain ⟨hu, hrv⟩ := (hr.2.2 v u).mp (d.rel_symm huv); change α (2, u) = α (1, v)
      simp only [α, hu, show ∃ s ∈ A, r v s from ⟨u, hu, hrv⟩, ↓reduceIte,
        Quotient.sound (r.symm' hrv)]
    · rw [(hr.2.1 u v).mp huv]
  refine ext_rel_upper_lower_iff
    (fun x y ↦ ⟨fun h ↦ (hr.1 x y).mpr ?_, fun h ↦ (le_prodUpper d d) h⟩)
    (fun x y ↦ ⟨fun h ↦ (hr.2.1 x y).mpr ?_, fun h ↦ (le_prodLower d d) h⟩)
    (fun x y ↦ ⟨fun h ↦ (hr.2.2 x y).mpr ?_, fun h ↦ ?_⟩)
  · have h' : α (0, x) = α (0, y) := hle h; dsimp only [α] at h'
    by_cases hx : ∃ s ∈ A, r x s <;> by_cases hy : ∃ s ∈ A, r y s <;>
      simp only [hx, hy, ↓reduceIte] at h'
    · exact Quotient.exact (Sum.inl.inj h')
    · cases h'
    · cases h'
    · exact Quotient.exact (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h')))
  · have h' : α (2, x) = α (2, y) := hle h; dsimp only [α] at h'
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx, hy, ↓reduceIte] at h'
    · exact hA x hx y hy (Quotient.exact (Sum.inl.inj h'))
    · cases h'
    · cases h'
    · exact Sum.inr.inj (Sum.inr.inj h')
  · have h' : α (0, x) = α (2, y) := hle h; dsimp only [α] at h'
    by_cases hx : ∃ s ∈ A, r x s <;> by_cases hy : y ∈ A <;> simp only [hx, hy, ↓reduceIte] at h'
    · exact ⟨hy, Quotient.exact (Sum.inl.inj h')⟩
    · cases h'
    · cases h'
    · cases h'
  · obtain ⟨hy, hxy⟩ := (hr.2.2 x y).mp h
    exact (prodGraphSetoid d d).trans' ((le_prodUpper d d) ((hr.2.2 x y).mpr ⟨hy, hxy⟩))
      ((le_prodLower d d) ((hr.2.2 y y).mpr ⟨hy, r.refl' y⟩))

private lemma ofFun_update_isIdem {X : Type u} [DecidableEq X] (u v : X) :
    IsIdempotentElem (ofFun (Function.update (id : X → X) u v)) := by
  rw [← InverseSemigroup.mem_idempotents_iff_isIdempotentElem, ofFun_mem_idempotents_iff]
  ext x; by_cases hx : x = u
  · subst hx; simp only [Function.comp_apply, Function.update_self]
    by_cases h : v = x <;> simp [h]
  · simp [hx]

private lemma blockIdem_mul_bot {X : Type u} (r : Setoid X) (A : Set X)
    (hA : ∀ x ∈ A, ∀ y ∈ A, r x y → x = y) : blockIdem r A * blockIdem ⊥ A = blockIdem r A := by
  classical
  have hr := blockIdem_rel r A hA
  have hbot := blockIdem_rel (⊥ : Setoid X) A fun _ _ _ _ h ↦ h
  let φ : Fin 3 × X → Quotient r ⊕ X := fun p ↦ match p.1 with
    | 0 => Sum.inl ⟦p.2⟧ | _ => if p.2 ∈ A then Sum.inl ⟦p.2⟧ else Sum.inr p.2
  have hle : prodGraphSetoid (blockIdem r A) (blockIdem ⊥ A) ≤ Setoid.ker φ := by
    refine prodGraphSetoid_le_ker _ _ φ ?_ ?_
    · rintro (u | u) (v | v) huv
      · exact congrArg Sum.inl (Quotient.sound ((hr.1 u v).mp huv))
      · obtain ⟨hv, hru⟩ := (hr.2.2 u v).mp huv
        change Sum.inl ⟦u⟧ = if v ∈ A then Sum.inl ⟦v⟧ else Sum.inr v
        simp only [hv, ↓reduceIte, Quotient.sound hru]
      · obtain ⟨hu, hrv⟩ := (hr.2.2 v u).mp ((blockIdem r A).rel_symm huv)
        change (if u ∈ A then Sum.inl ⟦u⟧ else Sum.inr u) = Sum.inl ⟦v⟧
        simp only [hu, ↓reduceIte, Quotient.sound (r.symm' hrv)]
      · rw [(hr.2.1 u v).mp huv]
    · rintro (u | u) (v | v) huv
      · rw [(hbot.1 u v).mp huv]
      · obtain ⟨hv, rfl⟩ := (hbot.2.2 u v).mp huv; rfl
      · obtain ⟨hu, rfl⟩ := (hbot.2.2 v u).mp ((blockIdem ⊥ A).rel_symm huv); rfl
      · rw [(hbot.2.1 u v).mp huv]
  refine ext_rel_upper_lower_iff
    (fun x y ↦ ⟨fun h ↦ (hr.1 x y).mpr (Quotient.exact (Sum.inl.inj (hle h))),
      fun h ↦ (le_prodUpper _ _) h⟩)
    (fun x y ↦ ⟨fun h ↦ (hr.2.1 x y).mpr ?_,
      fun h ↦ ((hr.2.1 x y).mp h) ▸ (blockIdem r A * blockIdem ⊥ A).rel_refl _⟩)
    (fun x y ↦ ⟨fun h ↦ (hr.2.2 x y).mpr ?_, fun h ↦ ?_⟩)
  · have h' : φ (2, x) = φ (2, y) := hle h; dsimp only [φ] at h'
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx, hy, ↓reduceIte] at h'
    · exact hA x hx y hy (Quotient.exact (Sum.inl.inj h'))
    · cases h'
    · cases h'
    · exact Sum.inr.inj h'
  · have h' : φ (0, x) = φ (2, y) := hle h; dsimp only [φ] at h'
    by_cases hy : y ∈ A <;> simp only [hy, ↓reduceIte] at h'
    · exact ⟨hy, Quotient.exact (Sum.inl.inj h')⟩
    · cases h'
  · obtain ⟨hy, hxy⟩ := (hr.2.2 x y).mp h
    exact (prodGraphSetoid _ _).trans' ((le_prodUpper _ _) ((hr.2.2 x y).mpr ⟨hy, hxy⟩))
      ((le_prodLower _ _) ((hbot.2.2 y y).mpr ⟨hy, rfl⟩))

private lemma blockIdem_mul_ofFun_rel {X : Type u} (r : Setoid X) (A : Set X) (f : X → X)
    (hA : ∀ x ∈ A, ∀ y ∈ A, r x y → x = y) (hf : Set.InjOn f A) :
    (∀ x y, (blockIdem r A * ofFun f).Rel (Sum.inl x) (Sum.inl y) ↔ r x y) ∧
    (∀ x y, (blockIdem r A * ofFun f).Rel (Sum.inr x) (Sum.inr y) ↔ x = y) ∧
    (∀ x y, (blockIdem r A * ofFun f).Rel (Sum.inl x) (Sum.inr y) ↔
      ∃ s ∈ A, r x s ∧ f s = y) := by
  classical
  have hr := blockIdem_rel r A hA
  let P := prodGraphSetoid (blockIdem r A) (ofFun f)
  let φ : Fin 3 × X → Option X := fun p ↦ match p.1 with
    | 0 => if h : ∃ s ∈ A, r p.2 s then some (f (Classical.choose h)) else none
    | 1 => some (f p.2) | 2 => some p.2
  have hle : P ≤ Setoid.ker φ := by
    refine prodGraphSetoid_le_ker _ _ φ ?_ fun u v h ↦ ?_
    · rintro (u | u) (v | v) huv
      · have hru := (hr.1 u v).mp huv
        have hex : (∃ s ∈ A, r u s) ↔ (∃ s ∈ A, r v s) :=
          ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, r.trans' (r.symm' hru) h⟩,
           fun ⟨s, hs, h⟩ ↦ ⟨s, hs, r.trans' hru h⟩⟩
        change (if h : ∃ s ∈ A, r u s then some (f (Classical.choose h)) else none) =
          if h : ∃ s ∈ A, r v s then some (f (Classical.choose h)) else none
        by_cases hu : ∃ s ∈ A, r u s
        · have hv := hex.mp hu
          have hch := hA _ (Classical.choose_spec hu).1 _ (Classical.choose_spec hv).1
            (r.trans' (r.symm' (Classical.choose_spec hu).2)
              (r.trans' hru (Classical.choose_spec hv).2))
          simp only [hu, hv, ↓reduceDIte, hch]
        · have hv : ¬ ∃ s ∈ A, r v s := fun h ↦ hu (hex.mpr h)
          simp only [hu, hv, ↓reduceDIte]
      · obtain ⟨hv, hru⟩ := (hr.2.2 u v).mp huv
        have hu : ∃ s ∈ A, r u s := ⟨v, hv, hru⟩
        have hch := hA _ (Classical.choose_spec hu).1 _ hv
          (r.trans' (r.symm' (Classical.choose_spec hu).2) hru)
        change (if h : ∃ s ∈ A, r u s then some (f (Classical.choose h)) else none) = some (f v)
        simp only [hu, ↓reduceDIte, hch]
      · obtain ⟨hu, hrv⟩ := (hr.2.2 v u).mp ((blockIdem r A).rel_symm huv)
        have hv : ∃ s ∈ A, r v s := ⟨u, hu, hrv⟩
        have hch := hA _ (Classical.choose_spec hv).1 _ hu
          (r.trans' (r.symm' (Classical.choose_spec hv).2) hrv)
        change some (f u) = if h : ∃ s ∈ A, r v s then some (f (Classical.choose h)) else none
        simp only [hv, ↓reduceDIte, hch]
      · rw [(hr.2.1 u v).mp huv]
    · rcases u with u | u <;> rcases v with v | v <;> exact congrArg some h
  refine ⟨fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ (le_prodUpper _ _) ((hr.1 x y).mpr h)⟩,
    fun x y ↦ ⟨fun h ↦ Option.some.inj (hle h), fun h ↦ h ▸ P.refl' _⟩,
    fun x y ↦ ⟨fun h ↦ ?_, fun ⟨s, hs, hxs, hfs⟩ ↦ hfs ▸
      P.trans' ((le_prodUpper _ _) ((hr.2.2 x s).mpr ⟨hs, hxs⟩))
        ((le_prodLower _ _) (show (ofFun f).Rel (Sum.inl s) (Sum.inr (f s)) from rfl))⟩⟩
  · have h' : φ (0, x) = φ (0, y) := hle h; dsimp only [φ] at h'
    by_cases hx : ∃ s ∈ A, r x s <;> by_cases hy : ∃ s ∈ A, r y s <;>
      simp only [hx, hy, ↓reduceDIte] at h'
    · have h1 := Classical.choose_spec hx; have h2 := Classical.choose_spec hy
      rw [hf h1.1 h2.1 (Option.some.inj h')] at h1; exact r.trans' h1.2 (r.symm' h2.2)
    · cases h'
    · cases h'
    · let ψ : Fin 3 × X → Option Unit := fun p ↦ match p.1 with
        | 0 => if r x p.2 then some () else none | _ => none
      have hle2 : P ≤ Setoid.ker ψ := by
        refine prodGraphSetoid_le_ker _ _ ψ ?_ fun u v _ ↦ by
          rcases u with _ | _ <;> rcases v with _ | _ <;> rfl
        rintro (u | u) (v | v) huv
        · have hru := (hr.1 u v).mp huv
          change (if r x u then some () else none) = if r x v then some () else none
          by_cases hxu : r x u
          · simp only [hxu, r.trans' hxu hru, ↓reduceIte]
          · have hxv : ¬ r x v := fun h ↦ hxu (r.trans' h (r.symm' hru))
            simp only [hxu, hxv, ↓reduceIte]
        · obtain ⟨hv, hru⟩ := (hr.2.2 u v).mp huv
          have hxu : ¬ r x u := fun h ↦ hx ⟨v, hv, r.trans' h hru⟩
          change (if r x u then some () else none) = none; simp only [hxu, ↓reduceIte]
        · obtain ⟨hu, hrv⟩ := (hr.2.2 v u).mp ((blockIdem r A).rel_symm huv)
          have hxv : ¬ r x v := fun h ↦ hx ⟨u, hu, r.trans' h hrv⟩
          change none = if r x v then some () else none; simp only [hxv, ↓reduceIte]
        · rfl
      have h0 : ψ (0, x) = ψ (0, y) := hle2 h
      change (if r x x then some () else none) = if r x y then some () else none at h0
      simp only [r.refl' x, ↓reduceIte] at h0
      by_contra hxy; simp only [hxy, ↓reduceIte] at h0; cases h0
  · have h' : φ (0, x) = φ (2, y) := hle h; dsimp only [φ] at h'
    by_cases hx : ∃ s ∈ A, r x s <;> simp only [hx, ↓reduceDIte] at h'
    · exact ⟨Classical.choose hx, (Classical.choose_spec hx).1,
        (Classical.choose_spec hx).2, Option.some.inj h'⟩
    · cases h'

private lemma blockIdem_bot_mul_ofFun_congr {X : Type u} (A : Set X) {f g : X → X}
    (hf : Set.InjOn f A) (hg : Set.InjOn g A) (hfg : ∀ x ∈ A, f x = g x) :
    blockIdem ⊥ A * ofFun f = blockIdem ⊥ A * ofFun g := by
  have h1 := blockIdem_mul_ofFun_rel (⊥ : Setoid X) A f (fun _ _ _ _ h ↦ h) hf
  have h2 := blockIdem_mul_ofFun_rel (⊥ : Setoid X) A g (fun _ _ _ _ h ↦ h) hg
  refine ext_rel_upper_lower_iff
    (fun x y ↦ by rw [h1.1, h2.1]) (fun x y ↦ by rw [h1.2.1, h2.2.1]) fun x y ↦ ?_
  rw [h1.2.2, h2.2.2]
  exact ⟨fun ⟨s, hs, hxs, hfs⟩ ↦ ⟨s, hs, hxs, by rw [← hfg s hs, hfs]⟩,
    fun ⟨s, hs, hxs, hgs⟩ ↦ ⟨s, hs, hxs, by rw [hfg s hs, hgs]⟩⟩

private lemma blockIdem_bot_mul_ofFun_comp {X : Type u} (A B : Set X) (f g : X → X)
    (hf : Set.InjOn f A) (hAB : f '' A ⊆ B) :
    blockIdem ⊥ A * ofFun f * (blockIdem ⊥ B * ofFun g) = blockIdem ⊥ A * ofFun (g ∘ f) := by
  classical
  have h1 := blockIdem_mul_ofFun_rel (⊥ : Setoid X) A f (fun _ _ _ _ h ↦ h) hf
  have hbot := blockIdem_rel (⊥ : Setoid X) B fun _ _ _ _ h ↦ h
  let a := blockIdem ⊥ A * ofFun f
  have hmid : a * blockIdem ⊥ B = a := by
    let φ : Fin 3 × X → Quotient a.toSetoid ⊕ X := fun p ↦ match p.1 with
      | 0 => Sum.inl (Quotient.mk a.toSetoid (Sum.inl p.2))
      | 1 => if p.2 ∈ B then Sum.inl (Quotient.mk a.toSetoid (Sum.inr p.2)) else Sum.inr p.2
      | 2 => Sum.inl (Quotient.mk a.toSetoid (Sum.inr p.2))
    have hle : prodGraphSetoid a (blockIdem ⊥ B) ≤ Setoid.ker φ := by
      refine prodGraphSetoid_le_ker a (blockIdem ⊥ B) φ ?_ ?_
      · rintro (u | u) (v | v) huv
        · exact congrArg Sum.inl (Quotient.sound huv)
        · obtain ⟨t, htA, hut, hft⟩ := (h1.2.2 u v).mp huv
          subst hut
          change Sum.inl ⟦Sum.inl u⟧ = if v ∈ B then Sum.inl ⟦Sum.inr v⟧ else Sum.inr v
          simp only [hft ▸ hAB ⟨u, htA, rfl⟩, ↓reduceIte, Quotient.sound huv]
        · obtain ⟨t, htA, hvt, hft⟩ := (h1.2.2 v u).mp (a.rel_symm huv)
          subst hvt
          change (if u ∈ B then Sum.inl ⟦Sum.inr u⟧ else Sum.inr u) = Sum.inl ⟦Sum.inl v⟧
          simp only [hft ▸ hAB ⟨v, htA, rfl⟩, ↓reduceIte, Quotient.sound huv]
        · rw [(h1.2.1 u v).mp huv]
      · rintro (u | u) (v | v) huv
        · rw [(hbot.1 u v).mp huv]
        · obtain ⟨hvB, rfl⟩ := (hbot.2.2 u v).mp huv
          change (if u ∈ B then Sum.inl ⟦Sum.inr u⟧ else Sum.inr u) = Sum.inl ⟦Sum.inr u⟧
          simp only [hvB, ↓reduceIte]
        · obtain ⟨huB, rfl⟩ := (hbot.2.2 v u).mp ((blockIdem ⊥ B).rel_symm huv)
          change Sum.inl ⟦Sum.inr v⟧ = if v ∈ B then Sum.inl ⟦Sum.inr v⟧ else Sum.inr v
          simp only [huB, ↓reduceIte]
        · rw [(hbot.2.1 u v).mp huv]
    refine ext_rel_upper_lower_iff
      (fun x y ↦ ⟨fun h ↦ Quotient.exact (Sum.inl.inj (hle h)), fun h ↦ (le_prodUpper _ _) h⟩)
      (fun x y ↦ ⟨fun h ↦ Quotient.exact (Sum.inl.inj (hle h)),
        fun h ↦ (le_prodLower _ _) ((hbot.2.1 x y).mpr ((h1.2.1 x y).mp h))⟩)
      (fun x y ↦ ⟨fun h ↦ Quotient.exact (Sum.inl.inj (hle h)), fun h ↦ ?_⟩)
    obtain ⟨t, htA, _, hft⟩ := (h1.2.2 x y).mp h
    exact (prodGraphSetoid a (blockIdem ⊥ B)).trans' ((le_prodUpper _ _) h)
      ((le_prodLower _ _) ((hbot.2.2 y y).mpr ⟨hft ▸ hAB ⟨t, htA, rfl⟩, rfl⟩))
  calc a * (blockIdem ⊥ B * ofFun g)
      = (a * blockIdem ⊥ B) * ofFun g := by simp only [mul_assoc]
    _ = blockIdem ⊥ A * (ofFun f * ofFun g) := by rw [hmid, mul_assoc]
    _ = blockIdem ⊥ A * ofFun (g ∘ f) := by rw [ofFun_mul]

private lemma blockIdem_bot_mul_swap_mem_closure {n : ℕ} (A : Finset (Fin n)) {u v w : Fin n}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∉ A) :
    blockIdem ⊥ (A : Set (Fin n)) * ofFun (Equiv.swap u v) ∈
      Subsemigroup.closure {e : PartitionDiagram (Fin n) | IsIdempotentElem e} := by
  classical
  by_cases huv : u = v
  · subst huv; simp only [Equiv.swap_self, Equiv.coe_refl, ofFun_id, mul_one]
    exact Subsemigroup.subset_closure (blockIdem_isIdem ⊥ _ fun _ _ _ _ h ↦ h)
  · have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
    have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
    let f : Fin n → Fin n :=
      Function.update id w v ∘ Function.update id v u ∘ Function.update id u w
    have hf_eq : ∀ x ∈ (A : Set (Fin n)), f x = Equiv.swap u v x := fun x hx ↦ by
      have hxw : x ≠ w := fun h ↦ hw (h ▸ hx)
      by_cases hxu : x = u
      · subst hxu; simp only [f, Function.comp_apply, Function.update_self,
          Function.update_of_ne hvw.symm, id_eq, Equiv.swap_apply_left]
      · by_cases hxv : x = v
        · subst hxv; simp only [f, Function.comp_apply, Function.update_of_ne hxu, id_eq,
            Function.update_self, Function.update_of_ne huw, Equiv.swap_apply_right]
        · simp only [f, Function.comp_apply, Function.update_of_ne hxu, id_eq,
            Function.update_of_ne hxv, Function.update_of_ne hxw,
            Equiv.swap_apply_of_ne_of_ne hxu hxv]
    rw [blockIdem_bot_mul_ofFun_congr (A : Set (Fin n))
      ((Equiv.swap u v).injective.injOn.mono fun _ ↦ id)
      (fun x hx y hy heq ↦ by
        rw [hf_eq x hx, hf_eq y hy] at heq; exact (Equiv.swap u v).injective heq)
      fun x hx ↦ (hf_eq x hx).symm]
    dsimp only [f]; rw [ofFun_mul, ofFun_mul, ← mul_assoc, ← mul_assoc]
    let E := Subsemigroup.closure {e : PartitionDiagram (Fin n) | IsIdempotentElem e}
    exact E.mul_mem (E.mul_mem (E.mul_mem
      (Subsemigroup.subset_closure (blockIdem_isIdem ⊥ _ fun _ _ _ _ h ↦ h))
      (Subsemigroup.subset_closure (ofFun_update_isIdem u w)))
      (Subsemigroup.subset_closure (ofFun_update_isIdem v u)))
      (Subsemigroup.subset_closure (ofFun_update_isIdem w v))

private lemma blockIdem_bot_mul_ofFun_mem_closure {n : ℕ} :
    ∀ k : ℕ, ∀ (A : Finset (Fin n)) (f : Fin n → Fin n),
      A.card < n → Set.InjOn f (A : Set (Fin n)) →
      (A.filter fun x ↦ f x ≠ x).card ≤ k →
      blockIdem ⊥ (A : Set (Fin n)) * ofFun f ∈
        Subsemigroup.closure {e : PartitionDiagram (Fin n) | IsIdempotentElem e} := by
  classical
  let E := Subsemigroup.closure {e : PartitionDiagram (Fin n) | IsIdempotentElem e}
  intro k; induction k with
  | zero =>
    intro A f _ _ hk
    have hfix : ∀ x ∈ (A : Set (Fin n)), f x = x := fun x hx ↦ by
      by_contra hne
      have hpos : 0 < (A.filter fun x ↦ f x ≠ x).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, hne⟩⟩
      omega
    rw [blockIdem_bot_mul_ofFun_congr (A : Set (Fin n)) ‹_› (Set.injOn_id _) hfix,
      ofFun_id, mul_one]
    exact Subsemigroup.subset_closure (blockIdem_isIdem ⊥ _ fun _ _ _ _ h ↦ h)
  | succ k ih =>
    intro A f hAn hf hk
    by_cases hemp : (A.filter fun x ↦ f x ≠ x).card = 0
    · exact ih A f hAn hf (by omega)
    · obtain ⟨u, hu_filt⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
      obtain ⟨huA, hfu⟩ := Finset.mem_filter.mp hu_filt
      let v := f u
      by_cases hvA : v ∈ A
      · have hw_ex : ∃ w : Fin n, w ∉ A := by
          by_contra h; push Not at h
          have hle := Fintype.card_le_of_surjective (fun x : A ↦ x.1) fun y ↦ ⟨⟨y, h y⟩, rfl⟩
          simp only [Fintype.card_coe, Fintype.card_fin] at hle; omega
        obtain ⟨w, hw⟩ := hw_ex
        let s : Fin n → Fin n := Equiv.swap u v
        let f' : Fin n → Fin n := f ∘ s
        have hs_img : s '' (A : Set (Fin n)) ⊆ (A : Set (Fin n)) := by
          rintro y ⟨x, hx, rfl⟩; by_cases hxu : x = u
          · subst hxu; simp [s, hvA]
          · by_cases hxv : x = v
            · subst hxv; simp [s, huA]
            · simp [s, Equiv.swap_apply_of_ne_of_ne hxu hxv, Finset.mem_coe.mp hx]
        have hf'_inj : Set.InjOn f' (A : Set (Fin n)) :=
          hf.comp (Equiv.swap u v).injective.injOn (Set.mapsTo_iff_image_subset.mpr hs_img)
        have hfv : f v ≠ v := fun h ↦ hfu (hf huA hvA h.symm).symm
        have hsub : (A.filter fun x ↦ f' x ≠ x) ⊆ (A.filter fun x ↦ f x ≠ x).erase v := by
          intro x hx; obtain ⟨hxA, hfx⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_erase.mpr ⟨fun hxv ↦ ?_, Finset.mem_filter.mpr ⟨hxA, ?_⟩⟩
          · subst hxv; apply hfx; simp [f', s, v]
          · by_cases hxu : x = u
            · subst hxu; exact hfu
            · have hxv : x ≠ v := fun h ↦ by subst h; apply hfx; simp [f', s, v]
              simpa [f', s, Equiv.swap_apply_of_ne_of_ne hxu hxv] using hfx
        have hcard_lt : (A.filter fun x ↦ f' x ≠ x).card ≤ k := Nat.lt_succ_iff.mp
          (lt_of_le_of_lt (Finset.card_le_card hsub)
            (lt_of_lt_of_le (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hvA, hfv⟩)) hk))
        have hcomp_eq : blockIdem ⊥ (A : Set (Fin n)) * ofFun f =
            (blockIdem ⊥ (A : Set (Fin n)) * ofFun s) *
              (blockIdem ⊥ (A : Set (Fin n)) * ofFun f') := by
          rw [blockIdem_bot_mul_ofFun_comp _ _ s f'
            ((Equiv.swap u v).injective.injOn.mono fun _ ↦ id) hs_img]
          refine blockIdem_bot_mul_ofFun_congr _ hf (hf'_inj.comp
            ((Equiv.swap u v).injective.injOn.mono fun _ ↦ id)
            (Set.mapsTo_iff_image_subset.mpr hs_img)) fun x _ ↦ ?_
          simp [f', s]
        rw [hcomp_eq]
        exact E.mul_mem (blockIdem_bot_mul_swap_mem_closure A huA hvA hw)
          (ih A f' hAn hf'_inj hcard_lt)
      · let g : Fin n → Fin n := Function.update id u v
        let A' : Finset (Fin n) := insert v (A.erase u)
        let f' : Fin n → Fin n := f ∘ Function.update id v u
        have hA'_card : A'.card = A.card := by
          have h1 := Finset.card_erase_add_one huA
          rw [Finset.card_insert_of_notMem fun h ↦ hvA (Finset.mem_of_mem_erase h)]; omega
        have hg_img : g '' (A : Set (Fin n)) ⊆ (A' : Set (Fin n)) := by
          rintro z ⟨x, hxA, rfl⟩
          simp only [Finset.mem_coe, A', Finset.mem_insert, Finset.mem_erase, g]
          by_cases hxu : x = u
          · subst hxu; simp
          · simp [hxu, Finset.mem_coe.mp hxA]
        have hg_inj : Set.InjOn g (A : Set (Fin n)) := fun a ha b hb hab ↦ by
          by_cases hau : a = u <;> by_cases hbu : b = u
          · exact hau.trans hbu.symm
          · subst hau; simp only [g, Function.update_self, Function.update_of_ne hbu, id_eq] at hab
            exact absurd (hab ▸ hb) hvA
          · subst hbu; simp only [g, Function.update_self, Function.update_of_ne hau, id_eq] at hab
            exact absurd (hab.symm ▸ ha) hvA
          · simpa [g, hau, hbu] using hab
        have hf'_inj : Set.InjOn f' (A' : Set (Fin n)) := by
          have hup : Function.update (id : Fin n → Fin n) v u '' (A' : Set (Fin n)) ⊆
              (A : Set (Fin n)) := by
            rintro z ⟨x, hx, rfl⟩
            simp only [Finset.mem_coe, A', Finset.mem_insert, Finset.mem_erase] at hx
            rcases hx with rfl | ⟨_, hxA⟩
            · simpa using huA
            · have hxv : x ≠ v := fun h ↦ hvA (h ▸ hxA); simpa [hxv] using hxA
          have hinj_up : Set.InjOn (Function.update (id : Fin n → Fin n) v u)
              (A' : Set (Fin n)) := fun a ha b hb hab ↦ by
            by_cases hav : a = v <;> by_cases hbv : b = v
            · exact hav.trans hbv.symm
            · subst hav; simp only [Function.update_self, Function.update_of_ne hbv, id_eq] at hab
              have hbu : b ≠ u := by
                simp only [Finset.mem_coe, A', Finset.mem_insert, Finset.mem_erase] at hb
                rcases hb with rfl | ⟨h, _⟩
                · exact absurd rfl hbv
                · exact h
              exact absurd hab.symm hbu
            · subst hbv; simp only [Function.update_self, Function.update_of_ne hav, id_eq] at hab
              have hau : a ≠ u := by
                simp only [Finset.mem_coe, A', Finset.mem_insert, Finset.mem_erase] at ha
                rcases ha with rfl | ⟨h, _⟩
                · exact absurd rfl hav
                · exact h
              exact absurd hab hau
            · simpa [hav, hbv] using hab
          exact hf.comp hinj_up (Set.mapsTo_iff_image_subset.mpr hup)
        have hsub : (A'.filter fun x ↦ f' x ≠ x) ⊆ (A.filter fun x ↦ f x ≠ x).erase u := by
          intro x hx; obtain ⟨hxA', hfx⟩ := Finset.mem_filter.mp hx
          simp only [A', Finset.mem_insert, Finset.mem_erase] at hxA'
          rcases hxA' with rfl | ⟨hxu, hxA⟩
          · exact False.elim (hfx (by simp [f', v]))
          · have hxv : x ≠ v := fun h ↦ hvA (h ▸ hxA)
            refine Finset.mem_erase.mpr ⟨hxu, Finset.mem_filter.mpr ⟨hxA, ?_⟩⟩
            simpa [f', hxv] using hfx
        have hcard_lt : (A'.filter fun x ↦ f' x ≠ x).card ≤ k := Nat.lt_succ_iff.mp
          (lt_of_le_of_lt (Finset.card_le_card hsub)
            (lt_of_lt_of_le (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨huA, hfu⟩)) hk))
        have hcomp_eq : blockIdem ⊥ (A : Set (Fin n)) * ofFun f =
            (blockIdem ⊥ (A : Set (Fin n)) * ofFun g) *
              (blockIdem ⊥ (A' : Set (Fin n)) * ofFun f') := by
          rw [blockIdem_bot_mul_ofFun_comp _ _ g f' hg_inj hg_img]
          exact blockIdem_bot_mul_ofFun_congr _ hf
            (hf'_inj.comp hg_inj (Set.mapsTo_iff_image_subset.mpr hg_img)) fun x hx ↦ by
            by_cases hxu : x = u
            · subst hxu; simp [f', g]
            · have hxv : x ≠ v := fun h ↦ hvA (h ▸ hx); simp [f', g, hxu, hxv]
        rw [hcomp_eq]
        exact E.mul_mem (E.mul_mem (Subsemigroup.subset_closure
            (blockIdem_isIdem ⊥ _ fun _ _ _ _ h ↦ h))
          (Subsemigroup.subset_closure (ofFun_update_isIdem u v)))
          (ih A' f' (hA'_card ▸ hAn) hf'_inj hcard_lt)

private noncomputable def diagPair {n : ℕ} (u₀ : Fin n) : PartitionDiagram (Fin n) :=
  blockIdem ⊥ { x : Fin n | x ≠ u₀ }

private noncomputable def diagF1 {n : ℕ} (u₀ v₀ : Fin n) : PartitionDiagram (Fin n) :=
  ofFun (Function.update id u₀ v₀)

private noncomputable def diagF2 {n : ℕ} (u₀ v₀ : Fin n) : PartitionDiagram (Fin n) :=
  star (diagF1 u₀ v₀)

private noncomputable def diagT {n : ℕ} (u₀ v₀ : Fin n) : PartitionDiagram (Fin n) :=
  diagF1 u₀ v₀ * diagF2 u₀ v₀

private lemma diagPair_isIdem {n : ℕ} (u₀ : Fin n) : IsIdempotentElem (diagPair u₀) :=
  blockIdem_isIdem ⊥ _ fun _ _ _ _ h ↦ h

private lemma diagPair_dom {n : ℕ} (u₀ : Fin n) : (diagPair u₀).dom = { x | x ≠ u₀ } := by
  ext x; simp only [diagPair, mem_dom_iff,
    (blockIdem_rel (⊥ : Setoid (Fin n)) _ fun _ _ _ _ h ↦ h).2.2, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma diagPair_codom {n : ℕ} (u₀ : Fin n) : (diagPair u₀).codom = { y | y ≠ u₀ } := by
  ext y; simp only [diagPair, mem_codom_iff,
    (blockIdem_rel (⊥ : Setoid (Fin n)) _ fun _ _ _ _ h ↦ h).2.2, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ⟨y, hy, rfl⟩⟩

private lemma diagPair_ker {n : ℕ} (u₀ : Fin n) : (diagPair u₀).ker = ⊥ :=
  Setoid.ext fun x y ↦ by
    simp only [diagPair, ker_rel_iff, (blockIdem_rel (⊥ : Setoid (Fin n)) _ fun _ _ _ _ h ↦ h).1]

private lemma diagPair_coker {n : ℕ} (u₀ : Fin n) : (diagPair u₀).coker = ⊥ :=
  Setoid.ext fun x y ↦ by
    simp only [diagPair, coker_rel_iff,
      (blockIdem_rel (⊥ : Setoid (Fin n)) _ fun _ _ _ _ h ↦ h).2.1]; rfl

private lemma diagPair_floatingCount_self {n : ℕ} (u₀ : Fin n) :
    floatingCount (diagPair u₀) (diagPair u₀) = 1 := by
  rw [floatingCount_def, ← Nat.card_congr (middleFloatEquiv (diagPair u₀) (diagPair u₀))]
  let p := diagPair u₀
  have hS : p.coker ⊔ p.ker = ⊥ := by rw [diagPair_coker, diagPair_ker, sup_idem]
  have hU : ∀ x : Fin n, x ∈ middleFloatSet p p ↔ x = u₀ := fun x ↦ by
    rw [mem_middleFloatSet_iff, hS, diagPair_dom, diagPair_codom]
    exact ⟨fun hx ↦ by by_contra hne; exact (hx x rfl).2 hne,
      fun h y hy ↦ by subst h; rw [← hy]; exact ⟨not_not.mpr rfl, not_not.mpr rfl⟩⟩
  let e : Quotient ((p.coker ⊔ p.ker).comap (Subtype.val : middleFloatSet p p → Fin n)) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ Quotient.mk _ ⟨u₀, (hU u₀).mpr rfl⟩
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | _ x =>
        exact congrArg (Quotient.mk _) (Subtype.ext ((hU x.1).mp x.2).symm)
      right_inv := fun () ↦ rfl }
  exact (Nat.card_congr e).trans Nat.card_unique

private lemma floatingCount_eq_zero_of_full_or {n : ℕ} {a b : PartitionDiagram (Fin n)}
    (h : ∀ x : Fin n, ∃ y : Fin n, (a.coker ⊔ b.ker) x y ∧ (y ∈ a.codom ∨ y ∈ b.dom)) :
    floatingCount a b = 0 := by
  rw [floatingCount_def, ← Nat.card_congr (middleFloatEquiv a b), Nat.card_eq_zero]
  left; refine ⟨fun q ↦ ?_⟩
  induction q using Quotient.inductionOn with | _ x =>
  obtain ⟨y, hxy, hy | hy⟩ := h x.1
  · exact (x.2 y hxy).1 hy
  · exact (x.2 y hxy).2 hy

private lemma diagF1_isIdem {n : ℕ} {u₀ v₀ : Fin n} : IsIdempotentElem (diagF1 u₀ v₀) :=
  ofFun_update_isIdem u₀ v₀

private lemma diagF2_isIdem {n : ℕ} {u₀ v₀ : Fin n} : IsIdempotentElem (diagF2 u₀ v₀) := by
  change star (diagF1 u₀ v₀) * star (diagF1 u₀ v₀) = star (diagF1 u₀ v₀)
  rw [← star_mul, diagF1_isIdem.eq]

private lemma diagT_isIdem {n : ℕ} (u₀ v₀ : Fin n) : IsIdempotentElem (diagT u₀ v₀) := by
  change (diagF1 u₀ v₀ * star (diagF1 u₀ v₀)) * (diagF1 u₀ v₀ * star (diagF1 u₀ v₀)) =
    diagF1 u₀ v₀ * star (diagF1 u₀ v₀)
  rw [← mul_assoc, mul_star_mul_self_eq]

private lemma diagF1_floatingCount_self {n : ℕ} (u₀ v₀ : Fin n) :
    floatingCount (diagF1 u₀ v₀) (diagF1 u₀ v₀) = 0 :=
  floatingCount_eq_zero_of_full_or fun x ↦
    ⟨x, ((diagF1 u₀ v₀).coker ⊔ (diagF1 u₀ v₀).ker).refl' x,
      Or.inr ((dom_ofFun _).symm ▸ trivial)⟩

private lemma diagF2_codom {n : ℕ} (u₀ v₀ : Fin n) : (diagF2 u₀ v₀).codom = Set.univ := by
  rw [diagF2, codom_star, diagF1, dom_ofFun]

private lemma diagF2_floatingCount_self {n : ℕ} (u₀ v₀ : Fin n) :
    floatingCount (diagF2 u₀ v₀) (diagF2 u₀ v₀) = 0 :=
  floatingCount_eq_zero_of_full_or fun x ↦
    ⟨x, ((diagF2 u₀ v₀).coker ⊔ (diagF2 u₀ v₀).ker).refl' x,
      Or.inl ((diagF2_codom u₀ v₀).symm ▸ trivial)⟩

private lemma diagF1_floatingCount_diagF2 {n : ℕ} {u₀ v₀ : Fin n} (huv : u₀ ≠ v₀) :
    floatingCount (diagF1 u₀ v₀) (diagF2 u₀ v₀) = 1 := by
  classical
  have hcod : (diagF1 u₀ v₀).codom = (diagPair u₀).codom := by
    rw [diagF1, codom_ofFun, diagPair_codom]; ext y
    simp only [Set.mem_range, Function.update_apply, id_eq, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx⟩ ↦ by subst hx; split_ifs with h <;> [exact huv.symm; exact h],
      fun hy ↦ ⟨y, by simp [hy]⟩⟩
  have hcok : (diagF1 u₀ v₀).coker = (diagPair u₀).coker := by
    rw [diagF1, coker_ofFun, diagPair_coker]
  have hdom : (diagF2 u₀ v₀).dom = (diagPair u₀).dom := by
    rw [diagF2, dom_star, hcod, diagPair_codom, diagPair_dom]
  have hker : (diagF2 u₀ v₀).ker = (diagPair u₀).ker := by
    rw [diagF2, ker_star, hcok, diagPair_coker, diagPair_ker]
  rw [floatingCount_congr_params hcod hcok hdom hker]
  exact diagPair_floatingCount_self u₀

private lemma diagF2_mul_diagF1 {n : ℕ} {u₀ v₀ : Fin n} (huv : u₀ ≠ v₀) :
    diagF2 u₀ v₀ * diagF1 u₀ v₀ = diagPair u₀ := by
  classical
  let f : Fin n → Fin n := Function.update id u₀ v₀
  have hf_ne : ∀ z : Fin n, f z ≠ u₀ := fun z ↦ by
    by_cases hz : z = u₀ <;> simp [f, hz, huv.symm]
  let P := prodGraphSetoid (diagF2 u₀ v₀) (diagF1 u₀ v₀)
  let φ : Fin 3 × Fin n → (Unit ⊕ Unit) ⊕ Fin n := fun p ↦ match p.1 with
    | 0 => if p.2 = u₀ then Sum.inl (Sum.inl ()) else Sum.inr p.2
    | 1 => Sum.inr (f p.2)
    | 2 => if p.2 = u₀ then Sum.inl (Sum.inr ()) else Sum.inr p.2
  have hle : P ≤ Setoid.ker φ := by
    refine prodGraphSetoid_le_ker _ _ φ ?_ ?_
    · rintro (x | x) (y | y) h
      · change id x = id y at h; subst h; rfl
      · change x = f y at h; subst h
        change (if f y = u₀ then Sum.inl (Sum.inl ()) else Sum.inr (f y)) = Sum.inr (f y)
        simp only [hf_ne y, ↓reduceIte]
      · change f x = y at h; subst h
        change Sum.inr (f x) = if f x = u₀ then Sum.inl (Sum.inl ()) else Sum.inr (f x)
        simp only [hf_ne x, ↓reduceIte]
      · exact congrArg Sum.inr h
    · rintro (x | x) (y | y) h
      · exact congrArg Sum.inr h
      · change f x = y at h; subst h
        change Sum.inr (f x) = if f x = u₀ then Sum.inl (Sum.inr ()) else Sum.inr (f x)
        simp only [hf_ne x, ↓reduceIte]
      · change x = f y at h; subst h
        change (if f y = u₀ then Sum.inl (Sum.inr ()) else Sum.inr (f y)) = Sum.inr (f y)
        simp only [hf_ne y, ↓reduceIte]
      · change id x = id y at h; subst h; rfl
  have hdp := blockIdem_rel (⊥ : Setoid (Fin n)) { x : Fin n | x ≠ u₀ } fun _ _ _ _ h ↦ h
  refine ext_rel_upper_lower_iff
    (fun x y ↦ ⟨fun h ↦ (hdp.1 x y).mpr ?_, fun h ↦ by rw [(hdp.1 x y).mp h]⟩)
    (fun x y ↦ ⟨fun h ↦ (hdp.2.1 x y).mpr ?_, fun h ↦ by rw [(hdp.2.1 x y).mp h]⟩)
    (fun x y ↦ ⟨fun h ↦ (hdp.2.2 x y).mpr ?_, fun h ↦ ?_⟩)
  · have h' : φ (0, x) = φ (0, y) := hle h; dsimp only [φ] at h'
    by_cases hx : x = u₀ <;> by_cases hy : y = u₀ <;>
      simp only [hx, hy, ↓reduceIte] at h' <;>
      first | exact hx.trans hy.symm | exact Sum.inr.inj h' | cases h'
  · have h' : φ (2, x) = φ (2, y) := hle h; dsimp only [φ] at h'
    by_cases hx : x = u₀ <;> by_cases hy : y = u₀ <;>
      simp only [hx, hy, ↓reduceIte] at h' <;>
      first | exact hx.trans hy.symm | exact Sum.inr.inj h' | cases h'
  · have h' : φ (0, x) = φ (2, y) := hle h; dsimp only [φ] at h'
    by_cases hx : x = u₀ <;> by_cases hy : y = u₀ <;> simp only [hx, hy, ↓reduceIte] at h'
    · cases h'
    · cases h'
    · cases h'
    · exact ⟨hy, Sum.inr.inj h'⟩
  · obtain ⟨hy, rfl⟩ := (hdp.2.2 x y).mp h
    have hxne : x ≠ u₀ := hy
    exact P.trans' ((le_prodUpper _ _)
        (show (diagF2 u₀ v₀).Rel (Sum.inl x) (Sum.inr x) from by
          change id x = Function.update (id : Fin n → Fin n) u₀ v₀ x
          rw [Function.update_of_ne hxne]))
      ((le_prodLower _ _) (show (diagF1 u₀ v₀).Rel (Sum.inl x) (Sum.inr x) from by
        change Function.update (id : Fin n → Fin n) u₀ v₀ x = id x
        rw [Function.update_of_ne hxne]))

private lemma diagT_rel_diag {n : ℕ} (u₀ v₀ : Fin n) (x : Fin n) :
    (diagT u₀ v₀).Rel (Sum.inl x) (Sum.inr x) :=
  (prodGraphSetoid (diagF1 u₀ v₀) (diagF2 u₀ v₀)).trans'
    ((le_prodUpper _ _) (show (diagF1 u₀ v₀).Rel (Sum.inl x)
      (Sum.inr (Function.update id u₀ v₀ x)) from rfl))
    ((le_prodLower _ _) (show (diagF2 u₀ v₀).Rel
      (Sum.inl (Function.update id u₀ v₀ x)) (Sum.inr x) from rfl))

private lemma diagT_dom {n : ℕ} (u₀ v₀ : Fin n) : (diagT u₀ v₀).dom = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ ⟨x, diagT_rel_diag u₀ v₀ x⟩

private lemma diagT_codom {n : ℕ} (u₀ v₀ : Fin n) : (diagT u₀ v₀).codom = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun y ↦ ⟨y, diagT_rel_diag u₀ v₀ y⟩

private lemma diagT_floatingCount_left {n : ℕ} (u₀ v₀ : Fin n) (b : PartitionDiagram (Fin n)) :
    floatingCount (diagT u₀ v₀) b = 0 :=
  floatingCount_eq_zero_of_full_or fun x ↦
    ⟨x, ((diagT u₀ v₀).coker ⊔ b.ker).refl' x, Or.inl ((diagT_codom u₀ v₀).symm ▸ trivial)⟩

private lemma diagT_floatingCount_right {n : ℕ} (u₀ v₀ : Fin n) (a : PartitionDiagram (Fin n)) :
    floatingCount a (diagT u₀ v₀) = 0 :=
  floatingCount_eq_zero_of_full_or fun x ↦
    ⟨x, (a.coker ⊔ (diagT u₀ v₀).ker).refl' x, Or.inr ((diagT_dom u₀ v₀).symm ▸ trivial)⟩

private lemma diagT_mul_diagPair_mul_diagT {n : ℕ} {u₀ v₀ : Fin n} (huv : u₀ ≠ v₀) :
    diagT u₀ v₀ * diagPair u₀ * diagT u₀ v₀ = diagT u₀ v₀ := by
  have h1 : diagT u₀ v₀ * diagPair u₀ = diagF1 u₀ v₀ := by
    rw [diagT, ← diagF2_mul_diagF1 huv, mul_assoc, ← mul_assoc (diagF2 u₀ v₀), diagF2_isIdem.eq]
    change diagF1 u₀ v₀ * (star (diagF1 u₀ v₀) * diagF1 u₀ v₀) = diagF1 u₀ v₀
    rw [← mul_assoc, mul_star_mul_self_eq]
  rw [h1, diagT, ← mul_assoc, diagF1_isIdem.eq]

private lemma diagPair_mul_of_not_mem_dom {n : ℕ} {u₀ : Fin n}
    {a : PartitionDiagram (Fin n)} (hu₀ : u₀ ∉ a.dom) (hker_sing : ∀ x, a.ker u₀ x → x = u₀) :
    diagPair u₀ * a = a ∧ floatingCount (diagPair u₀) a = 1 := by
  let p := diagPair u₀
  let P := prodGraphSetoid p a
  have hp := blockIdem_rel (⊥ : Setoid (Fin n)) { x : Fin n | x ≠ u₀ } fun _ _ _ _ h ↦ h
  let φ : Fin 3 × Fin n → Option (Quotient a.toSetoid) := fun q ↦ match q.1 with
    | 0 => some (Quotient.mk a.toSetoid (Sum.inl q.2))
    | 1 => if q.2 = u₀ then none else some (Quotient.mk a.toSetoid (Sum.inl q.2))
    | 2 => some (Quotient.mk a.toSetoid (Sum.inr q.2))
  have hle : P ≤ Setoid.ker φ := by
    refine prodGraphSetoid_le_ker p a φ ?_ ?_
    · rintro (x | x) (y | y) h
      · rw [(hp.1 x y).mp h]
      · obtain ⟨hy, rfl⟩ := (hp.2.2 x y).mp h
        change some ⟦Sum.inl x⟧ = if x = u₀ then none else some ⟦Sum.inl x⟧
        simp only [show x ≠ u₀ from hy, ↓reduceIte]
      · obtain ⟨hx, rfl⟩ := (hp.2.2 y x).mp (p.rel_symm h)
        change (if y = u₀ then none else some ⟦Sum.inl y⟧) = some ⟦Sum.inl y⟧
        simp only [show y ≠ u₀ from hx, ↓reduceIte]
      · rw [(hp.2.1 x y).mp h]
    · rintro (x | x) (y | y) h
      · change (if x = u₀ then none else some ⟦Sum.inl x⟧) =
          if y = u₀ then none else some ⟦Sum.inl y⟧
        by_cases hx : x = u₀
        · subst hx; simp [hker_sing y h]
        · have hy : y ≠ u₀ := fun hy ↦ hx (hker_sing x (hy ▸ a.rel_symm h))
          simp only [hx, hy, ↓reduceIte]; exact congrArg some (Quotient.sound h)
      · have hx : x ≠ u₀ := fun hx ↦ hu₀ (hx ▸ ⟨y, h⟩)
        change (if x = u₀ then none else some ⟦Sum.inl x⟧) = some ⟦Sum.inr y⟧
        simp only [hx, ↓reduceIte]; exact congrArg some (Quotient.sound h)
      · have hy : y ≠ u₀ := fun hy ↦ hu₀ (hy ▸ ⟨x, a.rel_symm h⟩)
        change some ⟦Sum.inr x⟧ = if y = u₀ then none else some ⟦Sum.inl y⟧
        simp only [hy, ↓reduceIte]; exact congrArg some (Quotient.sound h)
      · exact congrArg some (Quotient.sound h)
  have hmul : p * a = a := by
    apply ext_rel_iff.mpr; intro u v; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases u with x | x <;> rcases v with y | y <;> exact Quotient.exact (Option.some.inj (hle h))
    · have hup : ∀ z : Fin n, z ≠ u₀ → P (0, z) (1, z) := fun z hz ↦
        (le_prodUpper p a) ((hp.2.2 z z).mpr ⟨hz, rfl⟩)
      rcases u with x | x <;> rcases v with y | y
      · by_cases hx : x = u₀
        · subst hx; rw [hker_sing y h]
        · have hy : y ≠ u₀ := fun hy ↦ hx (hker_sing x (hy ▸ a.rel_symm h))
          exact P.trans' (hup x hx) (P.trans' ((le_prodLower p a) h) (P.symm' (hup y hy)))
      · exact P.trans' (hup x (fun hx ↦ hu₀ (hx ▸ ⟨y, h⟩))) ((le_prodLower p a) h)
      · exact P.trans' ((le_prodLower p a) h)
          (P.symm' (hup y (fun hy ↦ hu₀ (hy ▸ ⟨x, a.rel_symm h⟩))))
      · exact (le_prodLower p a) h
  refine ⟨hmul, ?_⟩
  rw [floatingCount_def, ← Nat.card_congr (middleFloatEquiv p a)]
  have hS : p.coker ⊔ a.ker = a.ker := by rw [diagPair_coker, bot_sup_eq]
  have hU : ∀ x : Fin n, x ∈ middleFloatSet p a ↔ x = u₀ := fun x ↦ by
    rw [mem_middleFloatSet_iff, hS, diagPair_codom]
    exact ⟨fun hx ↦ by by_contra hne; exact (hx x (a.ker.refl' x)).1 hne,
      fun h y hy ↦ by subst h; rw [hker_sing y hy]; exact ⟨not_not.mpr rfl, hu₀⟩⟩
  let e : Quotient ((p.coker ⊔ a.ker).comap (Subtype.val : middleFloatSet p a → Fin n)) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ Quotient.mk _ ⟨u₀, (hU u₀).mpr rfl⟩
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | _ x =>
        exact congrArg (Quotient.mk _) (Subtype.ext ((hU x.1).mp x.2).symm)
      right_inv := fun () ↦ rfl }
  exact (Nat.card_congr e).trans Nat.card_unique

private lemma diagT_mul_of_ker {n : ℕ} {u₀ v₀ : Fin n}
    {a : PartitionDiagram (Fin n)} (huv : a.ker u₀ v₀) : diagT u₀ v₀ * a = a := by
  classical
  let t := diagT u₀ v₀
  let P := prodGraphSetoid t a
  let φ : Fin 3 × Fin n → Quotient a.toSetoid := fun q ↦ match q.1 with
    | 2 => Quotient.mk a.toSetoid (Sum.inr q.2) | _ => Quotient.mk a.toSetoid (Sum.inl q.2)
  let f : Fin n → Fin n := Function.update id u₀ v₀
  have hker_f : ∀ z : Fin n, a.ker (f z) z := fun z ↦ by
    by_cases hz : z = u₀
    · subst hz; simp only [f, Function.update_self]; exact a.ker.symm' huv
    · simp only [f, Function.update_of_ne hz, id_eq]; exact a.ker.refl' z
  have hker_f' : ∀ x y : Fin n, f x = y → a.ker x y := fun x y h ↦
    a.ker.trans' (a.ker.symm' (hker_f x)) (h ▸ a.ker.refl' y)
  have ht_le : prodGraphSetoid (diagF1 u₀ v₀) (diagF2 u₀ v₀) ≤
      Setoid.ker (fun p : Fin 3 × Fin n ↦ Quotient.mk a.ker p.2) := by
    refine prodGraphSetoid_le_ker _ _ (fun p ↦ Quotient.mk a.ker p.2) ?_ ?_ <;>
      rintro (x | x) (y | y) h
    · exact Quotient.sound (a.ker.trans' (a.ker.symm' (hker_f x))
        (a.ker.trans' ((show f x = f y from h) ▸ a.ker.refl' _) (hker_f y)))
    · exact Quotient.sound (hker_f' x y h)
    · exact Quotient.sound (a.ker.symm' (hker_f' y x h.symm))
    · exact congrArg (Quotient.mk a.ker) h
    · exact congrArg (Quotient.mk a.ker) h
    · exact Quotient.sound (a.ker.symm' (hker_f' y x h.symm))
    · exact Quotient.sound (hker_f' x y h)
    · exact Quotient.sound (a.ker.trans' (a.ker.symm' (hker_f x))
        (a.ker.trans' ((show f x = f y from h) ▸ a.ker.refl' _) (hker_f y)))
  have hle : P ≤ Setoid.ker φ := by
    refine prodGraphSetoid_le_ker t a φ ?_ ?_
    · rintro (x | x) (y | y) h
      · exact Quotient.sound (@Quotient.exact _ a.ker x y
          (ht_le (show prodGraphSetoid _ _ (0, x) (0, y) from h)))
      · change Quotient.mk a.toSetoid (Sum.inl x) = Quotient.mk a.toSetoid (Sum.inl y)
        exact Quotient.sound (@Quotient.exact _ a.ker x y
          (ht_le (show prodGraphSetoid _ _ (0, x) (2, y) from h)))
      · change Quotient.mk a.toSetoid (Sum.inl x) = Quotient.mk a.toSetoid (Sum.inl y)
        exact Quotient.sound (@Quotient.exact _ a.ker x y
          (ht_le (show prodGraphSetoid _ _ (2, x) (0, y) from h)))
      · change Quotient.mk a.toSetoid (Sum.inl x) = Quotient.mk a.toSetoid (Sum.inl y)
        exact Quotient.sound (@Quotient.exact _ a.ker x y
          (ht_le (show prodGraphSetoid _ _ (2, x) (2, y) from h)))
    · rintro (x | x) (y | y) h <;> exact Quotient.sound h
  apply ext_rel_iff.mpr; intro u v; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases u with x | x <;> rcases v with y | y <;> exact Quotient.exact (hle h)
  · have hconn : ∀ w : Fin n ⊕ Fin n, P (Sum.elim (0, ·) (2, ·) w) (Sum.elim (1, ·) (2, ·) w) := by
      rintro (x | y)
      · exact (le_prodUpper t a) (diagT_rel_diag u₀ v₀ x)
      · exact P.refl' _
    exact P.trans' (hconn u) (P.trans' ((le_prodLower t a) h) (P.symm' (hconn v)))

private lemma mem_closure_idempotents_of_rank_lt {n : ℕ} (a : PartitionDiagram (Fin n))
    (ha : a.rank < n) :
    a ∈ Subsemigroup.closure {e : PartitionDiagram (Fin n) | IsIdempotentElem e} := by
  classical
  by_cases hr0 : a.rank = 0
  · have hdom_empty : a.dom = ∅ := by
      by_contra hne; obtain ⟨x, y, hxy⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < a.rank := by
        rw [rank_def]
        exact Nat.card_pos_iff.mpr ⟨⟨⟨Quotient.mk a.toSetoid (Sum.inl x), ⟨x, rfl⟩,
          ⟨y, Quotient.sound (a.rel_symm hxy)⟩⟩⟩, inferInstance⟩
      omega
    have hcod_empty : a.codom = ∅ := by
      ext y; simp only [mem_codom_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hxy⟩; exact absurd (hdom_empty ▸ ⟨y, hxy⟩ : x ∈ (∅ : Set (Fin n))) id
    have hidem : IsIdempotentElem a := by
      let φ : Fin 3 × Fin n → Quotient a.ker ⊕ Quotient a.coker ⊕ Quotient (a.coker ⊔ a.ker) :=
        fun p ↦ match p.1 with
        | 0 => Sum.inl (Quotient.mk a.ker p.2)
        | 1 => Sum.inr (Sum.inr (Quotient.mk (a.coker ⊔ a.ker) p.2))
        | 2 => Sum.inr (Sum.inl (Quotient.mk a.coker p.2))
      have hle : prodGraphSetoid a a ≤ Setoid.ker φ := by
        refine prodGraphSetoid_le_ker a a φ ?_ ?_ <;> rintro (u | u) (v | v) huv
        · exact congrArg Sum.inl (Quotient.sound huv)
        · exact False.elim (hdom_empty ▸ ⟨v, huv⟩ : u ∈ (∅ : Set (Fin n)))
        · exact False.elim (hdom_empty ▸ ⟨u, a.rel_symm huv⟩ : v ∈ (∅ : Set (Fin n)))
        · exact congrArg (Sum.inr ∘ Sum.inr)
            (Quotient.sound ((le_sup_left : a.coker ≤ a.coker ⊔ a.ker) huv))
        · exact congrArg (Sum.inr ∘ Sum.inr)
            (Quotient.sound ((le_sup_right : a.ker ≤ a.coker ⊔ a.ker) huv))
        · exact False.elim (hcod_empty ▸ ⟨u, huv⟩ : v ∈ (∅ : Set (Fin n)))
        · exact False.elim (hcod_empty ▸ ⟨v, a.rel_symm huv⟩ : u ∈ (∅ : Set (Fin n)))
        · exact congrArg (Sum.inr ∘ Sum.inl) (Quotient.sound huv)
      exact ext_rel_upper_lower_iff
        (fun x y ↦ ⟨fun h ↦ show a.ker x y from Quotient.exact (Sum.inl.inj
          (show Sum.inl (Quotient.mk a.ker x) = Sum.inl (Quotient.mk a.ker y) from hle h)),
          fun h ↦ (le_prodUpper a a) h⟩)
        (fun x y ↦ ⟨fun h ↦ show a.coker x y from Quotient.exact (Sum.inl.inj (Sum.inr.inj
          (show Sum.inr (Sum.inl (Quotient.mk a.coker x)) =
            Sum.inr (Sum.inl (Quotient.mk a.coker y)) from hle h))),
          fun h ↦ (le_prodLower a a) h⟩)
        (fun x y ↦ ⟨fun h ↦ by have h' := hle h; simp [φ] at h',
          fun h ↦ False.elim (hdom_empty ▸ ⟨y, h⟩ : x ∈ (∅ : Set (Fin n)))⟩)
    exact Subsemigroup.subset_closure hidem
  · let K := Quotient (a.ker.comap (Subtype.val : a.dom → Fin n))
    let C := Quotient (a.coker.comap (Subtype.val : a.codom → Fin n))
    let repDom : K → Fin n := fun q ↦ (Quotient.out q).1
    let repCod : C → Fin n := fun q ↦ (Quotient.out q).1
    have hrepDom_inj : Function.Injective repDom := fun q₁ q₂ h ↦ by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, Subtype.ext h]
    have hrepCod_inj : Function.Injective repCod := fun q₁ q₂ h ↦ by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, Subtype.ext h]
    let A : Finset (Fin n) := Finset.univ.image repDom
    let B : Finset (Fin n) := Finset.univ.image repCod
    have hA_card : A.card = a.rank := by
      rw [Finset.card_image_of_injective _ hrepDom_inj, Finset.card_univ,
        ← Nat.card_eq_fintype_card, rank_eq_natCard_dom_quotKer]
    have hA_inj : ∀ x ∈ (A : Set (Fin n)), ∀ y ∈ (A : Set (Fin n)), a.ker x y → x = y := by
      rintro x hx y hy hker; obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hy
      exact congrArg repDom
        (by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound hker)
    have hB_inj : ∀ x ∈ (B : Set (Fin n)), ∀ y ∈ (B : Set (Fin n)), a.coker x y → x = y := by
      rintro x hx y hy hcok; obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hy
      exact congrArg repCod
        (by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound hcok)
    let eU := blockIdem a.ker (A : Set (Fin n))
    let eL := star (blockIdem a.coker (B : Set (Fin n)))
    let f : Fin n → Fin n := fun x ↦
      if hx : x ∈ a.dom then
        repCod (Quotient.mk'' ⟨Classical.choose hx, ⟨x, Classical.choose_spec hx⟩⟩)
      else x
    have hf_rel : ∀ x ∈ (A : Set (Fin n)), a.Rel (Sum.inl x) (Sum.inr (f x)) := fun x hx ↦ by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      have hxdom : repDom q ∈ a.dom := (Quotient.out q).2
      have hf_eq : f (repDom q) =
          repCod (Quotient.mk'' ⟨Classical.choose hxdom, ⟨_, Classical.choose_spec hxdom⟩⟩) :=
        dite_eq_left_of_eq_true (eq_true hxdom)
      rw [hf_eq]
      let q' : C := Quotient.mk'' ⟨Classical.choose hxdom, ⟨_, Classical.choose_spec hxdom⟩⟩
      exact a.rel_trans (Classical.choose_spec hxdom)
        (@Quotient.exact _ (a.coker.comap Subtype.val) _ _ (Quotient.out_eq q').symm)
    have hf_inj : Set.InjOn f (A : Set (Fin n)) := fun x hx y hy heq ↦
      hA_inj x hx y hy (a.rel_trans (hf_rel x hx) (heq ▸ a.rel_symm (hf_rel y hy)))
    let m := blockIdem ⊥ (A : Set (Fin n)) * ofFun f
    have hm_cl : m ∈ Subsemigroup.closure {e : PartitionDiagram (Fin n) | IsIdempotentElem e} :=
      blockIdem_bot_mul_ofFun_mem_closure _ A f (hA_card ▸ ha) hf_inj (le_refl _)
    have hUf_eq : eU * m = eU * ofFun f := by
      dsimp only [m]; rw [← mul_assoc, blockIdem_mul_bot a.ker _ hA_inj]
    have hUm_rel := blockIdem_mul_ofFun_rel a.ker (A : Set (Fin n)) f hA_inj hf_inj
    rw [← hUf_eq] at hUm_rel
    have hL := blockIdem_rel a.coker (B : Set (Fin n)) hB_inj
    have ha_eq : eU * m * eL = a := by
      let φ : Fin 3 × Fin n → Quotient a.toSetoid := fun p ↦ match p.1 with
        | 0 => Quotient.mk a.toSetoid (Sum.inl p.2) | _ => Quotient.mk a.toSetoid (Sum.inr p.2)
      have hle : prodGraphSetoid (eU * m) eL ≤ Setoid.ker φ := by
        refine prodGraphSetoid_le_ker (eU * m) eL φ ?_ ?_
        · rintro (u | u) (v | v) huv
          · exact Quotient.sound ((hUm_rel.1 u v).mp huv)
          · obtain ⟨s, hs, hks, hfs⟩ := (hUm_rel.2.2 u v).mp huv
            exact Quotient.sound (a.rel_trans hks (hfs ▸ hf_rel s hs))
          · obtain ⟨s, hs, hks, hfs⟩ := (hUm_rel.2.2 v u).mp ((eU * m).rel_symm huv)
            exact Quotient.sound (a.rel_symm (a.rel_trans hks (hfs ▸ hf_rel s hs)))
          · rw [(hUm_rel.2.1 u v).mp huv]
        · rintro (u | u) (v | v) huv
          · change (blockIdem a.coker (B : Set (Fin n))).Rel (Sum.inr u) (Sum.inr v) at huv
            rw [(hL.2.1 u v).mp huv]
          · change (blockIdem a.coker (B : Set (Fin n))).Rel (Sum.inr u) (Sum.inl v) at huv
            exact Quotient.sound (a.rel_symm ((hL.2.2 v u).mp ((blockIdem _ _).rel_symm huv)).2)
          · change (blockIdem a.coker (B : Set (Fin n))).Rel (Sum.inl u) (Sum.inr v) at huv
            exact Quotient.sound ((hL.2.2 u v).mp huv).2
          · change (blockIdem a.coker (B : Set (Fin n))).Rel (Sum.inl u) (Sum.inl v) at huv
            exact Quotient.sound ((hL.1 u v).mp huv)
      refine ext_rel_upper_lower_iff
        (fun x y ↦ ⟨fun h ↦ Quotient.exact (hle h),
          fun h ↦ (le_prodUpper _ _) ((hUm_rel.1 x y).mpr h)⟩)
        (fun x y ↦ ⟨fun h ↦ Quotient.exact (hle h), fun h ↦
          (le_prodLower _ _) (show eL.Rel (Sum.inr x) (Sum.inr y) from (hL.1 x y).mpr h)⟩)
        (fun x y ↦ ⟨fun h ↦ Quotient.exact (hle h), fun h ↦ by
          let qx : K := Quotient.mk'' ⟨x, ⟨y, h⟩⟩
          let s : Fin n := repDom qx
          have hsA : s ∈ (A : Set (Fin n)) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hker : a.ker x s :=
            (@Quotient.exact _ (a.ker.comap Subtype.val) _ _ (Quotient.out_eq qx).symm)
          let qy : C := Quotient.mk'' ⟨y, ⟨x, h⟩⟩
          let z : Fin n := repCod qy
          have hzB : z ∈ (B : Set (Fin n)) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hcok : a.coker z y :=
            @Quotient.exact _ (a.coker.comap Subtype.val) _ _ (Quotient.out_eq qy)
          have hf_eq_z : f s = z := hB_inj (f s) (by
            obtain ⟨q, _, hqs⟩ := Finset.mem_image.mp hsA
            have hxdom : repDom q ∈ a.dom := (Quotient.out q).2
            rw [← hqs, show f (repDom q) = repCod _ from dite_eq_left_of_eq_true (eq_true hxdom)]
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))) z hzB
            (a.rel_trans (a.rel_trans (a.rel_symm (hf_rel s hsA)) (a.rel_trans (a.rel_symm hker) h))
              (a.rel_symm hcok))
          have h1 := (hUm_rel.2.2 x z).mpr ⟨s, hsA, hker, hf_eq_z⟩
          have h2 : eL.Rel (Sum.inl z) (Sum.inr y) :=
            (blockIdem _ _).rel_symm ((hL.2.2 y z).mpr ⟨hzB, a.rel_symm hcok⟩)
          exact (prodGraphSetoid (eU * m) eL).trans'
            ((le_prodUpper _ _) h1) ((le_prodLower _ _) h2)⟩)
    rw [← ha_eq]
    let E := Subsemigroup.closure {e : PartitionDiagram (Fin n) | IsIdempotentElem e}
    exact E.mul_mem (E.mul_mem
      (Subsemigroup.subset_closure (blockIdem_isIdem a.ker _ hA_inj)) hm_cl)
      (Subsemigroup.subset_closure (show eL * eL = eL by
        rw [show eL * eL = star (blockIdem a.coker (B : Set (Fin n)) *
          blockIdem a.coker (B : Set (Fin n))) from (star_mul _ _).symm,
          (blockIdem_isIdem a.coker _ hB_inj).eq]))

/-- Characterization of the idempotent-generated submonoid of `TwistedPartition (Fin n)` for
`2 ≤ n`: it consists of `(0, 1)` together with all `(i, a)` of rank at most `n - 1`. -/
theorem subsemigroupClosure_idempotents_eq {n : ℕ} (hn : 2 ≤ n) :
    (Subsemigroup.closure { x : TwistedPartition (Fin n) | IsIdempotentElem x } :
      Set (TwistedPartition (Fin n))) =
      {1} ∪ { x : TwistedPartition (Fin n) | x.diagram.rank ≤ n - 1 } := by
  classical
  let ET := Subsemigroup.closure { x : TwistedPartition (Fin n) | IsIdempotentElem x }
  ext x; constructor
  · intro hx; induction hx using Subsemigroup.closure_induction with
    | mem e he =>
      by_cases hr : e.diagram.rank = n
      · have hd : e.diagram = 1 :=
          eq_one_of_isIdempotentElem_of_rank_eq ((isIdempotentElem_iff _).mp he).1 hr
        have ht : e.twist = 0 := by
          rw [((isIdempotentElem_iff _).mp he).2, hd, floatingCount_one_left, Nat.cast_zero,
            neg_zero]
        exact Or.inl (TwistedPartition.ext ht hd)
      · have hle : e.diagram.rank ≤ n := by
          simpa only [Fintype.card_fin] using e.diagram.rank_le_card
        exact Or.inr (show e.diagram.rank ≤ n - 1 by omega)
    | mul y z _ _ ihy ihz =>
      rcases ihy with rfl | hy
      · simpa only [one_mul] using ihz
      · exact Or.inr (le_trans (rank_mul_le_left y.diagram z.diagram) hy)
  · rintro (rfl | hx)
    · exact Subsemigroup.subset_closure IsIdempotentElem.one
    · change x.diagram.rank ≤ n - 1 at hx
      have hlt : x.diagram.rank < n := by omega
      have hlift : ∀ d : PartitionDiagram (Fin n),
          d ∈ Subsemigroup.closure {e : PartitionDiagram (Fin n) | IsIdempotentElem e} →
            ∃ k₀ : ℤ, (⟨k₀, d⟩ : TwistedPartition (Fin n)) ∈ ET := fun d hd ↦ by
        induction hd using Subsemigroup.closure_induction with
        | mem e he => exact ⟨-(floatingCount e e : ℤ),
            Subsemigroup.subset_closure ((isIdempotentElem_iff _).mpr ⟨he, rfl⟩)⟩
        | mul a b _ _ iha ihb =>
          obtain ⟨ka, hka⟩ := iha; obtain ⟨kb, hkb⟩ := ihb
          exact ⟨ka + kb + (floatingCount a b : ℤ), ET.mul_mem hka hkb⟩
      obtain ⟨k₀, hk₀⟩ := hlift x.diagram (mem_closure_idempotents_of_rank_lt x.diagram hlt)
      have hZ_p_t : ∀ (u₀ v₀ : Fin n), u₀ ≠ v₀ →
          (∀ m : ℤ, (⟨m, diagPair u₀⟩ : TwistedPartition (Fin n)) ∈ ET) ∧
          (∀ m : ℤ, (⟨m, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) ∈ ET) := fun u₀ v₀ huv ↦ by
        have hp_bar : (⟨-1, diagPair u₀⟩ : TwistedPartition (Fin n)) ∈ ET :=
          Subsemigroup.subset_closure ((isIdempotentElem_iff _).mpr
            ⟨diagPair_isIdem u₀, by rw [diagPair_floatingCount_self u₀]; rfl⟩)
        have hf1_bar : (⟨0, diagF1 u₀ v₀⟩ : TwistedPartition (Fin n)) ∈ ET :=
          Subsemigroup.subset_closure ((isIdempotentElem_iff _).mpr
            ⟨diagF1_isIdem, by rw [diagF1_floatingCount_self u₀ v₀]; rfl⟩)
        have hf2_bar : (⟨0, diagF2 u₀ v₀⟩ : TwistedPartition (Fin n)) ∈ ET :=
          Subsemigroup.subset_closure ((isIdempotentElem_iff _).mpr
            ⟨diagF2_isIdem, by rw [diagF2_floatingCount_self u₀ v₀]; rfl⟩)
        have ht_bar : (⟨0, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) ∈ ET :=
          Subsemigroup.subset_closure ((isIdempotentElem_iff _).mpr
            ⟨diagT_isIdem u₀ v₀, by rw [diagT_floatingCount_left]; rfl⟩)
        have ht1 : (⟨1, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) ∈ ET :=
          (TwistedPartition.ext (by
              simp only [mul_twist, diagF1_floatingCount_diagF2 huv]; rfl) rfl :
            (⟨0, diagF1 u₀ v₀⟩ : TwistedPartition (Fin n)) * ⟨0, diagF2 u₀ v₀⟩ =
              ⟨1, diagT u₀ v₀⟩) ▸ ET.mul_mem hf1_bar hf2_bar
        have htm1 : (⟨-1, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) ∈ ET :=
          (TwistedPartition.ext (by simp only [mul_twist, mul_diagram, diagT_floatingCount_left,
              diagT_floatingCount_right]; omega) (diagT_mul_diagPair_mul_diagT huv) :
            (⟨0, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) * ⟨-1, diagPair u₀⟩ * ⟨0, diagT u₀ v₀⟩ =
              ⟨-1, diagT u₀ v₀⟩) ▸ ET.mul_mem (ET.mul_mem ht_bar hp_bar) ht_bar
        have ht_all : ∀ m : ℤ, (⟨m, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) ∈ ET := by
          have step : ∀ s : ℤ, (⟨s, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) ∈ ET →
              ∀ k : ℕ, (⟨s * k, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) ∈ ET := fun s hs k ↦ by
            induction k with
            | zero => simpa only [Nat.cast_zero, mul_zero] using ht_bar
            | succ m ihm =>
              have htw : (⟨s * m, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) *
                  ⟨s, diagT u₀ v₀⟩ = ⟨s * (m + 1 : ℕ), diagT u₀ v₀⟩ :=
                TwistedPartition.ext (by
                  simp only [mul_twist, diagT_floatingCount_left]; push_cast; ring)
                  (diagT_isIdem u₀ v₀).eq
              exact htw ▸ ET.mul_mem ihm hs
          intro m; rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
          · simpa only [one_mul] using step 1 ht1 k
          · simpa only [neg_one_mul] using step (-1) htm1 k
        have hp_all : ∀ m : ℤ, (⟨m, diagPair u₀⟩ : TwistedPartition (Fin n)) ∈ ET := fun m ↦ by
          have hp_t_p : diagPair u₀ * diagT u₀ v₀ * diagPair u₀ = diagPair u₀ := by
            calc diagPair u₀ * diagT u₀ v₀ * diagPair u₀
              _ = (diagF2 u₀ v₀ * diagF1 u₀ v₀) * (diagF1 u₀ v₀ * diagF2 u₀ v₀) *
                  (diagF2 u₀ v₀ * diagF1 u₀ v₀) := by rw [← diagF2_mul_diagF1 huv, diagT]
              _ = diagF2 u₀ v₀ * ((diagF1 u₀ v₀ * diagF1 u₀ v₀) *
                  (diagF2 u₀ v₀ * diagF2 u₀ v₀) * diagF1 u₀ v₀) := by simp only [mul_assoc]
              _ = diagF2 u₀ v₀ * (diagF1 u₀ v₀ * star (diagF1 u₀ v₀) * diagF1 u₀ v₀) := by
                  rw [diagF1_isIdem.eq, diagF2_isIdem.eq]; rfl
              _ = diagPair u₀ := by
                  rw [mul_star_mul_self_eq, diagF2_mul_diagF1 huv]
          have hpt_flt : floatingCount (diagPair u₀ * diagT u₀ v₀) (diagPair u₀) = 0 := by
            have hpt : diagPair u₀ * diagT u₀ v₀ = diagF2 u₀ v₀ := by
              rw [← diagF2_mul_diagF1 huv, diagT, mul_assoc (diagF2 u₀ v₀),
                ← mul_assoc (diagF1 u₀ v₀), diagF1_isIdem.eq]
              change star (diagF1 u₀ v₀) * (diagF1 u₀ v₀ * star (diagF1 u₀ v₀)) =
                star (diagF1 u₀ v₀)
              rw [← mul_assoc, RegularStarSemigroup.star_mul_self_mul_star]
            rw [hpt]
            exact floatingCount_eq_zero_of_full_or fun z ↦
              ⟨z, ((diagF2 u₀ v₀).coker ⊔ (diagPair u₀).ker).refl' z,
                Or.inl ((diagF2_codom u₀ v₀).symm ▸ trivial)⟩
          exact (TwistedPartition.ext
            (by simp only [mul_twist, mul_diagram, diagT_floatingCount_right, hpt_flt]; omega)
            hp_t_p :
            (⟨-1, diagPair u₀⟩ : TwistedPartition (Fin n)) * ⟨m + 2, diagT u₀ v₀⟩ *
              ⟨-1, diagPair u₀⟩ = ⟨m, diagPair u₀⟩) ▸
            ET.mul_mem (ET.mul_mem hp_bar (ht_all (m + 2))) hp_bar
        exact ⟨hp_all, ht_all⟩
      by_cases hker_ne : ∃ u₀ v₀ : Fin n, u₀ ≠ v₀ ∧ x.diagram.ker u₀ v₀
      · obtain ⟨u₀, v₀, huv, hker⟩ := hker_ne
        exact (TwistedPartition.ext (by simp only [mul_twist, diagT_floatingCount_left]; omega)
            (diagT_mul_of_ker hker) :
          (⟨x.twist - k₀, diagT u₀ v₀⟩ : TwistedPartition (Fin n)) * ⟨k₀, x.diagram⟩ = x) ▸
          ET.mul_mem ((hZ_p_t u₀ v₀ huv).2 (x.twist - k₀)) hk₀
      · push Not at hker_ne
        have hker_sing : ∀ u v : Fin n, x.diagram.ker u v → v = u := fun u v h ↦ by
          by_contra hne; exact hker_ne u v (Ne.symm hne) h
        have hex_u₀ : ∃ u₀ : Fin n, u₀ ∉ x.diagram.dom := by
          by_contra hall; push Not at hall
          have hdom_univ : x.diagram.dom = Set.univ := Set.eq_univ_iff_forall.mpr hall
          have hker_bot : x.diagram.ker = ⊥ :=
            Setoid.ext fun u v ↦ ⟨fun h ↦ (hker_sing u v h).symm, fun h ↦ h ▸ x.diagram.ker.refl' u⟩
          have hrank : x.diagram.rank = n := by
            rw [rank_eq_natCard_dom_quotKer, hdom_univ, hker_bot]
            have hbot : (⊥ : Setoid (Fin n)).comap
                (Subtype.val : ↑(Set.univ : Set (Fin n)) → Fin n) = ⊥ :=
              Setoid.ext fun _ _ ↦ Subtype.ext_iff.symm
            rw [hbot, Nat.card_congr Setoid.quotientBotEquiv,
              Nat.card_congr (Equiv.Set.univ (Fin n)), Nat.card_eq_fintype_card, Fintype.card_fin]
          omega
        obtain ⟨u₀, hu₀⟩ := hex_u₀
        let v₀ : Fin n := if u₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have huv : u₀ ≠ v₀ := fun h ↦ by
          have hv := congrArg Fin.val h
          by_cases hu0 : u₀.1 = 0
          · simp only [v₀, hu0, ↓reduceIte] at hv; omega
          · simp only [v₀, hu0, ↓reduceIte] at hv
        obtain ⟨hp_mul, hp_flt⟩ := diagPair_mul_of_not_mem_dom hu₀ (hker_sing u₀)
        exact (TwistedPartition.ext (by simp only [mul_twist, hp_flt]; omega) hp_mul :
          (⟨x.twist - k₀ - 1, diagPair u₀⟩ : TwistedPartition (Fin n)) * ⟨k₀, x.diagram⟩ = x) ▸
          ET.mul_mem ((hZ_p_t u₀ v₀ huv).1 (x.twist - k₀ - 1)) hk₀

/-- The canonical semigroup homomorphism
`FreeIdempotentSemigroup (PartitionDiagram X) →ₙ* TwistedPartition X` sending
`igOf e ↦ (idemLift e).val`, factored through `biorderEquiv.toIGMulEquiv` and `igProjHom`. -/
noncomputable def igToTwistedHom {X : Type u} [Finite X] :
    FreeIdempotentSemigroup (PartitionDiagram X) →ₙ* TwistedPartition X :=
  (igProjHom (S := TwistedPartition X)).comp (biorderEquiv (X := X)).toIGMulEquiv.toMulHom

lemma igToTwistedHom_def {X : Type u} [Finite X] :
    igToTwistedHom (X := X) =
      (igProjHom (S := TwistedPartition X)).comp (biorderEquiv (X := X)).toIGMulEquiv.toMulHom :=
  rfl

@[simp, grind =] theorem igToTwistedHom_igOf {X : Type u} [Finite X]
    (e : IdempotentPoset (PartitionDiagram X)) :
    igToTwistedHom (igOf e) = (idemLift e).val := rfl

/-- Induced group homomorphism on maximal subgroups from `igToTwistedHom`, followed by the
isomorphism `maximalSubgroupMulEquiv` onto `Multiplicative ℤ × Equiv.Perm (Fin e₀.val.rank)`. -/
noncomputable def igMaximalSubgroupToProdPermHom {X : Type u} [Fintype X]
    (e₀ : IdempotentPoset (PartitionDiagram X)) :
    IdempotentPoset.MaximalSubgroup ⟨igOf e₀, igOf_isIdempotentElem e₀⟩ →*
      Multiplicative ℤ × Equiv.Perm (Fin e₀.val.rank) :=
  (maximalSubgroupMulEquiv e₀).toMonoidHom.comp
    { toFun := fun x ↦ ⟨igToTwistedHom x.val, by
        simpa only [mem_greenHClass_iff, igToTwistedHom_igOf] using x.mem.map igToTwistedHom⟩
      map_one' := IdempotentPoset.MaximalSubgroup.ext rfl
      map_mul' := fun x y ↦
        IdempotentPoset.MaximalSubgroup.ext (map_mul igToTwistedHom x.val y.val) }

lemma igMaximalSubgroupToProdPermHom_def {X : Type u} [Fintype X]
    (e₀ : IdempotentPoset (PartitionDiagram X))
    (x : IdempotentPoset.MaximalSubgroup ⟨igOf e₀, igOf_isIdempotentElem e₀⟩) :
    igMaximalSubgroupToProdPermHom e₀ x =
      maximalSubgroupMulEquiv e₀ ⟨igToTwistedHom x.val, by
        simpa only [mem_greenHClass_iff, igToTwistedHom_igOf] using x.mem.map igToTwistedHom⟩ :=
  rfl

/-- For `2 ≤ n` and any idempotent `e₀ : IdempotentPoset (PartitionDiagram (Fin n))` of rank
`≤ n - 1`, `igMaximalSubgroupToProdPermHom e₀` is surjective onto
`Multiplicative ℤ × Equiv.Perm (Fin e₀.val.rank)`. -/
theorem igMaximalSubgroupToProdPermHom_surjective {n : ℕ} (hn : 2 ≤ n)
    (e₀ : IdempotentPoset (PartitionDiagram (Fin n))) (hr : e₀.val.rank ≤ n - 1) :
    Function.Surjective (igMaximalSubgroupToProdPermHom e₀) := by
  classical
  intro target
  let y : IdempotentPoset.MaximalSubgroup (idemLift e₀) := (maximalSubgroupMulEquiv e₀).symm target
  have hy_rank : y.val.diagram.rank = e₀.val.rank :=
    PartitionDiagram.greenD_iff.mp (greenD_iff.mp y.mem.greenD)
  have hy_mem : y.val ∈
      Subsemigroup.closure { z : TwistedPartition (Fin n) | IsIdempotentElem z } := by
    rw [← SetLike.mem_coe, subsemigroupClosure_idempotents_eq hn]
    exact Or.inr (show y.val.diagram.rank ≤ n - 1 by omega)
  obtain ⟨L, hL, _, hL_idem, hL_prod, hy_head, hAlt, hLast_y⟩ :=
    Semigroup.fitzGerald_hall_factorization (isRegular y.val) hy_mem
  let liftIdem : TwistedPartition (Fin n) → IdempotentPoset (PartitionDiagram (Fin n)) := fun f ↦
    if hf : IsIdempotentElem f then biorderEquiv.symm ⟨f, hf⟩ else e₀
  have h_lift_eq : ∀ f ∈ L, igToTwistedHom (igOf (liftIdem f)) = f := fun f hf ↦ by
    have hfi := hL_idem f hf
    rw [igToTwistedHom_igOf]; simp only [liftIdem, hfi, ↓reduceDIte]
    exact congrArg IdempotentPoset.val (biorderEquiv.apply_symm_apply ⟨f, hfi⟩)
  let LIG : List (FreeIdempotentSemigroup (PartitionDiagram (Fin n))) :=
    L.map fun f ↦ igOf (liftIdem f)
  have hLIG_ne : LIG ≠ [] := fun hm ↦ hL (List.map_eq_nil_iff.mp hm)
  have hLIG_idem : ∀ z ∈ LIG, IsIdempotentElem z := by
    rintro z hz; rcases List.mem_map.mp hz with ⟨f, _, rfl⟩; exact igOf_isIdempotentElem _
  have h_diag : ∀ f ∈ L, (liftIdem f).val = f.diagram := fun f hf ↦ by
    have h := h_lift_eq f hf; rw [igToTwistedHom_igOf] at h
    simpa only [idemLift_val_diagram] using congrArg TwistedPartition.diagram h
  have hLIG_chain : ∀ (i : ℕ) (hi : i + 1 < LIG.length),
      GreenL LIG[i] LIG[i + 1] ∨ GreenR LIG[i] LIG[i + 1] := fun i hi ↦ by
    have hiL : i + 1 < L.length := List.length_map _ ▸ hi
    simp only [LIG, List.getElem_map, greenL_igOf_iff, greenR_igOf_iff]
    rw [h_diag _ (List.getElem_mem (Nat.lt_of_succ_lt hiL)), h_diag _ (List.getElem_mem hiL)]
    have hc := hAlt i hiL; split_ifs at hc
    · exact Or.inl (greenL_iff.mp hc)
    · exact Or.inr (greenR_iff.mp hc)
  obtain ⟨hR_prod, hL_prod_ig⟩ :=
    greenR_and_greenL_listProd_of_chain LIG hLIG_ne hLIG_idem hLIG_chain
  have hR_head : GreenR (LIG.head hLIG_ne) (igOf e₀) := by
    rw [List.head_map, greenR_igOf_iff, h_diag _ (List.head_mem hL)]
    exact greenR_iff.mp (hy_head.symm.trans y.mem.greenR)
  have hL_last : GreenL (LIG.getLast hLIG_ne) (igOf e₀) := by
    rw [List.getLast_map, greenL_igOf_iff, h_diag _ (List.getLast_mem hL)]
    exact greenL_iff.mp (hLast_y.trans y.mem.greenL)
  have hmap_prod : ∀ (M : List (TwistedPartition (Fin n))) (hM : M ≠ []),
      (∀ f ∈ M, igToTwistedHom (igOf (liftIdem f)) = f) →
        igToTwistedHom (listProd (M.map fun f ↦ igOf (liftIdem f))
          (fun hm ↦ hM (List.map_eq_nil_iff.mp hm))) = listProd M hM := by
    intro M; induction M using List.reverseRecOn with
    | nil => intro hM; exact (hM rfl).elim
    | append_singleton M z ih =>
      intro _ hMz; cases M with
      | nil =>
        simp only [List.nil_append, List.map_cons, List.map_nil, listProd_singleton]
        exact hMz z List.mem_cons_self
      | cons a as =>
        have hM_ne : a :: as ≠ [] := List.cons_ne_nil a as
        simp only [List.map_append, List.map_singleton]
        rw [listProd_append_singleton _ (fun hm ↦ hM_ne (List.map_eq_nil_iff.mp hm)),
          listProd_append_singleton (a :: as) hM_ne z, map_mul,
          ih hM_ne fun f hf ↦ hMz f (List.mem_append_left [z] hf),
          hMz z (List.mem_append_right _ List.mem_cons_self)]
  let x : IdempotentPoset.MaximalSubgroup ⟨igOf e₀, igOf_isIdempotentElem e₀⟩ :=
    ⟨listProd LIG hLIG_ne, ⟨hL_prod_ig.trans hL_last, hR_prod.trans hR_head⟩⟩
  refine ⟨x, ?_⟩; rw [igMaximalSubgroupToProdPermHom_def]
  have hx_eq : (⟨igToTwistedHom x.val, by
      simpa only [mem_greenHClass_iff, igToTwistedHom_igOf] using x.mem.map igToTwistedHom⟩ :
      IdempotentPoset.MaximalSubgroup (idemLift e₀)) = y :=
    IdempotentPoset.MaximalSubgroup.ext ((hmap_prod L hL h_lift_eq).trans hL_prod)
  rw [hx_eq]; exact (maximalSubgroupMulEquiv e₀).apply_symm_apply target

end IdempotentGenerated

/-! ### 2. `[Nontrivial]` Non-Vacuity Witness on `Fin 3` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 3` for `igMaximalSubgroupToProdPermHom_surjective` at
a rank-2 idempotent `e₀`, exhibiting a surjective group homomorphism onto
`Multiplicative ℤ × Equiv.Perm (Fin e₀.val.rank)` with `e₀.val.rank = 2`. -/
theorem exists_nontrivial_surmorphism_fin3 :
    ∃ (e₀ : IdempotentPoset (PartitionDiagram (Fin 3))),
      e₀.val.rank = 2 ∧
      Nontrivial (Multiplicative ℤ × Equiv.Perm (Fin e₀.val.rank)) ∧
      Function.Surjective (igMaximalSubgroupToProdPermHom e₀) := by
  let e₀ : IdempotentPoset (PartitionDiagram (Fin 3)) :=
    ⟨diagPair (0 : Fin 3), diagPair_isIdem 0⟩
  have hr : e₀.val.rank = 2 := by
    rw [PartitionDiagram.rank_eq_natCard_dom_quotKer]
    change Nat.card (Quotient ((diagPair (0 : Fin 3)).ker.comap
      (Subtype.val : (diagPair (0 : Fin 3)).dom → Fin 3))) = 2
    rw [diagPair_dom, diagPair_ker]
    have hbot : (⊥ : Setoid (Fin 3)).comap
        (Subtype.val : ↑({ x : Fin 3 | x ≠ 0 } : Set (Fin 3)) → Fin 3) = ⊥ :=
      Setoid.ext fun _ _ ↦ Subtype.ext_iff.symm
    rw [hbot, Nat.card_congr Setoid.quotientBotEquiv]
    let eqv : ({ x : Fin 3 | x ≠ 0 } : Set (Fin 3)) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = 1 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by fin_cases x <;> simp at hx ⊢)
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    exact (Nat.card_congr eqv).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin 2))
  refine ⟨e₀, hr, ⟨⟨(1, 1), (Multiplicative.ofAdd 1, 1), fun h ↦
    absurd (congrArg (fun p ↦ Multiplicative.toAdd p.1) h) (by decide)⟩⟩,
    igMaximalSubgroupToProdPermHom_surjective (by omega) e₀ (by omega)⟩

end Witnesses

end TwistedPartition

end Semigroup
