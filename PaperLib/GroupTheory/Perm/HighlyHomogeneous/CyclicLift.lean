module

public import PaperLib.GroupTheory.Perm.HighlyHomogeneous.Transitivity

/-!
# Basepoint Stabilizer Helpers and Cyclic Order Lift

This module implements basepoint-cut helpers and the cyclic-order stabilizer lift from a point
stabilizer `G_{x₀}` back to the full group `G` on an infinite discrete space `S`:

1. **Bottom Adjoining and Cut Helpers** (`Equiv.Perm.liftWithBot`,
   `Equiv.Perm.dense_in_aut_of_stab_dense`, `Equiv.Perm.cyclicOrder_of_cut_map`): adjoins `x₀` as a
   bottom element to a linear order on `{x : S // x ≠ x₀}`, bridges `Order.cutLinearOrder` and
   `Order.linearCyclicOrder`, and transfers subgroup density from `stabSubgroup G x₀` to `G`.
2. **Cyclic Order Lift** (`Equiv.Perm.cyclic_case_of_stab_orderAut`): if `G` is highly homogeneous
   and `stabSubgroup G x₀` preserves and is dense in `Aut({x // x ≠ x₀}, ≤')` for a dense unbounded
   linear order `≤'`, then `G` preserves and is dense in `Aut(S, K)` for the dense cyclic order `K`
   obtained from `≤'`.

## Main declarations

- `Equiv.Perm.liftWithBot`, `Equiv.Perm.liftWithBot_lt_coe_iff`,
  `Equiv.Perm.liftWithBot_dense_noMax`, `Equiv.Perm.cutLinearOrder_liftWithBot_lt`.
- `Equiv.Perm.dense_in_aut_of_stab_dense`, `Equiv.Perm.cyclicOrder_of_cut_map`,
  `Equiv.Perm.liftWithBot_cyclic_base_z₀`, `Equiv.Perm.cut_map_of_side_swapping_monotone`.
- `Equiv.Perm.cyclic_case_of_stab_orderAut`.
-/

@[expose] public section

open MulAction

namespace Equiv.Perm

section BasepointHelpers

/-- Adjoin `x₀ : S` as a bottom element to a linear order on `{x : S // x ≠ x₀}`. -/
@[instance_reducible]
noncomputable def liftWithBot {S : Type*} (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀}) : LinearOrder S :=
  let lt_r : S → S → Prop := fun a b ↦
    (a = x₀ ∧ b ≠ x₀) ∨ (∃ ha : a ≠ x₀, ∃ hb : b ≠ x₀, lo'.lt ⟨a, ha⟩ ⟨b, hb⟩)
  linearOrderOfStrictLT lt_r
    (by
      rintro a (⟨rfl, h⟩ | ⟨_, _, h⟩)
      · exact h rfl
      · exact @lt_irrefl _ lo'.toPreorder _ h)
    (by
      rintro a b (⟨rfl, hb⟩ | ⟨_, hb, hab⟩) (⟨rfl, ha'⟩ | ⟨_, ha', hba⟩)
      · exact hb rfl
      · exact ha' rfl
      · exact hb rfl
      · exact @lt_asymm _ lo'.toPreorder _ _ hab hba)
    (by
      rintro a b c (⟨rfl, hb⟩ | ⟨ha, hb, hab⟩) (⟨rfl, hc⟩ | ⟨_, hc, hbc⟩)
      · exact absurd rfl hb
      · exact Or.inl ⟨rfl, hc⟩
      · exact absurd rfl hb
      · exact Or.inr ⟨ha, hc, @lt_trans _ lo'.toPreorder _ _ _ hab hbc⟩)
    (fun a b hab ↦ by
      by_cases ha : a = x₀
      · exact Or.inl (Or.inl ⟨ha, fun hb ↦ hab (ha.trans hb.symm)⟩)
      · by_cases hb : b = x₀
        · exact Or.inr (Or.inl ⟨hb, ha⟩)
        · rcases @lt_trichotomy _ lo' ⟨a, ha⟩ ⟨b, hb⟩ with h | h | h
          · exact Or.inl (Or.inr ⟨ha, hb, h⟩)
          · exact absurd (congrArg Subtype.val h) hab
          · exact Or.inr (Or.inr ⟨hb, ha, h⟩))

/-- Equivalence between `liftWithBot x₀ lo'` and `lo'` off `x₀`. -/
theorem liftWithBot_lt_coe_iff {S : Type*} (x₀ : S) (lo' : LinearOrder {x : S // x ≠ x₀})
    (u v : {x : S // x ≠ x₀}) : @LT.lt S (liftWithBot x₀ lo').toLT u.1 v.1 ↔ lo'.lt u v :=
  ⟨by
    rintro (⟨h, _⟩ | ⟨_, _, h⟩)
    · exact absurd h u.2
    · exact h,
   fun h ↦ Or.inr ⟨u.2, v.2, h⟩⟩

/-- Adjoining a bottom element to a dense unbounded order yields a dense order with no max. -/
theorem liftWithBot_dense_noMax {S : Type*} [Infinite S] (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀}) (hd : @DenselyOrdered _ lo'.toLT)
    (hm : @NoMinOrder _ lo'.toLT) (hM : @NoMaxOrder _ lo'.toLT) :
    @DenselyOrdered S (liftWithBot x₀ lo').toLT ∧ @NoMaxOrder S (liftWithBot x₀ lo').toLT := by
  have : Infinite {x : S // x ≠ x₀} := infinite_ne_subtype x₀
  obtain ⟨w₀⟩ := (inferInstance : Nonempty {x : S // x ≠ x₀})
  refine ⟨@DenselyOrdered.mk S (liftWithBot x₀ lo').toLT fun a b hab ↦ ?_,
    @NoMaxOrder.mk S (liftWithBot x₀ lo').toLT fun a ↦ ?_⟩
  · rcases hab with ⟨ha, hb⟩ | ⟨ha, hb, hlt⟩
    · obtain ⟨z, hz⟩ := @exists_lt _ lo'.toLT hm ⟨b, hb⟩
      exact ⟨z.1, Or.inl ⟨ha, z.2⟩, (liftWithBot_lt_coe_iff x₀ lo' z ⟨b, hb⟩).mpr hz⟩
    · obtain ⟨z, h1, h2⟩ := @exists_between _ lo'.toLT hd ⟨a, ha⟩ ⟨b, hb⟩ hlt
      exact ⟨z.1, (liftWithBot_lt_coe_iff x₀ lo' ⟨a, ha⟩ z).mpr h1,
        (liftWithBot_lt_coe_iff x₀ lo' z ⟨b, hb⟩).mpr h2⟩
  · by_cases ha : a = x₀
    · rw [ha]; exact ⟨w₀.1, Or.inl ⟨rfl, w₀.2⟩⟩
    · obtain ⟨z, hz⟩ := @exists_gt _ lo'.toLT hM ⟨a, ha⟩
      exact ⟨z.1, (liftWithBot_lt_coe_iff x₀ lo' ⟨a, ha⟩ z).mpr hz⟩

/-- Cutting `liftWithBot x₀ lo'` at `x₀` recovers `lo'`. -/
theorem cutLinearOrder_liftWithBot_lt {S : Type*} (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀}) (u v : {x : S // x ≠ x₀}) :
    @LT.lt _ (@Order.cutLinearOrder S (liftWithBot x₀ lo') x₀).toLT u v ↔ lo'.lt u v := by
  rw [@Order.cutLinearOrder_lt_iff S (liftWithBot x₀ lo') x₀,
    @Order.linearCyclicOrder_iff S (liftWithBot x₀ lo')]
  have h0u : @LT.lt S (liftWithBot x₀ lo').toLT x₀ u.1 := Or.inl ⟨rfl, u.2⟩
  have h0v : @LT.lt S (liftWithBot x₀ lo').toLT x₀ v.1 := Or.inl ⟨rfl, v.2⟩
  constructor
  · rintro (⟨_, huv⟩ | ⟨_, h⟩ | ⟨h, _⟩)
    · exact (liftWithBot_lt_coe_iff x₀ lo' u v).mp huv
    · exact absurd h (@lt_asymm S (liftWithBot x₀ lo').toPreorder _ _ h0v)
    · exact absurd h (@lt_asymm S (liftWithBot x₀ lo').toPreorder _ _ h0v)
  · intro huv; exact Or.inl ⟨h0u, (liftWithBot_lt_coe_iff x₀ lo' u v).mpr huv⟩

/-- Density transfers from the point stabilizer `stabSubgroup G x₀` to `G` under pretransitivity. -/
theorem dense_in_aut_of_stab_dense {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    {G H : Subgroup (Perm S)} (hG : IsPretransitive G S) (hGH : G ≤ H) (x₀ : S)
    {H' : Subgroup (Perm {x : S // x ≠ x₀})}
    (hmap : Subgroup.map (Order.extendFixingPoint x₀) H' = H ⊓ MulAction.stabilizer (Perm S) x₀)
    (hdense : IsDenseInSubgroup (stabSubgroup G x₀) H') (hle : stabSubgroup G x₀ ≤ H') :
    IsDenseInSubgroup G H := by
  classical
  rw [isDenseInSubgroup_iff_forall_finset hGH]; intro h hh T
  obtain ⟨g₀, hg₀⟩ := hG.exists_smul_eq (h x₀) x₀
  have hh' : g₀.1 * h ∈ H ⊓ MulAction.stabilizer (Perm S) x₀ := ⟨H.mul_mem (hGH g₀.2) hh, hg₀⟩
  rw [← hmap, Subgroup.mem_map] at hh'; obtain ⟨τ, hτ, hτ_eq⟩ := hh'
  let T' : Finset {x : S // x ≠ x₀} := (T.erase x₀).attach.map
    ⟨fun (x : {y // y ∈ T.erase x₀}) ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
      fun _ _ heq ↦ Subtype.ext (congrArg (fun z : {x : S // x ≠ x₀} ↦ z.1) heq)⟩
  obtain ⟨σ, hσG, hστ⟩ := (isDenseInSubgroup_iff_forall_finset hle).mp hdense τ hτ T'
  refine ⟨g₀.1⁻¹ * Order.extendFixingPoint x₀ σ,
    G.mul_mem (G.inv_mem g₀.2) (mem_stabSubgroup_iff.mp hσG), fun t ht ↦ ?_⟩
  change g₀.1⁻¹ (Order.extendFixingPoint x₀ σ t) = h t
  by_cases htx : t = x₀
  · rw [htx, Order.extendFixingPoint_apply_self]
    have hg0h := congrArg (⇑(g₀.1⁻¹)) (show g₀.1 (h x₀) = x₀ from hg₀); simpa using hg0h.symm
  · have htT' : (⟨t, htx⟩ : {x : S // x ≠ x₀}) ∈ T' := Finset.mem_map.mpr
      ⟨⟨t, Finset.mem_erase.mpr ⟨htx, ht⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hσ_eq := congrArg Subtype.val (hστ ⟨t, htx⟩ htT')
    rw [Order.extendFixingPoint_apply_ne x₀ σ htx, hσ_eq,
      ← Order.extendFixingPoint_apply_ne x₀ τ htx, hτ_eq]
    exact g₀.1.symm_apply_apply (h t)

/-- A permutation mapping `x₀` to `z₀` preserves or reverses the cyclic order iff its cut at
`x₀` maps `lo'` to the cut at `z₀`. -/
theorem cyclicOrder_of_cut_map {S : Type*} (x₀ : S) (lo' : LinearOrder {x : S // x ≠ x₀})
    (z₀ : {x : S // x ≠ x₀}) (φ : Perm S) (rev : Bool) (hφ0 : φ x₀ = z₀.1)
    (hcut : ∀ u v : {x : S // x ≠ x₀},
      @Order.linearCyclicOrder S (liftWithBot x₀ lo') z₀.1 (φ u.1) (φ v.1) ↔
        if rev then lo'.lt v u else lo'.lt u v) :
    ∀ a b c : S, @Order.linearCyclicOrder S (liftWithBot x₀ lo') (φ a) (φ b) (φ c) ↔
      if rev then @Order.linearCyclicOrder S (liftWithBot x₀ lo') a c b
      else @Order.linearCyclicOrder S (liftWithBot x₀ lo') a b c := by
  let lo := liftWithBot x₀ lo'; let K := @Order.linearCyclicOrder S lo
  have hne_f : ∀ {p q r p' q' r' : S}, (p = q ∨ q = r ∨ p = r) → (p' = q' ∨ q' = r' ∨ p' = r') →
      (K p q r ↔ K p' q' r') := fun h1 h2 ↦
    iff_of_false (fun h ↦ by
      have hn := @Order.linearCyclicOrder_ne S lo _ _ _ h
      rcases h1 with he | he | he <;> first | exact hn.1 he | exact hn.2.1 he | exact hn.2.2 he)
      (fun h ↦ by
      have hn := @Order.linearCyclicOrder_ne S lo _ _ _ h
      rcases h2 with he | he | he <;> first | exact hn.1 he | exact hn.2.1 he | exact hn.2.2 he)
  intro a b c
  by_cases ha : a = x₀ <;> by_cases hb : b = x₀ <;> by_cases hc : c = x₀
  · rw [ha, hb, hc]; cases rev <;> exact hne_f (Or.inl rfl) (Or.inl rfl)
  · rw [ha, hb]; cases rev
    · exact hne_f (Or.inl rfl) (Or.inl rfl)
    · exact hne_f (Or.inl rfl) (Or.inr (Or.inr rfl))
  · rw [ha, hc]; cases rev
    · exact hne_f (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    · exact hne_f (Or.inr (Or.inr rfl)) (Or.inl rfl)
  · rw [ha, hφ0]; cases rev <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [← @Order.cutLinearOrder_lt_iff S lo x₀ ⟨b, hb⟩ ⟨c, hc⟩, cutLinearOrder_liftWithBot_lt]
      simpa using hcut ⟨b, hb⟩ ⟨c, hc⟩
    · rw [← @Order.cutLinearOrder_lt_iff S lo x₀ ⟨c, hc⟩ ⟨b, hb⟩, cutLinearOrder_liftWithBot_lt]
      simpa using hcut ⟨b, hb⟩ ⟨c, hc⟩
  · rw [hb, hc]; cases rev <;> exact hne_f (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  · rw [hb, hφ0]; cases rev <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [@Order.linearCyclicOrder_rotate S lo _ z₀.1 _,
        @Order.linearCyclicOrder_rotate S lo a x₀ _,
        ← @Order.cutLinearOrder_lt_iff S lo x₀ ⟨c, hc⟩ ⟨a, ha⟩, cutLinearOrder_liftWithBot_lt]
      simpa using hcut ⟨c, hc⟩ ⟨a, ha⟩
    · rw [@Order.linearCyclicOrder_rotate S lo _ z₀.1 _,
        @Order.linearCyclicOrder_rotate S lo a c x₀,
        @Order.linearCyclicOrder_rotate S lo c x₀ a,
        ← @Order.cutLinearOrder_lt_iff S lo x₀ ⟨a, ha⟩ ⟨c, hc⟩, cutLinearOrder_liftWithBot_lt]
      simpa using hcut ⟨c, hc⟩ ⟨a, ha⟩
  · rw [hc, hφ0]; cases rev <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [← @Order.linearCyclicOrder_rotate S lo z₀.1 _ _,
        ← @Order.linearCyclicOrder_rotate S lo x₀ a b,
        ← @Order.cutLinearOrder_lt_iff S lo x₀ ⟨a, ha⟩ ⟨b, hb⟩, cutLinearOrder_liftWithBot_lt]
      simpa using hcut ⟨a, ha⟩ ⟨b, hb⟩
    · rw [@Order.linearCyclicOrder_rotate S lo _ _ z₀.1,
        @Order.linearCyclicOrder_rotate S lo _ z₀.1 _, @Order.linearCyclicOrder_rotate S lo a x₀ b,
        ← @Order.cutLinearOrder_lt_iff S lo x₀ ⟨b, hb⟩ ⟨a, ha⟩, cutLinearOrder_liftWithBot_lt]
      simpa using hcut ⟨a, ha⟩ ⟨b, hb⟩
  · have hφne : ∀ u : {x : S // x ≠ x₀}, φ u.1 ≠ z₀.1 :=
      fun u h ↦ u.2 (φ.injective (h.trans hφ0.symm))
    let ua : {x : S // x ≠ z₀.1} := ⟨φ a, hφne ⟨a, ha⟩⟩
    let ub : {x : S // x ≠ z₀.1} := ⟨φ b, hφne ⟨b, hb⟩⟩
    let uc : {x : S // x ≠ z₀.1} := ⟨φ c, hφne ⟨c, hc⟩⟩
    rw [← @Order.linearCyclicOrder_cutLinearOrder_iff S lo z₀.1 ua ub uc]
    have hlt_c : ∀ u v : {x : S // x ≠ x₀},
        @LT.lt _ (@Order.cutLinearOrder S lo z₀.1).toLT ⟨φ u.1, hφne u⟩ ⟨φ v.1, hφne v⟩ ↔
          if rev then @LT.lt _ (@Order.cutLinearOrder S lo x₀).toLT v u
          else @LT.lt _ (@Order.cutLinearOrder S lo x₀).toLT u v := fun u v ↦ by
      rw [@Order.cutLinearOrder_lt_iff S lo z₀.1, hcut u v,
        cutLinearOrder_liftWithBot_lt x₀ lo' v u, cutLinearOrder_liftWithBot_lt x₀ lo' u v]
    cases rev <;> simp only [↓reduceIte, Bool.false_eq_true] at hlt_c ⊢
    · rw [← @Order.linearCyclicOrder_cutLinearOrder_iff S lo x₀ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩,
        @Order.linearCyclicOrder_iff _ (@Order.cutLinearOrder S lo z₀.1),
        @Order.linearCyclicOrder_iff _ (@Order.cutLinearOrder S lo x₀)]
      change _ ↔ _
      rw [hlt_c ⟨a, ha⟩ ⟨b, hb⟩, hlt_c ⟨b, hb⟩ ⟨c, hc⟩, hlt_c ⟨c, hc⟩ ⟨a, ha⟩]
    · rw [← @Order.linearCyclicOrder_cutLinearOrder_iff S lo x₀ ⟨a, ha⟩ ⟨c, hc⟩ ⟨b, hb⟩,
        @Order.linearCyclicOrder_iff _ (@Order.cutLinearOrder S lo z₀.1),
        @Order.linearCyclicOrder_iff _ (@Order.cutLinearOrder S lo x₀)]
      change _ ↔ _
      rw [hlt_c ⟨a, ha⟩ ⟨b, hb⟩, hlt_c ⟨b, hb⟩ ⟨c, hc⟩, hlt_c ⟨c, hc⟩ ⟨a, ha⟩]
      exact ⟨by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr ⟨h2, h1⟩),
        by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr ⟨h2, h1⟩)⟩

/-- Explicit characterization of the cyclic order of `liftWithBot x₀ lo'` with basepoint `z₀`. -/
theorem liftWithBot_cyclic_base_z₀ {S : Type*} (x₀ : S) (lo' : LinearOrder {x : S // x ≠ x₀})
    (z₀ : {x : S // x ≠ x₀}) (p q : {x : S // x ≠ z₀.1}) :
    @Order.linearCyclicOrder S (liftWithBot x₀ lo') z₀.1 p.1 q.1 ↔
      (p.1 = x₀ ∧ ∃ hq : q.1 ≠ x₀, lo'.lt ⟨q.1, hq⟩ z₀) ∨
      (q.1 = x₀ ∧ ∃ hp : p.1 ≠ x₀, lo'.lt z₀ ⟨p.1, hp⟩) ∨
      (∃ hp : p.1 ≠ x₀, ∃ hq : q.1 ≠ x₀,
        (lo'.lt z₀ ⟨p.1, hp⟩ ∧ lo'.lt ⟨q.1, hq⟩ z₀) ∨
        (lo'.lt z₀ ⟨p.1, hp⟩ ∧ lo'.lt z₀ ⟨q.1, hq⟩ ∧ lo'.lt ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
        (lo'.lt ⟨p.1, hp⟩ z₀ ∧ lo'.lt ⟨q.1, hq⟩ z₀ ∧ lo'.lt ⟨p.1, hp⟩ ⟨q.1, hq⟩)) := by
  let lo := liftWithBot x₀ lo'
  rw [@Order.linearCyclicOrder_iff S lo]
  have h0z : lo.lt x₀ z₀.1 := Or.inl ⟨rfl, z₀.2⟩
  by_cases hp : p.1 = x₀ <;> by_cases hq : q.1 = x₀
  · constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
      · rw [hp, hq] at h; exact False.elim (@lt_irrefl S lo.toPreorder x₀ h)
      · rw [hp, hq] at h; exact False.elim (@lt_irrefl S lo.toPreorder x₀ h)
      · rw [hp] at h; exact False.elim (@lt_asymm S lo.toPreorder _ _ h0z h)
    · rintro (⟨_, hq', _⟩ | ⟨_, hp', _⟩ | ⟨hp', _, _⟩)
      · exact False.elim (hq' hq)
      · exact False.elim (hp' hp)
      · exact False.elim (hp' hp)
  · have h0q : lo.lt x₀ q.1 := Or.inl ⟨rfl, hq⟩
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
      · rw [hp] at h; exact absurd h (@lt_asymm S lo.toPreorder _ _ h0z)
      · exact Or.inl ⟨hp, hq, (liftWithBot_lt_coe_iff x₀ lo' ⟨q.1, hq⟩ z₀).mp h⟩
      · rw [hp] at h; exact absurd h (@lt_asymm S lo.toPreorder _ _ h0z)
    · rintro (⟨_, hq', h⟩ | ⟨hq0, _⟩ | ⟨hp0, _⟩)
      · exact Or.inr (Or.inl ⟨by rwa [hp],
          (liftWithBot_lt_coe_iff x₀ lo' ⟨q.1, hq'⟩ z₀).mpr h⟩)
      · exact absurd hq0 hq
      · exact absurd hp hp0
  · have h0p : lo.lt x₀ p.1 := Or.inl ⟨rfl, hp⟩
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
      · rw [hq] at h; exact absurd h (@lt_asymm S lo.toPreorder _ _ h0p)
      · rw [hq] at h; exact absurd h (@lt_asymm S lo.toPreorder _ _ h0p)
      · exact Or.inr (Or.inl ⟨hq, hp, (liftWithBot_lt_coe_iff x₀ lo' z₀ ⟨p.1, hp⟩).mp h⟩)
    · rintro (⟨hp0, _⟩ | ⟨_, hp', h⟩ | ⟨_, hq0, _⟩)
      · exact absurd hp0 hp
      · exact Or.inr (Or.inr ⟨by rwa [hq],
          (liftWithBot_lt_coe_iff x₀ lo' z₀ ⟨p.1, hp'⟩).mpr h⟩)
      · exact absurd hq hq0
  · let p' : {x : S // x ≠ x₀} := ⟨p.1, hp⟩
    let q' : {x : S // x ≠ x₀} := ⟨q.1, hq⟩
    have hqz : q' ≠ z₀ := fun h ↦ q.2 (congrArg Subtype.val h)
    constructor
    · intro h
      refine Or.inr (Or.inr ⟨hp, hq, ?_⟩)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' := (liftWithBot_lt_coe_iff x₀ lo' z₀ p').mp h1
        have h2' := (liftWithBot_lt_coe_iff x₀ lo' p' q').mp h2
        rcases @lt_trichotomy _ lo' q' z₀ with hqzL | he | hqzR
        · exact Or.inl ⟨h1', hqzL⟩
        · exact absurd he hqz
        · exact Or.inr (Or.inl ⟨h1', hqzR, h2'⟩)
      · have h1' := (liftWithBot_lt_coe_iff x₀ lo' p' q').mp h1
        have h2' := (liftWithBot_lt_coe_iff x₀ lo' q' z₀).mp h2
        exact Or.inr (Or.inr ⟨@lt_trans _ lo'.toPreorder _ _ _ h1' h2', h2', h1'⟩)
      · have h1' := (liftWithBot_lt_coe_iff x₀ lo' q' z₀).mp h1
        have h2' := (liftWithBot_lt_coe_iff x₀ lo' z₀ p').mp h2
        exact Or.inl ⟨h2', h1'⟩
    · rintro (⟨hp0, _⟩ | ⟨hq0, _⟩ | ⟨hp', hq', h⟩)
      · exact absurd hp0 hp
      · exact absurd hq0 hq
      · rcases h with ⟨h1, h2⟩ | ⟨h1, _, h3⟩ | ⟨_, h2, h3⟩
        · exact Or.inr (Or.inr ⟨(liftWithBot_lt_coe_iff x₀ lo' ⟨q.1, hq'⟩ z₀).mpr h2,
            (liftWithBot_lt_coe_iff x₀ lo' z₀ ⟨p.1, hp'⟩).mpr h1⟩)
        · exact Or.inl ⟨(liftWithBot_lt_coe_iff x₀ lo' z₀ ⟨p.1, hp'⟩).mpr h1,
            (liftWithBot_lt_coe_iff x₀ lo' ⟨p.1, hp'⟩ ⟨q.1, hq'⟩).mpr h3⟩
        · exact Or.inr (Or.inl ⟨(liftWithBot_lt_coe_iff x₀ lo' ⟨p.1, hp'⟩ ⟨q.1, hq'⟩).mpr h3,
            (liftWithBot_lt_coe_iff x₀ lo' ⟨q.1, hq'⟩ z₀).mpr h2⟩)

/-- A permutation swapping the two intervals around `z₀` and `x₀` monotonically preserves the
cyclic cut order. -/
theorem cut_map_of_side_swapping_monotone {S : Type*} (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀}) (z₀ : {x : S // x ≠ x₀}) (g₁ : Perm S)
    (hg₁0 : g₁ x₀ = z₀.1) (hg₁z : g₁ z₀.1 = x₀)
    (hRL : ∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt ⟨g₁ a.1, ha'⟩ z₀)
    (hLR : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt z₀ ⟨g₁ a.1, ha'⟩)
    (hmonoL : ∀ a b : {x : S // x ≠ x₀}, lo'.lt a z₀ → lo'.lt b z₀ → lo'.lt a b →
      ∀ ha' hb', lo'.lt ⟨g₁ a.1, ha'⟩ ⟨g₁ b.1, hb'⟩)
    (hmonoR : ∀ a b : {x : S // x ≠ x₀}, lo'.lt z₀ a → lo'.lt z₀ b → lo'.lt a b →
      ∀ ha' hb', lo'.lt ⟨g₁ a.1, ha'⟩ ⟨g₁ b.1, hb'⟩) :
    ∀ u v : {x : S // x ≠ x₀},
      @Order.linearCyclicOrder S (liftWithBot x₀ lo') z₀.1 (g₁ u.1) (g₁ v.1) ↔ lo'.lt u v := by
  intro u v
  have hu_ne : g₁ u.1 ≠ z₀.1 := fun h ↦ u.2 (g₁.injective (h.trans hg₁0.symm))
  have hv_ne : g₁ v.1 ≠ z₀.1 := fun h ↦ v.2 (g₁.injective (h.trans hg₁0.symm))
  rw [liftWithBot_cyclic_base_z₀ x₀ lo' z₀ ⟨g₁ u.1, hu_ne⟩ ⟨g₁ v.1, hv_ne⟩]
  have hne_of_lt : ∀ w : {x : S // x ≠ x₀}, lo'.lt w z₀ → g₁ w.1 ≠ x₀ := fun w hw h ↦
    @lt_irrefl _ lo'.toPreorder z₀ (Subtype.ext (g₁.injective (h.trans hg₁z.symm)) ▸ hw)
  have hne_of_gt : ∀ w : {x : S // x ≠ x₀}, lo'.lt z₀ w → g₁ w.1 ≠ x₀ := fun w hw h ↦
    @lt_irrefl _ lo'.toPreorder z₀ (Subtype.ext (g₁.injective (h.trans hg₁z.symm)) ▸ hw)
  rcases @lt_trichotomy _ lo' u z₀ with huL | huEq | huR <;>
    rcases @lt_trichotomy _ lo' v z₀ with hvL | hvEq | hvR
  · have hu' := hne_of_lt u huL; have hv' := hne_of_lt v hvL
    have h1 := hLR u huL hu'; have h2 := hLR v hvL hv'
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩⟩)
      · exact absurd h hu'
      · exact absurd h hv'
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h2)
      · rcases @lt_trichotomy _ lo' u v with huv | rfl | hvu
        · exact huv
        · exact absurd h (@lt_irrefl _ lo'.toPreorder _)
        · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ (hmonoL v u hvL huL hvu hv' hu'))
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
    · exact fun huv ↦ Or.inr (Or.inr
        ⟨hu', hv', Or.inr (Or.inl ⟨h1, h2, hmonoL u v huL hvL huv hu' hv'⟩)⟩)
  · subst hvEq
    have hu' := hne_of_lt u huL
    exact ⟨fun _ ↦ huL, fun _ ↦ Or.inr (Or.inl ⟨hg₁z, hu', hLR u huL hu'⟩)⟩
  · have hu' := hne_of_lt u huL; have hv' := hne_of_gt v hvR
    have h1 := hLR u huL hu'; have h2 := hRL v hvR hv'
    exact ⟨fun _ ↦ @lt_trans _ lo'.toPreorder _ _ _ huL hvR,
      fun _ ↦ Or.inr (Or.inr ⟨hu', hv', Or.inl ⟨h1, h2⟩⟩)⟩
  · subst huEq
    have hv' := hne_of_lt v hvL
    have h1 := hLR v hvL hv'
    constructor
    · rintro (⟨_, hq', h⟩ | ⟨h, _⟩ | ⟨hp', _⟩)
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · exact absurd h hv'
      · exact absurd hg₁z hp'
    · intro hlt; exact absurd hlt (@lt_asymm _ lo'.toPreorder _ _ hvL)
  · subst huEq; subst hvEq
    constructor
    · rintro (⟨_, hq', _⟩ | ⟨_, hp', _⟩ | ⟨hp', _⟩)
      · exact absurd hg₁z hq'
      · exact absurd hg₁z hp'
      · exact absurd hg₁z hp'
    · intro h; exact absurd h (@lt_irrefl _ lo'.toPreorder _)
  · subst huEq
    have hv' := hne_of_gt v hvR
    have h2 := hRL v hvR hv'
    exact ⟨fun _ ↦ hvR, fun _ ↦ Or.inl ⟨hg₁z, hv', h2⟩⟩
  · have hu' := hne_of_gt u huR; have hv' := hne_of_lt v hvL
    have h1 := hRL u huR hu'; have h2 := hLR v hvL hv'
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩⟩)
      · exact absurd h hu'
      · exact absurd h hv'
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h2)
    · intro hlt
      exact absurd hlt (@lt_asymm _ lo'.toPreorder _ _ (@lt_trans _ lo'.toPreorder _ _ _ hvL huR))
  · subst hvEq
    have hu' := hne_of_gt u huR
    have h1 := hRL u huR hu'
    constructor
    · rintro (⟨h, _⟩ | ⟨_, hp', h⟩ | ⟨_, hq', _⟩)
      · exact absurd h hu'
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · exact absurd hg₁z hq'
    · intro hlt; exact absurd hlt (@lt_asymm _ lo'.toPreorder _ _ huR)
  · have hu' := hne_of_gt u huR; have hv' := hne_of_gt v hvR
    have h1 := hRL u huR hu'; have h2 := hRL v hvR hv'
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩⟩)
      · exact absurd h hu'
      · exact absurd h hv'
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · rcases @lt_trichotomy _ lo' u v with huv | rfl | hvu
        · exact huv
        · exact absurd h (@lt_irrefl _ lo'.toPreorder _)
        · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ (hmonoR v u hvR huR hvu hv' hu'))
    · exact fun huv ↦ Or.inr (Or.inr
        ⟨hu', hv', Or.inr (Or.inr ⟨h1, h2, hmonoR u v huR hvR huv hu' hv'⟩)⟩)

/-- Cyclic order lift from `Aut({x // x ≠ x₀}, ≤')` to `Aut(S, K)`. -/
theorem cyclic_case_of_stab_orderAut
    {S : Type*} [Infinite S] [TopologicalSpace S] [DiscreteTopology S]
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S) (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀})
    (hd : @DenselyOrdered _ lo'.toLT) (hm : @NoMinOrder _ lo'.toLT) (hM : @NoMaxOrder _ lo'.toLT)
    (hstab_hh : IsHighlyHomogeneous (stabSubgroup G x₀) {x : S // x ≠ x₀})
    (hstab_le : stabSubgroup G x₀ ≤ @Order.orderAutSubgroup _ lo')
    (hstab_dense : IsDenseInSubgroup (stabSubgroup G x₀) (@Order.orderAutSubgroup _ lo')) :
    ∃ K : S → S → S → Prop, Order.IsDenseCyclicOrder K ∧ G ≤ Order.cyclicAutSubgroup K ∧
      IsDenseInSubgroup G (Order.cyclicAutSubgroup K) := by
  let lo := liftWithBot x₀ lo'; let K := @Order.linearCyclicOrder S lo
  obtain ⟨hd_lo, hM_lo⟩ := liftWithBot_dense_noMax x₀ lo' hd hm hM
  have hcut_eq : @Order.orderAutSubgroup _ (@Order.cutLinearOrder S lo x₀) =
      @Order.orderAutSubgroup _ lo' := by
    ext τ; rw [@Order.mem_orderAutSubgroup_iff_lt _ (@Order.cutLinearOrder S lo x₀),
      @Order.mem_orderAutSubgroup_iff_lt _ lo']; simp only [cutLinearOrder_liftWithBot_lt]
  have hmap := hcut_eq ▸ @Order.map_extendFixingPoint_orderAutSubgroup S lo x₀
  have hstab_cyc : ∀ g ∈ G, g x₀ = x₀ → g ∈ Order.cyclicAutSubgroup K := fun g hg hgx ↦ by
    have hmem : g ∈ Order.cyclicAutSubgroup K ⊓ MulAction.stabilizer (Perm S) x₀ :=
      hmap ▸ ⟨restrictFixingPoint x₀ g hgx, hstab_le (restrictFixingPoint_mem_stabSubgroup hg hgx),
        extendFixingPoint_restrictFixingPoint x₀ g hgx⟩
    exact hmem.1
  have hG_le : G ≤ Order.cyclicAutSubgroup K := by
    intro g hg; by_cases hgx : g x₀ = x₀; · exact hstab_cyc g hg hgx
    have hgx_inv : g⁻¹ x₀ ≠ x₀ := fun h ↦ hgx (by simpa using (congrArg g h).symm)
    let z₀ : {x : S // x ≠ x₀} := ⟨g⁻¹ x₀, hgx_inv⟩
    obtain ⟨⟨u, hu⟩, huy⟩ := hstab_hh.isPretransitive.exists_smul_eq ⟨g x₀, hgx⟩ z₀
    have huG := mem_stabSubgroup_iff.mp hu
    let g₁ : Perm S := Order.extendFixingPoint x₀ u * g
    have hg₁G : g₁ ∈ G := G.mul_mem huG hg
    have hg₁0 : g₁ x₀ = z₀.1 := by
      change Order.extendFixingPoint x₀ u (g x₀) = z₀.1
      rw [Order.extendFixingPoint_apply_ne x₀ u hgx]; exact congrArg Subtype.val huy
    have hg₁z : g₁ z₀.1 = x₀ := by
      change Order.extendFixingPoint x₀ u (g (g⁻¹ x₀)) = x₀
      simp [Order.extendFixingPoint_apply_self]
    have h_side_orb : ∀ a b : {x : S // x ≠ x₀}, (lo'.lt a z₀ ∧ lo'.lt b z₀) ∨
        (lo'.lt z₀ a ∧ lo'.lt z₀ b) → ∃ τ ∈ stabSubgroup G x₀, τ z₀ = z₀ ∧ τ a = b := by
      intro a b hside; classical
      have ha : a ≠ z₀ := by
        rintro rfl; rcases hside with ⟨h, _⟩ | ⟨h, _⟩ <;> exact @lt_irrefl _ lo'.toPreorder _ h
      have hb : b ≠ z₀ := by
        rintro rfl; rcases hside with ⟨_, h⟩ | ⟨_, h⟩ <;> exact @lt_irrefl _ lo'.toPreorder _ h
      obtain ⟨⟨τ, hτ⟩, hτeq⟩ := hstab_hh {a, z₀} {b, z₀} (by simp [ha, hb])
      have hτm := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' τ).mp (hstab_le hτ)
      have h1 : τ a ∈ ({b, z₀} : Finset _) := hτeq ▸ Finset.mem_map.mpr ⟨a, by simp, rfl⟩
      have h2 : τ z₀ ∈ ({b, z₀} : Finset _) := hτeq ▸ Finset.mem_map.mpr ⟨z₀, by simp, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (τ.injective (h1.trans h2.symm)) ha
      · exact ⟨τ, hτ, h2, h1⟩
      · exfalso; rcases hside with ⟨haz, hbz⟩ | ⟨hza, hzb⟩
        · exact @lt_asymm _ lo'.toPreorder _ _ (h1 ▸ h2 ▸ hτm haz) hbz
        · exact @lt_asymm _ lo'.toPreorder _ _ (h1 ▸ h2 ▸ hτm hza) hzb
      · exact absurd (τ.injective (h1.trans h2.symm)) ha
    have h_opp_mono : ∀ (φ : Perm S), φ ∈ G → φ x₀ = z₀.1 → φ z₀.1 = x₀ →
        (∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt ⟨φ a.1, ha'⟩ z₀) ∧
        (∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt z₀ ⟨φ a.1, ha'⟩) ∧
        (∀ a b : {x : S // x ≠ x₀}, lo'.lt z₀ a → lo'.lt a b →
          ∀ ha' hb', lo'.lt ⟨φ a.1, ha'⟩ ⟨φ b.1, hb'⟩) := by
      intro φ hφG hφ0 hφz
      have hφ_ne : ∀ a : {x : S // x ≠ x₀}, a ≠ z₀ → φ a.1 ≠ x₀ := fun a ha h ↦
        ha (Subtype.ext (φ.injective (h.trans hφz.symm)))
      have hφ_nez : ∀ a : {x : S // x ≠ x₀}, a ≠ z₀ → φ a.1 ≠ z₀.1 := fun a ha h ↦
        a.2 (φ.injective (h.trans hφ0.symm))
      have hconj : ∀ a b : {x : S // x ≠ x₀}, (lo'.lt a z₀ ∧ lo'.lt b z₀) ∨
          (lo'.lt z₀ a ∧ lo'.lt z₀ b) → ∀ ha' hb',
          (lo'.lt ⟨φ a.1, ha'⟩ z₀ ∧ lo'.lt ⟨φ b.1, hb'⟩ z₀) ∨
          (lo'.lt z₀ ⟨φ a.1, ha'⟩ ∧ lo'.lt z₀ ⟨φ b.1, hb'⟩) := fun a b hside ha' hb' ↦ by
        obtain ⟨τ, hτ, hτz, hτab⟩ := h_side_orb a b hside
        let ψ := φ * Order.extendFixingPoint x₀ τ * φ⁻¹
        have hψG : ψ ∈ G := G.mul_mem (G.mul_mem hφG (mem_stabSubgroup_iff.mp hτ)) (G.inv_mem hφG)
        have hψ0 : ψ x₀ = x₀ := by
          change φ (Order.extendFixingPoint x₀ τ (φ⁻¹ x₀)) = x₀
          rw [show φ⁻¹ x₀ = z₀.1 by simpa using congrArg (⇑(φ⁻¹)) hφz.symm,
            Order.extendFixingPoint_apply_ne x₀ τ z₀.2, congrArg Subtype.val hτz, hφz]
        have hψz : ψ z₀.1 = z₀.1 := by
          change φ (Order.extendFixingPoint x₀ τ (φ⁻¹ z₀.1)) = z₀.1
          rw [show φ⁻¹ z₀.1 = x₀ by simpa using congrArg (⇑(φ⁻¹)) hφ0.symm,
            Order.extendFixingPoint_apply_self, hφ0]
        let τ' := restrictFixingPoint x₀ ψ hψ0
        have hτ'm := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' τ').mp
          (hstab_le (restrictFixingPoint_mem_stabSubgroup hψG hψ0))
        have hτ'z : τ' z₀ = z₀ := Subtype.ext hψz
        have hτ'ab : τ' ⟨φ a.1, ha'⟩ = ⟨φ b.1, hb'⟩ := Subtype.ext (by
          change φ (Order.extendFixingPoint x₀ τ (φ⁻¹ (φ a.1))) = φ b.1
          simp [Order.extendFixingPoint_apply_ne x₀ τ a.2, congrArg Subtype.val hτab])
        have ha_ne : a ≠ z₀ := by
          rintro rfl; rcases hside with ⟨h, _⟩ | ⟨h, _⟩ <;> exact @lt_irrefl _ lo'.toPreorder _ h
        rcases @lt_trichotomy _ lo' ⟨φ a.1, ha'⟩ z₀ with h | he | h
        · exact Or.inl ⟨h, hτ'ab ▸ hτ'z ▸ hτ'm h⟩
        · exact absurd (congrArg Subtype.val he) (hφ_nez a ha_ne)
        · exact Or.inr ⟨h, hτ'ab ▸ hτ'z ▸ hτ'm h⟩
      obtain ⟨b₀, hb₀⟩ := @exists_gt _ lo'.toLT hM z₀
      have hb₀_ne : b₀ ≠ z₀ := fun h ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ hb₀)
      have h_no_same_side : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha',
          (lo'.lt ⟨φ b₀.1, hφ_ne b₀ hb₀_ne⟩ z₀ ∧ lo'.lt ⟨φ a.1, ha'⟩ z₀) ∨
          (lo'.lt z₀ ⟨φ b₀.1, hφ_ne b₀ hb₀_ne⟩ ∧ lo'.lt z₀ ⟨φ a.1, ha'⟩) → False := by
        intro a ha ha' hsame
        obtain ⟨τ, hτ, hτz, hτeq⟩ := h_side_orb ⟨φ b₀.1, hφ_ne b₀ hb₀_ne⟩ ⟨φ a.1, ha'⟩ hsame
        let ψ := φ⁻¹ * Order.extendFixingPoint x₀ τ * φ
        have hψG : ψ ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hφG) (mem_stabSubgroup_iff.mp hτ)) hφG
        have hψ0 : ψ x₀ = x₀ := by
          change φ⁻¹ (Order.extendFixingPoint x₀ τ (φ x₀)) = x₀
          rw [hφ0, Order.extendFixingPoint_apply_ne x₀ τ z₀.2, congrArg Subtype.val hτz]
          exact (Equiv.symm_apply_eq φ).mpr hφ0.symm
        have hψz : ψ z₀.1 = z₀.1 := by
          change φ⁻¹ (Order.extendFixingPoint x₀ τ (φ z₀.1)) = z₀.1
          rw [hφz, Order.extendFixingPoint_apply_self]
          exact (Equiv.symm_apply_eq φ).mpr hφz.symm
        let τ' := restrictFixingPoint x₀ ψ hψ0
        have hτ'm := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' τ').mp
          (hstab_le (restrictFixingPoint_mem_stabSubgroup hψG hψ0))
        have hτ'b : τ' b₀ = a := Subtype.ext (by
          change φ⁻¹ (Order.extendFixingPoint x₀ τ (φ b₀.1)) = a.1
          rw [Order.extendFixingPoint_apply_ne x₀ τ (hφ_ne b₀ hb₀_ne), congrArg Subtype.val hτeq]
          exact φ.symm_apply_apply a.1)
        exact @lt_asymm _ lo'.toPreorder _ _ ha (hτ'b ▸ (Subtype.ext hψz : τ' z₀ = z₀) ▸ hτ'm hb₀)
      have h_R_to_L : ∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt ⟨φ a.1, ha'⟩ z₀ := by
        by_cases hφb : lo'.lt ⟨φ b₀.1, hφ_ne b₀ hb₀_ne⟩ z₀
        · intro a ha ha'
          rcases hconj b₀ a (Or.inr ⟨hb₀, ha⟩) (hφ_ne b₀ hb₀_ne) ha' with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1 (@lt_asymm _ lo'.toPreorder _ _ hφb)
        · exfalso
          have hφb_R : lo'.lt z₀ ⟨φ b₀.1, hφ_ne b₀ hb₀_ne⟩ :=
            (@lt_trichotomy _ lo' ⟨φ b₀.1, hφ_ne b₀ hb₀_ne⟩ z₀).resolve_left hφb |>.resolve_left
              (fun h ↦ hφ_nez b₀ hb₀_ne (congrArg Subtype.val h))
          have hR_R : ∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt z₀ ⟨φ a.1, ha'⟩ :=
            fun a ha ha' ↦ (hconj b₀ a (Or.inr ⟨hb₀, ha⟩) (hφ_ne b₀ hb₀_ne) ha').resolve_left
              (fun ⟨h1, _⟩ ↦ @lt_asymm _ lo'.toPreorder _ _ hφb_R h1) |>.2
          have hL_L : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt ⟨φ a.1, ha'⟩ z₀ :=
            fun a ha ha' ↦ by
              by_contra hnot
              exact h_no_same_side a ha ha' (Or.inr ⟨hφb_R,
                (@lt_trichotomy _ lo' ⟨φ a.1, ha'⟩ z₀).resolve_left hnot |>.resolve_left
                  (fun h ↦ hφ_nez a (fun e ↦ @lt_irrefl _ lo'.toPreorder z₀ (e ▸ ha))
                    (congrArg Subtype.val h))⟩)
          obtain ⟨⟨t, ht⟩, htz⟩ := hstab_hh.isPretransitive.exists_smul_eq z₀ b₀
          change t z₀ = b₀ at htz
          obtain ⟨⟨s, hs⟩, hsb⟩ :=
            hstab_hh.isPretransitive.exists_smul_eq ⟨φ b₀.1, hφ_ne b₀ hb₀_ne⟩ z₀
          change s ⟨φ b₀.1, hφ_ne b₀ hb₀_ne⟩ = z₀ at hsb
          have ht_m := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' t).mp (hstab_le ht)
          have hs_m := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' s).mp (hstab_le hs)
          let f := φ * Order.extendFixingPoint x₀ s * φ * Order.extendFixingPoint x₀ t * φ
          have hfG : f ∈ G := G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hφG
            (mem_stabSubgroup_iff.mp hs)) hφG) (mem_stabSubgroup_iff.mp ht)) hφG
          have hfx₀ : f x₀ = x₀ := by
            change φ (Order.extendFixingPoint x₀ s (φ (Order.extendFixingPoint x₀ t (φ x₀)))) = x₀
            rw [hφ0, Order.extendFixingPoint_apply_ne x₀ t z₀.2, congrArg Subtype.val htz,
              Order.extendFixingPoint_apply_ne x₀ s (hφ_ne b₀ hb₀_ne),
              congrArg Subtype.val hsb, hφz]
          let τf := restrictFixingPoint x₀ f hfx₀
          have hf_m := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' τf).mp
            (hstab_le (restrictFixingPoint_mem_stabSubgroup hfG hfx₀))
          have htinv_L : lo'.lt (t⁻¹ z₀) z₀ := by
            by_contra hge; rcases (@lt_trichotomy _ lo' (t⁻¹ z₀) z₀).resolve_left hge with he | hgt
            · exact hb₀_ne (htz ▸ (congrArg (⇑t) he.symm).trans (t.apply_symm_apply z₀))
            · have h1 := ht_m hgt
              rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, htz] at h1
              exact @lt_asymm _ lo'.toPreorder _ _ hb₀ h1
          have hsz_L : lo'.lt (s z₀) z₀ := by
            have h1 := hs_m hφb_R
            rw [hsb] at h1
            exact h1
          have hv_ne : φ⁻¹ (t⁻¹ z₀).1 ≠ x₀ := fun h ↦ by
            have h1 : t⁻¹ z₀ = z₀ := Subtype.ext (by simpa [hφ0] using congrArg (⇑φ) h)
            rw [h1] at htinv_L
            exact @lt_irrefl _ lo'.toPreorder z₀ htinv_L
          let v : {x : S // x ≠ x₀} := ⟨φ⁻¹ (t⁻¹ z₀).1, hv_ne⟩
          have hv_L : lo'.lt v z₀ := by
            by_contra hge; rcases (@lt_trichotomy _ lo' v z₀).resolve_left hge with he | hgt
            · exact (t⁻¹ z₀).2 (by simpa [v, hφz] using congrArg (⇑φ) (congrArg Subtype.val he))
            · have h1 := hR_R v hgt (by simpa [v] using (t⁻¹ z₀).2)
              have hsub : (⟨φ v.1, by simpa [v] using (t⁻¹ z₀).2⟩ : {x : S // x ≠ x₀}) =
                  t⁻¹ z₀ := Subtype.ext (φ.apply_symm_apply (t⁻¹ z₀).1)
              exact @lt_asymm _ lo'.toPreorder _ _ htinv_L (hsub ▸ h1)
          have hfv : τf v = z₀ := Subtype.ext (by
            change φ (Order.extendFixingPoint x₀ s (φ (Order.extendFixingPoint x₀ t
              (φ (φ⁻¹ (t⁻¹ z₀).1))))) = z₀.1
            rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply,
              Order.extendFixingPoint_apply_ne x₀ t (t⁻¹ z₀).2,
              show (t ⟨(t⁻¹ z₀).1, (t⁻¹ z₀).2⟩).1 = z₀.1 from
                congrArg Subtype.val (t.apply_symm_apply z₀), hφz,
              Order.extendFixingPoint_apply_self, hφ0])
          have hfz : lo'.lt (τf z₀) z₀ := by
            have hval : (τf z₀).1 = φ (s z₀).1 := by
              change φ (Order.extendFixingPoint x₀ s
                (φ (Order.extendFixingPoint x₀ t (φ z₀.1)))) = _
              rw [hφz, Order.extendFixingPoint_apply_self, hφ0,
                Order.extendFixingPoint_apply_ne x₀ s z₀.2]
            have hsub : (⟨φ (s z₀).1, hval ▸ (τf z₀).2⟩ : {x : S // x ≠ x₀}) = τf z₀ :=
              Subtype.ext hval.symm
            exact hsub ▸ hL_L (s z₀) hsz_L (hval ▸ (τf z₀).2)
          have hfz' := hf_m hv_L
          rw [hfv] at hfz'
          exact @lt_asymm _ lo'.toPreorder _ _ hfz hfz'
      have h_L_to_R : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt z₀ ⟨φ a.1, ha'⟩ :=
        fun a ha ha' ↦ by
          by_contra hnot
          exact h_no_same_side a ha ha' (Or.inl ⟨h_R_to_L b₀ hb₀ (hφ_ne b₀ hb₀_ne),
            (@lt_trichotomy _ lo' ⟨φ a.1, ha'⟩ z₀).resolve_right (fun h ↦ h.elim
              (fun he ↦ hφ_nez a (fun e ↦ @lt_irrefl _ lo'.toPreorder z₀ (e ▸ ha))
                (congrArg Subtype.val he))
              hnot)⟩)
      refine ⟨h_R_to_L, h_L_to_R, fun a b hza hab ha' hb' ↦ ?_⟩
      by_contra hnot
      have hba : lo'.lt ⟨φ b.1, hb'⟩ ⟨φ a.1, ha'⟩ :=
        (@lt_trichotomy _ lo' ⟨φ b.1, hb'⟩ ⟨φ a.1, ha'⟩).resolve_right (fun h ↦ h.elim
          (fun he ↦ @lt_irrefl _ lo'.toPreorder a
            (Subtype.ext (φ.injective (congrArg Subtype.val he)) ▸ hab))
          hnot)
      obtain ⟨⟨t, ht⟩, htz⟩ := hstab_hh.isPretransitive.exists_smul_eq z₀ a
      change t z₀ = a at htz
      obtain ⟨⟨s, hs⟩, hsb⟩ := hstab_hh.isPretransitive.exists_smul_eq ⟨φ a.1, ha'⟩ z₀
      change s ⟨φ a.1, ha'⟩ = z₀ at hsb
      have ht_m := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' t).mp (hstab_le ht)
      have hs_m := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' s).mp (hstab_le hs)
      let f := φ * Order.extendFixingPoint x₀ s * φ * Order.extendFixingPoint x₀ t * φ
      have hfG : f ∈ G := G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hφG
        (mem_stabSubgroup_iff.mp hs)) hφG) (mem_stabSubgroup_iff.mp ht)) hφG
      have hfx₀ : f x₀ = x₀ := by
        change φ (Order.extendFixingPoint x₀ s (φ (Order.extendFixingPoint x₀ t (φ x₀)))) = x₀
        rw [hφ0, Order.extendFixingPoint_apply_ne x₀ t z₀.2, congrArg Subtype.val htz,
          Order.extendFixingPoint_apply_ne x₀ s ha', congrArg Subtype.val hsb, hφz]
      let τf := restrictFixingPoint x₀ f hfx₀
      have hf_m := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' τf).mp
        (hstab_le (restrictFixingPoint_mem_stabSubgroup hfG hfx₀))
      have htinv_R : lo'.lt z₀ (t⁻¹ b) := by
        by_contra hle; rcases (@lt_trichotomy _ lo' z₀ (t⁻¹ b)).resolve_left hle with he | hlt
        · have h1 : a = b := htz.symm.trans ((congrArg (⇑t) he).trans (t.apply_symm_apply b))
          exact @lt_irrefl _ lo'.toPreorder a (h1 ▸ hab)
        · have h1 := ht_m hlt
          rw [htz, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
          exact @lt_asymm _ lo'.toPreorder _ _ hab h1
      have hv_ne : φ⁻¹ (t⁻¹ b).1 ≠ x₀ := fun h ↦ by
        have h1 : t⁻¹ b = z₀ := Subtype.ext (by simpa [hφ0] using congrArg (⇑φ) h)
        rw [h1] at htinv_R
        exact @lt_irrefl _ lo'.toPreorder z₀ htinv_R
      let v : {x : S // x ≠ x₀} := ⟨φ⁻¹ (t⁻¹ b).1, hv_ne⟩
      have hv_L : lo'.lt v z₀ := by
        by_contra hge; rcases (@lt_trichotomy _ lo' v z₀).resolve_left hge with he | hgt
        · exact (t⁻¹ b).2 (by simpa [v, hφz] using congrArg (⇑φ) (congrArg Subtype.val he))
        · have h1 := h_R_to_L v hgt (by simpa [v] using (t⁻¹ b).2)
          have hsub : (⟨φ v.1, by simpa [v] using (t⁻¹ b).2⟩ : {x : S // x ≠ x₀}) =
              t⁻¹ b := Subtype.ext (φ.apply_symm_apply (t⁻¹ b).1)
          exact @lt_asymm _ lo'.toPreorder _ _ htinv_R (hsub ▸ h1)
      have hfz_L : lo'.lt (τf z₀) z₀ := by
        have hval : (τf z₀).1 = φ (s z₀).1 := by
          change φ (Order.extendFixingPoint x₀ s (φ (Order.extendFixingPoint x₀ t (φ z₀.1)))) = _
          rw [hφz, Order.extendFixingPoint_apply_self, hφ0,
            Order.extendFixingPoint_apply_ne x₀ s z₀.2]
        have hsz_R : lo'.lt z₀ (s z₀) := by
          have h1 := hs_m (h_R_to_L a hza ha')
          rw [hsb] at h1
          exact h1
        have hsub : (⟨φ (s z₀).1, hval ▸ (τf z₀).2⟩ : {x : S // x ≠ x₀}) = τf z₀ :=
          Subtype.ext hval.symm
        exact hsub ▸ h_R_to_L (s z₀) hsz_R (hval ▸ (τf z₀).2)
      have hfv_R : lo'.lt z₀ (τf v) := by
        have hval : (τf v).1 = φ (s ⟨φ b.1, hb'⟩).1 := by
          change φ (Order.extendFixingPoint x₀ s (φ (Order.extendFixingPoint x₀ t
            (φ (φ⁻¹ (t⁻¹ b).1))))) = _
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply,
            Order.extendFixingPoint_apply_ne x₀ t (t⁻¹ b).2,
            show (t ⟨(t⁻¹ b).1, (t⁻¹ b).2⟩).1 = b.1 from
              congrArg Subtype.val (t.apply_symm_apply b),
            Order.extendFixingPoint_apply_ne x₀ s hb']
        have hsb_L : lo'.lt (s ⟨φ b.1, hb'⟩) z₀ := by
          have h1 := hs_m hba
          rw [hsb] at h1
          exact h1
        have hsub : (⟨φ (s ⟨φ b.1, hb'⟩).1, hval ▸ (τf v).2⟩ : {x : S // x ≠ x₀}) = τf v :=
          Subtype.ext hval.symm
        exact hsub ▸ h_L_to_R (s ⟨φ b.1, hb'⟩) hsb_L (hval ▸ (τf v).2)
      exact @lt_asymm _ lo'.toPreorder _ _
        (@lt_trans _ lo'.toPreorder _ _ _ hfz_L hfv_R) (hf_m hv_L)
    obtain ⟨hRL, hLR, hmonoR⟩ := h_opp_mono g₁ hg₁G hg₁0 hg₁z
    have hg₁inv0 : g₁⁻¹ x₀ = z₀.1 := (Equiv.symm_apply_eq g₁).mpr hg₁z.symm
    have hg₁invz : g₁⁻¹ z₀.1 = x₀ := (Equiv.symm_apply_eq g₁).mpr hg₁0.symm
    obtain ⟨_, _, hmonoR_inv⟩ := h_opp_mono g₁⁻¹ (G.inv_mem hg₁G) hg₁inv0 hg₁invz
    have hmonoL : ∀ a b : {x : S // x ≠ x₀}, lo'.lt a z₀ → lo'.lt b z₀ → lo'.lt a b →
        ∀ ha' hb', lo'.lt ⟨g₁ a.1, ha'⟩ ⟨g₁ b.1, hb'⟩ := fun a b ha hb hab ha' hb' ↦ by
      by_contra hnot
      have hba : lo'.lt ⟨g₁ b.1, hb'⟩ ⟨g₁ a.1, ha'⟩ :=
        (@lt_trichotomy _ lo' ⟨g₁ b.1, hb'⟩ ⟨g₁ a.1, ha'⟩).resolve_right (fun h ↦ h.elim
          (fun he ↦ @lt_irrefl _ lo'.toPreorder a
            (Subtype.ext (g₁.injective (congrArg Subtype.val he)) ▸ hab))
          hnot)
      have h1 := hmonoR_inv ⟨g₁ b.1, hb'⟩ ⟨g₁ a.1, ha'⟩ (hLR b hb hb') hba
        (by simpa using b.2) (by simpa using a.2)
      have hsub1 : (⟨g₁⁻¹ (g₁ b.1), by simpa using b.2⟩ : {x : S // x ≠ x₀}) = b :=
        Subtype.ext (g₁.symm_apply_apply b.1)
      have hsub2 : (⟨g₁⁻¹ (g₁ a.1), by simpa using a.2⟩ : {x : S // x ≠ x₀}) = a :=
        Subtype.ext (g₁.symm_apply_apply a.1)
      rw [hsub1, hsub2] at h1
      exact @lt_asymm _ lo'.toPreorder _ _ hab h1
    have hg₁_cyc : g₁ ∈ Order.cyclicAutSubgroup K := by
      have hcut := cyclicOrder_of_cut_map x₀ lo' z₀ g₁ false hg₁0
        (cut_map_of_side_swapping_monotone x₀ lo' z₀ g₁ hg₁0 hg₁z hRL hLR hmonoL
          (fun a b ha _ hab ha' hb' ↦ hmonoR a b ha hab ha' hb'))
      simp only [Bool.false_eq_true, ↓reduceIte] at hcut
      rw [Order.mem_cyclicAutSubgroup_iff]
      exact hcut
    have hu_cyc := hstab_cyc _ huG (Order.extendFixingPoint_apply_self x₀ u)
    simpa [g₁] using (Order.cyclicAutSubgroup K).mul_mem
      ((Order.cyclicAutSubgroup K).inv_mem hu_cyc) hg₁_cyc
  exact ⟨K, ⟨lo, hd_lo, Or.inr hM_lo, rfl⟩, hG_le,
    dense_in_aut_of_stab_dense hG.isPretransitive hG_le x₀ hmap hstab_dense hstab_le⟩

end BasepointHelpers

end Equiv.Perm
