module

public import PaperLib.GroupTheory.Perm.HighlyHomogeneous.Ramsey

import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# Low-Transitivity Cases: Non-2-Transitive Linear Orders and Intransitive-`H₃` Betweenness

This module establishes the low-transitivity cases of Cameron's classification of highly homogeneous
infinite permutation groups:

1. **Non-2-Transitive Linear Order** (`Equiv.Perm.denseLinearOrder_of_not_two_pretransitive`):
   if `G` is highly homogeneous and not `2`-transitive, then `G` preserves and is dense in
   `Aut(S, ≤)` for a dense unbounded linear order `≤` on `S`.
2. **2-Transitive Intransitive-`H₃` Betweenness**
   (`Equiv.Perm.denseBetweenness_of_two_pretransitive_fixes_one`): if `G` is `2`-transitive,
   Ramsey-canonical at size `3`, and every `π ∈ H₃` fixes `1 : Fin 3`, then `G` preserves and is
   dense in `Aut(S, B)` for a dense linear betweenness relation `B` on `S`.
3. **Betweenness-Subgroup Density & Orientation-Preserving Transfer**
   (`Equiv.Perm.exists_rev_on_monotone_ramsey`, `Equiv.Perm.dense_betweennessAut_of_le`):
   builds monotone Ramsey sequences whose finite action group contains `revPermFin m`.

## Main declarations

- `Equiv.Perm.linearOrderOfStrictLT`, `Equiv.Perm.linearOrderOfStrictLT_lt_iff`.
- `Equiv.Perm.revPermFin`, `Equiv.Perm.exists_rev_on_monotone_ramsey`,
  `Equiv.Perm.dense_betweennessAut_of_le`.
- `Equiv.Perm.denseLinearOrder_of_not_two_pretransitive`,
  `Equiv.Perm.denseBetweenness_of_two_pretransitive_fixes_one`.
-/

@[expose] public section

open MulAction

namespace Equiv.Perm

section NonTwoTransitiveAndBetweenness

/-- Construct a classical `LinearOrder` from a strict linear order relation `r`. -/
@[instance_reducible]
noncomputable def linearOrderOfStrictLT {S : Type*} (r : S → S → Prop)
    (hirr : ∀ a, ¬ r a a) (hasym : ∀ a b, r a b → ¬ r b a)
    (htrans : ∀ a b c, r a b → r b c → r a c) (htot : ∀ a b, a ≠ b → r a b ∨ r b a) :
    LinearOrder S := by
  classical
  exact
    { le := fun a b ↦ a = b ∨ r a b, lt := r, le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun _ _ _ h1 h2 ↦ by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (htrans _ _ _ h1 h2)
      le_antisymm := fun _ _ h1 h2 ↦ by
        rcases h1 with rfl | h1
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · exact False.elim (hasym _ _ h1 h2)
      le_total := fun a b ↦ by
        by_cases h : a = b
        · exact Or.inl (Or.inl h)
        · rcases htot a b h with hab | hba
          · exact Or.inl (Or.inr hab)
          · exact Or.inr (Or.inr hba)
      lt_iff_le_not_ge := fun a b ↦
        ⟨fun hab ↦ ⟨Or.inr hab, by
            rintro (rfl | hba)
            · exact hirr _ hab
            · exact hasym _ _ hab hba⟩,
          fun ⟨h1, h2⟩ ↦ by
            rcases h1 with rfl | hab
            · exact False.elim (h2 (Or.inl rfl))
            · exact hab⟩
      toDecidableLE := Classical.decRel _, toDecidableLT := Classical.decRel _
      toDecidableEq := Classical.decEq _
      min := fun a b ↦ @ite S (a = b ∨ r a b) (Classical.propDecidable _) a b
      min_def := fun _ _ ↦ rfl
      max := fun a b ↦ @ite S (a = b ∨ r a b) (Classical.propDecidable _) b a
      max_def := fun _ _ ↦ rfl
      compare := fun a b ↦ @ite Ordering (r a b) (Classical.propDecidable _) Ordering.lt
        (@ite Ordering (a = b) (Classical.propDecidable _) Ordering.eq Ordering.gt)
      compare_eq_compareOfLessAndEq := fun a b ↦ by
        change @ite Ordering (r a b) (Classical.propDecidable _) Ordering.lt
          (@ite Ordering (a = b) (Classical.propDecidable _) Ordering.eq Ordering.gt) =
          @ite Ordering (r a b) (Classical.propDecidable _) Ordering.lt
          (@ite Ordering (a = b) (Classical.propDecidable _) Ordering.eq Ordering.gt)
        rfl }

theorem linearOrderOfStrictLT_lt_iff {S : Type*} {r : S → S → Prop}
    {hirr : ∀ a, ¬ r a a} {hasym : ∀ a b, r a b → ¬ r b a}
    {htrans : ∀ a b c, r a b → r b c → r a c} {htot : ∀ a b, a ≠ b → r a b ∨ r b a}
    {a b : S} : @LT.lt S (linearOrderOfStrictLT r hirr hasym htrans htot).toLT a b ↔ r a b :=
  Iff.rfl

private lemma dense_orderAut_of_le {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S) (lo : LinearOrder S)
    (hGH : G ≤ @Order.orderAutSubgroup S lo) :
    IsDenseInSubgroup G (@Order.orderAutSubgroup S lo) := by
  classical
  rw [isDenseInSubgroup_iff_forall_finset hGH]; intro h hh T
  let U := T.map h.toEmbedding; obtain ⟨⟨g, hgG⟩, hg⟩ := hG T U (by simp [U])
  have hf₁ := (@Order.mem_orderAutSubgroup_iff_strictMono S lo g).mp (hGH hgG)
  have hf₂ := (@Order.mem_orderAutSubgroup_iff_strictMono S lo h).mp hh
  refine ⟨g, hgG, ?_⟩
  let Sbad := T.filter (fun x ↦ g x ≠ h x)
  by_contra! hex; obtain ⟨x, hxT, hne⟩ := hex
  have hSne : Sbad.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxT, hne⟩⟩
  let x₀ := @Finset.min' S lo Sbad hSne
  have hx₀_mem : x₀ ∈ Sbad := @Finset.min'_mem S lo Sbad hSne
  have hx₀T : x₀ ∈ T := (Finset.mem_filter.mp hx₀_mem).1
  have hx₀_ne : g x₀ ≠ h x₀ := (Finset.mem_filter.mp hx₀_mem).2
  have hmin : ∀ y ∈ T, lo.lt y x₀ → g y = h y := fun y hyT hyx ↦ by
    by_contra hny
    exact not_lt_of_ge (@Finset.min'_le S lo Sbad y (Finset.mem_filter.mpr ⟨hyT, hny⟩)) hyx
  rcases @lt_trichotomy S lo (g x₀) (h x₀) with hlt | heq | hgt
  · have hmem : g x₀ ∈ U := hg ▸ Finset.mem_map.mpr ⟨x₀, hx₀T, rfl⟩
    obtain ⟨y, hyT, hy_eq⟩ := Finset.mem_map.mp hmem
    rcases @lt_trichotomy S lo y x₀ with hyx | rfl | hxy
    · exact (hf₁ hyx).ne ((hmin y hyT hyx).trans hy_eq)
    · exact hx₀_ne hy_eq.symm
    · exact absurd hlt (not_lt_of_gt (hy_eq ▸ hf₂ hxy))
  · exact hx₀_ne heq
  · have hmem : h x₀ ∈ T.map g.toEmbedding :=
      hg.symm ▸ Finset.mem_map.mpr ⟨x₀, hx₀T, rfl⟩
    obtain ⟨y, hyT, hy_eq⟩ := Finset.mem_map.mp hmem
    have hy_eq' : g y = h x₀ := hy_eq
    rcases @lt_trichotomy S lo y x₀ with hyx | rfl | hxy
    · exact (hf₂ hyx).ne ((hmin y hyT hyx).symm.trans hy_eq')
    · exact hx₀_ne hy_eq'
    · exact absurd hgt (not_lt_of_gt (hy_eq' ▸ hf₁ hxy))

/-- **Non-2-Transitive Case**: a highly homogeneous infinite permutation group that is not
`2`-transitive preserves and is dense in `Aut(S, ≤)` for a dense unbounded linear order `≤`. -/
theorem denseLinearOrder_of_not_two_pretransitive
    {S : Type*} [Infinite S] [TopologicalSpace S] [DiscreteTopology S]
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S)
    (hn2 : ¬ IsMultiplyPretransitive G S 2) :
    ∃ (lo : LinearOrder S),
      @DenselyOrdered S lo.toLT ∧ @NoMinOrder S lo.toLT ∧ @NoMaxOrder S lo.toLT ∧
      G ≤ @Order.orderAutSubgroup S lo ∧ IsDenseInSubgroup G (@Order.orderAutSubgroup S lo) := by
  classical
  let emb := Infinite.natEmbedding S; let x₀ := emb 0; let x₁ := emb 1
  have hx01 : x₀ ≠ x₁ := emb.injective.ne (by decide)
  have no_swap : ∀ g ∈ G, ¬ (g x₀ = x₁ ∧ g x₁ = x₀) := by
    rintro g hg ⟨h0, h1⟩; apply hn2; rw [is_two_pretransitive_iff]; intro a b c d hab hcd
    have get_pair : ∀ u v : S, u ≠ v → ∃ k ∈ G, k x₀ = u ∧ k x₁ = v := fun u v huv ↦ by
      obtain ⟨⟨k, hk⟩, hkeq⟩ := hG {x₀, x₁} {u, v} (by simp [hx01, huv])
      have hmx0 : k x₀ ∈ ({u, v} : Finset S) := hkeq ▸ Finset.mem_map.mpr ⟨x₀, by simp, rfl⟩
      have hmx1 : k x₁ ∈ ({u, v} : Finset S) := hkeq ▸ Finset.mem_map.mpr ⟨x₁, by simp, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmx0 hmx1
      rcases hmx0 with hu | hv <;> rcases hmx1 with hu' | hv'
      · exact absurd (k.injective (hu.trans hu'.symm)) hx01
      · exact ⟨k, hk, hu, hv'⟩
      · exact ⟨k * g, G.mul_mem hk hg, by change k (g x₀) = u; rw [h0, hu'],
          by change k (g x₁) = v; rw [h1, hv]⟩
      · exact absurd (k.injective (hv.trans hv'.symm)) hx01
    obtain ⟨k₁, hk₁, hk₁0, hk₁1⟩ := get_pair a b hab
    obtain ⟨k₂, hk₂, hk₂0, hk₂1⟩ := get_pair c d hcd
    exact ⟨⟨k₂ * k₁⁻¹, G.mul_mem hk₂ (G.inv_mem hk₁)⟩,
      by change (k₂ * k₁⁻¹) a = c; rw [← hk₁0]; simp [hk₂0],
      by change (k₂ * k₁⁻¹) b = d; rw [← hk₁1]; simp [hk₂1]⟩
  let r : S → S → Prop := fun u v ↦ ∃ g ∈ G, g x₀ = u ∧ g x₁ = v
  have hr_inv : ∀ g ∈ G, ∀ u v : S, r u v → r (g u) (g v) := by
    rintro g hg u v ⟨k, hk, rfl, rfl⟩; exact ⟨g * k, G.mul_mem hg hk, rfl, rfl⟩
  have hirr : ∀ u, ¬ r u u := fun u ⟨g, _, h0, h1⟩ ↦ hx01 (g.injective (h0.trans h1.symm))
  have hasym : ∀ u v, r u v → ¬ r v u := by
    rintro u v ⟨g₁, hg₁, h10, h11⟩ ⟨g₂, hg₂, h20, h21⟩
    apply no_swap (g₁⁻¹ * g₂) (G.mul_mem (G.inv_mem hg₁) hg₂)
    refine ⟨?_, ?_⟩
    · change g₁⁻¹ (g₂ x₀) = x₁; rw [h20, ← h11]; exact g₁.symm_apply_apply x₁
    · change g₁⁻¹ (g₂ x₁) = x₀; rw [h21, ← h10]; exact g₁.symm_apply_apply x₀
  have htot : ∀ u v, u ≠ v → r u v ∨ r v u := fun u v huv ↦ by
    obtain ⟨g, hg⟩ := hG {x₀, x₁} {u, v} (by simp [hx01, huv])
    have h0 : g.1 x₀ ∈ ({u, v} : Finset S) := hg ▸ Finset.mem_map.mpr ⟨x₀, by simp, rfl⟩
    have h1 : g.1 x₁ ∈ ({u, v} : Finset S) := hg ▸ Finset.mem_map.mpr ⟨x₁, by simp, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with rfl | rfl <;> rcases h1 with h1' | h1'
    · exact absurd (g.1.injective h1'.symm) hx01
    · exact Or.inl ⟨g.1, g.2, rfl, h1'⟩
    · exact Or.inr ⟨g.1, g.2, rfl, h1'⟩
    · exact absurd (g.1.injective h1'.symm) hx01
  have htri : ∃ u v w : S, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ r u v ∧ r v w ∧ r u w := by
    let t₀ := emb 0; let t₁ := emb 1; let t₂ := emb 2; let t₃ := emb 3
    have h01 : t₀ ≠ t₁ := emb.injective.ne (by decide)
    have h02 : t₀ ≠ t₂ := emb.injective.ne (by decide)
    have h03 : t₀ ≠ t₃ := emb.injective.ne (by decide)
    have h12 : t₁ ≠ t₂ := emb.injective.ne (by decide)
    have h13 : t₁ ≠ t₃ := emb.injective.ne (by decide)
    have h23 : t₂ ≠ t₃ := emb.injective.ne (by decide)
    have op : ∀ {x y : S}, x ≠ y → r t₀ x → r t₀ y → t₀ ≠ x → t₀ ≠ y →
        ∃ u v w : S, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ r u v ∧ r v w ∧ r u w :=
      fun {x y} hxy htx hty h0x h0y ↦ (htot x y hxy).elim
        (fun h ↦ ⟨t₀, x, y, h0x, hxy, h0y, htx, h, hty⟩)
        (fun h ↦ ⟨t₀, y, x, h0y, hxy.symm, h0x, hty, h, htx⟩)
    have ip : ∀ {x y : S}, x ≠ y → r x t₀ → r y t₀ → t₀ ≠ x → t₀ ≠ y →
        ∃ u v w : S, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ r u v ∧ r v w ∧ r u w :=
      fun {x y} hxy hxt hyt h0x h0y ↦ (htot x y hxy).elim
        (fun h ↦ ⟨x, y, t₀, hxy, h0y.symm, h0x.symm, h, hyt, hxt⟩)
        (fun h ↦ ⟨y, x, t₀, hxy.symm, h0x.symm, h0y.symm, h, hxt, hyt⟩)
    rcases htot t₀ t₁ h01 with h1 | h1 <;> rcases htot t₀ t₂ h02 with h2 | h2 <;>
      rcases htot t₀ t₃ h03 with h3 | h3
    · exact op h12 h1 h2 h01 h02
    · exact op h12 h1 h2 h01 h02
    · exact op h13 h1 h3 h01 h03
    · exact ip h23 h2 h3 h02 h03
    · exact op h23 h2 h3 h02 h03
    · exact ip h13 h1 h3 h01 h03
    · exact ip h12 h1 h2 h01 h02
    · exact ip h12 h1 h2 h01 h02
  obtain ⟨p, q, r0, hpq, hqr, hpr, rpq, rqr, rpr⟩ := htri
  have htrans : ∀ a b c : S, r a b → r b c → r a c := fun a b c hab hbc ↦ by
    by_contra hnac
    have hac : a ≠ c := by rintro rfl; exact hasym a b hab hbc
    have hab_ne : a ≠ b := fun h ↦ hirr a (h ▸ hab)
    have hbc_ne : b ≠ c := fun h ↦ hirr b (h ▸ hbc)
    have hca : r c a := (htot a c hac).resolve_left hnac
    have hcard : ({p, q, r0} : Finset S).card = ({a, b, c} : Finset S).card := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr,
        Finset.card_insert_of_notMem (by simp [hab_ne, hac]), Finset.card_pair hbc_ne]
    obtain ⟨g, hg⟩ := hG {p, q, r0} {a, b, c} hcard
    have hbeat : ∀ z ∈ ({a, b, c} : Finset S), ∃ w ∈ ({a, b, c} : Finset S), r w z := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨c, by simp, hca⟩
      · exact ⟨a, by simp, hab⟩
      · exact ⟨b, by simp, hbc⟩
    obtain ⟨w, hw, hrw⟩ := hbeat (g.1 p) (hg ▸ Finset.mem_map.mpr ⟨p, by simp, rfl⟩)
    rw [← hg, Finset.mem_map] at hw; obtain ⟨v, hv, rfl⟩ := hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hvp | hvq | hvr
    · rw [hvp] at hrw; exact hirr _ hrw
    · rw [hvq] at hrw; exact hasym _ _ hrw (hr_inv g.1 g.2 p q rpq)
    · rw [hvr] at hrw; exact hasym _ _ hrw (hr_inv g.1 g.2 p r0 rpr)
  let lo := linearOrderOfStrictLT r hirr hasym htrans htot
  have hG_le : G ≤ @Order.orderAutSubgroup S lo := fun g hg ↦
    (@Order.mem_orderAutSubgroup_iff_strictMono S lo g).mpr fun a b hab ↦ hr_inv g hg a b hab
  have hdense : @DenselyOrdered S lo.toLT := @DenselyOrdered.mk S lo.toLT fun a b hab ↦ by
    have hab_ne : a ≠ b := fun h ↦ hirr a (h ▸ hab)
    obtain ⟨g, hg⟩ := hG {p, r0} {a, b} (by simp [hpr, hab_ne])
    have hmp : g.1 p ∈ ({a, b} : Finset S) := hg ▸ Finset.mem_map.mpr ⟨p, by simp, rfl⟩
    have hmr : g.1 r0 ∈ ({a, b} : Finset S) := hg ▸ Finset.mem_map.mpr ⟨r0, by simp, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmp hmr
    rcases hmp with rfl | rfl <;> rcases hmr with h' | h'
    · exact absurd h'.symm (g.1.injective.ne hpr)
    · exact ⟨g.1 q, hr_inv g.1 g.2 p q rpq, h' ▸ hr_inv g.1 g.2 q r0 rqr⟩
    · exact False.elim (hasym _ _ (h' ▸ hab) (hr_inv g.1 g.2 p r0 rpr))
    · exact absurd h'.symm (g.1.injective.ne hpr)
  have hnoMin : @NoMinOrder S lo.toLT := @NoMinOrder.mk S lo.toLT fun b ↦ by
    obtain ⟨g, hg⟩ := hG.isPretransitive.exists_smul_eq q b
    exact ⟨g.1 p, hg ▸ hr_inv g.1 g.2 p q rpq⟩
  have hnoMax : @NoMaxOrder S lo.toLT := @NoMaxOrder.mk S lo.toLT fun a ↦ by
    obtain ⟨g, hg⟩ := hG.isPretransitive.exists_smul_eq p a
    exact ⟨g.1 q, hg ▸ hr_inv g.1 g.2 p q rpq⟩
  exact ⟨lo, hdense, hnoMin, hnoMax, hG_le, dense_orderAut_of_le hG lo hG_le⟩

private lemma strictMono_perm_fin_eq_one {m : ℕ} (σ : Perm (Fin m)) (hσ : StrictMono σ) :
    σ = 1 := by
  have hle : ∀ τ : Perm (Fin m), StrictMono τ → ∀ t : Fin m, t ≤ τ t := fun τ hτ t ↦ by
    induction ht : t.val using Nat.strong_induction_on generalizing t with
    | _ n ih =>
      by_contra! hlt
      exact not_lt_of_ge (ih (τ t).val (ht ▸ Fin.lt_def.mp hlt) (τ t) rfl) (hτ hlt)
  have hσinv : StrictMono (σ⁻¹ : Perm (Fin m)) := fun a b hab ↦ by
    by_contra! hle'; rcases hle'.eq_or_lt with he | hl
    · exact hab.ne (by simpa using (congrArg σ he).symm)
    · exact not_lt_of_gt (by simpa using hσ hl) hab
  have hle_inv : ∀ t : Fin m, σ t ≤ t := fun t ↦ by
    have := hle σ⁻¹ hσinv (σ t); simpa using this
  ext t; exact congrArg Fin.val (Fin.le_antisymm (hle_inv t) (hle σ hσ t))

/-- The order-reversing involution `i ↦ m - 1 - i` on `Fin m`. -/
def revPermFin (m : ℕ) : Perm (Fin m) where
  toFun i := ⟨m - 1 - i.val, by omega⟩
  invFun i := ⟨m - 1 - i.val, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

@[simp]
theorem revPermFin_apply (m : ℕ) (i : Fin m) : (revPermFin m i).val = m - 1 - i.val := rfl

@[simp]
theorem revPermFin_zero {m : ℕ} (hm : 0 < m) :
    revPermFin m ⟨0, hm⟩ = ⟨m - 1, by omega⟩ := by
  ext; simp

@[simp]
theorem revPermFin_last {m : ℕ} (hm : 0 < m) :
    revPermFin m ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by
  ext; simp

private lemma fin_betweenness_dichotomy_of_monotone {S : Type*} (lo : LinearOrder S) (m : ℕ)
    (y₂ : ℕ ↪ S)
    (hy₂_mono : (∀ i j : ℕ, i < j → lo.lt (y₂ i) (y₂ j)) ∨
      (∀ i j : ℕ, i < j → lo.lt (y₂ j) (y₂ i)))
    (f : Perm S) (hf : f ∈ Order.betweennessAutSubgroup (@Order.linearBetweenness S lo))
    (π : Perm (Fin m)) (hfp : ∀ t : Fin m, f (y₂ t) = y₂ (π t)) :
    π = 1 ∨ π = revPermFin m := by
  have hπ : ∀ i j k : Fin m, @Order.linearBetweenness (Fin m) _ (π i) (π j) (π k) ↔
      @Order.linearBetweenness (Fin m) _ i j k := fun i j k ↦ by
    have h1 := hf (y₂ i) (y₂ j) (y₂ k)
    rw [hfp i, hfp j, hfp k, @Order.linearBetweenness_iff S lo,
      @Order.linearBetweenness_iff S lo] at h1
    rcases hy₂_mono with hm_up | hm_dn
    · have hlt : ∀ p q : Fin m, lo.lt (y₂ p) (y₂ q) ↔ p < q := fun p q ↦
        ⟨fun hpq ↦ by
          rcases lt_trichotomy p q with h | rfl | h
          · exact h
          · exact absurd hpq (@lt_irrefl S lo.toPreorder _)
          · exact absurd hpq (@lt_asymm _ lo.toPreorder _ _ (hm_up q p h)),
          fun hpq ↦ hm_up p q hpq⟩
      simpa [Order.linearBetweenness_iff, hlt] using h1
    · have hlt : ∀ p q : Fin m, lo.lt (y₂ p) (y₂ q) ↔ q < p := fun p q ↦
        ⟨fun hpq ↦ by
          rcases lt_trichotomy p q with h | rfl | h
          · exact absurd hpq (@lt_asymm _ lo.toPreorder _ _ (hm_dn p q h))
          · exact absurd hpq (@lt_irrefl S lo.toPreorder _)
          · exact h,
          fun hpq ↦ hm_dn q p hpq⟩
      simp only [Order.linearBetweenness_iff, hlt] at h1 ⊢; tauto
  rcases (@Order.mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti (Fin m) _ π).mp hπ
    with hm_up | ha_dn
  · exact Or.inl (strictMono_perm_fin_eq_one π hm_up)
  · right; have hcomp : StrictMono (revPermFin m * π) := fun a b hab ↦ by
      have h1 : (π b).val < (π a).val := ha_dn hab
      exact Fin.lt_def.mpr (by simp only [mul_apply, revPermFin_apply]; omega)
    have h_id := strictMono_perm_fin_eq_one (revPermFin m * π) hcomp
    ext i; have h1 := congrArg (fun τ ↦ revPermFin m (τ i)) h_id
    have hsq : revPermFin m (revPermFin m (π i)) = π i := (revPermFin m).left_inv (π i)
    have h2 : revPermFin m ((revPermFin m * π) i) = revPermFin m i := h1
    rw [mul_apply, hsq] at h2
    exact congrArg Fin.val h2

/-- On any `2`-transitive highly homogeneous subgroup preserving linear betweenness of `lo`,
for every `m ≥ 2` there is a monotone Ramsey-canonical sequence whose finite pattern group
contains `revPermFin m` and lies in `{1, revPermFin m}`. -/
theorem exists_rev_on_monotone_ramsey {S : Type*} [Infinite S]
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S) (h2t : IsMultiplyPretransitive G S 2)
    (lo : LinearOrder S)
    (hG_le : G ≤ Order.betweennessAutSubgroup (@Order.linearBetweenness S lo))
    (m : ℕ) (hm2 : 2 ≤ m) :
    ∃ (y₂ : ℕ ↪ S) (H'_m : Subgroup (Perm (Fin m))),
      IsRamseyCanonical G y₂ m H'_m ∧
      ((∀ i j : ℕ, i < j → lo.lt (y₂ i) (y₂ j)) ∨ (∀ i j : ℕ, i < j → lo.lt (y₂ j) (y₂ i))) ∧
      revPermFin m ∈ H'_m ∧
      ∀ (f : Perm S), f ∈ Order.betweennessAutSubgroup (@Order.linearBetweenness S lo) →
        ∀ π : Perm (Fin m), (∀ t : Fin m, f (y₂ t) = y₂ (π t)) →
          π = 1 ∨ π = revPermFin m := by
  classical
  obtain ⟨φ₁, hcan⟩ := exists_ramseySubseq_le hG (Infinite.natEmbedding S) m
  obtain ⟨H'_m, hHm⟩ := hcan m (le_refl m)
  let y₁ := φ₁.toEmbedding.trans (Infinite.natEmbedding S)
  obtain ⟨dir, φ₂, hφ₂, hdir⟩ := Set.exists_strictMono_tuple_color
    (fun u : Fin 2 → ℕ ↦ decide (lo.lt (y₁ (u 0)) (y₁ (u 1))))
  let eφ₂ := OrderEmbedding.ofStrictMono φ₂ hφ₂; let y₂ := eφ₂.toEmbedding.trans y₁
  have hy₂ : IsRamseyCanonical G y₂ m H'_m := hHm.comp eφ₂
  have hy₂_mono : (∀ i j : ℕ, i < j → lo.lt (y₂ i) (y₂ j)) ∨
      (∀ i j : ℕ, i < j → lo.lt (y₂ j) (y₂ i)) := by
    have hsm2 : ∀ i j : ℕ, i < j → StrictMono ![i, j] := fun i j hij a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    cases hdir_v : dir
    · right; intro i j hij
      have h := hdir ![i, j] (hsm2 i j hij)
      simp only [hdir_v, decide_eq_false_iff_not, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      rcases @lt_trichotomy S lo (y₂ i) (y₂ j) with hlt | heq | hgt
      · exact absurd hlt h
      · exact absurd (y₂.injective heq) hij.ne
      · exact hgt
    · left; intro i j hij
      have h := hdir ![i, j] (hsm2 i j hij)
      simp only [hdir_v, decide_eq_true_eq, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      exact h
  have h_in_B_fin := fin_betweenness_dichotomy_of_monotone lo m y₂ hy₂_mono
  have hH'_nontriv : H'_m ≠ ⊥ := fun hbot ↦ by
    let A : Finset (Fin m) := {⟨m - 1, by omega⟩}
    have h0A : (⟨0, by omega⟩ : Fin m) ∉ A := by
      simp only [A, Finset.mem_singleton, Fin.ext_iff]; omega
    have hA : ∀ π ∈ H'_m, ∀ i ∈ A, π i ∈ A := fun π hπ i hi ↦ by
      rw [hbot] at hπ; rw [Subgroup.mem_bot.mp hπ]; simpa using hi
    exact (weightZero_embed_dichotomy hG hm2 hy₂
      ⟨⟨m - 1, by omega⟩, Finset.mem_singleton_self _⟩ h0A hA).1 (by simp) h2t
  have hrev_mem : revPermFin m ∈ H'_m := by
    let am : Fin m ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
    rw [Subgroup.ne_bot_iff_exists_ne_one] at hH'_nontriv
    obtain ⟨⟨π, hπH⟩, hπ1⟩ := hH'_nontriv
    have hπ_c : π ∈ cosetPerm G y₂ am am := by rw [hy₂ am am]; exact hπH
    obtain ⟨g, hg, hgp⟩ := hπ_c
    rcases h_in_B_fin g (hG_le hg) π hgp with rfl | rfl
    · exact False.elim (hπ1 rfl)
    · exact hπH
  exact ⟨y₂, H'_m, hy₂, hy₂_mono, hrev_mem, h_in_B_fin⟩

/-- If `G` is highly homogeneous, `2`-transitive, and preserves the betweenness of a linear order
`lo`, then `G` is dense in `Aut(S, B_lo)`. -/
theorem dense_betweennessAut_of_le {S : Type*} [Infinite S] [TopologicalSpace S]
    [DiscreteTopology S] {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S)
    (h2t : IsMultiplyPretransitive G S 2) (lo : LinearOrder S)
    (hG_le : G ≤ Order.betweennessAutSubgroup (@Order.linearBetweenness S lo)) :
    IsDenseInSubgroup G (Order.betweennessAutSubgroup (@Order.linearBetweenness S lo)) := by
  classical
  rw [isDenseInSubgroup_iff_forall_finset hG_le]; intro h hh T
  let emb := Infinite.natEmbedding S
  let T' := insert (emb 0) (insert (emb 1) T); let m := T'.card
  have hm2 : 2 ≤ m := by
    have h01 : emb 0 ≠ emb 1 := emb.injective.ne (by decide)
    have hsub2 : ({emb 0, emb 1} : Finset S) ⊆ T' := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [T']
    simpa [h01] using Finset.card_le_card hsub2
  obtain ⟨y₂, H'_m, hy₂, _, hrev_mem, h_in_B_fin⟩ :=
    exists_rev_on_monotone_ramsey hG h2t lo hG_le m hm2
  let am : Fin m ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  let Ym : Finset S := (Finset.univ.map am.toEmbedding).map y₂
  obtain ⟨g₀, hg₀⟩ := hG T' Ym (by simp [Ym, m])
  obtain ⟨g₁, hg₁⟩ := hG (T'.map h.toEmbedding) Ym (by simp [Ym, m])
  have hφ_bij : Ym.map ((g₁.1 * h * g₀.1⁻¹).toEmbedding) = Ym := by
    ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, mul_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← hg₀, Finset.mem_map] at ha; obtain ⟨t, ht, hta⟩ := ha
      have hta' : g₀.1⁻¹ a = t := by
        rw [← (hta : g₀.1 t = a)]; exact g₀.1.symm_apply_apply t
      rw [hta', ← hg₁]; exact Finset.mem_map.mpr ⟨h t, Finset.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩
    · intro hz
      rw [← hg₁, Finset.mem_map] at hz; obtain ⟨s, hs, hsz⟩ := hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
      refine ⟨g₀.1 t, hg₀ ▸ Finset.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      have hg0inv : g₀.1⁻¹ (g₀.1 t) = t := g₀.1.symm_apply_apply t
      rw [hg0inv]; exact hsz
  have hφ_bij' : (Finset.univ.map (am.toEmbedding.trans y₂)).map
      (toPerm (⟨g₁.1 * h * g₀.1⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup (Perm S)))).toEmbedding =
      Finset.univ.map (am.toEmbedding.trans y₂) := by
    have hYm : (Finset.univ.map (am.toEmbedding.trans y₂)) = Ym := by simp [Ym, Finset.map_map]
    rw [hYm]; exact hφ_bij
  obtain ⟨π, hπ⟩ := extract_finPerm_of_map_eq (am.toEmbedding.trans y₂) (am.toEmbedding.trans y₂)
    (⟨g₁.1 * h * g₀.1⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup (Perm S))) hφ_bij'
  have hπ' : ∀ t : Fin m, (g₁.1 * h * g₀.1⁻¹) (y₂ (am t)) = y₂ (am (π t)) := fun t ↦ hπ t
  have hπ_mem : π ∈ H'_m := by
    have hmem := (Order.betweennessAutSubgroup (@Order.linearBetweenness S lo)).mul_mem
      ((Order.betweennessAutSubgroup (@Order.linearBetweenness S lo)).mul_mem (hG_le g₁.2) hh)
      ((Order.betweennessAutSubgroup (@Order.linearBetweenness S lo)).inv_mem (hG_le g₀.2))
    rcases h_in_B_fin (g₁.1 * h * g₀.1⁻¹) hmem π hπ' with rfl | rfl
    · exact H'_m.one_mem
    · exact hrev_mem
  have hπ_c : π ∈ cosetPerm G y₂ am am := by rw [hy₂ am am]; exact hπ_mem
  obtain ⟨k, hkG, hkp⟩ := hπ_c
  refine ⟨g₁.1⁻¹ * k * g₀.1, G.mul_mem (G.mul_mem (G.inv_mem g₁.2) hkG) g₀.2, fun t ht ↦ ?_⟩
  have hgt : g₀.1 t ∈ Ym := hg₀ ▸ Finset.mem_map.mpr
    ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht), rfl⟩
  obtain ⟨n, hn, hi⟩ := Finset.mem_map.mp hgt; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
  have hi' : y₂ (am i) = g₀.1 t := hi
  have h1 : (g₁.1 * h * g₀.1⁻¹) (y₂ (am i)) = y₂ (am (π i)) := hπ' i
  have h2 : k (g₀.1 t) = g₁.1 (h t) := by
    rw [← hi', hkp i, ← h1]; simp [mul_apply, hi']
  change g₁.1⁻¹ (k (g₀.1 t)) = h t
  rw [h2]; exact g₁.1.symm_apply_apply (h t)

/-- **2-Transitive Intransitive-`H_3` Case**: if `G` is highly homogeneous, `2`-transitive, and
Ramsey-canonical at size `3` with every `π ∈ H₃` fixing `1 : Fin 3`, then `G` preserves and is
dense in `Aut(S, B)` for a dense linear betweenness relation `B` on `S`. -/
theorem denseBetweenness_of_two_pretransitive_fixes_one
    {S : Type*} [Infinite S] [TopologicalSpace S] [DiscreteTopology S]
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S) (h2t : IsMultiplyPretransitive G S 2)
    {y : ℕ ↪ S} {H₃ : Subgroup (Perm (Fin 3))} (hy₃ : IsRamseyCanonical G y 3 H₃)
    (hfix : ∀ π ∈ H₃, π 1 = 1) :
    ∃ B : S → S → S → Prop,
      Order.IsDenseLinearBetweenness B ∧ G ≤ Order.betweennessAutSubgroup B ∧
        IsDenseInSubgroup G (Order.betweennessAutSubgroup B) := by
  classical
  let a₃ : Fin 3 ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
  let Y₃ : Finset S := (Finset.univ.map a₃.toEmbedding).map y
  let B' : S → S → S → Prop := fun u v w ↦
    u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ ∃ g : G, Y₃.map (toPerm g).toEmbedding = {u, v, w} ∧ g.1 (y 1) = v
  have hB_inv : ∀ g : G, ∀ u v w : S, B' (g.1 u) (g.1 v) (g.1 w) ↔ B' u v w := by
    have hfwd : ∀ g : G, ∀ u v w : S, B' u v w → B' (g.1 u) (g.1 v) (g.1 w) := by
      rintro g u v w ⟨huv, hvw, huw, k, hk, hky⟩
      refine ⟨g.1.injective.ne huv, g.1.injective.ne hvw, g.1.injective.ne huw, g * k, ?_,
        by simp [hky]⟩
      have hcomp : Y₃.map (toPerm (g * k)).toEmbedding =
          (Y₃.map (toPerm k).toEmbedding).map (toPerm g).toEmbedding := by
        rw [Finset.map_map]; congr 1
      rw [hcomp, hk]; ext z
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding,
        toPerm_apply]
      constructor
      · rintro ⟨a, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨u, Or.inl rfl, rfl⟩
        · exact ⟨v, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨w, Or.inr (Or.inr rfl), rfl⟩
    intro g u v w; exact ⟨fun h ↦ by simpa using hfwd g⁻¹ (g.1 u) (g.1 v) (g.1 w) h, hfwd g u v w⟩
  have hB_unique : ∀ {u₁ v₁ w₁ u₂ v₂ w₂ : S}, B' u₁ v₁ w₁ → B' u₂ v₂ w₂ →
      ({u₁, v₁, w₁} : Finset S) = {u₂, v₂, w₂} → v₁ = v₂ := by
    rintro u₁ v₁ w₁ u₂ v₂ w₂ ⟨_, _, _, g₁, hg₁, hy₁⟩ ⟨_, _, _, g₂, hg₂, hy₂⟩ heq
    have hstab : Y₃.map (toPerm (g₂⁻¹ * g₁)).toEmbedding = Y₃ := by
      ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have h1 : g₁.1 a ∈ ({u₂, v₂, w₂} : Finset S) :=
          heq ▸ hg₁ ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp (hg₂.symm ▸ h1)
        have hbeq' : g₂.1 b = g₁.1 a := hbeq
        have hzw : (g₂⁻¹ * g₁).1 a = b := by
          change g₂.1⁻¹ (g₁.1 a) = b; rw [← hbeq']; exact g₂.1.symm_apply_apply b
        change (g₂⁻¹ * g₁).1 a ∈ Y₃; rw [hzw]; exact hb
      · intro hz
        have h2 : g₂.1 z ∈ ({u₁, v₁, w₁} : Finset S) :=
          heq.symm ▸ hg₂ ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩
        obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp (hg₁.symm ▸ h2)
        have haeq' : g₁.1 a = g₂.1 z := haeq
        exact ⟨a, ha, by change g₂.1⁻¹ (g₁.1 a) = z; rw [haeq']; exact g₂.1.symm_apply_apply z⟩
    obtain ⟨π, hπ⟩ := extract_finPerm_of_map_eq (a₃.toEmbedding.trans y) (a₃.toEmbedding.trans y)
      (g₂⁻¹ * g₁) (by simpa [Y₃, Finset.map_map] using hstab)
    have hπH : π ∈ H₃ := by
      have : π ∈ cosetPerm G y a₃ a₃ := ⟨(g₂⁻¹ * g₁).1, (g₂⁻¹ * g₁).2, hπ⟩
      rwa [hy₃ a₃ a₃] at this
    have h1 := hπ 1; rw [hfix π hπH] at h1
    have h1' : g₂.1⁻¹ (g₁.1 (y 1)) = y 1 := h1
    have h2 := congrArg g₂.1 h1'
    have h3 : g₂.1 (g₂.1⁻¹ (g₁.1 (y 1))) = g₁.1 (y 1) := g₂.1.apply_symm_apply _
    rw [h3, hy₁, hy₂] at h2; exact h2
  have hB_range : ∀ i j k : ℕ, B' (y i) (y j) (y k) ↔ (i < j ∧ j < k) ∨ (k < j ∧ j < i) := by
    have hB_mono : ∀ {i j k : ℕ}, i < j → j < k → B' (y i) (y j) (y k) := fun {i j k} hij hjk ↦ by
      let b : Fin 3 ↪o ℕ := OrderEmbedding.ofStrictMono ![i, j, k]
        (fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp_all; omega)
      have h1_c : (1 : Perm (Fin 3)) ∈ cosetPerm G y a₃ b := by rw [hy₃ a₃ b]; exact H₃.one_mem
      obtain ⟨g, hg, hgp⟩ := h1_c
      have hg0 : g (y 0) = y i := hgp 0
      have hg1 : g (y 1) = y j := hgp 1
      have hg2 : g (y 2) = y k := hgp 2
      refine ⟨y.injective.ne hij.ne, y.injective.ne hjk.ne, y.injective.ne (hij.trans hjk).ne,
        ⟨g, hg⟩, ?_, hg1⟩
      ext z; simp only [Y₃, Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
        toPerm_apply, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨w, ⟨n, ⟨t, rfl⟩, rfl⟩, rfl⟩
        fin_cases t
        · exact Or.inl hg0
        · exact Or.inr (Or.inl hg1)
        · exact Or.inr (Or.inr hg2)
      · rintro (rfl | rfl | rfl)
        · exact ⟨y 0, ⟨0, ⟨0, rfl⟩, rfl⟩, hg0⟩
        · exact ⟨y 1, ⟨1, ⟨1, rfl⟩, rfl⟩, hg1⟩
        · exact ⟨y 2, ⟨2, ⟨2, rfl⟩, rfl⟩, hg2⟩
    intro i j k; constructor
    · rintro ⟨hij, hjk, hik, g, hg, hgy⟩
      have hij' : i ≠ j := fun h ↦ hij (by rw [h])
      have hjk' : j ≠ k := fun h ↦ hjk (by rw [h])
      have hik' : i ≠ k := fun h ↦ hik (by rw [h])
      have h_b : B' (y i) (y j) (y k) := ⟨hij, hjk, hik, g, hg, hgy⟩
      rcases lt_or_gt_of_ne hij' with h1 | h1 <;> rcases lt_or_gt_of_ne hjk' with h2 | h2 <;>
        rcases lt_or_gt_of_ne hik' with h3 | h3
      · exact Or.inl ⟨h1, h2⟩
      · exact False.elim (lt_asymm (h1.trans h2) h3)
      · exact False.elim (hjk (hB_unique h_b (hB_mono h3 h2) (by ext; simp; tauto)))
      · exact False.elim (hij (hB_unique h_b (hB_mono h3 h1) (by ext; simp; tauto)).symm)
      · exact False.elim (hij (hB_unique h_b (hB_mono h1 h3) (by ext; simp; tauto)).symm)
      · exact False.elim (hjk (hB_unique h_b (hB_mono h2 h3) (by ext; simp; tauto)))
      · exact False.elim (lt_asymm (h2.trans h1) h3)
      · exact Or.inr ⟨h2, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hB_mono h1 h2
      · obtain ⟨hjk, hij, hik, g, hg, hgy⟩ := hB_mono h1 h2
        exact ⟨hij.symm, hjk.symm, hik.symm, g, by rw [hg]; ext; simp; tauto, hgy⟩
  let x₀ := y 0; let x₁ := y 1; have hx01 : x₀ ≠ x₁ := y.injective.ne (by decide)
  let isNeg : S → Prop := fun u ↦ B' u x₀ x₁
  let isPos : S → Prop := fun u ↦ u = x₁ ∨ B' x₀ u x₁ ∨ B' x₀ x₁ u
  let ltRel : S → S → Prop := fun u v ↦
    (isNeg u ∧ (v = x₀ ∨ isPos v)) ∨ (u = x₀ ∧ isPos v) ∨
      (isPos u ∧ isPos v ∧ B' x₀ u v) ∨ (isNeg u ∧ isNeg v ∧ B' u v x₀)
  have ltRel_on_finset : ∀ T : Finset S, x₀ ∈ T → x₁ ∈ T →
      ∃ f : S → ℤ, Set.InjOn f T ∧ (∀ u ∈ T, ∀ v ∈ T, ltRel u v ↔ f u < f v) ∧
        (∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T,
          B' u v w ↔ (f u < f v ∧ f v < f w) ∨ (f w < f v ∧ f v < f u)) := fun T hx₀T hx₁T ↦ by
    let aT : Fin T.card ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono
    obtain ⟨g, hg⟩ := hG T ((Finset.univ.map aT.toEmbedding).map y) (by simp)
    have hex : ∀ x ∈ T, ∃ n : ℕ, g.1 x = y n := fun x hx ↦ by
      obtain ⟨n, _, hgn⟩ := Finset.mem_map.mp (hg ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      exact ⟨n, hgn.symm⟩
    let f₀ : S → ℤ := fun x ↦ if hx : x ∈ T then ((hex x hx).choose : ℤ) else 0
    have hinj : Set.InjOn f₀ T := fun x hx z hz heq ↦ by
      have hx' : x ∈ T := hx; have hz' : z ∈ T := hz
      have hnat : (hex x hx').choose = (hex z hz').choose := by
        simpa [f₀, hx', hz'] using heq
      exact g.1.injective (((hex x hx').choose_spec.trans (congrArg y hnat)).trans
        (hex z hz').choose_spec.symm)
    have hB₀ : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, B' u v w ↔
        (f₀ u < f₀ v ∧ f₀ v < f₀ w) ∨ (f₀ w < f₀ v ∧ f₀ v < f₀ u) := fun u hu v hv w hw ↦ by
      rw [← hB_inv g u v w, (hex u hu).choose_spec, (hex v hv).choose_spec,
        (hex w hw).choose_spec, hB_range]; simp only [f₀, hu, hv, hw, ↓reduceDIte, Nat.cast_lt]
    have h01_ne : f₀ x₀ ≠ f₀ x₁ := fun h ↦ hx01 (hinj hx₀T hx₁T h)
    let f : S → ℤ := if f₀ x₀ < f₀ x₁ then f₀ else fun s ↦ -f₀ s
    have hBf : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T,
        B' u v w ↔ (f u < f v ∧ f v < f w) ∨ (f w < f v ∧ f v < f u) := fun u hu v hv w hw ↦ by
      dsimp [f]; split_ifs
      · exact hB₀ u hu v hv w hw
      · rw [hB₀ u hu v hv w hw]; simp only [neg_lt_neg_iff]; tauto
    have h01 : f x₀ < f x₁ := by
      dsimp [f]; split_ifs with hlt
      · exact hlt
      · change -f₀ x₀ < -f₀ x₁; omega
    have hinj' : Set.InjOn f T := fun u hu v hv h ↦ by
      refine hinj hu hv ?_
      dsimp [f] at h; split_ifs at h with hlt
      · exact h
      · change -f₀ u = -f₀ v at h; omega
    refine ⟨f, hinj', fun u hu v hv ↦ ?_, hBf⟩
    have hN : ∀ s ∈ T, isNeg s ↔ f s < f x₀ := fun s hs ↦ by
      simp only [isNeg, hBf s hs x₀ hx₀T x₁ hx₁T]; omega
    have hP : ∀ s ∈ T, isPos s ↔ f x₀ < f s := fun s hs ↦ by
      simp only [isPos, hBf x₀ hx₀T s hs x₁ hx₁T, hBf x₀ hx₀T x₁ hx₁T s hs]
      refine ⟨by rintro (rfl | h | h) <;> omega, fun hfs ↦ ?_⟩
      rcases lt_trichotomy (f s) (f x₁) with hlt | heq | hgt
      · exact Or.inr (Or.inl (Or.inl ⟨hfs, hlt⟩))
      · exact Or.inl (hinj' hs hx₁T heq)
      · exact Or.inr (Or.inr (Or.inl ⟨h01, hgt⟩))
    simp only [ltRel, hN u hu, hN v hv, hP u hu, hP v hv,
      hBf x₀ hx₀T u hu v hv, hBf u hu v hv x₀ hx₀T]
    constructor
    · rintro (⟨h1, h2 | h2⟩ | ⟨rfl, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact h1.trans_eq (congrArg f h2.symm)
      · exact h1.trans h2
      · exact h2
      · rcases h3 with ⟨_, h4⟩ | ⟨h4, _⟩ <;> omega
      · rcases h3 with ⟨h4, _⟩ | ⟨_, h4⟩ <;> omega
    · intro huv
      rcases lt_trichotomy (f u) (f x₀) with hu0 | hu0 | hu0 <;>
        rcases lt_trichotomy (f v) (f x₀) with hv0 | hv0 | hv0
      · exact Or.inr (Or.inr (Or.inr ⟨hu0, hv0, Or.inl ⟨huv, hv0⟩⟩))
      · exact Or.inl ⟨hu0, Or.inl (hinj' hv hx₀T hv0)⟩
      · exact Or.inl ⟨hu0, Or.inr hv0⟩
      · omega
      · omega
      · exact Or.inr (Or.inl ⟨hinj' hu hx₀T hu0, hv0⟩)
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inl ⟨hu0, hv0, Or.inl ⟨hu0, huv⟩⟩))
  have hirr : ∀ u, ¬ ltRel u u := fun u hu ↦ by
    obtain ⟨f, _, hlt, _⟩ := ltRel_on_finset {x₀, x₁, u} (by simp) (by simp)
    exact lt_irrefl (f u) ((hlt u (by simp) u (by simp)).mp hu)
  have hasym : ∀ u v, ltRel u v → ¬ ltRel v u := fun u v huv hvu ↦ by
    obtain ⟨f, _, hlt, _⟩ := ltRel_on_finset {x₀, x₁, u, v} (by simp) (by simp)
    exact lt_asymm ((hlt u (by simp) v (by simp)).mp huv) ((hlt v (by simp) u (by simp)).mp hvu)
  have htot : ∀ u v, u ≠ v → ltRel u v ∨ ltRel v u := fun u v huv ↦ by
    obtain ⟨f, hinj, hlt, _⟩ := ltRel_on_finset {x₀, x₁, u, v} (by simp) (by simp)
    rcases lt_or_gt_of_ne (fun h ↦ huv (hinj (by simp) (by simp) h)) with h | h
    · exact Or.inl ((hlt u (by simp) v (by simp)).mpr h)
    · exact Or.inr ((hlt v (by simp) u (by simp)).mpr h)
  have htrans : ∀ u v w, ltRel u v → ltRel v w → ltRel u w := fun u v w huv hvw ↦ by
    obtain ⟨f, _, hlt, _⟩ := ltRel_on_finset {x₀, x₁, u, v, w} (by simp) (by simp)
    exact (hlt u (by simp) w (by simp)).mpr
      (((hlt u (by simp) v (by simp)).mp huv).trans ((hlt v (by simp) w (by simp)).mp hvw))
  let lo := linearOrderOfStrictLT ltRel hirr hasym htrans htot
  have hB_eq : B' = @Order.linearBetweenness S lo := by
    ext u v w; obtain ⟨f, _, hlt, hBf⟩ := ltRel_on_finset {x₀, x₁, u, v, w} (by simp) (by simp)
    rw [hBf u (by simp) v (by simp) w (by simp), @Order.linearBetweenness_iff S lo]
    change (f u < f v ∧ f v < f w) ∨ (f w < f v ∧ f v < f u) ↔
      (ltRel u v ∧ ltRel v w) ∨ (ltRel w v ∧ ltRel v u)
    rw [hlt u (by simp) v (by simp), hlt v (by simp) w (by simp),
      hlt w (by simp) v (by simp), hlt v (by simp) u (by simp)]
  have hG_le : G ≤ Order.betweennessAutSubgroup B' := fun g hg u v w ↦ hB_inv ⟨g, hg⟩ u v w
  have hB012 : B' (y 0) (y 1) (y 2) := (hB_range 0 1 2).mpr (Or.inl ⟨by decide, by decide⟩)
  have hdense : @DenselyOrdered S lo.toLT := @DenselyOrdered.mk S lo.toLT fun a b hab ↦ by
    have h02_ne : y 0 ≠ y 2 := y.injective.ne (by decide)
    have hab_ne : a ≠ b := fun h ↦ hirr a (h ▸ hab)
    obtain ⟨g, hg⟩ := hG {y 0, y 2} {a, b} (by simp [h02_ne, hab_ne])
    have hg0 : g.1 (y 0) ∈ ({a, b} : Finset S) := hg ▸ Finset.mem_map.mpr ⟨y 0, by simp, rfl⟩
    have hg2 : g.1 (y 2) ∈ ({a, b} : Finset S) := hg ▸ Finset.mem_map.mpr ⟨y 2, by simp, rfl⟩
    have hB_img := (hB_inv g (y 0) (y 1) (y 2)).mpr hB012
    rw [hB_eq, @Order.linearBetweenness_iff S lo] at hB_img
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg0 hg2
    rcases hg0 with h0 | h0 <;> rcases hg2 with h2 | h2
    · exact absurd (h0.trans h2.symm) (g.1.injective.ne h02_ne)
    · rw [h0, h2] at hB_img
      rcases hB_img with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact ⟨g.1 (y 1), h1, h2'⟩
      · exact absurd (htrans _ _ _ h1 h2') (hasym _ _ hab)
    · rw [h0, h2] at hB_img
      rcases hB_img with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact absurd (htrans _ _ _ h1 h2') (hasym _ _ hab)
      · exact ⟨g.1 (y 1), h1, h2'⟩
    · exact absurd (h0.trans h2.symm) (g.1.injective.ne h02_ne)
  have hnoMinMax : @NoMinOrder S lo.toLT ∧ @NoMaxOrder S lo.toLT := by
    have hstep : ∀ a : S, (∃ z, lo.lt z a) ∧ (∃ w, lo.lt a w) := fun a ↦ by
      obtain ⟨g, hg⟩ := hG.isPretransitive.exists_smul_eq (y 1) a
      have hB_img : B' (g.1 (y 0)) a (g.1 (y 2)) := hg ▸ (hB_inv g (y 0) (y 1) (y 2)).mpr hB012
      rw [hB_eq, @Order.linearBetweenness_iff S lo] at hB_img
      rcases hB_img with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨g.1 (y 0), h1⟩, ⟨g.1 (y 2), h2⟩⟩
      · exact ⟨⟨g.1 (y 2), h1⟩, ⟨g.1 (y 0), h2⟩⟩
    exact ⟨@NoMinOrder.mk S lo.toLT fun a ↦ (hstep a).1,
      @NoMaxOrder.mk S lo.toLT fun a ↦ (hstep a).2⟩
  refine ⟨B', ⟨lo, hdense, hnoMinMax.1, hnoMinMax.2, hB_eq⟩, hG_le, ?_⟩
  rw [hB_eq]
  exact dense_betweennessAut_of_le hG h2t lo (hB_eq ▸ hG_le)

end NonTwoTransitiveAndBetweenness

end Equiv.Perm
