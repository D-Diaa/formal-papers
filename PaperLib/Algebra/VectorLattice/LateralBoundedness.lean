module

public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive

/-!
# Lateral Boundedness of Order-Continuous and Orthogonally Additive Operators

Two structural theorems on lateral-to-order boundedness (`PopovMap`) for orthogonally additive
operators:

1. **Order-continuous orthogonally additive operators are Popov**: every order-continuous
   orthogonally additive operator from an Archimedean lattice-ordered abelian group `E` into a
   lattice-ordered abelian group `F` is laterally-to-order bounded (`O_o(E, F) ⊆ P(E, F)`).
2. **Fotiy–Kadets–Popov characterization**: for real vector lattices `E` and `F` with `F`
   Archimedean, every orthogonally additive operator `E → F` is laterally-to-order bounded (i.e.
   `PopovMap.toOrthogonallyAdditiveMap` is surjective) if and only if either `F` is subsingleton or
   every element of `E` has finitely many fragments.

## Main declarations

- `VectorLattice.IsOrthogonallyAdditive.isLaterallyOrderBounded_of_isOrderContinuous`
- `VectorLattice.OrthogonallyAdditiveMap.toPopovMapOfIsOrderContinuous`
- `VectorLattice.exists_pairwise_disjoint_fragments_of_infinite`
- `VectorLattice.linearIndependent_of_pairwise_disjoint`
- `VectorLattice.forall_isLaterallyOrderBounded_iff`
- `VectorLattice.PopovMap.surjective_toOrthogonallyAdditiveMap_iff`
- Non-vacuity & separation witnesses:
  `VectorLattice.surjective_toOrthogonallyAdditiveMap_real_prod`,
  `VectorLattice.not_surjective_toOrthogonallyAdditiveMap_nat_fun`
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

/-! ### Section 1: Order-Continuous Orthogonally Additive Operators Are Popov -/

section OrderContinuousPopov

private lemma isFragment_decomp_nonneg {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {a b y : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : Disjoint a b)
    (hy : IsFragment y (a + b)) :
    IsFragment (y ⊓ a) a ∧ IsFragment (y ⊓ b) b ∧ y = (y ⊓ a) + (y ⊓ b) := by
  obtain ⟨hy0, hy_le, hy_inf⟩ :=
    (isFragment_iff_inf_sub_eq_zero_of_nonneg (add_nonneg ha hb)).mp hy
  have hy_sum : y = (y ⊓ a) + (y ⊓ b) := le_antisymm
    (((inf_eq_right.mpr hy_le).symm.trans_le (inf_add_le_add_inf ha hb hy0)).trans_eq
      (by rw [inf_comm a y, inf_comm b y]))
    (by
      have hya : |y ⊓ a| ≤ |a| := by rw [abs_of_nonneg (le_inf hy0 ha), abs_of_nonneg ha]; simp
      have hyb : |y ⊓ b| ≤ |b| := by rw [abs_of_nonneg (le_inf hy0 hb), abs_of_nonneg hb]; simp
      rw [VectorLattice.add_eq_sup_of_disjoint_of_nonneg (le_inf hy0 ha) (le_inf hy0 hb)
        (disjoint_of_abs_le_left hya (disjoint_of_abs_le_right hyb hab))]
      exact sup_le inf_le_left inf_le_left)
  have hsub : (a + b) - y = (a - y ⊓ a) + (b - y ⊓ b) := by
    conv_lhs => rw [hy_sum]
    abel
  have h1 : (y ⊓ a) ⊓ (a - y ⊓ a) = 0 := le_antisymm
    ((inf_le_inf inf_le_left ((le_add_of_nonneg_right (sub_nonneg.mpr inf_le_right)).trans_eq
      hsub.symm)).trans_eq hy_inf) (le_inf (le_inf hy0 ha) (sub_nonneg.mpr inf_le_right))
  have h2 : (y ⊓ b) ⊓ (b - y ⊓ b) = 0 := le_antisymm
    ((inf_le_inf inf_le_left ((le_add_of_nonneg_left (sub_nonneg.mpr inf_le_right)).trans_eq
      hsub.symm)).trans_eq hy_inf) (le_inf (le_inf hy0 hb) (sub_nonneg.mpr inf_le_right))
  exact ⟨(isFragment_iff_inf_sub_eq_zero_of_nonneg ha).mpr ⟨le_inf hy0 ha, inf_le_right, h1⟩,
    (isFragment_iff_inf_sub_eq_zero_of_nonneg hb).mpr ⟨le_inf hy0 hb, inf_le_right, h2⟩,
    hy_sum⟩

private structure ProperFragIdeal {E : Type*} [AddCommGroup E] [Lattice E]
    (x : E) (M : Set E) : Prop where
  subset_frag : ∀ ⦃w : E⦄, w ∈ M → IsFragment w x
  zero_mem : 0 ∈ M
  not_self_mem : x ∉ M
  down_closed : ∀ ⦃w w' : E⦄, IsFragment w' w → w ∈ M → w' ∈ M
  sup_closed : ∀ ⦃w₁ w₂ : E⦄, w₁ ∈ M → w₂ ∈ M → w₁ ⊔ w₂ ∈ M

private structure UltrafilterFragIndex {E F : Type*} (M : Set E) (T : E → F)
    [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F] (x : E) where
  (u : E) (compl_mem : x - u ∈ M) (b : F) (hb : 0 ≤ b)
  (w : E) (w_mem : w ∈ M) (w_frag : IsFragment w u) (not_le : ¬ |T w| ≤ b)

section ArchimedeanDomain
variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [IsArchimedeanLatticeGroup E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]

private lemma isOrderBoundedSet_frag_of_nonneg {T : E → F} (hT : IsOrthogonallyAdditive T)
    (hoc : IsOrderContinuous T) {x : E} (hx : 0 ≤ x) :
    IsOrderBoundedSet (T '' {y : E | IsFragment y x}) := by
  let _ : DistribLattice E := AddGroup.toDistribLattice E
  by_contra hunb
  let I₀ : Set E := {w : E | IsFragment w x ∧ IsOrderBoundedSet (T '' {y : E | IsFragment y w})}
  have hI₀_proper : ProperFragIdeal x I₀ := by
    refine ⟨fun _ hw ↦ hw.1, ⟨isFragment_zero x, isOrderBoundedSet_iff.mpr ⟨0, 0, ?_⟩⟩,
      fun hxI₀ ↦ hunb hxI₀.2, fun w w' hww' hw ↦
        ⟨hww'.trans hw.1, hw.2.subset (Set.image_mono fun y hy ↦ hy.trans hww')⟩,
      fun {w₁ w₂} hw₁ hw₂ ↦ ⟨hw₁.1.sup_mem hx hw₂.1, ?_⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [(isFragment_zero y).antisymm hy, hT.map_zero]; exact ⟨le_rfl, le_rfl⟩
    · have hw₁_nn : 0 ≤ w₁ := (hw₁.1.nonneg_of_nonneg hx).1
      have hw₂_nn : 0 ≤ w₂ := (hw₂.1.nonneg_of_nonneg hx).1
      have hinf : IsFragment (w₁ ⊓ w₂) w₂ :=
        (IsFragment.le_iff_isFragment_of_nonneg hx (hw₁.1.inf_mem hx hw₂.1) hw₂.1).mp
          inf_le_right
      have hsub_frag : IsFragment (w₂ - w₁ ⊓ w₂) x :=
        (isFragment_symm_sub.mp hinf).trans hw₂.1
      have hsub_nn : 0 ≤ w₂ - w₁ ⊓ w₂ := sub_nonneg.mpr inf_le_right
      have hd : Disjoint w₁ (w₂ - w₁ ⊓ w₂) :=
        (disjoint_iff_of_nonneg hw₁_nn hsub_nn).mpr <| le_antisymm
          ((le_inf (le_inf inf_le_left (inf_le_right.trans
            (sub_le_self w₂ (le_inf hw₁_nn hw₂_nn)))) inf_le_right).trans_eq
              ((isFragment_iff_inf_sub_eq_zero_of_nonneg hw₂_nn).mp hinf).2.2)
          (le_inf hw₁_nn hsub_nn)
      have hsup_eq : w₁ ⊔ w₂ = w₁ + (w₂ - w₁ ⊓ w₂) := by
        rw [(hw₁.1.add_eq_sup_of_disjoint_of_nonneg hx hsub_frag hd).1]
        exact le_antisymm (sup_le le_sup_left (((add_sub_cancel (w₁ ⊓ w₂) w₂).symm.trans_le
          (add_le_add_left inf_le_left _)).trans_eq
            (hw₁.1.add_eq_sup_of_disjoint_of_nonneg hx hsub_frag hd).1))
          (sup_le le_sup_left (le_sup_of_le_right (sub_le_self w₂ (le_inf hw₁_nn hw₂_nn))))
      obtain ⟨u₁, hu₁0, hu₁⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hw₁.2
      obtain ⟨u₂, hu₂0, hu₂⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hw₂.2
      refine isOrderBoundedSet_iff_exists_abs_le.mpr ⟨u₁ + u₂, add_nonneg hu₁0 hu₂0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩; rw [hsup_eq] at hy
      obtain ⟨hy₁, hy₂, hy_eq⟩ := isFragment_decomp_nonneg hw₁_nn hsub_nn hd hy
      rw [hy_eq, (isOrthogonallyAdditive_iff.mp hT)
        (disjoint_of_abs_le_left hy₁.abs_le (disjoint_of_abs_le_right hy₂.abs_le hd))]
      exact (abs_add_le _ _).trans (add_le_add (hu₁ _ ⟨_, hy₁, rfl⟩)
        (hu₂ _ ⟨_, hy₂.trans (isFragment_symm_sub.mp hinf), rfl⟩))
  obtain ⟨M, hI₀M, hMmax⟩ : ∃ M : Set E, I₀ ⊆ M ∧ Maximal (ProperFragIdeal x) M := by
    refine zorn_subset_nonempty {M : Set E | ProperFragIdeal x M} ?_ I₀ hI₀_proper
    rintro c hc hchain ⟨M₀, hM₀⟩
    refine ⟨⋃₀ c, ⟨fun w ⟨M, hM, hwM⟩ ↦ (hc hM).subset_frag hwM,
      ⟨M₀, hM₀, (hc hM₀).zero_mem⟩, fun ⟨M, hM, hxM⟩ ↦ (hc hM).not_self_mem hxM,
      fun w w' hww' ⟨M, hM, hwM⟩ ↦ ⟨M, hM, (hc hM).down_closed hww' hwM⟩, ?_⟩,
      fun _ hM ↦ Set.subset_sUnion_of_mem hM⟩
    rintro w₁ w₂ ⟨M₁, hM₁, hw₁⟩ ⟨M₂, hM₂, hw₂⟩
    rcases eq_or_ne M₁ M₂ with rfl | hne
    · exact ⟨M₁, hM₁, (hc hM₁).sup_closed hw₁ hw₂⟩
    · rcases hchain hM₁ hM₂ hne with h12 | h21
      · exact ⟨M₂, hM₂, (hc hM₂).sup_closed (h12 hw₁) hw₂⟩
      · exact ⟨M₁, hM₁, (hc hM₁).sup_closed hw₁ (h21 hw₂)⟩
  have hM : ProperFragIdeal x M := hMmax.prop
  have hprime : ∀ z : E, IsFragment z x → z ∈ M ∨ x - z ∈ M := fun z hz ↦ by
    by_contra hneither; push Not at hneither; obtain ⟨hzM, hczM⟩ := hneither
    let M' : Set E := {y : E | IsFragment y x ∧ ∃ m ∈ M, y ≤ m ⊔ z}
    have hMM' : M ⊆ M' := fun m hm ↦ ⟨hM.subset_frag hm, m, hm, le_sup_left⟩
    have hM'_proper : ProperFragIdeal x M' := ⟨fun _ hy ↦ hy.1, hMM' hM.zero_mem,
      fun ⟨_, m, hm, hxm⟩ ↦ by
        have hm_frag : IsFragment m x := hM.subset_frag hm
        have h1 : x ≤ m + z := hxm.trans (sup_le
          (le_add_of_nonneg_right (hz.nonneg_of_nonneg hx).1)
          (le_add_of_nonneg_left (hm_frag.nonneg_of_nonneg hx).1))
        exact hczM (hM.down_closed
          ((IsFragment.le_iff_isFragment_of_nonneg hx (isFragment_symm_sub.mp hz) hm_frag).mp
            (by simpa using sub_le_sub_right h1 z)) hm),
      fun w w' hww' ⟨hw, m, hm, hwm⟩ ↦ ⟨hww'.trans hw, m, hm,
        ((IsFragment.le_iff_isFragment_of_nonneg hx (hww'.trans hw) hw).mpr hww').trans hwm⟩,
      fun _ _ ⟨hw₁, m₁, hm₁, h₁⟩ ⟨hw₂, m₂, hm₂, h₂⟩ ↦
        ⟨hw₁.sup_mem hx hw₂, m₁ ⊔ m₂, hM.sup_closed hm₁ hm₂,
          (sup_le_sup h₁ h₂).trans_eq (by ac_rfl)⟩⟩
    exact hzM ((hMmax.eq_of_subset hM'_proper hMM').symm ▸
      (⟨hz, 0, hM.zero_mem, le_sup_right⟩ : z ∈ M'))
  have hsplit : ∀ (u : E), x - u ∈ M → ∀ (b : F), 0 ≤ b →
      ∃ w ∈ M, IsFragment w u ∧ ¬ |T w| ≤ b := fun u hu b hb ↦ by
    have hu_frag : IsFragment u x := isFragment_symm_sub.mpr (hM.subset_frag hu)
    have hu_not_M : u ∉ M := fun huM ↦ by
      have hx_eq : u ⊔ (x - u) = x := by
        rw [← (hu_frag.add_eq_sup_of_disjoint_of_nonneg hx
          (isFragment_symm_sub.mp hu_frag) hu_frag).1, add_sub_cancel]
      exact hM.not_self_mem (hx_eq ▸ hM.sup_closed huM hu)
    have hex : ∃ z : E, IsFragment z u ∧ ¬ |T z| ≤ b + |T u| := by
      by_contra hall; push Not at hall
      exact hu_not_M (hI₀M ⟨hu_frag, isOrderBoundedSet_iff_exists_abs_le.mpr
        ⟨b + |T u|, add_nonneg hb (abs_nonneg (T u)),
          by rintro _ ⟨z, hz, rfl⟩; exact hall z hz⟩⟩)
    obtain ⟨z, hzu, hz_large⟩ := hex
    have hzb : ¬ |T z| ≤ b := fun hle ↦
      hz_large (hle.trans (le_add_of_nonneg_right (abs_nonneg (T u))))
    have huzb : ¬ |T (u - z)| ≤ b := fun hle ↦ hz_large <| by
      have h2 : T z = T u + -T (u - z) := by
        have h := hT.map_sub_of_isFragment hzu
        calc T z = T u - (T u - T z) := by abel
          _ = T u + -T (u - z) := by rw [← h, sub_eq_add_neg]
      exact (congrArg abs h2).trans_le ((abs_add_le _ _).trans
        ((abs_neg (T (u - z))).symm ▸ (add_le_add_right hle |T u|).trans_eq (add_comm _ _)))
    rcases hprime z (hzu.trans hu_frag) with hzM | hczM
    · exact ⟨z, hzM, hzu, hzb⟩
    · exact ⟨u - z, hM.down_closed
        ((IsFragment.le_iff_isFragment_of_nonneg hx ((isFragment_symm_sub.mp hzu).trans hu_frag)
          (isFragment_symm_sub.mp (hzu.trans hu_frag))).mp
          (sub_le_sub_right (hu_frag.nonneg_of_nonneg hx).2 z)) hczM,
        isFragment_symm_sub.mp hzu, huzb⟩
  let Γ := UltrafilterFragIndex M T x
  let _ : Preorder Γ :=
    { le := fun γ₁ γ₂ ↦ γ₂.u ≤ γ₁.u ∧ γ₁.b ≤ γ₂.b
      le_refl := fun _ ↦ ⟨le_rfl, le_rfl⟩
      le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩ }
  obtain ⟨w₀, hw₀M, hw₀x, hw₀_not⟩ := hsplit x (by simpa using hM.zero_mem) 0 le_rfl
  have hneΓ : Nonempty Γ :=
    ⟨⟨x, by simpa using hM.zero_mem, 0, le_rfl, w₀, hw₀M, hw₀x, hw₀_not⟩⟩
  have hdirΓ : IsDirectedOrder Γ := ⟨fun γ₁ γ₂ ↦ by
    have hu₃_compl : x - (γ₁.u ⊓ γ₂.u) ∈ M := by
      rw [sub_inf]; exact hM.sup_closed γ₁.compl_mem γ₂.compl_mem
    obtain ⟨w₃, hw₃M, hw₃u, hw₃_not⟩ :=
      hsplit (γ₁.u ⊓ γ₂.u) hu₃_compl (γ₁.b ⊔ γ₂.b) (le_sup_of_le_left γ₁.hb)
    exact ⟨⟨γ₁.u ⊓ γ₂.u, hu₃_compl, γ₁.b ⊔ γ₂.b, le_sup_of_le_left γ₁.hb,
      w₃, hw₃M, hw₃u, hw₃_not⟩, ⟨inf_le_left, le_sup_left⟩, ⟨inf_le_right, le_sup_right⟩⟩⟩
  let f : Γ → E := fun γ ↦ γ.w
  have hf_tendsto : OrderTendsto f 0 := by
    let S : Set E :=
      {s : E | 0 ≤ s ∧ ∃ u : E, x - u ∈ M ∧ ∀ w ∈ M, IsFragment w u → w ≤ s}
    have hxS : x ∈ S :=
      ⟨hx, x, by simpa using hM.zero_mem, fun w _ hwu ↦ (hwu.nonneg_of_nonneg hx).2⟩
    refine orderTendsto_iff.mpr ⟨S, ⟨x, hxS⟩, ?_, ⟨fun _ hs ↦ hs.1, ?_⟩, ?_⟩
    · rintro s₁ ⟨hs₁0, u₁, hu₁, h₁⟩ s₂ ⟨hs₂0, u₂, hu₂, h₂⟩
      have hu₁_frag : IsFragment u₁ x := isFragment_symm_sub.mpr (hM.subset_frag hu₁)
      have hu₂_frag : IsFragment u₂ x := isFragment_symm_sub.mpr (hM.subset_frag hu₂)
      have hu₃_compl : x - (u₁ ⊓ u₂) ∈ M := by
        rw [sub_inf]; exact hM.sup_closed hu₁ hu₂
      refine ⟨s₁ ⊓ s₂, ⟨le_inf hs₁0 hs₂0, u₁ ⊓ u₂, hu₃_compl, fun w hwM hwu₃ ↦ le_inf
        (h₁ w hwM (hwu₃.trans ((IsFragment.le_iff_isFragment_of_nonneg hx
          (hu₁_frag.inf_mem hx hu₂_frag) hu₁_frag).mp inf_le_left)))
        (h₂ w hwM (hwu₃.trans ((IsFragment.le_iff_isFragment_of_nonneg hx
          (hu₁_frag.inf_mem hx hu₂_frag) hu₂_frag).mp inf_le_right)))⟩,
        inf_le_left, inf_le_right⟩
    · intro v hv
      have hvp_le : ∀ s ∈ S, v⁺ ≤ s := fun s hs ↦ sup_le (hv hs) hs.1
      have hvp_disj : ∀ w ∈ M, Disjoint v⁺ w := fun w hwM ↦ by
        have hw_frag : IsFragment w x := hM.subset_frag hwM
        have hxw_nn : 0 ≤ x - w := sub_nonneg.mpr (hw_frag.nonneg_of_nonneg hx).2
        have habs_le : |v⁺| ≤ |x - w| := by
          rw [abs_of_nonneg (posPart_nonneg v), abs_of_nonneg hxw_nn]
          exact hvp_le (x - w) ⟨hxw_nn, x - w, by simpa [sub_sub_cancel] using hwM,
            fun w' _ hw' ↦ (hw'.nonneg_of_nonneg hxw_nn).2⟩
        exact (disjoint_of_abs_le_right habs_le hw_frag).symm
      have hstep : ∀ s ∈ S, s - v⁺ ∈ S := fun s ⟨hs0, u, hu, hus⟩ ↦
        ⟨sub_nonneg.mpr (hvp_le s ⟨hs0, u, hu, hus⟩), u, hu, fun w hwM hwu ↦
          le_sub_iff_add_le'.mpr <|
            (VectorLattice.add_eq_sup_of_disjoint_of_nonneg (posPart_nonneg v)
              ((hM.subset_frag hwM).nonneg_of_nonneg hx).1 (hvp_disj w hwM)).trans_le <|
                sup_le (hvp_le s ⟨hs0, u, hu, hus⟩) (hus w hwM hwu)⟩
      have hiter : ∀ k : ℕ, x - k • v⁺ ∈ S := fun k ↦ by
        induction k with
        | zero => simpa using hxS
        | succ k ih => rw [succ_nsmul, sub_add_eq_sub_sub]; exact hstep _ ih
      exact posPart_eq_zero.mp (isArchimedeanLatticeGroup_iff.mp inferInstance
        (posPart_nonneg v) hx fun k ↦ sub_nonneg.mp (hiter k).1)
    · rintro s ⟨_, u, hu, hus⟩
      obtain ⟨w₁, hw₁M, hw₁u, hw₁_not⟩ := hsplit u hu 0 le_rfl
      refine ⟨⟨u, hu, 0, le_rfl, w₁, hw₁M, hw₁u, hw₁_not⟩, fun γ hγ ↦ ?_⟩
      have hu_frag : IsFragment u x := isFragment_symm_sub.mpr (hM.subset_frag hu)
      have hγu_frag : IsFragment γ.u x := isFragment_symm_sub.mpr (hM.subset_frag γ.compl_mem)
      have hw_u : IsFragment γ.w u := γ.w_frag.trans
        ((IsFragment.le_iff_isFragment_of_nonneg hx hγu_frag hu_frag).mp hγ.1)
      simpa [f, sub_zero, abs_of_nonneg ((hM.subset_frag γ.w_mem).nonneg_of_nonneg hx).1] using
        hus γ.w γ.w_mem hw_u
  have hTf : OrderTendsto (T ∘ f) 0 := by simpa [hT.map_zero] using hoc.orderTendsto hf_tendsto
  obtain ⟨γ₀, c, _, hc_bdd⟩ := hTf.eventually_bdd
  obtain ⟨w_bad, hw_badM, hw_bad_frag, hw_bad_not⟩ :=
    hsplit γ₀.u γ₀.compl_mem (γ₀.b ⊔ c) (le_sup_of_le_left γ₀.hb)
  exact hw_bad_not ((hc_bdd ⟨γ₀.u, γ₀.compl_mem, γ₀.b ⊔ c, le_sup_of_le_left γ₀.hb,
    w_bad, hw_badM, hw_bad_frag, hw_bad_not⟩ ⟨le_rfl, le_sup_left⟩).trans le_sup_right)

/-- Every order-continuous orthogonally additive operator from an Archimedean lattice-ordered
abelian group `E` into a lattice-ordered abelian group `F` is laterally-to-order bounded
($O_o(E, F) \subseteq P(E, F)$). -/
theorem IsOrthogonallyAdditive.isLaterallyOrderBounded_of_isOrderContinuous
    {T : E → F} (hT : IsOrthogonallyAdditive T) (hoc : IsOrderContinuous T) :
    IsLaterallyOrderBounded T := isLaterallyOrderBounded_iff.mpr fun x ↦ by
  obtain ⟨u₁, hu₁0, hu₁⟩ := isOrderBoundedSet_iff_exists_abs_le.mp
    (isOrderBoundedSet_frag_of_nonneg hT hoc (posPart_nonneg x))
  have hoc_neg : IsOrderContinuous (fun z : E ↦ T (-z)) :=
    hoc.comp (isOrderContinuous_iff.mpr fun _ _ _ _ _ _ hz ↦ hz.neg)
  obtain ⟨u₂, hu₂0, hu₂⟩ := isOrderBoundedSet_iff_exists_abs_le.mp
    (isOrderBoundedSet_frag_of_nonneg hT.comp_neg hoc_neg (negPart_nonneg x))
  refine isOrderBoundedSet_iff_exists_abs_le.mpr ⟨u₁ + u₂, add_nonneg hu₁0 hu₂0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyp : IsFragment y⁺ x⁺ := by
    have hp : x⁺ = y⁺ + (x - y)⁺ := by
      simpa [add_sub_cancel] using posPart_add_eq_of_disjoint ((isFragment_iff y x).mp hy)
    rw [isFragment_iff, show x⁺ - y⁺ = (x - y)⁺ by rw [hp]; abel]
    exact disjoint_of_abs_le_left
      (by rw [abs_of_nonneg (posPart_nonneg y)]; exact sup_le (le_abs_self y) (abs_nonneg y))
      (disjoint_of_abs_le_right (by
        rw [abs_of_nonneg (posPart_nonneg _)]; exact sup_le (le_abs_self _) (abs_nonneg _))
        ((isFragment_iff y x).mp hy))
  have hyn : IsFragment y⁻ x⁻ := by
    have hn : x⁻ = y⁻ + (x - y)⁻ := by
      simpa [add_sub_cancel] using negPart_add_eq_of_disjoint ((isFragment_iff y x).mp hy)
    rw [isFragment_iff, show x⁻ - y⁻ = (x - y)⁻ by rw [hn]; abel]
    exact disjoint_of_abs_le_left
      (by rw [abs_of_nonneg (negPart_nonneg y)]; exact sup_le (neg_le_abs y) (abs_nonneg y))
      (disjoint_of_abs_le_right (by
        rw [abs_of_nonneg (negPart_nonneg _)]; exact sup_le (neg_le_abs _) (abs_nonneg _))
        ((isFragment_iff y x).mp hy))
  rw [hT.map_posPart_add_negPart y]
  exact (abs_add_le _ _).trans
    (add_le_add (hu₁ _ ⟨y⁺, hyp, rfl⟩) (hu₂ (T (-y⁻)) ⟨y⁻, hyn, rfl⟩))

/-- Upgrade a bundled `OrthogonallyAdditiveMap` that is order continuous to a `PopovMap`. -/
def OrthogonallyAdditiveMap.toPopovMapOfIsOrderContinuous (T : OrthogonallyAdditiveMap E F)
    (hoc : IsOrderContinuous (T : E → F)) : PopovMap E F :=
  ⟨T, T.isOrthogonallyAdditive,
    T.isOrthogonallyAdditive.isLaterallyOrderBounded_of_isOrderContinuous hoc⟩

@[simp, grind =] lemma OrthogonallyAdditiveMap.coe_toPopovMapOfIsOrderContinuous
    (T : OrthogonallyAdditiveMap E F) (hoc : IsOrderContinuous (T : E → F)) :
    ⇑(T.toPopovMapOfIsOrderContinuous hoc) = T := rfl

@[simp, grind =] lemma OrthogonallyAdditiveMap.toPopovMapOfIsOrderContinuous_apply
    (T : OrthogonallyAdditiveMap E F) (hoc : IsOrderContinuous (T : E → F)) (x : E) :
    T.toPopovMapOfIsOrderContinuous hoc x = T x := rfl

end ArchimedeanDomain
end OrderContinuousPopov

/-! ### Section 2: Fotiy–Kadets–Popov Characterization of `P(E, F) = O(E, F)` -/

section DisjointFragments

private lemma exists_split_nonneg_of_infinite {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {w : E} (hw : 0 ≤ w) (hinf : {y : E | IsFragment y w}.Infinite) :
    ∃ u w' : E, IsFragment u w ∧ IsFragment w' w ∧ u ≠ 0 ∧ 0 ≤ w' ∧ w = u + w' ∧
      Disjoint u w' ∧ {y : E | IsFragment y w'}.Infinite := by
  have hnot_sub : ¬ ({y : E | IsFragment y w} ⊆ ({0, w} : Set E)) := fun hsub ↦
    hinf (((Set.finite_singleton w).insert 0).subset hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨b, hb, hb_not⟩ := hnot_sub
  have hb0 : b ≠ 0 := fun h ↦ hb_not (by simp [h])
  have hbw : b ≠ w := fun h ↦ hb_not (by simp [h])
  have hc0 : w - b ≠ 0 := sub_ne_zero.mpr hbw.symm
  have hbc : Disjoint b (w - b) := (isFragment_iff b w).mp hb
  have hcb_frag : IsFragment (w - b) w := isFragment_symm_sub.mp hb
  have hw_eq : w = b + (w - b) := (add_sub_cancel b w).symm
  let Fb := {y : E | IsFragment y b}
  let Fc := {y : E | IsFragment y (w - b)}
  let g : Fb × Fc → E := fun p ↦ p.1.1 + p.2.1
  have hsub_range : {y : E | IsFragment y w} ⊆ Set.range g := by
    intro y hy
    rw [hw_eq] at hy
    obtain ⟨y₁, y₂, hy₁, hy₂, rfl⟩ := (isFragment_add_iff_of_disjoint hbc).mp hy
    exact ⟨⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩, rfl⟩
  by_cases hinf_c : Fc.Infinite
  · exact ⟨b, w - b, hb, hcb_frag, hb0, sub_nonneg.mpr (hb.nonneg_of_nonneg hw).2, hw_eq, hbc,
      hinf_c⟩
  · have hinf_b : Fb.Infinite := fun hfin_b ↦ by
      have := hfin_b.to_subtype
      have := (Set.not_infinite.mp hinf_c).to_subtype
      exact hinf ((Set.finite_range g).subset hsub_range)
    exact ⟨w - b, b, hcb_frag, hb, hc0, (hb.nonneg_of_nonneg hw).1, (sub_add_cancel w b).symm,
      hbc.symm, hinf_b⟩

private lemma exists_pairwise_disjoint_fragments_of_nonneg_infinite {E : Type*} [AddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] {w : E} (hw : 0 ≤ w)
    (hinf : {y : E | IsFragment y w}.Infinite) :
    ∃ u : ℕ → E, (∀ n, IsFragment (u n) w ∧ u n ≠ 0) ∧
      Pairwise fun m n ↦ Disjoint (u m) (u n) := by
  let S := {p : E × E // IsFragment p.1 w ∧ IsFragment p.2 w ∧ p.1 ≠ 0 ∧ 0 ≤ p.2 ∧
    Disjoint p.1 p.2 ∧ {y : E | IsFragment y p.2}.Infinite}
  have hstep : ∀ q : E, 0 ≤ q → IsFragment q w → {y : E | IsFragment y q}.Infinite →
      ∃ p : S, q = p.1.1 + p.1.2 := fun q hq0 hqw hq_inf ↦ by
    obtain ⟨u, w', hu, hw', hu0, hw'0, hsum, hdisj, hw'inf⟩ :=
      exists_split_nonneg_of_infinite hq0 hq_inf
    exact ⟨⟨(u, w'), hu.trans hqw, hw'.trans hqw, hu0, hw'0, hdisj, hw'inf⟩, hsum⟩
  let step : ℕ → S := Nat.rec (hstep w hw (isFragment_self w) hinf).choose
    (fun _ prev ↦ (hstep prev.1.2 prev.2.2.2.2.1 prev.2.2.1 prev.2.2.2.2.2.2).choose)
  have hstep_eq : ∀ n : ℕ, (step n).1.2 = (step (n + 1)).1.1 + (step (n + 1)).1.2 := fun n ↦
    (hstep (step n).1.2 (step n).2.2.2.2.1 (step n).2.2.1 (step n).2.2.2.2.2.2).choose_spec
  have hrem_frag : ∀ m d : ℕ, IsFragment (step (m + d)).1.2 (step m).1.2 := fun m d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc : IsFragment (step (m + d + 1)).1.2 (step (m + d)).1.2 := by
        rw [isFragment_iff, hstep_eq (m + d), add_sub_cancel_right]
        exact (step (m + d + 1)).2.2.2.2.2.1.symm
      exact hsucc.trans ih
  have hlt_disj : ∀ m k : ℕ, m < k → Disjoint (step m).1.1 (step k).1.1 := by
    intro m k hmk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
    have hk_frag_step : IsFragment (step (m + d + 1)).1.1 (step (m + d)).1.2 := by
      rw [isFragment_iff, hstep_eq (m + d), add_sub_cancel_left]
      exact (step (m + d + 1)).2.2.2.2.2.1
    have hk_frag : IsFragment (step (m + d + 1)).1.1 (step m).1.2 :=
      hk_frag_step.trans (hrem_frag m d)
    have hdisj := disjoint_of_abs_le_right hk_frag.abs_le (step m).2.2.2.2.2.1
    simpa [Nat.add_assoc, Nat.add_comm] using hdisj
  refine ⟨fun n ↦ (step n).1.1, fun n ↦ ⟨(step n).2.1, (step n).2.2.2.1⟩, fun m n hmn ↦ ?_⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact hlt_disj m n hlt
  · exact (hlt_disj n m hgt).symm

/-- If an element `e` has infinitely many fragments, then there exists a sequence of pairwise
disjoint nonzero fragments of `e`. -/
theorem exists_pairwise_disjoint_fragments_of_infinite {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {e : E} (hinf : {y : E | IsFragment y e}.Infinite) :
    ∃ u : ℕ → E, (∀ n, IsFragment (u n) e ∧ u n ≠ 0) ∧
      Pairwise fun m n ↦ Disjoint (u m) (u n) := by
  have he_eq : e = e⁺ + (-e⁻) := by
    rw [← sub_eq_add_neg, posPart_sub_negPart e]
  have hdisj : Disjoint e⁺ (-e⁻) := disjoint_neg_right.mpr (disjoint_posPart_negPart e)
  let Fp := {y : E | IsFragment y e⁺}
  let Fn := {y : E | IsFragment y (-e⁻)}
  let g : Fp × Fn → E := fun p ↦ p.1.1 + p.2.1
  have hsub_range : {y : E | IsFragment y e} ⊆ Set.range g := by
    intro y hy
    have hy' : IsFragment y (e⁺ + (-e⁻)) := by rwa [← he_eq]
    obtain ⟨y₁, y₂, hy₁, hy₂, rfl⟩ := (isFragment_add_iff_of_disjoint hdisj).mp hy'
    exact ⟨⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩, rfl⟩
  have hfrag_pos : IsFragment e⁺ e := by
    rw [isFragment_iff, sub_eq_of_eq_add (he_eq.trans (add_comm _ _))]
    exact hdisj
  have hfrag_neg : IsFragment (-e⁻) e := by
    rw [isFragment_iff, sub_neg_eq_add, (eq_add_of_sub_eq (posPart_sub_negPart e)).symm]
    exact hdisj.symm
  by_cases hinf_p : Fp.Infinite
  · obtain ⟨u, hu, hu_disj⟩ :=
      exists_pairwise_disjoint_fragments_of_nonneg_infinite (posPart_nonneg e) hinf_p
    exact ⟨u, fun n ↦ ⟨(hu n).1.trans hfrag_pos, (hu n).2⟩, hu_disj⟩
  · have hinf_n : Fn.Infinite := fun hfin_n ↦ by
      have := (Set.not_infinite.mp hinf_p).to_subtype
      have := hfin_n.to_subtype
      exact hinf ((Set.finite_range g).subset hsub_range)
    have hinf_n_pos : {y : E | IsFragment y e⁻}.Infinite := by
      have himg : Fn ⊆ Neg.neg '' {y : E | IsFragment y e⁻} := by
        intro y hy
        refine ⟨-y, ?_, neg_neg y⟩
        change IsFragment (-y) e⁻
        rw [isFragment_iff, show e⁻ - -y = -((-e⁻) - y) by abel]
        exact disjoint_neg_left.mpr (disjoint_neg_right.mpr ((isFragment_iff y (-e⁻)).mp hy))
      by_contra hfin_n_pos
      rw [Set.not_infinite] at hfin_n_pos
      exact hinf_n ((hfin_n_pos.image Neg.neg).subset himg)
    obtain ⟨u, hu, hu_disj⟩ :=
      exists_pairwise_disjoint_fragments_of_nonneg_infinite (negPart_nonneg e) hinf_n_pos
    refine ⟨fun n ↦ -u n, fun n ↦ ⟨?_, neg_ne_zero.mpr (hu n).2⟩, fun m n hmn ↦ ?_⟩
    · refine IsFragment.trans ?_ hfrag_neg
      rw [isFragment_iff, show -e⁻ - -u n = -(e⁻ - u n) by abel]
      exact disjoint_neg_left.mpr (disjoint_neg_right.mpr ((isFragment_iff (u n) e⁻).mp (hu n).1))
    · exact disjoint_neg_left.mpr (disjoint_neg_right.mpr (hu_disj hmn))

end DisjointFragments

section LinearIndependence

/-- Any family of pairwise disjoint nonzero elements in a real vector lattice is linearly
independent over `ℝ`. -/
theorem linearIndependent_of_pairwise_disjoint {E ι : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {u : ι → E} (hne : ∀ i, u i ≠ 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (u i) (u j)) : LinearIndependent ℝ u := by
  refine linearIndependent_iff'.mpr fun s c hsum j hj ↦ ?_
  have hsum_abs : |∑ i ∈ s, c i • u i| = ∑ i ∈ s, |c i • u i| := by
    have hp : (s : Set ι).Pairwise fun a b ↦ Disjoint (c a • u a) (c b • u b) :=
      fun a _ b _ hab ↦ disjoint_smul_left (c a) (disjoint_smul_right (c b) (hdisj hab))
    clear hsum hj
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hdisj_sum : Disjoint (c a • u a) (∑ i ∈ s, c i • u i) := by
        have hmem : ∀ i ∈ s, Disjoint (c a • u a) (c i • u i) := fun i hi ↦
          hp (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
        clear ih hp ha
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact disjoint_zero_right _
        | @insert b t hb iht =>
          rw [Finset.sum_insert hb]
          exact disjoint_add_right (hmem b (Finset.mem_insert_self b t))
            (iht fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi))
      rw [abs_add_eq_of_disjoint hdisj_sum,
        ih (hp.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]
  have hle : |c j| • |u j| ≤ 0 := by
    calc |c j| • |u j| = |c j • u j| := (abs_smul (c j) (u j)).symm
      _ ≤ ∑ i ∈ s, |c i • u i| :=
        Finset.single_le_sum (fun i _ ↦ abs_nonneg (c i • u i)) hj
      _ = |∑ i ∈ s, c i • u i| := hsum_abs.symm
      _ = 0 := by rw [hsum, abs_zero]
  have heq0 : |c j| • |u j| = 0 :=
    le_antisymm hle (smul_nonneg (abs_nonneg (c j)) (abs_nonneg (u j)))
  by_contra hcj
  have hu0 : |u j| = 0 := by
    calc |u j| = |c j|⁻¹ • (|c j| • |u j|) := by
          rw [smul_smul, inv_mul_cancel₀ (abs_ne_zero.mpr hcj), one_smul]
      _ = 0 := by rw [heq0, smul_zero]
  exact hne j (disjoint_self_iff.mp (by rw [disjoint_iff, inf_idem, hu0]))

end LinearIndependence

section FotiyKadetsPopov

/-- **Fotiy–Kadets–Popov theorem (2023)**: every orthogonally additive operator `E → F` into an
Archimedean real vector lattice is laterally-to-order bounded if and only if either `F` is
subsingleton or every element of `E` has finitely many fragments. -/
theorem forall_isLaterallyOrderBounded_iff {E F : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F] :
    (∀ T : OrthogonallyAdditiveMap E F, IsLaterallyOrderBounded (T : E → F)) ↔
      Subsingleton F ∨ ∀ e : E, {y : E | IsFragment y e}.Finite := by
  refine ⟨fun hT ↦ ?_, fun h T ↦ isLaterallyOrderBounded_iff.mpr fun e ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨hnt, e, he_inf⟩ := hnot
    obtain ⟨z₁, z₂, hz⟩ := exists_pair_ne F
    let y₀ : F := |z₁ - z₂|
    have hy₀_pos : 0 < y₀ := lt_of_le_of_ne (abs_nonneg _) fun h0 ↦
      hz (sub_eq_zero.mp (disjoint_self_iff.mp (by rw [disjoint_iff, inf_idem]; exact h0.symm)))
    obtain ⟨u, hu_frag, hu_disj⟩ := exists_pairwise_disjoint_fragments_of_infinite he_inf
    have hu_ind : LinearIndependent ℝ u :=
      linearIndependent_of_pairwise_disjoint (fun n ↦ (hu_frag n).2) hu_disj
    let ψ₀ : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f.sum fun n r ↦ r * (n : ℝ)
        map_add' := fun f g ↦ Finsupp.sum_add_index' (fun _ ↦ zero_mul _)
          (fun _ _ _ ↦ add_mul _ _ _)
        map_smul' := fun c f ↦ by
          simp [Finsupp.sum_smul_index', mul_assoc, Finsupp.mul_sum] }
    obtain ⟨φ, hφ_ext⟩ := (ψ₀.comp hu_ind.repr).exists_extend
    have hφ : ∀ n : ℕ, φ (u n) = (n : ℝ) := by
      intro n
      have hmem : u n ∈ Submodule.span ℝ (Set.range u) :=
        Submodule.subset_span ⟨n, rfl⟩
      have hcomp := LinearMap.congr_fun hφ_ext ⟨u n, hmem⟩
      simpa [ψ₀, hu_ind.repr_eq_single n ⟨u n, hmem⟩ rfl] using hcomp
    let T_lin : E →ₗ[ℝ] F := φ.smulRight y₀
    let T : OrthogonallyAdditiveMap E F := ⟨T_lin, IsOrthogonallyAdditive.of_linearMap T_lin⟩
    obtain ⟨c, hc0, hc⟩ := isOrderBoundedSet_iff_exists_abs_le.mp
      (isLaterallyOrderBounded_iff.mp (hT T) e)
    have hbound : ∀ n : ℕ, n • y₀ ≤ c := fun n ↦ by
      have hle := hc (T (u n)) ⟨u n, (hu_frag n).1, rfl⟩
      have hTn : T (u n) = (n : ℝ) • y₀ := by simp [T, T_lin, hφ n]
      rw [hTn, abs_of_nonneg (smul_nonneg (Nat.cast_nonneg n) hy₀_pos.le),
        Nat.cast_smul_eq_nsmul] at hle
      exact hle
    exact hy₀_pos.ne' (isArchimedeanLatticeGroup_iff.mp inferInstance hy₀_pos.le hc0 hbound)
  · rcases h with hsub | hfin
    · exact isOrderBoundedSet_iff.mpr
        ⟨0, 0, fun y _ ↦ ⟨le_of_eq (Subsingleton.elim _ _), le_of_eq (Subsingleton.elim _ _)⟩⟩
    · exact isOrderBoundedSet_iff_bddBelow_and_bddAbove.mpr
        ⟨((hfin e).image T).bddBelow, ((hfin e).image T).bddAbove⟩

/-- **Fotiy–Kadets–Popov surjectivity theorem (2023)**: `PopovMap.toOrthogonallyAdditiveMap` is
surjective if and only if either `F` is a subsingleton or every element of `E` has finitely many
fragments. -/
theorem PopovMap.surjective_toOrthogonallyAdditiveMap_iff {E F : Type*} [AddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [AddCommGroup F]
    [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    [IsArchimedeanLatticeGroup F] :
    Function.Surjective (PopovMap.toOrthogonallyAdditiveMap (E := E) (F := F)) ↔
      Subsingleton F ∨ ∀ e : E, {y : E | IsFragment y e}.Finite := by
  rw [← forall_isLaterallyOrderBounded_iff (E := E) (F := F)]
  exact ⟨fun hsurj T ↦ by
    obtain ⟨P, rfl⟩ := hsurj T
    exact P.isLaterallyOrderBounded,
    fun hlat T ↦ ⟨⟨T, T.isOrthogonallyAdditive, hlat T⟩, rfl⟩⟩

end FotiyKadetsPopov

/-! ### Section 3: Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `PopovMap.toOrthogonallyAdditiveMap` is surjective from `ℝ × ℝ` to `ℝ`,
since every element of `ℝ × ℝ` has at most `4` fragments. -/
theorem surjective_toOrthogonallyAdditiveMap_real_prod :
    Function.Surjective (PopovMap.toOrthogonallyAdditiveMap (E := ℝ × ℝ) (F := ℝ)) := by
  rw [PopovMap.surjective_toOrthogonallyAdditiveMap_iff]
  right
  intro e
  have hsub : {y : ℝ × ℝ | IsFragment y e} ⊆ {0, e.1} ×ˢ {0, e.2} := by
    intro y hy
    have hd := (isFragment_iff y e).mp hy
    rw [disjoint_iff] at hd
    have h1 : |y.1| ⊓ |e.1 - y.1| = 0 := congrArg Prod.fst hd
    have h2 : |y.2| ⊓ |e.2 - y.2| = 0 := congrArg Prod.snd hd
    have hy1 : y.1 = 0 ∨ y.1 = e.1 := by
      rcases min_choice |y.1| |e.1 - y.1| with h | h
      · left; exact abs_eq_zero.mp (h.symm.trans h1)
      · right; exact (sub_eq_zero.mp (abs_eq_zero.mp (h.symm.trans h1))).symm
    have hy2 : y.2 = 0 ∨ y.2 = e.2 := by
      rcases min_choice |y.2| |e.2 - y.2| with h | h
      · left; exact abs_eq_zero.mp (h.symm.trans h2)
      · right; exact (sub_eq_zero.mp (abs_eq_zero.mp (h.symm.trans h2))).symm
    exact ⟨hy1, hy2⟩
  exact (((Set.finite_singleton e.1).insert 0).prod
    ((Set.finite_singleton e.2).insert 0)).subset hsub

/-- Negative separation witness: `PopovMap.toOrthogonallyAdditiveMap` is not surjective from
`ℕ → ℝ` to `ℝ`, since the constant sequence `1 : ℕ → ℝ` has infinitely many indicator
fragments. -/
theorem not_surjective_toOrthogonallyAdditiveMap_nat_fun :
    ¬ Function.Surjective (PopovMap.toOrthogonallyAdditiveMap (E := ℕ → ℝ) (F := ℝ)) := by
  rw [PopovMap.surjective_toOrthogonallyAdditiveMap_iff]
  push Not
  refine ⟨inferInstance, fun _ ↦ (1 : ℝ), ?_⟩
  let f : ℕ → (ℕ → ℝ) := fun n k ↦ if k = n then 1 else 0
  have hf_inj : Function.Injective f := fun m n h ↦ by
    have := congrFun h m
    simpa [f] using this
  have hsub : Set.range f ⊆ {y : ℕ → ℝ | IsFragment y (fun _ ↦ (1 : ℝ))} := by
    rintro _ ⟨n, rfl⟩
    change IsFragment (f n) (fun _ ↦ (1 : ℝ))
    rw [isFragment_iff, disjoint_iff]
    ext k
    by_cases hk : k = n <;> simp [f, hk]
  exact (Set.infinite_range_of_injective hf_inj).mono hsub

end Witnesses

end VectorLattice
