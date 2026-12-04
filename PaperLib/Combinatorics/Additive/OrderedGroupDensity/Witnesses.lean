module

public import PaperLib.Combinatorics.Additive.OrderedGroupDensity.Lattice
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Monoid.TypeTags
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Int.Interval

/-!
# Concrete Witnesses for Ordered Group Shnirel'man Theory

This module supplies non-abelian, multidimensional lattice, and hypothesis-sharpness witnesses
for `PaperLib.Combinatorics.Additive.OrderedGroupDensity.Basic` and `Lattice`:

1. `Group.exists_leftOrdered_heisenbergInt_witness`: on the discrete Heisenberg group
   `TauCeti.HeisenbergGroup ℤ`, constructs a left-invariant (`MulLeftMono`) partial order failing
   right-monotonicity (`MulRightMono`), exhibits non-commuting positive elements, and gives a
   positive-cone subset `A` with `1 / 4 ≤ σ_𝒥(A) ≤ 1 / 2` and nonempty finite `(1, x) ∩ A` for
   all `J ∈ 𝒥` and `x ∈ J \ A`.
2. `Group.exists_biOrdered_permInt_witness`: on `Equiv.Perm (Fin 3) × Multiplicative ℤ`, equips
   the non-abelian group with a bi-invariant partial order having finite positive intervals,
   constructing a subset `A ⊆ G⁺` with `σ_𝒥(A) = 1 / 2` such that `A ^₀ 2 = insert 1 (posCone G)`
   while `Set.univ ⊈ A ^₀ h` for all `h`.
3. `AddGroup.oddCoordSumSet` and `AddGroup.oddCoordSumSet_pos_density_lt_one`: in `Fin n → ℤ`
   (`0 < n`), the set of positive vectors of odd coordinate sum has density in
   `[1 / (n + 1), 1 / 2]` and forms an additive basis of order `2` for
   `insert 0 (posCone (Fin n → ℤ))`.
4. `Group.exists_multiplicative_lexRatInt_pos_density_not_basis`: on `Multiplicative (ℚ ×ₗ ℤ)`,
   gives an abelian linearly ordered group and subset `A ⊆ G⁺` with `σ_𝒥(A) = 1 / 2` and nonempty
   finite `(1, x) ∩ A` for all `J ∈ 𝒥, x ∈ J \ A`, yet `insert 1 (posCone G) ⊈ A ^₀ h` for all `h`,
   showing necessity of local interval finiteness `∀ x ∈ posCone G, (Set.Ioo 1 x).Finite`.

## Main declarations

- `Group.exists_leftOrdered_heisenbergInt_witness`.
- `Group.exists_biOrdered_permInt_witness`.
- `AddGroup.oddCoordSumSet`, `AddGroup.oddCoordSumSet_def`, `AddGroup.mem_oddCoordSumSet`,
  `AddGroup.oddCoordSumSet_pos_density_lt_one`.
- `Group.exists_multiplicative_lexRatInt_pos_density_not_basis`.
-/

@[expose] public section

namespace Group

section HeisenbergWitness

private def isHeisPos (u : TauCeti.HeisenbergGroup ℤ) : Prop :=
  0 ≤ u.x ∧ 0 ≤ u.y ∧ 0 ≤ u.z ∧ u ≠ 1

private lemma isHeisPos_mul {u v : TauCeti.HeisenbergGroup ℤ} (hu : isHeisPos u)
    (hv : isHeisPos v) : isHeisPos (u * v) := by
  refine ⟨add_nonneg hu.1 hv.1, add_nonneg hu.2.1 hv.2.1, ?_, fun h0 ↦ ?_⟩
  · simpa using add_nonneg (add_nonneg hu.2.2.1 hv.2.2.1) (mul_nonneg hu.1 hv.2.1)
  · have hx : u.x + v.x = 0 := by simpa using congrArg TauCeti.HeisenbergGroup.x h0
    have hy : u.y + v.y = 0 := by simpa using congrArg TauCeti.HeisenbergGroup.y h0
    have hz : u.z + v.z + u.x * v.y = 0 := by simpa using congrArg TauCeti.HeisenbergGroup.z h0
    have hx0 : u.x = 0 := by linarith [hu.1, hv.1]
    have hy0 : u.y = 0 := by linarith [hu.2.1, hv.2.1]
    have hz' : u.z + v.z = 0 := by simpa [hx0] using hz
    have hz0 : u.z = 0 := by linarith [hu.2.2.1, hv.2.2.1]
    exact hu.2.2.2 (TauCeti.HeisenbergGroup.ext hx0 hy0 hz0)

private lemma isHeisPos_not_inv {u : TauCeti.HeisenbergGroup ℤ} (hu : isHeisPos u) :
    ¬ isHeisPos u⁻¹ := by
  intro hinv
  have h1 : 0 ≤ -u.x := by simpa using hinv.1
  have h2 : 0 ≤ -u.y := by simpa using hinv.2.1
  have hx0 : u.x = 0 := by linarith [hu.1]
  have hy0 : u.y = 0 := by linarith [hu.2.1]
  have hz' : 0 ≤ -u.z + u.x * u.y := by simpa using hinv.2.2.1
  have hz'' : 0 ≤ -u.z := by simpa [hx0, hy0] using hz'
  have hz0 : u.z = 0 := by linarith [hu.2.2.1]
  exact hu.2.2.2 (TauCeti.HeisenbergGroup.ext hx0 hy0 hz0)

@[instance_reducible]
private def heisPartialOrder : PartialOrder (TauCeti.HeisenbergGroup ℤ) where
  le a b := a = b ∨ isHeisPos (a⁻¹ * b)
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · refine Or.inr ?_
        have hmul : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
        rw [hmul]
        exact isHeisPos_mul hab hbc
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · have hinv : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
        exact absurd (hinv ▸ hba) (isHeisPos_not_inv hab)

private lemma heis_mulLeftMono :
    @MulLeftMono (TauCeti.HeisenbergGroup ℤ) _ heisPartialOrder.toLE := by
  refine ⟨fun c a b hab ↦ ?_⟩
  change (c * a = c * b) ∨ isHeisPos ((c * a)⁻¹ * (c * b))
  rcases hab with rfl | hab
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hconj : (c * a)⁻¹ * (c * b) = a⁻¹ * b := by group
    rwa [hconj]

private lemma heis_lt_iff {a b : TauCeti.HeisenbergGroup ℤ} :
    @LT.lt _ heisPartialOrder.toLT a b ↔ isHeisPos (a⁻¹ * b) := by
  let instOrd := heisPartialOrder
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨hab, hne⟩
    exact hab.resolve_left hne
  · intro hpos
    refine ⟨Or.inr hpos, fun heq ↦ hpos.2.2.2 ?_⟩
    subst heq
    simp

private lemma heis_one_lt_iff {a : TauCeti.HeisenbergGroup ℤ} :
    @LT.lt _ heisPartialOrder.toLT 1 a ↔ isHeisPos a := by
  rw [heis_lt_iff, inv_one, one_mul]

private lemma heis_Ioo_one_finite (g : TauCeti.HeisenbergGroup ℤ) :
    (@Set.Ioo _ heisPartialOrder.toPreorder 1 g).Finite := by
  let instOrd := heisPartialOrder
  have hfinBox : (Set.Icc 0 g.x ×ˢ Set.Icc 0 g.y ×ˢ Set.Icc 0 g.z).Finite :=
    (Set.finite_Icc 0 g.x).prod ((Set.finite_Icc 0 g.y).prod (Set.finite_Icc 0 g.z))
  refine Set.finite_coe_iff.mp (@Finite.of_injective _ _ hfinBox.to_subtype
    (fun u : Set.Ioo (1 : TauCeti.HeisenbergGroup ℤ) g ↦ ⟨(u.1.x, u.1.y, u.1.z), ?_⟩) ?_)
  · have h1u : isHeisPos u.1 := heis_one_lt_iff.mp u.2.1
    have hug : isHeisPos (u.1⁻¹ * g) := heis_lt_iff.mp u.2.2
    have hux : 0 ≤ u.1.x ∧ u.1.x ≤ g.x := by
      have hsub : 0 ≤ -u.1.x + g.x := by simpa using hug.1
      exact ⟨h1u.1, by omega⟩
    have huy : 0 ≤ u.1.y ∧ u.1.y ≤ g.y := by
      have hsub : 0 ≤ -u.1.y + g.y := by simpa using hug.2.1
      exact ⟨h1u.2.1, by omega⟩
    have huz : 0 ≤ u.1.z ∧ u.1.z ≤ g.z := by
      have hz' : 0 ≤ -u.1.z + u.1.x * u.1.y + g.z + -u.1.x * g.y := by simpa using hug.2.2.1
      have hmul : 0 ≤ u.1.x * (g.y - u.1.y) := mul_nonneg hux.1 (sub_nonneg.mpr huy.2)
      exact ⟨h1u.2.2.1, by nlinarith⟩
    exact ⟨hux, huy, huz⟩
  · intro u v hEq
    have hv := Subtype.ext_iff.mp hEq
    exact Subtype.ext (TauCeti.HeisenbergGroup.ext (Prod.ext_iff.mp hv).1
      (Prod.ext_iff.mp (Prod.ext_iff.mp hv).2).1
      (Prod.ext_iff.mp (Prod.ext_iff.mp hv).2).2)

private lemma heis_Ioo_xAxis_mem {k : ℤ} {u : TauCeti.HeisenbergGroup ℤ}
    (hu : u ∈ @Set.Ioo _ heisPartialOrder.toPreorder 1 ⟨k, 0, 0⟩) :
    u.y = 0 ∧ u.z = 0 ∧ 0 < u.x ∧ u.x < k := by
  have hu1 := heis_one_lt_iff.mp hu.1
  have huk := heis_lt_iff.mp hu.2
  have huy0 : 0 ≤ -u.y := by simpa using huk.2.1
  have huy : u.y = 0 := by linarith [hu1.2.1]
  have huz0 : 0 ≤ -u.z + u.x * u.y := by simpa using huk.2.2.1
  have huz : u.z = 0 := by
    simp only [huy, mul_zero, add_zero] at huz0
    linarith [hu1.2.2.1]
  have huxk : 0 ≤ -u.x + k := by simpa using huk.1
  have hux_pos : 0 < u.x := by
    by_contra hx0
    have h0 : u.x = 0 := by linarith [hu1.1]
    exact hu1.2.2.2 (TauCeti.HeisenbergGroup.ext h0 huy huz)
  have hux_lt : u.x < k := by
    by_contra hxk
    have hxk' : u.x = k := by linarith
    exact huk.2.2.2 (TauCeti.HeisenbergGroup.ext
      (by simp [hxk']) (by simp [huy]) (by simp [huz, hxk', huy]))
  exact ⟨huy, huz, hux_pos, hux_lt⟩

private lemma heis_pred_mem_of_step {h k e : TauCeti.HeisenbergGroup ℤ}
    (hevn : ¬ Odd (h.x + h.y + h.z)) (he : isHeisPos e)
    (hk_nonneg : 0 ≤ k.x ∧ 0 ≤ k.y ∧ 0 ≤ k.z)
    (hsum : k.x + k.y + k.z = h.x + h.y + h.z - 1) (hmul : k * e = h) :
    k ∈ @Set.Ioo _ heisPartialOrder.toPreorder 1 h ∧
      k ∈ {u : TauCeti.HeisenbergGroup ℤ | isHeisPos u ∧ Odd (u.x + u.y + u.z)} := by
  let instOrd := heisPartialOrder
  have hkne1 : k ≠ 1 := by
    rintro rfl
    simp only [TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
      TauCeti.HeisenbergGroup.one_z] at hsum
    have h1 : h.x + h.y + h.z = 1 := by omega
    exact hevn (h1 ▸ odd_one)
  have hk_pos : isHeisPos k := ⟨hk_nonneg.1, hk_nonneg.2.1, hk_nonneg.2.2, hkne1⟩
  have hk1 : (1 : TauCeti.HeisenbergGroup ℤ) < k := heis_one_lt_iff.mpr hk_pos
  have hkh : k < h := by
    rw [heis_lt_iff, ← hmul, inv_mul_cancel_left]
    exact he
  refine ⟨⟨hk1, hkh⟩, hk_pos, ?_⟩
  rw [hsum]
  exact (Int.not_odd_iff_even.mp hevn).sub_odd odd_one

private lemma heis_pred_z {h : TauCeti.HeisenbergGroup ℤ} (hh : isHeisPos h)
    (hevn : ¬ Odd (h.x + h.y + h.z)) (hz : 0 < h.z) :
    ⟨h.x, h.y, h.z - 1⟩ ∈ @Set.Ioo _ heisPartialOrder.toPreorder 1 h ∧
      ⟨h.x, h.y, h.z - 1⟩ ∈
        {u : TauCeti.HeisenbergGroup ℤ | isHeisPos u ∧ Odd (u.x + u.y + u.z)} := by
  refine heis_pred_mem_of_step hevn (e := ⟨0, 0, 1⟩)
    ⟨le_rfl, le_rfl, zero_le_one, fun h0 ↦
      (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congrArg TauCeti.HeisenbergGroup.z h0)⟩
    ⟨hh.1, hh.2.1, by dsimp; omega⟩ (by dsimp; ring) ?_
  ext <;> simp

private lemma heis_pred_x {h : TauCeti.HeisenbergGroup ℤ} (hh : isHeisPos h)
    (hevn : ¬ Odd (h.x + h.y + h.z)) (hz0 : h.z = 0) (hx : 0 < h.x) :
    ⟨h.x - 1, h.y, 0⟩ ∈ @Set.Ioo _ heisPartialOrder.toPreorder 1 h ∧
      ⟨h.x - 1, h.y, 0⟩ ∈
        {u : TauCeti.HeisenbergGroup ℤ | isHeisPos u ∧ Odd (u.x + u.y + u.z)} := by
  refine heis_pred_mem_of_step hevn (e := ⟨1, 0, 0⟩)
    ⟨zero_le_one, le_rfl, le_rfl, fun h0 ↦
      (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congrArg TauCeti.HeisenbergGroup.x h0)⟩
    ⟨by dsimp; omega, hh.2.1, le_rfl⟩ (by dsimp; rw [hz0]; ring) ?_
  ext <;> simp [hz0]

private lemma heis_pred_y {h : TauCeti.HeisenbergGroup ℤ}
    (hevn : ¬ Odd (h.x + h.y + h.z)) (hz0 : h.z = 0) (hx0 : h.x = 0) (hy : 0 < h.y) :
    ⟨0, h.y - 1, 0⟩ ∈ @Set.Ioo _ heisPartialOrder.toPreorder 1 h ∧
      ⟨0, h.y - 1, 0⟩ ∈
        {u : TauCeti.HeisenbergGroup ℤ | isHeisPos u ∧ Odd (u.x + u.y + u.z)} := by
  refine heis_pred_mem_of_step hevn (e := ⟨0, 1, 0⟩)
    ⟨le_rfl, zero_le_one, le_rfl, fun h0 ↦
      (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congrArg TauCeti.HeisenbergGroup.y h0)⟩
    ⟨le_rfl, by dsimp; omega, le_rfl⟩ (by dsimp; rw [hz0, hx0]; ring) ?_
  ext <;> simp [hz0, hx0]

/-- Non-abelian left-partially-ordered witness on `TauCeti.HeisenbergGroup ℤ`: exhibits a
left-invariant partial order failing right-monotonicity, non-commuting positive elements, and a
subset `A ⊆ G⁺` with `1 / 4 ≤ σ_𝒥(A) ≤ 1 / 2` and nonempty finite `(1, x) ∩ A` for all `J ∈ 𝒥`
and `x ∈ J \ A`. -/
theorem exists_leftOrdered_heisenbergInt_witness :
    ∃ (ord : PartialOrder (TauCeti.HeisenbergGroup ℤ)),
      @MulLeftMono (TauCeti.HeisenbergGroup ℤ) _ ord.toLE ∧
      (∃ a b c : TauCeti.HeisenbergGroup ℤ, ord.le a b ∧ ¬ ord.le (a * c) (b * c)) ∧
      (∃ g₁ g₂ : TauCeti.HeisenbergGroup ℤ,
        g₁ ∈ @Group.posCone _ _ ord.toLT ∧
        g₂ ∈ @Group.posCone _ _ ord.toLT ∧ g₁ * g₂ ≠ g₂ * g₁) ∧
      ∃ A : Set (TauCeti.HeisenbergGroup ℤ),
        A ⊆ @Group.posCone _ _ ord.toLT ∧
        (1 / 4 : ℝ) ≤ Set.familyDensity
          (@Group.downwardFinitePosSubsets _ _ ord.toPreorder) A ∧
        Set.familyDensity (@Group.downwardFinitePosSubsets _ _ ord.toPreorder) A ≤ 1 / 2 ∧
        ∀ J ∈ @Group.downwardFinitePosSubsets _ _ ord.toPreorder, ∀ x ∈ J \ A,
          (@Set.Ioo _ ord.toPreorder (1 : TauCeti.HeisenbergGroup ℤ) x ∩ A).Nonempty ∧
          (@Set.Ioo _ ord.toPreorder (1 : TauCeti.HeisenbergGroup ℤ) x ∩ A).Finite := by
  let instOrd := heisPartialOrder
  let A : Set (TauCeti.HeisenbergGroup ℤ) :=
    {u : TauCeti.HeisenbergGroup ℤ | isHeisPos u ∧ Odd (u.x + u.y + u.z)}
  let e₁ : TauCeti.HeisenbergGroup ℤ := ⟨1, 0, 0⟩
  have he₁_atom : e₁ ∈ Group.posAtoms (TauCeti.HeisenbergGroup ℤ) := by
    rw [Group.mem_posAtoms]
    refine ⟨heis_one_lt_iff.mpr ⟨zero_le_one, le_rfl, le_rfl, fun h0 ↦
      (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [e₁] using congrArg TauCeti.HeisenbergGroup.x h0)⟩,
      Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_⟩
    obtain ⟨_, _, hpos, hlt⟩ := heis_Ioo_xAxis_mem hu
    omega
  refine ⟨heisPartialOrder, heis_mulLeftMono, ?_, ?_, A, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, Or.inr ?_, ?_⟩
    · refine ⟨le_rfl, zero_le_one, le_rfl, fun h0 ↦ ?_⟩
      simpa using congrArg TauCeti.HeisenbergGroup.y h0
    · intro hle
      rcases hle with heq | hpos
      · have hy := congrArg TauCeti.HeisenbergGroup.y heq
        simp at hy
      · have hz : 0 ≤ ((⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ)⁻¹ *
            ((⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) * ⟨1, 0, 0⟩)).z := by
          simpa using hpos.2.2.1
        simp at hz
  · refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, heis_one_lt_iff.mpr ?_, heis_one_lt_iff.mpr ?_, fun heq ↦ ?_⟩
    · refine ⟨zero_le_one, le_rfl, le_rfl, fun h0 ↦ ?_⟩
      simpa using congrArg TauCeti.HeisenbergGroup.x h0
    · refine ⟨le_rfl, zero_le_one, le_rfl, fun h0 ↦ ?_⟩
      simpa using congrArg TauCeti.HeisenbergGroup.y h0
    · have hz := congrArg TauCeti.HeisenbergGroup.z heq
      simp at hz
  · intro u hu
    exact heis_one_lt_iff.mpr hu.1
  · have h𝒥ne : (Group.downwardFinitePosSubsets (TauCeti.HeisenbergGroup ℤ)).Nonempty :=
      ⟨{e₁}, singleton_mem_downwardFinitePosSubsets_iff.mpr he₁_atom⟩
    rw [Set.le_familyDensity_iff h𝒥ne]
    intro J hJ
    obtain ⟨hJfin, hJne⟩ := Group.finite_nonempty_of_mem_downwardFinitePosSubsets hJ
    have hJpos : (0 : ℝ) < (J.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hJfin).mpr hJne)
    rw [le_div_iff₀ hJpos]
    let S₁ : Set (TauCeti.HeisenbergGroup ℤ) := {h ∈ J \ A | 0 < h.z}
    let S₂ : Set (TauCeti.HeisenbergGroup ℤ) := {h ∈ J \ A | h.z = 0 ∧ 0 < h.x}
    let S₃ : Set (TauCeti.HeisenbergGroup ℤ) := {h ∈ J \ A | h.z = 0 ∧ h.x = 0 ∧ 0 < h.y}
    have hS₁ : S₁.ncard ≤ (A ∩ J).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun h ↦ ⟨h.x, h.y, h.z - 1⟩) (fun h hh ↦ ?_)
        (fun h₁ _ h₂ _ heq ↦ ?_) (hJfin.inter_of_right A)
      · have hh1 := heis_one_lt_iff.mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hh.1.1)
        have hevn : ¬ Odd (h.x + h.y + h.z) := fun hodd ↦ hh.1.2 ⟨hh1, hodd⟩
        obtain ⟨hIoo, hkA⟩ := heis_pred_z hh1 hevn hh.2
        exact ⟨hkA, Ioo_subset_of_mem_downwardFinitePosSubsets hJ hh.1.1 hIoo⟩
      · have hx := congrArg TauCeti.HeisenbergGroup.x heq
        have hy := congrArg TauCeti.HeisenbergGroup.y heq
        have hz := congrArg TauCeti.HeisenbergGroup.z heq
        dsimp only at hx hy hz
        exact TauCeti.HeisenbergGroup.ext hx hy (by omega)
    have hS₂ : S₂.ncard ≤ (A ∩ J).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun h ↦ ⟨h.x - 1, h.y, 0⟩) (fun h hh ↦ ?_)
        (fun h₁ hh₁ h₂ hh₂ heq ↦ ?_) (hJfin.inter_of_right A)
      · have hh1 := heis_one_lt_iff.mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hh.1.1)
        have hevn : ¬ Odd (h.x + h.y + h.z) := fun hodd ↦ hh.1.2 ⟨hh1, hodd⟩
        obtain ⟨hIoo, hkA⟩ := heis_pred_x hh1 hevn hh.2.1 hh.2.2
        exact ⟨hkA, Ioo_subset_of_mem_downwardFinitePosSubsets hJ hh.1.1 hIoo⟩
      · have hx := congrArg TauCeti.HeisenbergGroup.x heq
        have hy := congrArg TauCeti.HeisenbergGroup.y heq
        dsimp only at hx hy
        exact TauCeti.HeisenbergGroup.ext (by omega) hy (hh₁.2.1.trans hh₂.2.1.symm)
    have hS₃ : S₃.ncard ≤ (A ∩ J).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun h ↦ ⟨0, h.y - 1, 0⟩) (fun h hh ↦ ?_)
        (fun h₁ hh₁ h₂ hh₂ heq ↦ ?_) (hJfin.inter_of_right A)
      · have hh1 := heis_one_lt_iff.mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hh.1.1)
        have hevn : ¬ Odd (h.x + h.y + h.z) := fun hodd ↦ hh.1.2 ⟨hh1, hodd⟩
        obtain ⟨hIoo, hkA⟩ := heis_pred_y hevn hh.2.1 hh.2.2.1 hh.2.2.2
        exact ⟨hkA, Ioo_subset_of_mem_downwardFinitePosSubsets hJ hh.1.1 hIoo⟩
      · have hy := congrArg TauCeti.HeisenbergGroup.y heq
        dsimp only at hy
        exact TauCeti.HeisenbergGroup.ext
          (hh₁.2.2.1.trans hh₂.2.2.1.symm) (by omega) (hh₁.2.1.trans hh₂.2.1.symm)
    have hcov : J \ A ⊆ S₁ ∪ (S₂ ∪ S₃) := by
      intro h hh
      have hhpos := heis_one_lt_iff.mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hh.1)
      by_cases hz : 0 < h.z
      · exact Or.inl ⟨hh, hz⟩
      · have hz0 : h.z = 0 := by linarith [hhpos.2.2.1]
        by_cases hx : 0 < h.x
        · exact Or.inr (Or.inl ⟨hh, hz0, hx⟩)
        · have hx0 : h.x = 0 := by linarith [hhpos.1]
          by_cases hy : 0 < h.y
          · exact Or.inr (Or.inr ⟨hh, hz0, hx0, hy⟩)
          · have hy0 : h.y = 0 := by linarith [hhpos.2.1]
            exact absurd (TauCeti.HeisenbergGroup.ext hx0 hy0 hz0) hhpos.2.2.2
    have hdiff_le : (J \ A).ncard ≤ 3 * (A ∩ J).ncard := by
      have h1 : (J \ A).ncard ≤ (S₁ ∪ (S₂ ∪ S₃)).ncard :=
        Set.ncard_le_ncard hcov (hJfin.sdiff.subset (Set.union_subset (fun _ h ↦ h.1)
          (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))))
      have h2 := Set.ncard_union_le S₁ (S₂ ∪ S₃)
      have h3 := Set.ncard_union_le S₂ S₃
      omega
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard J A hJfin
    rw [Set.inter_comm J A] at hsplit
    have hJle : J.ncard ≤ 4 * (A ∩ J).ncard := by omega
    have hJleR : (J.ncard : ℝ) ≤ 4 * ((A ∩ J).ncard : ℝ) := by exact_mod_cast hJle
    linarith
  · let e₂ : TauCeti.HeisenbergGroup ℤ := ⟨2, 0, 0⟩
    let J₀ : Set (TauCeti.HeisenbergGroup ℤ) := {e₁, e₂}
    have hne12 : e₁ ≠ e₂ := fun heq ↦ by
      have hx := congrArg TauCeti.HeisenbergGroup.x heq
      norm_num [e₁, e₂] at hx
    have hJ₀ : J₀ ∈ Group.downwardFinitePosSubsets (TauCeti.HeisenbergGroup ℤ) := by
      refine ⟨(Set.finite_singleton _).insert _, ⟨e₁, Set.mem_insert _ _⟩, ?_, ?_⟩
      · rintro u (rfl | rfl)
        · exact (mem_posAtoms _).mp he₁_atom |>.1
        · exact heis_one_lt_iff.mpr ⟨by norm_num, le_rfl, le_rfl, fun h0 ↦
            by have := congrArg TauCeti.HeisenbergGroup.x h0; norm_num [e₂] at this⟩
      · rintro u (rfl | rfl) v hvu
        · have he := (mem_posAtoms _).mp he₁_atom |>.2
          rw [he] at hvu
          exact False.elim (Set.notMem_empty _ hvu)
        · obtain ⟨hy, hz, hpos, hlt⟩ := heis_Ioo_xAxis_mem hvu
          exact Or.inl (TauCeti.HeisenbergGroup.ext (by dsimp [e₁]; omega) hy hz)
    have hdiv := Set.familyDensity_le_div (A := A) hJ₀
    have hAJ₀ : A ∩ J₀ = {e₁} := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, A, J₀]
      constructor
      · rintro ⟨⟨_, hodd⟩, rfl | rfl⟩
        · rfl
        · exact absurd hodd (by norm_num [e₂])
      · rintro rfl
        exact ⟨⟨heis_one_lt_iff.mp ((mem_posAtoms _).mp he₁_atom |>.1), by norm_num [e₁]⟩,
          Or.inl rfl⟩
    rw [hAJ₀, Set.ncard_singleton, Set.ncard_pair hne12] at hdiv
    simpa using hdiv
  · intro J hJ h ⟨hhJ, hhA⟩
    refine ⟨?_, (heis_Ioo_one_finite h).inter_of_left A⟩
    have hhpos := heis_one_lt_iff.mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hhJ)
    have hevn : ¬ Odd (h.x + h.y + h.z) := fun hodd ↦ hhA ⟨hhpos, hodd⟩
    by_cases hz : 0 < h.z
    · obtain ⟨hIoo, hkA⟩ := heis_pred_z hhpos hevn hz
      exact ⟨_, hIoo, hkA⟩
    · have hz0 : h.z = 0 := by linarith [hhpos.2.2.1]
      by_cases hx : 0 < h.x
      · obtain ⟨hIoo, hkA⟩ := heis_pred_x hhpos hevn hz0 hx
        exact ⟨_, hIoo, hkA⟩
      · have hx0 : h.x = 0 := by linarith [hhpos.1]
        have hy : 0 < h.y := by
          by_contra hynot
          have hy0 : h.y = 0 := by linarith [hhpos.2.1]
          exact hhpos.2.2.2 (TauCeti.HeisenbergGroup.ext hx0 hy0 hz0)
        obtain ⟨hIoo, hkA⟩ := heis_pred_y hevn hz0 hx0 hy
        exact ⟨_, hIoo, hkA⟩

end HeisenbergWitness

section PermIntWitness

@[instance_reducible]
private def permIntPartialOrder : PartialOrder (Equiv.Perm (Fin 3) × Multiplicative ℤ) where
  le a b := a.1 = b.1 ∧ a.2 ≤ b.2
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := Prod.ext h1.1 (le_antisymm h1.2 h2.2)

private lemma permInt_mulLeftMono :
    @MulLeftMono (Equiv.Perm (Fin 3) × Multiplicative ℤ) _ permIntPartialOrder.toLE :=
  ⟨fun c _ _ h ↦ ⟨by simp [h.1], mul_le_mul_right h.2 c.2⟩⟩

private lemma permInt_mulRightMono :
    @MulRightMono (Equiv.Perm (Fin 3) × Multiplicative ℤ) _ permIntPartialOrder.toLE :=
  ⟨fun c _ _ h ↦ ⟨by simp [h.1], mul_le_mul_left h.2 c.2⟩⟩

private lemma permInt_lt_iff {a b : Equiv.Perm (Fin 3) × Multiplicative ℤ} :
    @LT.lt _ permIntPartialOrder.toLT a b ↔
      a.1 = b.1 ∧ Multiplicative.toAdd a.2 < Multiplicative.toAdd b.2 := by
  let instOrd := permIntPartialOrder
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨⟨hp, hm⟩, hne⟩
    refine ⟨hp, Multiplicative.toAdd_lt.mpr ?_⟩
    exact lt_of_le_of_ne hm fun h ↦ hne (Prod.ext hp h)
  · rintro ⟨hp, hm⟩
    exact ⟨⟨hp, (Multiplicative.toAdd_lt.mp hm).le⟩,
      fun h ↦ hm.ne (congrArg (fun x ↦ Multiplicative.toAdd x.2) h)⟩

private lemma permInt_powWithOne_fst_eq_one
    (A : Set (Equiv.Perm (Fin 3) × Multiplicative ℤ)) (hA : ∀ x ∈ A, x.1 = 1) :
    ∀ k : ℕ, ∀ x ∈ Set.powWithOne A k, x.1 = 1
  | 0, _, hx => by
    rw [Set.powWithOne_zero, Set.mem_singleton_iff] at hx
    subst hx
    rfl
  | k + 1, _, hx => by
    rw [Set.powWithOne_succ, Set.mem_mulWithOne] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    have hap : a.1 = 1 := by
      rcases ha with rfl | ha'
      · rfl
      · exact permInt_powWithOne_fst_eq_one A hA k a ha'
    have hbp : b.1 = 1 := by
      rcases hb with rfl | hb'
      · rfl
      · exact hA b hb'
    simp [hap, hbp]

/-- Non-abelian bi-partially-ordered witness on `Equiv.Perm (Fin 3) × Multiplicative ℤ`:
exhibits non-commuting elements, finite positive open intervals, a subset `A ⊆ G⁺` of density
`1 / 2` satisfying `(1, x) ∩ A ≠ ∅` for all `J ∈ 𝒥, x ∈ J \ A`, and `A ^₀ 2 = insert 1 (posCone G)`
while `Set.univ ⊈ A ^₀ h` for every `h`. -/
theorem exists_biOrdered_permInt_witness :
    ∃ (ord : PartialOrder (Equiv.Perm (Fin 3) × Multiplicative ℤ)),
      @MulLeftMono (Equiv.Perm (Fin 3) × Multiplicative ℤ) _ ord.toLE ∧
      @MulRightMono (Equiv.Perm (Fin 3) × Multiplicative ℤ) _ ord.toLE ∧
      (∃ g₁ g₂ : Equiv.Perm (Fin 3) × Multiplicative ℤ, g₁ * g₂ ≠ g₂ * g₁) ∧
      (∀ x ∈ @Group.posCone _ _ ord.toLT,
        (@Set.Ioo _ ord.toPreorder (1 : Equiv.Perm (Fin 3) × Multiplicative ℤ) x).Finite) ∧
      ∃ A : Set (Equiv.Perm (Fin 3) × Multiplicative ℤ),
        A ⊆ @Group.posCone _ _ ord.toLT ∧
        (∀ J ∈ @Group.downwardFinitePosSubsets _ _ ord.toPreorder,
          ∀ x ∈ J \ A,
            (@Set.Ioo _ ord.toPreorder
              (1 : Equiv.Perm (Fin 3) × Multiplicative ℤ) x ∩ A).Nonempty) ∧
        Set.familyDensity (@Group.downwardFinitePosSubsets _ _ ord.toPreorder)
          A = 1 / 2 ∧
        Set.powWithOne A 2 = insert (1 : Equiv.Perm (Fin 3) × Multiplicative ℤ)
          (@Group.posCone _ _ ord.toLT) ∧
        ∀ h : ℕ, ¬ (Set.univ ⊆ Set.powWithOne A h) := by
  let instOrd := permIntPartialOrder
  let instHR := permInt_mulRightMono
  let A : Set (Equiv.Perm (Fin 3) × Multiplicative ℤ) :=
    {x | x.1 = 1 ∧ 0 < Multiplicative.toAdd x.2 ∧ Odd (Multiplicative.toAdd x.2)}
  let p₁ : Equiv.Perm (Fin 3) × Multiplicative ℤ := (1, Multiplicative.ofAdd (1 : ℤ))
  have hp₁_atom : p₁ ∈ Group.posAtoms (Equiv.Perm (Fin 3) × Multiplicative ℤ) := by
    rw [Group.mem_posAtoms]
    refine ⟨permInt_lt_iff.mpr ⟨rfl, by simp [p₁]⟩, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro y ⟨hy1, hy2⟩
    have h1 := permInt_lt_iff.mp hy1
    have h2 := permInt_lt_iff.mp hy2
    simp only [Prod.snd_one, toAdd_one, p₁, toAdd_ofAdd] at h1 h2
    omega
  refine ⟨permIntPartialOrder, permInt_mulLeftMono, permInt_mulRightMono, ?_, ?_, A,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), fun heq ↦ ?_⟩
    have h0 := Equiv.Perm.ext_iff.mp (congrArg Prod.fst heq) 0
    simp only [Prod.fst_mul, Equiv.Perm.coe_mul, Function.comp_apply] at h0
    exact (by decide : (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 0) ≠
      (Equiv.swap (1 : Fin 3) 2) ((Equiv.swap (0 : Fin 3) 1) 0)) h0
  · intro x hx
    have hxlt := permInt_lt_iff.mp hx
    refine Set.finite_coe_iff.mp (@Finite.of_injective _ _
      (Set.finite_Ioo (0 : ℤ) (Multiplicative.toAdd x.2)).to_subtype
      (fun u : Set.Ioo (1 : Equiv.Perm (Fin 3) × Multiplicative ℤ) x ↦
        ⟨Multiplicative.toAdd u.1.2, ?_⟩) ?_)
    · have h1 := permInt_lt_iff.mp u.2.1
      have h2 := permInt_lt_iff.mp u.2.2
      exact ⟨by simpa using h1.2, h2.2⟩
    · intro u v hEq
      have hu1 := (permInt_lt_iff.mp u.2.1).1
      have hv1 := (permInt_lt_iff.mp v.2.1).1
      apply Subtype.ext
      exact Prod.ext (hu1.symm.trans hv1)
        (Multiplicative.toAdd.injective (Subtype.ext_iff.mp hEq))
  · intro x hx
    exact permInt_lt_iff.mpr ⟨hx.1.symm, by simpa using hx.2.1⟩
  · intro J hJ x ⟨hxJ, hxA⟩
    have hxpos := permInt_lt_iff.mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hxJ)
    have hx1 : x.1 = 1 := hxpos.1.symm
    have hxpos_m : 0 < Multiplicative.toAdd x.2 := by simpa using hxpos.2
    have hevn : ¬ Odd (Multiplicative.toAdd x.2) := fun hodd ↦ hxA ⟨hx1, hxpos_m, hodd⟩
    have hm2 : 2 ≤ Multiplicative.toAdd x.2 := by
      by_contra hlt
      exact hevn (show Multiplicative.toAdd x.2 = 1 by omega ▸ odd_one)
    refine ⟨p₁, ⟨permInt_lt_iff.mpr ⟨rfl, by simp [p₁]⟩,
      permInt_lt_iff.mpr ⟨hx1.symm, by simp [p₁]; omega⟩⟩, rfl, by simp [p₁]⟩
  · have h𝒥ne :
        (Group.downwardFinitePosSubsets (Equiv.Perm (Fin 3) × Multiplicative ℤ)).Nonempty :=
      ⟨{p₁}, singleton_mem_downwardFinitePosSubsets_iff.mpr hp₁_atom⟩
    apply le_antisymm
    · let p₂ : Equiv.Perm (Fin 3) × Multiplicative ℤ := (1, Multiplicative.ofAdd (2 : ℤ))
      have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
        have hm := congrArg (fun x : Equiv.Perm (Fin 3) × Multiplicative ℤ ↦
          Multiplicative.toAdd x.2) h
        simp only [p₁, p₂, toAdd_ofAdd] at hm
        omega
      have hJ₀ : ({p₁, p₂} : Set (Equiv.Perm (Fin 3) × Multiplicative ℤ)) ∈
          Group.downwardFinitePosSubsets (Equiv.Perm (Fin 3) × Multiplicative ℤ) := by
        refine ⟨(Set.finite_singleton _).insert _, ⟨p₁, Set.mem_insert _ _⟩, ?_, ?_⟩
        · rintro x (rfl | rfl)
          · exact (mem_posAtoms _).mp hp₁_atom |>.1
          · exact permInt_lt_iff.mpr ⟨rfl, by simp [p₂]⟩
        · rintro x (rfl | rfl) y ⟨hy1, hy2⟩
          · have he := (mem_posAtoms _).mp hp₁_atom |>.2
            have hmem : y ∈ Set.Ioo (1 : Equiv.Perm (Fin 3) × Multiplicative ℤ) p₁ := ⟨hy1, hy2⟩
            rw [he] at hmem
            exact False.elim (Set.notMem_empty _ hmem)
          · have h1 := permInt_lt_iff.mp hy1
            have h2 := permInt_lt_iff.mp hy2
            simp only [Prod.snd_one, toAdd_one, p₂, toAdd_ofAdd] at h1 h2
            refine Or.inl (Prod.ext h1.1.symm ?_)
            apply Multiplicative.toAdd.injective
            simp only [p₁, toAdd_ofAdd]
            omega
      have hdiv := Set.familyDensity_le_div (A := A) hJ₀
      have hAJ₀ : A ∩ {p₁, p₂} = {p₁} := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, A]
        constructor
        · rintro ⟨⟨_, _, hodd⟩, rfl | rfl⟩
          · rfl
          · exact absurd hodd (by norm_num [p₂])
        · rintro rfl
          exact ⟨⟨rfl, by norm_num [p₁]⟩, Or.inl rfl⟩
      rw [hAJ₀, Set.ncard_singleton, Set.ncard_pair hp₁₂] at hdiv
      simpa using hdiv
    · rw [Set.le_familyDensity_iff h𝒥ne]
      intro J hJ
      obtain ⟨hJfin, hJne⟩ := Group.finite_nonempty_of_mem_downwardFinitePosSubsets hJ
      have hJpos : (0 : ℝ) < (J.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hJfin).mpr hJne)
      rw [le_div_iff₀ hJpos]
      have hinj : (J \ A).ncard ≤ (A ∩ J).ncard := by
        refine Set.ncard_le_ncard_of_injOn
          (fun x ↦ (1, Multiplicative.ofAdd (Multiplicative.toAdd x.2 - 1)))
          (fun x ⟨hxJ, hxA⟩ ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (hJfin.inter_of_right A)
        · have hxpos := permInt_lt_iff.mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hxJ)
          have hx1 : x.1 = 1 := hxpos.1.symm
          have hxm : 0 < Multiplicative.toAdd x.2 := by simpa using hxpos.2
          have hevn : ¬ Odd (Multiplicative.toAdd x.2) := fun hodd ↦ hxA ⟨hx1, hxm, hodd⟩
          have hx2 : 2 ≤ Multiplicative.toAdd x.2 := by
            by_contra hlt
            exact hevn (show Multiplicative.toAdd x.2 = 1 by omega ▸ odd_one)
          have hk1 : (1 : Equiv.Perm (Fin 3) × Multiplicative ℤ) <
              (1, Multiplicative.ofAdd (Multiplicative.toAdd x.2 - 1)) :=
            permInt_lt_iff.mpr ⟨rfl, by simp; omega⟩
          have hkx : (1, Multiplicative.ofAdd (Multiplicative.toAdd x.2 - 1)) < x :=
            permInt_lt_iff.mpr ⟨hx1.symm, by simp⟩
          exact ⟨⟨rfl, by simp; omega, by
              simpa using (Int.not_odd_iff_even.mp hevn).sub_odd odd_one⟩,
            Ioo_subset_of_mem_downwardFinitePosSubsets hJ hxJ ⟨hk1, hkx⟩⟩
        · have hp₁ := (permInt_lt_iff.mp
            (subset_posCone_of_mem_downwardFinitePosSubsets hJ hx₁.1)).1
          have hp₂ := (permInt_lt_iff.mp
            (subset_posCone_of_mem_downwardFinitePosSubsets hJ hx₂.1)).1
          have hm := congrArg (fun x : Equiv.Perm (Fin 3) × Multiplicative ℤ ↦
            Multiplicative.toAdd x.2) heq
          dsimp only at hm
          simp only [toAdd_ofAdd] at hm
          exact Prod.ext (hp₁.symm.trans hp₂) (Multiplicative.toAdd.injective (by omega))
      have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard J A hJfin
      rw [Set.inter_comm J A] at hsplit
      have hle : J.ncard ≤ 2 * (A ∩ J).ncard := by omega
      have hleR : (J.ncard : ℝ) ≤ 2 * ((A ∩ J).ncard : ℝ) := by exact_mod_cast hle
      linarith
  · ext x
    rw [Set.powWithOne_two, Set.mem_mulWithOne]
    constructor
    · rintro ⟨a, rfl | ha, b, rfl | hb, rfl⟩
      · simp
      · exact Or.inr (permInt_lt_iff.mpr ⟨hb.1.symm, by simpa using hb.2.1⟩)
      · exact Or.inr (permInt_lt_iff.mpr ⟨ha.1.symm, by simpa using ha.2.1⟩)
      · exact Or.inr (Group.mul_mem_posCone_of_mulRightMono
          (permInt_lt_iff.mpr ⟨ha.1.symm, by simpa using ha.2.1⟩)
          (permInt_lt_iff.mpr ⟨hb.1.symm, by simpa using hb.2.1⟩))
    · rintro (rfl | hx)
      · exact ⟨1, Set.mem_insert 1 A, 1, Set.mem_insert 1 A, mul_one 1⟩
      · obtain ⟨hp, hm⟩ := permInt_lt_iff.mp hx
        have hp' : x.1 = 1 := hp.symm
        have hmpos : 0 < Multiplicative.toAdd x.2 := by simpa using hm
        by_cases hodd : Odd (Multiplicative.toAdd x.2)
        · exact ⟨x, Set.mem_insert_of_mem 1 ⟨hp', hmpos, hodd⟩, 1, Set.mem_insert 1 A, mul_one x⟩
        · have hm2 : 2 ≤ Multiplicative.toAdd x.2 := by
            by_contra hlt
            exact hodd (show Multiplicative.toAdd x.2 = 1 by omega ▸ odd_one)
          refine ⟨(1, Multiplicative.ofAdd (Multiplicative.toAdd x.2 - 1)),
            Set.mem_insert_of_mem 1 ⟨rfl, by simp; omega,
              by simpa using (Int.not_odd_iff_even.mp hodd).sub_odd odd_one⟩,
            p₁, Set.mem_insert_of_mem 1 ⟨rfl, by norm_num [p₁]⟩, ?_⟩
          refine Prod.ext (by simp [hp', p₁]) (Multiplicative.toAdd.injective ?_)
          simp [p₁]
  · intro h hsub
    have hmem : (Equiv.swap 0 1, (1 : Multiplicative ℤ)) ∈ Set.powWithOne A h :=
      hsub (Set.mem_univ _)
    have hbad := permInt_powWithOne_fst_eq_one A (fun _ hx ↦ hx.1) h (Equiv.swap 0 1, 1) hmem
    have h0 := Equiv.Perm.ext_iff.mp hbad 0
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h0
    exact absurd h0 (by decide)

end PermIntWitness

end Group

namespace AddGroup

section LatticeWitness

/-- Elements of `AddGroup.posCone (Fin n → ℤ)` whose coordinate sum is odd. -/
def oddCoordSumSet (n : ℕ) : Set (Fin n → ℤ) :=
  {x : Fin n → ℤ | x ∈ posCone (Fin n → ℤ) ∧ Odd (∑ i : Fin n, x i)}

/-- Definitional unfolding of `AddGroup.oddCoordSumSet`. -/
theorem oddCoordSumSet_def (n : ℕ) :
    oddCoordSumSet n = {x : Fin n → ℤ | x ∈ posCone (Fin n → ℤ) ∧ Odd (∑ i : Fin n, x i)} :=
  rfl

/-- Membership in `AddGroup.oddCoordSumSet n`. -/
@[simp, grind =]
theorem mem_oddCoordSumSet {n : ℕ} {x : Fin n → ℤ} :
    x ∈ oddCoordSumSet n ↔ x ∈ posCone (Fin n → ℤ) ∧ Odd (∑ i : Fin n, x i) :=
  Iff.rfl

/-- Concrete lattice witness for `0 < n`: `AddGroup.oddCoordSumSet n ⊆ posCone (Fin n → ℤ)` has
`1 / (n + 1) ≤ σ_𝒥(A) ≤ 1 / 2` and forms a basis of order `2` for
`insert 0 (posCone (Fin n → ℤ))`. -/
theorem oddCoordSumSet_pos_density_lt_one {n : ℕ} (hn : 0 < n) :
    oddCoordSumSet n ⊆ posCone (Fin n → ℤ) ∧
      (1 : ℝ) / (n + 1 : ℝ) ≤
        Set.familyDensity (downwardFinitePosSubsets (Fin n → ℤ)) (oddCoordSumSet n) ∧
      Set.familyDensity (downwardFinitePosSubsets (Fin n → ℤ)) (oddCoordSumSet n) ≤ 1 / 2 ∧
      Set.nsmulWithZero (oddCoordSumSet n) 2 = insert (0 : Fin n → ℤ) (posCone (Fin n → ℤ)) := by
  let A := oddCoordSumSet n
  let e₀ : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  have heAtom : e₀ ∈ posAtoms (Fin n → ℤ) := by
    rw [posAtoms_pi_int_eq_range_single]
    exact ⟨⟨0, hn⟩, rfl⟩
  have h𝒥ne : (downwardFinitePosSubsets (Fin n → ℤ)).Nonempty :=
    ⟨{e₀}, singleton_mem_downwardFinitePosSubsets_iff.mpr heAtom⟩
  refine ⟨fun _ h ↦ h.1, ?_, ?_, ?_⟩
  · rw [Set.le_familyDensity_iff h𝒥ne]
    intro J hJ
    obtain ⟨hJfin, hJne⟩ := finite_nonempty_of_mem_downwardFinitePosSubsets hJ
    have hJpos : (0 : ℝ) < (J.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hJfin).mpr hJne)
    rw [div_le_div_iff₀ (by positivity) hJpos, one_mul]
    let S : Fin n → Set (Fin n → ℤ) := fun i ↦ {x ∈ J \ A | 0 < x i}
    have hS_le : ∀ i : Fin n, (S i).ncard ≤ (A ∩ J).ncard := by
      intro i
      refine Set.ncard_le_ncard_of_injOn (fun x ↦ x - Pi.single i 1) (fun x ⟨hxJ, hxi⟩ ↦ ?_)
        (fun _ _ _ _ heq ↦ sub_left_injective heq) (hJfin.inter_of_right A)
      have hxpos : (0 : Fin n → ℤ) < x :=
        (mem_posCone (Fin n → ℤ)).mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hxJ.1)
      have he_le : Pi.single i (1 : ℤ) ≤ x := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using Int.add_one_le_of_lt hxi
        · simpa [hji] using hxpos.le j
      have heiAtom : Pi.single i (1 : ℤ) ∈ posAtoms (Fin n → ℤ) := by
        rw [posAtoms_pi_int_eq_range_single]
        exact ⟨i, rfl⟩
      have heiPos : Pi.single i (1 : ℤ) ∈ posCone (Fin n → ℤ) :=
        posAtoms_subset_posCone (Fin n → ℤ) heiAtom
      have heA : Pi.single i (1 : ℤ) ∈ A := by
        refine ⟨heiPos, ?_⟩
        rw [Fintype.sum_pi_single']
        exact odd_one
      have hne : x - Pi.single i 1 ≠ 0 := fun h0 ↦ hxJ.2 (sub_eq_zero.mp h0 ▸ heA)
      have hpos' : (0 : Fin n → ℤ) < x - Pi.single i 1 :=
        lt_of_le_of_ne (sub_nonneg.mpr he_le) hne.symm
      have hlt : x - Pi.single i 1 < x := sub_lt_self x ((mem_posCone (Fin n → ℤ)).mp heiPos)
      have hevn : ¬ Odd (∑ j : Fin n, x j) := fun hodd ↦ hxJ.2 ⟨hxpos, hodd⟩
      refine ⟨⟨hpos', ?_⟩, Ioo_subset_of_mem_downwardFinitePosSubsets hJ hxJ.1 ⟨hpos', hlt⟩⟩
      have hsum_sub :
          (∑ j : Fin n, (x - (Pi.single i (1 : ℤ) : Fin n → ℤ)) j) = (∑ j : Fin n, x j) - 1 := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, Fintype.sum_pi_single']
      rw [hsum_sub]
      exact (Int.not_odd_iff_even.mp hevn).sub_odd odd_one
    have hcov : J \ A ⊆ ⋃ i : Fin n, S i := by
      intro x hx
      have hxpos : (0 : Fin n → ℤ) < x :=
        (mem_posCone (Fin n → ℤ)).mp (subset_posCone_of_mem_downwardFinitePosSubsets hJ hx.1)
      obtain ⟨i, hxi⟩ : ∃ i : Fin n, 0 < x i := by
        by_contra hnone
        push Not at hnone
        exact hxpos.not_ge fun i ↦ hnone i
      exact Set.mem_iUnion.mpr ⟨i, hx, hxi⟩
    have hunion_le : ∀ s : Finset (Fin n), (⋃ i ∈ s, S i).ncard ≤ s.card * (A ∩ J).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul,
          add_comm (s.card * _)]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hS_le a) ih)
    have hdiff_le : (J \ A).ncard ≤ n * (A ∩ J).ncard := by
      have h1 : (J \ A).ncard ≤ (⋃ i ∈ Finset.univ, S i).ncard :=
        Set.ncard_le_ncard (fun x hx ↦ by simpa using hcov hx)
          (hJfin.sdiff.subset (Set.iUnion₂_subset fun _ _ _ h ↦ h.1))
      have h2 := hunion_le Finset.univ
      simpa using h1.trans h2
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard J A hJfin
    rw [Set.inter_comm J A] at hsplit
    have hJle : J.ncard ≤ (oddCoordSumSet n ∩ J).ncard * (n + 1) := by nlinarith
    exact_mod_cast hJle
  · let J₀ : Set (Fin n → ℤ) := {e₀, 2 • e₀}
    have he₀_pos : (0 : Fin n → ℤ) < e₀ := (mem_posAtoms _).mp heAtom |>.1
    have h2e₀_pos : (0 : Fin n → ℤ) < 2 • e₀ := by
      rw [two_nsmul]
      exact (mem_posCone _).mp (add_mem_posCone_of_addRightMono
        ((mem_posCone _).mpr he₀_pos) ((mem_posCone _).mpr he₀_pos))
    have hne : e₀ ≠ 2 • e₀ := fun heq ↦ by
      have h0 := congrFun heq ⟨0, hn⟩
      simp [e₀] at h0
    have hJ₀ : J₀ ∈ downwardFinitePosSubsets (Fin n → ℤ) := by
      refine ⟨(Set.finite_singleton _).insert _, ⟨e₀, Set.mem_insert _ _⟩, ?_, ?_⟩
      · rintro x (rfl | rfl) <;> assumption
      · rintro x (rfl | rfl) y ⟨hy0, hyx⟩
        · have heq := (mem_posAtoms _).mp heAtom |>.2
          have hmem : y ∈ Set.Ioo (0 : Fin n → ℤ) e₀ := ⟨hy0, hyx⟩
          rw [heq] at hmem
          exact False.elim (Set.notMem_empty _ hmem)
        · have hy_le : ∀ j, j ≠ ⟨0, hn⟩ → y j = 0 := fun j hj ↦ by
            have h1 : 0 ≤ y j := hy0.le j
            have h2 : y j ≤ 0 := by simpa [e₀, hj] using hyx.le j
            exact le_antisymm h2 h1
          have hy0_bd : 0 ≤ y ⟨0, hn⟩ ∧ y ⟨0, hn⟩ ≤ 2 :=
            ⟨hy0.le ⟨0, hn⟩, by simpa [e₀] using hyx.le ⟨0, hn⟩⟩
          have hy0_eq : y ⟨0, hn⟩ = 1 := by
            by_contra hne1
            rcases (by omega : y ⟨0, hn⟩ = 0 ∨ y ⟨0, hn⟩ = 2) with h0 | h2
            · apply hy0.ne'
              ext j
              by_cases hj : j = ⟨0, hn⟩
              · subst hj; exact h0
              · exact hy_le j hj
            · apply hyx.ne
              ext j
              by_cases hj : j = ⟨0, hn⟩
              · subst hj; simpa [e₀] using h2
              · simpa [e₀, hj] using hy_le j hj
          refine Or.inl ?_
          ext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj; simpa [e₀] using hy0_eq
          · simpa [e₀, hj] using hy_le j hj
    have hdiv := Set.familyDensity_le_div (A := A) hJ₀
    have hAJ₀ : A ∩ J₀ = {e₀} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, A, J₀,
        mem_oddCoordSumSet]
      constructor
      · rintro ⟨⟨_, hodd⟩, rfl | rfl⟩
        · rfl
        · exfalso
          rw [two_nsmul] at hodd
          simp only [Pi.add_apply, Finset.sum_add_distrib] at hodd
          have hsum : ∑ i : Fin n, e₀ i = 1 :=
            Fintype.sum_pi_single' (⟨0, hn⟩ : Fin n) (1 : ℤ)
          rw [hsum] at hodd
          exact absurd hodd (by decide)
      · rintro rfl
        refine ⟨⟨he₀_pos, ?_⟩, Or.inl rfl⟩
        rw [show ∑ i : Fin n, e₀ i = 1 from
          Fintype.sum_pi_single' (⟨0, hn⟩ : Fin n) (1 : ℤ)]
        exact odd_one
    rw [hAJ₀, Set.ncard_singleton, Set.ncard_pair hne] at hdiv
    simpa using hdiv
  · ext x
    rw [Set.nsmulWithZero_two, Set.mem_addWithZero]
    constructor
    · rintro ⟨a, rfl | ha, b, rfl | hb, rfl⟩
      · simp
      · simpa using Or.inr hb.1
      · simpa using Or.inr ha.1
      · exact Or.inr (add_mem_posCone_of_addRightMono ha.1 hb.1)
    · rintro (rfl | hxpos)
      · exact ⟨0, Set.mem_insert 0 A, 0, Set.mem_insert 0 A, zero_add 0⟩
      · have hxpos' : (0 : Fin n → ℤ) < x := (mem_posCone (Fin n → ℤ)).mp hxpos
        by_cases hodd : Odd (∑ i : Fin n, x i)
        · exact ⟨x, Set.mem_insert_of_mem 0 ⟨hxpos, hodd⟩, 0, Set.mem_insert 0 A, add_zero x⟩
        · obtain ⟨i, hxi⟩ : ∃ i : Fin n, 0 < x i := by
            by_contra hnone; push Not at hnone; exact hxpos'.not_ge fun i ↦ hnone i
          let ei : Fin n → ℤ := Pi.single i 1
          have heiAtom : ei ∈ posAtoms (Fin n → ℤ) := by
            rw [posAtoms_pi_int_eq_range_single]; exact ⟨i, rfl⟩
          have heiA : ei ∈ A :=
            ⟨(mem_posAtoms _).mp heiAtom |>.1,
              by rw [show ∑ j : Fin n, ei j = 1 from Fintype.sum_pi_single' i 1]; exact odd_one⟩
          have hle : ei ≤ x := fun j ↦ by
            by_cases hji : j = i
            · subst hji; simpa [ei] using Int.add_one_le_of_lt hxi
            · simpa [ei, hji] using hxpos'.le j
          have hne : x - ei ≠ 0 := fun h0 ↦ hodd (by
            have : x = ei := sub_eq_zero.mp h0
            rw [this, show ∑ j : Fin n, ei j = 1 from Fintype.sum_pi_single' i 1]
            exact odd_one)
          have hypos : (0 : Fin n → ℤ) < x - ei := lt_of_le_of_ne (sub_nonneg.mpr hle) hne.symm
          have hyodd : Odd (∑ j : Fin n, (x - ei) j) := by
            rw [show (∑ j : Fin n, (x - ei) j) = (∑ j : Fin n, x j) - 1 from by
              simp only [Pi.sub_apply, Finset.sum_sub_distrib, ei, Fintype.sum_pi_single']]
            exact (Int.not_odd_iff_even.mp hodd).sub_odd odd_one
          exact ⟨x - ei, Set.mem_insert_of_mem 0 ⟨hypos, hyodd⟩, ei, Set.mem_insert_of_mem 0 heiA,
            sub_add_cancel x ei⟩

end LatticeWitness

end AddGroup

namespace Group

section LexRatIntWitness

private lemma lexRatInt_lt_iff {a b : Multiplicative (ℚ ×ₗ ℤ)} :
    a < b ↔ (ofLex (Multiplicative.toAdd a)).1 < (ofLex (Multiplicative.toAdd b)).1 ∨
      (ofLex (Multiplicative.toAdd a)).1 = (ofLex (Multiplicative.toAdd b)).1 ∧
        (ofLex (Multiplicative.toAdd a)).2 < (ofLex (Multiplicative.toAdd b)).2 := by
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]

private lemma lexRatInt_one_lt_iff {a : Multiplicative (ℚ ×ₗ ℤ)} :
    (1 : Multiplicative (ℚ ×ₗ ℤ)) < a ↔
      (0 : ℚ) < (ofLex (Multiplicative.toAdd a)).1 ∨
        (ofLex (Multiplicative.toAdd a)).1 = 0 ∧
          (0 : ℤ) < (ofLex (Multiplicative.toAdd a)).2 := by
  rw [lexRatInt_lt_iff, toAdd_one, ofLex_zero, Prod.fst_zero, Prod.snd_zero,
    eq_comm (a := (0 : ℚ))]

private lemma lexRatInt_powWithOne_fst_zero (A : Set (Multiplicative (ℚ ×ₗ ℤ)))
    (hA : ∀ x ∈ A, (ofLex (Multiplicative.toAdd x)).1 = 0) :
    ∀ k : ℕ, ∀ x ∈ Set.powWithOne A k, (ofLex (Multiplicative.toAdd x)).1 = 0
  | 0, _, hx => by
    rw [Set.powWithOne_zero, Set.mem_singleton_iff] at hx
    subst hx
    simp
  | k + 1, _, hx => by
    rw [Set.powWithOne_succ, Set.mem_mulWithOne] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    have ha0 : (ofLex (Multiplicative.toAdd a)).1 = 0 := by
      rcases ha with rfl | ha'
      · simp
      · exact lexRatInt_powWithOne_fst_zero A hA k a ha'
    have hb0 : (ofLex (Multiplicative.toAdd b)).1 = 0 := by
      rcases hb with rfl | hb'
      · simp
      · exact hA b hb'
    simp [ha0, hb0]

/-- Interval-finiteness sharpness witness on the linearly ordered abelian group
`Multiplicative (ℚ ×ₗ ℤ)`: exhibits a nonempty subset `A ⊆ posCone _` satisfying
`σ_𝒥(A) = 1 / 2` and nonempty finite `(1, x) ∩ A` for all `J ∈ 𝒥` and `x ∈ J \ A`, yet
`insert 1 (posCone _) ⊈ A ^₀ h` (and `Set.univ ⊈ A ^₀ h`) for every `h`, showing that the
basis theorem requires `∀ x ∈ posCone G, (Set.Ioo 1 x).Finite`. -/
theorem exists_multiplicative_lexRatInt_pos_density_not_basis :
    ∃ A : Set (Multiplicative (ℚ ×ₗ ℤ)),
      A.Nonempty ∧
      A ⊆ Group.posCone (Multiplicative (ℚ ×ₗ ℤ)) ∧
      (∀ J ∈ Group.downwardFinitePosSubsets (Multiplicative (ℚ ×ₗ ℤ)), ∀ x ∈ J \ A,
        (Set.Ioo (1 : Multiplicative (ℚ ×ₗ ℤ)) x ∩ A).Nonempty ∧
        (Set.Ioo (1 : Multiplicative (ℚ ×ₗ ℤ)) x ∩ A).Finite) ∧
      Set.familyDensity (Group.downwardFinitePosSubsets (Multiplicative (ℚ ×ₗ ℤ))) A = 1 / 2 ∧
      (∀ h : ℕ, ¬ (insert (1 : Multiplicative (ℚ ×ₗ ℤ))
          (Group.posCone (Multiplicative (ℚ ×ₗ ℤ))) ⊆ Set.powWithOne A h)) ∧
      ∀ h : ℕ, ¬ (Set.univ ⊆ Set.powWithOne A h) := by
  let G := Multiplicative (ℚ ×ₗ ℤ)
  let A : Set G :=
    {g : G | (ofLex (Multiplicative.toAdd g)).1 = 0 ∧
      0 < (ofLex (Multiplicative.toAdd g)).2 ∧ Odd (ofLex (Multiplicative.toAdd g)).2}
  have hmem_zero_coord : ∀ {J : Set G}, J ∈ Group.downwardFinitePosSubsets G →
      ∀ x ∈ J, (ofLex (Multiplicative.toAdd x)).1 = 0 ∧
        0 < (ofLex (Multiplicative.toAdd x)).2 := by
    intro J hJ x hx
    have hxpos : (1 : G) < x := subset_posCone_of_mem_downwardFinitePosSubsets hJ hx
    rcases lexRatInt_one_lt_iff.mp hxpos with hq | ⟨hq0, hm⟩
    · exfalso
      let y : ℕ → G := fun k ↦ Multiplicative.ofAdd
        (toLex ((ofLex (Multiplicative.toAdd x)).1 / ((k : ℚ) + 2), (0 : ℤ)))
      have hy_inj : Function.Injective y := fun k₁ k₂ heq ↦ by
        have hv1 := congrArg (fun g : G ↦ (ofLex (Multiplicative.toAdd g)).1) heq
        have hv2 : (ofLex (Multiplicative.toAdd x)).1 / ((k₁ : ℚ) + 2) =
            (ofLex (Multiplicative.toAdd x)).1 / ((k₂ : ℚ) + 2) := by simpa [y] using hv1
        have hinv : ((k₁ : ℚ) + 2)⁻¹ = ((k₂ : ℚ) + 2)⁻¹ :=
          mul_left_cancel₀ (ne_of_gt hq) (by simpa [div_eq_mul_inv] using hv2)
        have hden : ((k₁ : ℚ) + 2) = ((k₂ : ℚ) + 2) := inv_injective hinv
        exact_mod_cast add_right_cancel hden
      have hy_sub : Set.range y ⊆ J := by
        rintro _ ⟨k, rfl⟩
        refine Ioo_subset_of_mem_downwardFinitePosSubsets hJ hx ⟨?_, ?_⟩
        · exact lexRatInt_one_lt_iff.mpr (Or.inl (div_pos hq (by positivity)))
        · refine lexRatInt_lt_iff.mpr (Or.inl ?_)
          change (ofLex (Multiplicative.toAdd x)).1 / ((k : ℚ) + 2) <
            (ofLex (Multiplicative.toAdd x)).1
          have hk1 : (1 : ℚ) < (k : ℚ) + 2 := by linarith [Nat.cast_nonneg (α := ℚ) k]
          exact div_lt_self hq hk1
      exact (Set.infinite_range_of_injective hy_inj).not_finite
        ((finite_of_mem_downwardFinitePosSubsets hJ).subset hy_sub)
    · exact ⟨hq0, hm⟩
  have hp₁_atom : Multiplicative.ofAdd (toLex ((0 : ℚ), (1 : ℤ))) ∈ Group.posAtoms G := by
    rw [Group.mem_posAtoms]
    refine ⟨lexRatInt_one_lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩),
      Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    rcases lexRatInt_one_lt_iff.mp hy1 with hq | ⟨hq0, hm0⟩ <;>
      rcases lexRatInt_lt_iff.mp hy2 with hq' | ⟨hq1, hm1⟩
    · simp only [toAdd_ofAdd, ofLex_toLex] at hq'; linarith
    · rw [hq1] at hq; simp only [toAdd_ofAdd, ofLex_toLex] at hq; linarith
    · exact absurd hq' (by simp [hq0])
    · simp only [toAdd_ofAdd, ofLex_toLex] at hm1; omega
  have hnot_basis : ∀ h : ℕ,
      ¬ (insert (1 : G) (Group.posCone G) ⊆ Set.powWithOne A h) := by
    intro h hsub
    have hmem : Multiplicative.ofAdd (toLex ((1 : ℚ), (0 : ℤ))) ∈ Set.powWithOne A h :=
      hsub (Or.inr (lexRatInt_one_lt_iff.mpr (Or.inl zero_lt_one)))
    have hbad := lexRatInt_powWithOne_fst_zero A (fun _ hx ↦ hx.1) h _ hmem
    norm_num at hbad
  refine ⟨A, ?_, ?_, ?_, ?_, hnot_basis,
    fun h hsub ↦ hnot_basis h ((Set.subset_univ _).trans hsub)⟩
  · exact ⟨Multiplicative.ofAdd (toLex ((0 : ℚ), (1 : ℤ))), rfl, zero_lt_one, odd_one⟩
  · intro g hg
    exact lexRatInt_one_lt_iff.mpr (Or.inr ⟨hg.1, hg.2.1⟩)
  · intro J hJ x ⟨hxJ, hxA⟩
    obtain ⟨hq0, hmpos⟩ := hmem_zero_coord hJ x hxJ
    have hevn : ¬ Odd (ofLex (Multiplicative.toAdd x)).2 := fun hodd ↦ hxA ⟨hq0, hmpos, hodd⟩
    have hm2 : 2 ≤ (ofLex (Multiplicative.toAdd x)).2 := by
      by_contra hlt
      exact hevn (show (ofLex (Multiplicative.toAdd x)).2 = 1 by omega ▸ odd_one)
    refine ⟨⟨Multiplicative.ofAdd (toLex ((0 : ℚ), (1 : ℤ))), ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact lexRatInt_one_lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩)
    · exact lexRatInt_lt_iff.mpr (Or.inr ⟨hq0.symm, by simp only [toAdd_ofAdd, ofLex_toLex]; omega⟩)
    · exact ⟨rfl, zero_lt_one, odd_one⟩
    · refine Set.finite_coe_iff.mp (@Finite.of_injective _ _
        (Set.finite_Ioo (0 : ℤ) (ofLex (Multiplicative.toAdd x)).2).to_subtype
        (fun a : ↑(Set.Ioo (1 : G) x ∩ A) ↦
          ⟨(ofLex (Multiplicative.toAdd a.1)).2, a.2.2.2.1, ?_⟩) ?_)
      · rcases lexRatInt_lt_iff.mp a.2.1.2 with hq | ⟨_, hm⟩
        · simp [a.2.2.1, hq0] at hq
        · exact hm
      · intro a b heq
        apply Subtype.ext
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        exact Prod.ext (a.2.2.1.trans b.2.2.1.symm) (Subtype.ext_iff.mp heq)
  · have h𝒥ne : (Group.downwardFinitePosSubsets G).Nonempty :=
      ⟨{Multiplicative.ofAdd (toLex ((0 : ℚ), (1 : ℤ)))},
        singleton_mem_downwardFinitePosSubsets_iff.mpr hp₁_atom⟩
    apply le_antisymm
    · let p₁ : G := Multiplicative.ofAdd (toLex ((0 : ℚ), (1 : ℤ)))
      let p₂ : G := Multiplicative.ofAdd (toLex ((0 : ℚ), (2 : ℤ)))
      have hJ₀ : ({p₁, p₂} : Set G) ∈ Group.downwardFinitePosSubsets G := by
        refine ⟨(Set.finite_singleton _).insert _, ⟨p₁, Set.mem_insert _ _⟩, ?_, ?_⟩
        · rintro x (rfl | rfl)
          · exact (mem_posAtoms _).mp hp₁_atom |>.1
          · exact lexRatInt_one_lt_iff.mpr (Or.inr ⟨rfl, by decide⟩)
        · rintro x (rfl | rfl) y ⟨hy1, hy2⟩
          · have he := (mem_posAtoms _).mp hp₁_atom |>.2
            have hmem : y ∈ Set.Ioo (1 : G) p₁ := ⟨hy1, hy2⟩
            rw [he] at hmem
            exact False.elim (Set.notMem_empty _ hmem)
          · rcases lexRatInt_one_lt_iff.mp hy1 with hq | ⟨hq0, hm0⟩ <;>
              rcases lexRatInt_lt_iff.mp hy2 with hq' | ⟨hq2, hm2⟩
            · simp only [p₂, toAdd_ofAdd, ofLex_toLex] at hq'; linarith
            · rw [hq2] at hq; simp only [p₂, toAdd_ofAdd, ofLex_toLex] at hq; linarith
            · exact absurd hq' (by simp [hq0, p₂])
            · simp only [p₂, toAdd_ofAdd, ofLex_toLex] at hm2
              have hm_eq : (ofLex (Multiplicative.toAdd y)).2 = 1 := by omega
              refine Or.inl (Multiplicative.toAdd.injective (ofLex.injective ?_))
              exact Prod.ext hq0 hm_eq
      have hdiv := Set.familyDensity_le_div (A := A) hJ₀
      have hne12 : p₁ ≠ p₂ := fun h ↦ by
        have hm := congrArg (fun g : G ↦ (ofLex (Multiplicative.toAdd g)).2) h
        revert hm; simp [p₁, p₂]
      have hAJ₀ : A ∩ {p₁, p₂} = {p₁} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨_, _, hodd⟩, rfl | rfl⟩
          · rfl
          · exact absurd hodd (by simp [p₂])
        · rintro rfl; exact ⟨⟨rfl, zero_lt_one, odd_one⟩, Or.inl rfl⟩
      rw [hAJ₀, Set.ncard_singleton, Set.ncard_pair hne12] at hdiv
      simpa using hdiv
    · rw [Set.le_familyDensity_iff h𝒥ne]
      intro J hJ
      obtain ⟨hJfin, hJne⟩ := Group.finite_nonempty_of_mem_downwardFinitePosSubsets hJ
      have hJpos : (0 : ℝ) < (J.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hJfin).mpr hJne)
      rw [le_div_iff₀ hJpos]
      have hinj : (J \ A).ncard ≤ (A ∩ J).ncard := by
        refine Set.ncard_le_ncard_of_injOn
          (fun x ↦ Multiplicative.ofAdd (toLex ((0 : ℚ), (ofLex (Multiplicative.toAdd x)).2 - 1)))
          (fun x ⟨hxJ, hxA⟩ ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (hJfin.inter_of_right A)
        · obtain ⟨hq0, hmpos⟩ := hmem_zero_coord hJ x hxJ
          have hevn : ¬ Odd (ofLex (Multiplicative.toAdd x)).2 := fun hodd ↦ hxA ⟨hq0, hmpos, hodd⟩
          have hm2 : 2 ≤ (ofLex (Multiplicative.toAdd x)).2 := by
            by_contra hlt
            exact hevn (show (ofLex (Multiplicative.toAdd x)).2 = 1 by omega ▸ odd_one)
          have hk1 : (1 : G) < Multiplicative.ofAdd
              (toLex ((0 : ℚ), (ofLex (Multiplicative.toAdd x)).2 - 1)) :=
            lexRatInt_one_lt_iff.mpr (Or.inr ⟨rfl, by simp only [toAdd_ofAdd, ofLex_toLex]; omega⟩)
          have hkx : Multiplicative.ofAdd
              (toLex ((0 : ℚ), (ofLex (Multiplicative.toAdd x)).2 - 1)) < x :=
            lexRatInt_lt_iff.mpr (Or.inr ⟨hq0.symm, by simp only [toAdd_ofAdd, ofLex_toLex]; omega⟩)
          exact ⟨⟨rfl, by simp only [toAdd_ofAdd, ofLex_toLex]; omega, by
              simp only [toAdd_ofAdd, ofLex_toLex]
              exact (Int.not_odd_iff_even.mp hevn).sub_odd odd_one⟩,
            Ioo_subset_of_mem_downwardFinitePosSubsets hJ hxJ ⟨hk1, hkx⟩⟩
        · obtain ⟨hq1, _⟩ := hmem_zero_coord hJ x₁ hx₁.1
          obtain ⟨hq2, _⟩ := hmem_zero_coord hJ x₂ hx₂.1
          have hm := congrArg (fun g : G ↦ (ofLex (Multiplicative.toAdd g)).2) heq
          dsimp only at hm
          simp only [toAdd_ofAdd, ofLex_toLex] at hm
          apply Multiplicative.toAdd.injective
          apply ofLex.injective
          exact Prod.ext (hq1.trans hq2.symm) (by omega)
      have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard J A hJfin
      rw [Set.inter_comm J A] at hsplit
      have hle : J.ncard ≤ 2 * (A ∩ J).ncard := by omega
      have hleR : (J.ncard : ℝ) ≤ 2 * ((A ∩ J).ncard : ℝ) := by exact_mod_cast hle
      linarith

end LexRatIntWitness

end Group
