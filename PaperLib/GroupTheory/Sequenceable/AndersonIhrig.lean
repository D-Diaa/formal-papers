module

public import PaperLib.GroupTheory.Sequenceable.Basic

import PaperLib.GroupTheory.Sequenceable.AbelianInduction
import PaperLib.GroupTheory.Sequenceable.SmallGroups
import PaperLib.GroupTheory.Solvable.AndersonIhrig.StructureProof
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.QuotientRing

/-!
# The Anderson–Ihrig Solvable Binary Group Sequencing Theorem

Classification of sequenceability for finite solvable binary groups (Anderson–Ihrig, 1993): every
finite solvable group possessing a unique element of order $2$, except the quaternion group $Q_8$
(`QuaternionGroup 2`), is sequenceable.

1. **Solvability, binary structure, Gordon's necessity theorem, base cases, and hypothesis-sharpness
   witnesses**: solvability of all dicyclic / generalized quaternion groups `QuaternionGroup n` and
   dihedral groups `DihedralGroup n`, binary structure and $Q_8$-isomorphism characterization of
   `QuaternionGroup n` ($n \ge 1$), Gordon's necessity theorem (`IsSequenceable.isBinaryGroup`,
   `IsAddSequenceable.isAddBinaryGroup`) on nontrivial finite commutative groups together with
   trivial-group sharpness on `Multiplicative (ZMod 1)`, explicit sequencings on
   `Multiplicative (ZMod 4)` and the nonabelian dicyclic group `QuaternionGroup 3`
   ($\mathrm{Dic}_3$ of order $12$), and counterexamples showing that dropping any hypothesis
   (`¬ Nonempty (G ≃* QuaternionGroup 2)`, `IsBinaryGroup G`, or `[Finite G]`) falsifies the
   conclusion.
2. **The Anderson–Ihrig theorem and corollaries**:
   `Group.IsSolvable.isSequenceable_of_isBinaryGroup` together with its additive interface,
   Gordon's (1961) full `iff` characterization `CommGroup.isSequenceable_iff_isBinaryGroup` (and
   `AddCommGroup.isAddSequenceable_iff_isAddBinaryGroup`) for nontrivial finite commutative groups,
   the exact sequenceability criterion `n ≠ 2` for dicyclic groups `QuaternionGroup n` ($n \ge 1$),
   and sequenceability of `N × Multiplicative (ZMod (2 ^ l))` ($l \ge 1$) for finite solvable groups
   `N` of odd order.

## Main declarations

- `QuaternionGroup.isSolvable`, `DihedralGroup.isSolvable`, `QuaternionGroup.isBinaryGroup`,
  `QuaternionGroup.nonempty_mulEquiv_two_iff`.
- `IsSequenceable.isBinaryGroup`, `IsAddSequenceable.isAddBinaryGroup`,
  `isSequenceable_and_not_isBinaryGroup_multiplicative_zmod_one`: Gordon's necessity theorem and
  `[Nontrivial G]` sharpness witness.
- `isSequenceable_quaternionGroup_three`,
  `not_comm_and_isBinaryGroup_and_isSequenceable_quaternionGroup_three`,
  `isBinaryGroup_and_isSequenceable_multiplicative_zmod_four`: base-case witnesses.
- `isSolvable_and_isBinaryGroup_and_not_isSequenceable_quaternionGroup_two`,
  `isSolvable_and_not_isBinaryGroup_and_not_isSequenceable_dihedralGroup_three`,
  `isSolvable_and_not_isBinaryGroup_and_not_isSequenceable_klein`,
  `infinite_and_isSolvable_and_isBinaryGroup_and_not_isSequenceable_int_prod_zmod_two`:
  hypothesis-sharpness counterexamples.
- `Group.IsSolvable.isSequenceable_of_isBinaryGroup`: the Anderson–Ihrig solvable binary group
  sequencing theorem.
- `AddGroup.IsSolvable.isAddSequenceable_of_isAddBinaryGroup`,
  `CommGroup.isSequenceable_of_isBinaryGroup`, `CommGroup.isSequenceable_iff_isBinaryGroup`,
  `AddCommGroup.isAddSequenceable_iff_isAddBinaryGroup`, `QuaternionGroup.isSequenceable_iff`,
  `Group.IsSolvable.isSequenceable_prod_zmod_two_pow_of_odd_natCard`,
  `Group.IsSolvable.isSequenceable_prod_zmod_two_pow_of_odd`: corollaries for additive groups,
  abelian groups, dicyclic groups, and odd-by-cyclic-$2$-power direct products.

## References

- B. Gordon, *Sequences in groups with distinct partial products*, Pacific J. Math. **11** (1961),
  1309–1313.
- B. A. Anderson and E. C. Ihrig, *Every finite solvable group with a unique element of order two,
  except the quaternion group, has a symmetric sequencing*, J. Combin. Des. **1**(1) (1993), 3–14.
-/

public section

universe u

/-! ### 1. Dicyclic Structure, Base Cases, and Hypothesis-Sharpness Witnesses (under standard Lean
  axioms) -/

section SolvableBinaryBaseAndSharpness

private def quaternionRotHom (n : ℕ) : Multiplicative (ZMod (2 * n)) →* QuaternionGroup n where
  toFun i := QuaternionGroup.a (Multiplicative.toAdd i)
  map_one' := rfl
  map_mul' _ _ := (QuaternionGroup.a_mul_a _ _).symm

private def quaternionSignHom (n : ℕ) : QuaternionGroup n →* Multiplicative (ZMod 2) where
  toFun
    | QuaternionGroup.a _ => Multiplicative.ofAdd 0
    | QuaternionGroup.xa _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · rw [QuaternionGroup.a_mul_a]; dsimp; decide
    · rw [QuaternionGroup.a_mul_xa]; dsimp; decide
    · rw [QuaternionGroup.xa_mul_a]; dsimp; decide
    · rw [QuaternionGroup.xa_mul_xa]; dsimp; decide

/-- Every generalized quaternion / dicyclic group `QuaternionGroup n` is solvable. -/
theorem QuaternionGroup.isSolvable (n : ℕ) : Group.IsSolvable (QuaternionGroup n) :=
  Group.isSolvable_of_ker_le_range (quaternionRotHom n) (quaternionSignHom n) <| by
    rintro (i | i) hi
    · exact ⟨Multiplicative.ofAdd i, rfl⟩
    · rw [MonoidHom.mem_ker] at hi
      exact absurd hi (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)

/-- Typeclass instance witnessing solvability of `QuaternionGroup n`. -/
instance QuaternionGroup.instIsSolvable (n : ℕ) : Group.IsSolvable (QuaternionGroup n) :=
  QuaternionGroup.isSolvable n

private def dihedralRotHom (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun i := DihedralGroup.r (Multiplicative.toAdd i)
  map_one' := rfl
  map_mul' _ _ := (DihedralGroup.r_mul_r _ _).symm

private def dihedralSignHom (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r _ => Multiplicative.ofAdd 0
    | DihedralGroup.sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · rw [DihedralGroup.r_mul_r]; dsimp; decide
    · rw [DihedralGroup.r_mul_sr]; dsimp; decide
    · rw [DihedralGroup.sr_mul_r]; dsimp; decide
    · rw [DihedralGroup.sr_mul_sr]; dsimp; decide

/-- Every dihedral group `DihedralGroup n` is solvable. -/
theorem DihedralGroup.isSolvable (n : ℕ) : Group.IsSolvable (DihedralGroup n) :=
  Group.isSolvable_of_ker_le_range (dihedralRotHom n) (dihedralSignHom n) <| by
    rintro (i | i) hi
    · exact ⟨Multiplicative.ofAdd i, rfl⟩
    · rw [MonoidHom.mem_ker] at hi
      exact absurd hi (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)

/-- Every generalized quaternion / dicyclic group `QuaternionGroup n` ($n \ge 1$) is binary, with
unique involution `QuaternionGroup.a n`. -/
theorem QuaternionGroup.isBinaryGroup (n : ℕ) [NeZero n] : IsBinaryGroup (QuaternionGroup n) := by
  obtain ⟨k, ⟨hk_ne, hk2⟩, hk_uniq⟩ :=
    isAddBinaryGroup_iff_existsUnique_two_nsmul_eq_zero.mp
      (isAddBinaryGroup_zmod_two_mul (NeZero.pos n))
  rw [isBinaryGroup_iff_existsUnique_sq_eq_one]
  refine ⟨QuaternionGroup.a k, ⟨fun h ↦ hk_ne (QuaternionGroup.a.inj h), ?_⟩, ?_⟩
  · rw [sq, QuaternionGroup.a_mul_a, ← two_nsmul, hk2]; rfl
  · rintro (i | i) ⟨hne, hsq⟩
    · refine congr_arg QuaternionGroup.a (hk_uniq i ⟨fun hi0 ↦ hne (hi0 ▸ rfl), ?_⟩)
      rw [sq, QuaternionGroup.a_mul_a, ← two_nsmul] at hsq
      exact QuaternionGroup.a.inj hsq
    · have hord : orderOf (QuaternionGroup.xa i) = 2 :=
        (orderOf_eq_two_iff_ne_one_and_sq_eq_one _).mpr ⟨hne, hsq⟩
      rw [QuaternionGroup.orderOf_xa] at hord
      omega

/-- For $n \ge 1$, `QuaternionGroup n` is isomorphic to $Q_8$ (`QuaternionGroup 2`) iff $n = 2$. -/
theorem QuaternionGroup.nonempty_mulEquiv_two_iff (n : ℕ) [NeZero n] :
    Nonempty (QuaternionGroup n ≃* QuaternionGroup 2) ↔ n = 2 := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ⟨h ▸ MulEquiv.refl _⟩⟩
  have hcard := Fintype.card_congr e.toEquiv
  rw [QuaternionGroup.card, show Fintype.card (QuaternionGroup 2) = 8 by decide] at hcard
  omega

/-- The dicyclic group $\mathrm{Dic}_3$ (`QuaternionGroup 3`) of order $12$ is sequenceable via an
explicit length-$12$ sequencing. -/
theorem isSequenceable_quaternionGroup_three : IsSequenceable (QuaternionGroup 3) := by
  let g : Fin 12 → QuaternionGroup 3 :=
    ![QuaternionGroup.a 0, QuaternionGroup.a 1, QuaternionGroup.a 4, QuaternionGroup.xa 0,
      QuaternionGroup.a 2, QuaternionGroup.xa 1, QuaternionGroup.a 3, QuaternionGroup.xa 5,
      QuaternionGroup.xa 3, QuaternionGroup.xa 2, QuaternionGroup.xa 4, QuaternionGroup.a 5]
  refine ⟨12, g, by decide, rfl, ?_, ?_⟩ <;>
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, by decide⟩

/-- `QuaternionGroup 3` ($\mathrm{Dic}_3$, order $12$) is finite, nonabelian, solvable, binary,
not isomorphic to $Q_8$, and sequenceable. -/
theorem not_comm_and_isBinaryGroup_and_isSequenceable_quaternionGroup_three :
    (¬ ∀ x y : QuaternionGroup 3, x * y = y * x) ∧ Group.IsSolvable (QuaternionGroup 3) ∧
      IsBinaryGroup (QuaternionGroup 3) ∧ ¬ Nonempty (QuaternionGroup 3 ≃* QuaternionGroup 2) ∧
      IsSequenceable (QuaternionGroup 3) :=
  ⟨by decide, QuaternionGroup.isSolvable 3, QuaternionGroup.isBinaryGroup 3,
   mt (QuaternionGroup.nonempty_mulEquiv_two_iff 3).mp (by decide),
   isSequenceable_quaternionGroup_three⟩

/-- Standard Lean axioms abelian base case of the Anderson–Ihrig theorem: `Multiplicative (ZMod 4)`
  is finite,
solvable, binary, not isomorphic to $Q_8$, and sequenceable. -/
theorem isBinaryGroup_and_isSequenceable_multiplicative_zmod_four :
    Group.IsSolvable (Multiplicative (ZMod 4)) ∧ IsBinaryGroup (Multiplicative (ZMod 4)) ∧
      ¬ Nonempty (Multiplicative (ZMod 4) ≃* QuaternionGroup 2) ∧
      IsSequenceable (Multiplicative (ZMod 4)) := by
  refine ⟨inferInstance,
    (isBinaryGroup_multiplicative_iff (ZMod 4)).mpr isAddBinaryGroup_zmod_four,
    fun ⟨e⟩ ↦ ?_, (isSequenceable_multiplicative_iff (ZMod 4)).mpr isAddSequenceable_zmod_four⟩
  have hcard := Fintype.card_congr e.toEquiv
  have h4 : Fintype.card (Multiplicative (ZMod 4)) = 4 := by decide
  have h8 : Fintype.card (QuaternionGroup 2) = 8 := by decide
  omega

/-- Sharpness of `¬ Nonempty (G ≃* QuaternionGroup 2)` in the Anderson–Ihrig theorem:
`QuaternionGroup 2` ($Q_8$) is finite, solvable, and binary, yet not sequenceable. -/
theorem isSolvable_and_isBinaryGroup_and_not_isSequenceable_quaternionGroup_two :
    Group.IsSolvable (QuaternionGroup 2) ∧ IsBinaryGroup (QuaternionGroup 2) ∧
      ¬ IsSequenceable (QuaternionGroup 2) :=
  ⟨QuaternionGroup.isSolvable 2, QuaternionGroup.isBinaryGroup 2,
   not_isSequenceable_quaternionGroup_two⟩

/-- Sharpness of `IsBinaryGroup G` on nonabelian solvable groups: `DihedralGroup 3` ($D_6$) is
finite, nonabelian, solvable, and not isomorphic to $Q_8$, yet is neither binary nor
sequenceable. -/
theorem isSolvable_and_not_isBinaryGroup_and_not_isSequenceable_dihedralGroup_three :
    Group.IsSolvable (DihedralGroup 3) ∧ ¬ Nonempty (DihedralGroup 3 ≃* QuaternionGroup 2) ∧
      ¬ IsBinaryGroup (DihedralGroup 3) ∧ ¬ IsSequenceable (DihedralGroup 3) := by
  refine ⟨DihedralGroup.isSolvable 3, fun ⟨e⟩ ↦ ?_, not_isBinaryGroup_dihedralGroup_three,
    not_isSequenceable_dihedralGroup_three⟩
  have hcard := Fintype.card_congr e.toEquiv
  have h6 : Fintype.card (DihedralGroup 3) = 6 := by decide
  have h8 : Fintype.card (QuaternionGroup 2) = 8 := by decide
  omega

/-- Sharpness of `IsBinaryGroup G` on finite abelian groups: the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)` is finite, solvable, and not isomorphic to $Q_8$, yet is neither
binary nor sequenceable. -/
theorem isSolvable_and_not_isBinaryGroup_and_not_isSequenceable_klein :
    Group.IsSolvable (Multiplicative (ZMod 2 × ZMod 2)) ∧
      ¬ Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* QuaternionGroup 2) ∧
      ¬ IsBinaryGroup (Multiplicative (ZMod 2 × ZMod 2)) ∧
      ¬ IsSequenceable (Multiplicative (ZMod 2 × ZMod 2)) := by
  refine ⟨inferInstance, fun ⟨e⟩ ↦ ?_,
    mt (isBinaryGroup_multiplicative_iff _).mp not_isAddBinaryGroup_zmod_two_prod,
    mt (isSequenceable_multiplicative_iff _).mp not_isAddSequenceable_zmod_two_prod⟩
  have hcard := Fintype.card_congr e.toEquiv
  have h4 : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
  have h8 : Fintype.card (QuaternionGroup 2) = 8 := by decide
  omega

/-- Sharpness of `[Finite G]` in the Anderson–Ihrig theorem: the infinite abelian group
`Multiplicative (ℤ × ZMod 2)` is solvable, binary, and not isomorphic to $Q_8$, yet is not
sequenceable. -/
theorem infinite_and_isSolvable_and_isBinaryGroup_and_not_isSequenceable_int_prod_zmod_two :
    Infinite (Multiplicative (ℤ × ZMod 2)) ∧ Group.IsSolvable (Multiplicative (ℤ × ZMod 2)) ∧
      IsBinaryGroup (Multiplicative (ℤ × ZMod 2)) ∧
      ¬ Nonempty (Multiplicative (ℤ × ZMod 2) ≃* QuaternionGroup 2) ∧
      ¬ IsSequenceable (Multiplicative (ℤ × ZMod 2)) := by
  have hinf : Infinite (Multiplicative (ℤ × ZMod 2)) :=
    Infinite.of_surjective (fun g : Multiplicative (ℤ × ZMod 2) ↦ (Multiplicative.toAdd g).1)
      fun z ↦ ⟨Multiplicative.ofAdd (z, 0), rfl⟩
  refine ⟨hinf, inferInstance, ?_,
    fun ⟨e⟩ ↦ @not_finite (Multiplicative (ℤ × ZMod 2)) hinf (Finite.of_equiv _ e.symm.toEquiv),
    fun hseq ↦ @not_finite (Multiplicative (ℤ × ZMod 2)) hinf hseq.finite⟩
  rw [isBinaryGroup_multiplicative_iff, isAddBinaryGroup_iff_existsUnique_two_nsmul_eq_zero]
  refine ⟨(0, 1), ⟨by decide, by decide⟩, ?_⟩
  rintro ⟨z, b⟩ ⟨hne, h2⟩
  have hz : z = 0 := by
    have hz2 : 2 • z = 0 := congr_arg Prod.fst h2
    rw [two_nsmul] at hz2
    omega
  subst hz
  have hb : b ≠ 0 := fun hb0 ↦ hne (Prod.ext rfl hb0)
  have hb1 : b = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) b hb
  exact Prod.ext rfl hb1

/-- Necessity half of Gordon's (1961) abelian sequenceability theorem (standard Lean axioms only):
  every nontrivial
sequenceable commutative group is binary. -/
theorem IsSequenceable.isBinaryGroup {G : Type u} [CommGroup G] [Nontrivial G]
    (hseq : IsSequenceable G) : IsBinaryGroup G := by
  classical
  have : Finite G := hseq.finite
  cases nonempty_fintype G
  have hprod_ne : ∏ x : G, x ≠ 1 := hseq.prod_univ_ne_one
  let S : Finset G := Finset.univ.filter fun x : G ↦ x ^ 2 = 1
  have hcompl_one : ∏ x ∈ Finset.univ \ S, x = 1 := by
    refine Finset.prod_involution (fun x _ ↦ x⁻¹) (fun x _ ↦ mul_inv_cancel x)
      (fun x hx _ ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ inv_inv x)
    · intro hinv
      exact (Finset.mem_sdiff.mp hx).2 <| Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        by rw [sq]; nth_rw 1 [← hinv]; exact inv_mul_cancel x⟩
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ (Finset.mem_sdiff.mp hx).2 ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        by simpa [inv_pow] using (Finset.mem_filter.mp hmem).2⟩
  have hS_prod : ∏ x ∈ S, x = ∏ x : G, x := by
    have hsplit := Finset.prod_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
      (f := fun x : G ↦ x)
    rwa [hcompl_one, one_mul] at hsplit
  have hS_ne_one : ∏ x ∈ S, x ≠ 1 := hS_prod.symm ▸ hprod_ne
  let H : Subgroup G :=
    { carrier := {x : G | x ^ 2 = 1}
      one_mem' := one_pow 2
      mul_mem' := fun {a b} ha hb ↦ by dsimp at ha hb ⊢; rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by dsimp at ha ⊢; rw [inv_pow, ha, inv_one] }
  obtain ⟨k, ⟨eH⟩⟩ :=
    Group.exists_mulEquiv_elementaryAbelianTwo_of_sq_eq_one H fun x ↦ Subtype.ext x.2
  have hH_prod : (∏ x : H, (x : G)) ≠ 1 := by
    have heq : ∏ x : H, (x : G) = ∏ x ∈ S, x := by
      refine Finset.prod_bij (fun (x : H) _ ↦ (x : G))
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    exact heq ▸ hS_ne_one
  have hH_self : (∏ x : H, x) ≠ 1 := fun h1 ↦ hH_prod <| by
    simpa using (map_prod H.subtype (fun x : H ↦ x) Finset.univ).symm.trans (by rw [h1, map_one])
  have hk1 : k = 1 := by
    rcases k with _ | _ | k'
    · exfalso; apply hH_self
      have : Subsingleton H := eH.toEquiv.subsingleton
      exact Subsingleton.elim _ _
    · rfl
    · exfalso; apply hH_self
      apply eH.injective
      rw [map_prod, map_one,
        Fintype.prod_equiv eH.toEquiv (fun x ↦ eH x) (fun y ↦ y) fun _ ↦ rfl]
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod, toAdd_one,
        Fintype.sum_equiv Multiplicative.toAdd (fun x ↦ Multiplicative.toAdd x) (fun y ↦ y)
          fun _ ↦ rfl]
      ext j
      rw [Finset.sum_apply, Pi.zero_apply]
      let j' : Fin (k' + 1 + 1) := if j = 0 then 1 else 0
      have hj' : j' ≠ j := by
        dsimp [j']
        split_ifs with hj0
        · subst hj0; exact Fin.ne_of_val_ne Nat.one_ne_zero
        · exact Ne.symm hj0
      refine Finset.sum_involution
        (fun (z : Fin (k' + 1 + 1) → ZMod 2) _ ↦ z + Pi.single j' (1 : ZMod 2))
        (fun z _ ↦ ?_) (fun z _ _ hmul ↦ ?_) (fun _ _ ↦ Finset.mem_univ _)
        (fun z _ ↦ ?_)
      · rw [Pi.add_apply, Pi.single_eq_of_ne hj'.symm, add_zero]
        exact (by decide : ∀ b : ZMod 2, b + b = 0) (z j)
      · exact absurd (by
          have := congrFun (add_left_cancel (hmul.trans (add_zero z).symm)) j'
          simpa only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] using this)
          (by decide : (1 : ZMod 2) ≠ 0)
      · ext l
        simp only [Pi.add_apply]
        rw [add_assoc]
        exact (by decide : ∀ a b : ZMod 2, a + (b + b) = a) (z l) _
  subst hk1
  rw [isBinaryGroup_iff_existsUnique_sq_eq_one]
  let g₀ : H := eH.symm (Multiplicative.ofAdd (fun _ ↦ 1))
  have hg₀_ne : (g₀ : G) ≠ 1 := by
    intro h1
    have hg0 : g₀ = 1 := Subtype.ext h1
    have hmap := congrArg eH hg0
    rw [eH.apply_symm_apply, map_one] at hmap
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrFun (congrArg Multiplicative.toAdd hmap) 0)
  refine ⟨g₀, ⟨hg₀_ne, g₀.2⟩, fun y ⟨hy_ne, hy2⟩ ↦ ?_⟩
  have hyH : (⟨y, hy2⟩ : H) = g₀ := by
    apply eH.injective
    rw [eH.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    ext i; fin_cases i
    have hne0 : Multiplicative.toAdd (eH ⟨y, hy2⟩) 0 ≠ 0 := by
      intro h0
      apply hy_ne
      have heq1 : eH ⟨y, hy2⟩ = 1 :=
        Multiplicative.toAdd.injective (by ext j; fin_cases j; exact h0)
      exact congrArg Subtype.val (eH.injective (heq1.trans (map_one eH).symm))
    exact (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hne0
  exact congrArg Subtype.val hyH

/-- Necessity half of Gordon's (1961) abelian sequenceability theorem (standard Lean axioms only):
  every nontrivial
additively sequenceable commutative group is additively binary. -/
theorem IsAddSequenceable.isAddBinaryGroup {G : Type u} [AddCommGroup G] [Nontrivial G]
    (hseq : IsAddSequenceable G) : IsAddBinaryGroup G := by
  have : Nontrivial (Multiplicative G) := Multiplicative.toAdd.surjective.nontrivial
  rw [← isBinaryGroup_multiplicative_iff]
  exact ((isSequenceable_multiplicative_iff G).mpr hseq).isBinaryGroup

/-- Sharpness of `[Nontrivial G]` in Gordon's theorem: the trivial group
`Multiplicative (ZMod 1)` is finite, commutative, and sequenceable, yet is not binary. -/
theorem isSequenceable_and_not_isBinaryGroup_multiplicative_zmod_one :
    IsSequenceable (Multiplicative (ZMod 1)) ∧ ¬ IsBinaryGroup (Multiplicative (ZMod 1)) :=
  ⟨isSequenceable_of_subsingleton, fun ⟨x, hxord, _⟩ ↦ by
    rw [Subsingleton.elim x 1, orderOf_one] at hxord
    exact (by decide : 1 ≠ 2) hxord⟩

end SolvableBinaryBaseAndSharpness

/-! ### 2. The Anderson–Ihrig Theorem and Corollaries -/

section AndersonIhrigTheorem

/-- **Anderson–Ihrig Solvable Binary Group Sequencing Theorem** (Anderson–Ihrig, 1993): every
finite solvable group with a unique element of order $2$ (`IsBinaryGroup G`), except the quaternion
group $Q_8$ (`QuaternionGroup 2`), is sequenceable. -/
theorem Group.IsSolvable.isSequenceable_of_isBinaryGroup {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (hbin : IsBinaryGroup G)
    (hnotQ8 : ¬ Nonempty (G ≃* QuaternionGroup 2)) : IsSequenceable G :=
  PaperLib.AndersonIhrig.isSequenceable_of_isSolvable_of_isBinaryGroup hbin hnotQ8

/-- Additive interface to the Anderson–Ihrig theorem: every finite additively binary group whose
multiplicative counterpart is solvable and not isomorphic to $Q_8$ is additively sequenceable. -/
theorem AddGroup.IsSolvable.isAddSequenceable_of_isAddBinaryGroup {G : Type u} [AddGroup G]
    [Finite G] [Group.IsSolvable (Multiplicative G)] (hbin : IsAddBinaryGroup G)
    (hnotQ8 : ¬ Nonempty (Multiplicative G ≃* QuaternionGroup 2)) : IsAddSequenceable G :=
  (isSequenceable_multiplicative_iff G).mp <|
    Group.IsSolvable.isSequenceable_of_isBinaryGroup
      ((isBinaryGroup_multiplicative_iff G).mpr hbin) hnotQ8

/-- Sufficiency half of Gordon's (1961) abelian sequenceability theorem: every finite commutative
binary group is sequenceable. -/
theorem CommGroup.isSequenceable_of_isBinaryGroup {G : Type u} [CommGroup G] [Finite G]
    (hbin : IsBinaryGroup G) : IsSequenceable G := by
  refine Group.IsSolvable.isSequenceable_of_isBinaryGroup hbin fun ⟨e⟩ ↦ ?_
  have hcomm : ∀ x y : QuaternionGroup 2, x * y = y * x := fun x y ↦
    e.symm.injective (by simp [mul_comm])
  exact (by decide : (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
    QuaternionGroup.xa 0 * QuaternionGroup.a 1) (hcomm _ _)

/-- **Gordon's Abelian Sequenceability Theorem** (Gordon, 1961): a nontrivial finite commutative
group is sequenceable if and only if it is binary. -/
theorem CommGroup.isSequenceable_iff_isBinaryGroup {G : Type u} [CommGroup G] [Finite G]
    [Nontrivial G] : IsSequenceable G ↔ IsBinaryGroup G :=
  ⟨IsSequenceable.isBinaryGroup, CommGroup.isSequenceable_of_isBinaryGroup⟩

/-- A nontrivial finite additive commutative group is additively sequenceable if and only if it is
additively binary (Gordon, 1961). -/
theorem AddCommGroup.isAddSequenceable_iff_isAddBinaryGroup {G : Type u} [AddCommGroup G] [Finite G]
    [Nontrivial G] : IsAddSequenceable G ↔ IsAddBinaryGroup G := by
  have : Nontrivial (Multiplicative G) := Multiplicative.toAdd.surjective.nontrivial
  rw [← isSequenceable_multiplicative_iff, ← isBinaryGroup_multiplicative_iff]
  exact CommGroup.isSequenceable_iff_isBinaryGroup

/-- Exact sequenceability classification of generalized quaternion / dicyclic groups
`QuaternionGroup n` ($n \ge 1$): `QuaternionGroup n` is sequenceable if and only if $n \neq 2$. -/
theorem QuaternionGroup.isSequenceable_iff {n : ℕ} [NeZero n] :
    IsSequenceable (QuaternionGroup n) ↔ n ≠ 2 :=
  ⟨fun hseq hn2 ↦ not_isSequenceable_quaternionGroup_two (hn2 ▸ hseq),
   fun hne2 ↦ Group.IsSolvable.isSequenceable_of_isBinaryGroup (QuaternionGroup.isBinaryGroup n)
     (mt (QuaternionGroup.nonempty_mulEquiv_two_iff n).mp hne2)⟩

/-- For every finite solvable group `N` of odd cardinality (`Odd (Nat.card N)`) and every `l ≥ 1`,
the direct product `N × Multiplicative (ZMod (2 ^ l))` is sequenceable. -/
theorem Group.IsSolvable.isSequenceable_prod_zmod_two_pow_of_odd_natCard {N : Type u} [Group N]
    [Finite N] [Group.IsSolvable N] (hN : Odd (Nat.card N)) {l : ℕ} (hl : 1 ≤ l) :
    IsSequenceable (N × Multiplicative (ZMod (2 ^ l))) := by
  have : NeZero (2 ^ l) := ⟨pow_ne_zero l two_ne_zero⟩
  have : Group.IsSolvable (N × Multiplicative (ZMod (2 ^ l))) := isSolvable_prod_zmod_two_pow l
  exact Group.IsSolvable.isSequenceable_of_isBinaryGroup
    (isBinaryGroup_prod_zmod_two_pow_of_odd_natCard hN hl)
    (not_nonempty_mulEquiv_quaternionGroup_of_odd_natCard_prod_zmod_two_pow hN l)

/-- For every finite solvable group `N` of odd cardinality (`Odd (Fintype.card N)`) and every
`l ≥ 1`, the direct product `N × Multiplicative (ZMod (2 ^ l))` is sequenceable. -/
theorem Group.IsSolvable.isSequenceable_prod_zmod_two_pow_of_odd {N : Type u} [Group N]
    [Fintype N] [Group.IsSolvable N] (hN : Odd (Fintype.card N)) {l : ℕ} (hl : 1 ≤ l) :
    IsSequenceable (N × Multiplicative (ZMod (2 ^ l))) :=
  Group.IsSolvable.isSequenceable_prod_zmod_two_pow_of_odd_natCard
    (Nat.card_eq_fintype_card (α := N) ▸ hN) hl

end AndersonIhrigTheorem
