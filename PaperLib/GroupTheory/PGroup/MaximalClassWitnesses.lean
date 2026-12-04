module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.MaximalClassBlackburn
public import PaperLib.GroupTheory.PGroup.MaximalClassFundamental
public import PaperLib.GroupTheory.PGroup.TwoStepCentralizer
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Sharpness Witnesses for Maximal-Class $p$-Group Criteria

This module establishes unconditional base-case and hypothesis-sharpness witnesses (under standard
Lean axioms) for the fundamental structural theorems in
`PaperLib.GroupTheory.PGroup.UniqueNormalIndex` and
`PaperLib.GroupTheory.PGroup.BlackburnPowerCommutator`:

1. **Berkovich Theorem 12.9 witnesses**:
   * `Group.isMaximalClassPGroup_dihedralGroup_four_base_case`: concrete base-case witness at
     $p = 2$, $|G| = 2^{2+1} = 8$ on `DihedralGroup 4`.
   * `Group.berkovich_12_9_sharpness_nonunique_normal`: sharpness counterexample
     `DihedralGroup 4 × Multiplicative (ZMod 2)` (order $16$) having two distinct normal subgroups
     $T_1 \ne T_2$ of index $2^3 = 8$ with $G / T_1 \simeq^* D_8$ of maximal class, while $G$ is
     not of maximal class.
   * `Group.berkovich_12_9_sharpness_not_maximal_class_quotient`: sharpness counterexample
     `Multiplicative (ZMod 16)` having a unique normal subgroup of index $2^3 = 8$, yet failing
     to be of maximal class.
2. **Blackburn–Berkovich Theorem 9.6(a) witnesses**:
   * `Group.not_isExceptionalMaximalClassPGroup_dihedral_base`: unconditional $p = 2$ family
     `DihedralGroup (2 ^ m)` ($m \ge 3$) satisfying $C_G(\gamma_{m-2}(G)) = G_1$ and
     non-exceptionality.
   * `Group.blackburn_9_6_a_sharpness_five_six`: sharpness witness at $p = 5$ and
     $|G| = 5^{5+1} = 5^6$ (`exists_isExceptionalMaximalClassPGroup_five`) where
     $C_G(\gamma_3(G)) \ne G_1$.
3. **Blackburn–Berkovich Theorem 9.6(b) witnesses**:
   * `Group.agemo_lowerCentralSeries_one_dihedral_two_pow`: unconditional $p = 2$ family
     `DihedralGroup (2 ^ m)` satisfying $\mho_1([G, G]) = \gamma_2(G)$.
   * `Group.SemidirectZMod27ZMod9` ($(\mathbb{Z}/27\mathbb{Z}) \rtimes (\mathbb{Z}/9\mathbb{Z})$ of
     order $3^5 > 3^{3+1}$): nonabelian, non-maximal-class $3$-group with
     $\mho_1([G, G]) \ne \gamma_3(G)$ (`Group.not_isMaximalClassPGroup_three_semidirectZMod27ZMod9`,
     `Group.nilpotencyClass_semidirectZMod27ZMod9`, and
     `Group.agemo_lowerCentralSeries_one_ne_lowerCentralSeries_three_semidirectZMod27ZMod9`).

## Main declarations

* `Group.isMaximalClassPGroup_dihedralGroup_four_base_case`,
  `Group.berkovich_12_9_sharpness_nonunique_normal`,
  `Group.berkovich_12_9_sharpness_not_maximal_class_quotient`.
* `Group.not_isExceptionalMaximalClassPGroup_dihedral_base`,
  `Group.blackburn_9_6_a_sharpness_five_six`.
* `Group.agemo_lowerCentralSeries_one_dihedral_two_pow`,
  `Group.semidirectZMod27ZMod9Hom`, `Group.SemidirectZMod27ZMod9`,
  `Group.natCard_semidirectZMod27ZMod9`, `Group.isPGroup_three_semidirectZMod27ZMod9`,
  `Group.not_isMulCommutative_semidirectZMod27ZMod9`,
  `Group.nilpotencyClass_semidirectZMod27ZMod9`,
  `Group.not_isMaximalClassPGroup_three_semidirectZMod27ZMod9`,
  `Group.agemo_lowerCentralSeries_one_ne_lowerCentralSeries_three_semidirectZMod27ZMod9`.
-/

open scoped commutatorElement

public section

namespace Group

section BerkovichTwelveNineWitnesses

/-- Concrete base-case witness at $p = 2$, $|G| = 2^{2+1} = 8$: `DihedralGroup 4` has $\bot$ as
its unique normal subgroup of index $2^3 = 8$, and $D_8 / \bot$ is of maximal class. -/
theorem isMaximalClassPGroup_dihedralGroup_four_base_case :
    IsMaximalClassPGroup 2 (DihedralGroup 4) ∧
      ((⊥ : Subgroup (DihedralGroup 4)).index = 2 ^ (2 + 1) ∧
        ∀ N : Subgroup (DihedralGroup 4), N.Normal → N.index = 2 ^ (2 + 1) → N = ⊥) := by
  refine ⟨isMaximalClassPGroup_two_dihedralGroup_two_pow le_rfl, ?_, ?_⟩
  · rw [Subgroup.index_bot, DihedralGroup.nat_card]; decide
  · intro N _ hN
    refine Subgroup.eq_bot_of_card_eq N ?_
    have hmul := N.card_mul_index
    rw [hN, DihedralGroup.nat_card] at hmul
    omega

/-- Sharpness counterexample (under standard Lean axioms) for uniqueness of $T$ in Berkovich
Theorem 12.9: in `DihedralGroup 4 × Multiplicative (ZMod 2)` (a $2$-group of order $16$), there
exists a normal subgroup $T_1 = \bot \times \top$ of index $2^3 = 8$ with $G / T_1 \simeq^* D_8$
of maximal class, together with a second normal subgroup $T_2 \ne T_1$ of index $8$, while
$D_8 \times (\mathbb{Z}/2\mathbb{Z})$ is not of maximal class. -/
theorem berkovich_12_9_sharpness_nonunique_normal :
    let G := DihedralGroup 4 × Multiplicative (ZMod 2)
    IsPGroup 2 G ∧
      (∃ (T₁ T₂ : Subgroup G) (_ : T₁.Normal) (_ : T₂.Normal), T₁.index = 2 ^ (2 + 1) ∧
        T₂.index = 2 ^ (2 + 1) ∧ T₁ ≠ T₂ ∧ IsMaximalClassPGroup 2 (G ⧸ T₁)) ∧
      ¬ IsMaximalClassPGroup 2 G := by
  dsimp only
  let G := DihedralGroup 4 × Multiplicative (ZMod 2)
  have hcardG : Nat.card G = 2 ^ 4 := by
    rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  have hP : IsPGroup 2 G := IsPGroup.of_card hcardG
  let T₁ : Subgroup G := (⊥ : Subgroup (DihedralGroup 4)).prod ⊤
  let T₂ : Subgroup G := (Subgroup.zpowers (DihedralGroup.r 2)).prod ⊥
  have hT1_norm : T₁.Normal := inferInstance
  have hT2_norm : T₂.Normal := by
    have hnorm_z : (Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))).Normal := by
      rw [← DihedralGroup.commutator_eq_zpowers_r_two 4]
      infer_instance
    exact inferInstance
  have hT1_card : Nat.card ↥T₁ = 2 := by
    rw [Nat.card_congr (Subgroup.prodEquiv ⊥ ⊤).toEquiv, Nat.card_prod, Subgroup.card_bot,
      Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, one_mul]
  have hT2_card : Nat.card ↥T₂ = 2 := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ ⊥).toEquiv, Nat.card_prod, Subgroup.card_bot,
      Nat.card_zpowers, show orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 by
        exact orderOf_eq_prime (by decide) (by decide), mul_one]
  have hT1_idx : T₁.index = 2 ^ (2 + 1) := by
    have hmul := T₁.card_mul_index
    rw [hT1_card, hcardG] at hmul
    omega
  have hT2_idx : T₂.index = 2 ^ (2 + 1) := by
    have hmul := T₂.card_mul_index
    rw [hT2_card, hcardG] at hmul
    omega
  have hT1_ne_T2 : T₁ ≠ T₂ := fun h ↦ by
    have hmem : (1, Multiplicative.ofAdd (1 : ZMod 2)) ∈ T₁ := ⟨by simp, trivial⟩
    rw [h] at hmem
    have : Multiplicative.ofAdd (1 : ZMod 2) = 1 := Subgroup.mem_bot.mp hmem.2
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) this
  have hquot_max : IsMaximalClassPGroup 2 (G ⧸ T₁) := by
    let φ : G →* DihedralGroup 4 := MonoidHom.fst _ _
    have hker : φ.ker = T₁ := by
      ext ⟨a, b⟩
      exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    have hsurj : Function.Surjective φ := Prod.fst_surjective
    have heq : (G ⧸ T₁) ≃* DihedralGroup 4 :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
    exact (isMaximalClassPGroup_congr heq).mpr
      (isMaximalClassPGroup_two_dihedralGroup_two_pow le_rfl)
  have hnot_max : ¬ IsMaximalClassPGroup 2 G := by
    intro hmax
    have hD_nil : Group.IsNilpotent (DihedralGroup 4) :=
      (isMaximalClassPGroup_two_dihedralGroup_two_pow le_rfl).isNilpotent
    have hD_cl : Group.nilpotencyClass (DihedralGroup 4) = 2 :=
      (isMaximalClassPGroup_two_dihedralGroup_two_pow le_rfl).nilpotencyClass_eq_of_natCard_eq_pow
        (by rw [DihedralGroup.nat_card]; decide : Nat.card (DihedralGroup 4) = 2 ^ 3)
    have hM_cl : Group.nilpotencyClass (Multiplicative (ZMod 2)) ≤ 1 :=
      CommGroup.nilpotencyClass_le_one
    have hcl := hmax.nilpotencyClass_eq_of_natCard_eq_pow hcardG
    rw [Group.nilpotencyClass_prod, hD_cl] at hcl
    omega
  exact ⟨hP, ⟨T₁, T₂, hT1_norm, hT2_norm, hT1_idx, hT2_idx, hT1_ne_T2, hquot_max⟩, hnot_max⟩

/-- Sharpness counterexample (under standard Lean axioms) for maximal class of $G / T$ in Berkovich
Theorem 12.9: `Multiplicative (ZMod 16)` has a unique normal subgroup of index $2^3 = 8$, yet it
is abelian and hence not of maximal class. -/
theorem berkovich_12_9_sharpness_not_maximal_class_quotient :
    let G := Multiplicative (ZMod 16)
    IsPGroup 2 G ∧
      (∃! T : Subgroup G, T.Normal ∧ T.index = 2 ^ (2 + 1)) ∧
      ¬ IsMaximalClassPGroup 2 G := by
  dsimp only
  let G := Multiplicative (ZMod 16)
  have hcardG : Nat.card G = 2 ^ 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide
  have hP : IsPGroup 2 G := IsPGroup.of_card hcardG
  let T : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (8 : ZMod 16))
  have hT_card : Nat.card ↥T = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hT_idx : T.index = 2 ^ (2 + 1) := by
    have hmul := T.card_mul_index
    rw [hT_card, hcardG] at hmul
    omega
  refine ⟨hP, ⟨T, ⟨inferInstance, hT_idx⟩, fun N ⟨_, hN⟩ ↦ ?_⟩, fun hmax ↦
    hmax.not_isMulCommutative inferInstance⟩
  have hN_card : Nat.card ↥N = 2 := by
    have hmul := N.card_mul_index
    rw [hN, hcardG] at hmul
    omega
  have hT_le_N : T ≤ N := by
    have hex : ∃ x : G, x ≠ 1 ∧ x ∈ N := by
      have hnt : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (1 : ↥N)
      exact ⟨x, fun h1 ↦ hne (Subtype.ext h1), hx⟩
    obtain ⟨x, hx1, hxN⟩ := hex
    have hx_ord : orderOf x ∣ 2 := hN_card ▸ Subgroup.orderOf_coe (⟨x, hxN⟩ : ↥N) ▸
      orderOf_dvd_natCard (⟨x, hxN⟩ : ↥N)
    have hx_sq : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hx_ord
    have hx8 : x = Multiplicative.ofAdd (8 : ZMod 16) := by
      have hdec : ∀ y : Multiplicative (ZMod 16), y ^ 2 = 1 →
          y = 1 ∨ y = Multiplicative.ofAdd 8 := by decide
      rcases hdec x hx_sq with rfl | rfl
      · exact absurd rfl hx1
      · rfl
    exact Subgroup.zpowers_le.mpr (hx8 ▸ hxN)
  exact (Subgroup.eq_of_le_of_card_ge hT_le_N (by rw [hT_card, hN_card])).symm

end BerkovichTwelveNineWitnesses

section BlackburnNonexceptionalWitnesses

/-- Unconditional $p = 2$ base case (under standard Lean axioms): for every $m \ge 3$,
`DihedralGroup (2 ^ m)` has order $2^{m+1} > 2^{2+1}$, satisfies
`Group.twoStepCentralizer G (m + 1 - 3) = Group.firstTwoStepCentralizer G`, and is not
exceptional. -/
theorem not_isExceptionalMaximalClassPGroup_dihedral_base {m : ℕ} (hm : 3 ≤ m) :
    let G := DihedralGroup (2 ^ m)
    IsMaximalClassPGroup 2 G ∧
      Nat.card G = 2 ^ (m + 1) ∧
      Group.twoStepCentralizer G (m + 1 - 3) = Group.firstTwoStepCentralizer G ∧
      ¬ IsExceptionalMaximalClassPGroup 2 G := by
  have hmax := isMaximalClassPGroup_two_dihedralGroup_two_pow (by omega : 2 ≤ m)
  have hcard : Nat.card (DihedralGroup (2 ^ m)) = 2 ^ (m + 1) := by
    rw [DihedralGroup.nat_card, pow_succ']
  refine ⟨hmax, hcard, ?_, not_isExceptionalMaximalClassPGroup_two_dihedralGroup_two_pow (by omega)⟩
  exact hmax.twoStepCentralizer_eq_firstTwoStepCentralizer_of_two hcard (by omega)
    (by omega) le_rfl

/-- Sharpness witness (under standard Lean axioms) for $p + 1 < m$ in Blackburn–Berkovich
Theorem 9.6(a): at $p = 5$ and $m = p + 1 = 6$, there exists a maximal-class $5$-group of order
$5^6$ with `Group.twoStepCentralizer G (6 - 3) ≠ Group.firstTwoStepCentralizer G`. -/
theorem blackburn_9_6_a_sharpness_five_six :
    ∃ (G : Type) (_ : Group G),
      IsMaximalClassPGroup 5 G ∧ Nat.card G = 5 ^ 6 ∧
        Group.twoStepCentralizer G (6 - 3) ≠ Group.firstTwoStepCentralizer G := by
  obtain ⟨G, instG, hex, hcard⟩ := exists_isExceptionalMaximalClassPGroup_five
  have hmax : IsMaximalClassPGroup 5 G := hex.isMaximalClassPGroup
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨n, hn, hcard', -, k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩ := hex
  have hn6 : n = 6 := Nat.pow_right_injective (by decide : 2 ≤ 5) (hcard'.symm.trans hcard)
  subst hn6
  refine ⟨G, instG, hmax, hcard, fun heq ↦ ?_⟩
  have hall : ∀ k, 1 ≤ k → k ≤ 3 → Group.twoStepCentralizer G k = Group.firstTwoStepCentralizer G :=
    fun k hk1 hk3 ↦ by
      rcases eq_or_lt_of_le hk3 with rfl | hlt
      · exact heq
      · exact hmax.twoStepCentralizer_eq_firstTwoStepCentralizer (by decide : Odd 5) hcard
          (by decide) hk1 (by omega)
  rw [Group.lcsTwoStepCentralizer_eq_twoStepCentralizer,
    Group.lcsTwoStepCentralizer_eq_twoStepCentralizer,
    hall k₁ hk11 hk1n, hall k₂ hk21 hk2n] at hne
  exact hne rfl

end BlackburnNonexceptionalWitnesses

section BlackburnAgemoWitnesses

private lemma dihedral_r_two_mem_zpowers_sq (m : ℕ) :
    DihedralGroup.r ((2 : ZMod (2 ^ m)) ^ 2) ∈
      ((⊤ : Subgroup (DihedralGroup (2 ^ m))).lowerCentralSeries 1).agemo 2 1 := by
  rw [DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow (n := 2 ^ m) (k := 1) le_rfl]
  have hsq : (DihedralGroup.r ((2 : ZMod (2 ^ m)) ^ 1)) ^ (2 ^ 1) =
      DihedralGroup.r ((2 : ZMod (2 ^ m)) ^ 2) := by
    rw [show (2 : ℕ) ^ 1 = 2 by rfl, sq (DihedralGroup.r _), DihedralGroup.r_mul_r]
    congr 1
    ring
  rw [← hsq]
  exact Subgroup.pow_mem_agemo (Subgroup.mem_zpowers _)

/-- Unconditional $p = 2$ base case (under standard Lean axioms) for Blackburn–Berkovich
Theorem 9.6(b): for every $m \in \mathbb{N}$, in `DihedralGroup (2 ^ m)`,
$\mho_1([G, G]) = \gamma_2(G)$. -/
theorem agemo_lowerCentralSeries_one_dihedral_two_pow {m : ℕ} :
    ((⊤ : Subgroup (DihedralGroup (2 ^ m))).lowerCentralSeries 1).agemo 2 1 =
      (⊤ : Subgroup (DihedralGroup (2 ^ m))).lowerCentralSeries 2 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.agemo_le_iff]
    intro x hx
    rw [DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow
      (n := 2 ^ m) (k := 1) le_rfl] at hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [DihedralGroup.r_zpow, show (2 : ℕ) ^ 1 = 2 by rfl]
    have hr : (DihedralGroup.r ((2 : ZMod (2 ^ m)) ^ 1 * (k : ZMod (2 ^ m)))) ^ 2 =
        DihedralGroup.r ((2 : ZMod (2 ^ m)) ^ 2 * (k : ZMod (2 ^ m))) := by
      rw [sq (DihedralGroup.r _), DihedralGroup.r_mul_r]; congr 1; ring
    rw [hr, DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow (n := 2 ^ m) (k := 2)
      (by decide), Subgroup.mem_zpowers_iff]
    exact ⟨k, by rw [DihedralGroup.r_zpow]⟩
  · rw [DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow (n := 2 ^ m) (k := 2)
      (by decide), Subgroup.zpowers_le]
    exact dihedral_r_two_mem_zpowers_sq m

private def u4Unit : (ZMod 27)ˣ := ⟨4, 7, by decide, by decide⟩

private lemma u4Unit_pow_nine : u4Unit ^ 9 = 1 := by decide

private lemma u4Unit_pow_mod_nine (n : ℕ) : u4Unit ^ (n % 9) = u4Unit ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 9, pow_add, pow_mul, u4Unit_pow_nine, one_pow, one_mul]

/-- Automorphism action of $\mathrm{Multiplicative}(\mathbb{Z}/9\mathbb{Z})$ on
$\mathrm{Multiplicative}(\mathbb{Z}/27\mathbb{Z})$ sending $1 \mapsto (x \mapsto 4 x)$. -/
def semidirectZMod27ZMod9Hom :
    Multiplicative (ZMod 9) →* MulAut (Multiplicative (ZMod 27)) where
  toFun t :=
    { toFun := fun v ↦
        Multiplicative.ofAdd ((u4Unit ^ t.toAdd.val : (ZMod 27)ˣ).1 * v.toAdd)
      invFun := fun v ↦
        Multiplicative.ofAdd (((u4Unit ^ t.toAdd.val)⁻¹ : (ZMod 27)ˣ).1 * v.toAdd)
      left_inv := fun v ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_mul, ofAdd_toAdd]
      right_inv := fun v ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_mul, ofAdd_toAdd]
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, ← ofAdd_add]
        congr 1
        ring }
  map_one' := MulEquiv.ext fun v ↦ by
    simp [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' s t := MulEquiv.ext fun v ↦ by
    simp only [toAdd_mul, MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd]
    congr 1
    have hval : (s.toAdd + t.toAdd).val = (s.toAdd.val + t.toAdd.val) % 9 := by
      rw [ZMod.val_add]
    rw [hval, u4Unit_pow_mod_nine, pow_add, Units.val_mul, mul_assoc]

/-- Concrete non-maximal-class $3$-group
$(\mathbb{Z}/27\mathbb{Z}) \rtimes (\mathbb{Z}/9\mathbb{Z})$ of order $3^5 > 3^{3+1}$, witnessing
sharpness of the maximal-class hypothesis in Blackburn–Berkovich Theorem 9.6(b). -/
abbrev SemidirectZMod27ZMod9 : Type :=
  Multiplicative (ZMod 27) ⋊[semidirectZMod27ZMod9Hom] Multiplicative (ZMod 9)

/-- `Group.SemidirectZMod27ZMod9` has order $243 = 3^5$. -/
theorem natCard_semidirectZMod27ZMod9 : Nat.card Group.SemidirectZMod27ZMod9 = 3 ^ 5 := by
  let e : Group.SemidirectZMod27ZMod9 ≃ Multiplicative (ZMod 27) × Multiplicative (ZMod 9) :=
    ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]
  decide

/-- `Group.SemidirectZMod27ZMod9` is a $3$-group. -/
theorem isPGroup_three_semidirectZMod27ZMod9 : IsPGroup 3 Group.SemidirectZMod27ZMod9 :=
  IsPGroup.of_card natCard_semidirectZMod27ZMod9

/-- `Group.SemidirectZMod27ZMod9` is noncommutative. -/
theorem not_isMulCommutative_semidirectZMod27ZMod9 :
    ¬ IsMulCommutative Group.SemidirectZMod27ZMod9 := by
  intro hcomm
  let x : Group.SemidirectZMod27ZMod9 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let y : Group.SemidirectZMod27ZMod9 := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  have h := congrArg SemidirectProduct.left (mul_comm' x y)
  have h1 : (x * y).left = Multiplicative.ofAdd (4 : ZMod 27) := by
    apply Additive.toMul.injective
    decide
  have h2 : (y * x).left = Multiplicative.ofAdd (1 : ZMod 27) := by
    apply Additive.toMul.injective
    decide
  rw [h1, h2] at h
  exact (by decide : Multiplicative.ofAdd (4 : ZMod 27) ≠ Multiplicative.ofAdd 1) h

private lemma semidirectZMod27ZMod9_commutator_left (a b : Group.SemidirectZMod27ZMod9) :
    ∃ k : ZMod 27, ⁅a, b⁆ = SemidirectProduct.inl (Multiplicative.ofAdd (3 * k)) := by
  have hright : (⁅a, b⁆ : Group.SemidirectZMod27ZMod9).right = 1 := by
    simp [commutatorElement_def, mul_assoc]
  have h4_sub : ∀ t : ZMod 9, ∃ c : ZMod 27, ((u4Unit ^ t.val : (ZMod 27)ˣ).1 - 1) = 3 * c := by
    intro t
    have : ∀ j : ℕ, ∃ c : ZMod 27, ((u4Unit ^ j : (ZMod 27)ˣ).1 - 1) = 3 * c := fun j ↦ by
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨c, hc⟩ := ih
        have hc' : (u4Unit ^ j : (ZMod 27)ˣ).1 = 1 + 3 * c := eq_add_of_sub_eq' hc
        refine ⟨1 + 4 * c, ?_⟩
        rw [pow_succ, Units.val_mul, hc']
        have hu4 : u4Unit.1 = (4 : ZMod 27) := rfl
        rw [hu4]; ring
    exact this t.val
  have hcomm_div : ∀ (g h : Group.SemidirectZMod27ZMod9),
      ∃ k : ZMod 27, ⁅g, h⁆ = SemidirectProduct.inl (Multiplicative.ofAdd (3 * k)) := by
    intro ⟨gL, gR⟩ ⟨hL, hR⟩
    let x := gL.toAdd
    let y := hL.toAdd
    have h1 : ∀ (u : ZMod 9) (w : ZMod 27),
        ∃ m : ZMod 27, ((u4Unit ^ u.val : (ZMod 27)ˣ).1 * w) - w = 3 * m := fun u w ↦ by
      obtain ⟨c, hc⟩ := h4_sub u
      refine ⟨c * w, ?_⟩
      calc ((u4Unit ^ u.val : (ZMod 27)ˣ).1 * w) - w =
            (((u4Unit ^ u.val : (ZMod 27)ˣ).1 - 1) * w) := by ring
        _ = (3 * c) * w := by rw [hc]
        _ = 3 * (c * w) := by ring
    have hact_sum : ∀ (u₁ u₂ : ZMod 9) (w : ZMod 27),
        (u4Unit ^ u₁.val : (ZMod 27)ˣ).1 * ((u4Unit ^ u₂.val : (ZMod 27)ˣ).1 * w) =
          (u4Unit ^ (u₁ + u₂).val : (ZMod 27)ˣ).1 * w := by
      intro u₁ u₂ w
      rw [ZMod.val_add, u4Unit_pow_mod_nine, pow_add, Units.val_mul, mul_assoc]
    have hmul_left : ∀ p q : Group.SemidirectZMod27ZMod9,
        (p * q).left.toAdd = p.left.toAdd +
          (u4Unit ^ p.right.toAdd.val : (ZMod 27)ˣ).1 * q.left.toAdd := fun _ _ ↦ rfl
    have hinv_left : ∀ p : Group.SemidirectZMod27ZMod9,
        (p⁻¹).left.toAdd =
          -((u4Unit ^ (-p.right.toAdd).val : (ZMod 27)ˣ).1 * p.left.toAdd) := fun p ↦ by
      simp [Group.semidirectZMod27ZMod9Hom]
    let A : Group.SemidirectZMod27ZMod9 :=
      ⁅(⟨gL, gR⟩ : Group.SemidirectZMod27ZMod9), (⟨hL, hR⟩ : Group.SemidirectZMod27ZMod9)⁆
    have hA_eq : A = SemidirectProduct.inl A.left := by
      ext
      · rfl
      · simp [A, commutatorElement_def, mul_assoc]
    have hA_mod : ∃ k : ZMod 27, A.left.toAdd = 3 * k := by
      dsimp only [A]
      rw [commutatorElement_def]
      simp only [hmul_left, hinv_left, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
        toAdd_mul, toAdd_inv, add_neg_cancel_comm]
      obtain ⟨m1, hm1⟩ := h1 gR.toAdd y
      obtain ⟨m2, hm2⟩ := h1 hR.toAdd x
      have hsub1 : (u4Unit ^ gR.toAdd.val : (ZMod 27)ˣ).1 * y = y + 3 * m1 :=
        eq_add_of_sub_eq' hm1
      have hsub2 : (u4Unit ^ hR.toAdd.val : (ZMod 27)ˣ).1 * x = x + 3 * m2 :=
        eq_add_of_sub_eq' hm2
      have hinv1 : ((u4Unit ^ gR.toAdd.val : (ZMod 27)ˣ).1) *
          ((u4Unit ^ (-gR.toAdd).val : (ZMod 27)ˣ).1) = 1 := by
        have hsum := hact_sum gR.toAdd (-gR.toAdd) 1
        simp only [add_neg_cancel, ZMod.val_zero, pow_zero, Units.val_one, mul_one] at hsum
        exact hsum
      have hinv2 : ((u4Unit ^ hR.toAdd.val : (ZMod 27)ˣ).1) *
          ((u4Unit ^ (-hR.toAdd).val : (ZMod 27)ˣ).1) = 1 := by
        have hsum := hact_sum hR.toAdd (-hR.toAdd) 1
        simp only [add_neg_cancel, ZMod.val_zero, pow_zero, Units.val_one, mul_one] at hsum
        exact hsum
      have hcancel1 : (u4Unit ^ (gR.toAdd + hR.toAdd).val : (ZMod 27)ˣ).1 *
          (-((u4Unit ^ (-gR.toAdd).val : (ZMod 27)ˣ).1 * x)) =
          -((u4Unit ^ hR.toAdd.val : (ZMod 27)ˣ).1 * x) := by
        rw [ZMod.val_add, u4Unit_pow_mod_nine, pow_add, Units.val_mul,
          show (u4Unit ^ gR.toAdd.val : (ZMod 27)ˣ).1 *
            (u4Unit ^ hR.toAdd.val : (ZMod 27)ˣ).1 *
            (-((u4Unit ^ (-gR.toAdd).val : (ZMod 27)ˣ).1 * x)) =
            -((u4Unit ^ hR.toAdd.val : (ZMod 27)ˣ).1 *
              (((u4Unit ^ gR.toAdd.val : (ZMod 27)ˣ).1 *
                (u4Unit ^ (-gR.toAdd).val : (ZMod 27)ˣ).1) * x)) by ring,
          hinv1, one_mul]
      have hcancel2 : (u4Unit ^ hR.toAdd.val : (ZMod 27)ˣ).1 *
          (-((u4Unit ^ (-hR.toAdd).val : (ZMod 27)ˣ).1 * y)) = -y := by
        rw [show (u4Unit ^ hR.toAdd.val : (ZMod 27)ˣ).1 *
            (-((u4Unit ^ (-hR.toAdd).val : (ZMod 27)ˣ).1 * y)) =
            -(((u4Unit ^ hR.toAdd.val : (ZMod 27)ˣ).1 *
              (u4Unit ^ (-hR.toAdd).val : (ZMod 27)ˣ).1) * y) by ring,
          hinv2, one_mul]
      refine ⟨m1 - m2, ?_⟩
      change x + (u4Unit ^ gR.toAdd.val : (ZMod 27)ˣ).1 * y +
          (u4Unit ^ (gR.toAdd + hR.toAdd).val : (ZMod 27)ˣ).1 *
            (-((u4Unit ^ (-gR.toAdd).val : (ZMod 27)ˣ).1 * x)) +
          (u4Unit ^ hR.toAdd.val : (ZMod 27)ˣ).1 *
            (-((u4Unit ^ (-hR.toAdd).val : (ZMod 27)ˣ).1 * y)) = 3 * (m1 - m2)
      rw [hcancel1, hcancel2, hsub1, hsub2]
      ring
    obtain ⟨k, hk⟩ := hA_mod
    refine ⟨k, hA_eq.trans ?_⟩
    congr 1
  exact hcomm_div a b

private lemma semidirectZMod27ZMod9_comm_inl (w : ZMod 27) (y : Group.SemidirectZMod27ZMod9) :
    ⁅(SemidirectProduct.inl (Multiplicative.ofAdd w) : Group.SemidirectZMod27ZMod9), y⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (w - (u4Unit ^ y.right.toAdd.val : (ZMod 27)ˣ).1 * w)) := by
  rcases y with ⟨yL, yR⟩
  change ⁅(⟨Multiplicative.ofAdd w, 1⟩ : Group.SemidirectZMod27ZMod9), ⟨yL, yR⟩⁆ =
    (⟨Multiplicative.ofAdd (w - (u4Unit ^ yR.toAdd.val : (ZMod 27)ˣ).1 * w), 1⟩ :
      Group.SemidirectZMod27ZMod9)
  rw [commutatorElement_def]
  ext
  · dsimp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right]
    simp only [map_one, MulAut.one_apply, one_mul, inv_one, map_inv, mul_one, MulAut.inv_apply,
      MulEquiv.apply_symm_apply, toAdd_mul, toAdd_ofAdd, toAdd_inv, Units.val_pow_eq_pow_val,
      ofAdd_sub, toAdd_div]
    dsimp only [Group.semidirectZMod27ZMod9Hom, MonoidHom.coe_mk, OneHom.coe_mk,
      MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd]
    rw [Units.val_pow_eq_pow_val]
    ring
  · simp [mul_assoc]

private lemma semidirectZMod27ZMod9_lcs3_eq_bot :
    (⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 3 = ⊥ := by
  have hstep1 : ∀ a ∈ (⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 1,
      ∃ k : ZMod 27, a = SemidirectProduct.inl (Multiplicative.ofAdd (3 * k)) := by
    intro a ha
    rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def] at ha
    let S : Subgroup Group.SemidirectZMod27ZMod9 :=
      { carrier := { z | ∃ k : ZMod 27, z = SemidirectProduct.inl (Multiplicative.ofAdd (3 * k)) }
        one_mem' := ⟨0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
          exact ⟨k₁ + k₂, by rw [← map_mul, ← ofAdd_add, mul_add]⟩
        inv_mem' := by
          rintro _ ⟨k, rfl⟩
          exact ⟨-k, by rw [← map_inv, ← ofAdd_neg, mul_neg]⟩ }
    have hle : ⁅(⊤ : Subgroup Group.SemidirectZMod27ZMod9), ⊤⁆ ≤ S :=
      Subgroup.commutator_le.mpr fun g _ h _ ↦ semidirectZMod27ZMod9_commutator_left g h
    exact hle ha
  have hstep2 : ∀ a ∈ (⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 2,
      ∃ k : ZMod 27, a = SemidirectProduct.inl (Multiplicative.ofAdd (9 * k)) := by
    intro a ha
    rw [Subgroup.lowerCentralSeries_succ] at ha
    let S₂ : Subgroup Group.SemidirectZMod27ZMod9 :=
      { carrier := { z | ∃ k : ZMod 27, z = SemidirectProduct.inl (Multiplicative.ofAdd (9 * k)) }
        one_mem' := ⟨0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
          exact ⟨k₁ + k₂, by rw [← map_mul, ← ofAdd_add, mul_add]⟩
        inv_mem' := by
          rintro _ ⟨k, rfl⟩
          exact ⟨-k, by rw [← map_inv, ← ofAdd_neg, mul_neg]⟩ }
    have hle : ⁅(⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 1, ⊤⁆ ≤ S₂ := by
      refine Subgroup.commutator_le.mpr fun x hx y _ ↦ ?_
      obtain ⟨k, rfl⟩ := hstep1 x hx
      have hcomm := semidirectZMod27ZMod9_comm_inl (3 * k) y
      have h4_sub : ∃ c : ZMod 27, 1 - (u4Unit ^ y.right.toAdd.val : (ZMod 27)ˣ).1 = 3 * c := by
        have : ∀ j : ℕ, ∃ c : ZMod 27, 1 - (u4Unit ^ j : (ZMod 27)ˣ).1 = 3 * c := fun j ↦ by
          induction j with
          | zero => exact ⟨0, by simp⟩
          | succ j ih =>
            obtain ⟨c, hc⟩ := ih
            have hc' : (u4Unit ^ j : (ZMod 27)ˣ).1 = 1 - 3 * c := by
              calc (u4Unit ^ j : (ZMod 27)ˣ).1 =
                    1 - (1 - (u4Unit ^ j : (ZMod 27)ˣ).1) := by ring
                _ = 1 - 3 * c := by rw [hc]
            refine ⟨-1 + 4 * c, ?_⟩
            rw [pow_succ, Units.val_mul, hc']
            have hu4 : u4Unit.1 = (4 : ZMod 27) := rfl
            rw [hu4]; ring
        exact this y.right.toAdd.val
      obtain ⟨c, hc⟩ := h4_sub
      refine ⟨c * k, ?_⟩
      rw [hcomm]
      congr 2
      calc 3 * k - (u4Unit ^ y.right.toAdd.val : (ZMod 27)ˣ).1 * (3 * k) =
            (1 - (u4Unit ^ y.right.toAdd.val : (ZMod 27)ˣ).1) * (3 * k) := by ring
        _ = (3 * c) * (3 * k) := by rw [hc]
        _ = 3 * (c * k) * 3 := by ring
        _ = 9 * (c * k) := by ring
    exact hle ha
  rw [Subgroup.lowerCentralSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro x hx y _
  obtain ⟨k, rfl⟩ := hstep2 x hx
  have h9_inv : ∀ j : ℕ, ((u4Unit ^ j : (ZMod 27)ˣ).1 * (9 * k) : ZMod 27) = 9 * k := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Units.val_mul, mul_comm _ u4Unit.1, mul_assoc, ih]
      have hu4 : u4Unit.1 = (4 : ZMod 27) := rfl
      rw [hu4]
      have h27 : (27 : ZMod 27) = 0 := ZMod.natCast_self 27
      calc 4 * (9 * k) = 9 * k + 27 * k := by ring
        _ = 9 * k := by rw [h27, zero_mul, add_zero]
  rw [semidirectZMod27ZMod9_comm_inl, h9_inv y.right.toAdd.val, sub_self, ofAdd_zero, map_one]
  exact Subgroup.one_mem _

/-- `Group.SemidirectZMod27ZMod9` has exact nilpotency class $3$. -/
theorem nilpotencyClass_semidirectZMod27ZMod9 :
    Group.nilpotencyClass Group.SemidirectZMod27ZMod9 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Finite Group.SemidirectZMod27ZMod9 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_semidirectZMod27ZMod9]; decide)
  have hnil : Group.IsNilpotent Group.SemidirectZMod27ZMod9 :=
    isPGroup_three_semidirectZMod27ZMod9.isNilpotent
  have hle : Group.nilpotencyClass Group.SemidirectZMod27ZMod9 ≤ 3 :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp semidirectZMod27ZMod9_lcs3_eq_bot
  let g1 : Group.SemidirectZMod27ZMod9 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let g2 : Group.SemidirectZMod27ZMod9 := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  have h1 : ⁅g1, g2⁆ ∈ (⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 1 := by
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h2 : ⁅⁅g1, g2⁆, g1⁆ ∈ (⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 2 := by
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator h1 (Subgroup.mem_top _)
  have hne : ⁅⁅g1, g2⁆, g1⁆ ≠ 1 := by
    intro h1'
    have hval := congrArg SemidirectProduct.left h1'
    have hneq : (⁅⁅g1, g2⁆, g1⁆ : Group.SemidirectZMod27ZMod9).left ≠ 1 := by
      intro h0
      exact (by decide : Multiplicative.ofAdd (18 : ZMod 27) ≠ 1) (by
        have hc : (⁅⁅g1, g2⁆, g1⁆ : Group.SemidirectZMod27ZMod9).left =
            Multiplicative.ofAdd (18 : ZMod 27) := by
          apply Additive.toMul.injective
          decide
        exact hc.symm.trans h0)
    exact hneq hval
  have hne_bot : (⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 2 ≠ ⊥ := fun hb ↦
    hne (Subgroup.mem_bot.mp (hb ▸ h2))
  have hgt : 2 < Group.nilpotencyClass Group.SemidirectZMod27ZMod9 := by
    by_contra h2le
    exact hne_bot (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega))
  omega

/-- `Group.SemidirectZMod27ZMod9` has nilpotency class $3 < 4$ (while order is $3^5$), hence is
not of maximal class. -/
theorem not_isMaximalClassPGroup_three_semidirectZMod27ZMod9 :
    ¬ IsMaximalClassPGroup 3 Group.SemidirectZMod27ZMod9 := by
  intro hmax
  have hcl_eq := hmax.nilpotencyClass_eq_of_natCard_eq_pow natCard_semidirectZMod27ZMod9
  rw [nilpotencyClass_semidirectZMod27ZMod9] at hcl_eq
  omega

/-- Sharpness witness (under standard Lean axioms) for `IsMaximalClassPGroup` in
Blackburn–Berkovich Theorem 9.6(b): `Group.SemidirectZMod27ZMod9` is a nonabelian $3$-group of
order $3^5 > 3^{3+1}$, yet $\mho_1([G, G]) \neq \gamma_3(G)$. -/
theorem agemo_lowerCentralSeries_one_ne_lowerCentralSeries_three_semidirectZMod27ZMod9 :
    ((⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 1).agemo 3 1 ≠
      (⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 3 := by
  let g1 : Group.SemidirectZMod27ZMod9 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let g2 : Group.SemidirectZMod27ZMod9 := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  have hmem1 : SemidirectProduct.inl (Multiplicative.ofAdd (3 : ZMod 27)) ∈
      (⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 1 := by
    rw [Subgroup.top_lowerCentralSeries_one]
    have hcomm : ⁅g1, g2⁆ = SemidirectProduct.inl (Multiplicative.ofAdd (3 : ZMod 27)) := by
      ext
      · apply Additive.toMul.injective
        decide
      · apply Additive.toMul.injective
        decide
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hmem_ag : SemidirectProduct.inl (Multiplicative.ofAdd (9 : ZMod 27)) ∈
      ((⊤ : Subgroup Group.SemidirectZMod27ZMod9).lowerCentralSeries 1).agemo 3 1 := by
    have hpow : (SemidirectProduct.inl (Multiplicative.ofAdd (3 : ZMod 27)) :
        Group.SemidirectZMod27ZMod9) ^ (3 ^ 1) =
        SemidirectProduct.inl (Multiplicative.ofAdd (9 : ZMod 27)) := by
      rw [pow_one, ← map_pow, ← ofAdd_nsmul]
      rfl
    rw [← hpow]
    exact Subgroup.pow_mem_agemo hmem1
  intro heq
  rw [heq, semidirectZMod27ZMod9_lcs3_eq_bot, Subgroup.mem_bot] at hmem_ag
  have h9 := congrArg SemidirectProduct.left hmem_ag
  exact (by decide : Multiplicative.ofAdd (9 : ZMod 27) ≠ 1) h9

end BlackburnAgemoWitnesses

end Group

end
