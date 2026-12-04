module

public import PaperLib.Combinatorics.Additive.DihedralTwoReflection

import PaperLib.Combinatorics.Additive.CyclicGaoInverse
import Mathlib.Data.ZMod.Units

/-!
# Direct and Inverse Gao's Constant Theorems for Finite Dihedral Groups

This module proves the direct and inverse Gao's constant theorems for all finite dihedral groups
`DihedralGroup n` with `4 ≤ n`, showing `Group.gaoConstant (DihedralGroup n) = 3 * n`,
characterizing all `(2 * n)`-product-one-free sequences of length `3 * n - 1` (in coordinate,
generator-presentation, and group-transported forms), and establishing extremal single-element
replacement rigidity, building on `PaperLib.Combinatorics.Additive.DihedralTwoReflection`.

## Main declarations

- `DihedralGroup.hasProdOneSubseq_two_mul_of_three_mul_le_card`: every multiset over
  `DihedralGroup n` (`4 ≤ n`) of cardinality at least `3 * n` has a `(2 * n)`-product-one
  subsequence.
- `Multiset.not_hasProdOneSubseq_two_mul_iff_dihedral`,
  `Multiset.not_hasProdOneSubseq_two_mul_iff_dihedral_presentation`,
  `Multiset.not_hasProdOneSubseq_two_mul_iff_of_mulEquiv_dihedral`: extremal inverse theorems at
  length `3 * n - 1`.
- `DihedralGroup.gaoConstant_eq_three_mul`,
  `Group.gaoConstant_eq_three_mul_of_mulEquiv_dihedral`: exact evaluation `E(D_{2n}) = 3 * n`
  for `4 ≤ n`.
- `DihedralGroup.eq_of_not_hasProdOneSubseq_update`: replacement rigidity for extremal
  `(2 * n)`-product-one-free sequences.
-/

/-! ### Direct and inverse helper lemmas -/

section DirectAndInverseHelpers

open DihedralGroup

private lemma multiset_prod_map_ofAdd {n : ℕ} (T : Multiset (ZMod n)) :
    (T.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd T.sum := by
  induction T using Multiset.induction_on with
  | empty => rfl
  | cons _ _ ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, ofAdd_add]

private lemma hasProdOneSubseq_two_mul_of_rot_card_ge {n : ℕ} (hn : 4 ≤ n)
    {R F : Multiset (ZMod n)} (hR : 3 * n - 1 ≤ R.card) :
    (R.map r + F.map sr).HasProdOneSubseq (2 * n) := by
  have _ : NeZero n := ⟨by omega⟩
  have hcard_m : Nat.card (Multiplicative (ZMod n)) = n := by simp
  obtain ⟨T', hT'_le, hT'_c, hT'_1⟩ := Multiset.hasProdOneSubseq_two_mul_card_of_isCyclic
    (S := R.map Multiplicative.ofAdd) (by simpa [hcard_m] using hR)
  obtain ⟨T, hTR, rfl⟩ := Multiset.exists_le_of_le_map Multiplicative.ofAdd hT'_le
  have hprod := Multiset.isProdOne_iff_prod_eq_one.mp hT'_1
  rw [multiset_prod_map_ofAdd] at hprod
  exact hasProdOneSubseq_of_rot_zero_sum hTR (by simpa [hcard_m] using hT'_c)
    (Multiplicative.ofAdd.injective hprod)

private lemma sum_eq_zero_of_isProdOne_map_r {n : ℕ} {R : Multiset (ZMod n)}
    (h : (R.map r).IsProdOne) : R.sum = 0 := by
  rcases h with ⟨l, hl, hprod⟩
  obtain ⟨l', hl', rfl⟩ := Multiset.exists_list_of_coe_eq_map r hl
  rw [list_prod_map_r, ← r_zero] at hprod
  rw [← hl', Multiset.sum_coe]
  exact r.inj hprod

private lemma generators_form_of_dihedral {n : ℕ} (hn : 4 ≤ n) (α τ : DihedralGroup n)
    (hrel : α * τ = τ * α⁻¹)
    (hclos : Subgroup.closure ({α, τ} : Set (DihedralGroup n)) = ⊤) :
    (∃ d : ZMod n, IsUnit d ∧ α = r d) ∧ ∃ k : ZMod n, τ = sr k := by
  have hα_rot : ∃ d : ZMod n, α = r d := by
    cases α with
    | r d => exact ⟨d, rfl⟩
    | sr k =>
      exfalso
      have hcomm : sr k * τ = τ * sr k := by simpa [inv_sr] using hrel
      have hcent1 : Subgroup.closure ({sr k, τ} : Set (DihedralGroup n)) ≤
          Subgroup.centralizer {sr k, τ} := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl) y hy
        · rcases hy with rfl | rfl
          · rfl
          · exact hcomm.symm
        · rcases hy with rfl | rfl
          · exact hcomm
          · rfl
      rw [hclos] at hcent1
      have h0_cent := hcent1 (Subgroup.mem_top (sr 0))
      have hsr_cent : Subgroup.closure ({sr k, τ} : Set (DihedralGroup n)) ≤
          Subgroup.centralizer {sr 0} := by
        rw [Subgroup.closure_le]
        rintro x (hx | hx) _ hy
        · rw [hx, Set.mem_singleton_iff.mp hy]
          exact (h0_cent (sr k) (Set.mem_insert _ _)).symm
        · rw [hx, Set.mem_singleton_iff.mp hy]
          exact (h0_cent τ (Set.mem_insert_of_mem _ (Set.mem_singleton _))).symm
      rw [hclos] at hsr_cent
      have hr1 := hsr_cent (Subgroup.mem_top (r 1)) (sr 0) rfl
      simp only [r_mul_sr, sr_mul_r, zero_sub, zero_add] at hr1
      exact ZMod.one_ne_neg_one (n := n) (by omega) (sr.inj hr1)
  rcases hα_rot with ⟨d, rfl⟩
  have hτ_sr : ∃ k : ZMod n, τ = sr k := by
    cases τ with
    | sr k => exact ⟨k, rfl⟩
    | r m =>
      exfalso
      let Rsub : Subgroup (DihedralGroup n) :=
        { carrier := { g | ∃ i : ZMod n, g = r i }
          one_mem' := ⟨0, by simp⟩
          mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, by simp [r_mul_r]⟩
          inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, by simp⟩ }
      have hle : Subgroup.closure ({r d, r m} : Set (DihedralGroup n)) ≤ Rsub := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact ⟨d, rfl⟩
        · exact ⟨m, rfl⟩
      rw [hclos] at hle
      rcases hle (Subgroup.mem_top (sr 0)) with ⟨i, hi⟩
      exact absurd hi (by simp)
  rcases hτ_sr with ⟨k, rfl⟩
  have hd_unit : IsUnit d := by
    let Sd : Subgroup (DihedralGroup n) :=
      { carrier := { g | ∃ j : ZMod n, g = r (j * d) ∨ g = sr (k + j * d) }
        one_mem' := ⟨0, Or.inl (by simp)⟩
        mul_mem' := by
          rintro _ _ ⟨j₁, rfl | rfl⟩ ⟨j₂, rfl | rfl⟩
          · exact ⟨j₁ + j₂, Or.inl (by simp [r_mul_r, add_mul])⟩
          · exact ⟨j₂ - j₁, Or.inr (congrArg sr (by ring))⟩
          · exact ⟨j₁ + j₂, Or.inr (by simp [sr_mul_r, add_mul, add_assoc])⟩
          · exact ⟨j₂ - j₁, Or.inl (congrArg r (by ring))⟩
        inv_mem' := by
          rintro _ ⟨j, rfl | rfl⟩
          · exact ⟨-j, Or.inl (by simp)⟩
          · exact ⟨j, Or.inr (by simp)⟩ }
    have hle : Subgroup.closure ({r d, sr k} : Set (DihedralGroup n)) ≤ Sd := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨1, Or.inl (by simp)⟩
      · exact ⟨0, Or.inr (by simp)⟩
    rw [hclos] at hle
    rcases hle (Subgroup.mem_top (r 1)) with ⟨j, hj | hj⟩
    · exact isUnit_iff_exists_inv'.mpr ⟨j, (r.inj hj).symm⟩
    · exact absurd hj (by simp)
  exact ⟨⟨d, hd_unit, rfl⟩, ⟨k, rfl⟩⟩

private lemma closure_r_one_sr_zero (n : ℕ) :
    Subgroup.closure ({r (1 : ZMod n), sr (0 : ZMod n)} : Set (DihedralGroup n)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have hr : r (1 : ZMod n) ∈ Subgroup.closure
      ({r (1 : ZMod n), sr (0 : ZMod n)} : Set _) := Subgroup.subset_closure (by simp)
  have hsr : sr (0 : ZMod n) ∈ Subgroup.closure
      ({r (1 : ZMod n), sr (0 : ZMod n)} : Set _) := Subgroup.subset_closure (by simp)
  cases g with
  | r i =>
    rw [← show (r (1 : ZMod n)) ^ (ZMod.cast i : ℤ) = r i by simp [r_zpow]]; exact zpow_mem hr _
  | sr i =>
    rw [← show sr (0 : ZMod n) * (r (1 : ZMod n)) ^ (ZMod.cast i : ℤ) = sr i by
      simp [r_zpow, sr_mul_r]]
    exact mul_mem hsr (zpow_mem hr _)

private lemma isUnit_intCast_sub_iff_gcd_eq_one {n : ℕ} (t₁ t₂ : ℤ) :
    IsUnit (((t₁ : ZMod n) - (t₂ : ZMod n))) ↔ Int.gcd (t₁ - t₂) n = 1 := by
  rw [← Int.cast_sub, ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm,
    Int.isCoprime_iff_gcd_eq_one]

end DirectAndInverseHelpers

/-! ### Direct theorem, inverse characterizations, and Gao's constant -/

namespace DihedralGroup

/-- **Direct `3 * n` product-one theorem for `DihedralGroup n`**: for `4 ≤ n`, every multiset
over `DihedralGroup n` of cardinality at least `3 * n` has a `(2 * n)`-product-one subsequence. -/
public theorem hasProdOneSubseq_two_mul_of_three_mul_le_card {n : ℕ} (hn : 4 ≤ n)
    {S : Multiset (DihedralGroup n)} (hS : 3 * n ≤ S.card) :
    S.HasProdOneSubseq (2 * n) := by
  obtain ⟨S₀, hS₀_le, hS₀_c⟩ := Multiset.exists_submultiset_card_eq hS
  suffices S₀.HasProdOneSubseq (2 * n) from this.mono hS₀_le
  rcases exists_rot_refl_decomp S₀ with ⟨R, F, rfl⟩
  have hcard : R.card + F.card = 3 * n := by simpa using hS₀_c
  rcases (by omega : F.card ≤ 1 ∨ F.card = 2 ∨ 3 ≤ F.card) with hF1 | hF2 | hF3
  · exact hasProdOneSubseq_two_mul_of_rot_card_ge hn (by omega)
  · obtain ⟨x, hx⟩ :=
      Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < R.card))
    rcases Multiset.exists_cons_of_mem hx with ⟨R', rfl⟩
    have hsub : R'.map r + F.map sr ≤ (x ::ₘ R').map r + F.map sr :=
      add_le_add (Multiset.map_le_map (Multiset.le_cons_self R' x)) le_rfl
    exact (hasProdOneSubseq_two_mul_of_two_sr hn (by simp at hcard ⊢; omega) (by omega)).mono hsub
  · obtain ⟨y, hy⟩ :=
      Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < F.card))
    rcases Multiset.exists_cons_of_mem hy with ⟨F', rfl⟩
    have hsub : R.map r + F'.map sr ≤ R.map r + (y ::ₘ F').map sr :=
      add_le_add le_rfl (Multiset.map_le_map (Multiset.le_cons_self F' y))
    exact (hasProdOneSubseq_two_mul_of_two_sr hn (by simp at hcard ⊢; omega)
      (by simp at hF3 ⊢; omega)).mono hsub

end DihedralGroup

namespace Multiset

open DihedralGroup

/-- **Coordinate inverse theorem for `DihedralGroup n` at length `3 * n - 1`**: for `4 ≤ n`,
a multiset `S` over `DihedralGroup n` of cardinality `3 * n - 1` has no `(2 * n)`-product-one
subsequence if and only if
`S = replicate (2 * n - 1) (r t₁) + replicate (n - 1) (r t₂) + {sr t₃}` with
`Nat.Coprime (t₁ - t₂).val n`. -/
public theorem not_hasProdOneSubseq_two_mul_iff_dihedral {n : ℕ} (hn : 4 ≤ n)
    {S : Multiset (DihedralGroup n)} (hS : S.card = 3 * n - 1) :
    ¬ S.HasProdOneSubseq (2 * n) ↔
      ∃ t₁ t₂ t₃ : ZMod n, Nat.Coprime (t₁ - t₂).val n ∧
        S = replicate (2 * n - 1) (r t₁) + replicate (n - 1) (r t₂) + {sr t₃} := by
  have _ : NeZero n := ⟨by omega⟩
  constructor
  · intro hno
    rcases exists_rot_refl_decomp S with ⟨R, F, rfl⟩
    have hcard : R.card + F.card = 3 * n - 1 := by simpa using hS
    by_cases hF2 : 2 ≤ F.card
    · exact absurd (hasProdOneSubseq_two_mul_of_two_sr hn hcard hF2) hno
    · by_cases hF0 : F.card = 0
      · exact absurd (hasProdOneSubseq_two_mul_of_rot_card_ge hn (by omega)) hno
      · obtain ⟨t₃, rfl⟩ := Multiset.card_eq_one.mp (by omega : F.card = 1)
        have hRc : R.card = 3 * n - 2 := by simp at hcard; omega
        have hRno : ¬ ∃ T ≤ R, T.card = 2 * n ∧ T.sum = 0 := by
          rintro ⟨T, hTR, hTc, hTs⟩
          exact hno (hasProdOneSubseq_of_rot_zero_sum hTR hTc hTs)
        obtain ⟨t₁, t₂, hunit, hR_eq⟩ :=
          (ZMod.not_exists_submultiset_two_mul_card_sum_eq_zero_iff (by omega) hRc).mp hRno
        have hcop : Nat.Coprime (t₁ - t₂).val n := by
          rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact ⟨t₁, t₂, t₃, hcop, by rw [hR_eq]; simp⟩
  · rintro ⟨t₁, t₂, t₃, hcop, rfl⟩ ⟨T, hTS, hTc, hT1⟩
    rcases exists_rot_refl_decomp T with ⟨R', F', rfl⟩
    have hS_eq : replicate (2 * n - 1) (r t₁) + replicate (n - 1) (r t₂) + {sr t₃} =
        (replicate (2 * n - 1) t₁ + replicate (n - 1) t₂).map r +
          ({t₃} : Multiset (ZMod n)).map sr := by simp
    rw [hS_eq] at hTS
    obtain ⟨hR', hF'⟩ := le_of_map_r_add_sr hTS
    have hFeven := even_refl_card_of_isProdOne hT1
    have hFc_le : F'.card ≤ 1 := by simpa using Multiset.card_le_card hF'
    have hFc0 : F'.card = 0 := by rcases hFeven with ⟨k, hk⟩; omega
    have hF'0 : F' = 0 := Multiset.card_eq_zero.mp hFc0
    rw [hF'0, Multiset.map_zero, add_zero] at hTc hT1
    have hsum0 := sum_eq_zero_of_isProdOne_map_r hT1
    have hunit : IsUnit (t₁ - t₂) := by
      rw [← ZMod.natCast_zmod_val (t₁ - t₂), ZMod.isUnit_iff_coprime]; exact hcop
    exact (ZMod.not_exists_submultiset_two_mul_card_sum_eq_zero_iff (by omega)
      (by simp; omega)).mpr ⟨t₁, t₂, hunit, rfl⟩ ⟨R', hR', by simpa using hTc, hsum0⟩

/-- **Generator-presentation inverse theorem for `DihedralGroup n`**: for `4 ≤ n`, a multiset
`S` over `DihedralGroup n` of cardinality `3 * n - 1` has no `(2 * n)`-product-one subsequence
if and only if there exist dihedral generators `α, τ` (`τ ^ 2 = 1`, `α ^ n = 1`,
`α * τ = τ * α⁻¹`, `Subgroup.closure {α, τ} = ⊤`) such that
`S = replicate (2 * n - 1) (α ^ t₁) + replicate (n - 1) (α ^ t₂) + {τ * α ^ t₃}` with
`Int.gcd (t₁ - t₂) n = 1`. -/
public theorem not_hasProdOneSubseq_two_mul_iff_dihedral_presentation {n : ℕ} (hn : 4 ≤ n)
    {S : Multiset (DihedralGroup n)} (hS : S.card = 3 * n - 1) :
    ¬ S.HasProdOneSubseq (2 * n) ↔
      ∃ α τ : DihedralGroup n,
        τ ^ 2 = 1 ∧ α ^ n = 1 ∧ α * τ = τ * α⁻¹ ∧
        Subgroup.closure ({α, τ} : Set (DihedralGroup n)) = ⊤ ∧
        ∃ t₁ t₂ t₃ : ℤ, Int.gcd (t₁ - t₂) n = 1 ∧
          S = replicate (2 * n - 1) (α ^ t₁) + replicate (n - 1) (α ^ t₂) +
            {τ * α ^ t₃} := by
  have _ : NeZero n := ⟨by omega⟩
  rw [not_hasProdOneSubseq_two_mul_iff_dihedral hn hS]
  constructor
  · rintro ⟨t₁, t₂, t₃, hcop, rfl⟩
    refine ⟨r 1, sr 0, by simp [sq],
      by rw [r_pow, one_mul, ZMod.natCast_self, r_zero],
      by simp [r_mul_sr, sr_mul_r], closure_r_one_sr_zero n,
      t₁.val, t₂.val, t₃.val, ?_, ?_⟩
    · rw [← isUnit_intCast_sub_iff_gcd_eq_one, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← ZMod.natCast_zmod_val (t₁ - t₂),
        ZMod.isUnit_iff_coprime]
      exact hcop
    · simp [sr_mul_r]
  · rintro ⟨α, τ, _, _, hrel, hclos, t₁, t₂, t₃, hgcd, rfl⟩
    rcases generators_form_of_dihedral hn α τ hrel hclos with ⟨⟨d, hd, rfl⟩, ⟨k, rfl⟩⟩
    refine ⟨d * (t₁ : ZMod n), d * (t₂ : ZMod n), k + d * (t₃ : ZMod n), ?_, ?_⟩
    · have hunit_sub : IsUnit ((t₁ : ZMod n) - (t₂ : ZMod n)) :=
        (isUnit_intCast_sub_iff_gcd_eq_one t₁ t₂).mpr hgcd
      have hunit_mul : IsUnit (d * (t₁ : ZMod n) - d * (t₂ : ZMod n)) := by
        rw [← mul_sub]; exact hd.mul hunit_sub
      rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    · simp [r_zpow, sr_mul_r]

/-- **Generator-presentation inverse theorem for groups isomorphic to `DihedralGroup n`**:
transferred version of `Multiset.not_hasProdOneSubseq_two_mul_iff_dihedral_presentation` along
a multiplicative equivalence `e : G ≃* DihedralGroup n`. -/
public theorem not_hasProdOneSubseq_two_mul_iff_of_mulEquiv_dihedral {G : Type*} [Group G]
    {n : ℕ} (hn : 4 ≤ n) (e : G ≃* DihedralGroup n) {S : Multiset G} (hS : S.card = 3 * n - 1) :
    ¬ S.HasProdOneSubseq (2 * n) ↔
      ∃ α τ : G,
        τ ^ 2 = 1 ∧ α ^ n = 1 ∧ α * τ = τ * α⁻¹ ∧
        Subgroup.closure ({α, τ} : Set G) = ⊤ ∧
        ∃ t₁ t₂ t₃ : ℤ, Int.gcd (t₁ - t₂) n = 1 ∧
          S = replicate (2 * n - 1) (α ^ t₁) + replicate (n - 1) (α ^ t₂) +
            {τ * α ^ t₃} := by
  rw [← hasProdOneSubseq_map_mulEquiv_iff e,
    not_hasProdOneSubseq_two_mul_iff_dihedral_presentation hn (by simpa using hS)]
  constructor
  · rintro ⟨α', τ', hτ'2, hα'n, hrel, hclos, t₁, t₂, t₃, hgcd, hmap⟩
    refine ⟨e.symm α', e.symm τ', ?_, ?_, ?_, ?_, t₁, t₂, t₃, hgcd, ?_⟩
    · rw [← map_pow, hτ'2, map_one]
    · rw [← map_pow, hα'n, map_one]
    · rw [← map_mul, ← map_inv, ← map_mul, hrel]
    · have him : Subgroup.map e.symm.toMonoidHom
          (Subgroup.closure ({α', τ'} : Set (DihedralGroup n))) =
          Subgroup.closure ({e.symm α', e.symm τ'} : Set G) := by
        rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, Set.image_pair]
      rw [← him, hclos]; exact Subgroup.map_top_of_surjective _ e.symm.surjective
    · have hS_back : (S.map e).map e.symm = S := by simp
      rw [← hS_back, hmap]; simp
  · rintro ⟨α, τ, hτ2, hαn, hrel, hclos, t₁, t₂, t₃, hgcd, rfl⟩
    refine ⟨e α, e τ, ?_, ?_, ?_, ?_, t₁, t₂, t₃, hgcd, ?_⟩
    · rw [← map_pow, hτ2, map_one]
    · rw [← map_pow, hαn, map_one]
    · rw [← map_mul, ← map_inv, ← map_mul, hrel]
    · have him : Subgroup.map e.toMonoidHom (Subgroup.closure ({α, τ} : Set G)) =
          Subgroup.closure ({e α, e τ} : Set (DihedralGroup n)) := by
        rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, Set.image_pair]
      rw [← him, hclos]; exact Subgroup.map_top_of_surjective _ e.surjective
    · simp

end Multiset

namespace DihedralGroup

/-- **Gao's constant of finite dihedral groups (`4 ≤ n`)**:
`Group.gaoConstant (DihedralGroup n) = 3 * n`. -/
public theorem gaoConstant_eq_three_mul {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    Group.gaoConstant (DihedralGroup n) = 3 * n := by
  rw [Group.gaoConstant_eq_iff, DihedralGroup.nat_card]
  refine ⟨by omega, fun _ hS ↦ hasProdOneSubseq_two_mul_of_three_mul_le_card hn hS, ?_⟩
  let S : Multiset (DihedralGroup n) :=
    Multiset.replicate (2 * n - 1) (r 0) + Multiset.replicate (n - 1) (r 1) + {sr 0}
  refine ⟨S, by simp [S]; omega, ?_⟩
  rw [Multiset.not_hasProdOneSubseq_two_mul_iff_dihedral hn (by simp [S]; omega)]
  refine ⟨0, 1, 0, ?_, rfl⟩
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, zero_sub]
  exact (isUnit_one (M := ZMod n)).neg

private lemma count_r_extremal {n : ℕ} {p q t x : ZMod n} (hpq : p ≠ q) :
    (Multiset.replicate (2 * n - 1) (r p) +
      Multiset.replicate (n - 1) (r q) + {sr t}).count (r x) =
      if x = p then 2 * n - 1 else if x = q then n - 1 else 0 := by
  classical
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_replicate, Multiset.count_singleton]
  by_cases hxp : x = p
  · subst hxp
    simp [hpq.symm]
  · by_cases hxq : x = q
    · subst hxq
      simp [Ne.symm hxp, hxp]
    · simp [Ne.symm hxp, Ne.symm hxq, hxp, hxq]

/-- **Replacement rigidity for extremal dihedral sequences**: for `4 ≤ n` and distinct
`a, b : ZMod n`, if replacing a single rotation `r x` (`x = a` or `x = b`) in the extremal
`(2 * n)`-product-one-free sequence
`M := replicate (2 * n - 1) (r a) + replicate (n - 1) (r b) + {sr c}` by `g` yields a
sequence with no `(2 * n)`-product-one subsequence, then `g = r x`. -/
public theorem eq_of_not_hasProdOneSubseq_update {n : ℕ} (hn : 4 ≤ n) {a b c x : ZMod n}
    (hab : a ≠ b) (hx : x = a ∨ x = b) {g : DihedralGroup n}
    (hno : ¬ (g ::ₘ (Multiset.replicate (2 * n - 1) (r a) +
      Multiset.replicate (n - 1) (r b) + {sr c} - {r x})).HasProdOneSubseq (2 * n)) :
    g = r x := by
  classical
  set M : Multiset (DihedralGroup n) :=
    Multiset.replicate (2 * n - 1) (r a) + Multiset.replicate (n - 1) (r b) + {sr c}
  set M' : Multiset (DihedralGroup n) := g ::ₘ (M - {r x})
  have hx_mem : r x ∈ M := by
    rcases hx with rfl | rfl
    · refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ?_)))
      exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    · refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
      exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  have hM_card : M.card = 3 * n - 1 := by simp [M]; omega
  have hM'_card : M'.card = 3 * n - 1 := by
    have hle : ({r x} : Multiset (DihedralGroup n)) ≤ M := Multiset.singleton_le.mpr hx_mem
    rw [Multiset.card_cons, Multiset.card_sub hle, Multiset.card_singleton, hM_card]
    omega
  obtain ⟨a', b', c', hcop, hM'_eq⟩ :=
    (Multiset.not_hasProdOneSubseq_two_mul_iff_dihedral hn hM'_card).mp hno
  have ha'b' : a' ≠ b' := by
    intro heq
    have hzero : (0 : ZMod n).val = 0 := ZMod.val_zero
    rw [heq, sub_self, hzero, Nat.coprime_zero_left] at hcop
    omega
  have hr_ne_sr : ∀ u v : ZMod n, r u ≠ sr v := by simp
  have hsr_mem : ∀ {y : ZMod n}, sr y ∈ M' → y = c' := by
    intro y hy
    rw [hM'_eq] at hy
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hy
    rcases hy with (⟨_, h⟩ | ⟨_, h⟩) | h
    · exact absurd h.symm (hr_ne_sr a' y)
    · exact absurd h.symm (hr_ne_sr b' y)
    · exact sr.inj h
  have hM'_refl : ∀ d : ZMod n, g = sr d → False := by
    intro d hgd
    have hdc' : d = c' := hsr_mem (hgd ▸ Multiset.mem_cons_self _ _)
    have hc_sub : 1 ≤ (M - {r x}).count (sr c) := by
      rw [Multiset.count_sub]
      have hc_M : M.count (sr c) = 1 := by
        rw [show M = Multiset.replicate (2 * n - 1) (r a) + Multiset.replicate (n - 1) (r b) +
          {sr c} from rfl, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
          Multiset.count_replicate, Multiset.count_singleton]
        simp
      have hc_rx : ({r x} : Multiset (DihedralGroup n)).count (sr c) = 0 := by
        rw [Multiset.count_singleton]; simp
      omega
    have hsc_mem : sr c ∈ M - {r x} := Multiset.count_pos.mp (by omega)
    have hcc' : c = c' := hsr_mem (Multiset.mem_cons_of_mem hsc_mem)
    have hcnt_lhs : 2 ≤ M'.count (sr c') := by
      rw [show M' = g ::ₘ (M - {r x}) from rfl, hgd, hdc', Multiset.count_cons_self, ← hcc']
      omega
    have hcnt_rhs : (Multiset.replicate (2 * n - 1) (r a') +
        Multiset.replicate (n - 1) (r b') + {sr c'}).count (sr c') = 1 := by
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_replicate, Multiset.count_singleton]
      simp
    rw [hM'_eq, hcnt_rhs] at hcnt_lhs
    omega
  cases g with
  | sr d => exact False.elim (hM'_refl d rfl)
  | r d =>
    by_cases hdx : d = x
    · rw [hdx]
    · exfalso
      have hcnt_lhs : M'.count (r x) = M.count (r x) - 1 := by
        rw [show M' = r d ::ₘ (M - {r x}) from rfl,
          Multiset.count_cons_of_ne (fun h ↦ hdx (r.inj h).symm),
          Multiset.count_sub, Multiset.count_singleton_self]
      rw [hM'_eq, count_r_extremal ha'b', show M = Multiset.replicate (2 * n - 1) (r a) +
        Multiset.replicate (n - 1) (r b) + {sr c} from rfl, count_r_extremal hab] at hcnt_lhs
      rcases hx with rfl | rfl
      · simp only [↓reduceIte] at hcnt_lhs
        split_ifs at hcnt_lhs <;> omega
      · simp only [hab.symm, ↓reduceIte] at hcnt_lhs
        split_ifs at hcnt_lhs <;> omega

end DihedralGroup

namespace Group

/-- Any finite group isomorphic to `DihedralGroup n` (`4 ≤ n`) has Gao's constant `3 * n`. -/
public theorem gaoConstant_eq_three_mul_of_mulEquiv_dihedral {G : Type*} [Group G] [Finite G]
    {n : ℕ} [NeZero n] (hn : 4 ≤ n) (e : G ≃* DihedralGroup n) :
    Group.gaoConstant G = 3 * n :=
  (Group.gaoConstant_congr e).trans (DihedralGroup.gaoConstant_eq_three_mul hn)

end Group
