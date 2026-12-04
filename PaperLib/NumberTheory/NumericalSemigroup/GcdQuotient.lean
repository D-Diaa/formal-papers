module

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import PaperLib.NumberTheory.NumericalSemigroup.Quotient

/-!
# Irredundant Generators and Greatest-Common-Divisor Quotients

This module develops irredundancy characterizations for `AddSubmonoid.minimalGenerators` and
`AddSubmonoid.embeddingDimension` on arbitrary additive submonoids `S : AddSubmonoid ℕ`, together
with greatest-common-divisor rescaling via `S.numericalQuotient (Nat.setGcd S)` reducing any
nontrivial submonoid `S ≠ ⊥` to a numerical semigroup and transporting Apéry sets and Selmer's
Frobenius formula across division by `Nat.setGcd S`, proved under standard Lean axioms.

## Main declarations

- `AddSubmonoid.minimalGenerators_bot`, `AddSubmonoid.embeddingDimension_bot`,
  `AddSubmonoid.embeddingDimension_eq_zero_iff`, `AddSubmonoid.embeddingDimension_pos_iff`:
  boundary characterizations at `⊥`.
- `AddSubmonoid.minimalGenerators_eq_of_closure_eq`,
  `AddSubmonoid.embeddingDimension_eq_ncard_of_closure_eq`,
  `AddSubmonoid.minimalGenerators_closure_image_Iio`,
  `AddSubmonoid.embeddingDimension_closure_image_Iio`,
  `AddSubmonoid.embeddingDimension_closure_two_three`: irredundancy criteria for minimal generating
  sets, strictly increasing generating sequences, and concrete `⟨2, 3⟩` evaluation.
- `AddSubmonoid.setGcd_pos_of_ne_bot`, `AddSubmonoid.numericalQuotient_bot`,
  `AddSubmonoid.numericalQuotient_setGcd_bot`, `AddSubmonoid.numericalQuotient_setGcd_eq_self`,
  `AddSubmonoid.setGcd_numericalQuotient_setGcd`,
  `AddSubmonoid.isNumericalSemigroup_numericalQuotient_setGcd`,
  `AddSubmonoid.coe_eq_image_mul_setGcd`,
  `AddSubmonoid.mem_aperySet_numericalQuotient_setGcd_iff`,
  `AddSubmonoid.aperySet_eq_image_mul_setGcd`,
  `AddSubmonoid.numericalQuotient_setGcd_closure_four_six`: greatest-common-divisor quotient
  reduction of `AddSubmonoid ℕ` to numerical semigroups and Apéry-set transport.
- `AddSubmonoid.numericalFrobenius_eq_sub_of_isGreatest_aperySet`,
  `AddSubmonoid.numericalFrobenius_numericalQuotient_setGcd_eq_sub_div`,
  `AddSubmonoid.numericalFrobenius_numericalQuotient_setGcd_eq_intDiv`,
  `AddSubmonoid.mul_numericalGenus_add_eq_sum_aperySet`: greatest-element Selmer Frobenius formulas
  for numerical semigroups and greatest-common-divisor quotients, plus natural-number Selmer genus
  identity.
-/

public section

namespace AddSubmonoid

private lemma ncard_Iio_nat (n : ℕ) : (Set.Iio n).ncard = n := by
  have hcoe : (Finset.range n : Set ℕ) = Set.Iio n := Finset.coe_range n
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]

section IrredundantGenerators

/-- The trivial submonoid `⊥ : AddSubmonoid ℕ` has no minimal generators. -/
@[simp, grind =]
theorem minimalGenerators_bot : (⊥ : AddSubmonoid ℕ).minimalGenerators = ∅ := by
  ext n
  simp only [mem_minimalGenerators_iff, isMinimalGenerator_iff, mem_bot, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hn hpos
  omega

/-- The trivial submonoid `⊥ : AddSubmonoid ℕ` has embedding dimension `0`. -/
@[simp, grind =]
theorem embeddingDimension_bot : (⊥ : AddSubmonoid ℕ).embeddingDimension = 0 := by
  rw [embeddingDimension_def, minimalGenerators_bot, Set.ncard_empty]

/-- An additive submonoid `S : AddSubmonoid ℕ` has embedding dimension `0` if and only if
`S = ⊥`. -/
theorem embeddingDimension_eq_zero_iff (S : AddSubmonoid ℕ) :
    S.embeddingDimension = 0 ↔ S = ⊥ := by
  constructor
  · intro h
    rw [embeddingDimension_def, Set.ncard_eq_zero S.finite_minimalGenerators] at h
    rw [← S.closure_minimalGenerators, h, closure_empty]
  · rintro rfl
    exact embeddingDimension_bot

/-- An additive submonoid `S : AddSubmonoid ℕ` has positive embedding dimension if and only if
`S ≠ ⊥`. -/
theorem embeddingDimension_pos_iff (S : AddSubmonoid ℕ) : 0 < S.embeddingDimension ↔ S ≠ ⊥ :=
  Nat.pos_iff_ne_zero.trans (embeddingDimension_eq_zero_iff S).not

private lemma mem_closure_sdiff_singleton_of_lt {G : Set ℕ} {g a : ℕ} (ha : a ∈ closure G)
    (hlt : a < g) : a ∈ closure (G \ {g}) := by
  induction ha using closure_induction with
  | mem x hx => exact subset_closure ⟨hx, hlt.ne⟩
  | zero => exact zero_mem _
  | add x y _ _ ihx ihy => exact add_mem (ihx (by omega)) (ihy (by omega))

/-- An irredundant generating set `G` of `S : AddSubmonoid ℕ` coincides with
`S.minimalGenerators`. -/
theorem minimalGenerators_eq_of_closure_eq {S : AddSubmonoid ℕ} {G : Set ℕ}
    (hclos : closure G = S) (hmin : ∀ g ∈ G, g ∉ closure (G \ {g})) :
    S.minimalGenerators = G := by
  refine Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq hclos) fun g hg ↦ ?_
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨hclos ▸ subset_closure hg, ?_, fun a ha b hb hapos hbpos hab ↦ ?_⟩
  · by_contra hle
    have hg0 : g = 0 := by omega
    subst hg0
    exact hmin 0 hg (zero_mem _)
  · have ha' : a ∈ closure (G \ {g}) :=
      mem_closure_sdiff_singleton_of_lt (hclos.symm ▸ ha) (by omega)
    have hb' : b ∈ closure (G \ {g}) :=
      mem_closure_sdiff_singleton_of_lt (hclos.symm ▸ hb) (by omega)
    have hab' : a + b ∈ closure (G \ {g}) := add_mem ha' hb'
    exact hmin g hg (hab ▸ hab')

/-- If `G` is a finite irredundant generating set of `S : AddSubmonoid ℕ`, then
`S.embeddingDimension = G.ncard`. -/
theorem embeddingDimension_eq_ncard_of_closure_eq {S : AddSubmonoid ℕ} {G : Set ℕ}
    (hfin : G.Finite) (hclos : closure G = S) (hmin : ∀ g ∈ G, g ∉ closure (G \ {g})) :
    S.embeddingDimension = G.ncard := by
  have heq : S.minimalGenerators = G := minimalGenerators_eq_of_closure_eq hclos hmin
  rw [embeddingDimension_def, Set.ncard_eq_toFinset_card _ (finite_minimalGenerators S),
    Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  ext x
  simp [heq]

/-- If `u : ℕ → ℕ` is strictly monotone, `{u k | k < m}` generates `S`, and each `u k` (`k < m`)
is outside the submonoid generated by `{u j | j < k}`, then `S.minimalGenerators = u '' Set.Iio m`.
-/
theorem minimalGenerators_closure_image_Iio {S : AddSubmonoid ℕ} {u : ℕ → ℕ} (hu : StrictMono u)
    (m : ℕ) (hgen : closure (u '' Set.Iio m) = S)
    (hirred : ∀ k < m, u k ∉ closure (u '' Set.Iio k)) :
    S.minimalGenerators = u '' Set.Iio m := by
  refine minimalGenerators_eq_of_closure_eq hgen ?_
  rintro _ ⟨k, hk, rfl⟩ hmem
  have hk_mem : ∀ x ∈ closure ((u '' Set.Iio m) \ {u k}), x ≤ u k →
      x ∈ closure (u '' Set.Iio k) := by
    intro x hx hle
    induction hx using closure_induction with
    | mem y hy =>
      rcases hy with ⟨⟨j, -, rfl⟩, hyne⟩
      have hjk : j ≤ k := hu.le_iff_le.mp hle
      have hjne : j ≠ k := fun h ↦ hyne (congrArg u h)
      exact subset_closure ⟨j, lt_of_le_of_ne hjk hjne, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ iha ihb =>
      exact add_mem (iha (by omega)) (ihb (by omega))
  exact hirred k hk (hk_mem (u k) hmem le_rfl)

/-- If `u : ℕ → ℕ` is strictly monotone, `{u k | k < m}` generates `S`, and each `u k` (`k < m`)
is outside the submonoid generated by `{u j | j < k}`, then `S` has embedding dimension `m`. -/
theorem embeddingDimension_closure_image_Iio {S : AddSubmonoid ℕ} {u : ℕ → ℕ} (hu : StrictMono u)
    (m : ℕ) (hgen : closure (u '' Set.Iio m) = S)
    (hirred : ∀ k < m, u k ∉ closure (u '' Set.Iio k)) :
    S.embeddingDimension = m := by
  rw [embeddingDimension_def, minimalGenerators_closure_image_Iio hu m hgen hirred,
    Set.ncard_image_of_injective _ hu.injective, ncard_Iio_nat]

/-- Concrete witness: the numerical semigroup `⟨2, 3⟩` has embedding dimension `2`. -/
theorem embeddingDimension_closure_two_three :
    (closure ({2, 3} : Set ℕ)).embeddingDimension = 2 := by
  have hmin : ∀ g ∈ ({2, 3} : Set ℕ), g ∉ closure (({2, 3} : Set ℕ) \ {g}) := by
    rintro g (rfl | rfl) hg
    · have h3 : closure (({2, 3} : Set ℕ) \ {2}) = closure ({3} : Set ℕ) := by
        congr 1; ext n; simp
      rw [h3] at hg
      have hdvd : 3 ∣ (2 : ℕ) :=
        closure_induction (fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]) (dvd_zero 3)
          (fun _ _ _ _ ↦ dvd_add) hg
      norm_num at hdvd
    · have h2 : closure (({2, 3} : Set ℕ) \ {3}) = closure ({2} : Set ℕ) := by
        congr 1; ext n; simp
      rw [h2] at hg
      have hdvd : 2 ∣ (3 : ℕ) :=
        closure_induction (fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]) (dvd_zero 2)
          (fun _ _ _ _ ↦ dvd_add) hg
      norm_num at hdvd
  rw [embeddingDimension_eq_ncard_of_closure_eq (Set.toFinite _) rfl hmin,
    Set.ncard_pair (by decide : (2 : ℕ) ≠ 3)]

end IrredundantGenerators

section GcdQuotient

/-- Every nontrivial submonoid `S ≠ ⊥` of `ℕ` has positive `Nat.setGcd S`. -/
theorem setGcd_pos_of_ne_bot {S : AddSubmonoid ℕ} (hS : S ≠ ⊥) : 0 < Nat.setGcd S := by
  refine Nat.pos_iff_ne_zero.mpr fun h0 ↦ hS ?_
  have hsub : (S : Set ℕ) ⊆ {0} := Nat.setGcd_eq_zero_iff.mp h0
  exact le_antisymm (fun n hn ↦ hsub hn) bot_le

/-- Quotient of the trivial submonoid `⊥ : AddSubmonoid ℕ` by `d : ℕ`. -/
theorem numericalQuotient_bot (d : ℕ) :
    (⊥ : AddSubmonoid ℕ).numericalQuotient d = if d = 0 then ⊤ else ⊥ := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [numericalQuotient_zero]
  · simp only [hd, ↓reduceIte]
    ext n
    simp [mem_numericalQuotient_iff, hd]

/-- Rescaling `⊥ : AddSubmonoid ℕ` by `Nat.setGcd ⊥ = 0` yields `⊤`. -/
theorem numericalQuotient_setGcd_bot :
    (⊥ : AddSubmonoid ℕ).numericalQuotient (Nat.setGcd (⊥ : AddSubmonoid ℕ)) = ⊤ := by
  have hgcd : Nat.setGcd (⊥ : AddSubmonoid ℕ) = 0 :=
    Nat.setGcd_eq_zero_iff.mpr (by simp)
  rw [hgcd, numericalQuotient_zero]

/-- Every numerical semigroup is fixed under quotienting by `Nat.setGcd S = 1`. -/
theorem numericalQuotient_setGcd_eq_self {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.numericalQuotient (Nat.setGcd S) = S := by
  rw [(isNumericalSemigroup_iff_setGcd S).mp hS, numericalQuotient_one]

/-- For any nontrivial submonoid `S ≠ ⊥` of `ℕ`, the quotient `S.numericalQuotient (Nat.setGcd S)`
has greatest common divisor `1`. -/
theorem setGcd_numericalQuotient_setGcd {S : AddSubmonoid ℕ} (hS : S ≠ ⊥) :
    Nat.setGcd (S.numericalQuotient (Nat.setGcd S)) = 1 := by
  set d := Nat.setGcd S
  set g := Nat.setGcd (S.numericalQuotient d)
  have hd_pos : 0 < d := setGcd_pos_of_ne_bot hS
  have hdvd_S : ∀ n ∈ S, d * g ∣ n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.setGcd_dvd_of_mem hn
    have hk_mem : k ∈ S.numericalQuotient d := mem_numericalQuotient_iff.mpr hn
    exact mul_dvd_mul_left d (Nat.setGcd_dvd_of_mem hk_mem)
  have hdg : d * g ∣ d * 1 := by
    rw [mul_one]
    exact Nat.dvd_setGcd_iff.mpr hdvd_S
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hd_pos hdg)

/-- For any nontrivial submonoid `S ≠ ⊥` of `ℕ`, `S.numericalQuotient (Nat.setGcd S)` is a
numerical semigroup. -/
theorem isNumericalSemigroup_numericalQuotient_setGcd {S : AddSubmonoid ℕ} (hS : S ≠ ⊥) :
    (S.numericalQuotient (Nat.setGcd S)).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_iff_setGcd, setGcd_numericalQuotient_setGcd hS]

/-- Every `S : AddSubmonoid ℕ` equals the image of `S.numericalQuotient (Nat.setGcd S)` under left
multiplication by `Nat.setGcd S`. -/
theorem coe_eq_image_mul_setGcd (S : AddSubmonoid ℕ) :
    (S : Set ℕ) = (Nat.setGcd S * ·) '' (S.numericalQuotient (Nat.setGcd S) : Set ℕ) := by
  ext s
  simp only [SetLike.mem_coe, Set.mem_image, mem_numericalQuotient_iff]
  constructor
  · intro hs
    obtain ⟨k, rfl⟩ := Nat.setGcd_dvd_of_mem hs
    exact ⟨k, hs, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact hk

/-- For `S ≠ ⊥` and `x ∈ S`, `k` belongs to `(S.numericalQuotient d).aperySet (x / d)` (where
`d = Nat.setGcd S`) if and only if `d * k ∈ S.aperySet x`. -/
theorem mem_aperySet_numericalQuotient_setGcd_iff {S : AddSubmonoid ℕ} (hS : S ≠ ⊥) {x : ℕ}
    (hx : x ∈ S) {k : ℕ} :
    k ∈ (S.numericalQuotient (Nat.setGcd S)).aperySet (x / Nat.setGcd S) ↔
      Nat.setGcd S * k ∈ S.aperySet x := by
  set d := Nat.setGcd S
  have hd_pos : 0 < d := setGcd_pos_of_ne_bot hS
  have hd_x : d ∣ x := Nat.setGcd_dvd_of_mem hx
  have hmul_x : d * (x / d) = x := Nat.mul_div_cancel' hd_x
  rw [mem_aperySet_iff, mem_aperySet_iff, mem_numericalQuotient_iff]
  refine and_congr_right fun _ ↦ ⟨fun h s' hs' heq ↦ ?_, fun h k' hk' heq ↦ ?_⟩
  · obtain ⟨k', rfl⟩ := Nat.setGcd_dvd_of_mem hs'
    apply h k' (mem_numericalQuotient_iff.mpr hs')
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    rw [mul_add, hmul_x]
    exact heq
  · apply h (d * k') (mem_numericalQuotient_iff.mp hk')
    calc
      d * k' + x = d * k' + d * (x / d) := by rw [hmul_x]
      _ = d * (k' + x / d) := (mul_add d k' (x / d)).symm
      _ = d * k := congrArg (d * ·) heq

/-- For `S ≠ ⊥` and `x ∈ S`, `S.aperySet x` is the image of
`(S.numericalQuotient (Nat.setGcd S)).aperySet (x / Nat.setGcd S)` under left multiplication by
`Nat.setGcd S`. -/
theorem aperySet_eq_image_mul_setGcd {S : AddSubmonoid ℕ} (hS : S ≠ ⊥) {x : ℕ} (hx : x ∈ S) :
    S.aperySet x =
      (Nat.setGcd S * ·) '' (S.numericalQuotient (Nat.setGcd S)).aperySet (x / Nat.setGcd S) := by
  ext s
  simp only [Set.mem_image]
  constructor
  · intro hs
    obtain ⟨k, rfl⟩ := Nat.setGcd_dvd_of_mem (aperySet_subset S x hs)
    exact ⟨k, (mem_aperySet_numericalQuotient_setGcd_iff hS hx).mpr hs, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact (mem_aperySet_numericalQuotient_setGcd_iff hS hx).mp hk

/-- Concrete witness: quotienting `⟨4, 6⟩` by its greatest common divisor `2` yields `⟨2, 3⟩`. -/
theorem numericalQuotient_setGcd_closure_four_six :
    (closure ({4, 6} : Set ℕ)).numericalQuotient
      (Nat.setGcd (closure ({4, 6} : Set ℕ))) = closure ({2, 3} : Set ℕ) := by
  have hgcd : Nat.setGcd (closure ({4, 6} : Set ℕ)) = 2 := by
    rw [Nat.setGcd_closure, Nat.setGcd_pair]
    decide
  rw [hgcd]
  apply le_antisymm
  · intro k hk
    rw [mem_numericalQuotient_iff] at hk
    rw [mem_closure_pair] at hk ⊢
    simp only [smul_eq_mul] at hk ⊢
    obtain ⟨a, b, hab⟩ := hk
    exact ⟨a, b, by omega⟩
  · rw [closure_le]
    rintro k (rfl | rfl)
    · rw [SetLike.mem_coe, mem_numericalQuotient_iff]
      exact subset_closure (by simp)
    · rw [SetLike.mem_coe, mem_numericalQuotient_iff]
      exact subset_closure (by simp)

end GcdQuotient

section SelmerBridges

/-- **Selmer's Frobenius formula** via `IsGreatest`: for any numerical semigroup `S`, positive
`x ∈ S`, and greatest element `m` of `S.aperySet x`, `S.numericalFrobenius = (m : ℤ) - x`. -/
theorem numericalFrobenius_eq_sub_of_isGreatest_aperySet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x m : ℕ} (hx : x ∈ S) (hx_pos : 0 < x)
    (hm : IsGreatest (S.aperySet x) m) :
    S.numericalFrobenius = (m : ℤ) - x := by
  rw [numericalFrobenius_eq_sSup_aperySet_sub hS hx hx_pos, hm.csSup_eq]

/-- **Rescaled Selmer Frobenius formula**: for `S ≠ ⊥`, positive `x ∈ S`, and greatest element `m`
of `S.aperySet x`,
`(S.numericalQuotient d).numericalFrobenius = (m / d : ℤ) - (x / d)` where `d = Nat.setGcd S`. -/
theorem numericalFrobenius_numericalQuotient_setGcd_eq_sub_div {S : AddSubmonoid ℕ} (hS : S ≠ ⊥)
    {x m : ℕ} (hx : x ∈ S) (hx_pos : 0 < x) (hm : IsGreatest (S.aperySet x) m) :
    (S.numericalQuotient (Nat.setGcd S)).numericalFrobenius =
      ((m / Nat.setGcd S : ℕ) : ℤ) - (x / Nat.setGcd S : ℕ) := by
  set d := Nat.setGcd S
  have hd_pos : 0 < d := setGcd_pos_of_ne_bot hS
  have hd_x : d ∣ x := Nat.setGcd_dvd_of_mem hx
  have hd_m : d ∣ m := Nat.setGcd_dvd_of_mem (aperySet_subset S x hm.1)
  have hx_div_mem : x / d ∈ S.numericalQuotient d := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hd_x]
    exact hx
  have hx_div_pos : 0 < x / d := Nat.div_pos (Nat.le_of_dvd hx_pos hd_x) hd_pos
  have hm_div : IsGreatest ((S.numericalQuotient d).aperySet (x / d)) (m / d) := by
    refine ⟨(mem_aperySet_numericalQuotient_setGcd_iff hS hx).mpr ?_, fun k hk ↦ ?_⟩
    · rw [Nat.mul_div_cancel' hd_m]
      exact hm.1
    · have hk_mul : d * k ≤ d * (m / d) := by
        rw [Nat.mul_div_cancel' hd_m]
        exact hm.2 ((mem_aperySet_numericalQuotient_setGcd_iff hS hx).mp hk)
      exact Nat.le_of_mul_le_mul_left hk_mul hd_pos
  exact numericalFrobenius_eq_sub_of_isGreatest_aperySet
    (isNumericalSemigroup_numericalQuotient_setGcd hS) hx_div_mem hx_div_pos hm_div

/-- **Rescaled Selmer Frobenius formula (integer-division form)**: for `S ≠ ⊥`, positive `x ∈ S`,
and greatest element `m` of `S.aperySet x`,
`(S.numericalQuotient (Nat.setGcd S)).numericalFrobenius = ((m : ℤ) - x) / (Nat.setGcd S : ℤ)`. -/
theorem numericalFrobenius_numericalQuotient_setGcd_eq_intDiv {S : AddSubmonoid ℕ} (hS : S ≠ ⊥)
    {x m : ℕ} (hx : x ∈ S) (hx_pos : 0 < x) (hm : IsGreatest (S.aperySet x) m) :
    (S.numericalQuotient (Nat.setGcd S)).numericalFrobenius =
      ((m : ℤ) - x) / (Nat.setGcd S : ℤ) := by
  set d := Nat.setGcd S
  have hd_pos : 0 < d := setGcd_pos_of_ne_bot hS
  have hd_x : d ∣ x := Nat.setGcd_dvd_of_mem hx
  have hd_m : d ∣ m := Nat.setGcd_dvd_of_mem (aperySet_subset S x hm.1)
  have hmul : ((m : ℤ) - x) =
      (((m / d : ℕ) : ℤ) - (x / d : ℕ)) * (d : ℤ) := by
    have hm_eq : (m : ℤ) = ((m / d : ℕ) : ℤ) * (d : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_m).symm
    have hx_eq : (x : ℤ) = ((x / d : ℕ) : ℤ) * (d : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_x).symm
    rw [hm_eq, hx_eq, sub_mul]
  rw [numericalFrobenius_numericalQuotient_setGcd_eq_sub_div hS hx hx_pos hm, hmul,
    Int.mul_ediv_cancel _ (Nat.cast_ne_zero.mpr hd_pos.ne')]

/-- **Selmer's genus formula** in `ℕ`: for any numerical semigroup `S` and positive `x ∈ S`,
`x * S.numericalGenus + x * (x - 1) / 2 = ∑ s ∈ Ap(S, x), s`. -/
theorem mul_numericalGenus_add_eq_sum_aperySet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S) (hx_pos : 0 < x) :
    x * S.numericalGenus + x * (x - 1) / 2 =
      ∑ s ∈ (hS.finite_aperySet x).toFinset, s := by
  have h2 := two_mul_mul_numericalGenus_add hS hx hx_pos
  have heven : 2 ∣ x * (x - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self x)
  have hdiv : 2 * (x * (x - 1) / 2) = x * (x - 1) := Nat.mul_div_cancel' heven
  linarith

end SelmerBridges

end AddSubmonoid
