module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.Data.Nat.Prime.Int

/-!
# Formal Power Series Augmentation Ideals, Regular Sequences, and Open Patching Filtrations

This module develops the commutative-algebraic core of the Diamond–Taylor–Wiles power series
envelope $S_\infty = \mathcal{O}\llbracket Y_0, \dots, Y_{g-1} \rrbracket$ represented directly by
the Mathlib carrier `MvPowerSeries (Fin g) O`.

In the Taylor–Wiles and Diamond–Fujiwara patching method (Taylor–Wiles, Ann. of Math. (2) 141
(1995), 553–572, Diamond, Invent. Math. 128 (1997), 379–391, and Matsumura, Commutative Ring
Theory, Cambridge University Press, 1986), auxiliary prime levels act through quotients of a
completed group algebra isomorphic to $\mathcal{O}\llbracket Y_0, \dots, Y_{g-1} \rrbracket$.
Passing to coinvariants recovers base-level deformations via quotienting by the augmentation ideal
$I_g = (Y_0, \dots, Y_{g-1})$, while depth propagation and freeness over $S_\infty$ rest on the
regularity of the coordinate sequence $(Y_0, \dots, Y_{g-1})$ and its extension by a regular
parameter sequence in $\mathcal{O}$ (such as a uniformizer $\varpi$).

## Main declarations

- **Power series envelope & augmentation**: `diamondVarsRing`, `augmentationHom`,
  `augmentationIdeal`, `quotAugmentationIdealEquiv`, `finZeroRingEquiv`.
- **Coordinate generation & prefix ideals**: `coordVarList`, `prefixCoordIdeal`,
  `mem_prefixCoordIdeal_iff`, `augmentationIdeal_eq_ofList_X`, `exists_eq_sum_X_mul`,
  `exists_eq_C_constantCoeff_add_sum_X_mul`, `quotOfListCoordEquiv`.
- **Unconditional regular sequences & base-ring extensions**: `isSMulRegular_X`,
  `isSMulRegular_X_mod_prefixCoordIdeal`, `isWeaklyRegular_coordVarList`, `isRegular_coordVarList`,
  `ofList_coord_append_map_C_eq_comap`, `isWeaklyRegular_coord_append_C_iff`,
  `isRegular_coordVarList_append_map_C_iff`, `isRegular_coordVarList_append_map_C`,
  `isRegular_coord_append_singleton_C`.
- **Locality, maximal ideals & Diamond–Fujiwara open filtrations**: `isLocalRing_mvPowerSeries`,
  `maximalIdeal_eq_comap_augmentationHom`, `maximalIdeal_eq_aug_sup_map_C`,
  `maximalIdeal_eq_ofList_coord_append`, `quotMaximalIdealEquiv`, `coordPowIdeal`,
  `openPatchingIdeal`, `openPatchingIdeal_antitone`, `openPatchingIdeal_le_maximalIdeal`,
  `diamondGroupGen`, `diamondGroupIdeal`, `diamondOpenIdeal`, `diamondOpenIdeal_antitone`,
  `diamondOpenIdeal_le_maximalIdeal`.
- **Concrete witnesses & sharpness counterexamples**: `isRegular_rat_fin_one`,
  `isRegular_rat_fin_two`, `isRegular_rat_fin_three`, `isRegular_int_coord_append_five`,
  `isRegular_zloc_five_coord_append_five`, `maximalIdeal_zloc_five_mvPowerSeries`,
  `not_isSMulRegular_C_two_zmod_four`, `not_isWeaklyRegular_C_two_X_zmod_four`,
  `not_isWeaklyRegular_X_C_two_zmod_four`, `isRegular_singleton_X_zero_zmod_four`.
-/

@[expose] public section

namespace NumberTheory.ModularityLifting.PowerSeriesAugmentation

open scoped Pointwise

/-! ### 1. Diamond–Taylor–Wiles Power Series Envelope and Augmentation Ideal -/

section Augmentation

/-- The $g$-variable formal power series ring $\mathcal{O}\llbracket Y_0, \dots, Y_{g-1} \rrbracket$
serving as the Diamond–Taylor–Wiles variable envelope over a coefficient type `O`. -/
abbrev diamondVarsRing (O : Type*) (g : ℕ) := MvPowerSeries (Fin g) O

/-- The augmentation ring homomorphism
$\varepsilon_g : \mathcal{O}\llbracket Y_0, \dots, Y_{g-1} \rrbracket \to \mathcal{O}$ extracting
the constant coefficient at multi-index $0$. -/
noncomputable def augmentationHom (O : Type*) [CommRing O] (g : ℕ) :
    MvPowerSeries (Fin g) O →+* O :=
  MvPowerSeries.constantCoeff

/-- Evaluation of `augmentationHom` equals `MvPowerSeries.constantCoeff`. -/
theorem augmentationHom_apply {O : Type*} [CommRing O] {g : ℕ} (f : MvPowerSeries (Fin g) O) :
    augmentationHom O g f = MvPowerSeries.constantCoeff f := rfl

/-- `augmentationHom` restricts to the identity on constant power series `MvPowerSeries.C r`. -/
@[simp]
theorem augmentationHom_C {O : Type*} [CommRing O] {g : ℕ} (r : O) :
    augmentationHom O g (MvPowerSeries.C r) = r :=
  MvPowerSeries.constantCoeff_C r

/-- `augmentationHom` sends every coordinate indeterminate `MvPowerSeries.X i` to `0`. -/
@[simp]
theorem augmentationHom_X {O : Type*} [CommRing O] {g : ℕ} (i : Fin g) :
    augmentationHom O g (MvPowerSeries.X i) = 0 :=
  MvPowerSeries.constantCoeff_X i

/-- `augmentationHom` annihilates every positive power `MvPowerSeries.X i ^ n` (`1 ≤ n`). -/
theorem augmentationHom_X_pow {O : Type*} [CommRing O] {g : ℕ} (i : Fin g) {n : ℕ} (hn : 1 ≤ n) :
    augmentationHom O g ((MvPowerSeries.X i) ^ n) = 0 := by
  rw [map_pow, augmentationHom_X]
  exact zero_pow (Nat.ne_of_gt hn)

/-- Ring-homomorphism composition `(augmentationHom O g).comp MvPowerSeries.C` is `RingHom.id O`. -/
@[simp]
theorem augmentationHom_comp_C (O : Type*) [CommRing O] (g : ℕ) :
    (augmentationHom O g).comp MvPowerSeries.C = RingHom.id O := rfl

/-- `MvPowerSeries.C` is a right inverse to `augmentationHom O g`. -/
theorem augmentationHom_rightInverse (O : Type*) [CommRing O] (g : ℕ) :
    Function.RightInverse (MvPowerSeries.C (σ := Fin g) (R := O)) (augmentationHom O g) :=
  fun r ↦ augmentationHom_C r

/-- Surjectivity of `augmentationHom O g : MvPowerSeries (Fin g) O →+* O`. -/
theorem augmentationHom_surjective (O : Type*) [CommRing O] (g : ℕ) :
    Function.Surjective (augmentationHom O g) :=
  (augmentationHom_rightInverse O g).surjective

/-- The augmentation ideal $I_g = \ker(\varepsilon_g)$ inside
$\mathcal{O}\llbracket Y_0, \dots, Y_{g-1} \rrbracket$ of power series with zero constant term. -/
noncomputable def augmentationIdeal (O : Type*) [CommRing O] (g : ℕ) :
    Ideal (MvPowerSeries (Fin g) O) :=
  RingHom.ker (augmentationHom O g)

/-- Membership in `augmentationIdeal O g` holds iff the constant coefficient vanishes. -/
@[simp]
theorem mem_augmentationIdeal_iff {O : Type*} [CommRing O] {g : ℕ} {f : MvPowerSeries (Fin g) O} :
    f ∈ augmentationIdeal O g ↔ MvPowerSeries.constantCoeff f = 0 := Iff.rfl

/-- Every coordinate variable `MvPowerSeries.X i` belongs to `augmentationIdeal O g`. -/
theorem X_mem_augmentationIdeal {O : Type*} [CommRing O] {g : ℕ} (i : Fin g) :
    (MvPowerSeries.X i : MvPowerSeries (Fin g) O) ∈ augmentationIdeal O g := by
  rw [mem_augmentationIdeal_iff]
  exact MvPowerSeries.constantCoeff_X i

/-- A constant power series `MvPowerSeries.C r` belongs to `augmentationIdeal O g` iff `r = 0`. -/
theorem C_mem_augmentationIdeal_iff {O : Type*} [CommRing O] {g : ℕ} (r : O) :
    (MvPowerSeries.C r : MvPowerSeries (Fin g) O) ∈ augmentationIdeal O g ↔ r = 0 := by
  rw [mem_augmentationIdeal_iff, MvPowerSeries.constantCoeff_C]

/-- Subtracting its constant term projects any formal power series into `augmentationIdeal O g`. -/
theorem sub_C_mem_augmentationIdeal {O : Type*} [CommRing O] {g : ℕ} (f : MvPowerSeries (Fin g) O) :
    f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈ augmentationIdeal O g := by
  rw [mem_augmentationIdeal_iff, map_sub, MvPowerSeries.constantCoeff_C, sub_self]

/-- Canonical coinvariant ring isomorphism
$(\mathcal{O}\llbracket Y_0, \dots, Y_{g-1} \rrbracket \mathbin{/} I_g) \simeq \mathcal{O}$
induced by `augmentationHom` and its section `MvPowerSeries.C`. -/
noncomputable def quotAugmentationIdealEquiv (O : Type*) [CommRing O] (g : ℕ) :
    (MvPowerSeries (Fin g) O ⧸ augmentationIdeal O g) ≃+* O :=
  RingHom.quotientKerEquivOfRightInverse (augmentationHom_rightInverse O g)

/-- `quotAugmentationIdealEquiv` evaluates on a residue class by taking the constant coefficient. -/
@[simp]
theorem quotAugmentationIdealEquiv_mk {O : Type*} [CommRing O] {g : ℕ}
    (f : MvPowerSeries (Fin g) O) :
    quotAugmentationIdealEquiv O g (Ideal.Quotient.mk (augmentationIdeal O g) f) =
      MvPowerSeries.constantCoeff f := rfl

/-- The inverse of `quotAugmentationIdealEquiv` embeds `r : O` as the residue class of `C r`. -/
@[simp]
theorem quotAugmentationIdealEquiv_symm_apply {O : Type*} [CommRing O] {g : ℕ} (r : O) :
    (quotAugmentationIdealEquiv O g).symm r =
      Ideal.Quotient.mk (augmentationIdeal O g) (MvPowerSeries.C r) := rfl

/-- In zero variables (`g = 0`), `MvPowerSeries (Fin 0) O` is canonically ring-isomorphic to `O`. -/
noncomputable def finZeroRingEquiv (O : Type*) [CommRing O] : MvPowerSeries (Fin 0) O ≃+* O where
  toFun := augmentationHom O 0
  invFun := MvPowerSeries.C
  left_inv f := by
    ext e
    have he : e = 0 := Subsingleton.elim e 0
    subst he
    simp [MvPowerSeries.coeff_zero_C, augmentationHom_apply]
  right_inv r := augmentationHom_C r
  map_mul' f₁ f₂ := map_mul (augmentationHom O 0) f₁ f₂
  map_add' f₁ f₂ := map_add (augmentationHom O 0) f₁ f₂

/-- Forward evaluation of `finZeroRingEquiv` extracts the constant coefficient. -/
@[simp]
theorem finZeroRingEquiv_apply {O : Type*} [CommRing O] (f : MvPowerSeries (Fin 0) O) :
    finZeroRingEquiv O f = MvPowerSeries.constantCoeff f := rfl

/-- Inverse evaluation of `finZeroRingEquiv` embeds scalars via `MvPowerSeries.C`. -/
@[simp]
theorem finZeroRingEquiv_symm_apply {O : Type*} [CommRing O] (r : O) :
    (finZeroRingEquiv O).symm r = MvPowerSeries.C r := rfl

/-- In zero variables (`g = 0`), the augmentation ideal is the zero ideal `⊥`. -/
@[simp]
theorem augmentationIdeal_zero (O : Type*) [CommRing O] : augmentationIdeal O 0 = ⊥ := by
  ext f
  rw [mem_augmentationIdeal_iff, Ideal.mem_bot]
  refine ⟨fun hf ↦ ?_, ?_⟩
  · apply (finZeroRingEquiv O).injective
    rw [map_zero, finZeroRingEquiv_apply]
    exact hf
  · rintro rfl
    exact MvPowerSeries.constantCoeff_zero

end Augmentation

/-! ### 2. Explicit Coordinate Generation and Prefix Coordinate Ideals -/

section CoordinateGeneration

/-- Ordered list `[X 0, X 1, …, X (g - 1)]` of the $g$ indeterminates in
`MvPowerSeries (Fin g) O`. -/
noncomputable def coordVarList (O : Type*) [CommRing O] (g : ℕ) :
    List (MvPowerSeries (Fin g) O) :=
  List.ofFn (fun i : Fin g ↦ MvPowerSeries.X i)

/-- The coordinate variable list `coordVarList O g` has length `g`. -/
@[simp]
theorem length_coordVarList (O : Type*) [CommRing O] (g : ℕ) : (coordVarList O g).length = g :=
  List.length_ofFn

/-- For `g = 0`, the coordinate variable list is empty. -/
@[simp]
theorem coordVarList_zero (O : Type*) [CommRing O] : coordVarList O 0 = [] := List.ofFn_zero

/-- Indexing into `coordVarList O g` at position `i` yields `MvPowerSeries.X ⟨i, _⟩`. -/
@[simp]
theorem getElem_coordVarList (O : Type*) [CommRing O] (g : ℕ) (i : ℕ)
    (hi : i < (coordVarList O g).length) :
    (coordVarList O g)[i] = MvPowerSeries.X (⟨i, by simpa using hi⟩ : Fin g) :=
  List.getElem_ofFn hi

/-- Membership in `coordVarList O g` characterizes the coordinate indeterminates `X i`. -/
theorem mem_coordVarList_iff {O : Type*} [CommRing O] {g : ℕ} {f : MvPowerSeries (Fin g) O} :
    f ∈ coordVarList O g ↔ ∃ i : Fin g, MvPowerSeries.X i = f :=
  List.mem_ofFn

/-- The partial coordinate ideal $(Y_0, \dots, Y_{\min(k, g) - 1})$ generated by the length-`k`
prefix of `coordVarList O g`. -/
noncomputable def prefixCoordIdeal (O : Type*) [CommRing O] (g k : ℕ) :
    Ideal (MvPowerSeries (Fin g) O) :=
  Ideal.ofList ((coordVarList O g).take k)

/-- At `k = 0`, `prefixCoordIdeal O g 0` is the zero ideal `⊥`. -/
@[simp]
theorem prefixCoordIdeal_zero (O : Type*) [CommRing O] (g : ℕ) : prefixCoordIdeal O g 0 = ⊥ := by
  change Ideal.ofList ((coordVarList O g).take 0) = ⊥
  rw [List.take_zero, Ideal.ofList_nil]

/-- Whenever `g ≤ k`, `prefixCoordIdeal O g k` equals `Ideal.ofList (coordVarList O g)`. -/
theorem prefixCoordIdeal_of_ge (O : Type*) [CommRing O] {g k : ℕ} (hk : g ≤ k) :
    prefixCoordIdeal O g k = Ideal.ofList (coordVarList O g) := by
  change Ideal.ofList ((coordVarList O g).take k) = Ideal.ofList (coordVarList O g)
  rw [List.take_of_length_le (by simpa only [length_coordVarList] using hk)]

/-- At `k = g`, `prefixCoordIdeal O g g` equals `Ideal.ofList (coordVarList O g)`. -/
theorem prefixCoordIdeal_self (O : Type*) [CommRing O] (g : ℕ) :
    prefixCoordIdeal O g g = Ideal.ofList (coordVarList O g) :=
  prefixCoordIdeal_of_ge O le_rfl

/-- `prefixCoordIdeal O g k` is monotone nondecreasing in the prefix length `k`. -/
theorem prefixCoordIdeal_mono (O : Type*) [CommRing O] (g : ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    prefixCoordIdeal O g k₁ ≤ prefixCoordIdeal O g k₂ :=
  Ideal.span_mono fun _ hf ↦ List.Sublist.mem hf (List.take_sublist_take_left hle)

/-- Every coordinate indeterminate `X i` with `i.val < k` belongs to `prefixCoordIdeal O g k`. -/
theorem X_mem_prefixCoordIdeal {O : Type*} [CommRing O] {g k : ℕ} {i : Fin g} (hi : i.val < k) :
    (MvPowerSeries.X i : MvPowerSeries (Fin g) O) ∈ prefixCoordIdeal O g k := by
  apply Ideal.subset_span
  change MvPowerSeries.X i ∈ (coordVarList O g).take k
  have hlen : i.val < ((coordVarList O g).take k).length := by
    rw [List.length_take, length_coordVarList]
    exact lt_min hi i.isLt
  have hget : ((coordVarList O g).take k)[i.val] = MvPowerSeries.X i := by
    rw [List.getElem_take, getElem_coordVarList]
  rw [← hget]
  exact List.getElem_mem hlen

/-- Inductive step for `prefixCoordIdeal`: adjoining the `k`-th variable (`k < g`) adds `(X k)`. -/
theorem prefixCoordIdeal_succ (O : Type*) [CommRing O] {g k : ℕ} (hk : k < g) :
    prefixCoordIdeal O g (k + 1) =
      prefixCoordIdeal O g k ⊔ Ideal.span {MvPowerSeries.X (⟨k, hk⟩ : Fin g)} := by
  have hlen : k < (coordVarList O g).length := by simpa only [length_coordVarList] using hk
  change Ideal.ofList ((coordVarList O g).take (k + 1)) =
    Ideal.ofList ((coordVarList O g).take k) ⊔ Ideal.span {MvPowerSeries.X (⟨k, hk⟩ : Fin g)}
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some]
  rw [Ideal.ofList_append, Ideal.ofList_singleton, getElem_coordVarList]

private lemma coeff_X_mul_shifted {O : Type*} [CommRing O] {g : ℕ}
    (i : Fin g) (f : MvPowerSeries (Fin g) O) (e : Fin g →₀ ℕ) :
    MvPowerSeries.coeff (e + Finsupp.single i 1) (MvPowerSeries.X i * f) =
      MvPowerSeries.coeff e f := by
  rw [MvPowerSeries.X_def, add_comm e (Finsupp.single i 1), MvPowerSeries.coeff_add_monomial_mul]
  exact one_mul _

private noncomputable def prefixCoordPiece {O : Type*} [CommRing O] {g : ℕ}
    (f : MvPowerSeries (Fin g) O) (i : Fin g) : MvPowerSeries (Fin g) O :=
  fun d ↦
    if ∀ j : Fin g, j < i → d j = 0 then MvPowerSeries.coeff (d + Finsupp.single i 1) f else 0

private lemma coeff_X_mul_prefixCoordPiece {O : Type*} [CommRing O] {g : ℕ}
    (f : MvPowerSeries (Fin g) O) (i : Fin g) (e : Fin g →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X i * prefixCoordPiece f i) =
      if e i ≠ 0 ∧ ∀ j : Fin g, j < i → e j = 0 then MvPowerSeries.coeff e f else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  let u : Fin g →₀ ℕ := Finsupp.single i 1
  change (if u ≤ e then 1 * MvPowerSeries.coeff (e - u) (prefixCoordPiece f i) else 0) = _
  by_cases hle : u ≤ e
  · rw [ite_eq_left hle, one_mul]
    have hei : e i ≠ 0 := by
      have h1 : 1 ≤ e i := by simpa only [u, Finsupp.single_eq_same] using hle i
      omega
    have hsub_add : e - u + u = e := tsub_add_cancel_of_le hle
    have hcond : (∀ j : Fin g, j < i → (e - u) j = 0) ↔ (∀ j : Fin g, j < i → e j = 0) := by
      refine forall_congr' fun j ↦ imp_congr_right fun hji ↦ ?_
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hji), Nat.sub_zero]
    change (if ∀ j : Fin g, j < i → (e - u) j = 0 then
        MvPowerSeries.coeff (e - u + u) f else 0) = _
    rw [hsub_add]
    by_cases hall : ∀ j : Fin g, j < i → e j = 0
    · rw [ite_eq_left (hcond.mpr hall), ite_eq_left ⟨hei, hall⟩]
    · rw [ite_eq_right (fun h ↦ hall (hcond.mp h)), ite_eq_right (fun h ↦ hall h.2)]
  · rw [ite_eq_right hle]
    have hei : e i = 0 := by
      by_contra hne
      apply hle
      intro j
      by_cases hji : j = i
      · subst hji
        change (Finsupp.single j 1) j ≤ e j
        rw [Finsupp.single_eq_same]
        omega
      · change (Finsupp.single i 1) j ≤ e j
        rw [Finsupp.single_eq_of_ne hji]
        exact Nat.zero_le _
    rw [ite_eq_right (fun h ↦ h.1 hei)]

/-- **Exact Coefficient Characterization of Prefix Coordinate Ideals**: a formal power series `f`
belongs to $(Y_0, \dots, Y_{\min(k,g)-1})$ if and only if every coefficient `coeff e f` whose
multi-index `e` vanishes on all coordinates `i` with `i.val < k` is zero. -/
theorem mem_prefixCoordIdeal_iff (O : Type*) [CommRing O] (g k : ℕ)
    (f : MvPowerSeries (Fin g) O) :
    f ∈ prefixCoordIdeal O g k ↔
      ∀ e : Fin g →₀ ℕ, (∀ i : Fin g, i.val < k → e i = 0) → MvPowerSeries.coeff e f = 0 := by
  constructor
  · intro hf
    let J : Ideal (MvPowerSeries (Fin g) O) :=
      { carrier := { φ | ∀ e : Fin g →₀ ℕ,
          (∀ i : Fin g, i.val < k → e i = 0) → MvPowerSeries.coeff e φ = 0 }
        zero_mem' := fun e _ ↦ MvPowerSeries.coeff_zero e
        add_mem' := fun {φ₁ φ₂} h₁ h₂ e he ↦ by rw [map_add, h₁ e he, h₂ e he, add_zero]
        smul_mem' := fun ψ {φ} hφ e he ↦ by
          classical
          rw [smul_eq_mul, MvPowerSeries.coeff_mul]
          apply Finset.sum_eq_zero
          intro p hp
          rw [Finset.mem_antidiagonal] at hp
          have hp2 : ∀ i : Fin g, i.val < k → p.2 i = 0 := by
            intro i hi
            have hsum : p.1 i + p.2 i = e i := by simpa only [Finsupp.add_apply] using congr($hp i)
            have hei : e i = 0 := he i hi
            omega
          rw [hφ p.2 hp2, mul_zero] }
    have hle : prefixCoordIdeal O g k ≤ J := by
      change Ideal.ofList ((coordVarList O g).take k) ≤ J
      rw [Ideal.span_le]
      intro r hr e he
      change r ∈ (coordVarList O g).take k at hr
      obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem hr
      rw [List.length_take, length_coordVarList] at hj_len
      have hjk : j < k := lt_of_lt_of_le hj_len (min_le_left k g)
      have hjg : j < g := lt_of_lt_of_le hj_len (min_le_right k g)
      rw [List.getElem_take, getElem_coordVarList]
      classical
      rw [MvPowerSeries.coeff_X]
      refine ite_eq_right_iff.mpr fun heq ↦ ?_
      have h0 : e ⟨j, hjg⟩ = 0 := he ⟨j, hjg⟩ hjk
      have h1 : e ⟨j, hjg⟩ = 1 := by rw [heq, Finsupp.single_eq_same]
      omega
    exact hle hf
  · intro hf
    classical
    let S : Finset (Fin g) := Finset.univ.filter (fun i : Fin g ↦ i.val < k)
    have hdecomp : f = ∑ i ∈ S, MvPowerSeries.X i * prefixCoordPiece f i := by
      ext e
      rw [map_sum]
      by_cases hall : ∀ i : Fin g, i.val < k → e i = 0
      · rw [hf e hall]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [coeff_X_mul_prefixCoordPiece, ite_eq_right (fun h ↦ h.1 (hall i hi.2))]
      · push Not at hall
        obtain ⟨i₁, hi₁k, hi₁ne⟩ := hall
        let A : Finset (Fin g) := Finset.univ.filter (fun i : Fin g ↦ i.val < k ∧ e i ≠ 0)
        have hAne : A.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁k, hi₁ne⟩⟩
        let i₀ : Fin g := A.min' hAne
        obtain ⟨_, hi₀k, hi₀ne⟩ := Finset.mem_filter.mp (Finset.min'_mem A hAne)
        have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀k⟩
        have hi₀min : ∀ j : Fin g, j < i₀ → e j = 0 := by
          intro j hji₀
          by_contra hjne
          have hjA : j ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_trans hji₀ hi₀k, hjne⟩
          exact not_le_of_gt hji₀ (Finset.min'_le A j hjA)
        symm
        rw [Finset.sum_eq_single i₀]
        · rw [coeff_X_mul_prefixCoordPiece, ite_eq_left ⟨hi₀ne, hi₀min⟩]
        · intro i _ hine
          rw [coeff_X_mul_prefixCoordPiece]
          rcases lt_or_gt_of_ne hine with hlt | hgt
          · rw [ite_eq_right (fun h ↦ h.1 (hi₀min i hlt))]
          · rw [ite_eq_right (fun h ↦ hi₀ne (h.2 i₀ hgt))]
        · intro hnotS
          exact (hnotS hi₀S).elim
    rw [hdecomp]
    apply Submodule.sum_mem
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Ideal.mul_mem_right (prefixCoordPiece f i) _ (X_mem_prefixCoordIdeal hi.2)

/-- **Explicit Coordinate Generation of the Augmentation Ideal**: `augmentationIdeal O g` is
generated by the coordinate list `[X 0, …, X (g - 1)]`. -/
theorem augmentationIdeal_eq_ofList_X (O : Type*) [CommRing O] (g : ℕ) :
    augmentationIdeal O g = Ideal.ofList (coordVarList O g) := by
  rw [← prefixCoordIdeal_self O g]
  ext f
  rw [mem_augmentationIdeal_iff, mem_prefixCoordIdeal_iff]
  refine ⟨fun hf0 e he ↦ ?_, fun h ↦ h 0 (fun _ _ ↦ rfl)⟩
  have he0 : e = 0 := by
    ext i
    exact he i i.isLt
  subst he0
  exact hf0

/-- `augmentationIdeal O g` equals the ideal spanned by the range of `MvPowerSeries.X`. -/
theorem augmentationIdeal_eq_span_range_X (O : Type*) [CommRing O] (g : ℕ) :
    augmentationIdeal O g =
      Ideal.span (Set.range (fun i : Fin g ↦ (MvPowerSeries.X i : MvPowerSeries (Fin g) O))) := by
  rw [augmentationIdeal_eq_ofList_X]
  apply congrArg Ideal.span
  ext f
  exact List.mem_ofFn

/-- Every formal power series `f` in `augmentationIdeal O g` admits an explicit finite
decomposition $f = \sum_{i=0}^{g-1} Y_i h_i$. -/
theorem exists_eq_sum_X_mul {O : Type*} [CommRing O] {g : ℕ}
    {f : MvPowerSeries (Fin g) O} (hf : f ∈ augmentationIdeal O g) :
    ∃ h : Fin g → MvPowerSeries (Fin g) O, f = ∑ i : Fin g, MvPowerSeries.X i * h i := by
  rw [mem_augmentationIdeal_iff] at hf
  refine ⟨prefixCoordPiece f, ?_⟩
  ext e
  rw [map_sum]
  by_cases he0 : e = 0
  · subst he0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_X_mul_prefixCoordPiece, ite_eq_right (fun h ↦ h.1 rfl)]
  · have hsupp : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr he0
    let i₀ : Fin g := e.support.min' hsupp
    have hi₀ne : e i₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem e.support hsupp)
    have hi₀min : ∀ j : Fin g, j < i₀ → e j = 0 := by
      intro j hji₀
      by_contra hjne
      exact not_le_of_gt hji₀ (Finset.min'_le e.support j (Finsupp.mem_support_iff.mpr hjne))
    symm
    rw [Finset.sum_eq_single i₀]
    · rw [coeff_X_mul_prefixCoordPiece, ite_eq_left ⟨hi₀ne, hi₀min⟩]
    · intro i _ hine
      rw [coeff_X_mul_prefixCoordPiece]
      rcases lt_or_gt_of_ne hine with hlt | hgt
      · rw [ite_eq_right (fun h ↦ h.1 (hi₀min i hlt))]
      · rw [ite_eq_right (fun h ↦ hi₀ne (h.2 i₀ hgt))]
    · intro hnot
      exact (hnot (Finset.mem_univ i₀)).elim

/-- First-order Taylor decomposition of an arbitrary multivariate formal power series:
$f = f(0) + \sum_{i=0}^{g-1} Y_i h_i$. -/
theorem exists_eq_C_constantCoeff_add_sum_X_mul {O : Type*} [CommRing O] {g : ℕ}
    (f : MvPowerSeries (Fin g) O) :
    ∃ h : Fin g → MvPowerSeries (Fin g) O,
      f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
        ∑ i : Fin g, MvPowerSeries.X i * h i := by
  obtain ⟨h, hh⟩ := exists_eq_sum_X_mul (sub_C_mem_augmentationIdeal f)
  exact ⟨h, by rw [← hh, add_sub_cancel]⟩

/-- Canonical ring isomorphism `(MvPowerSeries (Fin g) O ⧸ Ideal.ofList (coordVarList O g)) ≃+* O`
identifying the coordinate quotient with the base ring `O`. -/
noncomputable def quotOfListCoordEquiv (O : Type*) [CommRing O] (g : ℕ) :
    (MvPowerSeries (Fin g) O ⧸ Ideal.ofList (coordVarList O g)) ≃+* O :=
  (Ideal.quotEquivOfEq (augmentationIdeal_eq_ofList_X O g).symm).trans
    (quotAugmentationIdealEquiv O g)

/-- `quotOfListCoordEquiv` sends the residue class of `f` to `MvPowerSeries.constantCoeff f`. -/
@[simp]
theorem quotOfListCoordEquiv_mk {O : Type*} [CommRing O] {g : ℕ} (f : MvPowerSeries (Fin g) O) :
    quotOfListCoordEquiv O g (Ideal.Quotient.mk (Ideal.ofList (coordVarList O g)) f) =
      MvPowerSeries.constantCoeff f := rfl

/-- Inverse evaluation of `quotOfListCoordEquiv` embeds `r : O` as the residue class of `C r`. -/
@[simp]
theorem quotOfListCoordEquiv_symm_apply {O : Type*} [CommRing O] {g : ℕ} (r : O) :
    (quotOfListCoordEquiv O g).symm r =
      Ideal.Quotient.mk (Ideal.ofList (coordVarList O g)) (MvPowerSeries.C r) := rfl

end CoordinateGeneration

/-! ### 3. Unconditional Regularity of Coordinate Variables and Base-Ring Extensions -/

section RegularSequences

private lemma ideal_smul_top_eq_self {R : Type*} [CommRing R] (I : Ideal R) :
    (I • (⊤ : Submodule R R)) = I := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr x _
    exact I.mul_mem_right x hr
  · intro r hr
    have hmem : r • (1 : R) ∈ I • (⊤ : Submodule R R) :=
      Submodule.smul_mem_smul hr Submodule.mem_top
    simpa only [smul_eq_mul, mul_one] using hmem

/-- Multiplication by any coordinate variable `MvPowerSeries.X i` is injective on
`MvPowerSeries (Fin g) O` over an arbitrary commutative ring `O`. -/
theorem isSMulRegular_X (O : Type*) [CommRing O] {g : ℕ} (i : Fin g) :
    IsSMulRegular (MvPowerSeries (Fin g) O) (MvPowerSeries.X i : MvPowerSeries (Fin g) O) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro f hf
  ext e
  rw [MvPowerSeries.coeff_zero, ← coeff_X_mul_shifted i f e]
  change MvPowerSeries.coeff (e + Finsupp.single i 1)
    ((MvPowerSeries.X i : MvPowerSeries (Fin g) O) • f) = 0
  rw [hf, MvPowerSeries.coeff_zero]

private lemma step_shift_zero {g k : ℕ} (hk : k < g) (e : Fin g →₀ ℕ)
    (he : ∀ i : Fin g, i.val < k → e i = 0) :
    ∀ i : Fin g, i.val < k →
      ((e + Finsupp.single (⟨k, hk⟩ : Fin g) 1 : Fin g →₀ ℕ) i) = 0 := by
  intro i hik
  have hne : i ≠ (⟨k, hk⟩ : Fin g) := Fin.ne_of_val_ne (Nat.ne_of_lt hik)
  rw [Finsupp.add_apply, he i hik, Finsupp.single_eq_of_ne hne, add_zero]

private lemma mem_prefixCoordIdeal_of_X_mul_mem {O : Type*} [CommRing O] {g k : ℕ} (hk : k < g)
    {f : MvPowerSeries (Fin g) O}
    (hf : (MvPowerSeries.X (⟨k, hk⟩ : Fin g) : MvPowerSeries (Fin g) O) * f ∈
      prefixCoordIdeal O g k) :
    f ∈ prefixCoordIdeal O g k := by
  have hf' := (mem_prefixCoordIdeal_iff O g (k := k)
    ((MvPowerSeries.X (⟨k, hk⟩ : Fin g) : MvPowerSeries (Fin g) O) * f)).mp hf
  refine (mem_prefixCoordIdeal_iff O g k f).mpr fun e he ↦ ?_
  have h0 : MvPowerSeries.coeff (e + Finsupp.single (⟨k, hk⟩ : Fin g) 1)
      ((MvPowerSeries.X (⟨k, hk⟩ : Fin g) : MvPowerSeries (Fin g) O) * f) = 0 :=
    hf' (e + Finsupp.single (⟨k, hk⟩ : Fin g) 1) (step_shift_zero hk e he)
  exact (coeff_X_mul_shifted (⟨k, hk⟩ : Fin g) f e).symm.trans h0

/-- Multiplication by `MvPowerSeries.X ⟨k, hk⟩` is injective (`IsSMulRegular`) on the prefix
quotient `(MvPowerSeries (Fin g) O) ⧸ prefixCoordIdeal O g k` for every `k < g`. -/
theorem isSMulRegular_X_mod_prefixCoordIdeal (O : Type*) [CommRing O] {g k : ℕ} (hk : k < g) :
    IsSMulRegular (MvPowerSeries (Fin g) O ⧸ prefixCoordIdeal O g k)
      (MvPowerSeries.X (⟨k, hk⟩ : Fin g) : MvPowerSeries (Fin g) O) := by
  intro q₁ q₂ hq
  obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  dsimp only at hq
  have hact (f : MvPowerSeries (Fin g) O) :
      (MvPowerSeries.X (⟨k, hk⟩ : Fin g) : MvPowerSeries (Fin g) O) •
          Ideal.Quotient.mk (prefixCoordIdeal O g k) f =
        Ideal.Quotient.mk (prefixCoordIdeal O g k) (MvPowerSeries.X (⟨k, hk⟩ : Fin g) * f) :=
    rfl
  rw [hact f₁, hact f₂, Ideal.Quotient.eq, ← mul_sub] at hq
  exact Ideal.Quotient.eq.mpr (mem_prefixCoordIdeal_of_X_mul_mem hk hq)

/-- Every prefix `(coordVarList O g).take k` is a weakly regular sequence on
`MvPowerSeries (Fin g) O` for any commutative ring `O`. -/
theorem isWeaklyRegular_coordVarList_take (O : Type*) [CommRing O] (g k : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin g) O)
      ((coordVarList O g).take k) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro i hi
  rw [List.length_take, length_coordVarList] at hi
  have hik : i < k := lt_of_lt_of_le hi (min_le_left k g)
  have hig : i < g := lt_of_lt_of_le hi (min_le_right k g)
  have htake : (((coordVarList O g).take k).take i) = (coordVarList O g).take i := by
    rw [List.take_take, Nat.min_eq_left (le_of_lt hik)]
  have hsmul :
      (Ideal.ofList (((coordVarList O g).take k).take i) •
          (⊤ : Submodule (MvPowerSeries (Fin g) O) (MvPowerSeries (Fin g) O))) =
        prefixCoordIdeal O g i := by
    rw [htake, ideal_smul_top_eq_self]
    exact (rfl : Ideal.ofList ((coordVarList O g).take i) = prefixCoordIdeal O g i)
  have hget : ((coordVarList O g).take k)[i] = MvPowerSeries.X (⟨i, hig⟩ : Fin g) := by
    rw [List.getElem_take, getElem_coordVarList]
  rw [hget, isSMulRegular_quotient_iff_mem_of_smul_mem, hsmul]
  intro f hf
  rw [smul_eq_mul] at hf
  exact mem_prefixCoordIdeal_of_X_mul_mem hig hf

/-- **Unconditional Weak Regularity of Coordinate Variables**: for every commutative ring `O` and
every `g : ℕ`, `coordVarList O g` is weakly regular on `MvPowerSeries (Fin g) O`. -/
theorem isWeaklyRegular_coordVarList (O : Type*) [CommRing O] (g : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin g) O) (coordVarList O g) := by
  have htake : (coordVarList O g).take g = coordVarList O g :=
    List.take_of_length_le (by rw [length_coordVarList])
  rw [← htake]
  exact isWeaklyRegular_coordVarList_take O g g

/-- Every prefix `(coordVarList O g).take k` is a regular sequence on `MvPowerSeries (Fin g) O`
whenever `O` is nontrivial. -/
theorem isRegular_coordVarList_take (O : Type*) [CommRing O] [Nontrivial O] (g k : ℕ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) O) ((coordVarList O g).take k) := by
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨isWeaklyRegular_coordVarList_take O g k, ?_⟩
  rw [ideal_smul_top_eq_self]
  change (⊤ : Ideal (MvPowerSeries (Fin g) O)) ≠ prefixCoordIdeal O g k
  intro htop
  have hone : (1 : MvPowerSeries (Fin g) O) ∈ prefixCoordIdeal O g k := by
    rw [← htop]
    exact Submodule.mem_top
  have hle : prefixCoordIdeal O g k ≤ augmentationIdeal O g := by
    rw [augmentationIdeal_eq_ofList_X, ← prefixCoordIdeal_self O g]
    by_cases hkg : k ≤ g
    · exact prefixCoordIdeal_mono O g hkg
    · rw [prefixCoordIdeal_of_ge O (le_of_not_ge hkg), prefixCoordIdeal_self]
  have h10 : (1 : O) = 0 := by
    simpa only [mem_augmentationIdeal_iff, MvPowerSeries.constantCoeff_one] using hle hone
  exact one_ne_zero h10

/-- **Unconditional Regularity of Coordinate Variables**: for every nontrivial commutative ring `O`
and every `g : ℕ`, `coordVarList O g` is a regular sequence of length `g` on
`MvPowerSeries (Fin g) O`. -/
theorem isRegular_coordVarList (O : Type*) [CommRing O] [Nontrivial O] (g : ℕ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) O) (coordVarList O g) := by
  have htake : (coordVarList O g).take g = coordVarList O g :=
    List.take_of_length_le (by rw [length_coordVarList])
  rw [← htake]
  exact isRegular_coordVarList_take O g g

/-- The ideal generated by `coordVarList O g ++ rs.map MvPowerSeries.C` equals the preimage of
`Ideal.ofList rs` along `augmentationHom O g`. -/
theorem ofList_coord_append_map_C_eq_comap (O : Type*) [CommRing O] (g : ℕ) (rs : List O) :
    Ideal.ofList (coordVarList O g ++ rs.map MvPowerSeries.C) =
      (Ideal.ofList rs).comap (augmentationHom O g) := by
  apply le_antisymm
  · rw [Ideal.ofList_append, ← augmentationIdeal_eq_ofList_X, ← Ideal.map_ofList]
    apply sup_le
    · intro f hf
      rw [Ideal.mem_comap, augmentationHom_apply, mem_augmentationIdeal_iff.mp hf]
      exact Ideal.zero_mem _
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, Ideal.mem_comap, augmentationHom_C]
      exact hr
  · intro f hf
    rw [Ideal.mem_comap, augmentationHom_apply] at hf
    rw [Ideal.ofList_append, ← augmentationIdeal_eq_ofList_X, ← Ideal.map_ofList]
    have hsplit :
        f = (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) +
          MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by abel
    rw [hsplit]
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (sub_C_mem_augmentationIdeal f))
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem MvPowerSeries.C hf))

/-- Length formula `(coordVarList O g ++ rs.map C).length = g + rs.length`. -/
theorem length_coordVarList_append_map_C (O : Type*) [CommRing O] (g : ℕ) (rs : List O) :
    (coordVarList O g ++ rs.map (MvPowerSeries.C (σ := Fin g) (R := O))).length =
      g + rs.length := by
  rw [List.length_append, length_coordVarList, List.length_map]

/-- Extending `coordVarList O g` by `rs.map MvPowerSeries.C` produces a weakly regular sequence on
`MvPowerSeries (Fin g) O` if and only if `rs` is weakly regular on `O`. -/
theorem isWeaklyRegular_coord_append_C_iff (O : Type*) [CommRing O] (g : ℕ) (rs : List O) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin g) O)
        (coordVarList O g ++ rs.map MvPowerSeries.C) ↔
      RingTheory.Sequence.IsWeaklyRegular O rs := by
  rw [RingTheory.Sequence.isWeaklyRegular_append_iff]
  rw [and_iff_right (isWeaklyRegular_coordVarList O g)]
  have hsmul :
      (Ideal.ofList (coordVarList O g) •
          (⊤ : Submodule (MvPowerSeries (Fin g) O) (MvPowerSeries (Fin g) O))) =
        augmentationIdeal O g := by
    rw [ideal_smul_top_eq_self, augmentationIdeal_eq_ofList_X]
  let e :
      (MvPowerSeries (Fin g) O ⧸
          (Ideal.ofList (coordVarList O g) •
            (⊤ : Submodule (MvPowerSeries (Fin g) O) (MvPowerSeries (Fin g) O)))) ≃+ O :=
    (Submodule.quotEquivOfEq _ _ hsmul).toAddEquiv.trans (quotAugmentationIdealEquiv O g).toAddEquiv
  refine e.isWeaklyRegular_congr ?_
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  intro r _ q
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change quotAugmentationIdealEquiv O g
      (Ideal.Quotient.mk (augmentationIdeal O g) (MvPowerSeries.C r * f)) =
    r * quotAugmentationIdealEquiv O g (Ideal.Quotient.mk (augmentationIdeal O g) f)
  rw [quotAugmentationIdealEquiv_mk, quotAugmentationIdealEquiv_mk, map_mul]
  rw [MvPowerSeries.constantCoeff_C]

/-- **Base-Ring Extension Equivalence for Regular Sequences**: `coordVarList O g ++ rs.map C` is a
regular sequence on `MvPowerSeries (Fin g) O` if and only if `rs` is a regular sequence on `O`. -/
theorem isRegular_coordVarList_append_map_C_iff (O : Type*) [CommRing O] (g : ℕ) (rs : List O) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) O)
        (coordVarList O g ++ rs.map MvPowerSeries.C) ↔
      RingTheory.Sequence.IsRegular O rs := by
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isRegular_iff]
  rw [isWeaklyRegular_coord_append_C_iff]
  refine and_congr_right' ?_
  rw [ideal_smul_top_eq_self, ideal_smul_top_eq_self, ofList_coord_append_map_C_eq_comap]
  refine not_congr ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · rw [eq_comm, Ideal.eq_top_iff_one]
    have hone : (1 : MvPowerSeries (Fin g) O) ∈ (Ideal.ofList rs).comap (augmentationHom O g) := by
      rw [← htop]
      exact Submodule.mem_top
    simpa only [Ideal.mem_comap, map_one] using hone
  · rw [eq_comm, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one, ← htop]
    exact Submodule.mem_top

/-- Lifting any regular sequence `rs` on `O` yields the regular sequence
`coordVarList O g ++ rs.map MvPowerSeries.C` of length `g + rs.length` on
`MvPowerSeries (Fin g) O`. -/
theorem isRegular_coordVarList_append_map_C (O : Type*) [CommRing O] (g : ℕ) {rs : List O}
    (hrs : RingTheory.Sequence.IsRegular O rs) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) O)
      (coordVarList O g ++ rs.map MvPowerSeries.C) :=
  (isRegular_coordVarList_append_map_C_iff O g rs).mpr hrs

/-- Over any integral domain `O`, appending a nonzero nonunit `ϖ : O` to `coordVarList O g`
produces a regular sequence `[X 0, …, X (g - 1), C ϖ]` of length `g + 1`. -/
theorem isRegular_coord_append_singleton_C (O : Type*) [CommRing O] [IsDomain O] (g : ℕ)
    {ϖ : O} (hϖ₀ : ϖ ≠ 0) (hϖu : ¬ IsUnit ϖ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) O)
      (coordVarList O g ++ [MvPowerSeries.C ϖ]) := by
  change RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) O)
    (coordVarList O g ++ [ϖ].map MvPowerSeries.C)
  apply isRegular_coordVarList_append_map_C
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨?_, ?_⟩
  · rw [isSMulRegular_iff_right_eq_zero_of_smul]
    exact fun _ hx ↦ (mul_eq_zero.mp hx).resolve_left hϖ₀
  · rw [ideal_smul_top_eq_self, Ideal.ofList_singleton]
    intro htop
    apply hϖu
    rw [isUnit_iff_dvd_one, ← Ideal.mem_span_singleton, ← htop]
    exact Submodule.mem_top

end RegularSequences

/-! ### 4. Locality, Maximal Ideal Structure, and Diamond–Fujiwara Open Patching Ideals -/

section LocalityAndOpenIdeals

/-- A formal power series in `MvPowerSeries (Fin g) O` is a unit iff its augmentation image is. -/
theorem isUnit_iff_augmentationHom (O : Type*) [CommRing O] (g : ℕ)
    (f : MvPowerSeries (Fin g) O) :
    IsUnit f ↔ IsUnit (augmentationHom O g f) :=
  MvPowerSeries.isUnit_iff_constantCoeff

/-- If `O` is a local commutative ring, then `MvPowerSeries (Fin g) O` is a local ring. -/
theorem isLocalRing_mvPowerSeries (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ) :
    IsLocalRing (MvPowerSeries (Fin g) O) := inferInstance

/-- The maximal ideal of `MvPowerSeries (Fin g) O` over a local ring `O` is the preimage of
`IsLocalRing.maximalIdeal O` under `augmentationHom O g`. -/
theorem maximalIdeal_eq_comap_augmentationHom (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) =
      (IsLocalRing.maximalIdeal O).comap (augmentationHom O g) := by
  ext f
  rw [IsLocalRing.mem_maximalIdeal, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
  rw [mem_nonunits_iff, mem_nonunits_iff, isUnit_iff_augmentationHom]

/-- Membership criterion for `IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O)`. -/
theorem mem_maximalIdeal_mvPowerSeries_iff {O : Type*} [CommRing O] [IsLocalRing O] {g : ℕ}
    {f : MvPowerSeries (Fin g) O} :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) ↔
      MvPowerSeries.constantCoeff f ∈ IsLocalRing.maximalIdeal O := by
  rw [maximalIdeal_eq_comap_augmentationHom, Ideal.mem_comap, augmentationHom_apply]

/-- Over a local ring `O`, `augmentationIdeal O g` is contained in the maximal ideal. -/
theorem augmentationIdeal_le_maximalIdeal (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ) :
    augmentationIdeal O g ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) := by
  intro f hf
  rw [mem_maximalIdeal_mvPowerSeries_iff, mem_augmentationIdeal_iff.mp hf]
  exact Ideal.zero_mem _

/-- Every coordinate indeterminate `X i` lies in the maximal ideal over a local ring `O`. -/
theorem X_mem_maximalIdeal_mvPowerSeries (O : Type*) [CommRing O] [IsLocalRing O] {g : ℕ}
    (i : Fin g) :
    (MvPowerSeries.X i : MvPowerSeries (Fin g) O) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) :=
  augmentationIdeal_le_maximalIdeal O g (X_mem_augmentationIdeal i)

/-- Decomposition $\mathfrak{m}_{S_\infty} = I_g \sqcup \mathfrak{m}_{\mathcal{O}} S_\infty$. -/
theorem maximalIdeal_eq_aug_sup_map_C (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) =
      augmentationIdeal O g ⊔ Ideal.map MvPowerSeries.C (IsLocalRing.maximalIdeal O) := by
  apply le_antisymm
  · intro f hf
    rw [mem_maximalIdeal_mvPowerSeries_iff] at hf
    have hsplit :
        f = (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) +
          MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by abel
    rw [hsplit]
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (sub_C_mem_augmentationIdeal f))
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem MvPowerSeries.C hf))
  · apply sup_le (augmentationIdeal_le_maximalIdeal O g)
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, mem_maximalIdeal_mvPowerSeries_iff, MvPowerSeries.constantCoeff_C]
    exact hr

/-- Whenever `IsLocalRing.maximalIdeal O = Ideal.ofList rs`, the maximal ideal of
`MvPowerSeries (Fin g) O` is generated by `coordVarList O g ++ rs.map MvPowerSeries.C`. -/
theorem maximalIdeal_eq_ofList_coord_append (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ)
    {rs : List O} (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList rs) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) =
      Ideal.ofList (coordVarList O g ++ rs.map MvPowerSeries.C) := by
  rw [maximalIdeal_eq_comap_augmentationHom, hmax, ofList_coord_append_map_C_eq_comap]

/-- Over a field `K`, the maximal ideal of `MvPowerSeries (Fin g) K` is `augmentationIdeal K g`. -/
theorem maximalIdeal_field_eq_augmentationIdeal (K : Type*) [Field K] (g : ℕ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) K) = augmentationIdeal K g := by
  rw [maximalIdeal_eq_aug_sup_map_C, IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot, sup_bot_eq]

/-- Residue-field isomorphism
$(\mathcal{O}\llbracket Y_0, \dots, Y_{g-1} \rrbracket / \mathfrak{m}_{S_\infty}) \simeq
(\mathcal{O} / \mathfrak{m}_{\mathcal{O}})$. -/
noncomputable def quotMaximalIdealEquiv (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ) :
    (MvPowerSeries (Fin g) O ⧸ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O)) ≃+*
      (O ⧸ IsLocalRing.maximalIdeal O) := by
  let φ : MvPowerSeries (Fin g) O →+* (O ⧸ IsLocalRing.maximalIdeal O) :=
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)).comp (augmentationHom O g)
  have hker : IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) = RingHom.ker φ := by
    ext f
    rw [mem_maximalIdeal_mvPowerSeries_iff, RingHom.mem_ker]
    change _ ↔ Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (MvPowerSeries.constantCoeff f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective φ :=
    (Ideal.Quotient.mk_surjective).comp (augmentationHom_surjective O g)
  exact (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- Forward evaluation of `quotMaximalIdealEquiv` on residue classes. -/
@[simp]
theorem quotMaximalIdealEquiv_mk {O : Type*} [CommRing O] [IsLocalRing O] {g : ℕ}
    (f : MvPowerSeries (Fin g) O) :
    quotMaximalIdealEquiv O g
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O)) f) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (MvPowerSeries.constantCoeff f) := rfl

/-- Inverse evaluation of `quotMaximalIdealEquiv` on residue classes. -/
@[simp]
theorem quotMaximalIdealEquiv_symm_mk {O : Type*} [CommRing O] [IsLocalRing O] {g : ℕ} (r : O) :
    (quotMaximalIdealEquiv O g).symm (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) r) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O))
        (MvPowerSeries.C r) := by
  apply (quotMaximalIdealEquiv O g).injective
  rw [RingEquiv.apply_symm_apply, quotMaximalIdealEquiv_mk, MvPowerSeries.constantCoeff_C]

/-- Coordinate-power ideal $(Y_0^m, \dots, Y_{g-1}^m)$ at truncation exponent `m`. -/
noncomputable def coordPowIdeal (O : Type*) [CommRing O] (g m : ℕ) :
    Ideal (MvPowerSeries (Fin g) O) :=
  Ideal.ofList (List.ofFn (fun i : Fin g ↦ (MvPowerSeries.X i : MvPowerSeries (Fin g) O) ^ m))

/-- Level-`m` monomial open patching ideal
$\mathfrak{a}_m(\varpi) = (\varpi^m, Y_0^m, \dots, Y_{g-1}^m)$ inside `MvPowerSeries (Fin g) O`. -/
noncomputable def openPatchingIdeal (O : Type*) [CommRing O] (g : ℕ) (ϖ : O) (m : ℕ) :
    Ideal (MvPowerSeries (Fin g) O) :=
  Ideal.span {MvPowerSeries.C (ϖ ^ m)} ⊔ coordPowIdeal O g m

/-- At level `m = 1`, `coordPowIdeal O g 1` coincides with `augmentationIdeal O g`. -/
theorem coordPowIdeal_one (O : Type*) [CommRing O] (g : ℕ) :
    coordPowIdeal O g 1 = augmentationIdeal O g := by
  rw [augmentationIdeal_eq_ofList_X]
  change Ideal.ofList (List.ofFn _) = Ideal.ofList (List.ofFn _)
  simp only [pow_one]

/-- At level `m = 1`, `openPatchingIdeal O g ϖ 1` equals `(C ϖ) ⊔ augmentationIdeal O g`. -/
theorem openPatchingIdeal_one (O : Type*) [CommRing O] (g : ℕ) (ϖ : O) :
    openPatchingIdeal O g ϖ 1 = Ideal.span {MvPowerSeries.C ϖ} ⊔ augmentationIdeal O g := by
  change Ideal.span {MvPowerSeries.C (ϖ ^ 1)} ⊔ coordPowIdeal O g 1 = _
  rw [pow_one, coordPowIdeal_one]

/-- For every `m ≥ 1`, `coordPowIdeal O g m` is contained in `augmentationIdeal O g`. -/
theorem coordPowIdeal_le_augmentationIdeal (O : Type*) [CommRing O] (g : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    coordPowIdeal O g m ≤ augmentationIdeal O g := by
  change Ideal.ofList _ ≤ augmentationIdeal O g
  rw [Ideal.span_le]
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  rw [SetLike.mem_coe, mem_augmentationIdeal_iff, ← augmentationHom_apply]
  exact augmentationHom_X_pow i hm

/-- Antitone nesting of `coordPowIdeal`: for `m₁ ≤ m₂`,
`coordPowIdeal O g m₂ ≤ coordPowIdeal O g m₁`. -/
theorem coordPowIdeal_antitone (O : Type*) [CommRing O] (g : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    coordPowIdeal O g m₂ ≤ coordPowIdeal O g m₁ := by
  change Ideal.ofList _ ≤ coordPowIdeal O g m₁
  rw [Ideal.span_le]
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  have hpow :
      (MvPowerSeries.X i : MvPowerSeries (Fin g) O) ^ m₂ =
        (MvPowerSeries.X i) ^ m₁ * (MvPowerSeries.X i) ^ (m₂ - m₁) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [SetLike.mem_coe, hpow]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- Antitone nesting of the level-`m` open patching ideals (`m₁ ≤ m₂`). -/
theorem openPatchingIdeal_antitone (O : Type*) [CommRing O] (g : ℕ) (ϖ : O) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) :
    openPatchingIdeal O g ϖ m₂ ≤ openPatchingIdeal O g ϖ m₁ := by
  apply sup_le_sup _ (coordPowIdeal_antitone O g hle)
  rw [Ideal.span_singleton_le_span_singleton]
  exact ⟨MvPowerSeries.C (ϖ ^ (m₂ - m₁)), by rw [← map_mul, ← pow_add, Nat.add_sub_of_le hle]⟩

/-- Whenever `ϖ ∈ IsLocalRing.maximalIdeal O` and `1 ≤ m`, `openPatchingIdeal O g ϖ m` is
contained in `IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O)`. -/
theorem openPatchingIdeal_le_maximalIdeal (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ)
    {ϖ : O} (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) {m : ℕ} (hm : 1 ≤ m) :
    openPatchingIdeal O g ϖ m ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) := by
  apply sup_le _ ((coordPowIdeal_le_augmentationIdeal O g hm).trans
    (augmentationIdeal_le_maximalIdeal O g))
  rw [Ideal.span_singleton_le_iff_mem, mem_maximalIdeal_mvPowerSeries_iff]
  rw [MvPowerSeries.constantCoeff_C]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_one]
  exact Ideal.mul_mem_right (ϖ ^ k) _ hϖ

/-- The `i`-th Diamond–Taylor–Wiles cyclotomic group-ring generator
$(1 + Y_i)^{p^m} - 1 \in \mathcal{O}\llbracket Y_0, \dots, Y_{g-1} \rrbracket$. -/
noncomputable def diamondGroupGen (O : Type*) [CommRing O] {g : ℕ} (p m : ℕ) (i : Fin g) :
    MvPowerSeries (Fin g) O :=
  (1 + MvPowerSeries.X i) ^ (p ^ m) - 1

/-- Ideal generated by `[(1 + X 0)^(p^m) - 1, …, (1 + X (g - 1))^(p^m) - 1]`. -/
noncomputable def diamondGroupIdeal (O : Type*) [CommRing O] (g p m : ℕ) :
    Ideal (MvPowerSeries (Fin g) O) :=
  Ideal.ofList (List.ofFn (fun i : Fin g ↦ diamondGroupGen O p m i))

/-- Level-`m` Diamond–Fujiwara group-ring open quotient ideal
$\mathfrak{b}_{p,m}(\varpi) = (\varpi^m, (1 + Y_0)^{p^m} - 1, \dots, (1 + Y_{g-1})^{p^m} - 1)$. -/
noncomputable def diamondOpenIdeal (O : Type*) [CommRing O] (g : ℕ) (ϖ : O) (p m : ℕ) :
    Ideal (MvPowerSeries (Fin g) O) :=
  Ideal.span {MvPowerSeries.C (ϖ ^ m)} ⊔ diamondGroupIdeal O g p m

/-- At level `m = 0`, `diamondGroupGen O p 0 i` simplifies to `MvPowerSeries.X i`. -/
@[simp]
theorem diamondGroupGen_zero (O : Type*) [CommRing O] {g : ℕ} (p : ℕ) (i : Fin g) :
    diamondGroupGen O p 0 i = MvPowerSeries.X i := by
  change (1 + MvPowerSeries.X i) ^ (p ^ 0) - 1 = MvPowerSeries.X i
  rw [pow_zero, pow_one, add_sub_cancel_left]

/-- At level `m = 0`, `diamondGroupIdeal O g p 0` recovers `augmentationIdeal O g`. -/
theorem diamondGroupIdeal_zero (O : Type*) [CommRing O] (g p : ℕ) :
    diamondGroupIdeal O g p 0 = augmentationIdeal O g := by
  rw [augmentationIdeal_eq_ofList_X]
  change Ideal.ofList (List.ofFn _) = Ideal.ofList (List.ofFn _)
  simp only [diamondGroupGen_zero]

/-- Every group-ring generator `(1 + X i)^(p^m) - 1` lies in `augmentationIdeal O g`. -/
theorem diamondGroupGen_mem_augmentationIdeal (O : Type*) [CommRing O] {g : ℕ} (p m : ℕ)
    (i : Fin g) :
    diamondGroupGen O p m i ∈ augmentationIdeal O g := by
  rw [mem_augmentationIdeal_iff, ← augmentationHom_apply]
  change augmentationHom O g ((1 + MvPowerSeries.X i) ^ (p ^ m) - 1) = 0
  rw [map_sub, map_pow, map_add, map_one, augmentationHom_X, add_zero, one_pow, sub_self]

/-- For all `p, m : ℕ`, `diamondGroupIdeal O g p m` is contained in `augmentationIdeal O g`. -/
theorem diamondGroupIdeal_le_augmentationIdeal (O : Type*) [CommRing O] (g p m : ℕ) :
    diamondGroupIdeal O g p m ≤ augmentationIdeal O g := by
  change Ideal.ofList _ ≤ augmentationIdeal O g
  rw [Ideal.span_le]
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact diamondGroupGen_mem_augmentationIdeal O p m i

private lemma sub_one_dvd_pow_sub_one {R : Type*} [CommRing R] (u : R) (k : ℕ) :
    u - 1 ∣ u ^ k - 1 := by
  induction k with
  | zero =>
    rw [pow_zero, sub_self]
    exact dvd_zero (u - 1)
  | succ n ih =>
    have hsplit : u ^ (n + 1) - 1 = u * (u ^ n - 1) + (u - 1) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right ih u) (dvd_refl (u - 1))

/-- Antitone divisibility filtration for `diamondGroupIdeal` (`m₁ ≤ m₂`). -/
theorem diamondGroupIdeal_antitone (O : Type*) [CommRing O] (g p : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    diamondGroupIdeal O g p m₂ ≤ diamondGroupIdeal O g p m₁ := by
  change Ideal.ofList _ ≤ diamondGroupIdeal O g p m₁
  rw [Ideal.span_le]
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  have hpow : p ^ m₂ = p ^ m₁ * p ^ (m₂ - m₁) := by rw [← pow_add, Nat.add_sub_of_le hle]
  have hdvd : diamondGroupGen O p m₁ i ∣ diamondGroupGen O p m₂ i := by
    change (1 + MvPowerSeries.X i) ^ (p ^ m₁) - 1 ∣ (1 + MvPowerSeries.X i) ^ (p ^ m₂) - 1
    rw [hpow, pow_mul]
    exact sub_one_dvd_pow_sub_one ((1 + MvPowerSeries.X i) ^ (p ^ m₁)) (p ^ (m₂ - m₁))
  obtain ⟨q, hq⟩ := hdvd
  rw [SetLike.mem_coe, hq]
  exact Ideal.mul_mem_right q _ (Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- Antitone nesting of the Diamond–Fujiwara open quotient ideals (`m₁ ≤ m₂`). -/
theorem diamondOpenIdeal_antitone (O : Type*) [CommRing O] (g : ℕ) (ϖ : O) (p : ℕ) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) :
    diamondOpenIdeal O g ϖ p m₂ ≤ diamondOpenIdeal O g ϖ p m₁ := by
  apply sup_le_sup _ (diamondGroupIdeal_antitone O g p hle)
  rw [Ideal.span_singleton_le_span_singleton]
  exact ⟨MvPowerSeries.C (ϖ ^ (m₂ - m₁)), by rw [← map_mul, ← pow_add, Nat.add_sub_of_le hle]⟩

/-- Whenever `ϖ ∈ IsLocalRing.maximalIdeal O` and `1 ≤ m`, `diamondOpenIdeal O g ϖ p m` is
contained in `IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O)`. -/
theorem diamondOpenIdeal_le_maximalIdeal (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ)
    {ϖ : O} (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    diamondOpenIdeal O g ϖ p m ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) := by
  apply sup_le _ ((diamondGroupIdeal_le_augmentationIdeal O g p m).trans
    (augmentationIdeal_le_maximalIdeal O g))
  rw [Ideal.span_singleton_le_iff_mem, mem_maximalIdeal_mvPowerSeries_iff]
  rw [MvPowerSeries.constantCoeff_C]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_one]
  exact Ideal.mul_mem_right (ϖ ^ k) _ hϖ

end LocalityAndOpenIdeals

/-! ### 5. Concrete Unconditional Witnesses and Sharpness Counterexamples -/

section ConcreteAndSharpness

/-- Unconditional regularity of `[X 0]` on `ℚ⟦X₀⟧` ($g = 1$). -/
theorem isRegular_rat_fin_one :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 1) ℚ) (coordVarList ℚ 1) :=
  isRegular_coordVarList ℚ 1

/-- Unconditional regularity of `[X 0, X 1]` on `ℚ⟦X₀, X₁⟧` ($g = 2$). -/
theorem isRegular_rat_fin_two :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 2) ℚ) (coordVarList ℚ 2) :=
  isRegular_coordVarList ℚ 2

/-- Unconditional regularity of `[X 0, X 1, X 2]` on `ℚ⟦X₀, X₁, X₂⟧` ($g = 3$). -/
theorem isRegular_rat_fin_three :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 3) ℚ) (coordVarList ℚ 3) :=
  isRegular_coordVarList ℚ 3

/-- Maximal-ideal identification on `ℚ⟦X₀, X₁, X₂⟧`: the maximal ideal equals `(X 0, X 1, X 2)`. -/
theorem maximalIdeal_rat_fin_three :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin 3) ℚ) = Ideal.ofList (coordVarList ℚ 3) := by
  rw [maximalIdeal_field_eq_augmentationIdeal, augmentationIdeal_eq_ofList_X]

/-- The singleton sequence `[5]` is a regular sequence on `ℤ`. -/
theorem isRegular_int_singleton_five : RingTheory.Sequence.IsRegular ℤ [(5 : ℤ)] := by
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨?_, ?_⟩
  · rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro n hn
    change (5 : ℤ) * n = 0 at hn
    omega
  · rw [ideal_smul_top_eq_self, Ideal.ofList_singleton]
    intro htop
    have hone : (1 : ℤ) ∈ Ideal.span {(5 : ℤ)} := by
      rw [← htop]
      exact Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hone
    omega

/-- For every `g : ℕ`, `coordVarList ℤ g ++ [C 5]` is a regular sequence of length `g + 1` on
`ℤ⟦X₀, …, X_{g-1}⟧`. -/
theorem isRegular_int_coord_append_five (g : ℕ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) ℤ)
      (coordVarList ℤ g ++ [MvPowerSeries.C (5 : ℤ)]) :=
  isRegular_coordVarList_append_map_C ℤ g isRegular_int_singleton_five

/-- Length-$3$ regular sequence `[X 0, X 1, C 5]` on `ℤ⟦X₀, X₁⟧` ($g = 2$). -/
theorem isRegular_int_fin_two_five :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 2) ℤ)
      (coordVarList ℤ 2 ++ [MvPowerSeries.C (5 : ℤ)]) :=
  isRegular_int_coord_append_five 2

/-- The principal ideal `(5)` in `ℤ` is prime. -/
theorem isPrime_span_five_int : (Ideal.span {(5 : ℤ)}).IsPrime := by
  rw [Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)]
  exact Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)

attribute [local instance] isPrime_span_five_int

/-- The uniformizer `5` generates the maximal ideal of `ℤ_(5)`. -/
theorem maximalIdeal_zloc_five_eq_ofList :
    IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(5 : ℤ)})) =
      Ideal.ofList [algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 5] := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  symm
  rw [← List.map_singleton, ← Ideal.map_ofList, Ideal.ofList_singleton]

/-- The uniformizer `[algebraMap ℤ ℤ_(5) 5]` is a regular sequence of length `1` on `ℤ_(5)`. -/
theorem isRegular_zloc_five_uniformizer :
    RingTheory.Sequence.IsRegular
      (Localization.AtPrime (Ideal.span {(5 : ℤ)}))
      [algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 5] := by
  let S := Localization.AtPrime (Ideal.span {(5 : ℤ)})
  let π : S := algebraMap ℤ S 5
  have hπ0 : π ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap ℤ S) := FaithfulSMul.algebraMap_injective ℤ S
    have h50 : (5 : ℤ) = 0 := hinj (h0.trans (map_zero (algebraMap ℤ S)).symm)
    omega
  have hπmem : π ∈ IsLocalRing.maximalIdeal S := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff S (Ideal.span {(5 : ℤ)}) (5 : ℤ)]
    exact Ideal.mem_span_singleton_self (5 : ℤ)
  have hπu : ¬ IsUnit π := by rwa [← IsLocalRing.notMem_maximalIdeal, Classical.not_not]
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨?_, ?_⟩
  · rw [isSMulRegular_iff_right_eq_zero_of_smul]
    exact fun _ hx ↦ (mul_eq_zero.mp hx).resolve_left hπ0
  · rw [ideal_smul_top_eq_self, Ideal.ofList_singleton]
    intro htop
    apply hπu
    rw [isUnit_iff_dvd_one, ← Ideal.mem_span_singleton, ← htop]
    exact Submodule.mem_top

/-- Over `ℤ_(5)`, `coordVarList ℤ_(5) g ++ [C 5]` is regular of length `g + 1` for every `g`. -/
theorem isRegular_zloc_five_coord_append_five (g : ℕ) :
    RingTheory.Sequence.IsRegular
      (MvPowerSeries (Fin g) (Localization.AtPrime (Ideal.span {(5 : ℤ)})))
      (coordVarList (Localization.AtPrime (Ideal.span {(5 : ℤ)})) g ++
        [MvPowerSeries.C (algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 5)]) :=
  isRegular_coordVarList_append_map_C
    (Localization.AtPrime (Ideal.span {(5 : ℤ)})) g isRegular_zloc_five_uniformizer

/-- Over `ℤ_(5)`, the maximal ideal of `ℤ_(5)⟦X₀, …, X_{g-1}⟧` is generated by
`coordVarList ℤ_(5) g ++ [C 5]` for every `g : ℕ`. -/
theorem maximalIdeal_zloc_five_mvPowerSeries (g : ℕ) :
    IsLocalRing.maximalIdeal
        (MvPowerSeries (Fin g) (Localization.AtPrime (Ideal.span {(5 : ℤ)}))) =
      Ideal.ofList
        (coordVarList (Localization.AtPrime (Ideal.span {(5 : ℤ)})) g ++
          [MvPowerSeries.C (algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 5)]) :=
  maximalIdeal_eq_ofList_coord_append
    (Localization.AtPrime (Ideal.span {(5 : ℤ)})) g maximalIdeal_zloc_five_eq_ofList

/-- Concrete regular system of parameters of length $2$ on `ℤ_(5)⟦X₀⟧` ($g = 1$). -/
theorem isRegular_zloc_five_fin_one :
    RingTheory.Sequence.IsRegular
      (MvPowerSeries (Fin 1) (Localization.AtPrime (Ideal.span {(5 : ℤ)})))
      (coordVarList (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 1 ++
        [MvPowerSeries.C (algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 5)]) :=
  isRegular_zloc_five_coord_append_five 1

/-- Concrete regular system of parameters of length $3$ on `ℤ_(5)⟦X₀, X₁⟧` ($g = 2$). -/
theorem isRegular_zloc_five_fin_two :
    RingTheory.Sequence.IsRegular
      (MvPowerSeries (Fin 2) (Localization.AtPrime (Ideal.span {(5 : ℤ)})))
      (coordVarList (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 2 ++
        [MvPowerSeries.C (algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 5)]) :=
  isRegular_zloc_five_coord_append_five 2

/-- Concrete regular system of parameters of length $4$ on `ℤ_(5)⟦X₀, X₁, X₂⟧` ($g = 3$). -/
theorem isRegular_zloc_five_fin_three :
    RingTheory.Sequence.IsRegular
      (MvPowerSeries (Fin 3) (Localization.AtPrime (Ideal.span {(5 : ℤ)})))
      (coordVarList (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 3 ++
        [MvPowerSeries.C (algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 5)]) :=
  isRegular_zloc_five_coord_append_five 3

/-- The finite ring `ZMod 4` is a commutative local ring. -/
theorem isLocalRing_zmod_four : IsLocalRing (ZMod 4) := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))

attribute [local instance] isLocalRing_zmod_four

/-- Even over the non-reduced Artinian ring `ZMod 4`, `coordVarList (ZMod 4) g` is a regular
sequence on `MvPowerSeries (Fin g) (ZMod 4)` for every `g : ℕ`. -/
theorem isRegular_zmod_four_coord (g : ℕ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) (ZMod 4)) (coordVarList (ZMod 4) g) :=
  isRegular_coordVarList (ZMod 4) g

/-- Concrete coordinate regularity over `ZMod 4` for $g = 2$. -/
theorem isRegular_zmod_four_fin_two :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 2) (ZMod 4)) (coordVarList (ZMod 4) 2) :=
  isRegular_zmod_four_coord 2

/-- In `MvPowerSeries (Fin 1) (ZMod 4)`, `MvPowerSeries.X (0 : Fin 1)` is `IsSMulRegular`. -/
theorem isSMulRegular_X_zero_zmod_four :
    IsSMulRegular (MvPowerSeries (Fin 1) (ZMod 4))
      (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod 4)) :=
  isSMulRegular_X (ZMod 4) (0 : Fin 1)

/-- `MvPowerSeries.C (2 : ZMod 4)` lies in the maximal ideal of `MvPowerSeries (Fin 1) (ZMod 4)`. -/
theorem C_two_mem_maximalIdeal_zmod_four :
    (MvPowerSeries.C (2 : ZMod 4) : MvPowerSeries (Fin 1) (ZMod 4)) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 1) (ZMod 4)) := by
  rw [mem_maximalIdeal_mvPowerSeries_iff, MvPowerSeries.constantCoeff_C]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
  revert b
  decide

/-- `MvPowerSeries.C (2 : ZMod 4)` is nonzero in `MvPowerSeries (Fin 1) (ZMod 4)`. -/
theorem C_two_ne_zero_zmod_four :
    (MvPowerSeries.C (2 : ZMod 4) : MvPowerSeries (Fin 1) (ZMod 4)) ≠ 0 := by
  intro h0
  have h20 : (2 : ZMod 4) = 0 := by
    simpa only [MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_zero] using
      congrArg MvPowerSeries.constantCoeff h0
  exact (by decide : (2 : ZMod 4) ≠ 0) h20

/-- **Sharpness Counterexample**: in `MvPowerSeries (Fin 1) (ZMod 4)`, the nonzero maximal-ideal
element `MvPowerSeries.C (2 : ZMod 4)` is NOT `IsSMulRegular` because `C 2 * C 2 = 0`. -/
theorem not_isSMulRegular_C_two_zmod_four :
    ¬ IsSMulRegular (MvPowerSeries (Fin 1) (ZMod 4))
        (MvPowerSeries.C (2 : ZMod 4) : MvPowerSeries (Fin 1) (ZMod 4)) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro hreg
  apply C_two_ne_zero_zmod_four
  apply hreg
  rw [smul_eq_mul, ← map_mul]
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  rw [h22, map_zero]

/-- **Sharpness Counterexample**: `[C 2, X 0]` fails `IsWeaklyRegular` on
`MvPowerSeries (Fin 1) (ZMod 4)`. -/
theorem not_isWeaklyRegular_C_two_X_zmod_four :
    ¬ RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin 1) (ZMod 4))
        ([MvPowerSeries.C (2 : ZMod 4), MvPowerSeries.X (0 : Fin 1)] :
          List (MvPowerSeries (Fin 1) (ZMod 4))) := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
  exact fun h ↦ not_isSMulRegular_C_two_zmod_four h.1

/-- **Sharpness Counterexample**: `[X 0, C 2]` also fails `IsWeaklyRegular` on
`MvPowerSeries (Fin 1) (ZMod 4)`, showing sharpness of `isRegular_coordVarList_append_map_C_iff`. -/
theorem not_isWeaklyRegular_X_C_two_zmod_four :
    ¬ RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin 1) (ZMod 4))
        ([MvPowerSeries.X (0 : Fin 1), MvPowerSeries.C (2 : ZMod 4)] :
          List (MvPowerSeries (Fin 1) (ZMod 4))) := by
  change ¬ RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin 1) (ZMod 4))
    (coordVarList (ZMod 4) 1 ++ [(2 : ZMod 4)].map MvPowerSeries.C)
  rw [isWeaklyRegular_coord_append_C_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro hreg
  have h20 : (2 : ZMod 4) = 0 := hreg (2 : ZMod 4) (by decide : (2 : ZMod 4) • (2 : ZMod 4) = 0)
  exact (by decide : (2 : ZMod 4) ≠ 0) h20

/-- Singleton coordinate sequence `[MvPowerSeries.X 0]` succeeds as `IsRegular` on
`MvPowerSeries (Fin 1) (ZMod 4)`, contrasting with `[C 2, X 0]` and `[X 0, C 2]`. -/
theorem isRegular_singleton_X_zero_zmod_four :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 1) (ZMod 4))
      ([MvPowerSeries.X (0 : Fin 1)] : List (MvPowerSeries (Fin 1) (ZMod 4))) :=
  isRegular_zmod_four_coord 1

end ConcreteAndSharpness

end NumberTheory.ModularityLifting.PowerSeriesAugmentation
