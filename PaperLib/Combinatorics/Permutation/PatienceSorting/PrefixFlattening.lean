module

public import PaperLib.Combinatorics.Permutation.PatienceSorting.Records
public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Bottom-to-Top Permutation Maxima, Sequence Flattening, and Prefix Rearrangement

This module develops bottom-to-top maxima of permutations (`PaperLib.Equiv.Perm.bottomToTopMaxima`)
as the inverse dual of left-to-right maxima, canonical order-preserving sequence flattening
(`PaperLib.Equiv.Perm.flatten`) via `(Tuple.sort f)⁻¹`, prefix flattening
(`PaperLib.Equiv.Perm.prefixFlatten`), prefix permutation embedding
(`PaperLib.Equiv.Perm.embedPrefix`), and prefix rearrangement
(`PaperLib.Equiv.Perm.rearrangePrefix`) with its prefix-flattening fiber equivalence
(`PaperLib.Equiv.Perm.rearrangePrefixEquiv`).

## Main definitions

- `PaperLib.Equiv.Perm.bottomToTopMaxima`: bottom-to-top maximum values of a permutation.
- `PaperLib.Equiv.Perm.flatten`: canonical flattening of a finite sequence into a permutation.
- `PaperLib.Equiv.Perm.prefixFlatten`: prefix flattening (standardization) of a permutation.
- `PaperLib.Equiv.Perm.embedPrefix`: canonical embedding of `Equiv.Perm (Fin k)` into
  `Equiv.Perm (Fin n)` fixing indices `≥ k`.
- `PaperLib.Equiv.Perm.rearrangePrefix`: prefix rearrangement of a permutation between relative
  patterns.
- `PaperLib.Equiv.Perm.rearrangePrefixEquiv`: explicit bijection between prefix-flattening fibers.

## Main results

- `PaperLib.Equiv.Perm.bottomToTopMaxima_def`, `PaperLib.Equiv.Perm.mem_bottomToTopMaxima`,
  `PaperLib.Equiv.Perm.bottomToTopMaxima_inv`, `PaperLib.Equiv.Perm.leftToRightMaxima_inv`,
  `PaperLib.Equiv.Perm.zero_mem_bottomToTopMaxima`,
  `PaperLib.Equiv.Perm.last_mem_bottomToTopMaxima`,
  `PaperLib.Equiv.Perm.sum_card_bottomToTopMaxima_eq_factorial_mul_harmonic`,
  `PaperLib.Equiv.Perm.expect_card_bottomToTopMaxima_eq_harmonic`,
  `PaperLib.Equiv.Perm.expect_card_bottomToTopMaxima_real_eq_harmonic`: bottom-to-top maximum
  values of a permutation and their harmonic total and expectation identities.
- `PaperLib.Equiv.Perm.flatten_def`, `PaperLib.Equiv.Perm.flatten_perm`,
  `PaperLib.Equiv.Perm.flatten_lt_flatten_iff`, `PaperLib.Equiv.Perm.isOrderIsomorphic_flatten`,
  `PaperLib.Equiv.Perm.flatten_eq_iff_isOrderIsomorphic`,
  `PaperLib.Equiv.Perm.flatten_eq_flatten_iff`, `PaperLib.Equiv.Perm.flatten_last_eq_last_iff`:
  order-isomorphism characterizations of canonical sequence flattening.
- `PaperLib.Equiv.Perm.prefixFlatten_def`, `PaperLib.Equiv.Perm.isOrderIsomorphic_prefixFlatten`,
  `PaperLib.Equiv.Perm.prefixFlatten_lt_iff`, `PaperLib.Equiv.Perm.prefixFlatten_eq_iff`,
  `PaperLib.Equiv.Perm.prefixFlatten_self`, `PaperLib.Equiv.Perm.prefixFlatten_prefixFlatten`,
  `PaperLib.Equiv.Perm.prefixFlatten_last_eq_last_iff`: prefix flattening of permutations and its
  functoriality under nested prefixes.
- `PaperLib.Equiv.Perm.embedPrefix_def`, `PaperLib.Equiv.Perm.embedPrefix_apply_lt`,
  `PaperLib.Equiv.Perm.embedPrefix_apply_ge`, `PaperLib.Equiv.Perm.embedPrefix_apply_castLE`,
  `PaperLib.Equiv.Perm.embedPrefix_one`, `PaperLib.Equiv.Perm.embedPrefix_mul`,
  `PaperLib.Equiv.Perm.embedPrefix_inv`, `PaperLib.Equiv.Perm.embedPrefix_injective`: algebraic
  properties of prefix embedding.
- `PaperLib.Equiv.Perm.rearrangePrefix_def`, `PaperLib.Equiv.Perm.rearrangePrefix_apply_lt`,
  `PaperLib.Equiv.Perm.rearrangePrefix_apply_ge`,
  `PaperLib.Equiv.Perm.rearrangePrefix_apply_castLE`, `PaperLib.Equiv.Perm.rearrangePrefix_self`,
  `PaperLib.Equiv.Perm.rearrangePrefix_rearrangePrefix`,
  `PaperLib.Equiv.Perm.rearrangePrefix_symm`, `PaperLib.Equiv.Perm.prefixFlatten_rearrangePrefix`,
  `PaperLib.Equiv.Perm.rearrangePrefixEquiv_apply`,
  `PaperLib.Equiv.Perm.rearrangePrefixEquiv_symm_apply`,
  `PaperLib.Equiv.Perm.rearrangePrefix_eq_last_iff`,
  `PaperLib.Equiv.Perm.rearrangePrefix_apply_castLE_of_eq`,
  `PaperLib.Equiv.Perm.rearrangePrefix_apply_last_eq_last_iff`: prefix rearrangement laws, fiber
  bijections between prefix-flattening classes, and tracking of the maximum value `Fin.last n`.

## References

- Rodica Simion and Frank W. Schmidt, *Restricted Permutations*, European Journal of Combinatorics
  (1985), DOI `10.1016/s0195-6698(85)80052-4`.
- David Aldous and Persi Diaconis, *Longest increasing subsequences: from patience sorting to the
  Baik-Deift-Johansson theorem*, Bulletin of the American Mathematical Society (1999),
  DOI `10.1090/s0273-0979-99-00796-x`.
- Miklós Bóna, *Combinatorics of Permutations*, CRC Press (2022),
  DOI `10.1201/9780429274107`.
- Sergey Kitaev, *Patterns in Permutations and Words*, Springer, Berlin (2011),
  DOI `10.1007/978-3-642-17333-2`.
-/

public section

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section BottomToTopMaxima

/-- The finset of bottom-to-top maximum values of `π : Equiv.Perm (Fin n)`: values `v` whose
position `π.symm v` lies strictly to the right of every smaller value `u < v`. -/
@[expose]
def bottomToTopMaxima {n : ℕ} (π : Perm (Fin n)) : Finset (Fin n) :=
  leftToRightMaxima π⁻¹

/-- Definitional equation for `PaperLib.Equiv.Perm.bottomToTopMaxima`. -/
theorem bottomToTopMaxima_def {n : ℕ} (π : Perm (Fin n)) :
    bottomToTopMaxima π = leftToRightMaxima π⁻¹ :=
  rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.bottomToTopMaxima`. -/
theorem mem_bottomToTopMaxima {n : ℕ} {π : Perm (Fin n)} {v : Fin n} :
    v ∈ bottomToTopMaxima π ↔ ∀ u < v, π.symm u < π.symm v := by
  rw [bottomToTopMaxima_def, mem_leftToRightMaxima]
  rfl

/-- Bottom-to-top maxima of `π⁻¹` coincide with left-to-right maxima of `π`. -/
@[simp]
theorem bottomToTopMaxima_inv {n : ℕ} (π : Perm (Fin n)) :
    bottomToTopMaxima π⁻¹ = leftToRightMaxima π := by
  rw [bottomToTopMaxima_def, inv_inv]

/-- Left-to-right maxima of `π⁻¹` coincide with bottom-to-top maxima of `π`. -/
@[simp]
theorem leftToRightMaxima_inv {n : ℕ} (π : Perm (Fin n)) :
    leftToRightMaxima π⁻¹ = bottomToTopMaxima π :=
  rfl

/-- For `NeZero n`, `0` is always a bottom-to-top maximum of `π : Equiv.Perm (Fin n)`. -/
theorem zero_mem_bottomToTopMaxima {n : ℕ} [NeZero n] (π : Perm (Fin n)) :
    0 ∈ bottomToTopMaxima π := by
  rw [mem_bottomToTopMaxima]
  simp

/-- The final entry `π (Fin.last n)` is always a bottom-to-top maximum of `π`. -/
theorem last_mem_bottomToTopMaxima {n : ℕ} (π : Perm (Fin (n + 1))) :
    π (Fin.last n) ∈ bottomToTopMaxima π := by
  rw [mem_bottomToTopMaxima]
  intro u hu
  rw [symm_apply_apply]
  exact lt_of_le_of_ne (Fin.le_last _) fun h ↦
    hu.ne (π.symm.injective (h.trans (symm_apply_apply π (Fin.last n)).symm))

/-- Total number of bottom-to-top maxima over `Equiv.Perm (Fin n)` equals `n! * harmonic n` in
`ℚ`. -/
theorem sum_card_bottomToTopMaxima_eq_factorial_mul_harmonic (n : ℕ) :
    (∑ π : Perm (Fin n), ((bottomToTopMaxima π).card : ℚ)) = (n.factorial : ℚ) * harmonic n := by
  rw [← sum_card_leftToRightMaxima_eq_factorial_mul_harmonic n]
  refine Fintype.sum_equiv (_root_.Equiv.inv (Perm (Fin n))) _ _ fun π ↦ ?_
  simp

/-- The average number of bottom-to-top maxima of a uniformly random permutation in
`Equiv.Perm (Fin n)` equals `harmonic n` in `ℚ`. -/
theorem expect_card_bottomToTopMaxima_eq_harmonic (n : ℕ) :
    (∑ π : Perm (Fin n), ((bottomToTopMaxima π).card : ℚ)) / (n.factorial : ℚ) = harmonic n := by
  rw [sum_card_bottomToTopMaxima_eq_factorial_mul_harmonic, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- The average number of bottom-to-top maxima of a uniformly random permutation in
`Equiv.Perm (Fin n)` equals `(harmonic n : ℝ)`. -/
theorem expect_card_bottomToTopMaxima_real_eq_harmonic (n : ℕ) :
    (∑ π : Perm (Fin n), ((bottomToTopMaxima π).card : ℝ)) / (n.factorial : ℝ) =
      (harmonic n : ℝ) := by
  have h := congrArg (Rat.castHom ℝ) (expect_card_bottomToTopMaxima_eq_harmonic n)
  simpa only [map_div₀, map_sum, map_natCast, Rat.coe_castHom] using h

end BottomToTopMaxima

section Flattening

/-- Canonical flattening `(Tuple.sort f)⁻¹` of a finite tuple `f : Fin k → α` into
`Equiv.Perm (Fin k)`. When `f` is injective, `flatten f` is the unique permutation order-isomorphic
to `f`. -/
@[expose]
def flatten {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α) : Perm (Fin k) :=
  (Tuple.sort f)⁻¹

/-- Definitional equation for `PaperLib.Equiv.Perm.flatten`. -/
theorem flatten_def {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α) :
    flatten f = (Tuple.sort f)⁻¹ :=
  rfl

/-- Flattening a permutation `π : Equiv.Perm (Fin k)` recovers `π`. -/
@[simp]
theorem flatten_perm {k : ℕ} (π : Perm (Fin k)) : flatten π = π := by
  simp [flatten_def]

/-- For an injective tuple `f : Fin k → α`, `flatten f` preserves strict order comparisons. -/
theorem flatten_lt_flatten_iff {k : ℕ} {α : Type*} [LinearOrder α] {f : Fin k → α}
    (hf : Function.Injective f) (i j : Fin k) : flatten f i < flatten f j ↔ f i < f j := by
  have hsm : StrictMono (f ∘ ⇑(Tuple.sort f)) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  rw [← hsm.lt_iff_lt, Function.comp_apply, Function.comp_apply, flatten_def]
  simp

/-- For an injective tuple `f : Fin k → α`, `flatten f` is order-isomorphic to `f`. -/
theorem isOrderIsomorphic_flatten {k : ℕ} {α : Type*} [LinearOrder α] {f : Fin k → α}
    (hf : Function.Injective f) : IsOrderIsomorphic (flatten f) f :=
  (isOrderIsomorphic_def _ _).mpr (flatten_lt_flatten_iff hf)

/-- For an injective tuple `f : Fin k → α`, a permutation `p : Equiv.Perm (Fin k)` equals
`flatten f` iff `p` is order-isomorphic to `f`. -/
theorem flatten_eq_iff_isOrderIsomorphic {k : ℕ} {α : Type*} [LinearOrder α] {f : Fin k → α}
    (hf : Function.Injective f) (p : Perm (Fin k)) : flatten f = p ↔ IsOrderIsomorphic p f := by
  constructor
  · rintro rfl
    exact isOrderIsomorphic_flatten hf
  · intro hp
    exact IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
      ((isOrderIsomorphic_flatten hf).trans hp.symm)

/-- Two injective tuples of length `k` have the same flattening iff they are order-isomorphic. -/
theorem flatten_eq_flatten_iff {k : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : Fin k → α} {g : Fin k → β} (hf : Function.Injective f) (hg : Function.Injective g) :
    flatten f = flatten g ↔ IsOrderIsomorphic f g := by
  rw [flatten_eq_iff_isOrderIsomorphic hf]
  exact ⟨fun h ↦ h.symm.trans (isOrderIsomorphic_flatten hg),
    fun h ↦ (isOrderIsomorphic_flatten hg).trans h.symm⟩

/-- For an injective tuple `f : Fin (k + 1) → α`, `flatten f` sends `Fin.last k` to `Fin.last k`
iff `f (Fin.last k)` is strictly larger than all earlier entries. -/
theorem flatten_last_eq_last_iff {k : ℕ} {α : Type*} [LinearOrder α] {f : Fin (k + 1) → α}
    (hf : Function.Injective f) :
    flatten f (Fin.last k) = Fin.last k ↔ ∀ i : Fin k, f i.castSucc < f (Fin.last k) := by
  constructor
  · intro h i
    rw [← flatten_lt_flatten_iff hf, h]
    exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦
      Fin.castSucc_ne_last i ((flatten f).injective (heq.trans h.symm))
  · intro h
    by_contra hne
    have hlt : (flatten f).symm (Fin.last k) < Fin.last k :=
      lt_of_le_of_ne (Fin.le_last _) fun heq ↦ hne ((flatten f).eq_symm_apply.mp heq.symm)
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hlt.ne
    have hfl : flatten f i.castSucc < flatten f (Fin.last k) :=
      (flatten_lt_flatten_iff hf _ _).mpr (h i)
    rw [hi, apply_symm_apply] at hfl
    exact not_lt_of_ge (Fin.le_last _) hfl

/-- Prefix flattening (standardization) of the length-`k` prefix of `π : Equiv.Perm (Fin n)`
for `hk : k ≤ n`. -/
@[expose]
def prefixFlatten {k n : ℕ} (hk : k ≤ n) (π : Perm (Fin n)) : Perm (Fin k) :=
  flatten fun i : Fin k ↦ π (Fin.castLE hk i)

/-- Definitional equation for `PaperLib.Equiv.Perm.prefixFlatten`. -/
theorem prefixFlatten_def {k n : ℕ} (hk : k ≤ n) (π : Perm (Fin n)) :
    prefixFlatten hk π = flatten fun i : Fin k ↦ π (Fin.castLE hk i) :=
  rfl

/-- `prefixFlatten hk π` is order-isomorphic to the length-`k` prefix of `π`. -/
theorem isOrderIsomorphic_prefixFlatten {k n : ℕ} (hk : k ≤ n) (π : Perm (Fin n)) :
    IsOrderIsomorphic (prefixFlatten hk π) fun i : Fin k ↦ π (Fin.castLE hk i) :=
  isOrderIsomorphic_flatten (π.injective.comp (Fin.castLE_injective hk))

/-- Strict-order characterization of `PaperLib.Equiv.Perm.prefixFlatten`. -/
theorem prefixFlatten_lt_iff {k n : ℕ} (hk : k ≤ n) (π : Perm (Fin n)) (i j : Fin k) :
    prefixFlatten hk π i < prefixFlatten hk π j ↔ π (Fin.castLE hk i) < π (Fin.castLE hk j) :=
  flatten_lt_flatten_iff (π.injective.comp (Fin.castLE_injective hk)) i j

/-- Characterization of `prefixFlatten hk π = p` via order-isomorphism. -/
theorem prefixFlatten_eq_iff {k n : ℕ} (hk : k ≤ n) (π : Perm (Fin n)) (p : Perm (Fin k)) :
    prefixFlatten hk π = p ↔ IsOrderIsomorphic p fun i : Fin k ↦ π (Fin.castLE hk i) :=
  flatten_eq_iff_isOrderIsomorphic (π.injective.comp (Fin.castLE_injective hk)) p

/-- Prefix flattening the entire permutation recovers the permutation. -/
@[simp]
theorem prefixFlatten_self {n : ℕ} (π : Perm (Fin n)) : prefixFlatten le_rfl π = π := by
  rw [prefixFlatten_eq_iff]
  exact (isOrderIsomorphic_def _ _).mpr fun i j ↦ Iff.rfl

/-- Prefix flattening is functorial with respect to nested prefixes. -/
theorem prefixFlatten_prefixFlatten {k₁ k₂ n : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n)
    (π : Perm (Fin n)) :
    prefixFlatten hk₁ (prefixFlatten hk₂ π) = prefixFlatten (hk₁.trans hk₂) π := by
  rw [prefixFlatten_eq_iff]
  refine (isOrderIsomorphic_def _ _).mpr fun i j ↦ ?_
  rw [prefixFlatten_lt_iff, prefixFlatten_lt_iff]
  rfl

/-- For `hk : m + 1 ≤ n`, `prefixFlatten hk π` fixes `Fin.last m` iff `π ⟨m, hk⟩` exceeds all
earlier prefix entries. -/
theorem prefixFlatten_last_eq_last_iff {m n : ℕ} (hk : m + 1 ≤ n) (π : Perm (Fin n)) :
    prefixFlatten hk π (Fin.last m) = Fin.last m ↔
      ∀ i : Fin m, π (Fin.castLE hk i.castSucc) < π ⟨m, hk⟩ :=
  flatten_last_eq_last_iff (π.injective.comp (Fin.castLE_injective hk))

end Flattening

section PrefixRearrangement

/-- Embed a permutation `σ : Equiv.Perm (Fin k)` along `hk : k ≤ n` into `Equiv.Perm (Fin n)` by
acting as `(σ ⟨i, hi⟩).castLE hk` on `(i : ℕ) < k` and as the identity for `k ≤ (i : ℕ)`. -/
@[expose]
def embedPrefix {k n : ℕ} (hk : k ≤ n) (σ : Perm (Fin k)) : Perm (Fin n) where
  toFun i := if hi : (i : ℕ) < k then (σ ⟨i, hi⟩).castLE hk else i
  invFun i := if hi : (i : ℕ) < k then (σ.symm ⟨i, hi⟩).castLE hk else i
  left_inv i := by
    dsimp only
    by_cases hi : (i : ℕ) < k
    · have hlt : ((σ ⟨i, hi⟩).castLE hk : ℕ) < k := (σ ⟨i, hi⟩).isLt
      rw [dite_eq_left hi, dite_eq_left hlt]
      simp
    · rw [dite_eq_right hi, dite_eq_right hi]
  right_inv i := by
    dsimp only
    by_cases hi : (i : ℕ) < k
    · have hlt : ((σ.symm ⟨i, hi⟩).castLE hk : ℕ) < k := (σ.symm ⟨i, hi⟩).isLt
      rw [dite_eq_left hi, dite_eq_left hlt]
      simp
    · rw [dite_eq_right hi, dite_eq_right hi]

/-- Definitional equation for `PaperLib.Equiv.Perm.embedPrefix`. -/
theorem embedPrefix_def {k n : ℕ} (hk : k ≤ n) (σ : Perm (Fin k)) (i : Fin n) :
    embedPrefix hk σ i = if hi : (i : ℕ) < k then (σ ⟨i, hi⟩).castLE hk else i :=
  rfl

/-- Evaluation of `embedPrefix hk σ` on an index `(i : ℕ) < k`. -/
theorem embedPrefix_apply_lt {k n : ℕ} (hk : k ≤ n) (σ : Perm (Fin k)) {i : Fin n}
    (hi : (i : ℕ) < k) : embedPrefix hk σ i = (σ ⟨i, hi⟩).castLE hk :=
  dite_eq_left hi

/-- Evaluation of `embedPrefix hk σ` on an index `k ≤ (i : ℕ)`. -/
theorem embedPrefix_apply_ge {k n : ℕ} (hk : k ≤ n) (σ : Perm (Fin k)) {i : Fin n}
    (hi : k ≤ (i : ℕ)) : embedPrefix hk σ i = i :=
  dite_eq_right (Nat.not_lt.mpr hi)

/-- Evaluation of `embedPrefix hk σ` on `Fin.castLE hk j`. -/
@[simp]
theorem embedPrefix_apply_castLE {k n : ℕ} (hk : k ≤ n) (σ : Perm (Fin k)) (j : Fin k) :
    embedPrefix hk σ (Fin.castLE hk j) = (σ j).castLE hk :=
  embedPrefix_apply_lt hk σ j.isLt

/-- Embedding the identity permutation yields the identity permutation. -/
@[simp]
theorem embedPrefix_one {k n : ℕ} (hk : k ≤ n) :
    embedPrefix hk (1 : Perm (Fin k)) = 1 := by
  ext i
  by_cases hi : (i : ℕ) < k
  · rw [embedPrefix_apply_lt hk _ hi]
    rfl
  · rw [embedPrefix_apply_ge hk _ (Nat.le_of_not_lt hi)]
    rfl

/-- `embedPrefix hk` preserves multiplication of permutations. -/
theorem embedPrefix_mul {k n : ℕ} (hk : k ≤ n) (σ τ : Perm (Fin k)) :
    embedPrefix hk σ * embedPrefix hk τ = embedPrefix hk (σ * τ) := by
  ext i
  by_cases hi : (i : ℕ) < k
  · rw [mul_apply, embedPrefix_apply_lt hk τ hi, embedPrefix_apply_castLE,
      embedPrefix_apply_lt hk (σ * τ) hi, mul_apply]
  · have hge := Nat.le_of_not_lt hi
    rw [mul_apply, embedPrefix_apply_ge hk τ hge, embedPrefix_apply_ge hk σ hge,
      embedPrefix_apply_ge hk (σ * τ) hge]

/-- `embedPrefix hk` preserves inversion of permutations. -/
theorem embedPrefix_inv {k n : ℕ} (hk : k ≤ n) (σ : Perm (Fin k)) :
    (embedPrefix hk σ)⁻¹ = embedPrefix hk σ⁻¹ := by
  ext i
  rfl

/-- `embedPrefix hk` is injective. -/
theorem embedPrefix_injective {k n : ℕ} (hk : k ≤ n) :
    Function.Injective (embedPrefix hk) := by
  intro σ τ h
  ext j
  have hj := congrFun (congrArg DFunLike.coe h) (Fin.castLE hk j)
  simpa using congrArg Fin.val hj

/-- Rearrange the length-`k` prefix of `r : Equiv.Perm (Fin n)` from relative pattern `p` to
relative pattern `q`, defined as `r * embedPrefix hk (p⁻¹ * q)`. -/
@[expose]
def rearrangePrefix {k n : ℕ} (hk : k ≤ n) (p q : Perm (Fin k)) (r : Perm (Fin n)) :
    Perm (Fin n) :=
  r * embedPrefix hk (p⁻¹ * q)

/-- Definitional equation for `PaperLib.Equiv.Perm.rearrangePrefix`. -/
theorem rearrangePrefix_def {k n : ℕ} (hk : k ≤ n) (p q : Perm (Fin k)) (r : Perm (Fin n)) :
    rearrangePrefix hk p q r = r * embedPrefix hk (p⁻¹ * q) :=
  rfl

/-- Evaluation of `rearrangePrefix` on a prefix index `(i : ℕ) < k`. -/
theorem rearrangePrefix_apply_lt {k n : ℕ} (hk : k ≤ n) (p q : Perm (Fin k)) (r : Perm (Fin n))
    {i : Fin n} (hi : (i : ℕ) < k) :
    rearrangePrefix hk p q r i = r (((p⁻¹ * q) ⟨i, hi⟩).castLE hk) := by
  rw [rearrangePrefix_def, mul_apply, embedPrefix_apply_lt hk _ hi]

/-- Outside the length-`k` prefix (`k ≤ (i : ℕ)`), `rearrangePrefix` agrees with `r`. -/
theorem rearrangePrefix_apply_ge {k n : ℕ} (hk : k ≤ n) (p q : Perm (Fin k)) (r : Perm (Fin n))
    {i : Fin n} (hi : k ≤ (i : ℕ)) :
    rearrangePrefix hk p q r i = r i := by
  rw [rearrangePrefix_def, mul_apply, embedPrefix_apply_ge hk _ hi]

/-- Evaluation of `rearrangePrefix` at a prefix index `Fin.castLE hk j`. -/
theorem rearrangePrefix_apply_castLE {k n : ℕ} (hk : k ≤ n) (p q : Perm (Fin k)) (r : Perm (Fin n))
    (j : Fin k) :
    rearrangePrefix hk p q r (Fin.castLE hk j) = r (Fin.castLE hk ((p⁻¹ * q) j)) := by
  rw [rearrangePrefix_def, mul_apply, embedPrefix_apply_castLE]

/-- Rearranging a prefix from `p` to `p` leaves `r` unchanged. -/
@[simp]
theorem rearrangePrefix_self {k n : ℕ} (hk : k ≤ n) (p : Perm (Fin k)) (r : Perm (Fin n)) :
    rearrangePrefix hk p p r = r := by
  simp [rearrangePrefix_def]

/-- Sequential prefix rearrangements compose along the middle pattern. -/
theorem rearrangePrefix_rearrangePrefix {k n : ℕ} (hk : k ≤ n) (p q t : Perm (Fin k))
    (r : Perm (Fin n)) :
    rearrangePrefix hk q t (rearrangePrefix hk p q r) = rearrangePrefix hk p t r := by
  rw [rearrangePrefix_def, rearrangePrefix_def, rearrangePrefix_def, mul_assoc, embedPrefix_mul]
  simp

/-- Swapping `p` and `q` gives the two-sided inverse of `rearrangePrefix hk p q`. -/
theorem rearrangePrefix_symm {k n : ℕ} (hk : k ≤ n) (p q : Perm (Fin k)) (r : Perm (Fin n)) :
    rearrangePrefix hk q p (rearrangePrefix hk p q r) = r := by
  rw [rearrangePrefix_rearrangePrefix, rearrangePrefix_self]

/-- If `r` has prefix flattening `p`, then `rearrangePrefix hk p q r` has prefix flattening `q`. -/
theorem prefixFlatten_rearrangePrefix {k n : ℕ} {hk : k ≤ n} {p q : Perm (Fin k)}
    {r : Perm (Fin n)} (hr : prefixFlatten hk r = p) :
    prefixFlatten hk (rearrangePrefix hk p q r) = q := by
  have hiso : IsOrderIsomorphic p fun i : Fin k ↦ r (Fin.castLE hk i) :=
    (prefixFlatten_eq_iff hk r p).mp hr
  rw [prefixFlatten_eq_iff]
  refine (isOrderIsomorphic_def _ _).mpr fun i j ↦ ?_
  rw [rearrangePrefix_apply_castLE, rearrangePrefix_apply_castLE,
    ← (isOrderIsomorphic_def _ _).mp hiso ((p⁻¹ * q) i) ((p⁻¹ * q) j)]
  simp

/-- Explicit bijection between the prefix-flattening fibers
`{r : Perm (Fin n) // prefixFlatten hk r = p}` and
`{r : Perm (Fin n) // prefixFlatten hk r = q}`. -/
@[expose]
def rearrangePrefixEquiv {k n : ℕ} (hk : k ≤ n) (p q : Perm (Fin k)) :
    {r : Perm (Fin n) // prefixFlatten hk r = p} ≃
      {r : Perm (Fin n) // prefixFlatten hk r = q} where
  toFun r := ⟨rearrangePrefix hk p q r.1, prefixFlatten_rearrangePrefix r.2⟩
  invFun r := ⟨rearrangePrefix hk q p r.1, prefixFlatten_rearrangePrefix r.2⟩
  left_inv r := Subtype.ext (rearrangePrefix_symm hk p q r.1)
  right_inv r := Subtype.ext (rearrangePrefix_symm hk q p r.1)

/-- Forward evaluation of `rearrangePrefixEquiv`. -/
@[simp]
theorem rearrangePrefixEquiv_apply {k n : ℕ} (hk : k ≤ n) (p q : Perm (Fin k))
    (r : {r : Perm (Fin n) // prefixFlatten hk r = p}) :
    (rearrangePrefixEquiv hk p q r : Perm (Fin n)) = rearrangePrefix hk p q r.1 :=
  rfl

/-- Inverse evaluation of `rearrangePrefixEquiv`. -/
@[simp]
theorem rearrangePrefixEquiv_symm_apply {k n : ℕ} (hk : k ≤ n) (p q : Perm (Fin k))
    (r : {r : Perm (Fin n) // prefixFlatten hk r = q}) :
    ((rearrangePrefixEquiv hk p q).symm r : Perm (Fin n)) = rearrangePrefix hk q p r.1 :=
  rfl

/-- Under `prefixFlatten hk r = p`, the maximum value `Fin.last n` occurs at prefix position
`Fin.castLE hk i` of `rearrangePrefix hk p q r` iff `q i = Fin.last m` and `Fin.last n` lies in the
prefix of `r`. -/
theorem rearrangePrefix_eq_last_iff {m n : ℕ} (hk : m + 1 ≤ n + 1) {p q : Perm (Fin (m + 1))}
    {r : Perm (Fin (n + 1))} (hr : prefixFlatten hk r = p) (i : Fin (m + 1)) :
    rearrangePrefix hk p q r (Fin.castLE hk i) = Fin.last n ↔
      q i = Fin.last m ∧ ∃ j : Fin (m + 1), r (Fin.castLE hk j) = Fin.last n := by
  have hre := prefixFlatten_rearrangePrefix (q := q) hr
  constructor
  · intro hi
    refine ⟨?_, (p⁻¹ * q) i, ?_⟩
    · have hmax : ∀ a : Fin (m + 1), a ≠ i →
          rearrangePrefix hk p q r (Fin.castLE hk a) <
            rearrangePrefix hk p q r (Fin.castLE hk i) := by
        intro a hai
        rw [hi]
        refine lt_of_le_of_ne (Fin.le_last _) fun heq ↦ hai ?_
        exact Fin.castLE_injective hk ((rearrangePrefix hk p q r).injective (heq.trans hi.symm))
      have hq : ∀ b : Fin (m + 1), b ≠ q i → b < q i := by
        intro b hbi
        have hne : q.symm b ≠ i := fun h ↦ hbi (by rw [← h, apply_symm_apply])
        have hlt := hmax (q.symm b) hne
        have hiso := ((isOrderIsomorphic_def _ _).mp
          ((prefixFlatten_eq_iff hk _ q).mp hre)) (q.symm b) i
        simpa using hiso.mpr hlt
      exact le_antisymm (Fin.le_last _) (by_contra fun hlt ↦ by
        have hne : Fin.last m ≠ q i := (lt_of_not_ge hlt).ne'
        exact not_lt_of_ge (Fin.le_last (q i)) (hq (Fin.last m) hne))
    · rwa [rearrangePrefix_apply_castLE] at hi
  · rintro ⟨hqi, j, hj⟩
    have hpj : p j = Fin.last m := by
      have hmax : ∀ a : Fin (m + 1), a ≠ j →
          r (Fin.castLE hk a) < r (Fin.castLE hk j) := by
        intro a haj
        rw [hj]
        refine lt_of_le_of_ne (Fin.le_last _) fun heq ↦ haj ?_
        exact Fin.castLE_injective hk (r.injective (heq.trans hj.symm))
      have hp : ∀ b : Fin (m + 1), b ≠ p j → b < p j := by
        intro b hbj
        have hne : p.symm b ≠ j := fun h ↦ hbj (by rw [← h, apply_symm_apply])
        have hlt := hmax (p.symm b) hne
        have hiso := ((isOrderIsomorphic_def _ _).mp
          ((prefixFlatten_eq_iff hk r p).mp hr)) (p.symm b) j
        simpa using hiso.mpr hlt
      exact le_antisymm (Fin.le_last _) (by_contra fun hlt ↦ by
        have hne : Fin.last m ≠ p j := (lt_of_not_ge hlt).ne'
        exact not_lt_of_ge (Fin.le_last (p j)) (hp (Fin.last m) hne))
    rw [rearrangePrefix_apply_castLE, mul_apply, hqi, ← hpj, Perm.inv_def, symm_apply_apply, hj]

/-- If `p` and `q` agree at `j : Fin k`, then `rearrangePrefix hk p q r` agrees with `r` at
`Fin.castLE hk j`. -/
theorem rearrangePrefix_apply_castLE_of_eq {k n : ℕ} (hk : k ≤ n) {p q : Perm (Fin k)}
    {r : Perm (Fin n)} {j : Fin k} (hj : p j = q j) :
    rearrangePrefix hk p q r (Fin.castLE hk j) = r (Fin.castLE hk j) := by
  rw [rearrangePrefix_apply_castLE, mul_apply, ← hj, Perm.inv_def, symm_apply_apply]

/-- When both `p` and `q` fix `Fin.last m`, `rearrangePrefix hk p q r` preserves whether the
final prefix entry `⟨m, hk⟩` equals `Fin.last n`. -/
theorem rearrangePrefix_apply_last_eq_last_iff {m n : ℕ} (hk : m + 1 ≤ n + 1)
    {p q : Perm (Fin (m + 1))} {r : Perm (Fin (n + 1))}
    (hp : p (Fin.last m) = Fin.last m) (hq : q (Fin.last m) = Fin.last m) :
    rearrangePrefix hk p q r ⟨m, hk⟩ = Fin.last n ↔ r ⟨m, hk⟩ = Fin.last n := by
  have hcast : (⟨m, hk⟩ : Fin (n + 1)) = Fin.castLE hk (Fin.last m) := rfl
  rw [hcast, rearrangePrefix_apply_castLE_of_eq hk (hp.trans hq.symm)]

end PrefixRearrangement

section Witnesses

-- Concrete positive witness for `bottomToTopMaxima` on `Equiv.Perm (Fin 3)`:
-- `1 ∈ bottomToTopMaxima (finRotate 3)⁻¹`.
example : ∃ (π : Perm (Fin 3)) (v : Fin 3), v ∈ bottomToTopMaxima π :=
  ⟨(finRotate 3)⁻¹, 1, by rw [mem_bottomToTopMaxima]; decide⟩

-- Concrete negative witness for `bottomToTopMaxima` on `Equiv.Perm (Fin 3)`:
-- `2 ∉ bottomToTopMaxima (finRotate 3)⁻¹`.
example : ∃ (π : Perm (Fin 3)) (v : Fin 3), v ∉ bottomToTopMaxima π :=
  ⟨(finRotate 3)⁻¹, 2, by rw [mem_bottomToTopMaxima]; decide⟩

-- Concrete witness for `prefixFlatten` and `rearrangePrefix` on `Perm (Fin 4)` and
-- `Perm (Fin 6)`: rearranging prefix `[0, 1, 3, 5]` (flattened to `p = 1234 = ![0, 1, 2, 3]`) of
-- `r = 124635 = ![0, 1, 3, 5, 2, 4]` into pattern `q = 2413 = ![1, 3, 0, 2]` produces
-- `261435 = ![1, 5, 0, 3, 2, 4]`, which flattens on its 4-prefix to `q`.
example :
    ∃ (p q : Perm (Fin 4)) (r : Perm (Fin 6)),
      ⇑p = ![0, 1, 2, 3] ∧ ⇑q = ![1, 3, 0, 2] ∧ ⇑r = ![0, 1, 3, 5, 2, 4] ∧
        prefixFlatten (by decide : 4 ≤ 6) r = p ∧
        ⇑(rearrangePrefix (by decide : 4 ≤ 6) p q r) = ![1, 5, 0, 3, 2, 4] ∧
        prefixFlatten (by decide : 4 ≤ 6) (rearrangePrefix (by decide : 4 ≤ 6) p q r) = q := by
  let p : Perm (Fin 4) := 1
  let q : Perm (Fin 4) :=
    { toFun := ![1, 3, 0, 2]
      invFun := ![2, 0, 3, 1]
      left_inv := by decide
      right_inv := by decide }
  let r : Perm (Fin 6) :=
    { toFun := ![0, 1, 3, 5, 2, 4]
      invFun := ![0, 1, 4, 2, 5, 3]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨p, q, r, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> rfl
  · rw [prefixFlatten_eq_iff, isOrderIsomorphic_def]; decide
  · ext i; revert i; decide
  · rw [prefixFlatten_eq_iff, isOrderIsomorphic_def]; decide

end Witnesses

end PaperLib.Equiv.Perm
