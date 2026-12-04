module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Root-of-Unity Difference Multisets and Complex Multiplicity One

For an integer $k \ge 1$ and an integral domain $F$, the subgroup $\mu_k(F)$ of $k$-th roots of
unity in $F^\times$ is finite. This module defines the canonical `Finset` of $k$-th roots of unity
in $F^\times$, the homogeneous four-term root-of-unity difference multiset $T_k(F)$ of values
$\zeta_1 + \zeta_2 - \zeta_3 - \zeta_4 \in F$ over $(\zeta_1, \zeta_2, \zeta_3, \zeta_4) \in
\mu_k(F)^4$, its nonzero sub-multiset $T_k^\times(F)$, and the normalized $k$-th power difference
multiset $S_k(F)$ of nonzero elements $(1 + \zeta_2 - \zeta_3 - \zeta_4)^k \in F$ over
$(\zeta_2, \zeta_3, \zeta_4) \in \mu_k(F)^3$.

We prove boundary collapse $T_1^\times(F) = 0$ and $S_1(F) = 0$ at $k = 1$, odd-$k$ negation
invariance $-1 \cdot S_k(F) = S_k(F)$ over arbitrary integral domains, $k$-th power fiber
multiplicity preservation over arbitrary fields, the $k$-to-$1$ multiset cover
$(T_k^\times(F)).\mathrm{map}(x \mapsto x^k) = k \cdot S_k(F)$ over algebraically closed fields in
which $k \ne 0$, the existence of an element of multiplicity $1$ in $S_k(\mathbb{C})$ for every
$k \ge 2$, and concrete rational witnesses at $k = 2$ showing $16 \in S_2(\mathbb{Q})$ with
multiplicity $1$ while $-16 \notin S_2(\mathbb{Q})$.

## Main declarations

- `rootsOfUnity.finset`: canonical `Finset` of $k$-th roots of unity in $F^\times$ ($k \ge 1$).
- `rootsOfUnity.homogeneousMultiset`: homogeneous four-term root-of-unity multiset $T_k(F)$ in $F$.
- `rootsOfUnity.nonzeroHomogeneousMultiset`: sub-multiset $T_k^\times(F)$ of nonzero elements of
  $T_k(F)$.
- `rootsOfUnity.powDiffMultiset`: normalized $k$-th power difference multiset $S_k(F)$ in $F$.
- `rootsOfUnity.nonzeroHomogeneousMultiset_one`, `rootsOfUnity.powDiffMultiset_one`: boundary
  collapse $T_1^\times(F) = 0$ and $S_1(F) = 0$ over any integral domain $F$.
- `rootsOfUnity.neg_one_mul_powDiffMultiset_of_odd`: negation invariance
  $(S_k(F)).\mathrm{map}(-1 \cdot -) = S_k(F)$ over any integral domain $F$ when $k$ is odd.
- `rootsOfUnity.count_homogeneousMultiset_eq_count_pow`: equality of the multiplicity of nonzero
  $\alpha \in F^\times$ in $T_k(F)$ and the multiplicity of $\alpha^k$ in $S_k(F)$ over any field.
- `rootsOfUnity.map_pow_nonzeroHomogeneousMultiset`: multiset identity
  $(T_k^\times(F)).\mathrm{map}(x \mapsto x^k) = k \bullet S_k(F)$ over an algebraically closed
  field $F$ with $(k : F) \ne 0$.
- `rootsOfUnity.exists_count_eq_one_powDiffMultiset_complex`: existence of an element of
  multiplicity $1$ in $S_k(\mathbb{C})$ for every $k \ge 2$.
- `rootsOfUnity.sixteen_mem_powDiffMultiset_two_rat`,
  `rootsOfUnity.count_sixteen_powDiffMultiset_two_rat`,
  `rootsOfUnity.neg_sixteen_notMem_powDiffMultiset_two_rat`: concrete rational witnesses at $k = 2$
  exhibiting multiplicity $1$ at $16 \in S_2(\mathbb{Q})$ and failure of negation invariance at
  even $k = 2$.
-/

@[expose] public section

section MultisetHelpers

private lemma count_filter_ne_zero {β : Type*} [Zero β] {M : Multiset β} [DecidableEq β] {z : β}
    (hz : z ≠ 0) :
    Multiset.count z (@Multiset.filter β (· ≠ 0) (fun a ↦ Classical.propDecidable (a ≠ 0)) M) =
      Multiset.count z M := by
  let : DecidablePred (fun a : β ↦ a ≠ 0) := fun a ↦ Classical.propDecidable (a ≠ 0)
  exact Multiset.count_filter_of_pos hz

private lemma count_map_val_eq_card_filter {α β : Type*} (S : Finset α) (f : α → β)
    [DecidableEq β] (z : β) :
    Multiset.count z (S.val.map f) = (S.filter fun t ↦ f t = z).card := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ ↦ eq_comm

end MultisetHelpers

section MultisetDefinitions

namespace rootsOfUnity

/-- Canonical finite set of $k$-th roots of unity in $F^\times$ for an integral domain $F$ and
$k \ge 1$. -/
noncomputable def finset (k : ℕ) [NeZero k] (F : Type*) [CommRing F] [IsDomain F] :
    Finset (rootsOfUnity k F) :=
  @Finset.univ (rootsOfUnity k F) (Fintype.ofFinite (rootsOfUnity k F))

/-- Definitional unfolding of `rootsOfUnity.finset` as `Finset.univ` with respect to
`Fintype.ofFinite`. -/
lemma finset_def (k : ℕ) [NeZero k] (F : Type*) [CommRing F] [IsDomain F] :
    finset k F = @Finset.univ (rootsOfUnity k F) (Fintype.ofFinite (rootsOfUnity k F)) := (rfl)

/-- Homogeneous four-term root-of-unity multiset $T_k(F)$ consisting of all values
$\zeta_1 + \zeta_2 - \zeta_3 - \zeta_4 \in F$ as $(\zeta_1, \zeta_2, \zeta_3, \zeta_4)$ ranges
over $\mu_k(F)^4$. -/
noncomputable def homogeneousMultiset (k : ℕ) [NeZero k] (F : Type*) [CommRing F] [IsDomain F] :
    Multiset F :=
  (((finset k F ×ˢ finset k F) ×ˢ (finset k F ×ˢ finset k F)).val).map fun q ↦
    q.1.1.val.val + q.1.2.val.val - q.2.1.val.val - q.2.2.val.val

/-- Definitional unfolding of `rootsOfUnity.homogeneousMultiset` as a multiset map over the
fourfold product of `rootsOfUnity.finset k F`. -/
lemma homogeneousMultiset_def (k : ℕ) [NeZero k] (F : Type*) [CommRing F] [IsDomain F] :
    homogeneousMultiset k F =
      ((((finset k F ×ˢ finset k F) ×ˢ (finset k F ×ˢ finset k F)).val).map fun q ↦
        q.1.1.val.val + q.1.2.val.val - q.2.1.val.val - q.2.2.val.val) := (rfl)

/-- Sub-multiset $T_k^\times(F)$ of nonzero elements of `rootsOfUnity.homogeneousMultiset k F`. -/
noncomputable def nonzeroHomogeneousMultiset (k : ℕ) [NeZero k] (F : Type*) [CommRing F]
    [IsDomain F] : Multiset F :=
  @Multiset.filter F (· ≠ 0) (fun a ↦ Classical.propDecidable (a ≠ 0)) (homogeneousMultiset k F)

/-- Definitional unfolding of `rootsOfUnity.nonzeroHomogeneousMultiset` as the nonzero filter of
`rootsOfUnity.homogeneousMultiset k F`. -/
lemma nonzeroHomogeneousMultiset_def (k : ℕ) [NeZero k] (F : Type*) [CommRing F] [IsDomain F] :
    nonzeroHomogeneousMultiset k F =
      @Multiset.filter F (· ≠ 0) (fun a ↦ Classical.propDecidable (a ≠ 0))
        (homogeneousMultiset k F) := (rfl)

/-- Normalized $k$-th power difference multiset $S_k(F)$ of nonzero elements of $F$ of the form
$(1 + \zeta_2 - \zeta_3 - \zeta_4)^k$ with $\zeta_2, \zeta_3, \zeta_4 \in \mu_k(F)$. -/
noncomputable def powDiffMultiset (k : ℕ) [NeZero k] (F : Type*) [CommRing F] [IsDomain F] :
    Multiset F :=
  @Multiset.filter F (· ≠ 0) (fun a ↦ Classical.propDecidable (a ≠ 0))
    ((((finset k F ×ˢ (finset k F ×ˢ finset k F)).val).map
      fun t ↦ (1 + t.1.val.val - t.2.1.val.val - t.2.2.val.val) ^ k))

/-- Definitional unfolding of `rootsOfUnity.powDiffMultiset` as the nonzero filter of $k$-th
powers $(1 + \zeta_2 - \zeta_3 - \zeta_4)^k$ over the threefold product of
`rootsOfUnity.finset k F`. -/
lemma powDiffMultiset_def (k : ℕ) [NeZero k] (F : Type*) [CommRing F] [IsDomain F] :
    powDiffMultiset k F =
      @Multiset.filter F (· ≠ 0) (fun a ↦ Classical.propDecidable (a ≠ 0))
        ((((finset k F ×ˢ (finset k F ×ˢ finset k F)).val).map
          fun t ↦ (1 + t.1.val.val - t.2.1.val.val - t.2.2.val.val) ^ k)) := (rfl)

end rootsOfUnity

end MultisetDefinitions

section BasicCharacterizations

variable {F : Type*} [CommRing F] [IsDomain F]

namespace rootsOfUnity

/-- Every $k$-th root of unity in an integral domain $F$ belongs to `rootsOfUnity.finset k F`. -/
@[simp]
lemma mem_finset (k : ℕ) [NeZero k] (ζ : rootsOfUnity k F) : ζ ∈ finset k F := by
  rw [finset_def]
  exact @Finset.mem_univ _ (Fintype.ofFinite _) ζ

/-- The cardinality of `rootsOfUnity.finset k F` equals `Nat.card (rootsOfUnity k F)`. -/
@[simp, grind =]
lemma card_finset (k : ℕ) [NeZero k] : (finset k F).card = Nat.card (rootsOfUnity k F) := by
  let : Fintype (rootsOfUnity k F) := Fintype.ofFinite (rootsOfUnity k F)
  rw [Nat.card_eq_fintype_card]
  rfl

/-- An element $x \in F$ belongs to `rootsOfUnity.homogeneousMultiset k F` if and only if
$x = \zeta_1 + \zeta_2 - \zeta_3 - \zeta_4$ for some $\zeta_1, \zeta_2, \zeta_3, \zeta_4 \in
\mu_k(F)$. -/
@[simp, grind =]
lemma mem_homogeneousMultiset_iff {k : ℕ} [NeZero k] {x : F} :
    x ∈ homogeneousMultiset k F ↔
      ∃ ζ₁ ζ₂ ζ₃ ζ₄ : rootsOfUnity k F,
        ζ₁.val.val + ζ₂.val.val - ζ₃.val.val - ζ₄.val.val = x := by
  simp only [homogeneousMultiset_def, Multiset.mem_map, Finset.mem_val,
    Finset.mem_product, mem_finset, true_and, Prod.exists]

/-- The cardinality of `rootsOfUnity.homogeneousMultiset k F` is
`Nat.card (rootsOfUnity k F) ^ 4`. -/
@[simp, grind =]
lemma card_homogeneousMultiset (k : ℕ) [NeZero k] :
    (homogeneousMultiset k F).card = Nat.card (rootsOfUnity k F) ^ 4 := by
  simp only [homogeneousMultiset_def, Multiset.card_map, ← Finset.card_def,
    Finset.card_product, card_finset]
  ring

/-- An element $x \in F$ belongs to `rootsOfUnity.nonzeroHomogeneousMultiset k F` if and only if
$x \in T_k(F)$ and $x \ne 0$. -/
@[simp, grind =]
lemma mem_nonzeroHomogeneousMultiset_iff {k : ℕ} [NeZero k] {x : F} :
    x ∈ nonzeroHomogeneousMultiset k F ↔ x ∈ homogeneousMultiset k F ∧ x ≠ 0 := by
  rw [nonzeroHomogeneousMultiset_def]
  exact @Multiset.mem_filter F (· ≠ 0) (fun a ↦ Classical.propDecidable (a ≠ 0)) x _

/-- Zero does not belong to `rootsOfUnity.nonzeroHomogeneousMultiset k F`. -/
lemma zero_notMem_nonzeroHomogeneousMultiset (k : ℕ) [NeZero k] :
    (0 : F) ∉ nonzeroHomogeneousMultiset k F := by simp

/-- Every nonzero element $x \in F$ has the same multiplicity in
`rootsOfUnity.nonzeroHomogeneousMultiset k F` and in `rootsOfUnity.homogeneousMultiset k F`. -/
lemma count_nonzeroHomogeneousMultiset_of_ne_zero {k : ℕ} [NeZero k] [DecidableEq F] {x : F}
    (hx : x ≠ 0) :
    Multiset.count x (nonzeroHomogeneousMultiset k F) =
      Multiset.count x (homogeneousMultiset k F) := by
  rw [nonzeroHomogeneousMultiset_def, count_filter_ne_zero hx]

/-- An element $y \in F$ belongs to `rootsOfUnity.powDiffMultiset k F` if and only if $y \ne 0$
and $y = (1 + \eta_2 - \eta_3 - \eta_4)^k$ for some $\eta_2, \eta_3, \eta_4 \in \mu_k(F)$. -/
@[simp, grind =]
lemma mem_powDiffMultiset_iff {k : ℕ} [NeZero k] {y : F} :
    y ∈ powDiffMultiset k F ↔
      y ≠ 0 ∧ ∃ η₂ η₃ η₄ : rootsOfUnity k F,
        (1 + η₂.val.val - η₃.val.val - η₄.val.val) ^ k = y := by
  rw [powDiffMultiset_def,
    @Multiset.mem_filter F (· ≠ 0) (fun a ↦ Classical.propDecidable (a ≠ 0)), and_comm]
  exact and_congr_right fun _ ↦ by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_product, mem_finset,
      true_and, Prod.exists]

/-- Zero does not belong to `rootsOfUnity.powDiffMultiset k F`. -/
lemma zero_notMem_powDiffMultiset (k : ℕ) [NeZero k] :
    (0 : F) ∉ powDiffMultiset k F := by simp

variable (F) in
/-- At $k = 1$, every element of $\mu_1(F)$ equals $1$, so every four-term combination
$1 + 1 - 1 - 1$ vanishes and `rootsOfUnity.nonzeroHomogeneousMultiset 1 F` is empty. -/
@[simp, grind =]
theorem nonzeroHomogeneousMultiset_one : nonzeroHomogeneousMultiset 1 F = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  rcases mem_nonzeroHomogeneousMultiset_iff.mp hx with ⟨hmem, hx0⟩
  rcases mem_homogeneousMultiset_iff.mp hmem with ⟨ζ₁, ζ₂, ζ₃, ζ₄, rfl⟩
  rw [Subsingleton.elim ζ₁ 1, Subsingleton.elim ζ₂ 1, Subsingleton.elim ζ₃ 1,
    Subsingleton.elim ζ₄ 1] at hx0
  exact hx0 (by simp)

variable (F) in
/-- At $k = 1$, every element of $\mu_1(F)$ equals $1$, so $(1 + 1 - 1 - 1)^1 = 0$ and
`rootsOfUnity.powDiffMultiset 1 F` is empty. -/
@[simp, grind =]
theorem powDiffMultiset_one : powDiffMultiset 1 F = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro y hy
  rcases mem_powDiffMultiset_iff.mp hy with ⟨hy0, η₂, η₃, η₄, rfl⟩
  rw [Subsingleton.elim η₂ 1, Subsingleton.elim η₃ 1, Subsingleton.elim η₄ 1] at hy0
  exact hy0 (by simp)

/-- Over any integral domain $F$, when $k \ge 1$ is odd, multiplying every element of
`rootsOfUnity.powDiffMultiset k F` by $-1$ leaves the multiset invariant. -/
theorem neg_one_mul_powDiffMultiset_of_odd {k : ℕ} [NeZero k] (hk : Odd k) :
    (powDiffMultiset k F).map ((-1 : F) * ·) = powDiffMultiset k F := by
  classical
  ext y
  by_cases hy0 : y = 0
  · subst hy0
    have hnot : (0 : F) ∉ (powDiffMultiset k F).map ((-1 : F) * ·) := by
      rw [Multiset.mem_map]
      rintro ⟨x, hx, hx0⟩
      exact zero_notMem_powDiffMultiset k ((by simpa using hx0 : x = 0) ▸ hx)
    rw [Multiset.count_eq_zero.mpr hnot,
      Multiset.count_eq_zero.mpr (zero_notMem_powDiffMultiset k)]
  · have hinj : Function.Injective ((-1 : F) * ·) := fun a b hab ↦ by
      simpa using congr_arg ((-1 : F) * ·) hab
    obtain ⟨y₀, rfl⟩ : ∃ y₀, (-1 : F) * y₀ = y := ⟨-y, by ring⟩
    have hy₀0 : y₀ ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
    rw [Multiset.count_map_eq_count' _ _ hinj]
    let S := finset k F ×ˢ (finset k F ×ˢ finset k F)
    let f : rootsOfUnity k F × rootsOfUnity k F × rootsOfUnity k F → F :=
      fun t ↦ (1 + t.1.val.val - t.2.1.val.val - t.2.2.val.val) ^ k
    rw [powDiffMultiset_def, count_filter_ne_zero hy₀0, count_filter_ne_zero hy0,
      count_map_val_eq_card_filter S f y₀, count_map_val_eq_card_filter S f ((-1 : F) * y₀)]
    have hf_inv : ∀ t : rootsOfUnity k F × rootsOfUnity k F × rootsOfUnity k F,
        f (t.2.2 * t.2.1⁻¹, t.2.1⁻¹, t.1 * t.2.1⁻¹) = (-1 : F) * f t := fun t ↦ by
      have h1 : t.2.1.val.val * (t.2.1⁻¹).val.val = 1 := Units.mul_inv t.2.1.val
      have hval : 1 + (t.2.2 * t.2.1⁻¹).val.val - (t.2.1⁻¹).val.val -
          (t.1 * t.2.1⁻¹).val.val =
          -((t.2.1⁻¹).val.val * (1 + t.1.val.val - t.2.1.val.val - t.2.2.val.val)) := by
        simp only [Subgroup.coe_mul, Units.val_mul]
        linear_combination -h1
      have hp : (t.2.1⁻¹).val.val ^ k = 1 := (mem_rootsOfUnity' k (t.2.1⁻¹).val).mp (t.2.1⁻¹).2
      dsimp only [f]
      rw [hval, Odd.neg_pow hk, mul_pow, hp, one_mul, neg_one_mul]
    let invMap : rootsOfUnity k F × rootsOfUnity k F × rootsOfUnity k F →
        rootsOfUnity k F × rootsOfUnity k F × rootsOfUnity k F :=
      fun t ↦ (t.2.2 * t.2.1⁻¹, t.2.1⁻¹, t.1 * t.2.1⁻¹)
    have hinv_invol : ∀ t, invMap (invMap t) = t := fun t ↦ by
      dsimp only [invMap]
      ext <;> simp [mul_assoc]
    refine Finset.card_bij (fun t _ ↦ invMap t)
      (fun t ht ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_) (fun t ht ↦ ?_)
    · rw [Finset.mem_filter] at ht ⊢
      exact ⟨by simp [S], by rw [hf_inv, ht.2]⟩
    · rw [← hinv_invol t₁, ← hinv_invol t₂, heq]
    · refine ⟨invMap t, ?_, hinv_invol t⟩
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨by simp [S], by rw [hf_inv, ht.2]; ring⟩

end rootsOfUnity

end BasicCharacterizations

section FiberMultiplicity

variable {F : Type*} [Field F]

namespace rootsOfUnity

/-- Over any field $F$ and $k \ge 1$, the multiplicity of any nonzero $\alpha \in F^\times$ in
`rootsOfUnity.homogeneousMultiset k F` equals the multiplicity of $\alpha^k$ in
`rootsOfUnity.powDiffMultiset k F`. -/
theorem count_homogeneousMultiset_eq_count_pow {k : ℕ} [NeZero k] [DecidableEq F] {α : F}
    (hα : α ≠ 0) :
    Multiset.count α (homogeneousMultiset k F) =
      Multiset.count (α ^ k) (powDiffMultiset k F) := by
  have hαk : α ^ k ≠ 0 := pow_ne_zero k hα
  let Q := (finset k F ×ˢ finset k F) ×ˢ (finset k F ×ˢ finset k F)
  let gQ : (rootsOfUnity k F × rootsOfUnity k F) × (rootsOfUnity k F × rootsOfUnity k F) → F :=
    fun q ↦ q.1.1.val.val + q.1.2.val.val - q.2.1.val.val - q.2.2.val.val
  let S := finset k F ×ˢ (finset k F ×ˢ finset k F)
  let gS : rootsOfUnity k F × rootsOfUnity k F × rootsOfUnity k F → F :=
    fun t ↦ (1 + t.1.val.val - t.2.1.val.val - t.2.2.val.val) ^ k
  rw [homogeneousMultiset_def, count_map_val_eq_card_filter Q gQ α,
    powDiffMultiset_def, count_filter_ne_zero hαk, count_map_val_eq_card_filter S gS (α ^ k)]
  refine Finset.card_bij
    (fun q _ ↦ (q.1.2 * q.1.1⁻¹, q.2.1 * q.1.1⁻¹, q.2.2 * q.1.1⁻¹))
    (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · rw [Finset.mem_filter] at hq ⊢
    refine ⟨by simp [S], ?_⟩
    have h1 : q.1.1.val.val * (q.1.1⁻¹).val.val = 1 := Units.mul_inv q.1.1.val
    have hfactor : 1 + (q.1.2 * q.1.1⁻¹).val.val - (q.2.1 * q.1.1⁻¹).val.val -
        (q.2.2 * q.1.1⁻¹).val.val = gQ q * (q.1.1⁻¹).val.val := by
      dsimp only [gQ]
      simp only [Subgroup.coe_mul, Units.val_mul]
      linear_combination -h1
    have hp : (q.1.1⁻¹).val.val ^ k = 1 := (mem_rootsOfUnity' k (q.1.1⁻¹).val).mp (q.1.1⁻¹).2
    dsimp only [gS]
    rw [hfactor, hq.2, mul_pow, hp, mul_one]
  · rw [Finset.mem_filter] at hq₁ hq₂
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨h2, h3, h4⟩
    have hq_mul : ∀ q : (rootsOfUnity k F × rootsOfUnity k F) ×
        (rootsOfUnity k F × rootsOfUnity k F),
        q.1.1.val.val * (1 + (q.1.2 * q.1.1⁻¹).val.val - (q.2.1 * q.1.1⁻¹).val.val -
          (q.2.2 * q.1.1⁻¹).val.val) = gQ q := fun q ↦ by
      have hu : q.1.1.val.val * (q.1.1⁻¹).val.val = 1 := Units.mul_inv q.1.1.val
      dsimp only [gQ]
      simp only [Subgroup.coe_mul, Units.val_mul]
      linear_combination (1 + q.1.2.val.val - q.2.1.val.val - q.2.2.val.val - 1) * hu
    have hq1_eq := hq_mul q₁
    have hq2_eq := hq_mul q₂
    rw [h2, h3, h4, hq₁.2] at hq1_eq
    rw [hq₂.2] at hq2_eq
    set β := 1 + (q₂.1.2 * q₂.1.1⁻¹).val.val - (q₂.2.1 * q₂.1.1⁻¹).val.val -
      (q₂.2.2 * q₂.1.1⁻¹).val.val
    have hβ0 : β ≠ 0 := fun hb0 ↦ hα (by rw [← hq2_eq, hb0, mul_zero])
    have h11 : q₁.1.1 = q₂.1.1 :=
      rootsOfUnity.coe_injective (mul_right_cancel₀ hβ0 (hq1_eq.trans hq2_eq.symm))
    exact Prod.ext
      (Prod.ext h11 (by simpa [h11] using congr_arg (· * q₂.1.1) h2))
      (Prod.ext (by simpa [h11] using congr_arg (· * q₂.1.1) h3)
        (by simpa [h11] using congr_arg (· * q₂.1.1) h4))
  · rw [Finset.mem_filter] at ht
    set β : F := 1 + t.1.val.val - t.2.1.val.val - t.2.2.val.val
    have hβk : β ^ k = α ^ k := ht.2
    have hβ0 : β ≠ 0 := fun hb0 ↦ hαk (by rw [← hβk, hb0, zero_pow (NeZero.ne k)])
    have hζ_pow : (α * β⁻¹) ^ k = 1 := by
      rw [mul_pow, inv_pow, hβk, mul_inv_cancel₀ hαk]
    let ζ₁ : rootsOfUnity k F := rootsOfUnity.mkOfPowEq (α * β⁻¹) hζ_pow
    have hζ₁_val : ζ₁.val.val = α * β⁻¹ := rootsOfUnity.coe_mkOfPowEq hζ_pow
    refine ⟨((ζ₁, ζ₁ * t.1), (ζ₁ * t.2.1, ζ₁ * t.2.2)), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨by simp [Q], ?_⟩
      dsimp only [gQ]
      simp only [Subgroup.coe_mul, Units.val_mul]
      have hmul : α * β⁻¹ * β = α := inv_mul_cancel_right₀ hβ0 α
      rw [hζ₁_val]
      dsimp only [β] at hmul
      linear_combination hmul
    · ext <;> simp [mul_comm ζ₁, mul_assoc]

/-- Over an algebraically closed field $F$ with $k \ne 0$ in $F$, raising every element of
`rootsOfUnity.nonzeroHomogeneousMultiset k F` to the $k$-th power yields $k$ copies of
`rootsOfUnity.powDiffMultiset k F`. -/
theorem map_pow_nonzeroHomogeneousMultiset {k : ℕ} [NeZero k] [IsAlgClosed F] [NeZero (k : F)] :
    (nonzeroHomogeneousMultiset k F).map (· ^ k) = k • powDiffMultiset k F := by
  classical
  ext γ
  rw [Multiset.count_nsmul]
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hnot : (0 : F) ∉ (nonzeroHomogeneousMultiset k F).map (· ^ k) := by
      rw [Multiset.mem_map]
      rintro ⟨x, hx, hx0⟩
      exact (mem_nonzeroHomogeneousMultiset_iff.mp hx).2 (pow_eq_zero_iff'.mp hx0).1
    rw [Multiset.count_eq_zero.mpr hnot,
      Multiset.count_eq_zero.mpr (zero_notMem_powDiffMultiset k), mul_zero]
  · obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_pow_nat_eq γ (NeZero.pos k)
    have hα₀0 : α₀ ≠ 0 := fun h0 ↦ hγ0 (by rw [← hα₀, h0, zero_pow (NeZero.ne k)])
    let Rset : Finset F := (finset k F).image fun ζ : rootsOfUnity k F ↦ ζ.val.val * α₀
    have hRcard : Rset.card = k := by
      rw [Finset.card_image_of_injective _ fun ζ₁ ζ₂ h ↦
        rootsOfUnity.coe_injective (mul_right_cancel₀ hα₀0 h), card_finset]
      exact (HasEnoughRootsOfUnity.exists_isPrimitiveRoot F k).choose_spec.card_rootsOfUnity
    have hRmem : ∀ x : F, x ^ k = γ ↔ x ∈ Rset := fun x ↦ by
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rw [Finset.mem_image]
        have hpow1 : (x * α₀⁻¹) ^ k = 1 := by
          rw [mul_pow, inv_pow, hx, hα₀, mul_inv_cancel₀ hγ0]
        refine ⟨rootsOfUnity.mkOfPowEq (x * α₀⁻¹) hpow1, mem_finset k _, ?_⟩
        exact (congr_arg (· * α₀) (rootsOfUnity.coe_mkOfPowEq hpow1)).trans
          (inv_mul_cancel_right₀ hα₀0 x)
      · rcases Finset.mem_image.mp hx with ⟨ζ, _, rfl⟩
        rw [mul_pow, (mem_rootsOfUnity' k ζ.val).mp ζ.2, one_mul, hα₀]
    let Tnz := nonzeroHomogeneousMultiset k F
    have hcount_Tnz : ∀ x ∈ Rset,
        Multiset.count x Tnz = Multiset.count γ (powDiffMultiset k F) := by
      intro x hx
      have hx_pow : x ^ k = γ := (hRmem x).mpr hx
      have hx0 : x ≠ 0 := fun h0 ↦ hγ0 (by rw [← hx_pow, h0, zero_pow (NeZero.ne k)])
      dsimp only [Tnz]
      rw [count_nonzeroHomogeneousMultiset_of_ne_zero hx0,
        count_homogeneousMultiset_eq_count_pow hx0, hx_pow]
    have hmap_sum : Multiset.count γ (Tnz.map (· ^ k)) = ∑ x ∈ Rset, Multiset.count x Tnz := by
      have : ∀ M : Multiset F,
          Multiset.count γ (M.map (· ^ k)) = ∑ x ∈ Rset, Multiset.count x M := fun M ↦ by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.count_cons, ih]
          by_cases ha : a ^ k = γ
          · have haR : a ∈ Rset := (hRmem a).mp ha
            rw [ite_eq_left_iff.mpr fun h ↦ (h ha.symm).elim]
            have h1 := (Finset.sum_erase_add Rset (fun x ↦ Multiset.count x s) haR).symm
            have h2 := (Finset.sum_erase_add Rset (fun x ↦ Multiset.count x (a ::ₘ s)) haR).symm
            rw [h1, h2]
            have hsum_er : ∑ x ∈ Rset.erase a, Multiset.count x (a ::ₘ s) =
                ∑ x ∈ Rset.erase a, Multiset.count x s :=
              Finset.sum_congr rfl fun x hx ↦
                Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx) _
            rw [hsum_er, Multiset.count_cons_self, add_assoc]
          · rw [ite_eq_right_iff.mpr fun h ↦ (ha h.symm).elim, add_zero]
            refine (Finset.sum_congr rfl fun x hx ↦
              Multiset.count_cons_of_ne (fun hxa ↦ ha ?_) _).symm
            rw [← hxa]
            exact (hRmem x).mpr hx
      exact this Tnz
    rw [hmap_sum, Finset.sum_congr rfl hcount_Tnz, Finset.sum_const, hRcard, smul_eq_mul]

end rootsOfUnity

end FiberMultiplicity

section ComplexMultiplicityOne

open Real

namespace rootsOfUnity

private lemma exp_re_mul_inv {θ φ : ℝ} :
    (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I)).re =
      cos (φ - θ) := by
  have h : -((θ : ℂ) * Complex.I) + (φ : ℂ) * Complex.I =
      ((φ - θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [← Complex.exp_add, h, Complex.exp_ofReal_mul_I_re]

private lemma cos_strict_max_rootOfUnity {k j : ℕ} (hj : j < k) (hj0 : j ≠ 0) :
    cos (2 * π * j / k - π / (2 * k)) < cos (π / (2 * k)) := by
  have hpi : 0 < π := pi_pos
  have hk_pos : 0 < k := by omega
  have h2k_pos : (0 : ℝ) < 2 * k := by positivity
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have hjk1 : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have hcast : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    linarith
  set φ : ℝ := 2 * π * j / k - π / (2 * k)
  have hφ_eq : φ = (4 * (j : ℝ) - 1) * π / (2 * k) := by dsimp only [φ]; field_simp; ring
  have h2pi_sub : 2 * π - φ = (4 * ((k : ℝ) - j) + 1) * π / (2 * k) := by
    rw [hφ_eq]; field_simp; ring
  have h_base_nonneg : 0 ≤ π / (2 * k) := by positivity
  by_cases hle : φ ≤ π
  · have hlt : π / (2 * k) < φ := by
      rw [hφ_eq]
      exact (div_lt_div_iff_of_pos_right h2k_pos).mpr (by nlinarith)
    exact cos_lt_cos_of_nonneg_of_le_pi h_base_nonneg hle hlt
  · push Not at hle
    have hle2 : 2 * π - φ ≤ π := by linarith
    have hlt : π / (2 * k) < 2 * π - φ := by
      rw [h2pi_sub]
      exact (div_lt_div_iff_of_pos_right h2k_pos).mpr (by nlinarith)
    have hcos : cos (2 * π - φ) = cos φ := by rw [sub_eq_neg_add, cos_add_two_pi, cos_neg]
    rw [← hcos]
    exact cos_lt_cos_of_nonneg_of_le_pi h_base_nonneg hle2 hlt

private lemma cos_strict_min_rootOfUnity {k : ℕ} (hk : 2 ≤ k) :
    ∃ j_min < k, ∀ j < k, j ≠ j_min →
      cos (2 * π * j_min / k - π / (2 * k)) < cos (2 * π * j / k - π / (2 * k)) := by
  have hpi : 0 < π := pi_pos
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm1 : 1 ≤ m := by omega
    refine ⟨m, by omega, fun j hj hjm ↦ ?_⟩
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm_val : 2 * π * (m : ℝ) / ((2 * m : ℕ) : ℝ) - π / (2 * ((2 * m : ℕ) : ℝ)) =
        π - π / (2 * ((2 * m : ℕ) : ℝ)) := by push_cast; field_simp
    rw [hm_val, cos_pi_sub]
    let j' : ℕ := if j < m then j + m else j - m
    have hj'_lt : j' < 2 * m := by dsimp only [j']; split_ifs <;> omega
    have hj'_ne : j' ≠ 0 := by dsimp only [j']; split_ifs <;> omega
    have hcos_neg : cos (2 * π * (j' : ℝ) / ((2 * m : ℕ) : ℝ) - π / (2 * ((2 * m : ℕ) : ℝ))) =
        -cos (2 * π * (j : ℝ) / ((2 * m : ℕ) : ℝ) - π / (2 * ((2 * m : ℕ) : ℝ))) := by
      dsimp only [j']
      split_ifs with hlt
      · have hcast : ((j + m : ℕ) : ℝ) = (j : ℝ) + m := by norm_cast
        have harg : 2 * π * ((j : ℝ) + m) / ((2 * m : ℕ) : ℝ) - π / (2 * ((2 * m : ℕ) : ℝ)) =
            (2 * π * (j : ℝ) / ((2 * m : ℕ) : ℝ) - π / (2 * ((2 * m : ℕ) : ℝ))) + π := by
          push_cast; field_simp; ring
        rw [hcast, harg, cos_add_pi]
      · have hcast : ((j - m : ℕ) : ℝ) = (j : ℝ) - m := Nat.cast_sub (Nat.le_of_not_lt hlt)
        have harg : 2 * π * ((j : ℝ) - m) / ((2 * m : ℕ) : ℝ) - π / (2 * ((2 * m : ℕ) : ℝ)) =
            (2 * π * (j : ℝ) / ((2 * m : ℕ) : ℝ) - π / (2 * ((2 * m : ℕ) : ℝ))) - π := by
          push_cast; field_simp; ring
        rw [hcast, harg, cos_sub_pi]
    linarith [cos_strict_max_rootOfUnity hj'_lt hj'_ne]
  · have hm1 : 1 ≤ m := by omega
    have hm_cast : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    refine ⟨m + 1, by omega, fun j hj hjm ↦ ?_⟩
    set K : ℝ := ((2 * m + 1 : ℕ) : ℝ)
    have hK_eq : K = 2 * (m : ℝ) + 1 := by dsimp only [K]; push_cast; ring
    have h2K_pos : 0 < 2 * K := by linarith
    have hmin_cos : cos (2 * π * ((m + 1 : ℕ) : ℝ) / K - π / (2 * K)) =
        cos (π - π / (2 * K)) := by
      have harg : 2 * π * ((m + 1 : ℕ) : ℝ) / K - π / (2 * K) =
          2 * π - (π - π / (2 * K)) := by rw [hK_eq]; push_cast; field_simp; ring
      rw [harg, sub_eq_neg_add, cos_add_two_pi, cos_neg]
    rw [hmin_cos]
    set φ : ℝ := 2 * π * (j : ℝ) / K - π / (2 * K)
    by_cases hj_le : j ≤ m
    · have hj_cast : (j : ℝ) ≤ m := by exact_mod_cast hj_le
      have hφ_lt : φ < π - π / (2 * K) := by
        have hexact : (π - π / (2 * K)) - φ = (2 * (2 * (m : ℝ) + 1) - 1 - (4 * (j : ℝ) - 1)) *
            π / (2 * K) := by dsimp only [φ]; rw [hK_eq]; field_simp; ring
        have hpos : 0 < (2 * (2 * (m : ℝ) + 1) - 1 - (4 * (j : ℝ) - 1)) * π / (2 * K) :=
          div_pos (mul_pos (by linarith) hpi) h2K_pos
        linarith
      by_cases hφ0 : 0 ≤ φ
      · exact cos_lt_cos_of_nonneg_of_le_pi hφ0 (by linarith [div_pos hpi h2K_pos]) hφ_lt
      · push Not at hφ0
        have hj0 : j = 0 := by
          by_contra hj_ne
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj_ne
          have hφ_pos : 0 < φ := by
            have : φ = (4 * (j : ℝ) - 1) * π / (2 * K) := by dsimp only [φ]; field_simp; ring
            rw [this]
            exact div_pos (mul_pos (by linarith) hpi) h2K_pos
          linarith
        subst hj0
        have hφ_zero : cos φ = cos (π / (2 * K)) := by dsimp only [φ]; simp [cos_neg]
        rw [hφ_zero]
        exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [div_pos hpi h2K_pos])
          (by
            have : 2 * (π / (2 * K)) < π := by
              rw [mul_div_assoc']
              exact (div_lt_iff₀ h2K_pos).mpr (by nlinarith)
            linarith)
    · have hj_ge : m + 2 ≤ j := by omega
      have hj_cast : (m : ℝ) + 2 ≤ j := by exact_mod_cast hj_ge
      have hj_upper : (j : ℝ) ≤ 2 * (m : ℝ) := by
        have : j ≤ 2 * m := by omega
        exact_mod_cast this
      have h2pi_φ_nonneg : 0 ≤ 2 * π - φ := by
        have : 2 * π - φ = (4 * (2 * (m : ℝ) + 1 - j) + 1) * π / (2 * K) := by
          dsimp only [φ]; rw [hK_eq]; field_simp; ring
        rw [this]
        exact div_nonneg (mul_nonneg (by linarith) hpi.le) h2K_pos.le
      have h2pi_φ_lt : 2 * π - φ < π - π / (2 * K) := by
        have hexact : (π - π / (2 * K)) - (2 * π - φ) =
            (4 * ((j : ℝ) - m - 1)) * π / (2 * K) := by
          dsimp only [φ]; rw [hK_eq]; field_simp; ring
        have hpos : 0 < (4 * ((j : ℝ) - m - 1)) * π / (2 * K) :=
          div_pos (mul_pos (by linarith) hpi) h2K_pos
        linarith
      have hcos : cos (2 * π - φ) = cos φ := by rw [sub_eq_neg_add, cos_add_two_pi, cos_neg]
      rw [← hcos]
      exact cos_lt_cos_of_nonneg_of_le_pi h2pi_φ_nonneg
        (by linarith [div_pos hpi h2K_pos]) h2pi_φ_lt

/-- Over $\mathbb{C}$, for every integer $k \ge 2$, the multiset
`rootsOfUnity.powDiffMultiset k ℂ` contains an element of multiplicity $1$. -/
theorem exists_count_eq_one_powDiffMultiset_complex {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    [DecidableEq ℂ] : ∃ y : ℂ, Multiset.count y (powDiffMultiset k ℂ) = 1 := by
  let l : ℂ → ℝ := fun z ↦ (Complex.exp (-((π / (2 * k) : ℝ) : ℂ) * Complex.I) * z).re
  have hl_add : ∀ z₁ z₂ : ℂ, l (z₁ + z₂) = l z₁ + l z₂ := fun z₁ z₂ ↦ by
    dsimp only [l]; rw [mul_add, Complex.add_re]
  have hl_sub : ∀ z₁ z₂ : ℂ, l (z₁ - z₂) = l z₁ - l z₂ := fun z₁ z₂ ↦ by
    dsimp only [l]; rw [mul_sub, Complex.sub_re]
  have hroot_idx : ∀ ζ : rootsOfUnity k ℂ, ∃ j < k,
      ζ.val.val = Complex.exp (2 * π * Complex.I * (j / k)) ∧
      l ζ.val.val = cos (2 * π * j / k - π / (2 * k)) := fun ζ ↦ by
    obtain ⟨j, hj, hj_eq⟩ := (Complex.mem_rootsOfUnity k ζ.val).mp ζ.2
    refine ⟨j, hj, hj_eq.symm, ?_⟩
    rw [← hj_eq]
    dsimp only [l]
    have hexp : Complex.exp (2 * ↑π * Complex.I * (↑j / ↑k)) =
        Complex.exp (((2 * π * j / k : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have hneg : -((π / (2 * k) : ℝ) : ℂ) * Complex.I =
        -(((π / (2 * k) : ℝ) : ℂ) * Complex.I) := by ring
    rw [hexp, hneg, exp_re_mul_inv]
  have hl_one : l 1 = cos (π / (2 * k)) := by
    dsimp only [l]
    rw [mul_one, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, cos_neg]
  have hmax : ∀ ζ : rootsOfUnity k ℂ, l ζ.val.val ≤ l 1 ∧ (l ζ.val.val = l 1 → ζ = 1) :=
    fun ζ ↦ by
      obtain ⟨j, hj, hj_val, hj_l⟩ := hroot_idx ζ
      rw [hj_l, hl_one]
      by_cases hj0 : j = 0
      · subst hj0
        have hζ1 : ζ = 1 := rootsOfUnity.coe_injective (by simpa using hj_val)
        simp [hζ1, cos_neg]
      · have hlt := cos_strict_max_rootOfUnity hj hj0
        exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
  obtain ⟨j_min, hj_min_lt, hj_min_spec⟩ := cos_strict_min_rootOfUnity hk
  have hζ_min_pow : (Complex.exp (2 * π * Complex.I * (j_min / k))) ^ k = 1 := by
    rw [← Complex.exp_nat_mul]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (k : ℂ) * (2 * ↑π * Complex.I * (↑j_min / ↑k)) =
        (j_min : ℤ) * (2 * ↑π * Complex.I) := by
      push_cast; field_simp
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  let ζ_min : rootsOfUnity k ℂ := rootsOfUnity.mkOfPowEq _ hζ_min_pow
  have hζ_min_val : ζ_min.val.val = Complex.exp (2 * π * Complex.I * (j_min / k)) :=
    rootsOfUnity.coe_mkOfPowEq hζ_min_pow
  have hl_min : l ζ_min.val.val = cos (2 * π * j_min / k - π / (2 * k)) := by
    rw [hζ_min_val]
    dsimp only [l]
    have hexp : Complex.exp (2 * ↑π * Complex.I * (↑j_min / ↑k)) =
        Complex.exp (((2 * π * j_min / k : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have hneg : -((π / (2 * k) : ℝ) : ℂ) * Complex.I =
        -(((π / (2 * k) : ℝ) : ℂ) * Complex.I) := by ring
    rw [hexp, hneg, exp_re_mul_inv]
  have hmin : ∀ ζ : rootsOfUnity k ℂ,
      l ζ_min.val.val ≤ l ζ.val.val ∧ (l ζ.val.val = l ζ_min.val.val → ζ = ζ_min) := fun ζ ↦ by
    obtain ⟨j, hj, hj_val, hj_l⟩ := hroot_idx ζ
    rw [hj_l, hl_min]
    by_cases hjj : j = j_min
    · subst hjj
      exact ⟨le_rfl, fun _ ↦ rootsOfUnity.coe_injective (hj_val.trans hζ_min_val.symm)⟩
    · have hlt := hj_min_spec j hj hjj
      exact ⟨hlt.le, fun heq ↦ absurd heq.symm hlt.ne⟩
  have hj_min_ne_zero : j_min ≠ 0 := by
    intro h0
    subst h0
    have h1lt : 1 < k := by omega
    have hlt1 := hj_min_spec 1 h1lt (by omega)
    have hlt2 := cos_strict_max_rootOfUnity h1lt one_ne_zero
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, cos_neg] at hlt1
    linarith
  have hl_strict : l ζ_min.val.val < l 1 := by
    rw [hl_min, hl_one]
    exact cos_strict_max_rootOfUnity hj_min_lt hj_min_ne_zero
  set α : ℂ := 1 + 1 - ζ_min.val.val - ζ_min.val.val
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have hl0 : l α = 0 := by rw [h0]; simp [l]
    have hlα : l α = 2 * (l 1 - l ζ_min.val.val) := by
      dsimp only [α]; rw [hl_sub, hl_sub, hl_add]; ring
    linarith
  refine ⟨α ^ k, ?_⟩
  rw [← count_homogeneousMultiset_eq_count_pow hα_ne]
  let Q := (finset k ℂ ×ˢ finset k ℂ) ×ˢ (finset k ℂ ×ˢ finset k ℂ)
  let gQ : (rootsOfUnity k ℂ × rootsOfUnity k ℂ) × (rootsOfUnity k ℂ × rootsOfUnity k ℂ) → ℂ :=
    fun q ↦ q.1.1.val.val + q.1.2.val.val - q.2.1.val.val - q.2.2.val.val
  rw [homogeneousMultiset_def, count_map_val_eq_card_filter Q gQ α]
  have hfilter : Q.filter (fun q ↦ gQ q = α) = {((1, 1), (ζ_min, ζ_min))} := by
    ext q
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hq⟩ ↦ ?_, fun hq ↦ ?_⟩
    · have hlq : l (gQ q) = l α := congr_arg l hq
      have hlg : l (gQ q) = l q.1.1.val.val + l q.1.2.val.val -
          l q.2.1.val.val - l q.2.2.val.val := by
        dsimp only [gQ]; rw [hl_sub, hl_sub, hl_add]
      have hlα : l α = l 1 + l 1 - l ζ_min.val.val - l ζ_min.val.val := by
        dsimp only [α]; rw [hl_sub, hl_sub, hl_add]
      have h11 := (hmax q.1.1).1
      have h12 := (hmax q.1.2).1
      have h21 := (hmin q.2.1).1
      have h22 := (hmin q.2.2).1
      have eq11 : q.1.1 = 1 := (hmax q.1.1).2 (by linarith)
      have eq12 : q.1.2 = 1 := (hmax q.1.2).2 (by linarith)
      have eq21 : q.2.1 = ζ_min := (hmin q.2.1).2 (by linarith)
      have eq22 : q.2.2 = ζ_min := (hmin q.2.2).2 (by linarith)
      exact Prod.ext (Prod.ext eq11 eq12) (Prod.ext eq21 eq22)
    · subst hq
      exact ⟨by simp [Q], by simp [gQ, α]⟩
  rw [hfilter, Finset.card_singleton]

end rootsOfUnity

end ComplexMultiplicityOne

section ConcreteWitnesses

namespace rootsOfUnity

/-- Over $\mathbb{Q}$ at $k = 2$, the element $16 = (1 + 1 - (-1) - (-1))^2$ belongs to
`rootsOfUnity.powDiffMultiset 2 ℚ`. -/
theorem sixteen_mem_powDiffMultiset_two_rat : (16 : ℚ) ∈ powDiffMultiset 2 ℚ := by
  rw [mem_powDiffMultiset_iff]
  refine ⟨by norm_num, 1, TauCeti.negOneRootsOfUnity, TauCeti.negOneRootsOfUnity, ?_⟩
  simp only [OneMemClass.coe_one, Units.val_one, TauCeti.coe_negOneRootsOfUnity, Units.val_neg]
  norm_num

/-- Over $\mathbb{Q}$ at $k = 2$, the element $16$ occurs in `rootsOfUnity.powDiffMultiset 2 ℚ`
with multiplicity $1$, achieved uniquely at $(\eta_2, \eta_3, \eta_4) = (1, -1, -1) \in
\mu_2(\mathbb{Q})^3$. -/
theorem count_sixteen_powDiffMultiset_two_rat :
    Multiset.count (16 : ℚ) (powDiffMultiset 2 ℚ) = 1 := by
  have h16 : (16 : ℚ) ≠ 0 := by norm_num
  let S := finset 2 ℚ ×ˢ (finset 2 ℚ ×ˢ finset 2 ℚ)
  let f : rootsOfUnity 2 ℚ × rootsOfUnity 2 ℚ × rootsOfUnity 2 ℚ → ℚ :=
    fun t ↦ (1 + t.1.val.val - t.2.1.val.val - t.2.2.val.val) ^ 2
  rw [powDiffMultiset_def, count_filter_ne_zero h16, count_map_val_eq_card_filter S f 16]
  have hflt : S.filter (fun t ↦ f t = 16) =
      {(1, TauCeti.negOneRootsOfUnity, TauCeti.negOneRootsOfUnity)} := by
    ext ⟨η₂, η₃, η₄⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hft⟩ ↦ ?_, fun heq ↦ ?_⟩
    · dsimp only [f] at hft
      rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity η₂ with rfl | rfl <;>
        rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity η₃ with rfl | rfl <;>
        rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity η₄ with rfl | rfl
      all_goals
        simp only [OneMemClass.coe_one, Units.val_one, TauCeti.coe_negOneRootsOfUnity,
          Units.val_neg] at hft
        first | rfl | norm_num at hft
    · cases heq
      refine ⟨by simp [S], ?_⟩
      dsimp only [f]
      simp only [OneMemClass.coe_one, Units.val_one, TauCeti.coe_negOneRootsOfUnity,
        Units.val_neg]
      norm_num
  rw [hflt, Finset.card_singleton]

/-- Over $\mathbb{Q}$ at $k = 2$, $-16$ does not belong to `rootsOfUnity.powDiffMultiset 2 ℚ`
because every element of `rootsOfUnity.powDiffMultiset 2 ℚ` is a square in $\mathbb{Q}$, showing
that negation invariance fails at even $k = 2$. -/
theorem neg_sixteen_notMem_powDiffMultiset_two_rat : (-16 : ℚ) ∉ powDiffMultiset 2 ℚ := by
  rw [mem_powDiffMultiset_iff]
  rintro ⟨_, η₂, η₃, η₄, hpow⟩
  have hsq : (0 : ℚ) ≤ (1 + η₂.val.val - η₃.val.val - η₄.val.val) ^ 2 := sq_nonneg _
  linarith

end rootsOfUnity

end ConcreteWitnesses
