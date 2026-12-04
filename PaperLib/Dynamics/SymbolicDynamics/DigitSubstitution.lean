module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

/-!
# Digit Sets, Constant-Shape Digit Substitutions, and Central Patches

This module develops one-dimensional integer digit sets `PaperLib.Dynamics.IsDigitSet`, iterated
digit supports `PaperLib.Dynamics.digitSupport`, constant-shape (contiguous and gapped) digit
substitutions `PaperLib.Dynamics.DigitSubstitution`, single-valued finite supertile patches,
prolongable supertile stabilization and canonical one-sided limit sequences, and gapless central
patches culminating in the exact central-patch formula and ray coverage for the gapped ternary
digit set `(3, {-1, 0, 4})`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.IsDigitSet`, `PaperLib.Dynamics.IsDigitSet.quotOf`,
  `PaperLib.Dynamics.IsDigitSet.digitOf`, `PaperLib.Dynamics.IsDigitSet.decompEquiv`,
  `PaperLib.Dynamics.IsContiguousIntFinset`, `PaperLib.Dynamics.IsGappedDigitSet`:
  integer digit sets, quotient/digit projections, and contiguous vs. gapped digit sets.
* `PaperLib.Dynamics.expandSupport`, `PaperLib.Dynamics.digitSupport`: one-step support inflation
  and level-`k` iterated digit supports.
* `PaperLib.Dynamics.DigitSubstitution`, `PaperLib.Dynamics.IsSingleValuedPatch`,
  `PaperLib.Dynamics.DigitSubstitution.atomImage`,
  `PaperLib.Dynamics.DigitSubstitution.expandPatch`,
  `PaperLib.Dynamics.DigitSubstitution.supertilePatch`,
  `PaperLib.Dynamics.DigitSubstitution.supertileAt`,
  `PaperLib.Dynamics.DigitSubstitution.IsProlongableAt`,
  `PaperLib.Dynamics.CoversRayFrom`, `PaperLib.Dynamics.DigitSubstitution.limitSeqFrom`:
  constant-shape digit substitutions, single-valued patches, functional evaluation, prolongability,
  and one-sided limit sequences.
* `PaperLib.Dynamics.centralPatchLength`, `PaperLib.Dynamics.centralPatchFrom`: maximal gapless
  central-patch length and interval starting from an integer base point.

## Main results

* `PaperLib.Dynamics.isDigitSet_iff_card_and_modEq`: complete-residue characterization modulo `Q`.
* `PaperLib.Dynamics.mem_expandSupport_iff_quotOf`,
  `PaperLib.Dynamics.mem_digitSupport_succ_iff_quotOf`, `PaperLib.Dynamics.card_expandSupport`,
  `PaperLib.Dynamics.card_digitSupport`, `PaperLib.Dynamics.digitSupport_mono`,
  `PaperLib.Dynamics.digitSupport_two_zero_one`,
  `PaperLib.Dynamics.digitSupport_three_neg_one_zero_one`: support recurrences, cardinalities,
  monotonicity, and explicit contiguous supports.
* `PaperLib.Dynamics.DigitSubstitution.isSingleValuedPatch_supertilePatch`,
  `PaperLib.Dynamics.DigitSubstitution.mem_supertilePatch_iff`,
  `PaperLib.Dynamics.DigitSubstitution.supertileAt_eq_of_mem_digitSupport`,
  `PaperLib.Dynamics.DigitSubstitution.limitSeqFrom_eq_supertileAt`,
  `PaperLib.Dynamics.DigitSubstitution.limitSeqFrom_mul_add`: supertile single-valuedness,
  prolongable stabilization, and self-similarity of limit sequences.
* `PaperLib.Dynamics.centralPatchFrom_eq_Icc_iff`,
  `PaperLib.Dynamics.centralPatchFrom_three_neg_one_zero_four`,
  `PaperLib.Dynamics.centralPatchLength_three_neg_one_zero_four_succ`,
  `PaperLib.Dynamics.coversRayFrom_three_neg_one_zero_four`: central-patch characterization and
  exact formula and ray coverage for `(3, {-1, 0, 4})`.

## References

* M. Baake and U. Grimm (2013), *Aperiodic Order*, Vol. 1: *A Mathematical Invitation*,
  Cambridge University Press, `doi:10.1017/cbo9781139025256`.
* J.-P. Allouche and J. Shallit (2003), *Automatic Sequences: Theory, Applications,
  Generalizations*, Cambridge University Press, `doi:10.1017/cbo9780511546563`.
* M. Queffélec (2010), *Substitution Dynamical Systems -- Spectral Analysis*, Lecture Notes in
  Mathematics 1294, Springer, `doi:10.1007/978-3-642-11212-6`.
* J. C. Lagarias and Y. Wang (1996), *Integral Self-Affine Tiles in $\mathbb{R}^n$ I. Standard
  and Nonstandard Digit Sets*, J. London Math. Soc. **54**(1), 161--179,
  `doi:10.1112/jlms/54.1.161`.
* F. M. Dekking (1978), *The spectrum of dynamical systems arising from substitutions of constant
  length*, Z. Wahrsch. Verw. Gebiete **41**(3), 221--239, `doi:10.1007/bf00534241`.
* R. Kenyon (1992), *Self-replicating tilings*, Contemp. Math. **135**, 239--263,
  `doi:10.1090/conm/135/1185093`.
* A. Vince (2000), *Digit tiling of Euclidean space*, CRM Monogr. Ser. **13**, 329--370,
  `doi:10.1090/crmm/013/12`.
-/

public section

namespace PaperLib.Dynamics

/-! ### 1. Digit sets on `ℤ` -/

section DigitSet

/-- A finite subset `D : Finset ℤ` is an integer **digit set** for expansion constant `Q : ℤ` if
`1 < Q` and every integer `n` admits a unique pair `(q, d) : ℤ × ℤ` with `d ∈ D` and
`Q * q + d = n`. -/
@[expose] def IsDigitSet (Q : ℤ) (D : Finset ℤ) : Prop :=
  1 < Q ∧ ∀ n : ℤ, ∃! p : ℤ × ℤ, p.2 ∈ D ∧ Q * p.1 + p.2 = n

/-- Definitional expansion of `IsDigitSet`. -/
theorem isDigitSet_def (Q : ℤ) (D : Finset ℤ) :
    IsDigitSet Q D = (1 < Q ∧ ∀ n : ℤ, ∃! p : ℤ × ℤ, p.2 ∈ D ∧ Q * p.1 + p.2 = n) := rfl

/-- Characterization of `IsDigitSet Q D`. -/
theorem isDigitSet_iff {Q : ℤ} {D : Finset ℤ} :
    IsDigitSet Q D ↔ 1 < Q ∧ ∀ n : ℤ, ∃! p : ℤ × ℤ, p.2 ∈ D ∧ Q * p.1 + p.2 = n := Iff.rfl

/-- Expansion constant of an integer digit set strictly exceeds `1`. -/
theorem IsDigitSet.one_lt {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) : 1 < Q := hD.1

/-- Expansion constant of an integer digit set is strictly positive. -/
theorem IsDigitSet.pos {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) : 0 < Q := by
  have hQ := hD.1; omega

/-- Every integer digit set is nonempty. -/
theorem IsDigitSet.nonempty {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) : D.Nonempty := by
  obtain ⟨p, hp, -⟩ := hD.2 0; exact ⟨p.2, hp.1⟩

/-- Canonical quotient `q` in the unique decomposition `n = Q * q + d` (`d ∈ D`). -/
noncomputable def IsDigitSet.quotOf {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) (n : ℤ) : ℤ :=
  ((hD.2 n).choose).1

/-- Canonical digit `d ∈ D` in the unique decomposition `n = Q * q + d`. -/
noncomputable def IsDigitSet.digitOf {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) (n : ℤ) : ℤ :=
  ((hD.2 n).choose).2

/-- The canonical digit `hD.digitOf n` belongs to `D`. -/
theorem IsDigitSet.digitOf_mem {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) (n : ℤ) :
    hD.digitOf n ∈ D := ((hD.2 n).choose_spec.1).1

/-- Canonical decomposition identity `Q * hD.quotOf n + hD.digitOf n = n`. -/
@[simp, grind =] theorem IsDigitSet.mul_quotOf_add_digitOf {Q : ℤ} {D : Finset ℤ}
    (hD : IsDigitSet Q D) (n : ℤ) : Q * hD.quotOf n + hD.digitOf n = n :=
  ((hD.2 n).choose_spec.1).2

/-- Uniqueness of the `(Q, D)`-quotient and digit: if `d ∈ D` and `Q * q + d = n`, then
`q = hD.quotOf n` and `d = hD.digitOf n`. -/
theorem IsDigitSet.eq_quotOf_and_digitOf_of_eq {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D)
    {q d n : ℤ} (hd : d ∈ D) (h : Q * q + d = n) :
    q = hD.quotOf n ∧ d = hD.digitOf n := by
  have huniq := (hD.2 n).choose_spec.2 (q, d) ⟨hd, h⟩
  exact ⟨congrArg Prod.fst huniq, congrArg Prod.snd huniq⟩

/-- Quotient recovery identity `hD.quotOf (Q * q + d) = q` for `d ∈ D`. -/
@[simp, grind =] theorem IsDigitSet.quotOf_mul_add {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D)
    {q d : ℤ} (hd : d ∈ D) : hD.quotOf (Q * q + d) = q :=
  ((hD.eq_quotOf_and_digitOf_of_eq hd rfl).1).symm

/-- Digit recovery identity `hD.digitOf (Q * q + d) = d` for `d ∈ D`. -/
@[simp, grind =] theorem IsDigitSet.digitOf_mul_add {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D)
    {q d : ℤ} (hd : d ∈ D) : hD.digitOf (Q * q + d) = d :=
  ((hD.eq_quotOf_and_digitOf_of_eq hd rfl).2).symm

/-- For `d ∈ D`, the `(Q, D)`-quotient of `d` itself is `0`. -/
theorem IsDigitSet.quotOf_of_mem {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) {d : ℤ}
    (hd : d ∈ D) : hD.quotOf d = 0 := by simpa using hD.quotOf_mul_add (q := 0) hd

/-- For `d ∈ D`, the `(Q, D)`-digit of `d` itself is `d`. -/
theorem IsDigitSet.digitOf_of_mem {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) {d : ℤ}
    (hd : d ∈ D) : hD.digitOf d = d := by simpa using hD.digitOf_mul_add (q := 0) hd

/-- Canonical decomposition equivalence `(ℤ × {d // d ∈ D}) ≃ ℤ` induced by `IsDigitSet Q D`. -/
@[expose] noncomputable def IsDigitSet.decompEquiv {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) :
    (ℤ × {d : ℤ // d ∈ D}) ≃ ℤ where
  toFun p := Q * p.1 + p.2.1
  invFun n := (hD.quotOf n, ⟨hD.digitOf n, hD.digitOf_mem n⟩)
  left_inv p := by ext; exacts [hD.quotOf_mul_add p.2.2, hD.digitOf_mul_add p.2.2]
  right_inv n := hD.mul_quotOf_add_digitOf n

/-- Forward application formula for `IsDigitSet.decompEquiv`. -/
@[simp, grind =] theorem IsDigitSet.decompEquiv_apply {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D)
    (p : ℤ × {d : ℤ // d ∈ D}) : hD.decompEquiv p = Q * p.1 + p.2.1 := rfl

/-- Inverse application formula for `IsDigitSet.decompEquiv`. -/
@[simp, grind =] theorem IsDigitSet.decompEquiv_symm_apply {Q : ℤ} {D : Finset ℤ}
    (hD : IsDigitSet Q D) (n : ℤ) :
    hD.decompEquiv.symm n = (hD.quotOf n, ⟨hD.digitOf n, hD.digitOf_mem n⟩) := rfl

private lemma mod_injOn_of_pairwise_not_modEq {Q : ℤ} {D : Finset ℤ}
    (hpw : (D : Set ℤ).Pairwise fun d₁ d₂ ↦ ¬ d₁ ≡ d₂ [ZMOD Q]) :
    Set.InjOn (fun d : ℤ ↦ d % Q) (D : Set ℤ) :=
  fun _ hd₁ _ hd₂ hfeq ↦ by_contra fun hne ↦ hpw hd₁ hd₂ hne hfeq

private lemma image_mod_subset_Ico {Q : ℤ} (hQ : 0 < Q) (D : Finset ℤ) :
    D.image (fun d ↦ d % Q) ⊆ Finset.Ico 0 Q := by
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨d, _, rfl⟩
  exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg d (by omega), Int.emod_lt_of_pos d hQ⟩

/-- Characterization of integer digit sets as complete residue systems modulo `Q`: `IsDigitSet Q D`
holds if and only if `1 < Q`, `D.card = Q.natAbs`, and distinct elements of `D` are pairwise
incongruent modulo `Q`. -/
theorem isDigitSet_iff_card_and_modEq {Q : ℤ} {D : Finset ℤ} :
    IsDigitSet Q D ↔
      1 < Q ∧ D.card = Q.natAbs ∧ (D : Set ℤ).Pairwise fun d₁ d₂ ↦ ¬ d₁ ≡ d₂ [ZMOD Q] := by
  constructor
  · intro hD
    have hQ : 1 < Q := hD.1
    have hpw : (D : Set ℤ).Pairwise fun d₁ d₂ ↦ ¬ d₁ ≡ d₂ [ZMOD Q] := by
      intro d₁ hd₁ d₂ hd₂ hne hmod
      obtain ⟨k, hk⟩ := hmod.symm.dvd
      have heq : Q * k + d₂ = d₁ := by omega
      have hd_eq : d₂ = hD.digitOf d₁ := (hD.eq_quotOf_and_digitOf_of_eq hd₂ heq).2
      rw [hD.digitOf_of_mem hd₁] at hd_eq
      exact hne hd_eq.symm
    refine ⟨hQ, ?_, hpw⟩
    have hinj := mod_injOn_of_pairwise_not_modEq hpw
    have himg : D.image (fun d ↦ d % Q) = Finset.Ico 0 Q := by
      refine Finset.Subset.antisymm (image_mod_subset_Ico (by omega) D) fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      refine Finset.mem_image.mpr ⟨hD.digitOf r, hD.digitOf_mem r, ?_⟩
      have hdecomp := hD.mul_quotOf_add_digitOf r
      have hmod_r : hD.digitOf r ≡ r [ZMOD Q] :=
        Int.modEq_iff_dvd.mpr ⟨hD.quotOf r, by omega⟩
      change hD.digitOf r % Q = r % Q at hmod_r
      rw [hmod_r, Int.emod_eq_of_lt hr.1 hr.2]
    rw [← Finset.card_image_of_injOn hinj, himg, Int.card_Ico]
    omega
  · rintro ⟨hQ, hcard, hpw⟩
    refine ⟨hQ, fun n ↦ ?_⟩
    have hinj := mod_injOn_of_pairwise_not_modEq hpw
    have himg : D.image (fun d ↦ d % Q) = Finset.Ico 0 Q :=
      Finset.eq_of_subset_of_card_le (image_mod_subset_Ico (by omega) D) (by
        rw [Finset.card_image_of_injOn hinj, hcard, Int.card_Ico]
        omega)
    have hn_mem : n % Q ∈ D.image (fun d ↦ d % Q) := by
      rw [himg, Finset.mem_Ico]
      exact ⟨Int.emod_nonneg n (by omega), Int.emod_lt_of_pos n (by omega)⟩
    rcases Finset.mem_image.mp hn_mem with ⟨d, hd, hmod⟩
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨(q, d), ⟨hd, by dsimp only; omega⟩, ?_⟩
    rintro ⟨q', d'⟩ ⟨hd', hqd'⟩
    dsimp only at hqd'
    have hmod_d' : d' ≡ d [ZMOD Q] :=
      Int.modEq_iff_dvd.mpr ⟨q' - q, by rw [Int.mul_sub]; omega⟩
    have hd_eq : d' = d := by_contra fun hne ↦ hpw hd' hd hne hmod_d'
    subst hd_eq
    exact Prod.ext (mul_left_cancel₀ (by omega : Q ≠ 0) (by omega : Q * q' = Q * q)) rfl

/-- Cardinality of an integer digit set `D` for `Q` equals `Q.natAbs`. -/
theorem IsDigitSet.card_eq {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) : D.card = Q.natAbs :=
  (isDigitSet_iff_card_and_modEq.mp hD).2.1

/-- Distinct elements of an integer digit set `D` are incongruent modulo `Q`. -/
theorem IsDigitSet.pairwise_not_modEq {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) :
    (D : Set ℤ).Pairwise fun d₁ d₂ ↦ ¬ d₁ ≡ d₂ [ZMOD Q] :=
  (isDigitSet_iff_card_and_modEq.mp hD).2.2

/-- Two elements of a digit set `D` congruent modulo `Q` are equal. -/
theorem IsDigitSet.eq_of_modEq {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) {d₁ d₂ : ℤ}
    (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (hmod : d₁ ≡ d₂ [ZMOD Q]) : d₁ = d₂ := by
  by_contra hne
  exact hD.pairwise_not_modEq hd₁ hd₂ hne hmod

/-- A finite integer set `D : Finset ℤ` is **contiguous** if it equals a nonempty closed integer
interval `Finset.Icc a b` with `a ≤ b`. -/
@[expose] def IsContiguousIntFinset (D : Finset ℤ) : Prop :=
  ∃ a b : ℤ, a ≤ b ∧ D = Finset.Icc a b

/-- Definitional expansion of `IsContiguousIntFinset`. -/
theorem isContiguousIntFinset_def (D : Finset ℤ) :
    IsContiguousIntFinset D = (∃ a b : ℤ, a ≤ b ∧ D = Finset.Icc a b) := rfl

/-- Characterization of `IsContiguousIntFinset D`. -/
theorem isContiguousIntFinset_iff {D : Finset ℤ} :
    IsContiguousIntFinset D ↔ ∃ a b : ℤ, a ≤ b ∧ D = Finset.Icc a b := Iff.rfl

/-- Discrete gap criterion: if `x, z ∈ D` while some integer `y ∉ D` satisfies `x ≤ y ≤ z`, then
`D` is not contiguous. -/
theorem not_isContiguousIntFinset_of_mem_of_not_mem {D : Finset ℤ} {x y z : ℤ}
    (hx : x ∈ D) (hz : z ∈ D) (hxy : x ≤ y) (hyz : y ≤ z) (hy : y ∉ D) :
    ¬ IsContiguousIntFinset D := by
  rintro ⟨a, b, _, rfl⟩; simp only [Finset.mem_Icc] at hx hz hy; omega

/-- A **gapped digit set** for `Q` is an integer digit set `D` that is not contiguous. -/
@[expose] def IsGappedDigitSet (Q : ℤ) (D : Finset ℤ) : Prop :=
  IsDigitSet Q D ∧ ¬ IsContiguousIntFinset D

/-- Definitional expansion of `IsGappedDigitSet`. -/
theorem isGappedDigitSet_def (Q : ℤ) (D : Finset ℤ) :
    IsGappedDigitSet Q D = (IsDigitSet Q D ∧ ¬ IsContiguousIntFinset D) := rfl

/-- Characterization of `IsGappedDigitSet Q D`. -/
@[grind =] theorem isGappedDigitSet_iff {Q : ℤ} {D : Finset ℤ} :
    IsGappedDigitSet Q D ↔ IsDigitSet Q D ∧ ¬ IsContiguousIntFinset D := Iff.rfl

/-- Every closed integer interval `Finset.Icc a (a + Q - 1)` of length `Q > 1` is a digit set for
`Q`. -/
theorem isDigitSet_Icc {Q : ℤ} (hQ : 1 < Q) (a : ℤ) :
    IsDigitSet Q (Finset.Icc a (a + Q - 1)) := by
  rw [isDigitSet_iff_card_and_modEq]
  refine ⟨hQ, by rw [Int.card_Icc]; omega, fun d₁ hd₁ d₂ hd₂ hne hmod ↦ ?_⟩
  simp only [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
  obtain ⟨k, hk⟩ := hmod.symm.dvd
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have : Q * k ≤ Q * -1 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · omega
  · have : Q * 1 ≤ Q * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- Standard binary digit set `{0, 1}` for expansion constant `Q = 2`. -/
theorem isDigitSet_two_zero_one : IsDigitSet 2 ({0, 1} : Finset ℤ) := by
  have hIcc : ({0, 1} : Finset ℤ) = Finset.Icc 0 (0 + 2 - 1) := by decide
  exact hIcc ▸ isDigitSet_Icc (by omega) 0

/-- The standard binary digit set `{0, 1}` is contiguous. -/
theorem isContiguousIntFinset_zero_one : IsContiguousIntFinset ({0, 1} : Finset ℤ) :=
  ⟨0, 1, by omega, by decide⟩

/-- Balanced ternary digit set `{-1, 0, 1}` for expansion constant `Q = 3`. -/
theorem isDigitSet_three_neg_one_zero_one : IsDigitSet 3 ({-1, 0, 1} : Finset ℤ) := by
  have hIcc : ({-1, 0, 1} : Finset ℤ) = Finset.Icc (-1) (-1 + 3 - 1) := by decide
  exact hIcc ▸ isDigitSet_Icc (by omega) (-1)

/-- The balanced ternary digit set `{-1, 0, 1}` is contiguous. -/
theorem isContiguousIntFinset_neg_one_zero_one :
    IsContiguousIntFinset ({-1, 0, 1} : Finset ℤ) := ⟨-1, 1, by omega, by decide⟩

/-- Gapped ternary digit set `{-1, 0, 4}` for expansion constant `Q = 3`. -/
theorem isDigitSet_three_neg_one_zero_four : IsDigitSet 3 ({-1, 0, 4} : Finset ℤ) := by
  rw [isDigitSet_iff_card_and_modEq]
  refine ⟨by omega, by decide, fun d₁ hd₁ d₂ hd₂ hne hmod ↦ ?_⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
  change d₁ % 3 = d₂ % 3 at hmod
  rcases hd₁ with rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl <;> omega

/-- The ternary digit set `{-1, 0, 4}` is a gapped digit set for `Q = 3`. -/
theorem isGappedDigitSet_three_neg_one_zero_four :
    IsGappedDigitSet 3 ({-1, 0, 4} : Finset ℤ) :=
  ⟨isDigitSet_three_neg_one_zero_four,
    not_isContiguousIntFinset_of_mem_of_not_mem (x := -1) (y := 1) (z := 4)
      (by decide) (by decide) (by omega) (by omega) (by decide)⟩

end DigitSet

/-! ### 2. Iterated digit supports -/

section DigitSupport

/-- One-step support inflation `Q * S + D = {Q * s + d | s ∈ S, d ∈ D}` on finite integer sets. -/
@[expose] def expandSupport (Q : ℤ) (D S : Finset ℤ) : Finset ℤ :=
  (S ×ˢ D).image fun p ↦ Q * p.1 + p.2

/-- Definitional expansion of `expandSupport`. -/
theorem expandSupport_def (Q : ℤ) (D S : Finset ℤ) :
    expandSupport Q D S = (S ×ˢ D).image fun p ↦ Q * p.1 + p.2 := rfl

/-- Membership characterization for one-step support inflation `expandSupport Q D S`. -/
theorem mem_expandSupport_iff {Q : ℤ} {D S : Finset ℤ} {n : ℤ} :
    n ∈ expandSupport Q D S ↔ ∃ s ∈ S, ∃ d ∈ D, Q * s + d = n := by
  simp only [expandSupport, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨s, d, ⟨hs, hd⟩, hn⟩ ↦ ⟨s, hs, d, hd, hn⟩,
    fun ⟨s, hs, d, hd, hn⟩ ↦ ⟨s, d, ⟨hs, hd⟩, hn⟩⟩

/-- Introduction rule for membership in `expandSupport Q D S`. -/
theorem mul_add_mem_expandSupport {Q : ℤ} {D S : Finset ℤ} {s d : ℤ}
    (hs : s ∈ S) (hd : d ∈ D) : Q * s + d ∈ expandSupport Q D S :=
  mem_expandSupport_iff.mpr ⟨s, hs, d, hd, rfl⟩

/-- Support inflation `expandSupport Q D` is monotone in the input set `S`. -/
@[gcongr] theorem expandSupport_mono {Q : ℤ} {D S₁ S₂ : Finset ℤ} (h : S₁ ⊆ S₂) :
    expandSupport Q D S₁ ⊆ expandSupport Q D S₂ := by
  intro n hn; rcases mem_expandSupport_iff.mp hn with ⟨s, hs, d, hd, rfl⟩
  exact mul_add_mem_expandSupport (h hs) hd

/-- Inflating `{0}` under `expandSupport Q D` yields `D`. -/
@[simp, grind =] theorem expandSupport_singleton_zero (Q : ℤ) (D : Finset ℤ) :
    expandSupport Q D {0} = D := by
  ext n
  simp [mem_expandSupport_iff]

/-- Level-`k` **digit support** `D_k` defined recursively by `D_0 = {0}` and
`D_{k+1} = expandSupport Q D D_k`. -/
@[expose] def digitSupport (Q : ℤ) (D : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | k + 1 => expandSupport Q D (digitSupport Q D k)

/-- Level-`0` digit support equals `{0}`. -/
@[simp, grind =] theorem digitSupport_zero (Q : ℤ) (D : Finset ℤ) :
    digitSupport Q D 0 = {0} := rfl

/-- Recursive step for level-`(k + 1)` digit support. -/
@[simp, grind =] theorem digitSupport_succ (Q : ℤ) (D : Finset ℤ) (k : ℕ) :
    digitSupport Q D (k + 1) = expandSupport Q D (digitSupport Q D k) := rfl

/-- Level-`1` digit support equals `D`. -/
theorem digitSupport_one (Q : ℤ) (D : Finset ℤ) : digitSupport Q D 1 = D := by simp

/-- If `0 ∈ D`, then `0` belongs to `digitSupport Q D k` at every level `k`. -/
theorem zero_mem_digitSupport {Q : ℤ} {D : Finset ℤ} {k : ℕ} (h0 : (0 : ℤ) ∈ D) :
    (0 : ℤ) ∈ digitSupport Q D k := by
  induction k with
  | zero => simp
  | succ k ih => simpa using mul_add_mem_expandSupport (Q := Q) ih h0

/-- If `0 ∈ D`, the iterated digit supports `digitSupport Q D k` form an increasing tower
`D_k ⊆ D_m` for `k ≤ m`. -/
theorem digitSupport_mono {Q : ℤ} {D : Finset ℤ} {k m : ℕ} (h0 : (0 : ℤ) ∈ D) (hkm : k ≤ m) :
    digitSupport Q D k ⊆ digitSupport Q D m := by
  have hstep : ∀ j : ℕ, digitSupport Q D j ⊆ digitSupport Q D (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      simp only [digitSupport_zero, Finset.mem_singleton] at hx
      subst hx
      simpa using h0
    | succ j ih =>
      exact expandSupport_mono ih
  exact monotone_nat_of_le_succ hstep hkm

/-- For a digit set `(Q, D)`, `n ∈ expandSupport Q D S` holds iff its canonical quotient
`hD.quotOf n` lies in `S`. -/
theorem mem_expandSupport_iff_quotOf {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D)
    {S : Finset ℤ} {n : ℤ} :
    n ∈ expandSupport Q D S ↔ hD.quotOf n ∈ S := by
  rw [mem_expandSupport_iff]
  constructor
  · rintro ⟨s, hs, d, hd, h⟩
    exact (hD.eq_quotOf_and_digitOf_of_eq hd h).1 ▸ hs
  · intro hq
    exact ⟨hD.quotOf n, hq, hD.digitOf n, hD.digitOf_mem n, hD.mul_quotOf_add_digitOf n⟩

/-- Quotient recurrence for level-`(k + 1)` digit supports: `n ∈ D_{k+1}` iff `hD.quotOf n ∈ D_k`.
-/
theorem mem_digitSupport_succ_iff_quotOf {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D)
    {k : ℕ} {n : ℤ} :
    n ∈ digitSupport Q D (k + 1) ↔ hD.quotOf n ∈ digitSupport Q D k := by
  rw [digitSupport_succ, mem_expandSupport_iff_quotOf hD]

/-- Inflation under a digit set multiplies finite support cardinality by `D.card`. -/
theorem card_expandSupport {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) (S : Finset ℤ) :
    (expandSupport Q D S).card = S.card * D.card := by
  rw [expandSupport_def, Finset.card_image_of_injOn, Finset.card_product]
  intro p₁ hp₁ p₂ hp₂ heq
  simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
  dsimp only at heq
  have h₁ := hD.eq_quotOf_and_digitOf_of_eq hp₁.2 heq
  rw [hD.quotOf_mul_add hp₂.2, hD.digitOf_mul_add hp₂.2] at h₁
  exact Prod.ext h₁.1 h₁.2

/-- Level-`k` digit support of a digit set `(Q, D)` has exact cardinality `Q.natAbs ^ k`. -/
theorem card_digitSupport {Q : ℤ} {D : Finset ℤ} (hD : IsDigitSet Q D) (k : ℕ) :
    (digitSupport Q D k).card = Q.natAbs ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [digitSupport_succ, card_expandSupport hD, ih, hD.card_eq, pow_succ]

private lemma exists_three_pow_eq_two_mul_add_one (n : ℕ) : ∃ m : ℕ, 3 ^ n = 2 * m + 1 := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨m, hm⟩
    exact ⟨3 * m + 1, by rw [pow_succ, hm]; omega⟩

private lemma three_pow_sub_one_div_two_mul_two (n : ℕ) :
    2 * (((3 : ℤ) ^ n - 1) / 2) + 1 = (3 : ℤ) ^ n := by
  obtain ⟨m, hm⟩ := exists_three_pow_eq_two_mul_add_one n
  have hmZ : (3 : ℤ) ^ n = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  omega

private lemma three_pow_sub_one_div_two_succ (n : ℕ) :
    ((3 : ℤ) ^ (n + 1) - 1) / 2 = 3 * (((3 : ℤ) ^ n - 1) / 2) + 1 := by
  have h := three_pow_sub_one_div_two_mul_two n
  rw [pow_succ']
  omega

private lemma two_mul_add_one_le_three_pow (n : ℕ) : 2 * (n : ℤ) + 1 ≤ (3 : ℤ) ^ (n + 1) := by
  have hnat : 2 * n + 1 ≤ 3 ^ (n + 1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      calc
        2 * (n + 1) + 1 ≤ 3 * (2 * n + 1) := by omega
        _ ≤ 3 * 3 ^ (n + 1) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (n + 2) := (pow_succ' 3 (n + 1)).symm
  exact_mod_cast hnat

/-- Explicit support of the standard binary digit set `(2, {0, 1})` at level `k`:
`digitSupport 2 {0, 1} k = Finset.Ico 0 (2 ^ k)`. -/
theorem digitSupport_two_zero_one (k : ℕ) :
    digitSupport 2 ({0, 1} : Finset ℤ) k = Finset.Ico 0 ((2 : ℤ) ^ k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [digitSupport_succ, ih]
    ext n
    simp only [mem_expandSupport_iff, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    rw [pow_succ']
    constructor
    · rintro ⟨s, ⟨hs₀, hs₁⟩, d, rfl | rfl, rfl⟩ <;> omega
    · rintro ⟨hn₀, hn₁⟩
      refine ⟨n / 2, ⟨by omega, by omega⟩, n % 2, by omega, by omega⟩

/-- Explicit support of the balanced ternary digit set `(3, {-1, 0, 1})` at level `k`:
`digitSupport 3 {-1, 0, 1} k = Finset.Icc (-((3 ^ k - 1) / 2)) ((3 ^ k - 1) / 2)`. -/
theorem digitSupport_three_neg_one_zero_one (k : ℕ) :
    digitSupport 3 ({-1, 0, 1} : Finset ℤ) k =
      Finset.Icc (-(((3 : ℤ) ^ k - 1) / 2)) (((3 : ℤ) ^ k - 1) / 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [digitSupport_succ, ih, three_pow_sub_one_div_two_succ]
    ext n
    simp only [mem_expandSupport_iff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s, ⟨hs₀, hs₁⟩, d, rfl | rfl | rfl, rfl⟩ <;> omega
    · rintro ⟨hn₀, hn₁⟩
      refine ⟨(n + 1) / 3, ⟨by omega, by omega⟩, (n + 1) % 3 - 1, ?_, by omega⟩
      have hrem : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
      rcases hrem with h0 | h1 | h2 <;> omega

end DigitSupport

/-! ### 3. Digit substitutions, single-valued patches, and prolongable limit sequences -/

section DigitSubstitution

/-- A constant-shape **digit substitution** on expansion constant `Q : ℤ`, finite digit set
`D : Finset ℤ`, and symbol alphabet `α`, assigning to each symbol `a : α` and digit `d ∈ D` the
symbol placed at relative offset `d`. -/
@[ext]
structure DigitSubstitution (Q : ℤ) (D : Finset ℤ) (α : Type*) where
  /-- Replacement symbol placed at digit offset `d ∈ D` when inflating symbol `a : α`. -/
  rule : α → {d : ℤ // d ∈ D} → α

/-- Convenience evaluation of `S : DigitSubstitution Q D α` at an integer `d` accompanied by a
membership proof `hd : d ∈ D`. -/
@[expose] def DigitSubstitution.ruleAt {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (a : α) (d : ℤ) (hd : d ∈ D) : α := S.rule a ⟨d, hd⟩

/-- Evaluation formula for `DigitSubstitution.ruleAt`. -/
@[grind =] theorem DigitSubstitution.ruleAt_apply {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (a : α) (d : ℤ) (hd : d ∈ D) :
    S.ruleAt a d hd = S.rule a ⟨d, hd⟩ := rfl

/-- A finite set of located symbols `P : Finset (ℤ × α)` is a **single-valued patch** if at most
one symbol is assigned to each integer coordinate `n : ℤ`. -/
@[expose] def IsSingleValuedPatch {α : Type*} (P : Finset (ℤ × α)) : Prop :=
  ∀ n a b, (n, a) ∈ P → (n, b) ∈ P → a = b

/-- Definitional expansion of `IsSingleValuedPatch`. -/
theorem isSingleValuedPatch_def {α : Type*} (P : Finset (ℤ × α)) :
    IsSingleValuedPatch P = ∀ n a b, (n, a) ∈ P → (n, b) ∈ P → a = b := rfl

/-- Characterization of `IsSingleValuedPatch P`. -/
theorem isSingleValuedPatch_iff {α : Type*} {P : Finset (ℤ × α)} :
    IsSingleValuedPatch P ↔ ∀ n a b, (n, a) ∈ P → (n, b) ∈ P → a = b := Iff.rfl

/-- Every singleton located symbol `{(n, c)}` forms a single-valued patch. -/
theorem isSingleValuedPatch_singleton {α : Type*} (n : ℤ) (c : α) :
    IsSingleValuedPatch ({(n, c)} : Finset (ℤ × α)) := by
  intro m a b ha hb
  simp only [Finset.mem_singleton, Prod.mk.injEq] at ha hb
  exact ha.2.trans hb.2.symm

section DecidablePatch

variable {Q : ℤ} {D : Finset ℤ} {α : Type*} [DecidableEq α]

/-- Located-symbol image `S(ℓ, c) = {(Q * ℓ + d, S.rule c d) | d ∈ D}` of a single located symbol
`(ℓ, c)` under `S : DigitSubstitution Q D α`. -/
@[expose] def DigitSubstitution.atomImage (S : DigitSubstitution Q D α) (ℓ : ℤ) (c : α) :
    Finset (ℤ × α) :=
  D.attach.image fun d ↦ (Q * ℓ + d.1, S.rule c d)

/-- Definitional expansion of `DigitSubstitution.atomImage`. -/
theorem DigitSubstitution.atomImage_def (S : DigitSubstitution Q D α) (ℓ : ℤ) (c : α) :
    S.atomImage ℓ c = D.attach.image fun d ↦ (Q * ℓ + d.1, S.rule c d) := rfl

/-- Membership characterization for `DigitSubstitution.atomImage`. -/
theorem DigitSubstitution.mem_atomImage_iff (S : DigitSubstitution Q D α)
    (ℓ : ℤ) (c : α) {p : ℤ × α} :
    p ∈ S.atomImage ℓ c ↔ ∃ (d : ℤ) (hd : d ∈ D), Q * ℓ + d = p.1 ∧ S.rule c ⟨d, hd⟩ = p.2 := by
  rcases p with ⟨n, a⟩; simp [DigitSubstitution.atomImage, Prod.ext_iff]

/-- First-coordinate projection of `S.atomImage ℓ c` equals `expandSupport Q D {ℓ}`. -/
theorem DigitSubstitution.image_fst_atomImage (S : DigitSubstitution Q D α) (ℓ : ℤ) (c : α) :
    (S.atomImage ℓ c).image Prod.fst = expandSupport Q D {ℓ} := by
  ext n
  simp only [Finset.mem_image, DigitSubstitution.mem_atomImage_iff, mem_expandSupport_iff,
    Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨⟨m, a⟩, ⟨d, hd, rfl, rfl⟩, rfl⟩; exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩; exact ⟨(Q * ℓ + d, S.rule c ⟨d, hd⟩), ⟨d, hd, rfl, rfl⟩, rfl⟩

/-- Every atom image `S.atomImage ℓ c` is single-valued. -/
theorem DigitSubstitution.isSingleValuedPatch_atomImage (S : DigitSubstitution Q D α)
    (ℓ : ℤ) (c : α) : IsSingleValuedPatch (S.atomImage ℓ c) := by
  intro n a b ha hb
  rcases (S.mem_atomImage_iff ℓ c).mp ha with ⟨d₁, hd₁, hn₁, rfl⟩
  rcases (S.mem_atomImage_iff ℓ c).mp hb with ⟨d₂, hd₂, hn₂, rfl⟩
  have hd : d₁ = d₂ := add_left_cancel (hn₁.trans hn₂.symm)
  subst hd; rfl

/-- Patch inflation `S(P) = ⋃_{(ℓ, c) ∈ P} S(ℓ, c)` of a finite located-symbol set `P`. -/
@[expose] def DigitSubstitution.expandPatch (S : DigitSubstitution Q D α) (P : Finset (ℤ × α)) :
    Finset (ℤ × α) := P.biUnion fun p ↦ S.atomImage p.1 p.2

/-- Definitional expansion of `DigitSubstitution.expandPatch`. -/
theorem DigitSubstitution.expandPatch_def (S : DigitSubstitution Q D α) (P : Finset (ℤ × α)) :
    S.expandPatch P = P.biUnion fun p ↦ S.atomImage p.1 p.2 := rfl

/-- Membership characterization for `DigitSubstitution.expandPatch`. -/
theorem DigitSubstitution.mem_expandPatch_iff (S : DigitSubstitution Q D α)
    (P : Finset (ℤ × α)) {q : ℤ × α} :
    q ∈ S.expandPatch P ↔ ∃ p ∈ P, q ∈ S.atomImage p.1 p.2 := by
  simp [DigitSubstitution.expandPatch]

/-- Iterated level-`k` **supertile patch** `S^k(0, c)` starting from `{(0, c)}`. -/
@[expose] def DigitSubstitution.supertilePatch (S : DigitSubstitution Q D α) (c : α) :
    ℕ → Finset (ℤ × α)
  | 0 => {(0, c)}
  | k + 1 => S.expandPatch (S.supertilePatch c k)

/-- Level-`0` supertile patch equals `{(0, c)}`. -/
@[simp, grind =] theorem DigitSubstitution.supertilePatch_zero (S : DigitSubstitution Q D α)
    (c : α) : S.supertilePatch c 0 = {(0, c)} := rfl

/-- Recursive step for level-`(k + 1)` supertile patch. -/
@[simp, grind =] theorem DigitSubstitution.supertilePatch_succ (S : DigitSubstitution Q D α)
    (c : α) (k : ℕ) : S.supertilePatch c (k + 1) = S.expandPatch (S.supertilePatch c k) := rfl

/-- First-coordinate projection of `S.expandPatch P` equals `expandSupport Q D (P.image Prod.fst)`.
-/
theorem DigitSubstitution.image_fst_expandPatch (S : DigitSubstitution Q D α)
    (P : Finset (ℤ × α)) :
    (S.expandPatch P).image Prod.fst = expandSupport Q D (P.image Prod.fst) := by
  ext n
  simp only [Finset.mem_image, DigitSubstitution.mem_expandPatch_iff,
    DigitSubstitution.mem_atomImage_iff, mem_expandSupport_iff]
  constructor
  · rintro ⟨⟨m, a⟩, ⟨⟨ℓ, c⟩, hp, d, hd, rfl, rfl⟩, rfl⟩
    exact ⟨ℓ, ⟨(ℓ, c), hp, rfl⟩, d, hd, rfl⟩
  · rintro ⟨ℓ, ⟨⟨ℓ', c⟩, hp, rfl⟩, d, hd, rfl⟩
    exact ⟨(Q * ℓ' + d, S.rule c ⟨d, hd⟩), ⟨(ℓ', c), hp, d, hd, rfl, rfl⟩, rfl⟩

/-- First-coordinate projection of `S.supertilePatch c k` is `digitSupport Q D k`. -/
@[simp, grind =] theorem DigitSubstitution.image_fst_supertilePatch (S : DigitSubstitution Q D α)
    (c : α) (k : ℕ) : (S.supertilePatch c k).image Prod.fst = digitSupport Q D k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [DigitSubstitution.supertilePatch_succ, DigitSubstitution.image_fst_expandPatch, ih,
      digitSupport_succ]

/-- For a digit set `(Q, D)`, inflating any single-valued patch preserves single-valuedness. -/
theorem DigitSubstitution.isSingleValuedPatch_expandPatch (S : DigitSubstitution Q D α)
    (hD : IsDigitSet Q D) {P : Finset (ℤ × α)} (hP : IsSingleValuedPatch P) :
    IsSingleValuedPatch (S.expandPatch P) := by
  intro n a b ha hb
  simp only [DigitSubstitution.mem_expandPatch_iff, DigitSubstitution.mem_atomImage_iff,
    Prod.exists] at ha hb
  rcases ha with ⟨ℓ₁, c₁, hp₁, d₁, hd₁, hn₁, rfl⟩
  rcases hb with ⟨ℓ₂, c₂, hp₂, d₂, hd₂, hn₂, rfl⟩
  have h₁ := hD.eq_quotOf_and_digitOf_of_eq hd₁ hn₁
  have h₂ := hD.eq_quotOf_and_digitOf_of_eq hd₂ hn₂
  have hℓ : ℓ₁ = ℓ₂ := h₁.1.trans h₂.1.symm
  have hd : d₁ = d₂ := h₁.2.trans h₂.2.symm
  subst hℓ hd
  have hc : c₁ = c₂ := hP ℓ₁ c₁ c₂ hp₁ hp₂
  subst hc; rfl

/-- Every level-`k` supertile patch `S.supertilePatch c k` of a digit substitution over a digit set
`(Q, D)` is single-valued. -/
theorem DigitSubstitution.isSingleValuedPatch_supertilePatch (S : DigitSubstitution Q D α)
    (hD : IsDigitSet Q D) (c : α) (k : ℕ) : IsSingleValuedPatch (S.supertilePatch c k) := by
  induction k with
  | zero => exact isSingleValuedPatch_singleton 0 c
  | succ k ih => exact S.isSingleValuedPatch_expandPatch hD ih

/-- Every level-`k` supertile patch over a digit set `(Q, D)` has cardinality `Q.natAbs ^ k`. -/
theorem DigitSubstitution.card_supertilePatch (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D)
    (c : α) (k : ℕ) : (S.supertilePatch c k).card = Q.natAbs ^ k := by
  have hsv := S.isSingleValuedPatch_supertilePatch hD c k
  have hinj : Set.InjOn Prod.fst (S.supertilePatch c k : Set (ℤ × α)) := by
    rintro ⟨n₁, a₁⟩ h₁ ⟨n₂, a₂⟩ h₂ (rfl : n₁ = n₂)
    exact Prod.ext rfl (hsv n₁ a₁ a₂ h₁ h₂)
  rw [← Finset.card_image_of_injOn hinj, S.image_fst_supertilePatch, card_digitSupport hD]

end DecidablePatch

/-- Functional evaluation of the level-`k` supertile starting from `c : α` at coordinate `n : ℤ`
via canonical `(Q, D)`-quotient and digit recursion (requiring no `DecidableEq α`). -/
@[expose] noncomputable def DigitSubstitution.supertileAt {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) (c : α) : ℕ → ℤ → α
  | 0, _ => c
  | k + 1, n =>
    S.rule (S.supertileAt hD c k (hD.quotOf n)) ⟨hD.digitOf n, hD.digitOf_mem n⟩

/-- Level-`0` functional supertile evaluation returns the seed symbol `c`. -/
@[simp, grind =] theorem DigitSubstitution.supertileAt_zero {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) (c : α) (n : ℤ) :
    S.supertileAt hD c 0 n = c := rfl

/-- Recursive step for functional supertile evaluation `DigitSubstitution.supertileAt`. -/
theorem DigitSubstitution.supertileAt_succ {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) (c : α) (k : ℕ) (n : ℤ) :
    S.supertileAt hD c (k + 1) n =
      S.rule (S.supertileAt hD c k (hD.quotOf n)) ⟨hD.digitOf n, hD.digitOf_mem n⟩ := rfl

/-- Self-similarity evaluation identity for `supertileAt` at `Q * m + d.1`. -/
@[simp, grind =] theorem DigitSubstitution.supertileAt_succ_mul_add {Q : ℤ} {D : Finset ℤ}
    {α : Type*} (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) (c : α) (k : ℕ) (m : ℤ)
    (d : {d : ℤ // d ∈ D}) :
    S.supertileAt hD c (k + 1) (Q * m + d.1) = S.rule (S.supertileAt hD c k m) d := by
  rw [DigitSubstitution.supertileAt_succ]
  have hq : hD.quotOf (Q * m + d.1) = m := hD.quotOf_mul_add d.2
  have hd : (⟨hD.digitOf (Q * m + d.1), hD.digitOf_mem (Q * m + d.1)⟩ : {x : ℤ // x ∈ D}) = d :=
    Subtype.ext (hD.digitOf_mul_add d.2)
  rw [hq, hd]

/-- Self-similarity evaluation identity for `supertileAt` with explicit membership proof `hd`. -/
theorem DigitSubstitution.supertileAt_succ_mul_add_of_mem {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) (c : α) (k : ℕ) (m d : ℤ) (hd : d ∈ D) :
    S.supertileAt hD c (k + 1) (Q * m + d) = S.rule (S.supertileAt hD c k m) ⟨d, hd⟩ :=
  S.supertileAt_succ_mul_add hD c k m ⟨d, hd⟩

/-- Equivalence between set-based supertile patches `supertilePatch` and functional evaluation
`supertileAt`: `(n, a) ∈ S.supertilePatch c k` iff `n ∈ digitSupport Q D k` and
`S.supertileAt hD c k n = a`. -/
@[grind =] theorem DigitSubstitution.mem_supertilePatch_iff {Q : ℤ} {D : Finset ℤ}
    {α : Type*} [DecidableEq α] (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) (c : α)
    (k : ℕ) (n : ℤ) (a : α) :
    (n, a) ∈ S.supertilePatch c k ↔ n ∈ digitSupport Q D k ∧ S.supertileAt hD c k n = a := by
  induction k generalizing n a with
  | zero => simp [eq_comm]
  | succ k ih =>
    rw [DigitSubstitution.supertilePatch_succ, DigitSubstitution.mem_expandPatch_iff,
      mem_digitSupport_succ_iff_quotOf hD, DigitSubstitution.supertileAt_succ]
    simp only [DigitSubstitution.mem_atomImage_iff, Prod.exists]
    constructor
    · rintro ⟨ℓ, b, hℓb, d, hd, hn, rfl⟩
      rw [ih] at hℓb
      rcases hD.eq_quotOf_and_digitOf_of_eq hd hn with ⟨rfl, hd_eq⟩
      exact ⟨hℓb.1, by rw [hℓb.2]; congr 1; exact Subtype.ext hd_eq.symm⟩
    · rintro ⟨hq, rfl⟩
      exact ⟨hD.quotOf n, S.supertileAt hD c k (hD.quotOf n), (ih _ _).mpr ⟨hq, rfl⟩,
        hD.digitOf n, hD.digitOf_mem n, hD.mul_quotOf_add_digitOf n, rfl⟩

/-- A digit substitution `S` with `0 ∈ D` is **prolongable** at seed symbol `a₀ : α` if inflating
`a₀` places `a₀` at relative offset `0`. -/
@[expose] def DigitSubstitution.IsProlongableAt {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (h0 : (0 : ℤ) ∈ D) (a₀ : α) : Prop :=
  S.rule a₀ ⟨0, h0⟩ = a₀

/-- Definitional expansion of `DigitSubstitution.IsProlongableAt`. -/
theorem DigitSubstitution.isProlongableAt_def {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (h0 : (0 : ℤ) ∈ D) (a₀ : α) :
    S.IsProlongableAt h0 a₀ = (S.rule a₀ ⟨0, h0⟩ = a₀) := rfl

/-- Characterization of `DigitSubstitution.IsProlongableAt`. -/
@[simp, grind =] theorem DigitSubstitution.isProlongableAt_iff {Q : ℤ} {D : Finset ℤ} {α : Type*}
    {S : DigitSubstitution Q D α} {h0 : (0 : ℤ) ∈ D} {a₀ : α} :
    S.IsProlongableAt h0 a₀ ↔ S.rule a₀ ⟨0, h0⟩ = a₀ := Iff.rfl

/-- If `S` is prolongable at `a₀`, then every level-`k` supertile has `a₀` at coordinate `0`. -/
theorem DigitSubstitution.IsProlongableAt.supertileAt_zero_right {Q : ℤ} {D : Finset ℤ}
    {α : Type*} {S : DigitSubstitution Q D α} (hD : IsDigitSet Q D) {h0 : (0 : ℤ) ∈ D} {a₀ : α}
    (hP : S.IsProlongableAt h0 a₀) (k : ℕ) : S.supertileAt hD a₀ k 0 = a₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmul : Q * 0 + (⟨0, h0⟩ : {d : ℤ // d ∈ D}).1 = 0 := by simp
    rw [← hmul, S.supertileAt_succ_mul_add hD a₀ k 0 ⟨0, h0⟩, ih, hP]

/-- **Supertile stabilization**: if `S` is prolongable at `a₀`, then for all `k ≤ m` and every
coordinate `n ∈ digitSupport Q D k`, `S.supertileAt hD a₀ m n = S.supertileAt hD a₀ k n`. -/
theorem DigitSubstitution.supertileAt_eq_of_mem_digitSupport {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) {h0 : (0 : ℤ) ∈ D} {a₀ : α}
    (hP : S.IsProlongableAt h0 a₀) {k m : ℕ} (hkm : k ≤ m) {n : ℤ}
    (hn : n ∈ digitSupport Q D k) : S.supertileAt hD a₀ m n = S.supertileAt hD a₀ k n := by
  induction k generalizing m n with
  | zero =>
    simp only [digitSupport_zero, Finset.mem_singleton] at hn; subst hn
    rw [hP.supertileAt_zero_right hD m, DigitSubstitution.supertileAt_zero]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [DigitSubstitution.supertileAt_succ, DigitSubstitution.supertileAt_succ,
        ih (by omega) ((mem_digitSupport_succ_iff_quotOf hD).mp hn)]

/-- Prolongable supertile patches form an increasing chain `S^k(0, a₀) ⊆ S^m(0, a₀)` for `k ≤ m`.
-/
theorem DigitSubstitution.supertilePatch_mono {Q : ℤ} {D : Finset ℤ} {α : Type*}
    [DecidableEq α] (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) {h0 : (0 : ℤ) ∈ D}
    {a₀ : α} (hP : S.IsProlongableAt h0 a₀) {k m : ℕ} (hkm : k ≤ m) :
    S.supertilePatch a₀ k ⊆ S.supertilePatch a₀ m := by
  rintro ⟨n, a⟩ hna
  rw [S.mem_supertilePatch_iff hD] at hna ⊢
  exact ⟨digitSupport_mono h0 hkm hna.1,
    (S.supertileAt_eq_of_mem_digitSupport hD hP hkm hna.1).trans hna.2⟩

/-- `(Q, D)` **covers the discrete ray** starting at `n₀ : ℤ` if every integer `n₀ + i` (`i : ℕ`)
eventually belongs to `digitSupport Q D k` for some level `k : ℕ`. -/
@[expose] def CoversRayFrom (Q : ℤ) (D : Finset ℤ) (n₀ : ℤ) : Prop :=
  ∀ i : ℕ, ∃ k : ℕ, n₀ + (i : ℤ) ∈ digitSupport Q D k

/-- Definitional expansion of `CoversRayFrom`. -/
theorem coversRayFrom_def (Q : ℤ) (D : Finset ℤ) (n₀ : ℤ) :
    CoversRayFrom Q D n₀ = ∀ i : ℕ, ∃ k : ℕ, n₀ + (i : ℤ) ∈ digitSupport Q D k := rfl

/-- Characterization of `CoversRayFrom Q D n₀`. -/
theorem coversRayFrom_iff {Q : ℤ} {D : Finset ℤ} {n₀ : ℤ} :
    CoversRayFrom Q D n₀ ↔ ∀ i : ℕ, ∃ k : ℕ, n₀ + (i : ℤ) ∈ digitSupport Q D k := Iff.rfl

/-- Canonical one-sided infinite **substitution limit sequence** starting from integer offset `n₀`
generated by `S` from seed `a₀`. -/
@[expose] noncomputable def DigitSubstitution.limitSeqFrom {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) (a₀ : α) (n₀ : ℤ)
    (hcov : CoversRayFrom Q D n₀) (i : ℕ) : α :=
  S.supertileAt hD a₀ (Nat.find (hcov i)) (n₀ + (i : ℤ))

/-- Definitional expansion of `DigitSubstitution.limitSeqFrom`. -/
theorem DigitSubstitution.limitSeqFrom_def {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) (a₀ : α) (n₀ : ℤ)
    (hcov : CoversRayFrom Q D n₀) (i : ℕ) :
    S.limitSeqFrom hD a₀ n₀ hcov i =
      S.supertileAt hD a₀ (Nat.find (hcov i)) (n₀ + (i : ℤ)) := rfl

/-- Level-independence of `limitSeqFrom`: when `S` is prolongable at `a₀`, `limitSeqFrom` agrees
with `S.supertileAt hD a₀ k (n₀ + i)` at *any* level `k` whose support contains `n₀ + i`. -/
theorem DigitSubstitution.limitSeqFrom_eq_supertileAt {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) {h0 : (0 : ℤ) ∈ D} {a₀ : α}
    (hP : S.IsProlongableAt h0 a₀) {n₀ : ℤ} (hcov : CoversRayFrom Q D n₀) {i k : ℕ}
    (hk : n₀ + (i : ℤ) ∈ digitSupport Q D k) :
    S.limitSeqFrom hD a₀ n₀ hcov i = S.supertileAt hD a₀ k (n₀ + (i : ℤ)) := by
  rw [DigitSubstitution.limitSeqFrom_def]
  exact (S.supertileAt_eq_of_mem_digitSupport hD hP
    (Nat.find_min' (hcov i) hk) (Nat.find_spec (hcov i))).symm

/-- Self-similarity equation for `limitSeqFrom`: whenever `Q * (n₀ + i) + d = n₀ + j` with
`d ∈ D`, the `j`-th entry of the limit sequence equals `S.rule (ω i) ⟨d, hd⟩`. -/
theorem DigitSubstitution.limitSeqFrom_mul_add {Q : ℤ} {D : Finset ℤ} {α : Type*}
    (S : DigitSubstitution Q D α) (hD : IsDigitSet Q D) {h0 : (0 : ℤ) ∈ D} {a₀ : α}
    (hP : S.IsProlongableAt h0 a₀) {n₀ : ℤ} (hcov : CoversRayFrom Q D n₀)
    {i j : ℕ} {d : ℤ} (hd : d ∈ D)
    (hij : Q * (n₀ + (i : ℤ)) + d = n₀ + (j : ℤ)) :
    S.limitSeqFrom hD a₀ n₀ hcov j =
      S.rule (S.limitSeqFrom hD a₀ n₀ hcov i) ⟨d, hd⟩ := by
  obtain ⟨k, hk⟩ := hcov i
  have hkj : n₀ + (j : ℤ) ∈ digitSupport Q D (k + 1) := by
    rw [← hij, digitSupport_succ]
    exact mul_add_mem_expandSupport hk hd
  rw [S.limitSeqFrom_eq_supertileAt hD hP hcov hkj, ← hij,
    S.supertileAt_succ_mul_add_of_mem hD a₀ k (n₀ + (i : ℤ)) d hd,
    S.limitSeqFrom_eq_supertileAt hD hP hcov hk]

end DigitSubstitution

/-! ### 4. Central patches and the Central Patch Lemma for `(3, {-1, 0, 4})` -/

section CentralPatch

/-- Every finite integer set `S : Finset ℤ` misses at least one natural offset from `n₀`. -/
theorem exists_add_nat_notMem (n₀ : ℤ) (S : Finset ℤ) : ∃ m : ℕ, n₀ + (m : ℤ) ∉ S := by
  by_contra h; push Not at h
  let T : Finset ℤ := (Finset.range (S.card + 1)).image fun m : ℕ ↦ n₀ + (m : ℤ)
  have hsub : T ⊆ S := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact h m
  have hinj : Function.Injective (fun m : ℕ ↦ n₀ + (m : ℤ)) := fun m₁ m₂ hm ↦ by
    dsimp only at hm; omega
  have hcardT : T.card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hle : T.card ≤ S.card := Finset.card_le_card hsub
  omega

/-- Length `min {m : ℕ | n₀ + m ∉ S}` of the maximal gapless run of consecutive integers in `S`
starting at `n₀`. -/
@[expose] noncomputable def centralPatchLength (n₀ : ℤ) (S : Finset ℤ) : ℕ :=
  Nat.find (exists_add_nat_notMem n₀ S)

/-- Maximal gapless interval `Finset.Ico n₀ (n₀ + centralPatchLength n₀ S)` of consecutive integers
in `S` starting at `n₀`. -/
@[expose] noncomputable def centralPatchFrom (n₀ : ℤ) (S : Finset ℤ) : Finset ℤ :=
  Finset.Ico n₀ (n₀ + (centralPatchLength n₀ S : ℤ))

/-- Definitional expansion of `centralPatchFrom`. -/
theorem centralPatchFrom_def (n₀ : ℤ) (S : Finset ℤ) :
    centralPatchFrom n₀ S = Finset.Ico n₀ (n₀ + (centralPatchLength n₀ S : ℤ)) := rfl

/-- Every offset `m < centralPatchLength n₀ S` satisfies `n₀ + m ∈ S`. -/
theorem add_mem_of_lt_centralPatchLength {n₀ : ℤ} {S : Finset ℤ} {m : ℕ}
    (hm : m < centralPatchLength n₀ S) : n₀ + (m : ℤ) ∈ S := by
  rw [centralPatchLength] at hm
  exact Decidable.of_not_not (Nat.find_min (exists_add_nat_notMem n₀ S) hm)

/-- First gap right of the central patch: `n₀ + centralPatchLength n₀ S ∉ S`. -/
theorem add_centralPatchLength_not_mem (n₀ : ℤ) (S : Finset ℤ) :
    n₀ + (centralPatchLength n₀ S : ℤ) ∉ S := by
  rw [centralPatchLength]; exact Nat.find_spec (exists_add_nat_notMem n₀ S)

/-- Exact characterization of `centralPatchLength n₀ S = L`. -/
theorem centralPatchLength_eq_iff {n₀ : ℤ} {S : Finset ℤ} {L : ℕ} :
    centralPatchLength n₀ S = L ↔ (∀ m < L, n₀ + (m : ℤ) ∈ S) ∧ n₀ + (L : ℤ) ∉ S := by
  rw [centralPatchLength, Nat.find_eq_iff]
  exact ⟨fun ⟨hnot, hmin⟩ ↦ ⟨fun m hm ↦ Decidable.of_not_not (hmin m hm), hnot⟩,
    fun ⟨hall, hnot⟩ ↦ ⟨hnot, fun m hm hmem ↦ hmem (hall m hm)⟩⟩

/-- `centralPatchFrom n₀ S` is always a subset of `S`. -/
theorem centralPatchFrom_subset (n₀ : ℤ) (S : Finset ℤ) : centralPatchFrom n₀ S ⊆ S := by
  intro x hx; rw [centralPatchFrom_def, Finset.mem_Ico] at hx
  have hmem := add_mem_of_lt_centralPatchLength (show (x - n₀).toNat < centralPatchLength n₀ S
    by omega)
  rwa [show n₀ + ((x - n₀).toNat : ℤ) = x by omega] at hmem

/-- Cardinality of `centralPatchFrom n₀ S` equals `centralPatchLength n₀ S`. -/
@[simp, grind =] theorem card_centralPatchFrom (n₀ : ℤ) (S : Finset ℤ) :
    (centralPatchFrom n₀ S).card = centralPatchLength n₀ S := by
  rw [centralPatchFrom_def, Int.card_Ico]; omega

/-- Canonical characterization of a nonempty central patch `Finset.Icc n₀ b` (`n₀ ≤ b`):
`centralPatchFrom n₀ S = Finset.Icc n₀ b` holds iff `Finset.Icc n₀ b ⊆ S` and `b + 1 ∉ S`. -/
theorem centralPatchFrom_eq_Icc_iff {n₀ b : ℤ} {S : Finset ℤ} (hle : n₀ ≤ b) :
    centralPatchFrom n₀ S = Finset.Icc n₀ b ↔ Finset.Icc n₀ b ⊆ S ∧ b + 1 ∉ S := by
  have hIco : Finset.Ico n₀ (b + 1) = Finset.Icc n₀ b := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  constructor
  · intro heq
    have hc := congrArg Finset.card heq
    rw [card_centralPatchFrom, Int.card_Icc] at hc
    have hlen : n₀ + (centralPatchLength n₀ S : ℤ) = b + 1 := by rw [hc]; omega
    exact ⟨heq ▸ centralPatchFrom_subset n₀ S, hlen ▸ add_centralPatchLength_not_mem n₀ S⟩
  · rintro ⟨hsub, hnot⟩
    have hL : centralPatchLength n₀ S = (b + 1 - n₀).toNat :=
      centralPatchLength_eq_iff.mpr ⟨fun m hm ↦ hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by rwa [show n₀ + ((b + 1 - n₀).toNat : ℤ) = b + 1 by omega]⟩
    rw [centralPatchFrom_def, hL, show n₀ + ((b + 1 - n₀).toNat : ℤ) = b + 1 by omega, hIco]

/-- Consecutive-interval inflation for `(3, {-1, 0, 4})`: if `Finset.Icc a b ⊆ S`, then
`Finset.Icc (3 * a + 2) (3 * b + 1)` lies in `expandSupport 3 {-1, 0, 4} S` (inflating `b - a + 1`
consecutive integers when `a < b` to `3 * (b - a)` consecutive integers). -/
theorem Icc_subset_expandSupport_three_neg_one_zero_four {a b : ℤ} {S : Finset ℤ}
    (hsub : Finset.Icc a b ⊆ S) :
    Finset.Icc (3 * a + 2) (3 * b + 1) ⊆ expandSupport 3 ({-1, 0, 4} : Finset ℤ) S := by
  intro n hn; rw [Finset.mem_Icc] at hn
  let q : ℤ := (n + 1) / 3
  let r : ℤ := (n + 1) % 3
  have hq_mem : q ∈ S := hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hqm1_mem : q - 1 ∈ S := hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0 | hr1 | hr2
  · exact (show n = 3 * q + (-1) by omega) ▸ mul_add_mem_expandSupport hq_mem (by decide)
  · exact (show n = 3 * q + 0 by omega) ▸ mul_add_mem_expandSupport hq_mem (by decide)
  · exact (show n = 3 * (q - 1) + 4 by omega) ▸ mul_add_mem_expandSupport hqm1_mem (by decide)

/-- Left-boundary exclusion for `(3, {-1, 0, 4})`: `-2` never belongs to
`digitSupport 3 {-1, 0, 4} k` for any `k : ℕ`. -/
theorem neg_two_notMem_digitSupport_three_neg_one_zero_four (k : ℕ) :
    (-2 : ℤ) ∉ digitSupport 3 ({-1, 0, 4} : Finset ℤ) k := by
  have hD := isDigitSet_three_neg_one_zero_four
  have hq : hD.quotOf (-2) = -2 :=
    (hD.eq_quotOf_and_digitOf_of_eq (d := 4) (by decide) (by omega)).1.symm
  induction k with
  | zero => decide
  | succ k ih => rw [mem_digitSupport_succ_iff_quotOf hD, hq]; exact ih

/-- Simplified right-endpoint form of the **Central Patch Lemma** for `(3, {-1, 0, 4})`: for every
`k ≥ 1`, the gapless central patch of `digitSupport 3 {-1, 0, 4} k` starting at `-1` is
`Finset.Icc (-1) (((3 : ℤ) ^ (k - 1) - 1) / 2)`. -/
theorem centralPatchFrom_three_neg_one_zero_four_eq_Icc {k : ℕ} (hk : 1 ≤ k) :
    centralPatchFrom (-1) (digitSupport 3 ({-1, 0, 4} : Finset ℤ) k) =
      Finset.Icc (-1) (((3 : ℤ) ^ (k - 1) - 1) / 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmain : ∀ j : ℕ,
      Finset.Icc (-1) (((3 : ℤ) ^ j - 1) / 2) ⊆
        digitSupport 3 ({-1, 0, 4} : Finset ℤ) (j + 1) ∧
      ((3 : ℤ) ^ j - 1) / 2 + 1 ∉ digitSupport 3 ({-1, 0, 4} : Finset ℤ) (j + 1) := by
    intro j; induction j with
    | zero => refine ⟨?_, ?_⟩ <;> decide
    | succ j ih =>
      rw [three_pow_sub_one_div_two_succ]
      refine ⟨?_, ?_⟩
      · rw [digitSupport_succ]
        simpa using Icc_subset_expandSupport_three_neg_one_zero_four ih.1
      · have hD := isDigitSet_three_neg_one_zero_four
        rw [mem_digitSupport_succ_iff_quotOf hD,
          (hD.eq_quotOf_and_digitOf_of_eq (q := ((3 : ℤ) ^ j - 1) / 2 + 1) (d := -1)
            (by decide) (by omega)).1.symm]
        exact ih.2
  have hge : (-1 : ℤ) ≤ ((3 : ℤ) ^ j - 1) / 2 := by
    have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ j := by exact_mod_cast Nat.one_le_pow j 3 (by omega)
    omega
  simpa using (centralPatchFrom_eq_Icc_iff hge).mpr (hmain j)

/-- Geometric-sum algebraic identity `3 ^ (k - 1) * 2 - (3 ^ k - 3) / 2 - 2 = (3 ^ (k - 1) - 1) / 2`
for `1 ≤ k`. -/
theorem three_pow_sub_one_mul_two_sub_div_eq {k : ℕ} (hk : 1 ≤ k) :
    (3 : ℤ) ^ (k - 1) * 2 - ((3 : ℤ) ^ k - 3) / 2 - 2 = ((3 : ℤ) ^ (k - 1) - 1) / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := three_pow_sub_one_div_two_mul_two j
  simp only [Nat.add_sub_cancel]
  rw [pow_succ']
  omega

/-- **Central Patch Lemma** for `(Q = 3, D = {-1, 0, 4})`: for every `k ≥ 1`, the central patch of
`digitSupport 3 {-1, 0, 4} k` starting at `-1` is
`Finset.Icc (-1) (3 ^ (k - 1) * 2 - (3 ^ k - 3) / 2 - 2)`. -/
theorem centralPatchFrom_three_neg_one_zero_four {k : ℕ} (hk : 1 ≤ k) :
    centralPatchFrom (-1) (digitSupport 3 ({-1, 0, 4} : Finset ℤ) k) =
      Finset.Icc (-1) ((3 : ℤ) ^ (k - 1) * 2 - ((3 : ℤ) ^ k - 3) / 2 - 2) := by
  rw [three_pow_sub_one_mul_two_sub_div_eq hk, centralPatchFrom_three_neg_one_zero_four_eq_Icc hk]

/-- Closed-form length `(3 ^ (k - 1) + 3) / 2` of the central patch of `digitSupport 3 {-1, 0, 4} k`
for `1 ≤ k`. -/
theorem centralPatchLength_three_neg_one_zero_four {k : ℕ} (hk : 1 ≤ k) :
    centralPatchLength (-1) (digitSupport 3 ({-1, 0, 4} : Finset ℤ) k) =
      (3 ^ (k - 1) + 3) / 2 := by
  rw [← card_centralPatchFrom, centralPatchFrom_three_neg_one_zero_four_eq_Icc hk, Int.card_Icc]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, hm⟩ := exists_three_pow_eq_two_mul_add_one j
  have hmZ : (3 : ℤ) ^ j = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  simp only [Nat.add_sub_cancel]; omega

/-- Integer closed-form length `3 ^ (k - 1) * 2 - (3 ^ k - 3) / 2` of the central patch of
`digitSupport 3 {-1, 0, 4} k` for `1 ≤ k`. -/
theorem centralPatchLength_three_neg_one_zero_four_cast {k : ℕ} (hk : 1 ≤ k) :
    (centralPatchLength (-1) (digitSupport 3 ({-1, 0, 4} : Finset ℤ) k) : ℤ) =
      (3 : ℤ) ^ (k - 1) * 2 - ((3 : ℤ) ^ k - 3) / 2 := by
  rw [centralPatchLength_three_neg_one_zero_four hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, hm⟩ := exists_three_pow_eq_two_mul_add_one j
  have hmZ : (3 : ℤ) ^ j = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  simp only [Nat.add_sub_cancel]
  rw [hm, pow_succ']
  omega

/-- Base value `d_1 = 2` of the central patch length for `{-1, 0, 4}` starting at `-1`. -/
@[simp, grind =] theorem centralPatchLength_neg_one_zero_four :
    centralPatchLength (-1) ({-1, 0, 4} : Finset ℤ) = 2 := by
  have h1 : digitSupport 3 ({-1, 0, 4} : Finset ℤ) 1 = {-1, 0, 4} := digitSupport_one 3 _
  rw [← h1, centralPatchLength_three_neg_one_zero_four (le_refl 1)]
  decide

/-- Base value `d_1 = 2` of the central patch length for `(3, {-1, 0, 4})`. -/
theorem centralPatchLength_three_neg_one_zero_four_one :
    centralPatchLength (-1) (digitSupport 3 ({-1, 0, 4} : Finset ℤ) 1) = 2 := by
  simp

/-- Recurrence `d_{k+1} = 3 * (d_k - 1)` for the central patch length of `(3, {-1, 0, 4})` for
`1 ≤ k`. -/
theorem centralPatchLength_three_neg_one_zero_four_succ {k : ℕ} (hk : 1 ≤ k) :
    centralPatchLength (-1) (digitSupport 3 ({-1, 0, 4} : Finset ℤ) (k + 1)) =
      3 * (centralPatchLength (-1) (digitSupport 3 ({-1, 0, 4} : Finset ℤ) k) - 1) := by
  rw [centralPatchLength_three_neg_one_zero_four (by omega : 1 ≤ k + 1),
    centralPatchLength_three_neg_one_zero_four hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, hm⟩ := exists_three_pow_eq_two_mul_add_one j
  simp only [Nat.add_sub_cancel]
  rw [pow_succ', hm]
  omega

/-- Unbounded growth of central patches: `(3, {-1, 0, 4})` covers the discrete ray starting at
`-1`. -/
theorem coversRayFrom_three_neg_one_zero_four :
    CoversRayFrom 3 ({-1, 0, 4} : Finset ℤ) (-1) := by
  intro i; refine ⟨i + 2, ?_⟩
  have hsub := centralPatchFrom_subset (-1) (digitSupport 3 ({-1, 0, 4} : Finset ℤ) (i + 2))
  rw [centralPatchFrom_three_neg_one_zero_four_eq_Icc (by omega : 1 ≤ i + 2)] at hsub
  apply hsub; rw [Finset.mem_Icc]
  have hpowZ := two_mul_add_one_le_three_pow i
  rw [show i + 2 - 1 = i + 1 by omega]; omega

/-- The standard binary digit set `(2, {0, 1})` covers the discrete ray starting at `0`. -/
theorem coversRayFrom_two_zero_one_zero : CoversRayFrom 2 ({0, 1} : Finset ℤ) 0 := by
  intro i; refine ⟨i + 1, ?_⟩
  rw [digitSupport_two_zero_one, Finset.mem_Ico]
  have hpow : i < 2 ^ (i + 1) := by
    induction i with
    | zero => omega
    | succ i ih =>
      calc
        i + 1 < 2 * i + 2 := by omega
        _ ≤ 2 * 2 ^ (i + 1) := by omega
        _ = 2 ^ (i + 2) := (pow_succ' 2 (i + 1)).symm
  have hpowZ : (i : ℤ) < (2 : ℤ) ^ (i + 1) := by exact_mod_cast hpow
  omega

/-- The balanced ternary digit set `(3, {-1, 0, 1})` covers the discrete ray starting at any integer
offset `n₀ : ℤ`. -/
theorem coversRayFrom_three_neg_one_zero_one (n₀ : ℤ) :
    CoversRayFrom 3 ({-1, 0, 1} : Finset ℤ) n₀ := by
  intro i
  let B : ℕ := (n₀ + (i : ℤ)).natAbs
  refine ⟨B + 1, ?_⟩
  rw [digitSupport_three_neg_one_zero_one, Finset.mem_Icc]
  have hpowZ := two_mul_add_one_le_three_pow B
  have habs : -(B : ℤ) ≤ n₀ + (i : ℤ) ∧ n₀ + (i : ℤ) ≤ (B : ℤ) := by dsimp [B]; omega
  omega

/-- Specialization of ray coverage for `(3, {-1, 0, 1})` at offset `0`. -/
theorem coversRayFrom_three_neg_one_zero_one_zero :
    CoversRayFrom 3 ({-1, 0, 1} : Finset ℤ) 0 :=
  coversRayFrom_three_neg_one_zero_one 0

/- Non-degenerate example: a prolongable gapped digit substitution on `Bool` over `(3, {-1, 0, 4})`
generates a well-defined limit sequence from `-1` satisfying the self-similarity equation. -/
example :
    ∃ S : DigitSubstitution 3 ({-1, 0, 4} : Finset ℤ) Bool,
      S.IsProlongableAt (by decide) false ∧
      S.limitSeqFrom isDigitSet_three_neg_one_zero_four false (-1)
        coversRayFrom_three_neg_one_zero_four 1 = false := by
  let S : DigitSubstitution 3 ({-1, 0, 4} : Finset ℤ) Bool :=
    { rule := fun b d ↦ if d.1 = 0 then b else !b }
  have hP : S.IsProlongableAt (by decide) false := rfl
  refine ⟨S, hP, ?_⟩
  have h0 : (-1 : ℤ) + (1 : ℕ) = 0 := by omega
  have hmem : (-1 : ℤ) + (1 : ℕ) ∈ digitSupport 3 ({-1, 0, 4} : Finset ℤ) 1 := by
    rw [h0, digitSupport_one]
    decide
  rw [S.limitSeqFrom_eq_supertileAt isDigitSet_three_neg_one_zero_four hP
    coversRayFrom_three_neg_one_zero_four hmem, h0]
  exact hP.supertileAt_zero_right isDigitSet_three_neg_one_zero_four 1

end CentralPatch

end PaperLib.Dynamics
