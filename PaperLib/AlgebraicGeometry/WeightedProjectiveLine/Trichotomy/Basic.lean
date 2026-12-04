module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.StringGroup.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Basic

import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.StringGroup.Torsion

/-!
# Orbifold Euler Trichotomy: Predicates, Weight-One Normalization, and Star Cartan Bridge

Foundational layer of `PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy` introducing
the weight-sequence predicates (`IsNormalizedWeight`, `IsDomesticWeight`, `IsTubularWeight`,
`IsWildWeight`), the exhaustive representation trichotomy and its sign equivalences with
`StringGroup.degree p (StringGroup.dualizing p)`, full weight-one normalization (`normalizedLen`,
`normalizedIndexEquiv`, `normalizedWeight`, `StringGroup.normalizedAddEquiv`), and the arm-excess
bridge (`armExcess`, `starArmPrev`, `starIndexNormalizedEquiv`) to `TauCeti.starCartanMatrix`.

## Main declarations

* `AlgebraicGeometry.IsNormalizedWeight`, `AlgebraicGeometry.IsDomesticWeight`,
  `AlgebraicGeometry.IsTubularWeight`, `AlgebraicGeometry.IsWildWeight`,
  `AlgebraicGeometry.trichotomy_of_weight`
* `AlgebraicGeometry.isDomesticWeight_iff_degree_dualizing_neg`,
  `AlgebraicGeometry.isTubularWeight_iff_degree_dualizing_eq_zero`,
  `AlgebraicGeometry.isWildWeight_iff_degree_dualizing_pos`
* `AlgebraicGeometry.normalizedLen`, `AlgebraicGeometry.normalizedIndexEquiv`,
  `AlgebraicGeometry.normalizedWeight`, `AlgebraicGeometry.orbifoldEulerChar_normalizedWeight`,
  `AlgebraicGeometry.lcmWeight_normalizedWeight`,
  `AlgebraicGeometry.StringGroup.normalizedAddEquiv`,
  `AlgebraicGeometry.StringGroup.degree_normalizedAddEquiv`
* `AlgebraicGeometry.armExcess`, `AlgebraicGeometry.card_starIndex_armExcess`,
  `AlgebraicGeometry.starArmPrev`, `AlgebraicGeometry.starIndexNormalizedEquiv`,
  `AlgebraicGeometry.starCartanMatrix_normalizedWeight`,
  `AlgebraicGeometry.isFiniteType_starCartanMatrix_normalizedWeight_iff`
-/

public section

namespace AlgebraicGeometry

/-! ### 1. Normalized weights, representation trichotomy, and weight-one normalization -/

section PredicatesAndNormalization

/-- A weight sequence `p : Fin t → ℕ` is normalized (reduced) if `2 ≤ p i` for every `i : Fin t`. -/
def IsNormalizedWeight {t : ℕ} (p : Fin t → ℕ) : Prop := ∀ i : Fin t, 2 ≤ p i

/-- Definitional unfolding of `IsNormalizedWeight`. -/
theorem isNormalizedWeight_def {t : ℕ} (p : Fin t → ℕ) :
    IsNormalizedWeight p = (∀ i : Fin t, 2 ≤ p i) := by rfl

/-- Characterization of `IsNormalizedWeight p` as `∀ i : Fin t, 2 ≤ p i`. -/
@[grind =] theorem isNormalizedWeight_iff {t : ℕ} {p : Fin t → ℕ} :
    IsNormalizedWeight p ↔ ∀ i : Fin t, 2 ≤ p i := Iff.rfl

/-- Every entry of a normalized weight sequence is positive. -/
theorem IsNormalizedWeight.pos {t : ℕ} {p : Fin t → ℕ} (hp : IsNormalizedWeight p) (i : Fin t) :
    0 < p i := Nat.lt_of_lt_of_le (by decide : 0 < 2) (hp i)

/-- Every empty weight sequence `p : Fin 0 → ℕ` is vacuously normalized. -/
@[simp, grind .] theorem isNormalizedWeight_empty (p : Fin 0 → ℕ) : IsNormalizedWeight p :=
  fun i ↦ i.elim0

/-- `IsNormalizedWeight` is invariant under reindexing by an equivalence `e : Fin t ≃ Fin s`. -/
@[simp, grind =] theorem isNormalizedWeight_comp_equiv {t s : ℕ} (p : Fin s → ℕ)
    (e : Fin t ≃ Fin s) : IsNormalizedWeight (p ∘ e) ↔ IsNormalizedWeight p :=
  ⟨fun h j ↦ by simpa [Function.comp_apply] using h (e.symm j), fun h i ↦ h (e i)⟩

/-- A weight sequence `p : Fin t → ℕ` is domestic if `0 < orbifoldEulerChar p`. -/
def IsDomesticWeight {t : ℕ} (p : Fin t → ℕ) : Prop := 0 < orbifoldEulerChar p

/-- Definitional unfolding of `IsDomesticWeight`. -/
theorem isDomesticWeight_def {t : ℕ} (p : Fin t → ℕ) :
    IsDomesticWeight p = (0 < orbifoldEulerChar p) := by rfl

/-- Characterization of `IsDomesticWeight p` as `0 < orbifoldEulerChar p`. -/
@[simp, grind =] theorem isDomesticWeight_iff {t : ℕ} {p : Fin t → ℕ} :
    IsDomesticWeight p ↔ 0 < orbifoldEulerChar p := Iff.rfl

/-- `IsDomesticWeight` is invariant under reindexing by an equivalence `e : Fin t ≃ Fin s`. -/
theorem isDomesticWeight_comp_equiv {t s : ℕ} (p : Fin s → ℕ) (e : Fin t ≃ Fin s) :
    IsDomesticWeight (p ∘ e) ↔ IsDomesticWeight p := by
  rw [isDomesticWeight_iff, isDomesticWeight_iff, orbifoldEulerChar_comp_equiv]

/-- A weight sequence `p : Fin t → ℕ` is tubular if `orbifoldEulerChar p = 0`. -/
def IsTubularWeight {t : ℕ} (p : Fin t → ℕ) : Prop := orbifoldEulerChar p = 0

/-- Definitional unfolding of `IsTubularWeight`. -/
theorem isTubularWeight_def {t : ℕ} (p : Fin t → ℕ) :
    IsTubularWeight p = (orbifoldEulerChar p = 0) := by rfl

/-- Characterization of `IsTubularWeight p` as `orbifoldEulerChar p = 0`. -/
@[simp, grind =] theorem isTubularWeight_iff {t : ℕ} {p : Fin t → ℕ} :
    IsTubularWeight p ↔ orbifoldEulerChar p = 0 := Iff.rfl

/-- `IsTubularWeight` is invariant under reindexing by an equivalence `e : Fin t ≃ Fin s`. -/
theorem isTubularWeight_comp_equiv {t s : ℕ} (p : Fin s → ℕ) (e : Fin t ≃ Fin s) :
    IsTubularWeight (p ∘ e) ↔ IsTubularWeight p := by
  rw [isTubularWeight_iff, isTubularWeight_iff, orbifoldEulerChar_comp_equiv]

/-- A weight sequence `p : Fin t → ℕ` is wild if `orbifoldEulerChar p < 0`. -/
def IsWildWeight {t : ℕ} (p : Fin t → ℕ) : Prop := orbifoldEulerChar p < 0

/-- Definitional unfolding of `IsWildWeight`. -/
theorem isWildWeight_def {t : ℕ} (p : Fin t → ℕ) :
    IsWildWeight p = (orbifoldEulerChar p < 0) := by rfl

/-- Characterization of `IsWildWeight p` as `orbifoldEulerChar p < 0`. -/
@[simp, grind =] theorem isWildWeight_iff {t : ℕ} {p : Fin t → ℕ} :
    IsWildWeight p ↔ orbifoldEulerChar p < 0 := Iff.rfl

/-- `IsWildWeight` is invariant under reindexing by an equivalence `e : Fin t ≃ Fin s`. -/
theorem isWildWeight_comp_equiv {t s : ℕ} (p : Fin s → ℕ) (e : Fin t ≃ Fin s) :
    IsWildWeight (p ∘ e) ↔ IsWildWeight p := by
  rw [isWildWeight_iff, isWildWeight_iff, orbifoldEulerChar_comp_equiv]

/-- Exhaustive representation trichotomy: every weight sequence is domestic, tubular, or wild. -/
theorem trichotomy_of_weight {t : ℕ} (p : Fin t → ℕ) :
    IsDomesticWeight p ∨ IsTubularWeight p ∨ IsWildWeight p := by
  rcases lt_trichotomy 0 (orbifoldEulerChar p) with hpos | hzero | hneg
  exacts [Or.inl hpos, Or.inr (Or.inl hzero.symm), Or.inr (Or.inr hneg)]

/-- A domestic weight sequence is not tubular. -/
theorem IsDomesticWeight.not_isTubularWeight {t : ℕ} {p : Fin t → ℕ} (h : IsDomesticWeight p) :
    ¬ IsTubularWeight p := fun h0 ↦ h.ne' h0

/-- A domestic weight sequence is not wild. -/
theorem IsDomesticWeight.not_isWildWeight {t : ℕ} {p : Fin t → ℕ} (h : IsDomesticWeight p) :
    ¬ IsWildWeight p := fun hw ↦ (lt_asymm h hw).elim

/-- A tubular weight sequence is not domestic. -/
theorem IsTubularWeight.not_isDomesticWeight {t : ℕ} {p : Fin t → ℕ} (h : IsTubularWeight p) :
    ¬ IsDomesticWeight p := fun hd ↦ hd.ne' h

/-- A tubular weight sequence is not wild. -/
theorem IsTubularWeight.not_isWildWeight {t : ℕ} {p : Fin t → ℕ} (h : IsTubularWeight p) :
    ¬ IsWildWeight p := fun hw ↦ hw.ne h

/-- A wild weight sequence is not domestic. -/
theorem IsWildWeight.not_isDomesticWeight {t : ℕ} {p : Fin t → ℕ} (h : IsWildWeight p) :
    ¬ IsDomesticWeight p := fun hd ↦ (lt_asymm h hd).elim

/-- A wild weight sequence is not tubular. -/
theorem IsWildWeight.not_isTubularWeight {t : ℕ} {p : Fin t → ℕ} (h : IsWildWeight p) :
    ¬ IsTubularWeight p := fun h0 ↦ h.ne h0

/-- For positive weights `0 < p i`, domesticity is equivalent to negative integer degree of
`dualizing p`. -/
theorem isDomesticWeight_iff_degree_dualizing_neg {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    IsDomesticWeight p ↔ StringGroup.degree p (StringGroup.dualizing p) < 0 := by
  rw [isDomesticWeight_iff, StringGroup.degree_dualizing_neg_iff hp]

/-- For positive weights `0 < p i`, tubularity is equivalent to vanishing integer degree of
`dualizing p`. -/
theorem isTubularWeight_iff_degree_dualizing_eq_zero {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    IsTubularWeight p ↔ StringGroup.degree p (StringGroup.dualizing p) = 0 := by
  rw [isTubularWeight_iff, StringGroup.degree_dualizing_eq_zero_iff hp]

/-- For positive weights `0 < p i`, wildness is equivalent to positive integer degree of
`dualizing p`. -/
theorem isWildWeight_iff_degree_dualizing_pos {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    IsWildWeight p ↔ 0 < StringGroup.degree p (StringGroup.dualizing p) := by
  rw [isWildWeight_iff, StringGroup.degree_dualizing_pos_iff hp]

/-- Deleting a weight-one entry preserves domesticity. -/
theorem isDomesticWeight_elimWeightOne {t : ℕ} {p : Fin (t + 1) → ℕ} (k : Fin (t + 1))
    (hk : p k = 1) : IsDomesticWeight (p ∘ k.succAbove) ↔ IsDomesticWeight p := by
  rw [isDomesticWeight_iff, isDomesticWeight_iff,
    StringGroup.orbifoldEulerChar_comp_succAbove_of_eq_one k hk]

/-- Deleting a weight-one entry preserves tubularity. -/
theorem isTubularWeight_elimWeightOne {t : ℕ} {p : Fin (t + 1) → ℕ} (k : Fin (t + 1))
    (hk : p k = 1) : IsTubularWeight (p ∘ k.succAbove) ↔ IsTubularWeight p := by
  rw [isTubularWeight_iff, isTubularWeight_iff,
    StringGroup.orbifoldEulerChar_comp_succAbove_of_eq_one k hk]

/-- Deleting a weight-one entry preserves wildness. -/
theorem isWildWeight_elimWeightOne {t : ℕ} {p : Fin (t + 1) → ℕ} (k : Fin (t + 1))
    (hk : p k = 1) : IsWildWeight (p ∘ k.succAbove) ↔ IsWildWeight p := by
  rw [isWildWeight_iff, isWildWeight_iff,
    StringGroup.orbifoldEulerChar_comp_succAbove_of_eq_one k hk]

/-- Number of entries `i : Fin t` satisfying `2 ≤ p i`. -/
def normalizedLen {t : ℕ} (p : Fin t → ℕ) : ℕ := (Finset.univ.filter fun i : Fin t ↦ 2 ≤ p i).card

/-- Definitional unfolding of `normalizedLen`. -/
theorem normalizedLen_def {t : ℕ} (p : Fin t → ℕ) :
    normalizedLen p = (Finset.univ.filter fun i : Fin t ↦ 2 ≤ p i).card := by rfl

/-- Order-preserving bijection between `Fin (normalizedLen p)` and `{ i : Fin t // 2 ≤ p i }`. -/
def normalizedIndexEquiv {t : ℕ} (p : Fin t → ℕ) :
    Fin (normalizedLen p) ≃ { i : Fin t // 2 ≤ p i } :=
  ((Finset.univ.filter fun i : Fin t ↦ 2 ≤ p i).orderIsoOfFin (normalizedLen_def p).symm).toEquiv
    |>.trans (Equiv.subtypeEquivRight fun i ↦ Finset.mem_filter_univ i)

/-- The normalized weight subsequence $p^{\mathrm{norm}}$ retaining all entries `2 ≤ p i`. -/
def normalizedWeight {t : ℕ} (p : Fin t → ℕ) : Fin (normalizedLen p) → ℕ :=
  fun j ↦ p (normalizedIndexEquiv p j).1

/-- Definitional unfolding of `normalizedWeight`. -/
theorem normalizedWeight_def {t : ℕ} (p : Fin t → ℕ) :
    normalizedWeight p = fun j ↦ p (normalizedIndexEquiv p j).1 := by rfl

/-- Evaluation of `normalizedWeight p` at `j`. -/
@[simp, grind =] theorem normalizedWeight_apply {t : ℕ} (p : Fin t → ℕ)
    (j : Fin (normalizedLen p)) : normalizedWeight p j = p (normalizedIndexEquiv p j).1 := by rfl

/-- The extracted subsequence `normalizedWeight p` is always normalized. -/
@[simp, grind .] theorem isNormalizedWeight_normalizedWeight {t : ℕ} (p : Fin t → ℕ) :
    IsNormalizedWeight (normalizedWeight p) := fun j ↦ (normalizedIndexEquiv p j).2

private lemma sum_normalizedWeight {M : Type*} [AddCommMonoid M] {t : ℕ} (p : Fin t → ℕ)
    (f : Fin t → M) : ∑ j : Fin (normalizedLen p), f (normalizedIndexEquiv p j).1 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ 2 ≤ p i), f i := by
  let e : Fin (normalizedLen p) ≃ { i : Fin t // i ∈ Finset.univ.filter fun i ↦ 2 ≤ p i } :=
    (normalizedIndexEquiv p).trans (Equiv.subtypeEquivRight fun _ ↦ by simp)
  rw [← Finset.sum_attach (Finset.univ.filter fun i : Fin t ↦ 2 ≤ p i) f]
  exact Fintype.sum_equiv e (fun j ↦ f (normalizedIndexEquiv p j).1) (fun x ↦ f x.1) fun _ ↦ rfl

/-- Full weight-one deletion preserves `orbifoldEulerChar` for positive weights. -/
@[simp, grind =] theorem orbifoldEulerChar_normalizedWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) : orbifoldEulerChar (normalizedWeight p) = orbifoldEulerChar p := by
  rw [orbifoldEulerChar_def, orbifoldEulerChar_def]; refine congrArg (2 - ·) ?_
  simp only [normalizedWeight_apply]; rw [sum_normalizedWeight p fun i ↦ 1 - (p i : ℚ)⁻¹]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    have hlt : ¬ 2 ≤ p i := fun h2 ↦ hi ((Finset.mem_filter_univ i).mpr h2)
    simp [show p i = 1 by have := hp i; omega]

/-- Full weight-one deletion preserves `lcmWeight` for positive weights. -/
@[simp, grind =] theorem lcmWeight_normalizedWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) : lcmWeight (normalizedWeight p) = lcmWeight p := by
  refine Nat.dvd_antisymm
    (lcmWeight_dvd_iff.mpr fun j ↦ dvd_lcmWeight p (normalizedIndexEquiv p j).1)
    (lcmWeight_dvd_iff.mpr fun i ↦ ?_)
  by_cases hi : 2 ≤ p i
  · simpa using dvd_lcmWeight (normalizedWeight p) ((normalizedIndexEquiv p).symm ⟨i, hi⟩)
  · rw [show p i = 1 by have := hp i; omega]; exact one_dvd _

/-- For positive weights, `normalizedWeight p` is domestic iff `p` is domestic. -/
theorem isDomesticWeight_normalizedWeight_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    IsDomesticWeight (normalizedWeight p) ↔ IsDomesticWeight p := by
  rw [isDomesticWeight_iff, isDomesticWeight_iff, orbifoldEulerChar_normalizedWeight hp]

/-- For positive weights, `normalizedWeight p` is tubular iff `p` is tubular. -/
theorem isTubularWeight_normalizedWeight_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    IsTubularWeight (normalizedWeight p) ↔ IsTubularWeight p := by
  rw [isTubularWeight_iff, isTubularWeight_iff, orbifoldEulerChar_normalizedWeight hp]

/-- For positive weights, `normalizedWeight p` is wild iff `p` is wild. -/
theorem isWildWeight_normalizedWeight_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    IsWildWeight (normalizedWeight p) ↔ IsWildWeight p := by
  rw [isWildWeight_iff, isWildWeight_iff, orbifoldEulerChar_normalizedWeight hp]

namespace StringGroup

private def toNormalizedHom {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    StringGroup p →+ StringGroup (normalizedWeight p) :=
  lift p (fun i ↦ if hi : 2 ≤ p i then
      gen (normalizedWeight p) ((normalizedIndexEquiv p).symm ⟨i, hi⟩)
    else canonical (normalizedWeight p)) (canonical (normalizedWeight p)) fun i ↦ by
      split_ifs with hi
      · exact (show p i = normalizedWeight p ((normalizedIndexEquiv p).symm ⟨i, hi⟩) by
          rw [normalizedWeight_apply, (normalizedIndexEquiv p).apply_symm_apply]) ▸
          nsmul_gen (normalizedWeight p) _
      · rw [show p i = 1 by have := hp i; omega]; simp

private def fromNormalizedHom {t : ℕ} (p : Fin t → ℕ) :
    StringGroup (normalizedWeight p) →+ StringGroup p :=
  lift (normalizedWeight p) (fun j ↦ gen p (normalizedIndexEquiv p j).1) (canonical p)
    fun j ↦ (normalizedWeight_apply p j).symm ▸ nsmul_gen p (normalizedIndexEquiv p j).1

/-- Group isomorphism $\mathbb{L}(\mathbf{p}) \simeq+ \mathbb{L}(\mathbf{p}^{\mathrm{norm}})$
identifying every weight-one generator with the canonical element. -/
def normalizedAddEquiv {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    StringGroup p ≃+ StringGroup (normalizedWeight p) where
  toFun := toNormalizedHom hp
  invFun := fromNormalizedHom p
  left_inv y := DFunLike.congr_fun (by
    ext i
    · simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, toNormalizedHom, lift_gen]
      split_ifs with hi
      · simp [fromNormalizedHom]
      · have hp1 : p i = 1 := by have := hp i; omega
        simp [fromNormalizedHom, gen_eq_canonical_of_weight_eq_one hp1]
    · simp [toNormalizedHom, fromNormalizedHom] :
      (fromNormalizedHom p).comp (toNormalizedHom hp) = AddMonoidHom.id _) y
  right_inv z := DFunLike.congr_fun (by
    ext j
    · simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, fromNormalizedHom, lift_gen,
        toNormalizedHom]
      split_ifs with hi
      · exact congrArg (gen (normalizedWeight p)) ((normalizedIndexEquiv p).symm_apply_apply j)
      · exact absurd (normalizedIndexEquiv p j).2 hi
    · simp [toNormalizedHom, fromNormalizedHom] :
      (toNormalizedHom hp).comp (fromNormalizedHom p) = AddMonoidHom.id _) z
  map_add' := map_add (toNormalizedHom hp)

/-- `normalizedAddEquiv hp` preserves the canonical element $\vec{c}$. -/
@[simp, grind =] theorem normalizedAddEquiv_canonical {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) : normalizedAddEquiv hp (canonical p) = canonical (normalizedWeight p) := by
  change toNormalizedHom hp (canonical p) = _; simp [toNormalizedHom]

/-- `normalizedAddEquiv hp` sends each arm generator with weight `2 ≤ p i` to the corresponding
normalized arm generator. -/
theorem normalizedAddEquiv_gen_of_two_le {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    {i : Fin t} (hi : 2 ≤ p i) :
    normalizedAddEquiv hp (gen p i) =
      gen (normalizedWeight p) ((normalizedIndexEquiv p).symm ⟨i, hi⟩) := by
  change toNormalizedHom hp (gen p i) = _; simp [toNormalizedHom, hi]

/-- `normalizedAddEquiv hp` sends each weight-one arm generator to the normalized canonical
element. -/
@[grind =] theorem normalizedAddEquiv_gen_of_eq_one {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) {i : Fin t} (hi : p i = 1) :
    normalizedAddEquiv hp (gen p i) = canonical (normalizedWeight p) := by
  rw [gen_eq_canonical_of_weight_eq_one hi, normalizedAddEquiv_canonical hp]

/-- `(normalizedAddEquiv hp).symm` preserves the canonical element $\vec{c}$. -/
@[simp, grind =] theorem normalizedAddEquiv_symm_canonical {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) :
    (normalizedAddEquiv hp).symm (canonical (normalizedWeight p)) = canonical p := by
  change fromNormalizedHom p (canonical (normalizedWeight p)) = _; simp [fromNormalizedHom]

/-- `(normalizedAddEquiv hp).symm` sends each normalized arm generator to the corresponding
generator of `StringGroup p`. -/
@[simp, grind =] theorem normalizedAddEquiv_symm_gen {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (j : Fin (normalizedLen p)) :
    (normalizedAddEquiv hp).symm (gen (normalizedWeight p) j) =
      gen p (normalizedIndexEquiv p j).1 := by
  change fromNormalizedHom p (gen (normalizedWeight p) j) = _; simp [fromNormalizedHom]

/-- `normalizedAddEquiv hp` intertwines the integer weighted degree homomorphisms. -/
@[simp, grind =] theorem degree_normalizedAddEquiv {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (y : StringGroup p) :
    degree (normalizedWeight p) (normalizedAddEquiv hp y) = degree p y := by
  have hhom : (degree (normalizedWeight p)).comp (normalizedAddEquiv hp).toAddMonoidHom =
      degree p := by
    ext i
    · simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
      by_cases hi : 2 ≤ p i
      · rw [normalizedAddEquiv_gen_of_two_le hp hi, degree_gen, degree_gen,
          lcmWeight_normalizedWeight hp, normalizedWeight_apply,
          (normalizedIndexEquiv p).apply_symm_apply]
      · have hp1 : p i = 1 := by have := hp i; omega
        rw [normalizedAddEquiv_gen_of_eq_one hp hp1, degree_canonical, degree_gen,
          lcmWeight_normalizedWeight hp, hp1, Nat.div_one]
    · simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
        normalizedAddEquiv_canonical hp, degree_canonical, lcmWeight_normalizedWeight hp]
  exact DFunLike.congr_fun hhom y

/-- `normalizedAddEquiv` preserves the dualizing element $\vec{\omega}$. -/
@[simp, grind =] theorem normalizedAddEquiv_dualizing {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    normalizedAddEquiv hp (dualizing p) = dualizing (normalizedWeight p) := by
  apply (normalizedAddEquiv hp).symm.injective
  rw [(normalizedAddEquiv hp).symm_apply_apply, dualizing_def, dualizing_def, map_sub, map_zsmul,
    map_sum, normalizedAddEquiv_symm_canonical hp]
  simp only [normalizedAddEquiv_symm_gen hp]
  have hsum : ∑ i : Fin t, gen p i =
      ∑ j : Fin (normalizedLen p), gen p (normalizedIndexEquiv p j).1 +
        ((t - normalizedLen p : ℕ) : ℤ) • canonical p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t ↦ 2 ≤ p i),
      sum_normalizedWeight p (gen p)]; congr 1
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ≤ p i), gen p i = canonical p :=
      fun i hi ↦ gen_eq_canonical_of_weight_eq_one
        (by have := hp i; have := (Finset.mem_filter_univ i).mp hi; omega)
    have hcard : (Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ≤ p i)).card = t - normalizedLen p := by
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin t ↦ 2 ≤ p i)
      rw [Finset.card_univ, Fintype.card_fin, ← normalizedLen_def] at hc; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, natCast_zsmul]
  have hle : normalizedLen p ≤ t := by
    rw [normalizedLen_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin t)
  rw [hsum, Int.ofNat_sub hle, sub_zsmul, sub_zsmul, sub_zsmul]; abel

end StringGroup

end PredicatesAndNormalization

/-! ### 2. Arm excess and star Cartan bridge -/

section StarBridge

/-- The arm excess vector $\ell(\mathbf{p})_i = p_i - 1$ counting branch vertices beyond the hub. -/
def armExcess {t : ℕ} (p : Fin t → ℕ) : Fin t → ℕ := fun i ↦ p i - 1

/-- Definitional unfolding of `armExcess`. -/
theorem armExcess_def {t : ℕ} (p : Fin t → ℕ) : armExcess p = fun i ↦ p i - 1 := by rfl

/-- Entrywise evaluation `armExcess p i = p i - 1`. -/
@[simp, grind =] theorem armExcess_apply {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    armExcess p i = p i - 1 := by rfl

/-- Composition of `armExcess p` with an arbitrary reindexing map `e : α → Fin s`. -/
theorem armExcess_comp {α : Type*} {s : ℕ} (p : Fin s → ℕ) (e : α → Fin s) :
    armExcess p ∘ e = fun a ↦ p (e a) - 1 := by rfl

/-- `armExcess` commutes with reindexing by `e : Fin t → Fin s`. -/
@[simp, grind =] theorem armExcess_comp_fin {t s : ℕ} (p : Fin s → ℕ) (e : Fin t → Fin s) :
    armExcess (p ∘ e) = armExcess p ∘ e := by rfl

/-- Cardinality of `TauCeti.StarIndex (armExcess p)` equals $1 + \sum_{i=0}^{t-1} (p_i - 1)$. -/
theorem card_starIndex_armExcess {t : ℕ} (p : Fin t → ℕ) :
    Fintype.card (TauCeti.StarIndex (armExcess p)) = 1 + ∑ i : Fin t, (p i - 1) := by
  rw [Fintype.card_option, Fintype.card_sigma]; simp only [Fintype.card_fin, armExcess_apply]; omega

/-- Predecessor vertex along arm `i` in `TauCeti.StarIndex (armExcess p)`. -/
def starArmPrev {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (armExcess p i)) :
    TauCeti.StarIndex (armExcess p) :=
  if (s : ℕ) = 0 then none else some ⟨i, ⟨(s : ℕ) - 1, by have := s.isLt; omega⟩⟩

/-- Definitional unfolding of `starArmPrev`. -/
theorem starArmPrev_def {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (armExcess p i)) :
    starArmPrev i s =
      if (s : ℕ) = 0 then none else some ⟨i, ⟨(s : ℕ) - 1, by have := s.isLt; omega⟩⟩ := by rfl

/-- The predecessor of the first branch vertex (`(s : ℕ) = 0`) is the central hub `none`. -/
@[simp, grind =] theorem starArmPrev_of_val_eq_zero {t : ℕ} {p : Fin t → ℕ} (i : Fin t)
    (s : Fin (armExcess p i)) (hs : (s : ℕ) = 0) : starArmPrev i s = none := by
  rw [starArmPrev_def, ite_eq_left hs]

/-- The predecessor of a non-initial branch vertex (`(s : ℕ) ≠ 0`) decrements its step index. -/
theorem starArmPrev_of_val_ne_zero {t : ℕ} {p : Fin t → ℕ} (i : Fin t)
    (s : Fin (armExcess p i)) (hs : (s : ℕ) ≠ 0) :
    starArmPrev i s = some ⟨i, ⟨(s : ℕ) - 1, by have := s.isLt; omega⟩⟩ := by
  rw [starArmPrev_def, ite_eq_right hs]

/-- Canonical bijection identifying the star vertices of `normalizedWeight p` with those of `p`. -/
def starIndexNormalizedEquiv {t : ℕ} (p : Fin t → ℕ) :
    TauCeti.StarIndex (armExcess (normalizedWeight p)) ≃ TauCeti.StarIndex (armExcess p) where
  toFun | none => none | some ⟨j, s⟩ => some ⟨(normalizedIndexEquiv p j).1, Fin.cast (by simp) s⟩
  invFun
    | none => none
    | some ⟨i, s⟩ =>
        let hi : 2 ≤ p i := by have := s.isLt; simp only [armExcess_apply] at this; omega
        let j := (normalizedIndexEquiv p).symm ⟨i, hi⟩
        some ⟨j, Fin.cast (by simp [j]) s⟩
  left_inv
    | none => rfl
    | some ⟨j, _⟩ => by
        dsimp; have hj := (normalizedIndexEquiv p).symm_apply_apply j
        exact congrArg some (Sigma.ext hj (Fin.heq_ext_iff (by simp [hj]) |>.mpr rfl))
  right_inv
    | none => rfl
    | some ⟨i, s⟩ => by
        dsimp; have hi : 2 ≤ p i := by have := s.isLt; simp only [armExcess_apply] at this; omega
        have hj := congrArg Subtype.val ((normalizedIndexEquiv p).apply_symm_apply ⟨i, hi⟩)
        exact congrArg some (Sigma.ext hj (Fin.heq_ext_iff (by simp) |>.mpr rfl))

/-- `starIndexNormalizedEquiv p` fixes the central hub `none`. -/
@[simp, grind =] theorem starIndexNormalizedEquiv_none {t : ℕ} (p : Fin t → ℕ) :
    starIndexNormalizedEquiv p none = none := by rfl

/-- Evaluation of `starIndexNormalizedEquiv p` on a branch vertex `some ⟨j, s⟩`. -/
@[simp, grind =] theorem starIndexNormalizedEquiv_some {t : ℕ} (p : Fin t → ℕ)
    (j : Fin (normalizedLen p)) (s : Fin (armExcess (normalizedWeight p) j)) :
    starIndexNormalizedEquiv p (some ⟨j, s⟩) =
      some ⟨(normalizedIndexEquiv p j).1, Fin.cast (by simp) s⟩ := by rfl

/-- `(starIndexNormalizedEquiv p).symm` fixes the central hub `none`. -/
@[simp, grind =] theorem starIndexNormalizedEquiv_symm_none {t : ℕ} (p : Fin t → ℕ) :
    (starIndexNormalizedEquiv p).symm none = none := by rfl

/-- `starIndexNormalizedEquiv` intertwines the star Cartan matrices of `normalizedWeight p` and
`p`. -/
theorem starCartanMatrix_normalizedWeight {t : ℕ} (p : Fin t → ℕ) :
    TauCeti.starCartanMatrix (armExcess (normalizedWeight p)) =
      (TauCeti.starCartanMatrix (armExcess p)).submatrix
        (starIndexNormalizedEquiv p) (starIndexNormalizedEquiv p) := by
  ext v w; rcases v with _ | ⟨j, s⟩ <;> rcases w with _ | ⟨k, u⟩
  · simp [Matrix.submatrix_apply]
  · simp [Matrix.submatrix_apply]
  · simp [Matrix.submatrix_apply]
  · simp only [Matrix.submatrix_apply, starIndexNormalizedEquiv_some,
      TauCeti.starCartanMatrix_some_some, Fin.val_cast]
    have hinj : (normalizedIndexEquiv p j).1 = (normalizedIndexEquiv p k).1 ↔ j = k :=
      ⟨fun h ↦ (normalizedIndexEquiv p).injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
    simp only [hinj]

/-- `TauCeti.IsFiniteType` of `starCartanMatrix (armExcess p)` is invariant under normalization. -/
theorem isFiniteType_starCartanMatrix_normalizedWeight_iff {t : ℕ} (p : Fin t → ℕ) :
    TauCeti.IsFiniteType (TauCeti.starCartanMatrix (armExcess (normalizedWeight p))) ↔
      TauCeti.IsFiniteType (TauCeti.starCartanMatrix (armExcess p)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [starCartanMatrix_normalizedWeight]
    exact h.submatrix (starIndexNormalizedEquiv p).injective⟩
  have hrev : TauCeti.starCartanMatrix (armExcess p) =
      (TauCeti.starCartanMatrix (armExcess (normalizedWeight p))).submatrix
        (starIndexNormalizedEquiv p).symm (starIndexNormalizedEquiv p).symm := by
    rw [starCartanMatrix_normalizedWeight]; ext v w; simp [Matrix.submatrix_apply]
  rw [hrev]; exact h.submatrix (starIndexNormalizedEquiv p).symm.injective

end StarBridge

end AlgebraicGeometry
