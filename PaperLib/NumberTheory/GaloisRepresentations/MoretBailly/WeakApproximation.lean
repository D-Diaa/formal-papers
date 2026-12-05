module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import TauCeti.Analysis.AbsoluteValue.Equivalence

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Artin–Whaples Weak Approximation and Simultaneous Monic Polynomial Approximation

This module develops Artin–Whaples weak approximation for finite families of pairwise inequivalent
real-valued absolute values on a field, lifts weak approximation to monic polynomials of prescribed
degree, establishes the `q`-adic Eisenstein global irreducibility bridge over `ℚ[X]`, and constructs
concrete multi-place `ℚ` witnesses together with sharpness counterexamples (`√|·|`) and the
converse equivalence characterization.

## Main declarations

- `PlaceFamily`, `rationalDamper`, `PlaceFamily.exists_separating`: bundled pairwise inequivalent
  place families, rational dampers `x ^ m / (1 + x ^ m)`, and place-separating field elements.
- `damperApprox`, `PlaceFamily.weak_approximation`,
  `PlaceFamily.exists_monic_natDegree_coeff_sub_lt`: Artin–Whaples weak approximation and its lift
  to monic degree-`d` polynomials.
- `irreducible_of_padic_eisenstein`,
  `PlaceFamily.exists_irreducible_monic_natDegree_coeff_sub_lt`: `q`-adic Eisenstein irreducibility
  bridge and unconditional local-to-global irreducible monic polynomial approximation in `ℚ[X]`.
- `ratArchimedeanTwoThreePlaceFamily`, `ratArchimedeanThreeFivePlaceFamily`, `sqrtAbs`,
  `sqrtRatAbs`, `not_exists_rat_real_sqrtRatAbs_approx_quarter`,
  `weak_approximation_iff_pairwise_not_isEquiv`: concrete `ℚ` witnesses and sharpness theorems.

## References

- J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Ch. II, §3.
- S. Lang, *Algebra*, Revised Third Edition, Springer, Ch. XII, §1.
- L. Moret-Bailly, *Groupes de Picard et problèmes de Skolem I*, Ann. Sci. Éc. Norm. Supér. (4) 22
  (1989), no. 2, 161–179, §1.
-/

@[expose] public section

open Filter Polynomial
open scoped Topology

namespace NumberTheory.GaloisRepresentations.WeakApproximation

/-! ### 1. Families of Pairwise Inequivalent Places -/

/-- A family of nontrivial, pairwise inequivalent real-valued absolute values on a field `F`,
realized as the subtype of families `v : ι → AbsoluteValue F ℝ` satisfying nontriviality and
pairwise inequivalence. -/
def PlaceFamily (F : Type*) [Field F] (ι : Type*) : Type _ :=
  { v : ι → AbsoluteValue F ℝ //
    (∀ i : ι, (v i).IsNontrivial) ∧ Pairwise fun i j ↦ ¬ (v i).IsEquiv (v j) }

/-- The indexed family of real-valued absolute values underlying a `PlaceFamily`. -/
def PlaceFamily.v {F ι : Type*} [Field F] (S : PlaceFamily F ι) : ι → AbsoluteValue F ℝ := S.1

/-- Constructor bundling `v`, nontriviality, and pairwise inequivalence into a `PlaceFamily`. -/
def PlaceFamily.mk' {F ι : Type*} [Field F] (v : ι → AbsoluteValue F ℝ)
    (hnt : ∀ i : ι, (v i).IsNontrivial)
    (hpair : Pairwise fun i j ↦ ¬ (v i).IsEquiv (v j)) : PlaceFamily F ι := ⟨v, hnt, hpair⟩

@[simp] theorem PlaceFamily.mk'_v {F ι : Type*} [Field F] (v : ι → AbsoluteValue F ℝ)
    (hnt : ∀ i : ι, (v i).IsNontrivial)
    (hpair : Pairwise fun i j ↦ ¬ (v i).IsEquiv (v j)) (i : ι) :
    (PlaceFamily.mk' v hnt hpair).v i = v i := rfl

/-- Extensionality for `PlaceFamily`. -/
theorem PlaceFamily.ext {F ι : Type*} [Field F] {S₁ S₂ : PlaceFamily F ι}
    (h : ∀ i : ι, S₁.v i = S₂.v i) : S₁ = S₂ := Subtype.ext (funext h)

/-- Every absolute value in a `PlaceFamily` is nontrivial. -/
theorem PlaceFamily.nontrivial {F ι : Type*} [Field F] (S : PlaceFamily F ι) (i : ι) :
    (S.v i).IsNontrivial := S.2.1 i

/-- Distinct indices in a `PlaceFamily` give inequivalent absolute values (`Pairwise` form). -/
theorem PlaceFamily.pairwise_not_isEquiv {F ι : Type*} [Field F] (S : PlaceFamily F ι) :
    Pairwise fun i j ↦ ¬ (S.v i).IsEquiv (S.v j) := S.2.2

/-- Distinct indices in a `PlaceFamily` yield inequivalent absolute values. -/
theorem PlaceFamily.not_isEquiv {F ι : Type*} [Field F] (S : PlaceFamily F ι) {i j : ι}
    (hij : i ≠ j) : ¬ (S.v i).IsEquiv (S.v j) := S.pairwise_not_isEquiv hij

/-- Distinct indices in a `PlaceFamily` yield distinct absolute values. -/
theorem PlaceFamily.ne_of_ne {F ι : Type*} [Field F] (S : PlaceFamily F ι) {i j : ι}
    (hij : i ≠ j) : S.v i ≠ S.v j := fun heq ↦
  S.not_isEquiv hij (heq ▸ AbsoluteValue.IsEquiv.refl _)

/-- The assignment of absolute values in a `PlaceFamily` is injective. -/
theorem PlaceFamily.v_injective {F ι : Type*} [Field F] (S : PlaceFamily F ι) :
    Function.Injective S.v := fun _ _ hij ↦
  Classical.byContradiction fun hne ↦ S.ne_of_ne hne hij

/-- Pullback of a `PlaceFamily` along an injective embedding of index types. -/
def PlaceFamily.comap {F ι κ : Type*} [Field F] (S : PlaceFamily F ι) (f : κ ↪ ι) :
    PlaceFamily F κ :=
  PlaceFamily.mk' (fun k ↦ S.v (f k)) (fun k ↦ S.nontrivial (f k))
    (S.pairwise_not_isEquiv.comp_of_injective f.injective)

@[simp] theorem PlaceFamily.comap_v {F ι κ : Type*} [Field F] (S : PlaceFamily F ι) (f : κ ↪ ι)
    (k : κ) : (S.comap f).v k = S.v (f k) := rfl

@[simp] theorem PlaceFamily.comap_refl {F ι : Type*} [Field F] (S : PlaceFamily F ι) :
    S.comap (Function.Embedding.refl ι) = S := PlaceFamily.ext fun _ ↦ rfl

/-- Reindexing of a `PlaceFamily` along an equivalence of index types. -/
def PlaceFamily.reindex {F ι κ : Type*} [Field F] (S : PlaceFamily F ι) (e : κ ≃ ι) :
    PlaceFamily F κ := S.comap e.toEmbedding

@[simp] theorem PlaceFamily.reindex_v {F ι κ : Type*} [Field F] (S : PlaceFamily F ι) (e : κ ≃ ι)
    (k : κ) : (S.reindex e).v k = S.v (e k) := rfl

@[simp] theorem PlaceFamily.reindex_refl {F ι : Type*} [Field F] (S : PlaceFamily F ι) :
    S.reindex (Equiv.refl ι) = S := PlaceFamily.ext fun _ ↦ rfl

/-- Adjoining one nontrivial absolute value inequivalent to `S` gives a `PlaceFamily F (Option ι)`.
-/
def PlaceFamily.adjoin {F ι : Type*} [Field F] (S : PlaceFamily F ι) (w : AbsoluteValue F ℝ)
    (hw : w.IsNontrivial) (hineq : ∀ i : ι, ¬ (S.v i).IsEquiv w) :
    PlaceFamily F (Option ι) :=
  PlaceFamily.mk' (fun | none => w | some i => S.v i)
    (fun | none => hw | some i => S.nontrivial i)
    (fun a b hab ↦ match a, b with
      | none, none => absurd rfl hab
      | none, some j => fun heq ↦ hineq j heq.symm
      | some i, none => hineq i
      | some _, some _ => S.not_isEquiv (fun h ↦ hab (congr_arg some h)))

@[simp] theorem PlaceFamily.adjoin_v_none {F ι : Type*} [Field F] (S : PlaceFamily F ι)
    (w : AbsoluteValue F ℝ) (hw : w.IsNontrivial) (hineq : ∀ i : ι, ¬ (S.v i).IsEquiv w) :
    (S.adjoin w hw hineq).v none = w := rfl

@[simp] theorem PlaceFamily.adjoin_v_some {F ι : Type*} [Field F] (S : PlaceFamily F ι)
    (w : AbsoluteValue F ℝ) (hw : w.IsNontrivial) (hineq : ∀ i : ι, ¬ (S.v i).IsEquiv w)
    (i : ι) : (S.adjoin w hw hineq).v (some i) = S.v i := rfl

/-- Any injective family of standard absolute values on `ℚ` forms a `PlaceFamily ℚ ι`. -/
def PlaceFamily.ofStandardRat {ι : Type*} (v : ι → AbsoluteValue ℚ ℝ)
    (hstd : ∀ i : ι, Rat.AbsoluteValue.IsStandard (v i)) (hinj : Function.Injective v) :
    PlaceFamily ℚ ι :=
  PlaceFamily.mk' v (fun i ↦ (hstd i).isNontrivial)
    (fun _ _ hij heq ↦ hij (hinj ((hstd _).eq_of_isEquiv (hstd _) heq)))

@[simp] theorem PlaceFamily.ofStandardRat_v {ι : Type*} (v : ι → AbsoluteValue ℚ ℝ)
    (hstd : ∀ i : ι, Rat.AbsoluteValue.IsStandard (v i)) (hinj : Function.Injective v) (i : ι) :
    (PlaceFamily.ofStandardRat v hstd hinj).v i = v i := rfl

/-! ### 2. Artin–Whaples Rational Dampers and Place-Separating Elements -/

/-- The Artin–Whaples rational damper `x ^ m / (1 + x ^ m)` on a field `F`. -/
noncomputable def rationalDamper {F : Type*} [Field F] (x : F) (m : ℕ) : F :=
  x ^ m / (1 + x ^ m)

/-- Unfolding identity for `rationalDamper`. -/
theorem rationalDamper_def {F : Type*} [Field F] (x : F) (m : ℕ) :
    rationalDamper x m = x ^ m / (1 + x ^ m) := rfl

@[simp] theorem rationalDamper_zero_right {F : Type*} [Field F] (x : F) :
    rationalDamper x 0 = 1 / (1 + 1) := by simp [rationalDamper]

@[simp] theorem rationalDamper_zero_left {F : Type*} [Field F] {m : ℕ} (hm : m ≠ 0) :
    rationalDamper (0 : F) m = 0 := by simp [rationalDamper, zero_pow hm]

/-- If `v x < 1` and `m ≠ 0`, then `1 + x ^ m ≠ 0` and `1 - v x ^ m ≤ v (1 + x ^ m)`. -/
theorem one_add_pow_ne_zero_of_abv_lt_one {F : Type*} [Field F] (v : AbsoluteValue F ℝ) {x : F}
    (hx : v x < 1) {m : ℕ} (hm : m ≠ 0) :
    1 + x ^ m ≠ 0 ∧ 1 - v x ^ m ≤ v (1 + x ^ m) := by
  have hpow_lt : v x ^ m < 1 := pow_lt_one₀ (v.nonneg x) hx hm
  have htri : v 1 ≤ v (1 + x ^ m) + v (-x ^ m) := by
    have heq : (1 : F) = (1 + x ^ m) + -x ^ m := by ring
    conv_lhs => rw [heq]
    exact v.add_le (1 + x ^ m) (-x ^ m)
  rw [map_one, v.map_neg, map_pow] at htri
  refine ⟨fun hzero ↦ ?_, by linarith⟩
  have hvzero : v (1 + x ^ m) = 0 := by rw [hzero, map_zero]
  linarith

/-- If `1 < v x` and `m ≠ 0`, then `1 + x ^ m ≠ 0` and `v x ^ m - 1 ≤ v (1 + x ^ m)`. -/
theorem one_add_pow_ne_zero_of_one_lt_abv {F : Type*} [Field F] (v : AbsoluteValue F ℝ) {x : F}
    (hx : 1 < v x) {m : ℕ} (hm : m ≠ 0) :
    1 + x ^ m ≠ 0 ∧ v x ^ m - 1 ≤ v (1 + x ^ m) := by
  have hpow_gt : 1 < v x ^ m := one_lt_pow₀ hx hm
  have htri : v (x ^ m) ≤ v (1 + x ^ m) + v (-1) := by
    have heq : x ^ m = (1 + x ^ m) + -1 := by ring
    conv_lhs => rw [heq]
    exact v.add_le (1 + x ^ m) (-1)
  rw [map_pow, v.map_neg, map_one] at htri
  refine ⟨fun hzero ↦ ?_, by linarith⟩
  have hvzero : v (1 + x ^ m) = 0 := by rw [hzero, map_zero]
  linarith

/-- Quantitative upper bound on `v (rationalDamper x m)` when `v x < 1` and `m ≠ 0`. -/
theorem abv_rationalDamper_le_of_lt_one {F : Type*} [Field F] (v : AbsoluteValue F ℝ) {x : F}
    (hx : v x < 1) {m : ℕ} (hm : m ≠ 0) :
    v (rationalDamper x m) ≤ v x ^ m / (1 - v x ^ m) := by
  obtain ⟨_, hden⟩ := one_add_pow_ne_zero_of_abv_lt_one v hx hm
  have hpow_lt : v x ^ m < 1 := pow_lt_one₀ (v.nonneg x) hx hm
  rw [rationalDamper_def, map_div₀, map_pow]
  exact div_le_div_of_nonneg_left (pow_nonneg (v.nonneg x) m) (by linarith) hden

/-- Quantitative upper bound on `v (rationalDamper x m - 1)` when `1 < v x` and `m ≠ 0`. -/
theorem abv_rationalDamper_sub_one_le_of_one_lt {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {x : F} (hx : 1 < v x) {m : ℕ} (hm : m ≠ 0) :
    v (rationalDamper x m - 1) ≤ 1 / (v x ^ m - 1) := by
  obtain ⟨hne, hden⟩ := one_add_pow_ne_zero_of_one_lt_abv v hx hm
  have hpow_gt : 1 < v x ^ m := one_lt_pow₀ hx hm
  have hsub : rationalDamper x m - 1 = (-1 : F) / (1 + x ^ m) := by
    rw [rationalDamper_def]
    field_simp [hne]
    ring
  rw [hsub, map_div₀, v.map_neg, map_one]
  exact div_le_div_of_nonneg_left zero_le_one (by linarith) hden

/-- At any place `v` with `v x < 1`, `v (rationalDamper x m) → 0` as `m → ∞`. -/
theorem tendsto_abv_rationalDamper_zero {F : Type*} [Field F] (v : AbsoluteValue F ℝ) {x : F}
    (hx : v x < 1) :
    Tendsto (fun m ↦ v (rationalDamper x m)) atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg x) hx
  have hquot : Tendsto (fun m : ℕ ↦ v x ^ m / (1 - v x ^ m)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 / (1 - 0) by norm_num]
    exact hpow.div (tendsto_const_nhds.sub hpow) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ v.nonneg _) ?_ hquot
  filter_upwards [eventually_ne_atTop 0] with m hm
  exact abv_rationalDamper_le_of_lt_one v hx hm

/-- At any place `v` with `1 < v x`, `v (rationalDamper x m - 1) → 0` as `m → ∞`. -/
theorem tendsto_abv_rationalDamper_sub_one_zero {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {x : F} (hx : 1 < v x) :
    Tendsto (fun m ↦ v (rationalDamper x m - 1)) atTop (𝓝 0) := by
  have hinv_lt : v x⁻¹ < 1 := map_inv₀ v x ▸ inv_lt_one_of_one_lt₀ hx
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg x⁻¹) hinv_lt
  have hquot : Tendsto (fun m : ℕ ↦ v x⁻¹ ^ m / (1 - v x⁻¹ ^ m)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 / (1 - 0) by norm_num]
    exact hpow.div (tendsto_const_nhds.sub hpow) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ v.nonneg _) ?_ hquot
  filter_upwards [eventually_ne_atTop 0] with m hm
  have h_eq : 1 / (v x ^ m - 1) = v x⁻¹ ^ m / (1 - v x⁻¹ ^ m) := by
    rw [map_inv₀, inv_pow]
    have hpow_ne : v x ^ m ≠ 0 := pow_ne_zero m (zero_lt_one.trans hx).ne'
    field_simp [hpow_ne]
  rw [← h_eq]
  exact abv_rationalDamper_sub_one_le_of_one_lt v hx hm

private theorem tendsto_abv_rationalDamper_one {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {x : F} (hx : 1 < v x) :
    Tendsto (fun m ↦ v (rationalDamper x m)) atTop (𝓝 1) := by
  have hsub := tendsto_abv_rationalDamper_sub_one_zero v hx
  rw [Metric.tendsto_nhds] at hsub ⊢
  intro ε hε
  filter_upwards [hsub ε hε] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (v.nonneg _)] at hm
  rw [Real.dist_eq]
  have htri1 := v.add_le (rationalDamper x m - 1) 1
  rw [sub_add_cancel, map_one] at htri1
  have htri2 := v.add_le (rationalDamper x m) (1 - rationalDamper x m)
  rw [add_sub_cancel, map_one, ← v.map_neg (1 - rationalDamper x m), neg_sub] at htri2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Inductive Place Separation on Finite Sets.** For `i ∉ s`, there exists `x : F` with
`1 < S.v i x` and `S.v j x < 1` for all `j ∈ s` (Lang, *Algebra*, Ch. XII, §1, Lemma 1.2). -/
theorem PlaceFamily.exists_separating_finset {F ι : Type*} [Field F] (S : PlaceFamily F ι) (i : ι)
    (s : Finset ι) (his : i ∉ s) :
    ∃ x : F, 1 < S.v i x ∧ ∀ j ∈ s, S.v j x < 1 := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨x, hx⟩ := (S.nontrivial i).exists_abv_gt_one
    exact ⟨x, hx, fun _ hj ↦ absurd hj (Finset.notMem_empty _)⟩
  | insert k s _ ih =>
    have hik : i ≠ k := fun h ↦ his (h ▸ Finset.mem_insert_self k s)
    obtain ⟨a, hai, has⟩ := ih (fun h ↦ his (Finset.mem_insert_of_mem h))
    obtain ⟨b, hbi, hbk⟩ :=
      AbsoluteValue.exists_one_lt_lt_one_of_not_isEquiv (S.nontrivial i) (S.nontrivial k)
        (S.not_isEquiv hik)
    rcases lt_trichotomy (S.v k a) 1 with hka_lt | hka_eq | hka_gt
    · refine ⟨a, hai, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hka_lt
      · exact has j hjs
    · have hev_s : ∀ j ∈ s, ∀ᶠ m : ℕ in atTop, S.v j (a ^ m * b) < 1 := by
        intro j hj
        have hlim :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one ((S.v j).nonneg a) (has j hj)).mul_const (S.v j b)
        rw [zero_mul] at hlim
        filter_upwards [(tendsto_order.mp hlim).2 1 zero_lt_one] with m hm
        rwa [map_mul, map_pow]
      obtain ⟨m, hm0, hms⟩ :=
        ((eventually_ne_atTop 0).and (Filter.eventually_all_finset s |>.mpr hev_s)).exists
      refine ⟨a ^ m * b, ?_, fun j hj ↦ ?_⟩
      · rw [map_mul, map_pow]
        exact one_lt_mul_of_lt_of_le (one_lt_pow₀ hai hm0) hbi.le
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · rw [map_mul, map_pow, hka_eq, one_pow, one_mul]
          exact hbk
        · exact hms j hjs
    · have hti : Tendsto (fun m : ℕ ↦ S.v i (rationalDamper a m * b)) atTop (𝓝 (S.v i b)) := by
        simpa [map_mul] using (tendsto_abv_rationalDamper_one (S.v i) hai).mul_const (S.v i b)
      have htk : Tendsto (fun m : ℕ ↦ S.v k (rationalDamper a m * b)) atTop (𝓝 (S.v k b)) := by
        simpa [map_mul] using (tendsto_abv_rationalDamper_one (S.v k) hka_gt).mul_const (S.v k b)
      have hev_s : ∀ j ∈ s, ∀ᶠ m : ℕ in atTop, S.v j (rationalDamper a m * b) < 1 := by
        intro j hj
        have hlim :=
          (tendsto_abv_rationalDamper_zero (S.v j) (has j hj)).mul_const (S.v j b)
        rw [zero_mul] at hlim
        filter_upwards [(tendsto_order.mp hlim).2 1 zero_lt_one] with m hm
        rwa [map_mul]
      obtain ⟨m, hmi, hmk, hms⟩ :=
        (((tendsto_order.mp hti).1 1 hbi).and
          (((tendsto_order.mp htk).2 1 hbk).and
            (Filter.eventually_all_finset s |>.mpr hev_s))).exists
      refine ⟨rationalDamper a m * b, hmi, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hmk
      · exact hms j hjs

/-- **Existence of Place-Separating Elements.** In any finite `PlaceFamily F ι`, each place `i`
admits `x : F` with `1 < S.v i x` and `S.v j x < 1` for all `j ≠ i`. -/
theorem PlaceFamily.exists_separating {F ι : Type*} [Field F] [Finite ι] (S : PlaceFamily F ι)
    (i : ι) : ∃ x : F, 1 < S.v i x ∧ ∀ j : ι, j ≠ i → S.v j x < 1 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x, hxi, hxs⟩ :=
    S.exists_separating_finset i (Finset.univ.erase i) (Finset.notMem_erase i _)
  exact ⟨x, hxi, fun j hji ↦ hxs j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)⟩

/-- Multi-place damper convergence for a place-separating element `x` at `i`. -/
theorem PlaceFamily.tendsto_rationalDamper_of_separating {F ι : Type*} [Field F]
    (S : PlaceFamily F ι) {i : ι} {x : F} (hxi : 1 < S.v i x)
    (hxj : ∀ j : ι, j ≠ i → S.v j x < 1) :
    Tendsto (fun m ↦ S.v i (rationalDamper x m - 1)) atTop (𝓝 0) ∧
      ∀ j : ι, j ≠ i → Tendsto (fun m ↦ S.v j (rationalDamper x m)) atTop (𝓝 0) :=
  ⟨tendsto_abv_rationalDamper_sub_one_zero (S.v i) hxi,
    fun j hji ↦ tendsto_abv_rationalDamper_zero (S.v j) (hxj j hji)⟩

/-! ### 3. Full Artin–Whaples Weak Approximation Theorem -/

/-- The Artin–Whaples damper linear combination `∑ j : ι, target j * rationalDamper (sep j) m`. -/
noncomputable def damperApprox {F ι : Type*} [Field F] [Fintype ι] (target sep : ι → F)
    (m : ℕ) : F :=
  ∑ j : ι, target j * rationalDamper (sep j) m

/-- Unfolding identity for `damperApprox`. -/
theorem damperApprox_def {F ι : Type*} [Field F] [Fintype ι] (target sep : ι → F) (m : ℕ) :
    damperApprox target sep m = ∑ j : ι, target j * rationalDamper (sep j) m := rfl

@[simp]
theorem damperApprox_zero_target {F ι : Type*} [Field F] [Fintype ι] (sep : ι → F) (m : ℕ) :
    damperApprox (0 : ι → F) sep m = 0 := by simp [damperApprox]

/-- Simultaneous local convergence of `damperApprox target sep m` to `target i` at every `i : ι`. -/
theorem PlaceFamily.tendsto_damperApprox_sub {F ι : Type*} [Field F] [Fintype ι]
    (S : PlaceFamily F ι) (target sep : ι → F)
    (hsep : ∀ k : ι, 1 < S.v k (sep k) ∧ ∀ j : ι, j ≠ k → S.v j (sep k) < 1) (i : ι) :
    Tendsto (fun m ↦ S.v i (damperApprox target sep m - target i)) atTop (𝓝 0) := by
  classical
  let boundFn : ℕ → ℝ := fun m ↦
    S.v i (target i) * S.v i (rationalDamper (sep i) m - 1) +
      ∑ j ∈ Finset.univ.erase i, S.v i (target j) * S.v i (rationalDamper (sep j) m)
  have hbound_le : ∀ m : ℕ, S.v i (damperApprox target sep m - target i) ≤ boundFn m := by
    intro m
    have hsplit :
        damperApprox target sep m - target i =
          target i * (rationalDamper (sep i) m - 1) +
            ∑ j ∈ Finset.univ.erase i, target j * rationalDamper (sep j) m := by
      rw [damperApprox_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [hsplit]
    refine ((S.v i).add_le _ _).trans ?_
    rw [map_mul]
    refine add_le_add le_rfl (((S.v i).sum_le (Finset.univ.erase i) _).trans ?_)
    exact Finset.sum_le_sum fun j _ ↦ by rw [map_mul]
  have hmain :
      Tendsto (fun m ↦ S.v i (target i) * S.v i (rationalDamper (sep i) m - 1)) atTop (𝓝 0) := by
    simpa using
      (tendsto_abv_rationalDamper_sub_one_zero (S.v i) (hsep i).1).const_mul (S.v i (target i))
  have hterm :
      ∀ j ∈ Finset.univ.erase i,
        Tendsto (fun m ↦ S.v i (target j) * S.v i (rationalDamper (sep j) m)) atTop (𝓝 0) := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simpa using
      (tendsto_abv_rationalDamper_zero (S.v i) ((hsep j).2 i hij)).const_mul (S.v i (target j))
  have hrest :
      Tendsto
        (fun m ↦ ∑ j ∈ Finset.univ.erase i, S.v i (target j) * S.v i (rationalDamper (sep j) m))
        atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ.erase i) hterm
  have hbound_tendsto : Tendsto boundFn atTop (𝓝 0) := by simpa [boundFn] using hmain.add hrest
  exact squeeze_zero (fun m ↦ (S.v i).nonneg _) hbound_le hbound_tendsto

/-- Explicit damper-exponent realization of weak approximation on a `[Fintype ι]` place system. -/
theorem PlaceFamily.exists_damperApprox_sub_lt {F ι : Type*} [Field F] [Fintype ι]
    (S : PlaceFamily F ι) (target sep : ι → F)
    (hsep : ∀ k : ι, 1 < S.v k (sep k) ∧ ∀ j : ι, j ≠ k → S.v j (sep k) < 1)
    (ε : ι → ℝ) (hε : ∀ i : ι, 0 < ε i) :
    ∃ m : ℕ, ∀ i : ι, S.v i (damperApprox target sep m - target i) < ε i :=
  (Filter.eventually_all.mpr fun i ↦
    (tendsto_order.mp (S.tendsto_damperApprox_sub target sep hsep i)).2 (ε i) (hε i)).exists

/-- **Artin–Whaples Weak Approximation Theorem (Heterogeneous Radii).** -/
theorem PlaceFamily.weak_approximation_heterogeneous {F ι : Type*} [Field F] [Finite ι]
    (S : PlaceFamily F ι) (target : ι → F) (ε : ι → ℝ) (hε : ∀ i : ι, 0 < ε i) :
    ∃ x : F, ∀ i : ι, S.v i (x - target i) < ε i := by
  have : Fintype ι := Fintype.ofFinite ι
  choose sep hsep using S.exists_separating
  obtain ⟨m, hm⟩ := S.exists_damperApprox_sub_lt target sep hsep ε hε
  exact ⟨damperApprox target sep m, hm⟩

/-- **Artin–Whaples Weak Approximation Theorem.** -/
theorem PlaceFamily.weak_approximation {F ι : Type*} [Field F] [Finite ι] (S : PlaceFamily F ι)
    (target : ι → F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : F, ∀ i : ι, S.v i (x - target i) < ε :=
  S.weak_approximation_heterogeneous target (fun _ ↦ ε) (fun _ ↦ hε)

/-- Topological density of the diagonal embedding `algebraMap F ((i : ι) → WithAbs (S.v i))`. -/
theorem PlaceFamily.denseRange_algebraMap_pi {F ι : Type*} [Field F] [Finite ι]
    (S : PlaceFamily F ι) :
    DenseRange (algebraMap F ((i : ι) → WithAbs (S.v i))) :=
  AbsoluteValue.denseRange_algebraMap_pi S.nontrivial S.pairwise_not_isEquiv

/-! ### 4. Simultaneous Monic Polynomial Weak Approximation -/

/-- The monic degree-`d` polynomial `X ^ d + ∑ k ∈ Finset.range d, C (c k) * X ^ k`. -/
noncomputable def monicOfCoeffs {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) : Polynomial R :=
  Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (c k) * Polynomial.X ^ k

/-- Unfolding identity for `monicOfCoeffs`. -/
theorem monicOfCoeffs_def {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) :
    monicOfCoeffs d c =
      Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (c k) * Polynomial.X ^ k := rfl

@[simp]
theorem monicOfCoeffs_zero {R : Type*} [Semiring R] (c : ℕ → R) :
    monicOfCoeffs 0 c = 1 := by simp [monicOfCoeffs]

/-- Below degree `d`, the `k`-th coefficient of `monicOfCoeffs d c` is `c k`. -/
theorem monicOfCoeffs_coeff_of_lt {R : Type*} [Semiring R] {d : ℕ} (c : ℕ → R) {k : ℕ}
    (hk : k < d) : (monicOfCoeffs d c).coeff k = c k := by
  rw [monicOfCoeffs_def, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [hk.ne, ↓reduceIte, zero_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range d) k c]
  simp [Finset.mem_range.mpr hk]

/-- At degree `d`, the `d`-th coefficient of `monicOfCoeffs d c` is `1`. -/
theorem monicOfCoeffs_coeff_self {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) :
    (monicOfCoeffs d c).coeff d = 1 := by
  rw [monicOfCoeffs_def, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [↓reduceIte]
  suffices hzero : (∑ j ∈ Finset.range d, (Polynomial.C (c j) * Polynomial.X ^ j).coeff d) = 0 by
    rw [hzero, add_zero]
  exact Finset.sum_eq_zero fun j hj ↦ by simp [coeff_X_pow, (Finset.mem_range.mp hj).ne']

/-- Above degree `d`, all coefficients of `monicOfCoeffs d c` vanish. -/
theorem monicOfCoeffs_coeff_of_gt {R : Type*} [Semiring R] {d : ℕ} (c : ℕ → R) {k : ℕ}
    (hk : d < k) : (monicOfCoeffs d c).coeff k = 0 := by
  rw [monicOfCoeffs_def, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [hk.ne', ↓reduceIte, zero_add]
  exact Finset.sum_eq_zero fun j hj ↦ by
    simp [coeff_X_pow, ((Finset.mem_range.mp hj).trans hk).ne']

/-- Over a nontrivial semiring, `monicOfCoeffs d c` has `natDegree` equal to `d`. -/
theorem monicOfCoeffs_natDegree {R : Type*} [Semiring R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (monicOfCoeffs d c).natDegree = d := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ monicOfCoeffs_coeff_of_gt c hk)
    (le_natDegree_of_ne_zero ?_)
  rw [monicOfCoeffs_coeff_self]
  exact one_ne_zero

/-- Over a nontrivial semiring, `monicOfCoeffs d c` is monic. -/
theorem monicOfCoeffs_monic {R : Type*} [Semiring R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (monicOfCoeffs d c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, monicOfCoeffs_natDegree, monicOfCoeffs_coeff_self]

/-- **Simultaneous Monic Degree-`d` Polynomial Weak Approximation (Lower Coefficients).** -/
theorem PlaceFamily.exists_monic_natDegree_coeff_sub_lt {F ι : Type*} [Field F] [Finite ι]
    (S : PlaceFamily F ι) (d : ℕ) (P_loc : ι → Polynomial F)
    (ε : ι → ℝ) (hε : ∀ i : ι, 0 < ε i) :
    ∃ P : Polynomial F, P.Monic ∧ P.natDegree = d ∧
      ∀ i : ι, ∀ k < d, S.v i (P.coeff k - (P_loc i).coeff k) < ε i := by
  choose c hc using fun k : ℕ ↦
    S.weak_approximation_heterogeneous (fun i ↦ (P_loc i).coeff k) ε hε
  refine ⟨monicOfCoeffs d c, monicOfCoeffs_monic d c, monicOfCoeffs_natDegree d c, fun i k hk ↦ ?_⟩
  rw [monicOfCoeffs_coeff_of_lt c hk]
  exact hc k i

/-- **Simultaneous Monic Degree-`d` Polynomial Weak Approximation (All Coefficients).** -/
theorem PlaceFamily.exists_monic_natDegree_forall_coeff_sub_lt {F ι : Type*} [Field F] [Finite ι]
    (S : PlaceFamily F ι) (d : ℕ) (P_loc : ι → Polynomial F)
    (h_monic : ∀ i : ι, (P_loc i).Monic) (h_deg : ∀ i : ι, (P_loc i).natDegree = d)
    (ε : ι → ℝ) (hε : ∀ i : ι, 0 < ε i) :
    ∃ P : Polynomial F, P.Monic ∧ P.natDegree = d ∧
      ∀ i : ι, ∀ k : ℕ, S.v i (P.coeff k - (P_loc i).coeff k) < ε i := by
  obtain ⟨P, hPm, hPd, hPlt⟩ := S.exists_monic_natDegree_coeff_sub_lt d P_loc ε hε
  refine ⟨P, hPm, hPd, fun i k ↦ ?_⟩
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · exact hPlt i k hlt
  · rw [show P.coeff k = 1 from hPd ▸ hPm.coeff_natDegree,
      show (P_loc i).coeff k = 1 from h_deg i ▸ (h_monic i).coeff_natDegree, sub_self, map_zero]
    exact hε i
  · rw [coeff_eq_zero_of_natDegree_lt (hPd ▸ hgt),
      coeff_eq_zero_of_natDegree_lt (h_deg i ▸ hgt), sub_self, map_zero]
    exact hε i

/-! ### 5. Eisenstein Criterion and Global Irreducibility Bridge over `ℚ[X]` -/

/-- **Integer Eisenstein Global Irreducibility Bridge.** A monic integer polynomial `P_int : ℤ[X]`
of positive degree Eisenstein at prime `q` maps to an irreducible monic polynomial in `ℚ[X]`. -/
theorem irreducible_map_rat_of_int_eisenstein (P_int : Polynomial ℤ) (hmon : P_int.Monic)
    (hd : 0 < P_int.natDegree) {q : ℕ} (hq : q.Prime)
    (hdvd : ∀ k < P_int.natDegree, (q : ℤ) ∣ P_int.coeff k)
    (hndvd : ¬ ((q : ℤ) ^ 2 ∣ P_int.coeff 0)) :
    (P_int.map (Int.castRingHom ℚ)).Monic ∧
      (P_int.map (Int.castRingHom ℚ)).natDegree = P_int.natDegree ∧
      Irreducible (P_int.map (Int.castRingHom ℚ)) := by
  let I : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hprime : I.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hq.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hq)
  have hnotMem : P_int.coeff 0 ∉ I ^ 2 := by
    intro hm
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
    exact hndvd hm
  have heis : P_int.IsEisensteinAt I :=
    hmon.isEisensteinAt_of_mem_of_notMem hprime.ne_top
      (fun hk ↦ Ideal.mem_span_singleton.mpr (hdvd _ hk)) hnotMem
  have hirr_int : Irreducible P_int := heis.irreducible hprime hmon.isPrimitive hd
  exact ⟨hmon.map _, hmon.natDegree_map _,
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hirr_int⟩

private theorem not_dvd_den_of_padic_le_one {q : ℕ} [hq : Fact q.Prime] {r : ℚ}
    (hr : Rat.AbsoluteValue.padic q r ≤ 1) : ¬ (q ∣ r.den) := by
  intro hdvd
  have hnot_dvd_natAbs : ¬ (q ∣ r.num.natAbs) := fun hdvd_num ↦
    hq.out.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hdvd_num hdvd)
  have hnot_dvd_num : ¬ ((q : ℤ) ∣ r.num) := fun h ↦ hnot_dvd_natAbs (Int.natCast_dvd.mp h)
  have hnum_eq : Rat.AbsoluteValue.padic q (r.num : ℚ) = 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast (padicNorm.int_eq_one_iff r.num).mpr hnot_dvd_num
  have hden_lt : Rat.AbsoluteValue.padic q (r.den : ℚ) < 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast (padicNorm.nat_lt_one_iff r.den).mpr hdvd
  have hden_pos : 0 < Rat.AbsoluteValue.padic q (r.den : ℚ) :=
    (Rat.AbsoluteValue.padic q).pos (Nat.cast_ne_zero.mpr r.den_nz)
  have hr_eq : Rat.AbsoluteValue.padic q r = 1 / Rat.AbsoluteValue.padic q (r.den : ℚ) := by
    conv_lhs => rw [← r.num_div_den]
    rw [map_div₀, hnum_eq]
  linarith [(one_lt_div hden_pos).mpr hden_lt]

private theorem padic_eq_padic_num_of_le_one {q : ℕ} [hq : Fact q.Prime] {r : ℚ}
    (hr : Rat.AbsoluteValue.padic q r ≤ 1) :
    Rat.AbsoluteValue.padic q r = Rat.AbsoluteValue.padic q (r.num : ℚ) := by
  have hden_eq : Rat.AbsoluteValue.padic q (r.den : ℚ) = 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast (padicNorm.nat_eq_one_iff r.den).mpr (not_dvd_den_of_padic_le_one hr)
  conv_lhs => rw [← r.num_div_den]
  rw [map_div₀, hden_eq, div_one]

private theorem exists_int_eisenstein_multiple {P : Polynomial ℚ} (hP : P.Monic)
    (hd : 0 < P.natDegree) (q : ℕ) [hq : Fact q.Prime]
    (h_lt : ∀ k < P.natDegree, Rat.AbsoluteValue.padic q (P.coeff k) < 1)
    (h_zero : (q : ℝ)⁻¹ ≤ Rat.AbsoluteValue.padic q (P.coeff 0)) :
    ∃ (M : ℕ) (Q_int : Polynomial ℤ),
      0 < M ∧ ¬ (q ∣ M) ∧ Q_int.natDegree = P.natDegree ∧ Q_int.leadingCoeff = (M : ℤ) ∧
      Q_int.map (Int.castRingHom ℚ) = Polynomial.C (M : ℚ) * P ∧
      (∀ k < P.natDegree, (q : ℤ) ∣ Q_int.coeff k) ∧ ¬ ((q : ℤ) ^ 2 ∣ Q_int.coeff 0) := by
  let M : ℕ := ∏ j ∈ Finset.range P.natDegree, (P.coeff j).den
  have hM_pos : 0 < M := Finset.prod_pos fun j _ ↦ (P.coeff j).den_pos
  have hq_not_dvd_M : ¬ (q ∣ M) := by
    suffices ∀ s : Finset ℕ, (∀ j ∈ s, ¬ (q ∣ (P.coeff j).den)) →
        ¬ (q ∣ ∏ j ∈ s, (P.coeff j).den) from
      this _ fun j hj ↦ not_dvd_den_of_padic_le_one (h_lt j (Finset.mem_range.mp hj)).le
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ hdvd ↦ hq.out.not_dvd_one hdvd
    | insert a s has ih =>
      intro hall hdvd
      rw [Finset.prod_insert has] at hdvd
      rcases hq.out.dvd_mul.mp hdvd with ha | hs
      · exact hall a (Finset.mem_insert_self a s) ha
      · exact ih (fun j hj ↦ hall j (Finset.mem_insert_of_mem hj)) hs
  let aCoeff : ℕ → ℤ := fun k ↦ (P.coeff k).num * ((M / (P.coeff k).den : ℕ) : ℤ)
  have hden_dvd_M : ∀ k : ℕ, (P.coeff k).den ∣ M := fun k ↦ by
    rcases lt_trichotomy k P.natDegree with hlt | heq | hgt
    · exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hlt)
    · simp [heq, hP.coeff_natDegree]
    · simp [coeff_eq_zero_of_natDegree_lt hgt]
  have haCoeff_cast : ∀ k : ℕ, (aCoeff k : ℚ) = (M : ℚ) * P.coeff k := fun k ↦ by
    have hcast_q : (((M / (P.coeff k).den : ℕ) : ℤ) : ℚ) = ((M / (P.coeff k).den : ℕ) : ℚ) :=
      Int.cast_natCast _
    change (((P.coeff k).num * ((M / (P.coeff k).den : ℕ) : ℤ) : ℤ) : ℚ) = (M : ℚ) * P.coeff k
    rw [Int.cast_mul, hcast_q]
    have hmul_rat : ((P.coeff k).den : ℚ) * ((M / (P.coeff k).den : ℕ) : ℚ) = (M : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' (hden_dvd_M k)
    have hden_ne : ((P.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff k).den_nz
    rw [(div_eq_iff hden_ne).mp (P.coeff k).num_div_den, mul_assoc, hmul_rat, mul_comm]
  let Q_int : Polynomial ℤ :=
    ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (aCoeff k) * Polynomial.X ^ k
  have hQ_coeff_le : ∀ {k : ℕ}, k ≤ P.natDegree → Q_int.coeff k = aCoeff k := fun hk ↦ by
    dsimp [Q_int]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (P.natDegree + 1)) _ aCoeff]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  have hQ_coeff_gt : ∀ {k : ℕ}, P.natDegree < k → Q_int.coeff k = 0 := fun hk ↦ by
    dsimp [Q_int]
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [coeff_X_pow, ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hk).ne']
  have haCoeff_d : aCoeff P.natDegree = (M : ℤ) := by simp [aCoeff, hP.coeff_natDegree]
  have hQ_deg : Q_int.natDegree = P.natDegree := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hQ_coeff_gt hk)
      (le_natDegree_of_ne_zero ?_)
    rw [hQ_coeff_le le_rfl, haCoeff_d]
    exact Int.natCast_ne_zero.mpr hM_pos.ne'
  have hQ_lead : Q_int.leadingCoeff = (M : ℤ) := by
    rw [Polynomial.leadingCoeff, hQ_deg, hQ_coeff_le le_rfl, haCoeff_d]
  have hQ_map : Q_int.map (Int.castRingHom ℚ) = Polynomial.C (M : ℚ) * P := by
    ext k
    rw [coeff_map, coeff_C_mul]
    rcases le_or_gt k P.natDegree with hk | hk
    · rw [hQ_coeff_le hk, eq_intCast, haCoeff_cast k]
    · rw [hQ_coeff_gt hk, coeff_eq_zero_of_natDegree_lt hk, mul_zero, map_zero]
  have hQ_dvd_lt : ∀ k < P.natDegree, (q : ℤ) ∣ Q_int.coeff k := fun k hk ↦ by
    rw [hQ_coeff_le hk.le]
    have hnum_lt : Rat.AbsoluteValue.padic q ((P.coeff k).num : ℚ) < 1 :=
      padic_eq_padic_num_of_le_one (h_lt k hk).le ▸ h_lt k hk
    rw [Rat.AbsoluteValue.padic_eq_padicNorm] at hnum_lt
    exact dvd_mul_of_dvd_left
      ((padicNorm.int_lt_one_iff (P.coeff k).num).mp (by exact_mod_cast hnum_lt)) _
  have hQ_ndvd_zero : ¬ ((q : ℤ) ^ 2 ∣ Q_int.coeff 0) := by
    intro hdvd_sq
    rw [hQ_coeff_le (Nat.zero_le _)] at hdvd_sq
    have hnot_dvd_quot : ¬ (q ∣ M / (P.coeff 0).den) := fun hdvd_q ↦
      hq_not_dvd_M (hdvd_q.trans (Nat.div_dvd_of_dvd (hden_dvd_M 0)))
    have hcop : Nat.Coprime (q ^ 2) (M / (P.coeff 0).den) :=
      (hq.out.coprime_iff_not_dvd.mpr hnot_dvd_quot).pow_left 2
    have hdvd_abs : q ^ 2 ∣ (P.coeff 0).num.natAbs * (M / (P.coeff 0).den) := by
      have habs := Int.natCast_dvd.mp (show ((q ^ 2 : ℕ) : ℤ) ∣ aCoeff 0 by
        simpa [Nat.cast_pow] using hdvd_sq)
      rwa [show aCoeff 0 = (P.coeff 0).num * ((M / (P.coeff 0).den : ℕ) : ℤ) from rfl,
        Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hnat_sq : ((q ^ 2 : ℕ) : ℤ) ∣ (P.coeff 0).num :=
      Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right hdvd_abs)
    have hnorm_le : padicNorm q (P.coeff 0).num ≤ (q : ℚ) ^ (-2 : ℤ) :=
      (padicNorm.dvd_iff_norm_le (p := q) (n := 2) (z := (P.coeff 0).num)).mp hnat_sq
    have hnum_ge : (q : ℝ)⁻¹ ≤ Rat.AbsoluteValue.padic q ((P.coeff 0).num : ℚ) := by
      rwa [← padic_eq_padic_num_of_le_one (h_lt 0 hd).le]
    rw [Rat.AbsoluteValue.padic_eq_padicNorm] at hnum_ge
    have hcast_inv : (((q : ℚ)⁻¹ : ℚ) : ℝ) = (q : ℝ)⁻¹ := by
      push_cast
      rfl
    rw [← hcast_inv] at hnum_ge
    have hrat_ge : (q : ℚ)⁻¹ ≤ padicNorm q (P.coeff 0).num := Rat.cast_le.mp hnum_ge
    have hq_gt_one : (1 : ℚ) < q := by exact_mod_cast hq.out.one_lt
    have hq_pos : (0 : ℚ) < q := zero_lt_one.trans hq_gt_one
    have hpow_lt_inv : (q : ℚ) ^ (-2 : ℤ) < (q : ℚ)⁻¹ := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast,
        inv_lt_inv₀ (pow_pos hq_pos 2) hq_pos]
      nlinarith
    linarith
  exact ⟨M, Q_int, hM_pos, hq_not_dvd_M, hQ_deg, hQ_lead, hQ_map, hQ_dvd_lt, hQ_ndvd_zero⟩

/-- **`q`-adic Eisenstein Global Irreducibility Bridge on `ℚ[X]`.** -/
theorem irreducible_of_padic_eisenstein {P : Polynomial ℚ} (hP : P.Monic)
    (hd : 0 < P.natDegree) (q : ℕ) [hq : Fact q.Prime]
    (h_lt : ∀ k < P.natDegree, Rat.AbsoluteValue.padic q (P.coeff k) < 1)
    (h_zero : (q : ℝ)⁻¹ ≤ Rat.AbsoluteValue.padic q (P.coeff 0)) :
    Irreducible P := by
  obtain ⟨M, Q_int, hM_pos, hq_not_dvd_M, hQ_deg, hQ_lead, hQ_map, hQ_dvd_lt, hQ_ndvd_zero⟩ :=
    exists_int_eisenstein_multiple hP hd q h_lt h_zero
  let F_int : Polynomial ℤ := Q_int.primPart
  have hQ_decomp : Q_int = Polynomial.C Q_int.content * F_int := Q_int.eq_C_content_mul_primPart
  have hF_deg : F_int.natDegree = P.natDegree := by rw [natDegree_primPart, hQ_deg]
  have hlead_mul : Q_int.content * F_int.leadingCoeff = (M : ℤ) := by
    have h := congr_arg (fun p : Polynomial ℤ ↦ p.coeff P.natDegree) hQ_decomp
    rw [coeff_C_mul, ← hQ_deg, ← Polynomial.leadingCoeff, hQ_lead, hQ_deg, ← hF_deg,
      ← Polynomial.leadingCoeff] at h
    exact h.symm
  have hq_ndvd_M_int : ¬ ((q : ℤ) ∣ (M : ℤ)) := fun h ↦
    hq_not_dvd_M (Int.natCast_dvd_natCast.mp h)
  have hq_ndvd_content : ¬ ((q : ℤ) ∣ Q_int.content) := fun h ↦
    hq_ndvd_M_int (h.trans ⟨F_int.leadingCoeff, hlead_mul.symm⟩)
  have hq_ndvd_Flead : ¬ ((q : ℤ) ∣ F_int.leadingCoeff) := by
    intro h
    apply hq_ndvd_M_int
    refine h.trans ⟨Q_int.content, ?_⟩
    rw [mul_comm]
    exact hlead_mul.symm
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq.out
  let I : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hprime : I.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hq.out.ne_zero)).mpr hq_int
  have hF_eis : F_int.IsEisensteinAt I := by
    refine ⟨?_, ?_, ?_⟩
    · rwa [Ideal.mem_span_singleton]
    · intro k hk
      rw [Ideal.mem_span_singleton]
      rw [hF_deg] at hk
      have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff k) hQ_decomp
      rw [coeff_C_mul] at hc
      exact (hq_int.dvd_or_dvd (hc ▸ hQ_dvd_lt k hk)).resolve_left hq_ndvd_content
    · intro hm
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
      have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 0) hQ_decomp
      rw [coeff_C_mul] at hc
      exact hQ_ndvd_zero (hc ▸ dvd_mul_of_dvd_right hm Q_int.content)
  have hirr_F : Irreducible F_int :=
    hF_eis.irreducible hprime (isPrimitive_primPart Q_int) (hF_deg ▸ hd)
  have hirr_F_rat : Irreducible (F_int.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (isPrimitive_primPart Q_int)).mp hirr_F
  have hcontent_ne : Q_int.content ≠ 0 := fun h0 ↦
    Int.natCast_ne_zero.mpr hM_pos.ne' (by linarith [h0 ▸ hlead_mul])
  have hM_rat_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  let u : ℚˣ :=
    Units.mk0 ((Q_int.content : ℚ) / (M : ℚ))
      (div_ne_zero (Int.cast_ne_zero.mpr hcontent_ne) hM_rat_ne)
  have hassoc : Associated (F_int.map (Int.castRingHom ℚ)) P := by
    refine ⟨Units.map Polynomial.C.toMonoidHom u, ?_⟩
    ext k
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      mul_comm (F_int.map (Int.castRingHom ℚ)), coeff_C_mul, Units.val_mk0, u]
    have hpoly_eq :
        Polynomial.C (M : ℚ) * P =
          Polynomial.C (Q_int.content : ℚ) * F_int.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [← hQ_map, hQ_decomp]
      rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast]
    have hmap_eq := congr_arg (fun p : Polynomial ℚ ↦ p.coeff k) hpoly_eq
    rw [coeff_C_mul, coeff_C_mul] at hmap_eq
    field_simp [hM_rat_ne]
    linarith
  exact hassoc.irreducible hirr_F_rat

/-- **`q`-adic Open-Ball Irreducibility Bridge.** -/
theorem irreducible_of_padic_approx_X_pow_add_prime {P : Polynomial ℚ} {d : ℕ}
    (hP : P.Monic) (hdeg : P.natDegree = d) (hd : 0 < d) (q : ℕ) [hq : Fact q.Prime]
    (happrox :
      ∀ k < d,
        Rat.AbsoluteValue.padic q
          (P.coeff k - (Polynomial.X ^ d + Polynomial.C (q : ℚ)).coeff k) < (q : ℝ)⁻¹) :
    Irreducible P := by
  have hinv_lt_one : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.out.one_lt)
  have hc0_eq : Rat.AbsoluteValue.padic q (P.coeff 0) = (q : ℝ)⁻¹ := by
    have h0 := happrox 0 hd
    rw [coeff_add, coeff_X_pow] at h0
    simp only [hd.ne, ↓reduceIte, zero_add, coeff_C_zero] at h0
    rw [Rat.AbsoluteValue.padic_eq_padicNorm] at h0 ⊢
    have hcast_inv : (((q : ℚ)⁻¹ : ℚ) : ℝ) = (q : ℝ)⁻¹ := by
      push_cast
      rfl
    rw [← hcast_inv] at h0
    have h0_rat : padicNorm q (P.coeff 0 - (q : ℚ)) < (q : ℚ)⁻¹ := Rat.cast_lt.mp h0
    have hq_norm : padicNorm q (q : ℚ) = (q : ℚ)⁻¹ := padicNorm.padicNorm_p_of_prime
    rw [← hq_norm] at h0_rat
    have hadd : P.coeff 0 = (P.coeff 0 - (q : ℚ)) + (q : ℚ) := by ring
    have hmax :
        padicNorm q (P.coeff 0) =
          max (padicNorm q (P.coeff 0 - (q : ℚ))) (padicNorm q (q : ℚ)) := by
      conv_lhs => rw [hadd]
      exact padicNorm.add_eq_max_of_ne h0_rat.ne
    rw [hmax, max_eq_right h0_rat.le, hq_norm, hcast_inv]
  refine irreducible_of_padic_eisenstein hP (hdeg ▸ hd) q (fun k hk ↦ ?_) hc0_eq.ge
  rw [hdeg] at hk
  rcases eq_or_ne k 0 with rfl | hk0
  · exact hc0_eq ▸ hinv_lt_one
  · have hk_app := happrox k hk
    rw [coeff_add, coeff_X_pow] at hk_app
    simp only [hk.ne, ↓reduceIte, zero_add, coeff_C_of_ne_zero hk0, sub_zero] at hk_app
    exact hk_app.trans hinv_lt_one

/-- Every finite `PlaceFamily ℚ ι` admits an auxiliary prime `q` inequivalent to all its places. -/
theorem PlaceFamily.exists_prime_not_isEquiv {ι : Type*} [Finite ι] (S : PlaceFamily ℚ ι) :
    ∃ (q : ℕ) (hq : q.Prime),
      ∀ i : ι, ¬ (S.v i).IsEquiv (@Rat.AbsoluteValue.padic q ⟨hq⟩) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let badPrime : ι → ℕ := fun i ↦
    if h : ∃ (p : ℕ) (hp : p.Prime), (S.v i).IsEquiv (@Rat.AbsoluteValue.padic p ⟨hp⟩)
    then Classical.choose h
    else 0
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes ((Finset.univ.sup badPrime) + 2)
  refine ⟨q, hq_prime, fun i heq ↦ ?_⟩
  have hex : ∃ (p : ℕ) (hp : p.Prime), (S.v i).IsEquiv (@Rat.AbsoluteValue.padic p ⟨hp⟩) :=
    ⟨q, hq_prime, heq⟩
  have hbad_def : badPrime i = Classical.choose hex := by simp [badPrime, hex]
  obtain ⟨hp_prime, hp_eq⟩ := Classical.choose_spec hex
  have hstd_p : Rat.AbsoluteValue.IsStandard
      (@Rat.AbsoluteValue.padic (Classical.choose hex) ⟨hp_prime⟩) :=
    @Rat.AbsoluteValue.IsStandard.padic (Classical.choose hex) ⟨hp_prime⟩
  have hstd_q : Rat.AbsoluteValue.IsStandard (@Rat.AbsoluteValue.padic q ⟨hq_prime⟩) :=
    @Rat.AbsoluteValue.IsStandard.padic q ⟨hq_prime⟩
  have habv_eq := hstd_p.eq_of_isEquiv hstd_q (hp_eq.symm.trans heq)
  have hval_eq :
      (@Rat.AbsoluteValue.padic (Classical.choose hex) ⟨hp_prime⟩) (q : ℚ) =
        (@Rat.AbsoluteValue.padic q ⟨hq_prime⟩) (q : ℚ) := by rw [habv_eq]
  have hp_eq_q : Classical.choose hex = q := by
    by_contra hne
    have : Fact (Classical.choose hex).Prime := ⟨hp_prime⟩
    have : Fact q.Prime := ⟨hq_prime⟩
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, Rat.AbsoluteValue.padic_eq_padicNorm,
      padicNorm.padicNorm_p_of_prime, padicNorm.padicNorm_of_prime_of_ne hne] at hval_eq
    have hinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq_prime.one_lt)
    push_cast at hval_eq
    linarith
  have hle_sup : badPrime i ≤ Finset.univ.sup badPrime :=
    Finset.le_sup (f := badPrime) (Finset.mem_univ i)
  rw [hbad_def, hp_eq_q] at hle_sup
  omega

/-- **Auxiliary-Prime Local-to-Global Irreducible Monic Polynomial Approximation.** -/
theorem PlaceFamily.exists_irreducible_monic_rat_of_aux_prime {ι : Type*} [Finite ι]
    (S : PlaceFamily ℚ ι) {d : ℕ} (hd : 0 < d) (P_loc : ι → Polynomial ℚ)
    (h_monic : ∀ i : ι, (P_loc i).Monic) (h_deg : ∀ i : ι, (P_loc i).natDegree = d)
    (ε : ι → ℝ) (hε : ∀ i : ι, 0 < ε i) (q : ℕ) [hq : Fact q.Prime]
    (hineq : ∀ i : ι, ¬ (S.v i).IsEquiv (Rat.AbsoluteValue.padic q)) :
    ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = d ∧ Irreducible P ∧
      ∀ i : ι, ∀ k : ℕ, S.v i (P.coeff k - (P_loc i).coeff k) < ε i := by
  let S_ext : PlaceFamily ℚ (Option ι) :=
    S.adjoin (Rat.AbsoluteValue.padic q) (Rat.AbsoluteValue.IsStandard.padic q).isNontrivial hineq
  let P_ext : Option ι → Polynomial ℚ
    | none => Polynomial.X ^ d + Polynomial.C (q : ℚ)
    | some i => P_loc i
  let ε_ext : Option ι → ℝ
    | none => (q : ℝ)⁻¹
    | some i => ε i
  have hε_ext_pos : ∀ o : Option ι, 0 < ε_ext o
    | none => inv_pos.mpr (by exact_mod_cast hq.out.pos)
    | some i => hε i
  obtain ⟨P, hPmon, hPdeg, hPapp⟩ :=
    S_ext.exists_monic_natDegree_coeff_sub_lt d P_ext ε_ext hε_ext_pos
  have hirr : Irreducible P :=
    irreducible_of_padic_approx_X_pow_add_prime hPmon hPdeg hd q (fun k hk ↦ hPapp none k hk)
  refine ⟨P, hPmon, hPdeg, hirr, fun i k ↦ ?_⟩
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · exact hPapp (some i) k hlt
  · rw [show P.coeff k = 1 from hPdeg ▸ hPmon.coeff_natDegree,
      show (P_loc i).coeff k = 1 from h_deg i ▸ (h_monic i).coeff_natDegree, sub_self, map_zero]
    exact hε i
  · rw [coeff_eq_zero_of_natDegree_lt (hPdeg ▸ hgt),
      coeff_eq_zero_of_natDegree_lt (h_deg i ▸ hgt), sub_self, map_zero]
    exact hε i

/-- **Unconditional Global Irreducible Monic Polynomial Weak Approximation over `ℚ[X]`.** -/
theorem PlaceFamily.exists_irreducible_monic_natDegree_coeff_sub_lt {ι : Type*} [Finite ι]
    (S : PlaceFamily ℚ ι) {d : ℕ} (hd : 0 < d) (P_loc : ι → Polynomial ℚ)
    (h_monic : ∀ i : ι, (P_loc i).Monic) (h_deg : ∀ i : ι, (P_loc i).natDegree = d)
    (ε : ι → ℝ) (hε : ∀ i : ι, 0 < ε i) :
    ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = d ∧ Irreducible P ∧
      ∀ i : ι, ∀ k < d, S.v i (P.coeff k - (P_loc i).coeff k) < ε i := by
  obtain ⟨q, hq, hineq⟩ := S.exists_prime_not_isEquiv
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P, hPm, hPd, hPi, hPa⟩ :=
    S.exists_irreducible_monic_rat_of_aux_prime hd P_loc h_monic h_deg ε hε q hineq
  exact ⟨P, hPm, hPd, hPi, fun i k _ ↦ hPa i k⟩

/-! ### 6. Concrete Multi-Place `ℚ` Witnesses and Sharpness Counterexamples -/

/-- The archimedean absolute value on `ℚ` is distinct from every `p`-adic absolute value. -/
theorem real_ne_padic (p : ℕ) [Fact p.Prime] :
    Rat.AbsoluteValue.real ≠ Rat.AbsoluteValue.padic p := fun heq ↦
  Rat.AbsoluteValue.not_real_isEquiv_padic p (heq ▸ AbsoluteValue.IsEquiv.refl _)

/-- Distinct primes `p ≠ q` determine distinct `p`-adic absolute values on `ℚ`. -/
theorem padic_ne_padic {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p ≠ q) :
    Rat.AbsoluteValue.padic p ≠ Rat.AbsoluteValue.padic q := by
  intro heq
  have hval : Rat.AbsoluteValue.padic p (p : ℚ) = Rat.AbsoluteValue.padic q (p : ℚ) :=
    congr_arg (fun f : AbsoluteValue ℚ ℝ ↦ f (p : ℚ)) heq
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, Rat.AbsoluteValue.padic_eq_padicNorm,
    padicNorm.padicNorm_p_of_prime, padicNorm.padicNorm_of_prime_of_ne hne.symm] at hval
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  push_cast at hval
  linarith

/-- The triple of standard places `(∞, 2, 3)` on `ℚ`. -/
noncomputable def ratTripleVal : Fin 3 → AbsoluteValue ℚ ℝ
  | 0 => Rat.AbsoluteValue.real
  | 1 => Rat.AbsoluteValue.padic 2
  | 2 => Rat.AbsoluteValue.padic 3

@[simp] theorem ratTripleVal_zero : ratTripleVal 0 = Rat.AbsoluteValue.real := rfl

@[simp] theorem ratTripleVal_one : ratTripleVal 1 = Rat.AbsoluteValue.padic 2 := rfl

@[simp] theorem ratTripleVal_two : ratTripleVal 2 = Rat.AbsoluteValue.padic 3 := rfl

/-- Concrete `PlaceFamily ℚ (Fin 3)` consisting of the places `(∞, 2, 3)` on `ℚ`. -/
noncomputable def ratArchimedeanTwoThreePlaceFamily : PlaceFamily ℚ (Fin 3) :=
  PlaceFamily.ofStandardRat ratTripleVal
    (fun
      | 0 => .real
      | 1 => .padic 2
      | 2 => .padic 3)
    (fun i j h ↦ match i, j with
      | 0, 0 | 1, 1 | 2, 2 => rfl
      | 0, 1 => absurd h (real_ne_padic 2)
      | 0, 2 => absurd h (real_ne_padic 3)
      | 1, 0 => absurd h.symm (real_ne_padic 2)
      | 2, 0 => absurd h.symm (real_ne_padic 3)
      | 1, 2 => absurd h (padic_ne_padic (by decide))
      | 2, 1 => absurd h.symm (padic_ne_padic (by decide)))

/-- The triple of standard places `(∞, 3, 5)` on `ℚ`. -/
noncomputable def ratOddTripleVal : Fin 3 → AbsoluteValue ℚ ℝ
  | 0 => Rat.AbsoluteValue.real
  | 1 => Rat.AbsoluteValue.padic 3
  | 2 => @Rat.AbsoluteValue.padic 5 ⟨by decide⟩

@[simp] theorem ratOddTripleVal_zero : ratOddTripleVal 0 = Rat.AbsoluteValue.real := rfl

@[simp] theorem ratOddTripleVal_one : ratOddTripleVal 1 = Rat.AbsoluteValue.padic 3 := rfl

@[simp] theorem ratOddTripleVal_two :
    ratOddTripleVal 2 = @Rat.AbsoluteValue.padic 5 ⟨by decide⟩ := rfl

/-- Second concrete `PlaceFamily ℚ (Fin 3)` consisting of the places `(∞, 3, 5)` on `ℚ`. -/
noncomputable def ratArchimedeanThreeFivePlaceFamily : PlaceFamily ℚ (Fin 3) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  PlaceFamily.ofStandardRat ratOddTripleVal
    (fun
      | 0 => .real
      | 1 => .padic 3
      | 2 => .padic 5)
    (fun i j h ↦ match i, j with
      | 0, 0 | 1, 1 | 2, 2 => rfl
      | 0, 1 => absurd h (real_ne_padic 3)
      | 0, 2 => absurd h (real_ne_padic 5)
      | 1, 0 => absurd h.symm (real_ne_padic 3)
      | 2, 0 => absurd h.symm (real_ne_padic 5)
      | 1, 2 => absurd h (padic_ne_padic (by decide))
      | 2, 1 => absurd h.symm (padic_ne_padic (by decide)))

private theorem padic_two_three_vals :
    padicNorm 2 (2 : ℚ) = 2⁻¹ ∧ padicNorm 3 (3 : ℚ) = 3⁻¹ ∧
      padicNorm 2 (3 : ℚ) = 1 ∧ padicNorm 3 (2 : ℚ) = 1 :=
  ⟨by simpa only [Nat.cast_ofNat] using (padicNorm.padicNorm_p_of_prime (p := 2)),
    by simpa only [Nat.cast_ofNat] using (padicNorm.padicNorm_p_of_prime (p := 3)),
    by simpa only [Nat.cast_ofNat] using
      (padicNorm.padicNorm_of_prime_of_ne (p := 2) (q := 3) (by decide)),
    by simpa only [Nat.cast_ofNat] using
      (padicNorm.padicNorm_of_prime_of_ne (p := 3) (q := 2) (by decide))⟩

/-- Separating witness `x = 6` at the real place `0` of `ratArchimedeanTwoThreePlaceFamily`. -/
theorem ratArchimedeanTwoThree_sep_zero :
    1 < ratArchimedeanTwoThreePlaceFamily.v 0 6 ∧
      ∀ j : Fin 3, j ≠ 0 → ratArchimedeanTwoThreePlaceFamily.v j 6 < 1 := by
  obtain ⟨h22, h33, h23, h32⟩ := padic_two_three_vals
  have h6 : (6 : ℚ) = 2 * 3 := by norm_num
  refine ⟨by change 1 < Rat.AbsoluteValue.real 6
             rw [Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs]
             norm_num, fun j hj ↦ match j with
    | 0 => absurd rfl hj
    | 1 => by
      change Rat.AbsoluteValue.padic 2 6 < 1
      rw [h6, map_mul, Rat.AbsoluteValue.padic_eq_padicNorm, Rat.AbsoluteValue.padic_eq_padicNorm,
        h22, h23]
      norm_num
    | 2 => by
      change Rat.AbsoluteValue.padic 3 6 < 1
      rw [h6, map_mul, Rat.AbsoluteValue.padic_eq_padicNorm, Rat.AbsoluteValue.padic_eq_padicNorm,
        h32, h33]
      norm_num⟩

/-- Separating witness `x = 3 / 8` at the `2`-adic place `1` of `ratArchimedeanTwoThreePlaceFamily`.
-/
theorem ratArchimedeanTwoThree_sep_one :
    1 < ratArchimedeanTwoThreePlaceFamily.v 1 (3 / 8) ∧
      ∀ j : Fin 3, j ≠ 1 → ratArchimedeanTwoThreePlaceFamily.v j (3 / 8) < 1 := by
  obtain ⟨h22, h33, h23, h32⟩ := padic_two_three_vals
  have h8 : (8 : ℚ) = 2 ^ 3 := by norm_num
  refine ⟨by change 1 < Rat.AbsoluteValue.padic 2 (3 / 8)
             rw [h8, map_div₀, map_pow, Rat.AbsoluteValue.padic_eq_padicNorm,
               Rat.AbsoluteValue.padic_eq_padicNorm, h23, h22]
             norm_num, fun j hj ↦ match j with
    | 0 => by
      change Rat.AbsoluteValue.real (3 / 8) < 1
      rw [Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs]
      norm_num
    | 1 => absurd rfl hj
    | 2 => by
      change Rat.AbsoluteValue.padic 3 (3 / 8) < 1
      rw [h8, map_div₀, map_pow, Rat.AbsoluteValue.padic_eq_padicNorm,
        Rat.AbsoluteValue.padic_eq_padicNorm, h33, h32]
      norm_num⟩

/-- Separating witness `x = 2 / 9` at the `3`-adic place `2` of `ratArchimedeanTwoThreePlaceFamily`.
-/
theorem ratArchimedeanTwoThree_sep_two :
    1 < ratArchimedeanTwoThreePlaceFamily.v 2 (2 / 9) ∧
      ∀ j : Fin 3, j ≠ 2 → ratArchimedeanTwoThreePlaceFamily.v j (2 / 9) < 1 := by
  obtain ⟨h22, h33, h23, h32⟩ := padic_two_three_vals
  have h9 : (9 : ℚ) = 3 ^ 2 := by norm_num
  refine ⟨by change 1 < Rat.AbsoluteValue.padic 3 (2 / 9)
             rw [h9, map_div₀, map_pow, Rat.AbsoluteValue.padic_eq_padicNorm,
               Rat.AbsoluteValue.padic_eq_padicNorm, h32, h33]
             norm_num, fun j hj ↦ match j with
    | 0 => by
      change Rat.AbsoluteValue.real (2 / 9) < 1
      rw [Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs]
      norm_num
    | 1 => by
      change Rat.AbsoluteValue.padic 2 (2 / 9) < 1
      rw [h9, map_div₀, map_pow, Rat.AbsoluteValue.padic_eq_padicNorm,
        Rat.AbsoluteValue.padic_eq_padicNorm, h22, h23]
      norm_num
    | 2 => absurd rfl hj⟩

/-- Concrete unconditional instantiation over `(∞, 2, 3)`: existence of a monic irreducible
quadratic `P ∈ ℚ[X]` within `1 / 100` of `X ^ 2 + 1` at `∞`, `X ^ 2 + X + 2` at `2`, and
`X ^ 2 + 3` at `3`. -/
theorem exists_concrete_rat_irreducible_quadratic_approx :
    ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = 2 ∧ Irreducible P ∧
      (∀ k < 2,
        Rat.AbsoluteValue.real
          (P.coeff k - (Polynomial.X ^ 2 + Polynomial.C (1 : ℚ)).coeff k) < 1 / 100) ∧
      (∀ k < 2,
        Rat.AbsoluteValue.padic 2
          (P.coeff k - (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (2 : ℚ)).coeff k) <
            1 / 100) ∧
      ∀ k < 2,
        Rat.AbsoluteValue.padic 3
          (P.coeff k - (Polynomial.X ^ 2 + Polynomial.C (3 : ℚ)).coeff k) < 1 / 100 := by
  let P_loc : Fin 3 → Polynomial ℚ
    | 0 => monicOfCoeffs 2 (fun k ↦ if k = 0 then 1 else 0)
    | 1 => monicOfCoeffs 2 (fun k ↦ if k = 0 then 2 else 1)
    | 2 => monicOfCoeffs 2 (fun k ↦ if k = 0 then 3 else 0)
  have hmon : ∀ i : Fin 3, (P_loc i).Monic := fun | 0 | 1 | 2 => monicOfCoeffs_monic 2 _
  have hdeg : ∀ i : Fin 3, (P_loc i).natDegree = 2 := fun | 0 | 1 | 2 => monicOfCoeffs_natDegree 2 _
  obtain ⟨P, hPm, hPd, hPi, hPa⟩ :=
    ratArchimedeanTwoThreePlaceFamily.exists_irreducible_monic_natDegree_coeff_sub_lt
      (by decide : 0 < 2) P_loc hmon hdeg (fun _ ↦ 1 / 100) (fun _ ↦ by norm_num)
  have h0_eq : ∀ k < 2, (P_loc 0).coeff k =
      (Polynomial.X ^ 2 + Polynomial.C (1 : ℚ)).coeff k := fun k hk ↦ by
    rw [monicOfCoeffs_coeff_of_lt _ hk]
    interval_cases k
    · simp
    · rw [coeff_add, coeff_X_pow, coeff_C]
      simp
  have h1_eq : ∀ k < 2, (P_loc 1).coeff k =
      (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (2 : ℚ)).coeff k := fun k hk ↦ by
    rw [monicOfCoeffs_coeff_of_lt _ hk]
    interval_cases k
    · simp
    · simp
  have h2_eq : ∀ k < 2, (P_loc 2).coeff k =
      (Polynomial.X ^ 2 + Polynomial.C (3 : ℚ)).coeff k := fun k hk ↦ by
    rw [monicOfCoeffs_coeff_of_lt _ hk]
    interval_cases k
    · simp
    · simp
  exact ⟨P, hPm, hPd, hPi, fun k hk ↦ h0_eq k hk ▸ hPa 0 k hk,
    fun k hk ↦ h1_eq k hk ▸ hPa 1 k hk, fun k hk ↦ h2_eq k hk ▸ hPa 2 k hk⟩

/-- Square-root deformation `x ↦ √(v x)` of any real-valued absolute value `v` on a ring `R`. -/
noncomputable def sqrtAbs {R : Type*} [Ring R] (v : AbsoluteValue R ℝ) : AbsoluteValue R ℝ where
  toFun x := Real.sqrt (v x)
  map_mul' x y := by rw [map_mul, Real.sqrt_mul (v.nonneg x)]
  nonneg' x := Real.sqrt_nonneg (v x)
  eq_zero' x := by rw [Real.sqrt_eq_zero (v.nonneg x), v.eq_zero]
  add_le' x y := by
    refine (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr ?_
    have hsq_x : Real.sqrt (v x) ^ 2 = v x := Real.sq_sqrt (v.nonneg x)
    have hsq_y : Real.sqrt (v y) ^ 2 = v y := Real.sq_sqrt (v.nonneg y)
    have hprod : 0 ≤ 2 * (Real.sqrt (v x) * Real.sqrt (v y)) :=
      mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    nlinarith [v.add_le x y]

/-- Evaluation identity for `sqrtAbs`. -/
theorem sqrtAbs_apply {R : Type*} [Ring R] (v : AbsoluteValue R ℝ) (x : R) :
    sqrtAbs v x = Real.sqrt (v x) := rfl

/-- Concrete deformed archimedean absolute value `x ↦ √|x|` on `ℚ`. -/
noncomputable def sqrtRatAbs : AbsoluteValue ℚ ℝ := sqrtAbs Rat.AbsoluteValue.real

/-- Evaluation identity for `sqrtRatAbs`. -/
theorem sqrtRatAbs_apply (x : ℚ) : sqrtRatAbs x = Real.sqrt |(x : ℝ)| := by
  simp [sqrtRatAbs, sqrtAbs_apply]

/-- Second concrete `sqrtAbs` producer: the square-root `2`-adic absolute value on `ℚ`. -/
noncomputable def sqrtPadicTwoAbs : AbsoluteValue ℚ ℝ := sqrtAbs (Rat.AbsoluteValue.padic 2)

/-- Every real absolute value `v` on a field `F` is equivalent (`IsEquiv`) to `sqrtAbs v`. -/
theorem isEquiv_sqrtAbs {F : Type*} [Field F] (v : AbsoluteValue F ℝ) :
    v.IsEquiv (sqrtAbs v) := by
  rw [AbsoluteValue.isEquiv_iff_exists_rpow_eq]
  exact ⟨1 / 2, by norm_num, funext fun x ↦ by rw [sqrtAbs_apply, Real.sqrt_eq_rpow]⟩

/-- `sqrtAbs v` is nontrivial if and only if `v` is nontrivial. -/
theorem sqrtAbs_isNontrivial_iff {F : Type*} [Field F] (v : AbsoluteValue F ℝ) :
    (sqrtAbs v).IsNontrivial ↔ v.IsNontrivial :=
  (isEquiv_sqrtAbs v).symm.isNontrivial_congr

/-- For every nontrivial absolute value `v` on a field `F`, `v ≠ sqrtAbs v`. -/
theorem ne_sqrtAbs_of_isNontrivial {F : Type*} [Field F] {v : AbsoluteValue F ℝ}
    (hv : v.IsNontrivial) : v ≠ sqrtAbs v := by
  obtain ⟨x, hx0, hx1⟩ := hv
  intro heq
  have hval : v x = Real.sqrt (v x) := congr_arg (fun f : AbsoluteValue F ℝ ↦ f x) heq
  have hpos : 0 < v x := v.pos hx0
  have hsq : v x ^ 2 = v x := by
    calc
      v x ^ 2 = Real.sqrt (v x) ^ 2 := by rw [← hval]
      _ = v x := Real.sq_sqrt hpos.le
  exact (mul_eq_zero.mp (show v x * (v x - 1) = 0 by linarith)).elim hpos.ne'
    (fun h1 ↦ hx1 (by linarith))

/-- `sqrtRatAbs` (`x ↦ √|x|`) is a nontrivial absolute value on `ℚ`. -/
theorem sqrtRatAbs_isNontrivial : sqrtRatAbs.IsNontrivial :=
  (sqrtAbs_isNontrivial_iff Rat.AbsoluteValue.real).mpr
    Rat.AbsoluteValue.IsStandard.real.isNontrivial

/-- `Rat.AbsoluteValue.real` and `sqrtRatAbs` are distinct absolute values on `ℚ`. -/
theorem real_ne_sqrtRatAbs : Rat.AbsoluteValue.real ≠ sqrtRatAbs :=
  ne_sqrtAbs_of_isNontrivial Rat.AbsoluteValue.IsStandard.real.isNontrivial

/-- `Rat.AbsoluteValue.real` and `sqrtRatAbs` are equivalent (`IsEquiv`) absolute values on `ℚ`. -/
theorem real_isEquiv_sqrtRatAbs : Rat.AbsoluteValue.real.IsEquiv sqrtRatAbs :=
  isEquiv_sqrtAbs Rat.AbsoluteValue.real

private theorem one_le_abs_add_abs_sub_one (y : ℝ) : (1 : ℝ) ≤ |y| + |y - 1| := by
  calc
    (1 : ℝ) = |y + (1 - y)| := by rw [add_sub_cancel, abs_one]
    _ ≤ |y| + |1 - y| := abs_add_le _ _
    _ = |y| + |y - 1| := by rw [abs_sub_comm]

/-- **Sharpness Counterexample (Equal Places).** Simultaneous approximation of `0` and `1` within
`1 / 4` fails when the archimedean place is repeated on `ℚ`. -/
theorem not_exists_rat_real_self_approx_quarter :
    ¬ ∃ x : ℚ,
      Rat.AbsoluteValue.real (x - 0) < 1 / 4 ∧ Rat.AbsoluteValue.real (x - 1) < 1 / 4 := by
  rintro ⟨x, hx0, hx1⟩
  rw [sub_zero, Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs] at hx0
  rw [Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs, Rat.cast_sub, Rat.cast_one] at hx1
  linarith [one_le_abs_add_abs_sub_one (x : ℝ)]

/-- **Sharpness Counterexample (Distinct Equivalent Places `|·|` and `√|·|`).** Even for distinct
nontrivial equivalent absolute values `Rat.AbsoluteValue.real ≠ sqrtRatAbs` on `ℚ`, weak
approximation fails: no `x : ℚ` satisfies `|x| < 1 / 4` and `√|x - 1| < 1 / 4`. -/
theorem not_exists_rat_real_sqrtRatAbs_approx_quarter :
    ¬ ∃ x : ℚ, Rat.AbsoluteValue.real x < 1 / 4 ∧ sqrtRatAbs (x - 1) < 1 / 4 := by
  rintro ⟨x, hx0, hx1⟩
  rw [Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs] at hx0
  rw [sqrtRatAbs_apply, Rat.cast_sub, Rat.cast_one] at hx1
  have hsq : |(x : ℝ) - 1| < (1 / 4 : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (abs_nonneg ((x : ℝ) - 1))]
    exact pow_lt_pow_left₀ hx1 (Real.sqrt_nonneg _) (by decide)
  norm_num at hsq
  linarith [one_le_abs_add_abs_sub_one (x : ℝ)]

/-- **Exact Characterization of Weak Approximation.** A finite family of nontrivial real-valued
absolute values on a field `F` satisfies weak approximation if and only if it is pairwise
inequivalent. -/
theorem weak_approximation_iff_pairwise_not_isEquiv {F ι : Type*} [Field F] [Finite ι]
    (v : ι → AbsoluteValue F ℝ) (hnt : ∀ i : ι, (v i).IsNontrivial) :
    (∀ (target : ι → F) {ε : ℝ}, 0 < ε → ∃ x : F, ∀ i : ι, v i (x - target i) < ε) ↔
      Pairwise fun i j ↦ ¬ (v i).IsEquiv (v j) := by
  refine ⟨fun hwa i j hij heq ↦ ?_, fun hpair target ε hε ↦
    (PlaceFamily.mk' v hnt hpair).weak_approximation target hε⟩
  classical
  obtain ⟨c, hc_pos, hpow⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  let ε : ℝ := min (1 / 2) ((1 / 2 : ℝ) ^ c)
  have hε : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) c)
  let target : ι → F := fun k ↦ if k = i then 0 else 1
  obtain ⟨x, hx⟩ := hwa target hε
  have hxi : v i x < 1 / 2 := by
    have hi := hx i
    simp only [target, ↓reduceIte, sub_zero] at hi
    exact hi.trans_le (min_le_left _ _)
  have hxj : v i (x - 1) < 1 / 2 := by
    have hj := hx j
    simp only [target, hij.symm, ↓reduceIte] at hj
    have hj_le : v j (x - 1) < (1 / 2 : ℝ) ^ c := hj.trans_le (min_le_right _ _)
    rw [← congr_fun hpow (x - 1)] at hj_le
    exact (Real.rpow_lt_rpow_iff ((v i).nonneg _) (by norm_num) hc_pos).mp hj_le
  have htri : v i 1 ≤ v i x + v i (-(x - 1)) := by
    have hone : (1 : F) = x + -(x - 1) := by ring
    conv_lhs => rw [hone]
    exact (v i).add_le x (-(x - 1))
  rw [map_one, (v i).map_neg] at htri
  linarith

end NumberTheory.GaloisRepresentations.WeakApproximation
