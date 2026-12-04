module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Iterated Local Absolute Continuity on Open Subsets of `ℝ`

Develops the local absolute continuity predicate `LegendreSobolev.LocallyACOn` and its iterated
higher-order analogue `LegendreSobolev.IteratedLocallyAC` on open subsets `U : Opens ℝ`, together
with algebra operations, weak-derivative characterization, and equivalence with `ContDiffOn` in
finite dimensions.

## Main declarations

* `LegendreSobolev.LocallyACOn`, `LegendreSobolev.locallyACOn_def`,
  `LegendreSobolev.locallyACOn_iff`, `LegendreSobolev.LocallyACOn.mono`,
  `LegendreSobolev.LocallyACOn.congr`, `LegendreSobolev.locallyACOn_zero`,
  `LegendreSobolev.LocallyACOn.add`, `LegendreSobolev.LocallyACOn.neg`,
  `LegendreSobolev.LocallyACOn.sub`, `LegendreSobolev.LocallyACOn.const_smul`,
  `LegendreSobolev.LocallyACOn.continuousOn`, `LegendreSobolev.locallyACOn_of_contDiffOn`,
  `LegendreSobolev.LocallyACOn.hasWeakLineDerivOn`.
* `LegendreSobolev.IteratedLocallyAC`, `LegendreSobolev.iteratedLocallyAC_zero`,
  `LegendreSobolev.iteratedLocallyAC_succ`, `LegendreSobolev.IteratedLocallyAC.mono`,
  `LegendreSobolev.IteratedLocallyAC.congr`,
  `LegendreSobolev.IteratedLocallyAC.locallyACOn_iteratedDeriv`,
  `LegendreSobolev.IteratedLocallyAC.of_le`, `LegendreSobolev.iteratedLocallyAC_zero_fun`,
  `LegendreSobolev.IteratedLocallyAC.smul`, `LegendreSobolev.IteratedLocallyAC.neg`,
  `LegendreSobolev.contDiffOn_of_iteratedLocallyAC`,
  `LegendreSobolev.iteratedLocallyAC_of_contDiffOn`,
  `LegendreSobolev.IteratedLocallyAC.add_of_differentiableAt`,
  `LegendreSobolev.IteratedLocallyAC.add`.
-/

public section

noncomputable section

namespace LegendreSobolev

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Topology

/-\! ### Local absolute continuity on open sets -/

/-- A function `u : ℝ → F` is locally absolutely continuous on an open set `U : Opens ℝ` if it
is `AbsolutelyContinuousOnInterval` on every closed interval `[a, b] ⊆ U`. -/
def LocallyACOn (U : Opens ℝ) {F : Type*} [NormedAddCommGroup F] (u : ℝ → F) : Prop :=
  ∀ a b : ℝ, a < b → Icc a b ⊆ (U : Set ℝ) → AbsolutelyContinuousOnInterval u a b

/-- Definitional unfolding of `LegendreSobolev.LocallyACOn`. -/
theorem locallyACOn_def (U : Opens ℝ) {F : Type*} [NormedAddCommGroup F] (u : ℝ → F) :
    LocallyACOn U u ↔
      ∀ a b : ℝ, a < b → Icc a b ⊆ (U : Set ℝ) → AbsolutelyContinuousOnInterval u a b := Iff.rfl

/-- Characterization of `LocallyACOn U u` allowing degenerate intervals `a ≤ b`. -/
theorem locallyACOn_iff (U : Opens ℝ) {F : Type*} [NormedAddCommGroup F] (u : ℝ → F) :
    LocallyACOn U u ↔
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ (U : Set ℝ) → AbsolutelyContinuousOnInterval u a b := by
  refine ⟨fun h a b hab hsub ↦ ?_, fun h a b hab ↦ h a b hab.le⟩
  rcases hab.eq_or_lt with rfl | hlt
  · exact AbsolutelyContinuousOnInterval.refl u a
  · exact h a b hlt hsub

/-- Restriction of `LocallyACOn` to a smaller open set. -/
theorem LocallyACOn.mono {U V : Opens ℝ} {F : Type*} [NormedAddCommGroup F] {u : ℝ → F}
    (hu : LocallyACOn U u) (hVU : V ≤ U) : LocallyACOn V u :=
  fun a b hab hsub ↦ hu a b hab (hsub.trans hVU)

/-- Congruence of `LocallyACOn` for functions agreeing on `U`. -/
theorem LocallyACOn.congr {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F] {u v : ℝ → F}
    (hu : LocallyACOn U u) (huv : Set.EqOn u v U) : LocallyACOn U v :=
  fun a b hab hsub ↦ (hu a b hab hsub).congr (huv.mono (by rwa [uIcc_of_le hab.le]))

/-- The zero function is locally absolutely continuous on every open set `U`. -/
theorem locallyACOn_zero (U : Opens ℝ) {F : Type*} [NormedAddCommGroup F] :
    LocallyACOn U (0 : ℝ → F) :=
  fun _ _ _ _ ↦ (LipschitzWith.const (0 : F)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Sum of two locally absolutely continuous functions on `U`. -/
theorem LocallyACOn.add {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F] {u v : ℝ → F}
    (hu : LocallyACOn U u) (hv : LocallyACOn U v) : LocallyACOn U (u + v) :=
  fun a b hab hsub ↦ (hu a b hab hsub).add (hv a b hab hsub)

/-- Negation of a locally absolutely continuous function on `U`. -/
theorem LocallyACOn.neg {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F] {u : ℝ → F}
    (hu : LocallyACOn U u) : LocallyACOn U (-u) :=
  fun a b hab hsub ↦ (hu a b hab hsub).neg

/-- Difference of two locally absolutely continuous functions on `U`. -/
theorem LocallyACOn.sub {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F] {u v : ℝ → F}
    (hu : LocallyACOn U u) (hv : LocallyACOn U v) : LocallyACOn U (u - v) :=
  fun a b hab hsub ↦ (hu a b hab hsub).sub (hv a b hab hsub)

/-- Scalar multiple of a locally absolutely continuous function on `U`. -/
theorem LocallyACOn.const_smul {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → F} (c : ℝ) (hu : LocallyACOn U u) : LocallyACOn U (c • u) :=
  fun a b hab hsub ↦ (hu a b hab hsub).const_smul c

private lemma exists_Icc_mem_subset_of_isOpen {U : Opens ℝ} {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ Icc a b ⊆ (U : Set ℝ) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  refine ⟨x - r / 2, x + r / 2, by linarith, by linarith, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]

/-- A locally absolutely continuous function on `U : Opens ℝ` is continuous on `U`. -/
theorem LocallyACOn.continuousOn {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F] {u : ℝ → F}
    (hu : LocallyACOn U u) : ContinuousOn u U := by
  intro x hx; obtain ⟨a, b, hax, hxb, hsub⟩ := exists_Icc_mem_subset_of_isOpen hx
  have hcont : ContinuousOn u (Icc a b) := by
    simpa only [uIcc_of_le (hax.trans hxb).le] using (hu a b (hax.trans hxb) hsub).continuousOn
  exact (hcont.continuousAt (Icc_mem_nhds hax hxb)).continuousWithinAt

/-- Every `C¹` function on `U : Opens ℝ` is locally absolutely continuous on `U`. -/
theorem locallyACOn_of_contDiffOn {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : ℝ → F} (hu : ContDiffOn ℝ 1 u U) : LocallyACOn U u :=
  fun _ _ hab hsub ↦ (hu.mono (by rwa [uIcc_of_le hab.le])).absolutelyContinuousOnInterval

/-- In finite dimension, a locally absolutely continuous function on `U : Opens ℝ` has its
classical derivative `deriv u` as a weak derivative on `U`. -/
theorem LocallyACOn.hasWeakLineDerivOn {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {u : ℝ → F} (hu : LocallyACOn U u) :
    HasWeakLineDerivOn volume U u (deriv u) 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_locally]; intro x hx
  obtain ⟨a, b, hax, hxb, hsub⟩ := exists_Icc_mem_subset_of_isOpen hx
  exact ⟨⟨Ioo a b, isOpen_Ioo⟩, ⟨hax, hxb⟩, (hu a b (hax.trans hxb) hsub).hasWeakLineDerivOn⟩

/-! ### Iterated local absolute continuity on open sets -/

/-- Iterated local absolute continuity on `U : Opens ℝ`: `IteratedLocallyAC U k u` holds iff
`iteratedDeriv j u` is `LocallyACOn U` for all `j ≤ k`. -/
def IteratedLocallyAC (U : Opens ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ℕ → (ℝ → F) → Prop
  | 0, u => LocallyACOn U u
  | k + 1, u => IteratedLocallyAC U k u ∧ LocallyACOn U (iteratedDeriv (k + 1) u)

/-- Base-order unfolding of `LegendreSobolev.IteratedLocallyAC`. -/
@[simp, grind =] theorem iteratedLocallyAC_zero (U : Opens ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : ℝ → F) :
    IteratedLocallyAC U 0 u ↔ LocallyACOn U u := Iff.rfl

/-- Inductive unfolding of `LegendreSobolev.IteratedLocallyAC`. -/
@[simp, grind =] theorem iteratedLocallyAC_succ (U : Opens ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (u : ℝ → F) :
    IteratedLocallyAC U (k + 1) u ↔
      IteratedLocallyAC U k u ∧ LocallyACOn U (iteratedDeriv (k + 1) u) := Iff.rfl

/-- Restriction of `IteratedLocallyAC` to a smaller open set. -/
theorem IteratedLocallyAC.mono {U V : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {u : ℝ → F} (hu : IteratedLocallyAC U k u) (hVU : V ≤ U) :
    IteratedLocallyAC V k u := by
  induction k with
  | zero => exact (iteratedLocallyAC_zero _ _).mpr ((iteratedLocallyAC_zero _ _).mp hu |>.mono hVU)
  | succ k ih => rw [iteratedLocallyAC_succ] at hu ⊢; exact ⟨ih hu.1, hu.2.mono hVU⟩

/-- Congruence of `IteratedLocallyAC` for functions agreeing on `U`. -/
theorem IteratedLocallyAC.congr {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {u v : ℝ → F} (hu : IteratedLocallyAC U k u)
    (huv : Set.EqOn u v U) : IteratedLocallyAC U k v := by
  induction k with
  | zero => exact (iteratedLocallyAC_zero _ _).mpr ((iteratedLocallyAC_zero _ _).mp hu |>.congr huv)
  | succ k ih =>
    rw [iteratedLocallyAC_succ] at hu ⊢
    exact ⟨ih hu.1, hu.2.congr (huv.iteratedDeriv_of_isOpen U.isOpen (k + 1))⟩

/-- Every derivative `iteratedDeriv j u` with `j ≤ k` is locally AC on `U`. -/
theorem IteratedLocallyAC.locallyACOn_iteratedDeriv {U : Opens ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {u : ℝ → F}
    (hu : IteratedLocallyAC U k u) {j : ℕ} (hj : j ≤ k) :
    LocallyACOn U (iteratedDeriv j u) := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; simpa using hu
  | succ k ih =>
    rw [iteratedLocallyAC_succ] at hu
    rcases Nat.le_or_eq_of_le_succ hj with hjk | rfl <;> [exact ih hu.1 hjk; exact hu.2]

/-- Downward monotonicity of `IteratedLocallyAC` in the order `k`. -/
theorem IteratedLocallyAC.of_le {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {j k : ℕ} {u : ℝ → F} (hu : IteratedLocallyAC U k u) (hjk : j ≤ k) :
    IteratedLocallyAC U j u := by
  induction j with
  | zero => exact hu.locallyACOn_iteratedDeriv (Nat.zero_le k)
  | succ j ih =>
    exact (iteratedLocallyAC_succ _ _ _).mpr
      ⟨ih (Nat.le_of_succ_le hjk), hu.locallyACOn_iteratedDeriv hjk⟩

/-- The zero function satisfies `IteratedLocallyAC U k 0` for all `k`. -/
theorem iteratedLocallyAC_zero_fun (U : Opens ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℕ) : IteratedLocallyAC U k (0 : ℝ → F) := by
  induction k with
  | zero => exact locallyACOn_zero U
  | succ k ih =>
    exact (iteratedLocallyAC_succ _ _ _).mpr ⟨ih, (locallyACOn_zero U).congr fun _ _ ↦ by simp⟩

/-- Scalar multiplication preserves `IteratedLocallyAC`. -/
theorem IteratedLocallyAC.smul {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (c : ℝ) {u : ℝ → F} (hu : IteratedLocallyAC U k u) :
    IteratedLocallyAC U k (c • u) := by
  induction k with
  | zero => exact (iteratedLocallyAC_zero _ _).mpr (hu.const_smul c)
  | succ k ih =>
    rw [iteratedLocallyAC_succ] at hu ⊢
    exact ⟨ih hu.1, (hu.2.const_smul c).congr fun x _ ↦ by simp [iteratedDeriv_const_smul_field]⟩

/-- Negation preserves `IteratedLocallyAC`. -/
theorem IteratedLocallyAC.neg {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {u : ℝ → F} (hu : IteratedLocallyAC U k u) :
    IteratedLocallyAC U k (-u) := by simpa using hu.smul (-1 : ℝ)

private lemma iteratedDerivWithin_eq_iteratedDeriv_of_open_subset {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U s : Set ℝ} (hU : IsOpen U) (hUs : U ⊆ s)
    (f : ℝ → F) : ∀ n : ℕ, Set.EqOn (iteratedDerivWithin n f s) (iteratedDeriv n f) U
  | 0 => fun _ _ ↦ by simp
  | n + 1 => fun x hx ↦ by
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
      derivWithin_of_mem_nhds (mem_nhds_iff.mpr ⟨U, hUs, hU, hx⟩)]
    exact Filter.EventuallyEq.deriv_eq
      ((iteratedDerivWithin_eq_iteratedDeriv_of_open_subset hU hUs f n).eventuallyEq_of_mem
        (hU.mem_nhds hx))

private lemma contDiffOn_one_of_locallyACOn_of_continuousOn_deriv {U : Opens ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {u : ℝ → F}
    (hu : LocallyACOn U u) (hdu : ContinuousOn (deriv u) U) : ContDiffOn ℝ 1 u U := by
  refine contDiffOn_of_continuousOn_differentiableOn_deriv (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hm) with rfl | rfl
    · simpa using hu.continuousOn
    · exact hdu.congr fun x hx ↦
        (iteratedDerivWithin_eq_iteratedDeriv_of_open_subset U.isOpen Subset.rfl u 1 hx).trans
          (by simp)
  · obtain rfl : m = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hm)
    intro x hx; obtain ⟨a, b, hax, hxb, hsub⟩ := exists_Icc_mem_subset_of_isOpen hx
    have hftc : ∀ t ∈ Ioo a b, u t = u a + ∫ s in a..t, deriv u s := fun t ht ↦ by
      have hsub_at : uIcc a t ⊆ uIcc a b :=
        uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self ht))
      rw [((hu a b (hax.trans hxb) hsub).mono hsub_at).integral_deriv_eq_sub_of_finiteDimensional,
        add_sub_cancel]
    have hd_int := intervalIntegral.integral_hasDerivAt_right
      (((hdu.mono hsub).mono (Icc_subset_Icc_right hxb.le)).intervalIntegrable_of_Icc hax.le)
      (hdu.stronglyMeasurableAtFilter U.isOpen x hx) (hdu.continuousAt (U.isOpen.mem_nhds hx))
    have hd_u : HasDerivAt u (deriv u x) x :=
      (hd_int.const_add (u a)).congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem ⟨hax, hxb⟩).mono fun t ht ↦ hftc t ht)
    exact (hd_u.differentiableAt.differentiableWithinAt).congr (fun _ _ ↦ by simp) (by simp)

/-- In finite dimension, `IteratedLocallyAC U k u` implies `ContDiffOn ℝ k u U`. -/
theorem contDiffOn_of_iteratedLocallyAC {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ} {u : ℝ → F}
    (hu : IteratedLocallyAC U k u) : ContDiffOn ℝ k u U := by
  induction k with
  | zero => exact contDiffOn_zero.mpr ((iteratedLocallyAC_zero _ _).mp hu).continuousOn
  | succ k ih =>
    rw [iteratedLocallyAC_succ] at hu
    rw [contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin U.isOpen.uniqueDiffOn]
    refine ⟨ih hu.1, (contDiffOn_one_of_locallyACOn_of_continuousOn_deriv
      (hu.1.locallyACOn_iteratedDeriv le_rfl)
      (by simpa [← iteratedDeriv_succ] using hu.2.continuousOn)).congr fun x hx ↦
        iteratedDerivWithin_eq_iteratedDeriv_of_open_subset U.isOpen Subset.rfl u k hx⟩

private lemma contDiffOn_one_iteratedDeriv_of_contDiffOn {U : Opens ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (m : ℕ) {u : ℝ → F}, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) u U →
      ContDiffOn ℝ 1 (iteratedDeriv m u) U
  | 0, _, hu => by simpa using hu
  | m + 1, u, hu => by
    have hdw : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (derivWithin u U) U := by
      have := hu.derivWithin (m := ((m + 1 : ℕ) : ℕ∞ω)) U.isOpen.uniqueDiffOn (by norm_cast)
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (deriv u) U := hdw.congr fun x hx ↦ by
      simpa using
        (iteratedDerivWithin_eq_iteratedDeriv_of_open_subset U.isOpen Subset.rfl u 1 hx).symm
    simpa only [← iteratedDeriv_succ'] using contDiffOn_one_iteratedDeriv_of_contDiffOn m hd

/-- A `ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω)` function on `U : Opens ℝ` satisfies
`IteratedLocallyAC U k u`. -/
theorem iteratedLocallyAC_of_contDiffOn {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {u : ℝ → F} (hu : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) u U) :
    IteratedLocallyAC U k u := by
  induction k with
  | zero => exact (iteratedLocallyAC_zero _ _).mpr (locallyACOn_of_contDiffOn hu)
  | succ k ih =>
    rw [iteratedLocallyAC_succ]
    refine ⟨ih (hu.of_le (by norm_cast; omega)),
      locallyACOn_of_contDiffOn (contDiffOn_one_iteratedDeriv_of_contDiffOn (k + 1) hu)⟩

private lemma eqOn_iteratedDeriv_add_of_differentiableAt {U : Opens ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : ℝ → F} :
    ∀ n : ℕ, (∀ j < n, ∀ x ∈ (U : Set ℝ),
      DifferentiableAt ℝ (iteratedDeriv j u) x ∧ DifferentiableAt ℝ (iteratedDeriv j v) x) →
      Set.EqOn (iteratedDeriv n (u + v)) (iteratedDeriv n u + iteratedDeriv n v) U
  | 0, _ => fun _ _ ↦ rfl
  | n + 1, h => fun x hx ↦ by
    have heq := eqOn_iteratedDeriv_add_of_differentiableAt n (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    have hdiff := h n (Nat.lt_succ_self n) x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, Pi.add_apply,
      (heq.eventuallyEq_of_mem (U.isOpen.mem_nhds hx)).deriv_eq, deriv_add hdiff.1 hdiff.2]

/-- Addition preserves `IteratedLocallyAC` when derivatives up to order `k` exist on `U`. -/
theorem IteratedLocallyAC.add_of_differentiableAt {U : Opens ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {u v : ℝ → F}
    (hu : IteratedLocallyAC U k u) (hv : IteratedLocallyAC U k v)
    (hdiff : ∀ j < k, ∀ x ∈ (U : Set ℝ),
      DifferentiableAt ℝ (iteratedDeriv j u) x ∧ DifferentiableAt ℝ (iteratedDeriv j v) x) :
    IteratedLocallyAC U k (u + v) := by
  induction k with
  | zero => exact (iteratedLocallyAC_zero _ _).mpr ((hu : LocallyACOn U u).add hv)
  | succ k ih =>
    rw [iteratedLocallyAC_succ] at hu hv ⊢
    refine ⟨ih hu.1 hv.1 fun j hj ↦ hdiff j (Nat.lt_succ_of_lt hj),
      (hu.2.add hv.2).congr (eqOn_iteratedDeriv_add_of_differentiableAt (k + 1) hdiff).symm⟩

/-- In finite dimension, addition preserves `IteratedLocallyAC` unconditionally. -/
theorem IteratedLocallyAC.add {U : Opens ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ} {u v : ℝ → F}
    (hu : IteratedLocallyAC U k u) (hv : IteratedLocallyAC U k v) :
    IteratedLocallyAC U k (u + v) := by
  refine hu.add_of_differentiableAt hv fun j hj x hx ↦ ?_
  have hcu := (contDiffOn_of_iteratedLocallyAC hu).differentiableOn_iteratedDerivWithin
    (by exact_mod_cast hj) U.isOpen.uniqueDiffOn x hx
  have hcv := (contDiffOn_of_iteratedLocallyAC hv).differentiableOn_iteratedDerivWithin
    (by exact_mod_cast hj) U.isOpen.uniqueDiffOn x hx
  have hequ := (iteratedDerivWithin_eq_iteratedDeriv_of_open_subset U.isOpen Subset.rfl u j
    ).eventuallyEq_of_mem (U.isOpen.mem_nhds hx)
  have heqv := (iteratedDerivWithin_eq_iteratedDeriv_of_open_subset U.isOpen Subset.rfl v j
    ).eventuallyEq_of_mem (U.isOpen.mem_nhds hx)
  exact ⟨(hcu.differentiableAt (U.isOpen.mem_nhds hx)).congr_of_eventuallyEq hequ.symm,
    (hcv.differentiableAt (U.isOpen.mem_nhds hx)).congr_of_eventuallyEq heqv.symm⟩

end LegendreSobolev

end
