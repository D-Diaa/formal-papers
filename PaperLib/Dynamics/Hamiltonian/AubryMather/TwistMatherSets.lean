module

public import PaperLib.Dynamics.AubryMather.TwistActionMinimizers
public import PaperLib.Dynamics.Birkhoff.OrderedOrbit
public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

import PaperLib.Dynamics.Circle.PoincareSemiconjugacy
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Aubry–Mather Sets and Invariant Measures for Exact Monotone Twist Maps

Building on `PaperLib.Dynamics.AubryMather.TwistActionMinimizers`, this module establishes
coercivity, existence of strictly Birkhoff `(p, q)`-periodic action minimizers, the full
Aubry–Mather existence theorem for every real rotation number `ω : ℝ`, compact invariant Mather
Lipschitz graphs `twistOrbitCylinderClosure F x` on `UnitAddCircle × ℝ` supporting invariant
regular Borel probability measures, Chirikov standard map witnesses (both integrable `k = 0` and
non-integrable `k ≠ 0`), and sharpness counterexamples. All results are proved using standard
Lean axioms.

## Main declarations

- `Dynamics.IsCoerciveTwistGenerating`, `Dynamics.twistFiberInv_chirikovStandardMap`,
  `Dynamics.twistGeneratingFunction_chirikovStandardMap`,
  `Dynamics.isCoerciveTwistGenerating_chirikovStandardMap`: coercivity of twist generating
  functions and explicit formulas for `chirikovStandardMap k`.
- `Dynamics.IsExactMonotoneTwistMap.exists_periodicTwistMinimizer`,
  `Dynamics.IsExactMonotoneTwistMap.exists_aubryMatherTwistMinimizer`: existence of strictly
  Birkhoff `(p, q)`-periodic minimizers and minimal Birkhoff orbits for every rotation number `ω`.
- `Dynamics.twistOrbitCylinderClosure`,
  `Dynamics.IsExactMonotoneTwistMap.twistOrbitCylinderClosure_lipschitz_graph`,
  `Dynamics.IsExactMonotoneTwistMap.exists_aubryMatherInvariantSet`: compact invariant Mather
  Lipschitz graphs on `UnitAddCircle × ℝ` and invariant regular Borel probability measures
  supported on them.
- `Dynamics.isTwistActionMinimizer_chirikovStandardMap_zero_linear`,
  `Dynamics.chirikovStandardMap_zero_linear_witness`,
  `Dynamics.twistCylinderMap_chirikovStandardMap_zero_invariant_circle`,
  `Dynamics.twistOrbitCylinderClosure_chirikovStandardMap_zero_irrational`,
  `Dynamics.exists_aubryMatherTwistMinimizer_chirikovStandardMap`,
  `Dynamics.exists_aubryMatherInvariantSet_chirikovStandardMap`,
  `Dynamics.exists_aubryMatherInvariantSet_chirikovStandardMap_one`: integrable and
  non-integrable Chirikov standard map witnesses.
- `Dynamics.not_isTwistStationaryConfig_chirikovStandardMap_zero_stepBirkhoff`,
  `Dynamics.not_isTwistActionMinimizer_chirikovStandardMap_zero_stepBirkhoff`,
  `Dynamics.twistMather_sharpness_nonMinimizer_and_horizontal_shift`: sharpness counterexamples.
-/

public section

namespace Dynamics

open Filter Function MeasureTheory Set Topology

noncomputable section

/-! ### Local Summation and Periodicity Helpers -/

private lemma int_periodic_add_mul {f : ℤ → ℝ} {q : ℕ} {c : ℝ}
    (hper : ∀ n : ℤ, f (n + (q : ℤ)) = f n + c) (n m : ℤ) :
    f (n + m * (q : ℤ)) = f n + c * (m : ℝ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show n + ((k : ℤ) + 1) * (q : ℤ) = (n + (k : ℤ) * (q : ℤ)) + (q : ℤ) by ring, hper, ih]
    push_cast; ring
  | pred k ih =>
    have := hper (n + (-(k : ℤ) - 1) * (q : ℤ))
    rw [show n + (-(k : ℤ) - 1) * (q : ℤ) + (q : ℤ) = n + (-(k : ℤ)) * (q : ℤ) by ring,
      ih] at this
    push_cast at this ⊢; linarith

private lemma exists_shift_mem_Icc_two_pi (a : ℝ) :
    ∃ m : ℤ, a + 2 * Real.pi * (m : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨-⌊a / (2 * Real.pi)⌋, ?_, ?_⟩ <;> simp only [Int.cast_neg]
  · have h := mul_le_mul_of_nonneg_left (Int.floor_le (a / (2 * Real.pi))) h2pi.le
    rw [mul_div_cancel₀ _ h2pi.ne'] at h; linarith
  · have h := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (a / (2 * Real.pi))).le h2pi.le
    rw [mul_div_cancel₀ _ h2pi.ne'] at h; linarith

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact continuous_add.comp ((hf a (Finset.mem_insert_self a s)).prodMk
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_Ico_sub_telescope (y : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (y (k + 1) - y k) = y b - y a := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (n : ℤ) := by omega
  subst hb; clear hn hab
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) =
        Finset.Ico a (a + (n : ℤ)) ∪ {a + (n : ℤ)} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.Ico a (a + (n : ℤ))) {a + (n : ℤ)} := by
      simp only [Finset.disjoint_singleton_right, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_union hdisj, Finset.sum_singleton, ih,
      show a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 by push_cast; ring]; ring

/-! ### Coercivity, Periodic `(p, q)` Action Minimizers, and the Aubry–Mather Theorem -/

/-- A twist generating function `twistGeneratingFunction F S` is *coercive* if
`twistGeneratingFunction F S x x' → +∞` uniformly as `|x' - x| → ∞`. -/
def IsCoerciveTwistGenerating (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x x' : ℝ, R ≤ |x' - x| → M ≤ twistGeneratingFunction F S x x'

/-- Definitional equality for `Dynamics.IsCoerciveTwistGenerating`. -/
theorem isCoerciveTwistGenerating_def (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) :
    IsCoerciveTwistGenerating F S =
      (∀ M : ℝ, ∃ R : ℝ, ∀ x x' : ℝ, R ≤ |x' - x| → M ≤ twistGeneratingFunction F S x x') := by
  rfl

/-- Unfolding characterization of `Dynamics.IsCoerciveTwistGenerating`. -/
theorem isCoerciveTwistGenerating_iff {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} :
    IsCoerciveTwistGenerating F S ↔
      ∀ M : ℝ, ∃ R : ℝ, ∀ x x' : ℝ, R ≤ |x' - x| → M ≤ twistGeneratingFunction F S x x' := by
  exact Iff.rfl

/-- Explicit fiberwise twist inverse for `Dynamics.chirikovStandardMap k`. -/
@[simp, grind =]
theorem twistFiberInv_chirikovStandardMap (k x x' : ℝ) :
    twistFiberInv (chirikovStandardMap k) x x' = x' - x - k * Real.sin x := by
  symm; rw [← (isExactMonotoneTwistMap_chirikovStandardMap k).fst_eq_iff_eq_twistFiberInv]
  simp only [chirikovStandardMap_fst]; ring

/-- Explicit generating function `(1 / 2) * (x' - x)^2 - k * cos x` for
`Dynamics.chirikovStandardMap k`. -/
theorem twistGeneratingFunction_chirikovStandardMap (k x x' : ℝ) :
    twistGeneratingFunction (chirikovStandardMap k) (chirikovPotential k) x x' =
      (1 / 2 : ℝ) * (x' - x) ^ 2 - k * Real.cos x := by
  simp only [twistGeneratingFunction_apply, chirikovPotential_apply,
    twistFiberInv_chirikovStandardMap]; ring

/-- The generating function of `Dynamics.chirikovStandardMap k` is coercive for every `k : ℝ`. -/
theorem isCoerciveTwistGenerating_chirikovStandardMap (k : ℝ) :
    IsCoerciveTwistGenerating (chirikovStandardMap k) (chirikovPotential k) := fun M ↦ by
  refine ⟨max 1 (2 * (|M| + |k|)), fun x x' hR ↦ ?_⟩
  rw [twistGeneratingFunction_chirikovStandardMap]
  have h1 : 1 ≤ |x' - x| := (le_max_left _ _).trans hR
  have h2 : 2 * (|M| + |k|) ≤ |x' - x| := (le_max_right _ _).trans hR
  have hsq : |x' - x| ≤ (x' - x) ^ 2 := by rw [← sq_abs]; nlinarith
  have hcos : |k * Real.cos x| ≤ |k| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg k) (Real.abs_cos_le_one x)
  linarith [(abs_le.mp hcos).2, le_abs_self M]

private lemma IsExactMonotoneTwistMap.exists_lowerBound_twistGeneratingFunction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (hcoer : IsCoerciveTwistGenerating F S) :
    ∃ c : ℝ, ∀ x x' : ℝ, c ≤ twistGeneratingFunction F S x x' := by
  obtain ⟨R, hR⟩ := hcoer 0
  set R' : ℝ := max R 0
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-R') (2 * Real.pi + R')).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, by positivity⟩,
      ⟨by linarith [le_max_right R 0], by linarith [le_max_right R 0, Real.pi_pos]⟩⟩⟩
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne
    h.contDiff_uncurry_twistGeneratingFunction.continuous.continuousOn
  refine ⟨min 0 (Function.uncurry (twistGeneratingFunction F S) z₀), fun x x' ↦ ?_⟩
  by_cases hbig : R ≤ |x' - x|
  · exact (min_le_left _ _).trans (hR x x' hbig)
  · push Not at hbig
    obtain ⟨m, hm⟩ := exists_shift_mem_Icc_two_pi x
    have habs : -R' ≤ x' - x ∧ x' - x ≤ R' := abs_le.mp (hbig.le.trans (le_max_left R 0))
    have hge : Function.uncurry (twistGeneratingFunction F S) z₀ ≤
        Function.uncurry (twistGeneratingFunction F S)
          (x + 2 * Real.pi * (m : ℝ), x' + 2 * Real.pi * (m : ℝ)) :=
      hz₀ ⟨hm, ⟨by linarith [hm.1, habs.1], by linarith [hm.2, habs.2]⟩⟩
    rw [show Function.uncurry (twistGeneratingFunction F S)
        (x + 2 * Real.pi * (m : ℝ), x' + 2 * Real.pi * (m : ℝ)) =
        twistGeneratingFunction F S x x' from by
      rw [Function.uncurry_apply_pair, h.twistGeneratingFunction_add_int_mul_two_pi]] at hge
    exact (min_le_right _ _).trans hge

private lemma IsExactMonotoneTwistMap.continuous_twistPeriodicAction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (p : ℤ) (q : ℕ) :
    Continuous (twistPeriodicAction F S p q) := by
  rw [twistPeriodicAction_def]; simp only [twistSegmentAction_apply]
  refine continuous_finset_sum_real _ fun k _ ↦ ?_
  have hlift : ∀ n : ℤ, Continuous (fun v : Fin q → ℝ ↦ twistPeriodicLift p q v n) := fun n ↦ by
    by_cases hq : 0 < q
    · simp_rw [twistPeriodicLift_apply p hq]
      exact (continuous_apply _).add continuous_const
    · rw [show (fun v : Fin q → ℝ ↦ twistPeriodicLift p q v n) = fun _ ↦ 0 from
        funext fun v ↦ by simp [twistPeriodicLift_def, hq]]; exact continuous_const
  exact h.contDiff_uncurry_twistGeneratingFunction.continuous.comp
    ((hlift k).prodMk (hlift (k + 1)))

private lemma IsExactMonotoneTwistMap.exists_global_periodic_minimizer
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (hcoer : IsCoerciveTwistGenerating F S)
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ v : Fin q → ℝ,
      v ⟨0, hq⟩ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      ∀ w : Fin q → ℝ, twistPeriodicAction F S p q v ≤ twistPeriodicAction F S p q w := by
  have hq0 : 0 < q := hq
  obtain ⟨c, hc⟩ := h.exists_lowerBound_twistGeneratingFunction hcoer
  let v₀ : Fin q → ℝ := fun i ↦ 2 * Real.pi * ((p : ℝ) / (q : ℝ)) * (i : ℝ)
  set A₀ : ℝ := twistPeriodicAction F S p q v₀
  set M₁ : ℝ := A₀ - ((q - 1 : ℕ) : ℝ) * c + 1
  obtain ⟨R₁, hR₁⟩ := hcoer M₁
  set D : ℝ := max R₁ 0
  have hstep_bd : ∀ w : Fin q → ℝ, twistPeriodicAction F S p q w ≤ A₀ →
      ∀ k ∈ Finset.Ico (0 : ℤ) (q : ℤ),
        |twistPeriodicLift p q w (k + 1) - twistPeriodicLift p q w k| ≤ D := by
    intro w hw k hk; by_contra hgt; push Not at hgt
    have hbig := hR₁ _ _ ((le_max_left R₁ 0).trans hgt.le)
    rw [twistPeriodicAction_apply, twistSegmentAction_apply, ← Finset.add_sum_erase _ _ hk] at hw
    have herase : ((q - 1 : ℕ) : ℝ) * c ≤
        ∑ j ∈ (Finset.Ico (0 : ℤ) (q : ℤ)).erase k,
          twistGeneratingFunction F S
            (twistPeriodicLift p q w j) (twistPeriodicLift p q w (j + 1)) := by
      calc ((q - 1 : ℕ) : ℝ) * c = ∑ _j ∈ (Finset.Ico (0 : ℤ) (q : ℤ)).erase k, c := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hk, Int.card_Ico]; simp
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hc _ _
    linarith [show M₁ + ((q - 1 : ℕ) : ℝ) * c = A₀ + 1 by dsimp only [M₁]; ring]
  let K : Set (Fin q → ℝ) := Set.pi Set.univ fun i : Fin q ↦
    if i.1 = 0 then Set.Icc (0 : ℝ) (2 * Real.pi)
    else Set.Icc (-(q : ℝ) * D) (2 * Real.pi + (q : ℝ) * D)
  have hK_comp : IsCompact K := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
  have hmem_K : ∀ w : Fin q → ℝ, twistPeriodicAction F S p q w ≤ A₀ →
      w ⟨0, hq⟩ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → w ∈ K := fun w hw hw0 i _ ↦ by
    have hdist : ∀ j : ℕ, (hj : j < q) → |w ⟨j, hj⟩ - w ⟨0, hq⟩| ≤ (j : ℝ) * D := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := abs_le.mp (ih (Nat.lt_of_succ_lt hj))
        have hst := hstep_bd w hw (j : ℤ) (by simp only [Finset.mem_Ico]; omega)
        rw [show twistPeriodicLift p q w ((j : ℤ) + 1) = w ⟨j + 1, hj⟩ by
            simpa using twistPeriodicLift_coe_fin p w ⟨j + 1, hj⟩,
          twistPeriodicLift_coe_fin p w ⟨j, Nat.lt_of_succ_lt hj⟩, abs_le] at hst
        rw [abs_le]; push_cast; exact ⟨by linarith, by linarith⟩
    dsimp only; split_ifs with hi
    · rwa [show i = ⟨0, hq⟩ from Fin.ext hi]
    · have hd := abs_le.mp (hdist i.1 i.2)
      have hiq : (i.1 : ℝ) * D ≤ (q : ℝ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) (le_max_right R₁ 0)
      exact ⟨by linarith [hw0.1], by linarith [hw0.2]⟩
  have hv₀_zero : v₀ ⟨0, hq⟩ = 0 := by simp [v₀]
  have hv₀_mem : v₀ ∈ K := hmem_K v₀ le_rfl ⟨by rw [hv₀_zero], by rw [hv₀_zero]; positivity⟩
  obtain ⟨v, hvK, hvmin⟩ := hK_comp.exists_isMinOn ⟨v₀, hv₀_mem⟩
    (h.continuous_twistPeriodicAction p q).continuousOn
  refine ⟨v, by simpa using hvK ⟨0, hq⟩ (Set.mem_univ _), fun w ↦ ?_⟩
  by_cases hwA : twistPeriodicAction F S p q w ≤ A₀
  · obtain ⟨m, hm⟩ := exists_shift_mem_Icc_two_pi (w ⟨0, hq⟩)
    let w' : Fin q → ℝ := fun i ↦ w i + 2 * Real.pi * (m : ℝ)
    have hw'_act := h.twistPeriodicAction_add_int_mul_two_pi p hq0 w m
    exact (hvmin (hmem_K w' (hw'_act ▸ hwA) hm)).trans_eq hw'_act
  · exact (hvmin hv₀_mem).trans (not_le.mp hwA).le

private lemma IsExactMonotoneTwistMap.isTwistStationaryConfig_of_periodic_minimizer
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {v : Fin q → ℝ}
    (hv : ∀ w : Fin q → ℝ, twistPeriodicAction F S p q v ≤ twistPeriodicAction F S p q w) :
    IsTwistStationaryConfig F S (twistPeriodicLift p q v) := by
  have hq0 : 0 < q := hq
  set x : ℤ → ℝ := twistPeriodicLift p q v
  have hxper := twistPeriodicLift_add_q p hq0 v
  rw [isTwistStationaryConfig_iff]
  intro n
  have hqpos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq0
  let i₀ : Fin q := ⟨Int.toNat (n % (q : ℤ)),
    (Int.toNat_lt (Int.emod_nonneg n hqpos.ne')).mpr (Int.emod_lt_of_pos n hqpos)⟩
  let g : ℝ → ℝ := fun t ↦ twistPeriodicAction F S p q (Function.update v i₀ (v i₀ + t))
  have hgmin : IsLocalMin g 0 :=
    (show IsMinOn g Set.univ 0 from fun t _ ↦ by
      simpa [g] using hv (Function.update v i₀ (v i₀ + t))).isLocalMin Filter.univ_mem
  have hg_win : ∀ t : ℝ, g t = twistSegmentAction F S
      (twistPeriodicLift p q (Function.update v i₀ (v i₀ + t))) (n - 1) (n - 1 + (q : ℤ)) :=
    fun t ↦ (twistPeriodicAction_apply ..).trans (h.twistSegmentAction_periodic_window hq0
      (twistPeriodicLift_add_q p hq0 (Function.update v i₀ (v i₀ + t))) (n - 1)).symm
  have hyt : ∀ t : ℝ, ∀ k : ℤ,
      twistPeriodicLift p q (Function.update v i₀ (v i₀ + t)) k =
        x k + if k % (q : ℤ) = n % (q : ℤ) then t else 0 := fun t k ↦ by
    dsimp only [x]; rw [twistPeriodicLift_apply p hq0, twistPeriodicLift_apply p hq0]
    have := Int.emod_nonneg k hqpos.ne'; have := Int.emod_nonneg n hqpos.ne'
    have hiff : (⟨Int.toNat (k % (q : ℤ)),
        (Int.toNat_lt (Int.emod_nonneg k hqpos.ne')).mpr (Int.emod_lt_of_pos k hqpos)⟩ : Fin q) =
        i₀ ↔ k % (q : ℤ) = n % (q : ℤ) := by simp only [Fin.ext_iff, i₀]; omega
    by_cases hmod : k % (q : ℤ) = n % (q : ℤ)
    · rw [hiff.mpr hmod, Function.update_self]; simp [hmod]; ring
    · rw [Function.update_of_ne (mt hiff.mp hmod)]; simp [hmod]
  by_cases hq1 : q = 1
  · subst hq1
    let H : ℝ × ℝ → ℝ := Function.uncurry (twistGeneratingFunction F S)
    have hg_eq : g = H ∘ fun t : ℝ ↦ (x (n - 1) + t, x n + t) := by
      ext t; rw [hg_win t, twistSegmentAction_apply]
      have hIco : Finset.Ico (n - 1) (n - 1 + (1 : ℕ)) = {n - 1} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hIco, Finset.sum_singleton, hyt t (n - 1), hyt t (n - 1 + 1)]
      simp [H, sub_add_cancel]
    have hHdiff : DifferentiableAt ℝ H (x (n - 1), x n) :=
      (h.contDiff_uncurry_twistGeneratingFunction.differentiable one_ne_zero) (x (n - 1), x n)
    have hH0 : HasFDerivAt H (fderiv ℝ H (x (n - 1), x n)) (x (n - 1) + 0, x n + 0) := by
      simpa using hHdiff.hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ ↦ (x (n - 1) + t, x n + t)) (1, 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (x (n - 1))).prodMk
        ((hasDerivAt_id (0 : ℝ)).const_add (x n))
    have hcomp : HasDerivAt g (fderiv ℝ H (x (n - 1), x n) (1, 1)) 0 := by
      rw [hg_eq]; exact hH0.comp_hasDerivAt 0 hcurve
    have hzero : fderiv ℝ H (x (n - 1), x n) (1, 1) = 0 := by
      rw [← hcomp.deriv, hgmin.deriv_eq_zero]
    have hsplit : fderiv ℝ H (x (n - 1), x n) (1, 1) =
        deriv (fun u ↦ twistGeneratingFunction F S u (x n)) (x (n - 1)) +
          deriv (fun u ↦ twistGeneratingFunction F S (x (n - 1)) u) (x n) := by
      have hL := hHdiff.hasFDerivAt.comp_hasDerivAt (x (n - 1))
        ((hasDerivAt_id (x (n - 1))).prodMk (hasDerivAt_const (x (n - 1)) (x n)))
      have hR := hHdiff.hasFDerivAt.comp_hasDerivAt (x n)
        ((hasDerivAt_const (x n) (x (n - 1))).prodMk (hasDerivAt_id (x n)))
      rw [show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by simp, map_add, ← hL.deriv, ← hR.deriv]; rfl
    have hshift : deriv (fun u ↦ twistGeneratingFunction F S u (x n)) (x (n - 1)) =
        deriv (fun u ↦ twistGeneratingFunction F S u (x (n + 1))) (x n) := by
      rw [(h.hasDerivAt_fst_twistGeneratingFunction (x (n - 1)) (x n)).deriv,
        (h.hasDerivAt_fst_twistGeneratingFunction (x n) (x (n + 1))).deriv,
        show x (n + 1) = x n + 2 * Real.pi * (p : ℝ) by simpa using hxper n,
        show x n = x (n - 1) + 2 * Real.pi * (p : ℝ) by
          simpa [sub_add_cancel] using hxper (n - 1),
        h.twistFiberInv_add_int_mul_two_pi]
    linarith
  · have hmod_ne : ∀ k : ℤ, k ≠ n → -(q : ℤ) < k - n → k - n < (q : ℤ) →
        k % (q : ℤ) ≠ n % (q : ℤ) := fun k hne hlo hhi heq ↦ by
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp heq.symm
      by_cases hc0 : c = 0
      · subst hc0; simp at hc; omega
      · rcases lt_or_gt_of_ne hc0 with hlt | hgt <;> nlinarith
    have hg_eq : ∀ t : ℝ, g t =
        twistGeneratingFunction F S (x (n - 1)) (x n + t) +
          twistGeneratingFunction F S (x n + t) (x (n + 1)) +
          ∑ k ∈ Finset.Ico (n + 1) (n - 1 + (q : ℤ)),
            twistGeneratingFunction F S (x k) (x (k + 1)) := fun t ↦ by
      rw [hg_win t, ← twistSegmentAction_add F S _ (by omega : n - 1 ≤ n + 1)
        (by omega : n + 1 ≤ n - 1 + (q : ℤ))]
      have hIco : Finset.Ico (n - 1) (n + 1) = {n - 1, n} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      have hne1 := hmod_ne (n - 1) (by omega) (by omega) (by omega)
      have hne2 := hmod_ne (n + 1) (by omega) (by omega) (by omega)
      have hhead : twistSegmentAction F S
          (twistPeriodicLift p q (Function.update v i₀ (v i₀ + t))) (n - 1) (n + 1) =
          twistGeneratingFunction F S (x (n - 1)) (x n + t) +
            twistGeneratingFunction F S (x n + t) (x (n + 1)) := by
        simp only [twistSegmentAction_apply, hIco, Finset.sum_pair (by omega : n - 1 ≠ n),
          sub_add_cancel, hyt t (n - 1), hyt t n, hyt t (n + 1), hne1, hne2, ↓reduceIte, add_zero]
      have htail : twistSegmentAction F S
          (twistPeriodicLift p q (Function.update v i₀ (v i₀ + t))) (n + 1) (n - 1 + (q : ℤ)) =
          ∑ k ∈ Finset.Ico (n + 1) (n - 1 + (q : ℤ)),
            twistGeneratingFunction F S (x k) (x (k + 1)) := by
        simp only [twistSegmentAction_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_Ico] at hk
        simp [hyt t k, hyt t (k + 1), hmod_ne k (by omega) (by omega) (by omega),
          hmod_ne (k + 1) (by omega) (by omega) (by omega)]
      rw [hhead, htail]
    have hd1 : HasDerivAt (fun t ↦ twistGeneratingFunction F S (x (n - 1)) (x n + t))
        (deriv (fun u ↦ twistGeneratingFunction F S (x (n - 1)) u) (x n)) 0 := by
      have hs := h.hasDerivAt_snd_twistGeneratingFunction (x (n - 1)) (x n)
      have hs0 : HasDerivAt (fun u ↦ twistGeneratingFunction F S (x (n - 1)) u)
          (deriv (fun u ↦ twistGeneratingFunction F S (x (n - 1)) u) (x n)) (x n + 0) := by
        simpa only [add_zero, hs.deriv] using hs
      simpa only [Function.comp_def, mul_one] using
        hs0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x n))
    have hd2 : HasDerivAt (fun t ↦ twistGeneratingFunction F S (x n + t) (x (n + 1)))
        (deriv (fun u ↦ twistGeneratingFunction F S u (x (n + 1))) (x n)) 0 := by
      have hs := h.hasDerivAt_fst_twistGeneratingFunction (x n) (x (n + 1))
      have hs0 : HasDerivAt (fun u ↦ twistGeneratingFunction F S u (x (n + 1)))
          (deriv (fun u ↦ twistGeneratingFunction F S u (x (n + 1))) (x n)) (x n + 0) := by
        simpa only [add_zero, hs.deriv] using hs
      simpa only [Function.comp_def, mul_one] using
        hs0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x n))
    have hdg : HasDerivAt g
        (deriv (fun u ↦ twistGeneratingFunction F S (x (n - 1)) u) (x n) +
          deriv (fun u ↦ twistGeneratingFunction F S u (x (n + 1))) (x n)) 0 := by
      rw [funext hg_eq]; exact (hd1.add hd2).add_const _
    rw [← hdg.deriv, hgmin.deriv_eq_zero]

private lemma IsExactMonotoneTwistMap.stationary_eq_succ_of_le
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) {u z : ℤ → ℝ}
    (hu : IsTwistStationaryConfig F S u) (hz : IsTwistStationaryConfig F S z)
    (hle : ∀ n : ℤ, u n ≤ z n) {n : ℤ} (heq : u n = z n) :
    u (n + 1) = z (n + 1) := by
  have hanti := h.deriv_snd_twistGeneratingFunction_antitone_fst (u n) (hle (n - 1))
  dsimp only at hanti
  have hsu := isTwistStationaryConfig_iff.mp hu n
  have hsz := isTwistStationaryConfig_iff.mp hz n; rw [← heq] at hsz
  have hinv : twistFiberInv F (u n) (z (n + 1)) ≤ twistFiberInv F (u n) (u (n + 1)) := by
    linarith [h.neg_deriv_fst_twistGeneratingFunction (u n) (u (n + 1)),
      h.neg_deriv_fst_twistGeneratingFunction (u n) (z (n + 1))]
  have hstep := (h.strictMono_fst (u n)).monotone hinv
  rw [h.fst_twistFiberInv, h.fst_twistFiberInv] at hstep
  exact le_antisymm (hle (n + 1)) hstep

private lemma IsExactMonotoneTwistMap.isStrictlyBirkhoffOrbit_of_periodic_minimizer
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    {v : Fin q → ℝ}
    (hv : ∀ w : Fin q → ℝ, twistPeriodicAction F S p q v ≤ twistPeriodicAction F S p q w) :
    IsStrictlyBirkhoffOrbit (fun n : ℤ ↦ twistPeriodicLift p q v n / (2 * Real.pi)) := by
  have hq0 : 0 < q := hq
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set x : ℤ → ℝ := twistPeriodicLift p q v
  have hxper : ∀ n : ℤ, x (n + (q : ℤ)) = x n + 2 * Real.pi * (p : ℝ) :=
    twistPeriodicLift_add_q p hq0 v
  intro n₁ n₂ k m hlt
  have hlt' : x n₁ + 2 * Real.pi * (m : ℝ) < x n₂ := by
    have := mul_lt_mul_of_pos_left hlt h2pi_pos
    rwa [mul_add, mul_div_cancel₀ _ h2pi_pos.ne', mul_div_cancel₀ _ h2pi_pos.ne'] at this
  let y : ℤ → ℝ := fun n ↦ x (n + (n₁ - n₂)) + 2 * Real.pi * (m : ℝ)
  have hyper : ∀ n : ℤ, y (n + (q : ℤ)) = y n + 2 * Real.pi * (p : ℝ) := fun n ↦ by
    simp only [y, add_right_comm n (q : ℤ) (n₁ - n₂), hxper]; ring
  let u : ℤ → ℝ := fun n ↦ min (x n) (y n)
  let z : ℤ → ℝ := fun n ↦ max (x n) (y n)
  have huper : ∀ n : ℤ, u (n + (q : ℤ)) = u n + 2 * Real.pi * (p : ℝ) := fun n ↦ by
    simp only [u, hxper, hyper, min_add_add_right]
  have hzper : ∀ n : ℤ, z (n + (q : ℤ)) = z n + 2 * Real.pi * (p : ℝ) := fun n ↦ by
    simp only [z, hxper, hyper, max_add_add_right]
  have hulift : twistPeriodicLift p q (fun i ↦ u (i : ℤ)) = u :=
    funext (twistPeriodicLift_eq_of_add_q hq0 huper)
  have hzlift : twistPeriodicLift p q (fun i ↦ z (i : ℤ)) = z :=
    funext (twistPeriodicLift_eq_of_add_q hq0 hzper)
  have hy_eq : twistSegmentAction F S y 0 (q : ℤ) = twistSegmentAction F S x 0 (q : ℤ) := by
    have h1 := h.twistSegmentAction_add_int_mul_two_pi (fun n ↦ x (n + (n₁ - n₂))) 0 (q : ℤ) m
    have h2 := twistSegmentAction_shift F S x 0 (q : ℤ) (n₁ - n₂)
    rw [zero_add, add_comm (q : ℤ) (n₁ - n₂)] at h2
    exact h1.trans (h2.trans (h.twistSegmentAction_periodic_window hq0 hxper (n₁ - n₂)))
  have hu_ge : twistSegmentAction F S x 0 (q : ℤ) ≤ twistSegmentAction F S u 0 (q : ℤ) := by
    simpa [x, twistPeriodicAction_apply, hulift] using hv (fun i ↦ u (i : ℤ))
  have hz_ge : twistSegmentAction F S x 0 (q : ℤ) ≤ twistSegmentAction F S z 0 (q : ℤ) := by
    simpa [x, twistPeriodicAction_apply, hzlift] using hv (fun i ↦ z (i : ℤ))
  have hswap := h.aubrySwap_action_le x y 0 (q : ℤ)
  have hu_stat : IsTwistStationaryConfig F S u := by
    have hmin : ∀ w : Fin q → ℝ,
        twistPeriodicAction F S p q (fun i ↦ u (i : ℤ)) ≤ twistPeriodicAction F S p q w := by
      intro w; rw [twistPeriodicAction_apply, hulift,
        show twistSegmentAction F S u 0 (q : ℤ) = twistSegmentAction F S x 0 (q : ℤ) by linarith]
      simpa [x, twistPeriodicAction_apply] using hv w
    simpa [hulift] using h.isTwistStationaryConfig_of_periodic_minimizer hq hmin
  have hz_stat : IsTwistStationaryConfig F S z := by
    have hmin : ∀ w : Fin q → ℝ,
        twistPeriodicAction F S p q (fun i ↦ z (i : ℤ)) ≤ twistPeriodicAction F S p q w := by
      intro w; rw [twistPeriodicAction_apply, hzlift,
        show twistSegmentAction F S z 0 (q : ℤ) = twistSegmentAction F S x 0 (q : ℤ) by linarith]
      simpa [x, twistPeriodicAction_apply] using hv w
    simpa [hzlift] using h.isTwistStationaryConfig_of_periodic_minimizer hq hmin
  have hne : ∀ n : ℤ, x n ≠ y n := fun n heq ↦ by
    have huv_eq : ∀ j : ℕ, u (n + (j : ℤ)) = z (n + (j : ℤ)) := fun j ↦ by
      induction j with
      | zero => simp [u, z, heq]
      | succ j ih =>
        rw [show n + ((j + 1 : ℕ) : ℤ) = (n + (j : ℤ)) + 1 by push_cast; ring]
        exact h.stationary_eq_succ_of_le hu_stat hz_stat (fun _ ↦ min_le_max) ih
    obtain ⟨r, hr⟩ := exists_nat_ge (n - n₂)
    have hr' : n ≤ n₂ + (r : ℤ) * (q : ℤ) := by
      have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      nlinarith
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hr')
    have hreach : u (n₂ + (r : ℤ) * (q : ℤ)) = z (n₂ + (r : ℤ) * (q : ℤ)) := by
      rw [show n₂ + (r : ℤ) * (q : ℤ) = n + (j : ℤ) by omega]; exact huv_eq j
    rw [int_periodic_add_mul huper n₂ r, int_periodic_add_mul hzper n₂ r] at hreach
    have hyn₂ : y n₂ < x n₂ := by simpa [y, add_sub_cancel] using hlt'
    have hun₂ : u n₂ = z n₂ := by linarith
    simp only [u, z, min_eq_right hyn₂.le, max_eq_left hyn₂.le] at hun₂; linarith
  have hnocross : ∀ r : ℤ,
      ¬ ((x r < y r ∧ y (r + 1) < x (r + 1)) ∨ (y r < x r ∧ x (r + 1) < y (r + 1))) :=
    fun r hcross ↦ by
      have hlt_win := h.aubrySwap_action_lt (a := r) (b := r + (q : ℤ)) (k := r)
        (by simp only [Finset.mem_Ico]; omega) hcross
      rw [h.twistSegmentAction_periodic_window hq0 huper r,
        h.twistSegmentAction_periodic_window hq0 hzper r,
        h.twistSegmentAction_periodic_window hq0 hxper r,
        h.twistSegmentAction_periodic_window hq0 hyper r] at hlt_win
      linarith
  have hy_lt : ∀ d : ℤ, y (n₂ + d) < x (n₂ + d) := fun d ↦ by
    induction d using Int.induction_on with
    | zero => simpa [y, add_sub_cancel] using hlt'
    | succ j ih =>
      rw [show n₂ + ((j : ℤ) + 1) = (n₂ + (j : ℤ)) + 1 by ring]
      rcases lt_or_gt_of_ne (hne _) with hbad | hgood
      · exact False.elim (hnocross _ (Or.inr ⟨ih, hbad⟩))
      · exact hgood
    | pred j ih =>
      rcases lt_or_gt_of_ne (hne (n₂ + (-(j : ℤ) - 1))) with hbad | hgood
      · exact False.elim (hnocross (n₂ + (-(j : ℤ) - 1)) (Or.inl ⟨hbad, by
          rwa [show n₂ + (-(j : ℤ) - 1) + 1 = n₂ + (-(j : ℤ)) by ring]⟩))
      · exact hgood
  have hgoal := hy_lt k
  simp only [y, show n₂ + k + (n₁ - n₂) = n₁ + k by ring] at hgoal
  have hdiv := div_lt_div_of_pos_right hgoal h2pi_pos
  rwa [add_div, mul_div_cancel_left₀ _ h2pi_pos.ne'] at hdiv

private lemma IsExactMonotoneTwistMap.isTwistActionMinimizer_of_periodic_minimizer
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (hcoer : IsCoerciveTwistGenerating F S)
    {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {v : Fin q → ℝ}
    (hv : ∀ w : Fin q → ℝ, twistPeriodicAction F S p q v ≤ twistPeriodicAction F S p q w) :
    IsTwistActionMinimizer F S (twistPeriodicLift p q v) := by
  have hq0 : 0 < q := hq
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set x : ℤ → ℝ := twistPeriodicLift p q v
  have hxper : ∀ n : ℤ, x (n + (q : ℤ)) = x n + 2 * Real.pi * (p : ℝ) :=
    twistPeriodicLift_add_q p hq0 v
  have hmul_min : ∀ N : ℕ, 1 ≤ N → ∀ w : Fin (N * q) → ℝ,
      twistSegmentAction F S x 0 ((N * q : ℕ) : ℤ) ≤
        twistPeriodicAction F S ((N : ℤ) * p) (N * q) w := by
    intro N hN w
    have hNq : 1 ≤ N * q := Nat.mul_pos hN hq0
    obtain ⟨u_fin, -, hu_min⟩ := h.exists_global_periodic_minimizer hcoer ((N : ℤ) * p) hNq
    set u : ℤ → ℝ := twistPeriodicLift ((N : ℤ) * p) (N * q) u_fin
    have hu_birk := h.isStrictlyBirkhoffOrbit_of_periodic_minimizer hNq hu_min
    have hu_perNq := twistPeriodicLift_add_q ((N : ℤ) * p) hNq u_fin
    have htele_contra : ∀ (f : ℤ → ℝ),
        (∀ j : ℕ, f (((j + 1 : ℕ) : ℤ) * (q : ℤ)) < f ((j : ℤ) * (q : ℤ))) →
        f ((N : ℤ) * (q : ℤ)) < f 0 := fun f hf ↦ by
      have aux : ∀ j : ℕ, 1 ≤ j → f ((j : ℤ) * (q : ℤ)) < f 0 := fun j hj ↦ by
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases hj0 : j = 0
          · subst hj0; simpa using hf 0
          · exact (hf j).trans (ih (by omega))
      exact aux N hN
    have hu0_div : u (q : ℤ) / (2 * Real.pi) = u 0 / (2 * Real.pi) + (p : ℝ) := by
      have hNq_div : u ((N : ℤ) * (q : ℤ)) / (2 * Real.pi) =
          u 0 / (2 * Real.pi) + (N : ℝ) * (p : ℝ) := by
        have h0 : u ((N * q : ℕ) : ℤ) = u 0 + 2 * Real.pi * (((N : ℤ) * p : ℤ) : ℝ) := by
          simpa [u] using hu_perNq 0
        rw [show ((N : ℤ) * (q : ℤ)) = ((N * q : ℕ) : ℤ) by push_cast; ring, h0, add_div]
        push_cast; field_simp [h2pi_pos.ne']
      have hqne : (q : ℝ) ≠ 0 := by positivity
      have hNlin : (p : ℝ) / (q : ℝ) * (((N : ℤ) * (q : ℤ) : ℤ) : ℝ) = (N : ℝ) * (p : ℝ) := by
        push_cast; field_simp [hqne]
      have hlin : ∀ j : ℕ, (p : ℝ) / (q : ℝ) * ((((j + 1 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ) -
          (p : ℝ) / (q : ℝ) * (((j : ℤ) * (q : ℤ) : ℤ) : ℝ) = (p : ℝ) := fun j ↦ by
        push_cast; field_simp [hqne]; ring
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc := htele_contra (fun n ↦ u n / (2 * Real.pi) - (p : ℝ) / (q : ℝ) * (n : ℝ))
          fun j ↦ by
            have := hu_birk (q : ℤ) 0 ((j : ℤ) * (q : ℤ)) (-p) (by push_cast; linarith)
            rw [show (q : ℤ) + (j : ℤ) * (q : ℤ) = ((j + 1 : ℕ) : ℤ) * (q : ℤ) by
              push_cast; ring, zero_add, Int.cast_neg] at this
            linarith [hlin j]
        simp only [Int.cast_zero, mul_zero, sub_zero, hNq_div, hNlin] at hc; linarith
      · have hc := htele_contra (fun n ↦ (p : ℝ) / (q : ℝ) * (n : ℝ) - u n / (2 * Real.pi))
          fun j ↦ by
            have := hu_birk 0 (q : ℤ) ((j : ℤ) * (q : ℤ)) p (by linarith)
            rw [zero_add, show (q : ℤ) + (j : ℤ) * (q : ℤ) = ((j + 1 : ℕ) : ℤ) * (q : ℤ) by
              push_cast; ring] at this
            linarith [hlin j]
        simp only [Int.cast_zero, mul_zero, zero_sub, hNq_div, hNlin] at hc; linarith
    have hu_perq : ∀ n : ℤ, u (n + (q : ℤ)) = u n + 2 * Real.pi * (p : ℝ) := fun n ↦ by
      have hn := hu_birk.add_period_of_eq (n₀ := 0) (by simpa using hu0_div) n
      have hmul := congrArg (fun t ↦ 2 * Real.pi * t) hn
      rwa [mul_div_cancel₀ _ h2pi_pos.ne', mul_add, mul_div_cancel₀ _ h2pi_pos.ne'] at hmul
    have hsum_per : ∀ f : ℤ → ℝ, (∀ n : ℤ, f (n + (q : ℤ)) = f n + 2 * Real.pi * (p : ℝ)) →
        ∀ k : ℕ, twistSegmentAction F S f 0 ((k * q : ℕ) : ℤ) =
          (k : ℝ) * twistSegmentAction F S f 0 (q : ℤ) := fun f hf k ↦ by
      induction k with
      | zero => simp [twistSegmentAction_apply]
      | succ k ih =>
        rw [← twistSegmentAction_add F S f (b := ((k * q : ℕ) : ℤ))
            (by positivity) (by push_cast; nlinarith), ih,
          show (((k + 1) * q : ℕ) : ℤ) = ((k * q : ℕ) : ℤ) + (q : ℤ) by push_cast; ring,
          h.twistSegmentAction_periodic_window hq0 hf ((k * q : ℕ) : ℤ)]
        push_cast; ring
    have hxu : twistSegmentAction F S x 0 (q : ℤ) ≤ twistSegmentAction F S u 0 (q : ℤ) := by
      simpa [x, twistPeriodicAction_apply, funext (twistPeriodicLift_eq_of_add_q hq0 hu_perq)]
        using hv (fun i : Fin q ↦ u (i : ℤ))
    calc twistSegmentAction F S x 0 ((N * q : ℕ) : ℤ)
        = (N : ℝ) * twistSegmentAction F S x 0 (q : ℤ) := hsum_per x hxper N
      _ ≤ (N : ℝ) * twistSegmentAction F S u 0 (q : ℤ) :=
        mul_le_mul_of_nonneg_left hxu (Nat.cast_nonneg N)
      _ = twistSegmentAction F S u 0 ((N * q : ℕ) : ℤ) := (hsum_per u hu_perq N).symm
      _ ≤ twistPeriodicAction F S ((N : ℤ) * p) (N * q) w := by
        simpa [u, twistPeriodicAction_apply] using hu_min w
  rw [isTwistActionMinimizer_iff]
  intro a b hab y hya hyb
  obtain ⟨N, hN_ge⟩ := exists_nat_ge (b - a)
  set M : ℕ := max N 1
  have hM1 : 1 ≤ M := le_max_right N 1
  have hMq0 : 0 < M * q := Nat.mul_pos hM1 hq0
  have hba : b ≤ a + ((M * q : ℕ) : ℤ) := by
    have hNM : (N : ℤ) ≤ (M : ℤ) := by exact_mod_cast le_max_left N 1
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    push_cast; nlinarith
  have hxperMq : ∀ n : ℤ, x (n + ((M * q : ℕ) : ℤ)) =
      x n + 2 * Real.pi * (((M : ℤ) * p : ℤ) : ℝ) := fun n ↦ by
    have := int_periodic_add_mul hxper n (M : ℤ)
    rw [show ((M * q : ℕ) : ℤ) = (M : ℤ) * (q : ℤ) by push_cast; ring, this]; push_cast; ring
  let z0 : ℤ → ℝ := fun k ↦ if k ≤ b then y k else x k
  let w_fin : Fin (M * q) → ℝ := fun i ↦ z0 (a + (i : ℤ))
  let y_shift : ℤ → ℝ := twistPeriodicLift ((M : ℤ) * p) (M * q) w_fin
  let yt : ℤ → ℝ := fun n ↦ y_shift (n - a)
  have hyt_Ico : ∀ k : ℤ, a ≤ k → k < a + ((M * q : ℕ) : ℤ) → yt k = z0 k := fun k hka hkb ↦ by
    let idx : Fin (M * q) := ⟨Int.toNat (k - a), by omega⟩
    have hidx : (idx : ℤ) = k - a := Int.toNat_of_nonneg (by omega)
    dsimp only [yt, y_shift]
    rw [← hidx, twistPeriodicLift_coe_fin]; dsimp only [w_fin]; rw [hidx, add_sub_cancel]
  have hyt_end : yt (a + ((M * q : ℕ) : ℤ)) = x (a + ((M * q : ℕ) : ℤ)) := by
    dsimp only [yt, y_shift]
    rw [add_sub_cancel_left]
    conv_lhs => rw [show ((M * q : ℕ) : ℤ) = 0 + ((M * q : ℕ) : ℤ) by ring]
    rw [twistPeriodicLift_add_q ((M : ℤ) * p) hMq0 w_fin 0]
    have h0 : twistPeriodicLift ((M : ℤ) * p) (M * q) w_fin 0 = y a := by
      simpa [w_fin, z0, hab] using twistPeriodicLift_coe_fin ((M : ℤ) * p) w_fin ⟨0, hMq0⟩
    rw [h0, hya, hxperMq a]
  have hyt_ab : twistSegmentAction F S yt a b = twistSegmentAction F S y a b := by
    simp only [twistSegmentAction_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    have hk1 : yt k = y k := by rw [hyt_Ico k hk.1 (by omega)]; simp [z0, hk.2.le]
    have hk2 : yt (k + 1) = y (k + 1) := by
      by_cases hlt : k + 1 < a + ((M * q : ℕ) : ℤ)
      · rw [hyt_Ico (k + 1) (by omega) hlt]; simp [z0, show k + 1 ≤ b by omega]
      · have heq : k + 1 = a + ((M * q : ℕ) : ℤ) := by omega
        rw [heq, hyt_end, ← show b = a + ((M * q : ℕ) : ℤ) by omega, hyb]
    rw [hk1, hk2]
  have hyt_bc : twistSegmentAction F S yt b (a + ((M * q : ℕ) : ℤ)) =
      twistSegmentAction F S x b (a + ((M * q : ℕ) : ℤ)) := by
    simp only [twistSegmentAction_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    have hk1 : yt k = x k := by
      rw [hyt_Ico k (hab.trans hk.1) hk.2]
      by_cases hkb : k = b
      · subst hkb; simp [z0, hyb]
      · simp [z0, show ¬ k ≤ b by omega]
    have hk2 : yt (k + 1) = x (k + 1) := by
      by_cases hlt : k + 1 < a + ((M * q : ℕ) : ℤ)
      · rw [hyt_Ico (k + 1) (by omega) hlt]; simp [z0, show ¬ k + 1 ≤ b by omega]
      · rw [show k + 1 = a + ((M * q : ℕ) : ℤ) by omega, hyt_end]
    rw [hk1, hk2]
  have hle_tot : twistSegmentAction F S x a (a + ((M * q : ℕ) : ℤ)) ≤
      twistSegmentAction F S yt a (a + ((M * q : ℕ) : ℤ)) := by
    rw [h.twistSegmentAction_periodic_window hMq0 hxperMq a,
      show twistSegmentAction F S yt a (a + ((M * q : ℕ) : ℤ)) =
        twistPeriodicAction F S ((M : ℤ) * p) (M * q) w_fin by
        simpa [yt, sub_eq_add_neg, twistPeriodicAction_apply] using
          twistSegmentAction_shift F S y_shift a (a + ((M * q : ℕ) : ℤ)) (-a)]
    exact hmul_min M hM1 w_fin
  rw [← twistSegmentAction_add F S x hab hba, ← twistSegmentAction_add F S yt hab hba,
    hyt_ab, hyt_bc] at hle_tot
  linarith

/-- **Existence of `(p, q)`-periodic Aubry–Mather action minimizers.** -/
theorem IsExactMonotoneTwistMap.exists_periodicTwistMinimizer
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (hcoer : IsCoerciveTwistGenerating F S)
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ x : ℤ → ℝ,
      x 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      IsTwistActionMinimizer F S x ∧
      IsTwistStationaryConfig F S x ∧
      IsStrictlyBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi)) ∧
      IsPeriodicBirkhoffOrbit p (q : ℤ) (fun n : ℤ ↦ x n / (2 * Real.pi)) ∧
      birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi)) = (p : ℝ) / (q : ℝ) := by
  obtain ⟨v, hv0, hvmin⟩ := h.exists_global_periodic_minimizer hcoer p hq
  let x : ℤ → ℝ := twistPeriodicLift p q v
  have hq0 : 0 < q := hq
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmin := h.isTwistActionMinimizer_of_periodic_minimizer hcoer hq hvmin
  have hsbirk := h.isStrictlyBirkhoffOrbit_of_periodic_minimizer hq hvmin
  have hpbirk : IsPeriodicBirkhoffOrbit p (q : ℤ) (fun n : ℤ ↦ x n / (2 * Real.pi)) := by
    refine ⟨by exact_mod_cast hq, hsbirk.isBirkhoffOrbit, fun n ↦ ?_⟩
    dsimp only [x]
    rw [twistPeriodicLift_add_q p hq0 v n, add_div, mul_div_cancel_left₀ _ h2pi_pos.ne']
  exact ⟨x, by simpa [x] using (twistPeriodicLift_coe_fin p v ⟨0, hq0⟩).symm ▸ hv0,
    hmin, hmin.isTwistStationaryConfig h, hsbirk, hpbirk,
    by simpa using hpbirk.birkhoffRotationNumber_eq⟩

/-- **Full Aubry–Mather Theorem.** For every exact monotone twist map with coercive generating
function and every rotation number `ω : ℝ`, there exists an action-minimizing stationary Birkhoff
orbit `x : ℤ → ℝ` with `x 0 ∈ [0, 2π]`, rotation number `ω`, and uniform drift bound
`|x (n + k) - x n - 2π ω k| ≤ 2π`. -/
theorem IsExactMonotoneTwistMap.exists_aubryMatherTwistMinimizer
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (hcoer : IsCoerciveTwistGenerating F S) (ω : ℝ) :
    ∃ x : ℤ → ℝ,
      x 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      IsTwistActionMinimizer F S x ∧
      IsTwistStationaryConfig F S x ∧
      IsBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi)) ∧
      birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi)) = ω ∧
      ∀ n k : ℤ, |x (n + k) - x n - 2 * Real.pi * ω * (k : ℝ)| ≤ 2 * Real.pi := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let q_seq : ℕ → ℕ := fun j ↦ j + 1
  let p_seq : ℕ → ℤ := fun j ↦ ⌊((q_seq j : ℕ) : ℝ) * ω⌋
  have happrox : ∀ j : ℕ, ∃ x : ℤ → ℝ,
      x 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ IsTwistActionMinimizer F S x ∧
      IsBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi)) ∧
      birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi)) =
        (p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ) := fun j ↦ by
    obtain ⟨x, hx0, hmin, _, hsbirk, _, hrot⟩ :=
      h.exists_periodicTwistMinimizer hcoer (p_seq j) (Nat.succ_pos j)
    exact ⟨x, hx0, hmin, hsbirk.isBirkhoffOrbit, hrot⟩
  choose xs hxs0 hxsmin hxsbirk hxsrot using happrox
  have hrho_dist : ∀ j : ℕ, |(p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ) - ω| ≤
      1 / ((q_seq j : ℕ) : ℝ) := fun j ↦ by
    have hqpos : (0 : ℝ) < ((q_seq j : ℕ) : ℝ) := by positivity
    rw [show (p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ) - ω =
        ((p_seq j : ℝ) - ((q_seq j : ℕ) : ℝ) * ω) / ((q_seq j : ℕ) : ℝ) by
          field_simp [hqpos.ne'],
      abs_div, abs_of_pos hqpos]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [Int.sub_one_lt_floor (((q_seq j : ℕ) : ℝ) * ω)],
       by linarith [Int.floor_le (((q_seq j : ℕ) : ℝ) * ω)]⟩) hqpos.le
  have hrho_tendsto :
      Tendsto (fun j : ℕ ↦ (p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ)) atTop (𝓝 ω) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun j ↦ by simpa [Real.dist_eq, q_seq] using hrho_dist j)
      ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1))
  let B : ℤ → ℝ := fun n ↦ 2 * Real.pi * (|(n : ℝ)| * (|ω| + 1) + 1)
  let P : Set (ℤ → ℝ) := Set.pi Set.univ fun n : ℤ ↦ Set.Icc (-B n) (2 * Real.pi + B n)
  have hxs_mem : ∀ j : ℕ, xs j ∈ P := fun j n _ ↦ by
    have hdev := (hxsbirk j).abs_sub_sub_mul_birkhoffRotationNumber_le_one 0 n
    rw [zero_add, hxsrot j] at hdev
    have hq1 : 1 / ((q_seq j : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos j
    have hr := abs_le.mp ((hrho_dist j).trans hq1)
    have h1 : |((p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ))| ≤ |ω| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le ω], by linarith [le_abs_self ω]⟩
    have hmul : |(xs j n - xs j 0) -
        2 * Real.pi * ((n : ℝ) * ((p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ)))| ≤ 2 * Real.pi := by
      calc |(xs j n - xs j 0) -
              2 * Real.pi * ((n : ℝ) * ((p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ)))|
          = |2 * Real.pi * (xs j n / (2 * Real.pi) - xs j 0 / (2 * Real.pi) -
              (n : ℝ) * ((p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ)))| := by
            congr 1; field_simp [h2pi_pos.ne']
        _ = 2 * Real.pi * |xs j n / (2 * Real.pi) - xs j 0 / (2 * Real.pi) -
              (n : ℝ) * ((p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ))| := by
            rw [abs_mul, abs_of_pos h2pi_pos]
        _ ≤ 2 * Real.pi * 1 := mul_le_mul_of_nonneg_left hdev h2pi_pos.le
        _ = 2 * Real.pi := mul_one _
    have hprod : |(n : ℝ) * ((p_seq j : ℝ) / ((q_seq j : ℕ) : ℝ))| ≤ |(n : ℝ)| * (|ω| + 1) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    rw [abs_le] at hmul hprod
    exact ⟨by dsimp only [B]; nlinarith [(hxs0 j).1], by dsimp only [B]; nlinarith [(hxs0 j).2]⟩
  obtain ⟨x, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact hxs_mem
  have hx_pt : ∀ n : ℤ, Tendsto (fun j : ℕ ↦ xs (φ j) n) atTop (𝓝 (x n)) :=
    fun n ↦ (tendsto_pi_nhds.mp hφ_lim) n
  have hx0 : x 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    isClosed_Icc.mem_of_tendsto (hx_pt 0) (Eventually.of_forall fun j ↦ hxs0 (φ j))
  have hxmin : IsTwistActionMinimizer F S x :=
    isTwistActionMinimizer_iff.mpr fun a b hab y hya hyb ↦ by
      let yseq : ℕ → ℤ → ℝ := fun j n ↦
        if n = a then xs (φ j) a else if n = b then xs (φ j) b else y n
      have hy_pt : ∀ n : ℤ, Tendsto (fun j : ℕ ↦ yseq j n) atTop (𝓝 (y n)) := fun n ↦ by
        dsimp only [yseq]; split_ifs with h1 h2
        · rw [h1, hya]; exact hx_pt a
        · rw [h2, hyb]; exact hx_pt b
        · exact tendsto_const_nhds
      have hact_lim : ∀ (u : ℕ → ℤ → ℝ) (v : ℤ → ℝ),
          (∀ n, Tendsto (fun j ↦ u j n) atTop (𝓝 (v n))) →
          Tendsto (fun j ↦ twistSegmentAction F S (u j) a b) atTop
            (𝓝 (twistSegmentAction F S v a b)) := fun u v huv ↦ by
        simp only [twistSegmentAction_apply]
        exact tendsto_finset_sum_real _ fun k _ ↦
          h.contDiff_uncurry_twistGeneratingFunction.continuous.continuousAt.tendsto.comp
            ((huv k).prodMk_nhds (huv (k + 1)))
      refine le_of_tendsto_of_tendsto' (hact_lim (fun j ↦ xs (φ j)) x hx_pt)
        (hact_lim yseq y hy_pt) fun j ↦
          isTwistActionMinimizer_iff.mp (hxsmin (φ j)) a b hab (yseq j) (by simp [yseq]) ?_
      by_cases heq : b = a
      · subst heq; simp [yseq]
      · simp [yseq, heq]
  have hxbirk : IsBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi)) := fun n₁ n₂ k m hlt ↦ by
    have hev : ∀ᶠ j in atTop,
        xs (φ j) n₁ / (2 * Real.pi) + (m : ℝ) < xs (φ j) n₂ / (2 * Real.pi) :=
      (((hx_pt n₁).div_const (2 * Real.pi)).add tendsto_const_nhds).eventually_lt
        ((hx_pt n₂).div_const (2 * Real.pi)) hlt
    exact le_of_tendsto_of_tendsto
      (((hx_pt (n₁ + k)).div_const (2 * Real.pi)).add tendsto_const_nhds)
      ((hx_pt (n₂ + k)).div_const (2 * Real.pi))
      (hev.mono fun j hj ↦ hxsbirk (φ j) n₁ n₂ k m hj)
  have hdev : ∀ n k : ℤ, |x (n + k) - x n - 2 * Real.pi * ω * (k : ℝ)| ≤ 2 * Real.pi :=
    fun n k ↦ by
      have hlim : Tendsto
          (fun j ↦ |xs (φ j) (n + k) - xs (φ j) n -
            2 * Real.pi * ((p_seq (φ j) : ℝ) / ((q_seq (φ j) : ℕ) : ℝ)) * (k : ℝ)|)
          atTop (𝓝 |x (n + k) - x n - 2 * Real.pi * ω * (k : ℝ)|) :=
        (((hx_pt (n + k)).sub (hx_pt n)).sub
          ((tendsto_const_nhds.mul (hrho_tendsto.comp hφ_mono.tendsto_atTop)).mul
            tendsto_const_nhds)).abs
      refine le_of_tendsto' hlim fun j ↦ ?_
      have hd := (hxsbirk (φ j)).abs_sub_sub_mul_birkhoffRotationNumber_le_one n k
      rw [hxsrot (φ j)] at hd
      calc |xs (φ j) (n + k) - xs (φ j) n -
              2 * Real.pi * ((p_seq (φ j) : ℝ) / ((q_seq (φ j) : ℕ) : ℝ)) * (k : ℝ)|
          = |2 * Real.pi * (xs (φ j) (n + k) / (2 * Real.pi) - xs (φ j) n / (2 * Real.pi) -
              (k : ℝ) * ((p_seq (φ j) : ℝ) / ((q_seq (φ j) : ℕ) : ℝ)))| := by
            congr 1; field_simp [h2pi_pos.ne']
        _ = 2 * Real.pi * |xs (φ j) (n + k) / (2 * Real.pi) - xs (φ j) n / (2 * Real.pi) -
              (k : ℝ) * ((p_seq (φ j) : ℝ) / ((q_seq (φ j) : ℕ) : ℝ))| := by
            rw [abs_mul, abs_of_pos h2pi_pos]
        _ ≤ 2 * Real.pi * 1 := mul_le_mul_of_nonneg_left hd h2pi_pos.le
        _ = 2 * Real.pi := mul_one _
  have hxrot : birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi)) = ω := by
    refine birkhoffRotationNumber_eq_of_tendsto ((tendsto_add_atTop_iff_nat 1).mp ?_)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1))
    dsimp only [Function.comp_def]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.dist_eq, show (x ((n + 1 : ℕ) : ℤ) / (2 * Real.pi) - x 0 / (2 * Real.pi)) /
        ((n + 1 : ℕ) : ℝ) - ω =
        (x (0 + ((n + 1 : ℕ) : ℤ)) - x 0 -
          2 * Real.pi * ω * (((n + 1 : ℕ) : ℤ) : ℝ)) /
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) by
          rw [zero_add]; push_cast; field_simp [h2pi_pos.ne', hn_pos.ne'],
      abs_div, abs_of_pos (mul_pos h2pi_pos hn_pos)]
    calc |x (0 + ((n + 1 : ℕ) : ℤ)) - x 0 -
            2 * Real.pi * ω * (((n + 1 : ℕ) : ℤ) : ℝ)| /
          (2 * Real.pi * ((n + 1 : ℕ) : ℝ))
        ≤ (2 * Real.pi) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (hdev 0 ((n + 1 : ℕ) : ℤ)) (mul_pos h2pi_pos hn_pos).le
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by field_simp [h2pi_pos.ne', hn_pos.ne']
  exact ⟨x, hx0, hxmin, hxmin.isTwistStationaryConfig h, hxbirk, hxrot, hdev⟩

/-! ### Aubry–Mather Invariant Sets, Mather Lipschitz Graphs, and Invariant Measures -/

/-- The cylinder closure of a configuration's phase-space orbit `n ↦ (x_n / 2π mod 1, y_n)` in
`UnitAddCircle × ℝ`. -/
def twistOrbitCylinderClosure (F : ℝ × ℝ → ℝ × ℝ) (x : ℤ → ℝ) : Set (UnitAddCircle × ℝ) :=
  closure (Set.range fun n : ℤ ↦
    (((x n / (2 * Real.pi) : ℝ) : UnitAddCircle), twistOrbitMomentum F x n))

/-- Definitional equality for `Dynamics.twistOrbitCylinderClosure`. -/
theorem twistOrbitCylinderClosure_def (F : ℝ × ℝ → ℝ × ℝ) (x : ℤ → ℝ) :
    twistOrbitCylinderClosure F x =
      closure (Set.range fun n : ℤ ↦
        (((x n / (2 * Real.pi) : ℝ) : UnitAddCircle), twistOrbitMomentum F x n)) := by rfl

private lemma isBirkhoffOrbit_total_translate {z : ℤ → ℝ} (hz : IsBirkhoffOrbit z)
    (n₁ n₂ m : ℤ) :
    (∀ r : ℤ, z (n₁ + r) + (m : ℝ) ≤ z (n₂ + r)) ∨
      (∀ r : ℤ, z (n₂ + r) ≤ z (n₁ + r) + (m : ℝ)) := by
  by_cases hall : ∀ r : ℤ, z (n₁ + r) + (m : ℝ) = z (n₂ + r)
  · exact Or.inl fun r ↦ (hall r).le
  · push Not at hall; obtain ⟨r₀, hr₀⟩ := hall
    rcases lt_or_gt_of_ne hr₀ with hlt | hgt
    · exact Or.inl fun r ↦ by
        simpa [show n₁ + r₀ + (r - r₀) = n₁ + r by ring,
          show n₂ + r₀ + (r - r₀) = n₂ + r by ring] using
          hz (n₁ + r₀) (n₂ + r₀) (r - r₀) m hlt
    · exact Or.inr fun r ↦ by
        have := hz (n₂ + r₀) (n₁ + r₀) (r - r₀) (-m) (by push_cast; linarith)
        rw [show n₂ + r₀ + (r - r₀) = n₂ + r by ring,
          show n₁ + r₀ + (r - r₀) = n₁ + r by ring, Int.cast_neg] at this; linarith

/-- **Mather Lipschitz Graph Theorem and Invariant Measure.** For every stationary Birkhoff
configuration `x : ℤ → ℝ` of an exact monotone twist map `F`, its cylinder orbit closure
`M := twistOrbitCylinderClosure F x` is nonempty, compact, `twistCylinderMap F`-invariant, a
Lipschitz graph over `UnitAddCircle` (`Set.InjOn Prod.fst M`), and supports a
`twistCylinderMap F`-invariant regular Borel probability measure `μ`. -/
theorem IsExactMonotoneTwistMap.twistOrbitCylinderClosure_lipschitz_graph
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) {x : ℤ → ℝ}
    (hstat : IsTwistStationaryConfig F S x)
    (hbirk : IsBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi))) :
    let M := twistOrbitCylinderClosure F x
    M.Nonempty ∧
    IsCompact M ∧
    twistCylinderMap F '' M = M ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ ∈ M, ∀ z₂ ∈ M, |z₁.2 - z₂.2| ≤ L * dist z₁.1 z₂.1) ∧
    Set.InjOn Prod.fst M ∧
    ∃ μ : Measure (UnitAddCircle × ℝ),
      MeasurePreserving (twistCylinderMap F) μ μ ∧
      Measure.Regular μ ∧
      IsProbabilityMeasure μ ∧
      Measure.support μ ⊆ M := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set ω : ℝ := birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi))
  set Mstep : ℝ := 2 * Real.pi * (|ω| + 1)
  have hstep : ∀ n : ℤ, |x (n + 1) - x n| ≤ Mstep := fun n ↦ by
    have hd := hbirk.abs_sub_sub_mul_birkhoffRotationNumber_le_one n 1
    simp only [Int.cast_one, one_mul] at hd
    have h1 : |x (n + 1) / (2 * Real.pi) - x n / (2 * Real.pi)| ≤ |ω| + 1 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hd).1, neg_abs_le ω],
        by linarith [(abs_le.mp hd).2, le_abs_self ω]⟩
    calc |x (n + 1) - x n|
        = |2 * Real.pi * (x (n + 1) / (2 * Real.pi) - x n / (2 * Real.pi))| := by
          congr 1; field_simp [h2pi_pos.ne']
      _ = 2 * Real.pi * |x (n + 1) / (2 * Real.pi) - x n / (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos h2pi_pos]
      _ ≤ Mstep := mul_le_mul_of_nonneg_left h1 h2pi_pos.le
  let orb : ℤ → UnitAddCircle × ℝ := fun n ↦
    (((x n / (2 * Real.pi) : ℝ) : UnitAddCircle), twistOrbitMomentum F x n)
  let M : Set (UnitAddCircle × ℝ) := twistOrbitCylinderClosure F x
  have hM_ne : M.Nonempty := ⟨orb 0, subset_closure ⟨0, rfl⟩⟩
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_Icc (a := -Mstep) (b := 2 * Real.pi + Mstep))).exists_bound_of_continuousOn
    h.contDiff_uncurry_twistFiberInv.continuous.continuousOn
  have hM_comp : IsCompact M := by
    have hbox : IsCompact (Set.univ ×ˢ Set.Icc (-max B 0) (max B 0) : Set (UnitAddCircle × ℝ)) :=
      isCompact_univ.prod isCompact_Icc
    refine hbox.of_isClosed_subset isClosed_closure (closure_minimal
      (Set.range_subset_iff.mpr fun n ↦ ⟨Set.mem_univ _, ?_⟩) hbox.isClosed)
    obtain ⟨m, hm⟩ := exists_shift_mem_Icc_two_pi (x n)
    have hst := abs_le.mp (hstep n)
    have hbd := hB (x n + 2 * Real.pi * (m : ℝ), x (n + 1) + 2 * Real.pi * (m : ℝ))
      ⟨hm, ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
    rw [Function.uncurry_apply_pair, h.twistFiberInv_add_int_mul_two_pi, Real.norm_eq_abs] at hbd
    simp only [twistOrbitMomentum_apply]
    exact abs_le.mp (hbd.trans (le_max_left B 0))
  have horb_map : ∀ n : ℤ, twistCylinderMap F (orb n) = orb (n + 1) := fun n ↦ by
    simp only [orb]
    rw [h.twistCylinderMap_coe, (h.isTwistStationaryConfig_iff_orbit x).mp hstat n]
  have hM_inv : twistCylinderMap F '' M = M := by
    have hcont := h.continuous_twistCylinderMap
    refine Set.Subset.antisymm ((image_closure_subset_closure_image hcont).trans (closure_mono ?_))
      (closure_minimal ?_ (hM_comp.image hcont).isClosed)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n + 1, (horb_map n).symm⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨orb (n - 1), subset_closure ⟨n - 1, rfl⟩, by rw [horb_map (n - 1), sub_add_cancel]⟩
  obtain ⟨K, hKnn, hK⟩ := h.abs_sub_twistOrbitMomentum_le_of_le Mstep
  have hstat_trans : ∀ n₀ m : ℤ,
      IsTwistStationaryConfig F S (fun r ↦ x (n₀ + r) + 2 * Real.pi * (m : ℝ)) :=
    fun n₀ m ↦ isTwistStationaryConfig_iff.mpr fun r ↦ by
      rw [show n₀ + (r - 1) = (n₀ + r) - 1 by ring, show n₀ + (r + 1) = (n₀ + r) + 1 by ring,
        h.deriv_snd_twistGeneratingFunction, (h.hasDerivAt_fst_twistGeneratingFunction _ _).deriv,
        h.twistFiberInv_add_int_mul_two_pi, h.snd_add_int_mul_two_pi,
        h.twistFiberInv_add_int_mul_two_pi]
      have hs := isTwistStationaryConfig_iff.mp hstat (n₀ + r)
      rwa [h.deriv_snd_twistGeneratingFunction,
        (h.hasDerivAt_fst_twistGeneratingFunction _ _).deriv] at hs
  have hstep_trans : ∀ n₀ m r : ℤ, |(x (n₀ + (r + 1)) + 2 * Real.pi * (m : ℝ)) -
      (x (n₀ + r) + 2 * Real.pi * (m : ℝ))| ≤ Mstep := fun n₀ m r ↦ by
    rw [show (x (n₀ + (r + 1)) + 2 * Real.pi * (m : ℝ)) -
      (x (n₀ + r) + 2 * Real.pi * (m : ℝ)) = x ((n₀ + r) + 1) - x (n₀ + r) by
      rw [add_assoc]; ring]
    exact hstep (n₀ + r)
  have hlip_orb : ∀ n₁ n₂ : ℤ,
      |(orb n₁).2 - (orb n₂).2| ≤ (2 * Real.pi * K) * dist (orb n₁).1 (orb n₂).1 :=
    fun n₁ n₂ ↦ by
      let m : ℤ := -round ((x n₁ - x n₂) / (2 * Real.pi))
      let u : ℤ → ℝ := fun r ↦ x (n₁ + r) + 2 * Real.pi * (m : ℝ)
      let v : ℤ → ℝ := fun r ↦ x (n₂ + r)
      have hmu : twistOrbitMomentum F u 0 = twistOrbitMomentum F x n₁ := by
        simpa [twistOrbitMomentum_apply, u] using
          h.twistFiberInv_add_int_mul_two_pi (x n₁) (x (n₁ + 1)) m
      have hmv : twistOrbitMomentum F v 0 = twistOrbitMomentum F x n₂ := by
        simp [twistOrbitMomentum_apply, v]
      have hbound :
          |twistOrbitMomentum F x n₁ - twistOrbitMomentum F x n₂| ≤ K * |u 0 - v 0| := by
        rcases isBirkhoffOrbit_total_translate hbirk n₁ n₂ m with hle | hge
        · have huv : ∀ r, u r ≤ v r := fun r ↦ by
            have := mul_le_mul_of_nonneg_left (hle r) h2pi_pos.le
            rwa [mul_add, mul_div_cancel₀ _ h2pi_pos.ne', mul_div_cancel₀ _ h2pi_pos.ne'] at this
          have h0 := hK (hstat_trans n₁ m) (by simpa using hstat_trans n₂ 0) huv
            (hstep_trans n₁ m) (by simpa using hstep_trans n₂ 0) 0
          rw [hmu, hmv] at h0
          rw [abs_sub_comm (u 0) (v 0), abs_of_nonneg (sub_nonneg.mpr (huv 0))]
          exact h0
        · have hvu : ∀ r, v r ≤ u r := fun r ↦ by
            have := mul_le_mul_of_nonneg_left (hge r) h2pi_pos.le
            rwa [mul_add, mul_div_cancel₀ _ h2pi_pos.ne', mul_div_cancel₀ _ h2pi_pos.ne'] at this
          have h0 := hK (by simpa using hstat_trans n₂ 0) (hstat_trans n₁ m) hvu
            (by simpa using hstep_trans n₂ 0) (hstep_trans n₁ m) 0
          rw [hmu, hmv, abs_sub_comm] at h0
          rw [abs_of_nonneg (sub_nonneg.mpr (hvu 0))]
          exact h0
      have hdist_eq : |u 0 - v 0| = 2 * Real.pi * dist (orb n₁).1 (orb n₂).1 := by
        simp only [orb, dist_eq_norm, ← QuotientAddGroup.mk_sub,
          show x n₁ / (2 * Real.pi) - x n₂ / (2 * Real.pi) =
            (x n₁ - x n₂) / (2 * Real.pi) by ring,
          UnitAddCircle.norm_eq]
        calc |u 0 - v 0|
            = |2 * Real.pi * ((x n₁ - x n₂) / (2 * Real.pi) -
                (round ((x n₁ - x n₂) / (2 * Real.pi)) : ℝ))| := by
              congr 1; simp only [u, v, add_zero, m, Int.cast_neg]; field_simp [h2pi_pos.ne']; ring
          _ = 2 * Real.pi * |(x n₁ - x n₂) / (2 * Real.pi) -
                (round ((x n₁ - x n₂) / (2 * Real.pi)) : ℝ)| := by
              rw [abs_mul, abs_of_pos h2pi_pos]
      rw [hdist_eq] at hbound; simpa [orb, mul_assoc, mul_left_comm, mul_comm] using hbound
  have hlip_M : ∀ z₁ ∈ M, ∀ z₂ ∈ M, |z₁.2 - z₂.2| ≤ (2 * Real.pi * K) * dist z₁.1 z₂.1 := by
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨s₁, hs₁_mem, hs₁_lim⟩ := mem_closure_iff_seq_limit.mp hz₁
    obtain ⟨s₂, hs₂_mem, hs₂_lim⟩ := mem_closure_iff_seq_limit.mp hz₂
    choose n₁ hn₁ using hs₁_mem; choose n₂ hn₂ using hs₂_mem
    refine le_of_tendsto_of_tendsto'
      ((((continuous_snd.tendsto z₁).comp hs₁_lim).sub
        ((continuous_snd.tendsto z₂).comp hs₂_lim)).abs)
      (tendsto_const_nhds.mul (((continuous_fst.tendsto z₁).comp hs₁_lim).dist
        ((continuous_fst.tendsto z₂).comp hs₂_lim)))
      fun j ↦ by
        simp only [Function.comp_apply, ← hn₁ j, ← hn₂ j]
        exact hlip_orb (n₁ j) (n₂ j)
  have hinj : Set.InjOn Prod.fst M := fun z₁ hz₁ z₂ hz₂ hfst ↦ by
    have h0 := hlip_M z₁ hz₁ z₂ hz₂; rw [hfst, dist_self, mul_zero] at h0
    exact Prod.ext hfst (sub_eq_zero.mp (abs_nonpos_iff.mp h0))
  obtain ⟨μ, hmp, hreg, hprob, hsupp⟩ :=
    MeasureTheory.exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
      hM_comp hM_ne h.continuous_twistCylinderMap.continuousOn
      (fun _ hz ↦ hM_inv ▸ Set.mem_image_of_mem _ hz) h.continuous_twistCylinderMap.measurable
  exact ⟨hM_ne, hM_comp, hM_inv, ⟨2 * Real.pi * K, by positivity, hlip_M⟩, hinj,
    ⟨μ, hmp, hreg, hprob, hsupp⟩⟩

/-- **Existence of Aubry–Mather Invariant Sets and Measures.** For every exact monotone twist map
with coercive generating function and every rotation number `ω : ℝ`, there exist an
action-minimizing Birkhoff orbit `x` of rotation number `ω` and a regular Borel probability measure
`μ` on `UnitAddCircle × ℝ` supported on the nonempty compact invariant Lipschitz graph
`twistOrbitCylinderClosure F x`. -/
theorem IsExactMonotoneTwistMap.exists_aubryMatherInvariantSet
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (hcoer : IsCoerciveTwistGenerating F S) (ω : ℝ) :
    ∃ (x : ℤ → ℝ) (μ : Measure (UnitAddCircle × ℝ)),
      IsTwistActionMinimizer F S x ∧
      IsTwistStationaryConfig F S x ∧
      IsBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi)) ∧
      birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi)) = ω ∧
      (twistOrbitCylinderClosure F x).Nonempty ∧
      IsCompact (twistOrbitCylinderClosure F x) ∧
      twistCylinderMap F '' twistOrbitCylinderClosure F x = twistOrbitCylinderClosure F x ∧
      Set.InjOn Prod.fst (twistOrbitCylinderClosure F x) ∧
      MeasurePreserving (twistCylinderMap F) μ μ ∧
      Measure.Regular μ ∧
      IsProbabilityMeasure μ ∧
      Measure.support μ ⊆ twistOrbitCylinderClosure F x := by
  obtain ⟨x, -, hmin, hstat, hbirk, hrot, -⟩ := h.exists_aubryMatherTwistMinimizer hcoer ω
  obtain ⟨hne, hcomp, hinv, -, hinj, μ, hmp, hreg, hprob, hsupp⟩ :=
    h.twistOrbitCylinderClosure_lipschitz_graph hstat hbirk
  exact ⟨x, μ, hmin, hstat, hbirk, hrot, hne, hcomp, hinv, hinj, hmp, hreg, hprob, hsupp⟩

/-! ### Base Cases and Sharpness Counterexamples -/

/-- For the integrable Chirikov standard map (`k = 0`), every linear rotation sequence
`n ↦ 2π (ω n + θ)` is a global twist action minimizer. -/
theorem isTwistActionMinimizer_chirikovStandardMap_zero_linear (ω θ : ℝ) :
    IsTwistActionMinimizer (chirikovStandardMap 0) (chirikovPotential 0)
      (fun n : ℤ ↦ 2 * Real.pi * (ω * (n : ℝ) + θ)) :=
  isTwistActionMinimizer_iff.mpr fun a b hab y hya hyb ↦ by
  simp only [twistSegmentAction_apply, twistGeneratingFunction_chirikovStandardMap, zero_mul,
    sub_zero]
  have htel := sum_Ico_sub_telescope y hab
  have hcard : ((Finset.Ico a b).card : ℝ) * (2 * Real.pi * ω) = y b - y a := by
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hab), hya, hyb]
    push_cast; ring
  have hsq : 0 ≤ ∑ k ∈ Finset.Ico a b, ((y (k + 1) - y k) - 2 * Real.pi * ω) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ k ∈ Finset.Ico a b, ((y (k + 1) - y k) - 2 * Real.pi * ω) ^ 2 =
      ∑ k ∈ Finset.Ico a b, (y (k + 1) - y k) ^ 2 -
        2 * (2 * Real.pi * ω) * (∑ k ∈ Finset.Ico a b, (y (k + 1) - y k)) +
        ((Finset.Ico a b).card : ℝ) * (2 * Real.pi * ω) ^ 2 := by
    have hpt : ∑ k ∈ Finset.Ico a b, ((y (k + 1) - y k) - 2 * Real.pi * ω) ^ 2 =
        ∑ k ∈ Finset.Ico a b, ((y (k + 1) - y k) ^ 2 -
          2 * (2 * Real.pi * ω) * (y (k + 1) - y k) + (2 * Real.pi * ω) ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  have hlhs : ∑ k ∈ Finset.Ico a b,
      (1 / 2 : ℝ) * (2 * Real.pi * (ω * ((k + 1 : ℤ) : ℝ) + θ) -
        2 * Real.pi * (ω * (k : ℝ) + θ)) ^ 2 =
      (1 / 2 : ℝ) * (((Finset.Ico a b).card : ℝ) * (2 * Real.pi * ω) ^ 2) := by
    have hstep : ∀ k : ℤ, 2 * Real.pi * (ω * ((k + 1 : ℤ) : ℝ) + θ) -
        2 * Real.pi * (ω * (k : ℝ) + θ) = 2 * Real.pi * ω := fun k ↦ by push_cast; ring
    simp only [hstep, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hlhs, ← Finset.mul_sum]; rw [htel, ← hcard] at hexp; nlinarith

/-- For `chirikovStandardMap 0`, every linear rotation sequence `n ↦ 2π (ω n + θ)` is stationary,
strictly Birkhoff with rotation number `ω`, and has constant momentum `2π ω`. -/
theorem chirikovStandardMap_zero_linear_witness (ω θ : ℝ) :
    let x : ℤ → ℝ := fun n ↦ 2 * Real.pi * (ω * (n : ℝ) + θ)
    IsTwistStationaryConfig (chirikovStandardMap 0) (chirikovPotential 0) x ∧
    IsStrictlyBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi)) ∧
    birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi)) = ω ∧
    ∀ n : ℤ, twistOrbitMomentum (chirikovStandardMap 0) x n = 2 * Real.pi * ω := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let x : ℤ → ℝ := fun n ↦ 2 * Real.pi * (ω * (n : ℝ) + θ)
  have hres : (fun n : ℤ ↦ x n / (2 * Real.pi)) = linearBirkhoffOrbit ω θ := by
    ext n; simp only [x, linearBirkhoffOrbit_apply, mul_div_cancel_left₀ _ h2pi_pos.ne']; ring
  refine ⟨(isTwistActionMinimizer_chirikovStandardMap_zero_linear ω θ).isTwistStationaryConfig
      (isExactMonotoneTwistMap_chirikovStandardMap 0),
    hres ▸ isStrictlyBirkhoffOrbit_linearBirkhoffOrbit ω θ,
    hres ▸ birkhoffRotationNumber_linearBirkhoffOrbit ω θ, fun n ↦ ?_⟩
  simp only [twistOrbitMomentum_apply, twistFiberInv_chirikovStandardMap, zero_mul, sub_zero]
  push_cast; ring

/-- For `chirikovStandardMap 0`, every horizontal circle `UnitAddCircle × {2π ω}` is invariant
under `twistCylinderMap (chirikovStandardMap 0)`. -/
theorem twistCylinderMap_chirikovStandardMap_zero_invariant_circle (ω : ℝ) :
    twistCylinderMap (chirikovStandardMap 0) '' (Set.univ ×ˢ {2 * Real.pi * ω}) =
      Set.univ ×ˢ {2 * Real.pi * ω} := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  ext ⟨q, y⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · rintro ⟨⟨q', _⟩, rfl, heq⟩
    exact (congrArg Prod.snd heq).symm.trans (by
      simp [twistCylinderMap_apply, chirikovStandardMap_snd])
  · rintro rfl
    refine ⟨(q - (ω : UnitAddCircle), 2 * Real.pi * ω), rfl, ?_⟩
    have hq' : q - (ω : UnitAddCircle) =
        ((2 * Real.pi * unitCoord (q - (ω : UnitAddCircle)) / (2 * Real.pi) : ℝ) :
          UnitAddCircle) := by
      rw [mul_div_cancel_left₀ _ h2pi_pos.ne', coe_unitCoord]
    conv_lhs => rw [hq']
    rw [(isExactMonotoneTwistMap_chirikovStandardMap 0).twistCylinderMap_coe]
    refine Prod.ext ?_ (by simp [chirikovStandardMap_snd])
    simp only [chirikovStandardMap_fst, zero_mul, add_zero]
    rw [add_div, mul_div_cancel_left₀ _ h2pi_pos.ne', mul_div_cancel_left₀ _ h2pi_pos.ne',
      QuotientAddGroup.mk_add, coe_unitCoord, sub_add_cancel]

/-- For an irrational rotation number `ω`, the cylinder orbit closure of the linear orbit
`n ↦ 2π (ω n + θ)` under `chirikovStandardMap 0` is the entire invariant circle
`UnitAddCircle × {2π ω}`. -/
theorem twistOrbitCylinderClosure_chirikovStandardMap_zero_irrational {ω : ℝ}
    (hω : Irrational ω) (θ : ℝ) :
    twistOrbitCylinderClosure (chirikovStandardMap 0)
        (fun n : ℤ ↦ 2 * Real.pi * (ω * (n : ℝ) + θ)) =
      Set.univ ×ˢ {2 * Real.pi * ω} := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let x : ℤ → ℝ := fun n ↦ 2 * Real.pi * (ω * (n : ℝ) + θ)
  have hmom := (chirikovStandardMap_zero_linear_witness ω θ).2.2.2
  have hrange : (Set.range fun n : ℤ ↦
      (((x n / (2 * Real.pi) : ℝ) : UnitAddCircle),
        twistOrbitMomentum (chirikovStandardMap 0) x n)) =
      (Set.range fun n : ℤ ↦ (((ω * (n : ℝ) + θ : ℝ) : UnitAddCircle))) ×ˢ
        {2 * Real.pi * ω} := by
    ext ⟨q, y⟩
    simp only [Set.mem_range, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq, x, hmom,
      mul_div_cancel_left₀ _ h2pi_pos.ne']
    exact ⟨fun ⟨n, h1, h2⟩ ↦ ⟨⟨n, h1⟩, h2.symm⟩, fun ⟨⟨n, h1⟩, h2⟩ ↦ ⟨n, h1, h2.symm⟩⟩
  rw [twistOrbitCylinderClosure_def, hrange, closure_prod_eq, closure_singleton]
  have hrot : ∀ k : ℕ, (circleRotation ω)^[k] (θ : UnitAddCircle) =
      (((ω * (k : ℝ) + θ : ℝ) : UnitAddCircle)) := fun k ↦ by
    rw [circleRotation_iterate_coe, mul_comm]
  have hsub : (Set.range fun k : ℕ ↦ (circleRotation ω)^[k] (θ : UnitAddCircle)) ⊆
      Set.range fun n : ℤ ↦ (((ω * (n : ℝ) + θ : ℝ) : UnitAddCircle)) := by
    rintro _ ⟨k, rfl⟩; exact ⟨(k : ℤ), by simpa using (hrot k).symm⟩
  have hdense : closure (Set.range fun n : ℤ ↦ (((ω * (n : ℝ) + θ : ℝ) : UnitAddCircle))) =
      Set.univ :=
    Set.eq_univ_of_univ_subset
      (((isTransitivePoint_iff.mp
        (isTransitivePoint_circleRotation hω (θ : UnitAddCircle))).closure_eq) ▸
          closure_mono hsub)
  rw [hdense]

/-- Every Chirikov–Taylor standard map `chirikovStandardMap k` admits an action-minimizing
Birkhoff orbit for every rotation number `ω : ℝ`. -/
theorem exists_aubryMatherTwistMinimizer_chirikovStandardMap (k ω : ℝ) :
    ∃ x : ℤ → ℝ,
      x 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      IsTwistActionMinimizer (chirikovStandardMap k) (chirikovPotential k) x ∧
      IsTwistStationaryConfig (chirikovStandardMap k) (chirikovPotential k) x ∧
      IsBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi)) ∧
      birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi)) = ω ∧
      ∀ n m : ℤ, |x (n + m) - x n - 2 * Real.pi * ω * (m : ℝ)| ≤ 2 * Real.pi :=
  (isExactMonotoneTwistMap_chirikovStandardMap k).exists_aubryMatherTwistMinimizer
    (isCoerciveTwistGenerating_chirikovStandardMap k) ω

/-- Every Chirikov–Taylor standard map `chirikovStandardMap k` admits a nonempty compact invariant
Aubry–Mather graph and invariant Borel probability measure for every `ω : ℝ`. -/
theorem exists_aubryMatherInvariantSet_chirikovStandardMap (k ω : ℝ) :
    ∃ (x : ℤ → ℝ) (μ : Measure (UnitAddCircle × ℝ)),
      IsTwistActionMinimizer (chirikovStandardMap k) (chirikovPotential k) x ∧
      IsTwistStationaryConfig (chirikovStandardMap k) (chirikovPotential k) x ∧
      IsBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi)) ∧
      birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi)) = ω ∧
      (twistOrbitCylinderClosure (chirikovStandardMap k) x).Nonempty ∧
      IsCompact (twistOrbitCylinderClosure (chirikovStandardMap k) x) ∧
      twistCylinderMap (chirikovStandardMap k) ''
        twistOrbitCylinderClosure (chirikovStandardMap k) x =
        twistOrbitCylinderClosure (chirikovStandardMap k) x ∧
      Set.InjOn Prod.fst (twistOrbitCylinderClosure (chirikovStandardMap k) x) ∧
      MeasurePreserving (twistCylinderMap (chirikovStandardMap k)) μ μ ∧
      Measure.Regular μ ∧
      IsProbabilityMeasure μ ∧
      Measure.support μ ⊆ twistOrbitCylinderClosure (chirikovStandardMap k) x :=
  (isExactMonotoneTwistMap_chirikovStandardMap k).exists_aubryMatherInvariantSet
    (isCoerciveTwistGenerating_chirikovStandardMap k) ω

/-- Non-integrable witness (`k = 1`): `chirikovStandardMap 1` admits compact invariant
Aubry–Mather graphs and invariant Borel probability measures for every `ω : ℝ`. -/
theorem exists_aubryMatherInvariantSet_chirikovStandardMap_one (ω : ℝ) :
    ∃ (x : ℤ → ℝ) (μ : Measure (UnitAddCircle × ℝ)),
      IsTwistActionMinimizer (chirikovStandardMap 1) (chirikovPotential 1) x ∧
      IsTwistStationaryConfig (chirikovStandardMap 1) (chirikovPotential 1) x ∧
      IsBirkhoffOrbit (fun n : ℤ ↦ x n / (2 * Real.pi)) ∧
      birkhoffRotationNumber (fun n : ℤ ↦ x n / (2 * Real.pi)) = ω ∧
      (twistOrbitCylinderClosure (chirikovStandardMap 1) x).Nonempty ∧
      IsCompact (twistOrbitCylinderClosure (chirikovStandardMap 1) x) ∧
      twistCylinderMap (chirikovStandardMap 1) ''
        twistOrbitCylinderClosure (chirikovStandardMap 1) x =
        twistOrbitCylinderClosure (chirikovStandardMap 1) x ∧
      Set.InjOn Prod.fst (twistOrbitCylinderClosure (chirikovStandardMap 1) x) ∧
      MeasurePreserving (twistCylinderMap (chirikovStandardMap 1)) μ μ ∧
      Measure.Regular μ ∧
      IsProbabilityMeasure μ ∧
      Measure.support μ ⊆ twistOrbitCylinderClosure (chirikovStandardMap 1) x :=
  exists_aubryMatherInvariantSet_chirikovStandardMap 1 ω

/-- Sharpness witness: `stepBirkhoffOrbit` is a weak Birkhoff orbit that cannot be lifted to any
`CircleDeg1Lift` and, rescaled by `2π`, fails stationarity for `chirikovStandardMap 0`. -/
theorem not_isTwistStationaryConfig_chirikovStandardMap_zero_stepBirkhoff :
    IsBirkhoffOrbit stepBirkhoffOrbit ∧
      (¬ ∃ F : CircleDeg1Lift, ∀ n : ℤ, stepBirkhoffOrbit (n + 1) = F (stepBirkhoffOrbit n)) ∧
      ¬ IsTwistStationaryConfig (chirikovStandardMap 0) (chirikovPotential 0)
        (fun n : ℤ ↦ 2 * Real.pi * stepBirkhoffOrbit n) := by
  refine ⟨isBirkhoffOrbit_stepBirkhoffOrbit, not_exists_circleDeg1Lift_stepBirkhoffOrbit, ?_⟩
  intro hstat
  have h0 := isTwistStationaryConfig_iff.mp hstat 0
  rw [(isExactMonotoneTwistMap_chirikovStandardMap 0).deriv_snd_twistGeneratingFunction,
    ((isExactMonotoneTwistMap_chirikovStandardMap 0).hasDerivAt_fst_twistGeneratingFunction
      _ _).deriv] at h0
  simp only [chirikovStandardMap_snd, twistFiberInv_chirikovStandardMap, stepBirkhoffOrbit_apply,
    zero_mul, add_zero, sub_zero] at h0
  norm_num at h0

/-- Sharpness witness: `n ↦ 2π * stepBirkhoffOrbit n` fails `IsTwistActionMinimizer` for
`chirikovStandardMap 0`. -/
theorem not_isTwistActionMinimizer_chirikovStandardMap_zero_stepBirkhoff :
    ¬ IsTwistActionMinimizer (chirikovStandardMap 0) (chirikovPotential 0)
      (fun n : ℤ ↦ 2 * Real.pi * stepBirkhoffOrbit n) := fun hmin ↦
  not_isTwistStationaryConfig_chirikovStandardMap_zero_stepBirkhoff.2.2
    (hmin.isTwistStationaryConfig (isExactMonotoneTwistMap_chirikovStandardMap 0))

/-- Sharpness witness: a localized single-site bump fails both `IsTwistStationaryConfig` and
`IsTwistActionMinimizer` for `chirikovStandardMap 0`, while the twistless horizontal shift fails
`IsExactMonotoneTwistMap`. -/
theorem twistMather_sharpness_nonMinimizer_and_horizontal_shift :
    (∀ (S : ℝ × ℝ → ℝ) (β₀ : ℝ),
      ¬ IsExactMonotoneTwistMap (fun z : ℝ × ℝ ↦ (z.1 + 1, z.2)) S β₀) ∧
    ¬ IsTwistStationaryConfig (chirikovStandardMap 0) (chirikovPotential 0)
        (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) ∧
    ¬ IsTwistActionMinimizer (chirikovStandardMap 0) (chirikovPotential 0)
        (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) := by
  have hnot_stat : ¬ IsTwistStationaryConfig (chirikovStandardMap 0) (chirikovPotential 0)
      (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) := fun hstat ↦ by
    have h0 := isTwistStationaryConfig_iff.mp hstat 0
    rw [(isExactMonotoneTwistMap_chirikovStandardMap 0).deriv_snd_twistGeneratingFunction,
      ((isExactMonotoneTwistMap_chirikovStandardMap 0).hasDerivAt_fst_twistGeneratingFunction
        _ _).deriv] at h0
    simp only [chirikovStandardMap_snd, twistFiberInv_chirikovStandardMap, zero_mul, add_zero,
      sub_zero] at h0
    norm_num at h0
  exact ⟨not_isExactMonotoneTwistMap_horizontal_shift, hnot_stat, fun hmin ↦
    hnot_stat (hmin.isTwistStationaryConfig (isExactMonotoneTwistMap_chirikovStandardMap 0))⟩

end

end Dynamics
