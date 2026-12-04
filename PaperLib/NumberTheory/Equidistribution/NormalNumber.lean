module

public import PaperLib.Analysis.Real.RadixExpansion
public import PaperLib.NumberTheory.Equidistribution.Discrepancy
public import PaperLib.NumberTheory.NormalNumber.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.PathLaw.Basic
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Normal Numbers, Universal Digit Expansions, and Borel's Normal Number Theorem

This module develops universal (disjunctive) and normal base-$m$ digit expansions of real numbers,
equidistribution modulo $1$ and integer-dilation density for `Real.IsNormalInBase`, Borel's normal
number theorem via Birkhoff's pointwise ergodic theorem on uniform infinite-product spaces, and
simultaneous almost-everywhere normality of $t \in (0, 1)$ and $\{t^{-1}\}$.

## Main declarations

- `Real.IsUniversalDigits`, `Real.HasUniversalDigits`: universal base-$m$ digit sequences and reals,
  with `Real.IsUniversalDigits.frequently_word`, `Real.isUniversalDigits_shift_iff`,
  `Real.HasUniversalDigits.isProperDigits`, `Real.HasUniversalDigits.digits_eq`,
  `Real.HasUniversalDigits.mem_Ioo`, `Real.HasUniversalDigits.irrational`,
  `Real.HasUniversalDigits.exists_fract_pow_mul_mem_Ioo`,
  `Real.HasUniversalDigits.denseRange_fract_pow_mul`, and
  `Real.HasUniversalDigits.not_subset_of_isNowhereDense`.
- `Real.radixVal`, `Real.ofDigits_of_mem_wordCylinder`,
  `Real.digits_mem_wordCylinder_iff_of_mem_Ico`: big-endian base-$m$ word values and cylinders.
- `Real.IsNormalDigits`, `Real.IsNormalInBase.isNormalDigits_digits`,
  `Real.IsNormalInBase.hasUniversalDigits_of_mem_Ico`,
  `Real.IsNormalInBase.isEquidistributedModOne`,
  `Real.IsNormalInBase.int_mul_isEquidistributedModOne`,
  `Real.IsNormalInBase.exists_fract_int_mul_pow_mem_Ioo`,
  `Real.IsNormalInBase.denseRange_int_mul_pow`,
  `Real.IsNormalInBase.not_subset_int_mul_pow_of_isNowhereDense`: normal digit sequences and
  equidistribution modulo $1$ for `Real.IsNormalInBase`.
- `Real.radixUniformPMF`, `Real.radixUniformMeasure`, `Real.measurable_digits`,
  `Real.map_digits_volume_restrict_Ico`, `Real.map_ofDigits_radixUniformMeasure`,
  `Real.ae_radixUniformMeasure_isNormalDigits`, `Real.ae_restrict_Ico_isNormalInBase`,
  `Real.ae_restrict_Ioo_isNormalInBase`, `Real.ae_restrict_Ioo_hasUniversalDigits`: uniform product
  measure on $\mathbb{N} \to \mathrm{Fin}\, m$ and Borel's normal number theorem.
- `Real.volume_preimage_inv_Ioo_eq_zero`, `Real.volume_preimage_fract_inv_Ioo_eq_zero`,
  `Real.ae_restrict_Ioo_isNormalInBase_and_inv`, `Real.ae_restrict_Ioo_hasUniversalDigits_and_inv`,
  `Real.exists_mem_Ioo_isNormalInBase_and_inv`: Lebesgue-null preimage invariance under
  $t \mapsto \{t^{-1}\}$ and joint normality of $t$ and $\{t^{-1}\}$ on $(0, 1)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Real

/-! ### Universal base-$m$ digit sequences and real numbers -/

section UniversalDigits

/-- A base-$m$ digit sequence $a : \mathbb{N} \to \mathrm{Fin}\, m$ is *universal* if every nonempty
finite word $w : \mathrm{List}\, (\mathrm{Fin}\, m)$ occurs as a contiguous block in $a$. -/
def IsUniversalDigits {m : ℕ} (a : ℕ → Fin m) : Prop :=
  ∀ w : List (Fin m), w ≠ [] → ∃ k₀ : ℕ, ∀ i : Fin w.length, a (k₀ + i.1) = w[i.1]

/-- Definitional equality for `Real.IsUniversalDigits`. -/
theorem isUniversalDigits_def {m : ℕ} (a : ℕ → Fin m) :
    IsUniversalDigits a =
      ∀ w : List (Fin m), w ≠ [] → ∃ k₀ : ℕ, ∀ i : Fin w.length, a (k₀ + i.1) = w[i.1] := rfl

/-- Characterization of `Real.IsUniversalDigits` by occurrence of all nonempty finite words. -/
theorem isUniversalDigits_iff {m : ℕ} {a : ℕ → Fin m} :
    IsUniversalDigits a ↔
      ∀ w : List (Fin m), w ≠ [] → ∃ k₀ : ℕ, ∀ i : Fin w.length, a (k₀ + i.1) = w[i.1] := Iff.rfl

/-- Every nonempty finite word $w$ occurs at arbitrarily large indices $k_0 \ge N$ in a universal
digit sequence $a$. -/
theorem IsUniversalDigits.frequently_word {m : ℕ} {a : ℕ → Fin m} (ha : IsUniversalDigits a)
    (w : List (Fin m)) (hw : w ≠ []) (N : ℕ) :
    ∃ k₀ ≥ N, ∀ i : Fin w.length, a (k₀ + i.1) = w[i.1] := by
  let u : List (Fin m) := List.replicate N (w.head hw) ++ w
  obtain ⟨k₁, hk₁⟩ := ha u (List.append_ne_nil_of_right_ne_nil _ hw)
  refine ⟨k₁ + N, Nat.le_add_left N k₁, fun i ↦ ?_⟩
  have hlen : N + i.1 < u.length := by
    simp only [u, List.length_append, List.length_replicate]; omega
  have hmatch := hk₁ ⟨N + i.1, hlen⟩
  simp only [Nat.add_assoc] at hmatch ⊢
  have hge : (List.replicate N (w.head hw)).length ≤ N + i.1 := by
    simp only [List.length_replicate]; omega
  rw [hmatch]
  simp only [u, List.getElem_append_right hge, List.length_replicate, Nat.add_sub_cancel_left]

/-- In any base $m > 1$, every universal digit sequence is proper. -/
theorem IsUniversalDigits.isProperDigits {m : ℕ} (hm : 1 < m) {a : ℕ → Fin m}
    (ha : IsUniversalDigits a) : IsProperDigits a := by
  rw [isProperDigits_iff]; intro N
  let d₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨k₀, hk₀, hmatch⟩ := ha.frequently_word [d₀] (List.cons_ne_nil _ _) N
  have h0 := hmatch ⟨0, by simp⟩
  simp only [Nat.add_zero, List.getElem_cons_zero, d₀] at h0
  exact ⟨k₀, hk₀, by rw [h0]; omega⟩

/-- If a shifted digit sequence $i \mapsto a(i + k)$ is universal, then $a$ itself is universal. -/
theorem IsUniversalDigits.shift_add {m : ℕ} {a : ℕ → Fin m} {k : ℕ}
    (h : IsUniversalDigits (fun i ↦ a (i + k))) : IsUniversalDigits a := fun w hw ↦ by
  obtain ⟨k₀, hk₀⟩ := h w hw
  exact ⟨k₀ + k, fun i ↦ by simpa only [show k₀ + k + i.1 = k₀ + i.1 + k by omega] using hk₀ i⟩

/-- Shifting a universal digit sequence $a$ by $k \in \mathbb{N}$ preserves universality. -/
theorem IsUniversalDigits.shift {m : ℕ} {a : ℕ → Fin m} (ha : IsUniversalDigits a) (k : ℕ) :
    IsUniversalDigits (fun i ↦ a (i + k)) := fun w hw ↦ by
  obtain ⟨k₀, _, hk₀⟩ := ha.frequently_word w hw k
  exact ⟨k₀ - k, fun i ↦ by simpa only [show k₀ - k + i.1 + k = k₀ + i.1 by omega] using hk₀ i⟩

/-- Universality of a base-$m$ digit sequence is invariant under index shifts. -/
theorem isUniversalDigits_shift_iff {m : ℕ} {a : ℕ → Fin m} {k : ℕ} :
    IsUniversalDigits (fun i ↦ a (i + k)) ↔ IsUniversalDigits a :=
  ⟨IsUniversalDigits.shift_add, fun ha ↦ ha.shift k⟩

/-- In any base $m > 1$, no universal digit sequence is eventually periodic. -/
theorem IsUniversalDigits.not_isEventuallyPeriodicDigits {m : ℕ} (hm : 1 < m) {a : ℕ → Fin m}
    (ha : IsUniversalDigits a) : ¬ IsEventuallyPeriodicDigits a := by
  rw [isEventuallyPeriodicDigits_iff]
  rintro ⟨N, p, hp, hper⟩
  let d₀ : Fin m := ⟨0, by omega⟩
  let w₀ : List (Fin m) := List.replicate p d₀
  have hw₀ : w₀ ≠ [] := fun h ↦ hp.ne' (by simpa [w₀] using congrArg List.length h)
  obtain ⟨k₀, hk₀_ge, hk₀⟩ := ha.frequently_word w₀ hw₀ N
  have hzero_block (r : ℕ) (hr : r < p) : a (k₀ + r) = d₀ := by
    have hr' : r < w₀.length := by simpa only [w₀, List.length_replicate] using hr
    simpa only [w₀, List.getElem_replicate] using hk₀ ⟨r, hr'⟩
  have hzero_all (q r : ℕ) (hr : r < p) : a (k₀ + p * q + r) = d₀ := by
    induction q with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using hzero_block r hr
    | succ q ih =>
      have hstep := hper (k₀ + p * q + r) (by omega)
      rw [show k₀ + p * q + r + p = k₀ + p * (q + 1) + r by ring] at hstep
      exact hstep.trans ih
  obtain ⟨k₁, hk₁_ge, hk₁⟩ := ha.frequently_word [⟨1, hm⟩] (List.cons_ne_nil _ _) k₀
  have hk₁_eq : a k₁ = ⟨1, hm⟩ := by
    simpa only [Nat.add_zero, List.getElem_cons_zero] using hk₁ ⟨0, by simp⟩
  have hdiv := Nat.div_add_mod (k₁ - k₀) p
  have hk₁_zero : a k₁ = d₀ := by
    rw [← show k₀ + p * ((k₁ - k₀) / p) + (k₁ - k₀) % p = k₁ by omega]
    exact hzero_all _ _ (Nat.mod_lt _ hp)
  exact Nat.zero_ne_one (congrArg Fin.val (hk₁_zero.symm.trans hk₁_eq))

/-- In any base $m > 1$, a universal digit sequence evaluates under `Real.ofDigits` to $(0, 1)$. -/
theorem IsUniversalDigits.ofDigits_mem_Ioo {m : ℕ} (hm : 1 < m) {a : ℕ → Fin m}
    (ha : IsUniversalDigits a) : ofDigits a ∈ Set.Ioo (0 : ℝ) 1 := by
  have hIco := (ha.isProperDigits hm).ofDigits_mem_Ico hm
  refine ⟨lt_of_le_of_ne hIco.1 fun h0 ↦ ?_, hIco.2⟩
  obtain ⟨k₀, hk₀⟩ := ha [⟨1, hm⟩] (List.cons_ne_nil _ _)
  have hk₀_one : a k₀ = ⟨1, hm⟩ := by
    simpa only [Nat.add_zero, List.getElem_cons_zero] using hk₀ ⟨0, by simp⟩
  have hval := ofDigits_eq_zero_iff.mp h0.symm k₀
  rw [hk₀_one] at hval; exact Nat.one_ne_zero hval

/-- A real number $x$ *has universal base-$m$ digits* if $x = \mathrm{ofDigits}(a)$ for some
universal digit sequence $a : \mathbb{N} \to \mathrm{Fin}\, m$. -/
def HasUniversalDigits (m : ℕ) (x : ℝ) : Prop :=
  ∃ a : ℕ → Fin m, ofDigits a = x ∧ IsUniversalDigits a

/-- Definitional equality for `Real.HasUniversalDigits`. -/
theorem hasUniversalDigits_def (m : ℕ) (x : ℝ) :
    HasUniversalDigits m x = ∃ a : ℕ → Fin m, ofDigits a = x ∧ IsUniversalDigits a := rfl

/-- Characterization of `Real.HasUniversalDigits` via a universal base-$m$ digit sequence. -/
theorem hasUniversalDigits_iff {m : ℕ} {x : ℝ} :
    HasUniversalDigits m x ↔ ∃ a : ℕ → Fin m, ofDigits a = x ∧ IsUniversalDigits a := Iff.rfl

/-- For $m > 1$, every real number with universal base-$m$ digits lies strictly in $(0, 1)$. -/
theorem HasUniversalDigits.mem_Ioo {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) : x ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨a, rfl, ha⟩ := hx; exact ha.ofDigits_mem_Ioo hm

/-- For $m > 1$, if $x$ has universal base-$m$ digits, then every base-$m$ digit expansion $a$ with
`ofDigits a = x` is proper. -/
theorem HasUniversalDigits.isProperDigits {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) {a : ℕ → Fin m} (ha : ofDigits a = x) :
    IsProperDigits a := by
  obtain ⟨a₀, ha₀_eq, ha₀_univ⟩ := hx
  rcases (ofDigits_eq_ofDigits_iff hm).mp (ha.trans ha₀_eq.symm) with
      rfl | ⟨n, _, ⟨_, _, ha₀_zero⟩ | ⟨_, ha₀_full, _⟩⟩
  · exact ha₀_univ.isProperDigits hm
  · exfalso
    obtain ⟨k₀, hk₀_ge, hk₀⟩ := ha₀_univ.frequently_word [⟨1, hm⟩] (List.cons_ne_nil _ _) (n + 1)
    have hk₀_eq : a₀ k₀ = ⟨1, hm⟩ := by
      simpa only [Nat.add_zero, List.getElem_cons_zero] using hk₀ ⟨0, by simp⟩
    have hz := ha₀_zero k₀ (by omega); simp only [hk₀_eq] at hz; omega
  · exfalso
    obtain ⟨k₀, hk₀_ge, hk₀⟩ :=
      ha₀_univ.frequently_word [⟨0, by omega⟩] (List.cons_ne_nil _ _) (n + 1)
    have hk₀_eq : a₀ k₀ = ⟨0, by omega⟩ := by
      simpa only [Nat.add_zero, List.getElem_cons_zero] using hk₀ ⟨0, by simp⟩
    have hf := ha₀_full k₀ (by omega); simp only [hk₀_eq] at hf; omega

/-- For $m > 1$, if $x$ has universal base-$m$ digits, then `digits x m` coincides with every digit
sequence $a$ satisfying `ofDigits a = x`. -/
theorem HasUniversalDigits.digits_eq {m : ℕ} [NeZero m] (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) {a : ℕ → Fin m} (ha : ofDigits a = x) :
    digits x m = a :=
  ha ▸ digits_ofDigits_of_isProperDigits hm (hx.isProperDigits hm ha)

/-- For $m > 1$ and $x \in [0, 1)$, $x$ has universal base-$m$ digits iff `digits x m` is
universal. -/
theorem hasUniversalDigits_iff_isUniversalDigits_digits {m : ℕ} [NeZero m] (hm : 1 < m) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasUniversalDigits m x ↔ IsUniversalDigits (digits x m) := by
  refine ⟨fun ⟨a, ha_eq, ha⟩ ↦ ?_, fun h ↦ ⟨digits x m, ofDigits_digits hm hx, h⟩⟩
  rw [← ha_eq, digits_ofDigits_of_isProperDigits hm (ha.isProperDigits hm)]; exact ha

/-- Every real number having universal digits in base $m > 1$ is irrational. -/
theorem HasUniversalDigits.irrational {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) : Irrational x := by
  obtain ⟨a, rfl, ha⟩ := hx
  rw [Irrational, Set.mem_range, ofDigits_mem_range_ratCast_iff hm]
  exact ha.not_isEventuallyPeriodicDigits hm

/-- No rational number has universal digits in any base $m > 1$. -/
theorem not_hasUniversalDigits_ratCast {m : ℕ} (hm : 1 < m) (q : ℚ) :
    ¬ HasUniversalDigits m (q : ℝ) := fun h ↦ h.irrational hm ⟨q, rfl⟩

/-! ### Orbit density and nowhere-dense avoidance -/

private lemma denseRange_unitAddCircle_of_forall_Ioo {s : ℕ → ℝ}
    (hIoo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ k : ℕ, Int.fract (s k) ∈ Set.Ioo a b) :
    DenseRange (fun k : ℕ ↦ (s k : UnitAddCircle)) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro z
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hcoe_fract (y : ℝ) : ((Int.fract y : ℝ) : UnitAddCircle) = (y : UnitAddCircle) :=
    QuotientAddGroup.eq.mpr ⟨⌊y⌋, by dsimp only; rw [zsmul_one, Int.fract]; ring⟩
  rw [← hcoe_fract r, _root_.mem_closure_iff]; intro U hU hrU
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (hU.preimage continuous_quotient_mk') (Int.fract r) hrU
  obtain ⟨k, hk⟩ := hIoo (Int.fract r) (min (Int.fract r + δ / 2) 1) (Int.fract_nonneg r)
    (lt_min (by linarith) (Int.fract_lt_one r)) (min_le_right _ _)
  have hmem_ball : Int.fract (s k) ∈ Metric.ball (Int.fract r) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hk.1)]
    linarith [hk.2, min_le_left (Int.fract r + δ / 2) 1]
  exact ⟨(s k : UnitAddCircle), by rw [← hcoe_fract (s k)]; exact hball hmem_ball, k, rfl⟩

private lemma Icc_subset_closure_range_fract_of_forall_Ioo {s : ℕ → ℝ}
    (hIoo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ k : ℕ, Int.fract (s k) ∈ Set.Ioo a b) :
    Set.Icc (0 : ℝ) 1 ⊆ closure (Set.range fun k : ℕ ↦ Int.fract (s k)) := by
  intro y hy; rw [Metric.mem_closure_iff]; intro ε hε
  have hab : max 0 (y - ε / 2) < min 1 (y + ε / 2) := by
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith⟩⟩
  obtain ⟨k, hk⟩ := hIoo _ _ (le_max_left _ _) hab (min_le_left _ _)
  refine ⟨Int.fract (s k), ⟨k, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hk.2, min_le_right 1 (y + ε / 2)],
    by linarith [hk.1, le_max_right 0 (y - ε / 2)]⟩

private lemma not_range_fract_subset_of_isNowhereDense_of_forall_Ioo {s : ℕ → ℝ}
    (hIoo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ k : ℕ, Int.fract (s k) ∈ Set.Ioo a b)
    {S : Set ℝ} (hS : IsNowhereDense S) :
    ¬ Set.range (fun k : ℕ ↦ Int.fract (s k)) ⊆ S := fun hsub ↦ by
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ interior (closure S) :=
    interior_maximal (Set.Ioo_subset_Icc_self.trans
      ((Icc_subset_closure_range_fract_of_forall_Ioo hIoo).trans (closure_mono hsub))) isOpen_Ioo
  have hmem : (1 / 2 : ℝ) ∈ interior (closure S) := hIoo_sub ⟨by norm_num, by norm_num⟩
  rw [hS] at hmem; exact Set.notMem_empty _ hmem

/-- If $x$ has universal digits in base $m > 1$, then every open subinterval $(a, b) \subseteq
[0, 1]$ contains $\{m^k x\}$ for some $k \in \mathbb{N}$. -/
theorem HasUniversalDigits.exists_fract_pow_mul_mem_Ioo {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k : ℕ, Int.fract ((m : ℝ) ^ k * x) ∈ Set.Ioo a b := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨u, rfl, hu⟩ := hx
  let y : ℝ := (a + b) / 2
  have hy_Ico : y ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hm_lt : |(m : ℝ)⁻¹| < 1 := by
    rw [abs_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hm)
  have htend : Tendsto (fun L : ℕ ↦ ((m : ℝ) ^ L)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_abs_lt_one hm_lt
  obtain ⟨L₀, hL₀⟩ :=
    (htend.eventually (gt_mem_nhds (show 0 < (b - a) / 2 by linarith))).exists_forall_of_atTop
  let L : ℕ := max L₀ 1
  have hpow_lt : ((m : ℝ) ^ L)⁻¹ < (b - a) / 2 := hL₀ L (le_max_left L₀ 1)
  let w : List (Fin m) := List.ofFn fun i : Fin L ↦ digits y m i
  have hw : w ≠ [] := fun hnil ↦ by
    have hlen := congrArg List.length hnil
    simp only [w, List.length_ofFn, List.length_nil] at hlen
    have : 1 ≤ L := le_max_right L₀ 1; omega
  obtain ⟨k, hk⟩ := hu w hw
  have hagree : ∀ i < L, (fun j ↦ u (j + k)) i = digits y m i := fun i hi ↦ by
    have hi' : i < w.length := by simpa only [w, List.length_ofFn] using hi
    simpa only [w, List.getElem_ofFn, Nat.add_comm k i] using hk ⟨i, hi'⟩
  have hclose : |Int.fract ((m : ℝ) ^ k * ofDigits u) - y| < (b - a) / 2 := by
    rw [fract_pow_mul_ofDigits hm (hu.isProperDigits hm) k, ← ofDigits_digits hm hy_Ico]
    exact (abs_ofDigits_sub_ofDigits_le hagree).trans_lt hpow_lt
  rw [abs_lt] at hclose
  exact ⟨k, by dsimp [y] at hclose; linarith, by dsimp [y] at hclose; linarith⟩

/-- If $x$ has universal digits in base $m > 1$, then $k \mapsto m^k x \bmod 1$ is dense in
`UnitAddCircle`. -/
theorem HasUniversalDigits.denseRange_fract_pow_mul {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) :
    DenseRange (fun k : ℕ ↦ ((m : ℝ) ^ k * x : UnitAddCircle)) :=
  denseRange_unitAddCircle_of_forall_Ioo fun _ _ ha hab hb ↦
    hx.exists_fract_pow_mul_mem_Ioo hm ha hab hb

/-- If $x$ has universal digits in base $m > 1$, then $[0, 1] \subseteq \overline{\{\{m^k x\} :
k \in \mathbb{N}\}}$. -/
theorem HasUniversalDigits.Icc_subset_closure_range_fract_pow_mul {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) :
    Set.Icc (0 : ℝ) 1 ⊆ closure (Set.range fun k : ℕ ↦ Int.fract ((m : ℝ) ^ k * x)) :=
  Icc_subset_closure_range_fract_of_forall_Ioo fun _ _ ha hab hb ↦
    hx.exists_fract_pow_mul_mem_Ioo hm ha hab hb

/-- If $x$ has universal digits in base $m > 1$, then $\{\{m^k x\} : k \in \mathbb{N}\}$ cannot be
contained in any nowhere-dense subset $S \subseteq \mathbb{R}$. -/
theorem HasUniversalDigits.not_subset_of_isNowhereDense {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) {S : Set ℝ} (hS : IsNowhereDense S) :
    ¬ Set.range (fun k : ℕ ↦ Int.fract ((m : ℝ) ^ k * x)) ⊆ S :=
  not_range_fract_subset_of_isNowhereDense_of_forall_Ioo
    (fun _ _ ha hab hb ↦ hx.exists_fract_pow_mul_mem_Ioo hm ha hab hb) hS

end UniversalDigits

/-! ### Big-endian radix word values and word cylinders -/

section RadixVal

/-- Big-endian natural-number value $\sum_{i < |w|} w_i m^{|w| - 1 - i}$ of a finite base-$m$
digit word $w : \mathrm{List}\, (\mathrm{Fin}\, m)$. -/
def radixVal {m : ℕ} : List (Fin m) → ℕ
  | [] => 0
  | d :: w => (d : ℕ) * m ^ w.length + radixVal w

/-- Definitional recursion formula for `Real.radixVal`. -/
theorem radixVal_def {m : ℕ} (w : List (Fin m)) :
    radixVal w = match w with
      | [] => 0
      | d :: u => (d : ℕ) * m ^ u.length + radixVal u := by cases w <;> rfl

@[simp, grind =]
theorem radixVal_nil {m : ℕ} : radixVal ([] : List (Fin m)) = 0 := rfl

@[simp, grind =]
theorem radixVal_cons {m : ℕ} (d : Fin m) (w : List (Fin m)) :
    radixVal (d :: w) = (d : ℕ) * m ^ w.length + radixVal w := rfl

@[simp, grind =]
theorem radixVal_append_singleton {m : ℕ} (w : List (Fin m)) (d : Fin m) :
    radixVal (w ++ [d]) = m * radixVal w + (d : ℕ) := by
  induction w with
  | nil => simp
  | cons c u ih =>
    simp only [List.cons_append, radixVal_cons, List.length_append, List.length_singleton, ih,
      pow_succ]; ring

/-- For every finite base-$m$ word $w$, `radixVal w < m ^ w.length`. -/
theorem radixVal_lt_pow {m : ℕ} : ∀ w : List (Fin m), radixVal w < m ^ w.length
  | [] => by simp
  | d :: w =>
    calc
      radixVal (d :: w) = (d : ℕ) * m ^ w.length + radixVal w := rfl
      _ < (d : ℕ) * m ^ w.length + m ^ w.length := Nat.add_lt_add_left (radixVal_lt_pow w) _
      _ = ((d : ℕ) + 1) * m ^ w.length := by ring
      _ ≤ m * m ^ w.length := Nat.mul_le_mul_right _ d.isLt
      _ = m ^ (d :: w).length := by rw [List.length_cons, pow_succ']

private lemma sum_ofDigitsTerm_eq_radixVal_div {m : ℕ} (a : ℕ → Fin m) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, ofDigitsTerm a i =
      (radixVal (List.ofFn fun i : Fin k ↦ a i) : ℝ) / (m : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
    have hm0 : 0 < m := Fin.pos (a 0)
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hpow_ne : (m : ℝ) ^ k ≠ 0 := by positivity
    rw [Finset.sum_range_succ, sum_ofDigitsTerm_eq_radixVal_div a k, List.ofFn_succ',
      List.concat_eq_append, radixVal_append_singleton, Nat.cast_add, Nat.cast_mul, pow_succ,
      Fin.val_last]
    simp_rw [Fin.val_castSucc]; simp only [ofDigitsTerm, pow_succ]; field_simp [hm_ne, hpow_ne]

/-- Decomposition of `Real.ofDigits` on `PiNat.wordCylinder w`. -/
theorem ofDigits_of_mem_wordCylinder {m : ℕ} {w : List (Fin m)} {a : ℕ → Fin m}
    (ha : a ∈ PiNat.wordCylinder w) :
    ofDigits a = (radixVal w : ℝ) / (m : ℝ) ^ w.length +
      ofDigits (fun i ↦ a (i + w.length)) / (m : ℝ) ^ w.length := by
  have hw_eq : (List.ofFn fun i : Fin w.length ↦ a i) = w :=
    List.ext_getElem (by simp) fun i _ hi ↦ by
      rw [List.getElem_ofFn, PiNat.mem_wordCylinder_iff.mp ha i hi]
  rw [ofDigits_eq_sum_add_ofDigits a w.length, sum_ofDigitsTerm_eq_radixVal_div a w.length, hw_eq]
  ring

private lemma natFloor_mul_div {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : 0 ≤ y) :
    ⌊(m : ℝ) * y⌋₊ / m = ⌊y⌋₊ := by
  have hnn : 0 ≤ (m : ℝ) * y := mul_nonneg (Nat.cast_nonneg m) hy
  have hlo : ⌊y⌋₊ * m ≤ ⌊(m : ℝ) * y⌋₊ := Nat.le_floor <| by
    push_cast; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hy) (Nat.cast_nonneg m)
  have hhi : ⌊(m : ℝ) * y⌋₊ < (⌊y⌋₊ + 1) * m := by
    rw [← @Nat.cast_lt ℝ]; push_cast; rw [mul_comm _ (m : ℝ)]
    exact (Nat.floor_le hnn).trans_lt
      (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one y) (Nat.cast_pos.mpr hm))
  exact Nat.div_eq_of_lt_le hlo hhi

private lemma wordCylinder_append_singleton_eq {α : Type*} (u : List α) (d : α) :
    PiNat.wordCylinder (u ++ [d]) = PiNat.wordCylinder u ∩ {x : ℕ → α | x u.length = d} := by
  ext x
  simp only [PiNat.mem_wordCylinder_iff, mem_inter_iff, Set.mem_ofPred_eq, List.length_append,
    List.length_singleton]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨hu, hd⟩ i hi ↦ ?_⟩
  · rw [h i (Nat.lt_succ_of_lt hi), List.getElem_append_left hi]
  · simpa using h u.length (Nat.lt_succ_self u.length)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [hu i hlt, List.getElem_append_left hlt]
    · simpa using hd

/-- For $x \in [0, 1)$ and base $m \ne 0$, `digits x m ∈ PiNat.wordCylinder w` iff
$x \in [\mathrm{radixVal}(w) / m^{|w|},\, (\mathrm{radixVal}(w) + 1) / m^{|w|})$. -/
theorem digits_mem_wordCylinder_iff_of_mem_Ico {m : ℕ} [NeZero m] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (w : List (Fin m)) :
    digits x m ∈ PiNat.wordCylinder w ↔
      x ∈ Set.Ico ((radixVal w : ℝ) / (m : ℝ) ^ w.length)
        ((radixVal w + 1 : ℝ) / (m : ℝ) ^ w.length) := by
  induction w using List.reverseRecOn with
  | nil => simp [hx]
  | append_singleton u d ih =>
    have hm0 : 0 < m := NeZero.pos m
    have hlen : (u ++ [d]).length = u.length + 1 := by simp
    have hpos_u : (0 : ℝ) < (m : ℝ) ^ u.length := by positivity
    have hpos_d : (0 : ℝ) < (m : ℝ) ^ (u.length + 1) := by positivity
    have hnn_u : 0 ≤ x * (m : ℝ) ^ u.length := mul_nonneg hx.1 hpos_u.le
    have hnn_d : 0 ≤ x * (m : ℝ) ^ (u.length + 1) := mul_nonneg hx.1 hpos_d.le
    have hdig_val : digits x m u.length = d ↔ ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ % m = (d : ℕ) := by
      simp only [digits, Fin.ext_iff, Fin.val_ofNat]
    simp only [wordCylinder_append_singleton_eq, mem_inter_iff, ih, Set.mem_ofPred_eq, hlen,
      radixVal_append_singleton, hdig_val]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hmod⟩
      have hfl_u : ⌊x * (m : ℝ) ^ u.length⌋₊ = radixVal u :=
        (Nat.floor_eq_iff hnn_u).mpr ⟨(div_le_iff₀ hpos_u).mp hlo, (lt_div_iff₀ hpos_u).mp hhi⟩
      have hdiv : ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ / m = radixVal u := by
        rw [show x * (m : ℝ) ^ (u.length + 1) = (m : ℝ) * (x * (m : ℝ) ^ u.length) by
          rw [pow_succ]; ring, natFloor_mul_div hm0 hnn_u, hfl_u]
      have hfl_next : ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ = m * radixVal u + (d : ℕ) := by
        have hdm := Nat.div_add_mod ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ m
        rwa [hdiv, hmod, eq_comm] at hdm
      obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff hnn_d).mp hfl_next
      exact ⟨(div_le_iff₀ hpos_d).mpr (by exact_mod_cast h1),
        (lt_div_iff₀ hpos_d).mpr (by push_cast at h2 ⊢; exact h2)⟩
    · rintro ⟨hlo, hhi⟩
      have hmul_lo := (div_le_iff₀ hpos_d).mp hlo
      have hmul_hi := (lt_div_iff₀ hpos_d).mp hhi
      have hfl_next : ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ = m * radixVal u + (d : ℕ) :=
        (Nat.floor_eq_iff hnn_d).mpr ⟨hmul_lo, hmul_hi⟩
      have hd_lt : (d : ℕ) < m := d.isLt
      have hmod_eq : (m * radixVal u + (d : ℕ)) % m = (d : ℕ) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd_lt]
      have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
      have hd_leR : (d : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hd_lt
      have hu_lo : (radixVal u : ℝ) ≤ x * (m : ℝ) ^ u.length := by
        refine le_of_mul_le_mul_left ?_ hm_posR
        calc
          (m : ℝ) * (radixVal u : ℝ) ≤ (m * radixVal u + (d : ℕ) : ℕ) := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) (d : ℕ)]
          _ ≤ x * (m : ℝ) ^ (u.length + 1) := hmul_lo
          _ = (m : ℝ) * (x * (m : ℝ) ^ u.length) := by rw [pow_succ]; ring
      have hu_hi : x * (m : ℝ) ^ u.length < (radixVal u : ℝ) + 1 := by
        refine lt_of_mul_lt_mul_left ?_ hm_posR.le
        calc
          (m : ℝ) * (x * (m : ℝ) ^ u.length) = x * (m : ℝ) ^ (u.length + 1) := by
            rw [pow_succ]; ring
          _ < ((m * radixVal u + (d : ℕ) : ℕ) : ℝ) + 1 := hmul_hi
          _ ≤ (m : ℝ) * ((radixVal u : ℝ) + 1) := by push_cast; linarith
      exact ⟨⟨(div_le_iff₀ hpos_u).mpr hu_lo, (lt_div_iff₀ hpos_u).mpr hu_hi⟩,
        hfl_next ▸ hmod_eq⟩

end RadixVal

/-! ### Normal base-$m$ digit sequences, normal numbers, and equidistribution modulo $1$ -/

section NormalNumbers

/-- A base-$m$ digit sequence $a : \mathbb{N} \to \mathrm{Fin}\, m$ is *normal* if every nonempty
finite word $w$ occurs in $a$ with asymptotic frequency $m^{-|w|}$. -/
def IsNormalDigits {m : ℕ} (a : ℕ → Fin m) : Prop :=
  ∀ w : List (Fin m), w ≠ [] → Tendsto
    (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦
      ∀ i : Fin w.length, a (k + i.1) = w[i.1]).card : ℝ) / (N : ℝ))
    atTop (𝓝 (((m : ℝ) ^ w.length)⁻¹))

/-- Definitional equality for `Real.IsNormalDigits`. -/
theorem isNormalDigits_def {m : ℕ} (a : ℕ → Fin m) :
    IsNormalDigits a = ∀ w : List (Fin m), w ≠ [] → Tendsto
      (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦
        ∀ i : Fin w.length, a (k + i.1) = w[i.1]).card : ℝ) / (N : ℝ))
      atTop (𝓝 (((m : ℝ) ^ w.length)⁻¹)) := rfl

/-- Characterization of `Real.IsNormalDigits` by asymptotic word frequencies $m^{-|w|}$. -/
theorem isNormalDigits_iff {m : ℕ} {a : ℕ → Fin m} :
    IsNormalDigits a ↔ ∀ w : List (Fin m), w ≠ [] → Tendsto
      (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦
        ∀ i : Fin w.length, a (k + i.1) = w[i.1]).card : ℝ) / (N : ℝ))
      atTop (𝓝 (((m : ℝ) ^ w.length)⁻¹)) := Iff.rfl

/-- Every normal base-$m$ digit sequence is universal. -/
theorem IsNormalDigits.isUniversalDigits {m : ℕ} {a : ℕ → Fin m}
    (ha : IsNormalDigits a) : IsUniversalDigits a := by
  intro w hw; by_contra hno; push Not at hno
  have hm0 : 0 < m := Fin.pos (w.head hw)
  have hpos : (0 : ℝ) < ((m : ℝ) ^ w.length)⁻¹ := by positivity
  have hempty : ∀ N : ℕ,
      ((Finset.range N).filter fun k ↦ ∀ i : Fin w.length, a (k + i.1) = w[i.1]) = ∅ := fun N ↦
    Finset.filter_eq_empty_iff.mpr fun k _ hall ↦ by obtain ⟨i, hi⟩ := hno k; exact hi (hall i)
  have ht0 : Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦
      ∀ i : Fin w.length, a (k + i.1) = w[i.1]).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simp_rw [hempty]; simp
  exact hpos.ne' (tendsto_nhds_unique (ha w hw) ht0)

/-- In any base $m > 1$, every normal digit sequence is proper. -/
theorem IsNormalDigits.isProperDigits {m : ℕ} (hm : 1 < m) {a : ℕ → Fin m}
    (ha : IsNormalDigits a) : IsProperDigits a := ha.isUniversalDigits.isProperDigits hm

private lemma card_filter_eq_sum_ite {s : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) = ∑ n ∈ s, if P n then (1 : ℝ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp

private lemma abs_card_filter_range_shift_one_sub_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.range N).filter fun n ↦ P (n + 1)).card : ℝ) -
      (((Finset.range N).filter P).card : ℝ)| ≤ 1 := by
  let f : ℕ → ℝ := fun n ↦ if P n then 1 else 0
  rw [card_filter_eq_sum_ite (fun n ↦ P (n + 1)), card_filter_eq_sum_ite P]
  change |(∑ n ∈ Finset.range N, f (n + 1)) - ∑ n ∈ Finset.range N, f n| ≤ 1
  have h1 := Finset.sum_range_succ f N; have h2 := Finset.sum_range_succ' f N
  rw [show (∑ n ∈ Finset.range N, f (n + 1)) - ∑ n ∈ Finset.range N, f n = f N - f 0 by linarith]
  dsimp only [f]; split_ifs <;> norm_num

private lemma abs_card_filter_Icc_sub_range (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.range N).filter P).card : ℝ)| ≤ 1 := by
  have heq : (((Finset.Icc 1 N).filter P).card : ℝ) =
      (((Finset.range N).filter fun n ↦ P (n + 1)).card : ℝ) := by
    rw [card_filter_eq_sum_ite P, card_filter_eq_sum_ite (fun n ↦ P (n + 1))]
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]
  rw [heq]; exact abs_card_filter_range_shift_one_sub_le P N

private lemma tendsto_of_abs_sub_le_const_div_nat {f g : ℕ → ℝ} {L C : ℝ}
    (hg : Tendsto g atTop (𝓝 L)) (hfg : ∀ N : ℕ, |f N - g N| ≤ C / (N : ℝ)) :
    Tendsto f atTop (𝓝 L) := by
  have h0 : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  have hdiff : Tendsto (fun N : ℕ ↦ f N - g N) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    simpa only [sub_zero, Real.norm_eq_abs] using hfg N
  simpa only [add_zero, add_sub_cancel] using hg.add hdiff

/-- Normality of a base-$m$ digit sequence is invariant under index shifts. -/
theorem isNormalDigits_shift_iff {m : ℕ} {a : ℕ → Fin m} {k : ℕ} :
    IsNormalDigits (fun i ↦ a (i + k)) ↔ IsNormalDigits a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hstep (b : ℕ → Fin m) : IsNormalDigits (fun i ↦ b (i + 1)) ↔ IsNormalDigits b := by
      have hdiff (w : List (Fin m)) (N : ℕ) :
          |(((Finset.range N).filter fun n ↦ ∀ i : Fin w.length, b (n + i.1 + 1) = w[i.1]).card :
              ℝ) / (N : ℝ) -
            (((Finset.range N).filter fun n ↦ ∀ i : Fin w.length, b (n + i.1) = w[i.1]).card :
              ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
        rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        simp_rw [show ∀ (n : ℕ) (i : Fin w.length), n + i.1 + 1 = n + 1 + i.1 by omega]
        exact div_le_div_of_nonneg_right
          (abs_card_filter_range_shift_one_sub_le
            (fun n ↦ ∀ i : Fin w.length, b (n + i.1) = w[i.1]) N) hNpos.le
      exact ⟨fun hb w hw ↦ tendsto_of_abs_sub_le_const_div_nat (hb w hw) fun N ↦ by
          rw [abs_sub_comm]; exact hdiff w N,
        fun hb w hw ↦ tendsto_of_abs_sub_le_const_div_nat (hb w hw) (hdiff w)⟩
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using
      (ih (a := fun i ↦ a (i + 1))).trans (hstep a)

/-- For $x \in [0, 1)$ normal in base $m$, its greedy base-$m$ digit sequence is normal. -/
theorem IsNormalInBase.isNormalDigits_digits {m : ℕ} [NeZero m] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hx_norm : IsNormalInBase m x) :
    IsNormalDigits (digits x m) := by
  intro w hw
  let w' : Fin w.length → Fin m := fun i ↦ w[i.1]
  have hlim := hx_norm.tendsto_wordCount_div w'
  rw [one_div] at hlim
  refine hlim.congr fun N ↦ ?_
  congr 2
  rw [wordCount_eq_card_digits, Int.fract_eq_self.mpr hx]

/-- Every $x \in [0, 1)$ normal in base $m$ has universal base-$m$ digits. -/
theorem IsNormalInBase.hasUniversalDigits_of_mem_Ico {m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hx_norm : IsNormalInBase m x) :
    HasUniversalDigits m x := by
  have : NeZero m := ⟨by have := hx_norm.one_lt; omega⟩
  exact ⟨digits x m, ofDigits_digits hx_norm.one_lt hx,
    (hx_norm.isNormalDigits_digits hx).isUniversalDigits⟩

/-- No rational number is normal in any base $m$. -/
theorem not_isNormalInBase_ratCast {m : ℕ} (q : ℚ) :
    ¬ IsNormalInBase m (q : ℝ) := not_isNormalInBase_of_rat ⟨q, rfl⟩

/-! ### Equidistribution modulo $1$ and integer-dilation consequences -/

private def wordOfNat (m : ℕ) [NeZero m] : ℕ → ℕ → List (Fin m)
  | 0, _ => []
  | L + 1, j => wordOfNat m L (j / m) ++ [Fin.ofNat m j]

private lemma length_wordOfNat (m : ℕ) [NeZero m] :
    ∀ L j : ℕ, (wordOfNat m L j).length = L
  | 0, _ => rfl
  | L + 1, _ => by simp [wordOfNat, length_wordOfNat m L]

private lemma radixVal_wordOfNat (m : ℕ) [NeZero m] :
    ∀ {L j : ℕ}, j < m ^ L → radixVal (wordOfNat m L j) = j
  | 0, j, hj => by simp at hj; simp [wordOfNat, hj]
  | L + 1, j, hj => by
    have hdiv : j / m < m ^ L := by rw [Nat.div_lt_iff_lt_mul (NeZero.pos m), ← pow_succ]; exact hj
    rw [wordOfNat, radixVal_append_singleton, radixVal_wordOfNat m hdiv, Fin.val_ofNat,
      Nat.div_add_mod]

private lemma digits_match_iff_fract_mem_Ico {m : ℕ} [NeZero m] (hm : 1 < m) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (w : List (Fin m)) (k : ℕ) :
    (∀ i : Fin w.length, digits x m (k + i.1) = w[i.1]) ↔
      (radixVal w : ℝ) / (m : ℝ) ^ w.length ≤ Int.fract ((m : ℝ) ^ k * x) ∧
        Int.fract ((m : ℝ) ^ k * x) < (radixVal w + 1 : ℝ) / (m : ℝ) ^ w.length := by
  have hfract : Int.fract ((m : ℝ) ^ k * x) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [← Set.mem_Ico, ← digits_mem_wordCylinder_iff_of_mem_Ico hfract w,
    PiNat.mem_wordCylinder_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [← digits_add hm hx i k, Nat.add_comm i k]; exact h ⟨i, hi⟩
  · rw [Nat.add_comm k i.1, digits_add hm hx i.1 k]; exact h i.1 i.2

private lemma isEquidistributedModOne_of_isNormalDigits_digits {m : ℕ} [NeZero m] (hm : 1 < m)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hnorm : IsNormalDigits (digits x m)) :
    IsEquidistributedModOne (fun k : ℕ ↦ (m : ℝ) ^ k * x) := by
  set s : ℕ → ℝ := fun k ↦ (m : ℝ) ^ k * x
  rw [isEquidistributedModOne_iff_range]; intro u v hu huv hv
  rw [Metric.tendsto_atTop]; intro ε hε
  have hm_lt : |(m : ℝ)⁻¹| < 1 := by
    rw [abs_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hm)
  have htend_pow : Tendsto (fun L : ℕ ↦ 3 * ((m : ℝ) ^ L)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hm_lt).const_mul 3
  obtain ⟨L₀, hL₀⟩ := (htend_pow.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  let L : ℕ := max L₀ 1
  have hL_pos : 1 ≤ L := le_max_right L₀ 1
  have hgrid_err : 3 * ((m : ℝ) ^ L)⁻¹ < ε / 2 := hL₀ L (le_max_left L₀ 1)
  let M : ℕ := m ^ L
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) L)
  have hMR_eq : (M : ℝ) = (m : ℝ) ^ L := by simp [M]
  let g : ℕ → ℕ := fun k ↦ ⌊(M : ℝ) * Int.fract (s k)⌋₊
  have hg_slice (j : ℕ) (hj : j < M) :
      Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦ g k = j).card : ℝ) / (N : ℝ))
        atTop (𝓝 ((M : ℝ)⁻¹)) := by
    let w := wordOfNat m L j
    have hw_len : w.length = L := length_wordOfNat m L j
    have hw_ne : w ≠ [] := fun hnil ↦ by
      have h0 := congrArg List.length hnil; rw [hw_len, List.length_nil] at h0; omega
    rw [hMR_eq, ← hw_len]
    refine (hnorm w hw_ne).congr fun N ↦ ?_
    congr 2; apply congrArg Finset.card; refine Finset.filter_congr fun k _ ↦ ?_
    rw [digits_match_iff_fract_mem_Ico hm hx w k, radixVal_wordOfNat m hj, hw_len, ← hMR_eq]
    have hnn : 0 ≤ (M : ℝ) * Int.fract (s k) := mul_nonneg hMR_pos.le (Int.fract_nonneg _)
    dsimp only [g, s]
    rw [Nat.floor_eq_iff hnn, div_le_iff₀ hMR_pos, lt_div_iff₀ hMR_pos, mul_comm _ (M : ℝ)]
  have hg_finset (J : Finset ℕ) (hJ : ∀ j ∈ J, j < M) :
      Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦ g k ∈ J).card : ℝ) / (N : ℝ))
        atTop (𝓝 ((J.card : ℝ) / (M : ℝ))) := by
    have hsum_tend := tendsto_finsetSum J fun j hj ↦ hg_slice j (hJ j hj)
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at hsum_tend
    refine hsum_tend.congr fun N ↦ ?_
    rw [← Finset.sum_div, ← Nat.cast_sum]; congr 2
    exact Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) J g
  let J_in : Finset ℕ := Finset.Ico ⌈(M : ℝ) * u⌉₊ ⌊(M : ℝ) * v⌋₊
  have hJ_in_lt : ∀ j ∈ J_in, j < M := fun j hj ↦ (Finset.mem_Ico.mp hj).2.trans_le
    ((Nat.floor_mono (mul_le_of_le_one_right hMR_pos.le hv)).trans_eq (Nat.floor_natCast M))
  let J_out : Finset ℕ := Finset.Ico ⌊(M : ℝ) * u⌋₊ (min M (⌈(M : ℝ) * v⌉₊ + 1))
  have hJ_out_lt : ∀ j ∈ J_out, j < M := fun j hj ↦
    (Finset.mem_Ico.mp hj).2.trans_le (min_le_left _ _)
  have hcard_in : v - u - 3 * ((m : ℝ) ^ L)⁻¹ ≤ (J_in.card : ℝ) / (M : ℝ) := by
    have ha_lt : (⌈(M : ℝ) * u⌉₊ : ℝ) < (M : ℝ) * u + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hMR_pos.le hu)
    have hb_gt : (M : ℝ) * v - 1 < (⌊(M : ℝ) * v⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hdiff : (M : ℝ) * (v - u) - 3 ≤ (J_in.card : ℝ) := by
      dsimp only [J_in]; rw [Nat.card_Ico]
      rcases le_or_gt ⌈(M : ℝ) * u⌉₊ ⌊(M : ℝ) * v⌋₊ with hle | hgt
      · rw [Nat.cast_sub hle]; linarith
      · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero]
        linarith [show (⌊(M : ℝ) * v⌋₊ : ℝ) < (⌈(M : ℝ) * u⌉₊ : ℝ) from Nat.cast_lt.mpr hgt]
    rw [le_div_iff₀ hMR_pos, ← hMR_eq]
    exact (show (v - u - 3 * (M : ℝ)⁻¹) * (M : ℝ) = (M : ℝ) * (v - u) - 3 by
      field_simp [hMR_pos.ne']).trans_le hdiff
  have hcard_out : (J_out.card : ℝ) / (M : ℝ) ≤ v - u + 3 * ((m : ℝ) ^ L)⁻¹ := by
    have ha_gt : (M : ℝ) * u - 1 < (⌊(M : ℝ) * u⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hb_le : ((min M (⌈(M : ℝ) * v⌉₊ + 1) : ℕ) : ℝ) ≤ (M : ℝ) * v + 2 := by
      have h1R : ((min M (⌈(M : ℝ) * v⌉₊ + 1) : ℕ) : ℝ) ≤ (⌈(M : ℝ) * v⌉₊ : ℝ) + 1 := by
        exact_mod_cast min_le_right M (⌈(M : ℝ) * v⌉₊ + 1)
      linarith [Nat.ceil_lt_add_one (mul_nonneg hMR_pos.le (hu.trans huv.le))]
    have hdiff : (J_out.card : ℝ) ≤ (M : ℝ) * (v - u) + 3 := by
      dsimp only [J_out]; rw [Nat.card_Ico]
      rcases le_or_gt ⌊(M : ℝ) * u⌋₊ (min M (⌈(M : ℝ) * v⌉₊ + 1)) with hle | hgt
      · rw [Nat.cast_sub hle]; linarith
      · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero]
        linarith [mul_nonneg hMR_pos.le (sub_nonneg.mpr huv.le)]
    rw [div_le_iff₀ hMR_pos, ← hMR_eq]; exact hdiff.trans_eq (by field_simp [hMR_pos.ne'])
  have h_in_sub (k : ℕ) (hk : g k ∈ J_in) : u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    have hnn : 0 ≤ (M : ℝ) * Int.fract (s k) := mul_nonneg hMR_pos.le (Int.fract_nonneg _)
    have hloR : (M : ℝ) * u ≤ (g k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlo)
    have hhiR : (g k : ℝ) + 1 ≤ (M : ℝ) * v :=
      (show (g k : ℝ) + 1 = ((g k + 1 : ℕ) : ℝ) by push_cast; rfl).trans_le
        ((Nat.cast_le.mpr hhi).trans (Nat.floor_le (mul_nonneg hMR_pos.le (hu.trans huv.le))))
    exact ⟨le_of_mul_le_mul_left (hloR.trans (Nat.floor_le hnn)) hMR_pos,
      le_of_mul_le_mul_left ((Nat.lt_floor_add_one _).le.trans hhiR) hMR_pos⟩
  have h_out_sup (k : ℕ) (hk : u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v) : g k ∈ J_out := by
    rw [Finset.mem_Ico]
    refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hk.1 hMR_pos.le), lt_min ?_ ?_⟩
    · rw [← @Nat.cast_lt ℝ]
      exact (Nat.floor_le (mul_nonneg hMR_pos.le (Int.fract_nonneg _))).trans_lt
        (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (s k)) hMR_pos)
    · have hle_ceil : g k ≤ ⌈(M : ℝ) * v⌉₊ :=
        (Nat.floor_mono (mul_le_mul_of_nonneg_left hk.2 hMR_pos.le)).trans (Nat.floor_le_ceil _)
      omega
  set δ : ℝ := ε - 3 * ((m : ℝ) ^ L)⁻¹
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg_finset J_in hJ_in_lt) δ (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hg_finset J_out hJ_out_lt) δ (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := hN₁ N (le_of_max_le_left hN); have h2 := hN₂ N (le_of_max_le_right hN)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have hle_in : (((Finset.range N).filter fun k ↦ g k ∈ J_in).card : ℝ) / (N : ℝ) ≤
      (((Finset.range N).filter fun k ↦ u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v).card : ℝ) /
        (N : ℝ) := by gcongr with k hk; exact h_in_sub k
  have hle_out : (((Finset.range N).filter fun k ↦ u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v).card :
      ℝ) / (N : ℝ) ≤ (((Finset.range N).filter fun k ↦ g k ∈ J_out).card : ℝ) / (N : ℝ) := by
    gcongr with k hk; exact h_out_sup k
  exact ⟨by linarith [show δ = ε - 3 * ((m : ℝ) ^ L)⁻¹ from rfl],
    by linarith [show δ = ε - 3 * ((m : ℝ) ^ L)⁻¹ from rfl]⟩

/-- If $x$ is normal in base $m$, then $k \mapsto m^k x$ is equidistributed modulo $1$. -/
theorem IsNormalInBase.isEquidistributedModOne {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) : IsEquidistributedModOne (fun k : ℕ ↦ (m : ℝ) ^ k * x) := by
  have hm : 1 < m := hx.one_lt
  have : NeZero m := ⟨by omega⟩
  let y : ℝ := Int.fract x
  have hy : y ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hy_norm : IsNormalInBase m y := by
    have hx_eq : y + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
    rw [← hx_eq] at hx
    exact (isNormalInBase_add_intCast_iff ⌊x⌋).mp hx
  refine (isEquidistributedModOne_of_isNormalDigits_digits hm hy
    (hy_norm.isNormalDigits_digits hy)).congr_eventually (Eventually.of_forall fun k ↦ ?_)
  have hexp : (m : ℝ) ^ k * x = (m : ℝ) ^ k * y + (((m : ℤ) ^ k * ⌊x⌋ : ℤ) : ℝ) := by
    dsimp only [y]
    conv_lhs => rw [← Int.fract_add_floor x]
    push_cast
    ring
  rw [hexp, Int.fract_add_intCast]

/-- If $x$ is normal in base $m$ and $s \in \mathbb{Z}$ is nonzero, then $k \mapsto m^k (s x)$
is equidistributed modulo $1$. -/
theorem IsNormalInBase.int_mul_isEquidistributedModOne {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) {s : ℤ} (hs : s ≠ 0) :
    IsEquidistributedModOne (fun k : ℕ ↦ (m : ℝ) ^ k * ((s : ℝ) * x)) := by
  simpa only [mul_left_comm (s : ℝ)] using hx.isEquidistributedModOne.int_mul hs

private lemma exists_fract_mem_Ioo_of_isEquidistributedModOne {u : ℕ → ℝ}
    (hu : IsEquidistributedModOne u) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k : ℕ, Int.fract (u k) ∈ Set.Ioo a b := by
  by_contra hno; push Not at hno
  have hlim := (isEquidistributedModOne_iff_Ioo u).mp hu a b ha hab hb
  have hempty : ∀ N : ℕ,
      ((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (u n) ∧ Int.fract (u n) < b) = ∅ := fun N ↦
    Finset.filter_eq_empty_iff.mpr fun n _ hn ↦ absurd hn (hno n)
  have ht0 : Tendsto (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (u n) ∧ Int.fract (u n) < b).card : ℝ) /
        (N : ℝ)) atTop (𝓝 0) := by simp_rw [hempty]; simp
  exact (sub_pos.mpr hab).ne' (tendsto_nhds_unique hlim ht0)

/-- If $x$ is normal in base $m$ and $s \in \mathbb{Z} \setminus \{0\}$, then every open
subinterval $(a, b) \subseteq [0, 1]$ contains $\{m^k (s x)\}$ for some $k \in \mathbb{N}$. -/
theorem IsNormalInBase.exists_fract_int_mul_pow_mem_Ioo {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) {s : ℤ} (hs : s ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k : ℕ, Int.fract ((m : ℝ) ^ k * ((s : ℝ) * x)) ∈ Set.Ioo a b :=
  exists_fract_mem_Ioo_of_isEquidistributedModOne
    (hx.int_mul_isEquidistributedModOne hs) ha hab hb

/-- If $x$ is normal in base $m$ and $s \in \mathbb{Z} \setminus \{0\}$, then
$k \mapsto m^k (s x) \bmod 1$ is dense in `UnitAddCircle`. -/
theorem IsNormalInBase.denseRange_int_mul_pow {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) {s : ℤ} (hs : s ≠ 0) :
    DenseRange (fun k : ℕ ↦ ((m : ℝ) ^ k * ((s : ℝ) * x) : UnitAddCircle)) :=
  denseRange_unitAddCircle_of_forall_Ioo fun _ _ ha hab hb ↦
    hx.exists_fract_int_mul_pow_mem_Ioo hs ha hab hb

/-- If $x$ is normal in base $m$ and $s \in \mathbb{Z} \setminus \{0\}$, then
$\{\{m^k (s x)\} : k \in \mathbb{N}\}$ cannot be contained in any nowhere-dense set $S$. -/
theorem IsNormalInBase.not_subset_int_mul_pow_of_isNowhereDense {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) {s : ℤ} (hs : s ≠ 0) {S : Set ℝ} (hS : IsNowhereDense S) :
    ¬ Set.range (fun k : ℕ ↦ Int.fract ((m : ℝ) ^ k * ((s : ℝ) * x))) ⊆ S :=
  not_range_fract_subset_of_isNowhereDense_of_forall_Ioo
    (fun _ _ ha hab hb ↦ hx.exists_fract_int_mul_pow_mem_Ioo hs ha hab hb) hS

end NormalNumbers

/-! ### Uniform radix product measure, Borel's theorem, and reciprocal null transfer -/

section BorelNormalNumber

/-- Uniform `PMF` on $\mathrm{Fin}\, m$ ($m \ne 0$) assigning mass $m^{-1}$ to each digit. -/
noncomputable def radixUniformPMF (m : ℕ) [NeZero m] : PMF (Fin m) :=
  PMF.ofFintype (fun _ : Fin m ↦ ((m : ℝ≥0∞)⁻¹)) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)])

/-- Definitional formula for `Real.radixUniformPMF`. -/
theorem radixUniformPMF_def (m : ℕ) [NeZero m] :
    radixUniformPMF m = PMF.ofFintype (fun _ : Fin m ↦ ((m : ℝ≥0∞)⁻¹)) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)]) := rfl

@[simp, grind =]
theorem radixUniformPMF_apply {m : ℕ} [NeZero m] (d : Fin m) :
    radixUniformPMF m d = (m : ℝ≥0∞)⁻¹ := by rw [radixUniformPMF_def, PMF.ofFintype_apply]

/-- Uniform i.i.d. product probability measure on $\mathbb{N} \to \mathrm{Fin}\, m$ ($m \ne 0$). -/
noncomputable def radixUniformMeasure (m : ℕ) [NeZero m] : Measure (ℕ → Fin m) :=
  Measure.infinitePi fun _ : ℕ ↦ (radixUniformPMF m).toMeasure

/-- Definitional formula for `Real.radixUniformMeasure`. -/
theorem radixUniformMeasure_def (m : ℕ) [NeZero m] :
    radixUniformMeasure m = Measure.infinitePi fun _ : ℕ ↦ (radixUniformPMF m).toMeasure := rfl

/-- `Real.radixUniformMeasure m` is a probability measure on `ℕ → Fin m`. -/
instance instIsProbabilityMeasureRadixUniform (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (radixUniformMeasure m) := by rw [radixUniformMeasure_def]; infer_instance

@[simp, grind =]
theorem radixUniformMeasure_wordCylinder {m : ℕ} [NeZero m] (w : List (Fin m)) :
    radixUniformMeasure m (PiNat.wordCylinder w) = ((m : ℝ≥0∞)⁻¹) ^ w.length := by
  rw [radixUniformMeasure_def, MeasureTheory.infinitePi_wordCylinder]
  have h1 : ∀ i : Fin w.length, (radixUniformPMF m).toMeasure {w[i.1]'i.2} = (m : ℝ≥0∞)⁻¹ :=
    fun _ ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), radixUniformPMF_apply]
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Borel measurability of the greedy base-$m$ digit map `x ↦ digits x m` ($m \ne 0$). -/
@[fun_prop]
theorem measurable_digits {m : ℕ} [NeZero m] : Measurable (fun x : ℝ ↦ digits x m) :=
  Measurable.of_eval fun i ↦ (Measurable.of_discrete (f := Fin.ofNat m)).comp
    (Nat.measurable_floor.comp (measurable_id.mul (measurable_const (a := (m : ℝ) ^ (i + 1)))))

/-- Pushing restricted Lebesgue measure on $[0, 1)$ forward along `x ↦ digits x m` yields
`Real.radixUniformMeasure m`. -/
theorem map_digits_volume_restrict_Ico {m : ℕ} [NeZero m] :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun x : ℝ ↦ digits x m) = radixUniformMeasure m := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ((volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun x : ℝ ↦ digits x m)) :=
    Measure.isFiniteMeasure_map _ _
  refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
  rw [Measure.map_apply measurable_digits (PiNat.measurableSet_wordCylinder w),
    Measure.restrict_apply' measurableSet_Ico, radixUniformMeasure_wordCylinder]
  have hset : (fun x : ℝ ↦ digits x m) ⁻¹' PiNat.wordCylinder w ∩ Set.Ico (0 : ℝ) 1 =
      Set.Ico ((radixVal w : ℝ) / (m : ℝ) ^ w.length)
        ((radixVal w + 1 : ℝ) / (m : ℝ) ^ w.length) := by
    ext x
    refine ⟨fun ⟨hxw, hxI⟩ ↦ (digits_mem_wordCylinder_iff_of_mem_Ico hxI w).mp hxw, fun hxI ↦ ?_⟩
    have hm0 : 0 < m := NeZero.pos m
    have hpos : (0 : ℝ) < (m : ℝ) ^ w.length := by positivity
    have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hpos.le).trans hxI.1
    have hx1 : x < 1 := hxI.2.trans_le ((div_le_one hpos).mpr (by exact_mod_cast radixVal_lt_pow w))
    exact ⟨(digits_mem_wordCylinder_iff_of_mem_Ico ⟨hx0, hx1⟩ w).mpr hxI, hx0, hx1⟩
  rw [hset, Real.volume_Ico]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hsub : ((radixVal w + 1 : ℝ) / (m : ℝ) ^ w.length) -
      ((radixVal w : ℝ) / (m : ℝ) ^ w.length) = ((m : ℝ)⁻¹) ^ w.length := by
    rw [inv_pow]; field_simp [hm_pos.ne']; ring
  rw [hsub, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hm_pos,
    ENNReal.ofReal_natCast]

/-- For $m > 1$, pushing `Real.radixUniformMeasure m` forward along `Real.ofDigits` yields
restricted Lebesgue measure on $[0, 1)$. -/
theorem map_ofDigits_radixUniformMeasure {m : ℕ} [NeZero m] (hm : 1 < m) :
    (radixUniformMeasure m).map (ofDigits (b := m)) = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [← map_digits_volume_restrict_Ico (m := m),
    Measure.map_map continuous_ofDigits.measurable measurable_digits]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ ofDigits_digits hm hx

/-- `Real.radixUniformMeasure m` is ergodic for `TauCeti.Probability.shift (Fin m)`. -/
theorem ergodic_shift_radixUniformMeasure (m : ℕ) [NeZero m] :
    Ergodic (TauCeti.Probability.shift (Fin m)) (radixUniformMeasure m) := by
  rw [radixUniformMeasure_def]; exact Measure.ergodic_shift_infinitePi_const _

private lemma birkhoffAverage_wordCylinder_eq_freq {m : ℕ} (w : List (Fin m)) (N : ℕ)
    (a : ℕ → Fin m) :
    birkhoffAverage ℝ (TauCeti.Probability.shift (Fin m))
      ((PiNat.wordCylinder w).indicator 1) N a =
      (((Finset.range N).filter fun k ↦
        ∀ i : Fin w.length, a (k + i.1) = w[i.1]).card : ℝ) / (N : ℝ) := by
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]; congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmem : (TauCeti.Probability.shift (Fin m))^[k] a ∈ PiNat.wordCylinder w ↔
      ∀ i : Fin w.length, a (k + i.1) = w[i.1] := by
    rw [PiNat.mem_wordCylinder_iff]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · simpa only [TauCeti.Probability.shift_iterate_apply, Nat.add_comm i.1 k] using h i.1 i.2
    · simpa only [TauCeti.Probability.shift_iterate_apply, Nat.add_comm i k] using h ⟨i, hi⟩
  by_cases hk : ∀ i : Fin w.length, a (k + i.1) = w[i.1]
  · simp [hmem.mpr hk, hk]
  · simp [mt hmem.mp hk, hk]

private lemma measurableSet_isNormalDigits {m : ℕ} :
    MeasurableSet {a : ℕ → Fin m | IsNormalDigits a} := by
  have heq : {a : ℕ → Fin m | IsNormalDigits a} =
      ⋂ (w : List (Fin m)) (_ : w ≠ []), {a : ℕ → Fin m | Tendsto
        (fun N : ℕ ↦ birkhoffAverage ℝ (TauCeti.Probability.shift (Fin m))
          ((PiNat.wordCylinder w).indicator 1) N a) atTop (𝓝 (((m : ℝ) ^ w.length)⁻¹))} := by
    ext a
    simp only [Set.mem_ofPred_eq, isNormalDigits_iff, mem_iInter,
      birkhoffAverage_wordCylinder_eq_freq]
  rw [heq]
  refine MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun _ ↦ ?_
  refine measurableSet_tendsto (𝓝 (((m : ℝ) ^ w.length)⁻¹)) fun N ↦ ?_
  have hfun : birkhoffAverage ℝ (TauCeti.Probability.shift (Fin m))
      ((PiNat.wordCylinder w).indicator (1 : (ℕ → Fin m) → ℝ)) N =
      fun a ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        (((PiNat.wordCylinder w).indicator (1 : (ℕ → Fin m) → ℝ)) ∘
          (TauCeti.Probability.shift (Fin m))^[k]) a := by
    ext a; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [hfun]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (measurable_const.indicator (PiNat.measurableSet_wordCylinder w)).comp
      (TauCeti.Probability.measurable_shift_iterate k))

/-- Almost every base-$m$ digit sequence under `Real.radixUniformMeasure m` is normal. -/
theorem ae_radixUniformMeasure_isNormalDigits (m : ℕ) [NeZero m] :
    ∀ᵐ a ∂(radixUniformMeasure m), IsNormalDigits a := by
  simp_rw [isNormalDigits_iff]; rw [ae_all_iff]; intro w
  have hae := (ergodic_shift_radixUniformMeasure m).ae_tendsto_birkhoffAverage_indicator_prob
    (PiNat.measurableSet_wordCylinder w)
  have hreal : (radixUniformMeasure m).real (PiNat.wordCylinder w) = ((m : ℝ) ^ w.length)⁻¹ := by
    rw [Measure.real, radixUniformMeasure_wordCylinder, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, inv_pow]
  rw [hreal] at hae
  filter_upwards [hae] with a ha _
  simpa only [birkhoffAverage_wordCylinder_eq_freq] using ha

private def unpackBlockList {m n : ℕ} [NeZero m] [NeZero (m ^ n)] :
    List (Fin (m ^ n)) → List (Fin m)
  | [] => []
  | d :: U => List.ofFn ((Fin.radixBlockEquiv m n).symm d) ++ unpackBlockList U

private lemma length_unpackBlockList {m n : ℕ} [NeZero m] [NeZero (m ^ n)] :
    ∀ W : List (Fin (m ^ n)), (unpackBlockList W).length = W.length * n
  | [] => by simp [unpackBlockList]
  | _ :: U => by simp [unpackBlockList, length_unpackBlockList U, Nat.succ_mul, Nat.add_comm]

private lemma mem_blockDigits_wordCylinder_iff {m n : ℕ} [NeZero m] [NeZero (m ^ n)] :
    ∀ (W : List (Fin (m ^ n))) (a : ℕ → Fin m),
      blockDigits n a ∈ PiNat.wordCylinder W ↔ a ∈ PiNat.wordCylinder (unpackBlockList W)
  | [], _ => by simp [unpackBlockList]
  | d :: U, a => by
    have hshift : (fun j : ℕ ↦ blockDigits n a (j + 1)) = blockDigits n (fun i ↦ a (i + n)) := by
      ext j
      simp only [val_blockDigits_apply]
      congr 1
      ext t
      rw [show (j + 1) * n + (t : ℕ) = j * n + (t : ℕ) + n by ring]
    have hlen : (List.ofFn ((Fin.radixBlockEquiv m n).symm d)).length = n := by simp
    have hhead : blockDigits n a 0 = d ↔
        ∀ (i : ℕ) (hi : i < (List.ofFn ((Fin.radixBlockEquiv m n).symm d)).length),
          a i = (List.ofFn ((Fin.radixBlockEquiv m n).symm d))[i] := by
      rw [blockDigits_apply, ← Equiv.eq_symm_apply]
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_ofFn, List.length_ofFn]
      exact ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun t ↦ h t.1 t.2⟩
    have hcons : blockDigits n a ∈ PiNat.wordCylinder (d :: U) ↔
        blockDigits n a 0 = d ∧ blockDigits n (fun i ↦ a (i + n)) ∈ PiNat.wordCylinder U := by
      rw [← hshift, PiNat.mem_wordCylinder_iff, PiNat.mem_wordCylinder_iff]
      refine ⟨fun h ↦ ⟨h 0 (Nat.zero_lt_succ _), fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj)⟩,
        fun ⟨h0, hU⟩ j hj ↦ ?_⟩
      cases j with
      | zero => exact h0
      | succ j' => exact hU j' (Nat.lt_of_succ_lt_succ hj)
    have happ : a ∈ PiNat.wordCylinder (unpackBlockList (d :: U)) ↔
        (∀ (i : ℕ) (hi : i < (List.ofFn ((Fin.radixBlockEquiv m n).symm d)).length),
          a i = (List.ofFn ((Fin.radixBlockEquiv m n).symm d))[i]) ∧
          (fun i ↦ a (i + n)) ∈ PiNat.wordCylinder (unpackBlockList U) := by
      simp only [unpackBlockList, PiNat.mem_wordCylinder_iff, List.length_append]
      refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
      · have h' := h i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
        rwa [List.getElem_append_left hi] at h'
      · have h' := h (n + j) (by omega)
        simp only [List.getElem_append_right (by omega :
            (List.ofFn ((Fin.radixBlockEquiv m n).symm d)).length ≤ n + j),
          hlen, Nat.add_sub_cancel_left] at h'
        simpa only [Nat.add_comm n j] using h'
      · by_cases hin : i < (List.ofFn ((Fin.radixBlockEquiv m n).symm d)).length
        · rw [List.getElem_append_left hin]
          exact h1 i hin
        · have hj : i - n < (unpackBlockList U).length := by omega
          simp only [List.getElem_append_right (Nat.not_lt.mp hin), hlen]
          simpa only [Nat.sub_add_cancel (by omega : n ≤ i)] using h2 (i - n) hj
    rw [hcons, hhead, mem_blockDigits_wordCylinder_iff U, happ]

private lemma measurable_blockDigits {m : ℕ} [NeZero m] (n : ℕ) :
    Measurable (blockDigits n : (ℕ → Fin m) → (ℕ → Fin (m ^ n))) :=
  Measurable.of_eval fun j ↦ (Measurable.of_discrete (f := Fin.radixBlockEquiv m n)).comp
    (Measurable.of_eval fun t ↦ measurable_pi_apply (j * n + (t : ℕ)))

private lemma map_blockDigits_radixUniformMeasure {m n : ℕ} [NeZero m] [NeZero (m ^ n)] :
    (radixUniformMeasure m).map (blockDigits n) = radixUniformMeasure (m ^ n) := by
  have : IsFiniteMeasure ((radixUniformMeasure m).map (blockDigits n)) :=
    Measure.isFiniteMeasure_map _ _
  refine MeasureTheory.measure_ext_of_wordCylinder fun W ↦ ?_
  rw [Measure.map_apply (measurable_blockDigits n) (PiNat.measurableSet_wordCylinder W)]
  have hpre : (blockDigits n : (ℕ → Fin m) → (ℕ → Fin (m ^ n))) ⁻¹' PiNat.wordCylinder W =
      PiNat.wordCylinder (unpackBlockList W) := by
    ext a; exact mem_blockDigits_wordCylinder_iff W a
  rw [hpre, radixUniformMeasure_wordCylinder, radixUniformMeasure_wordCylinder,
    length_unpackBlockList]
  push_cast
  rw [mul_comm W.length n, pow_mul, ENNReal.inv_pow]

private lemma ae_radixUniformMeasure_forall_blockDigits (m : ℕ) [NeZero m] :
    ∀ᵐ a ∂(radixUniformMeasure m),
      ∀ n : ℕ, 0 < n → ∀ k : ℕ, IsNormalDigits (blockDigits n (fun i ↦ a (i + k))) := by
  rw [ae_all_iff]; intro n
  by_cases hn : 0 < n
  · simp only [hn, forall_true_left]
    have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
    rw [ae_all_iff]; intro k
    let shiftK : (ℕ → Fin m) → (ℕ → Fin m) := fun a i ↦ a (i + k)
    have hshift_meas : Measurable shiftK := Measurable.of_eval fun i ↦ measurable_pi_apply (i + k)
    have hshift_map : (radixUniformMeasure m).map shiftK = radixUniformMeasure m := by
      rw [radixUniformMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective k)
    have hcomp_map : (radixUniformMeasure m).map (fun a ↦ blockDigits n (shiftK a)) =
        radixUniformMeasure (m ^ n) := by
      change (radixUniformMeasure m).map (blockDigits n ∘ shiftK) = radixUniformMeasure (m ^ n)
      rw [← Measure.map_map (measurable_blockDigits n) hshift_meas, hshift_map,
        map_blockDigits_radixUniformMeasure]
    have hae : ∀ᵐ b ∂((radixUniformMeasure m).map (fun a ↦ blockDigits n (shiftK a))),
        IsNormalDigits b := by
      rw [hcomp_map]; exact ae_radixUniformMeasure_isNormalDigits (m ^ n)
    exact (ae_map_iff ((measurable_blockDigits n).comp hshift_meas).aemeasurable
      measurableSet_isNormalDigits).mp hae
  · exact Eventually.of_forall fun _ h ↦ (hn h).elim

private lemma measurableSet_forall_blockDigits (m : ℕ) [NeZero m] :
    MeasurableSet {a : ℕ → Fin m |
      ∀ n : ℕ, 0 < n → ∀ k : ℕ, IsNormalDigits (blockDigits n (fun i ↦ a (i + k)))} := by
  have heq : {a : ℕ → Fin m |
      ∀ n : ℕ, 0 < n → ∀ k : ℕ, IsNormalDigits (blockDigits n (fun i ↦ a (i + k)))} =
      ⋂ (n : ℕ) (_ : 0 < n) (k : ℕ),
        (fun a : ℕ → Fin m ↦ blockDigits n (fun i ↦ a (i + k))) ⁻¹'
          {b : ℕ → Fin (m ^ n) | IsNormalDigits b} := by
    ext a; simp
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun k ↦ ?_
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  have hmeas : Measurable (fun a : ℕ → Fin m ↦ blockDigits n (fun i ↦ a (i + k))) :=
    (measurable_blockDigits n).comp (Measurable.of_eval fun i ↦ measurable_pi_apply (i + k))
  exact hmeas measurableSet_isNormalDigits

/-- **Borel's Normal Number Theorem (`Set.Ico 0 1` form)**: for $m > 1$, almost every $x \in [0, 1)$
is normal in base $m$. -/
theorem ae_restrict_Ico_isNormalInBase {m : ℕ} (hm : 1 < m) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), IsNormalInBase m x := by
  have : NeZero m := ⟨by omega⟩
  have hmap : ∀ᵐ a ∂((volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun x : ℝ ↦ digits x m)),
      ∀ n : ℕ, 0 < n → ∀ k : ℕ, IsNormalDigits (blockDigits n (fun i ↦ a (i + k))) := by
    rw [map_digits_volume_restrict_Ico]; exact ae_radixUniformMeasure_forall_blockDigits m
  have hpull := (ae_map_iff measurable_digits.aemeasurable
    (measurableSet_forall_blockDigits m)).mp hmap
  filter_upwards [hpull, ae_restrict_mem measurableSet_Ico] with x hblk hx
  refine ⟨hm, fun n hn k ↦ ⟨Nat.one_lt_pow hn.ne' hm, fun b hb ↦ ?_⟩⟩
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  let d : Fin (m ^ n) := ⟨b, hb⟩
  have hfreq := hblk n hn k [d] (List.cons_ne_nil d [])
  simp only [List.length_singleton, pow_one, Fin.forall_fin_one, Fin.val_zero, add_zero,
    List.getElem_cons_zero] at hfreq
  rw [one_div]
  refine hfreq.congr fun N ↦ ?_
  congr 2
  change ((Finset.range N).filter fun j ↦ blockDigits n (fun i ↦ digits x m (i + k)) j = d).card =
    digitCount (m ^ n) ((m : ℝ) ^ k * x) (d : ℕ) N
  rw [digitCount_eq_card_digits]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [digits_fract_pow_mul_pow hm hn x k j, Int.fract_eq_self.mpr hx, blockDigits_apply]
  apply iff_of_eq
  congr 3
  ext t
  rw [Nat.add_right_comm]

/-- **Borel's Normal Number Theorem (`Set.Ioo 0 1` form)**: for $m > 1$, almost every $x \in (0, 1)$
is normal in base $m$. -/
theorem ae_restrict_Ioo_isNormalInBase {m : ℕ} (hm : 1 < m) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), IsNormalInBase m x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]; exact ae_restrict_Ico_isNormalInBase hm

/-- For $m > 1$, almost every $x \in (0, 1)$ has universal base-$m$ digits. -/
theorem ae_restrict_Ioo_hasUniversalDigits {m : ℕ} (hm : 1 < m) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HasUniversalDigits m x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_Ioo_isNormalInBase hm] with
    x hx hnorm
  exact hnorm.hasUniversalDigits_of_mem_Ico (Set.Ioo_subset_Ico_self hx)

/-! ### Reciprocal and fractional-reciprocal Lebesgue-null preimages on $(0, 1)$ -/

/-- If $S \subseteq \mathbb{R}$ has Lebesgue measure zero, then $\{t \in (0, 1) \mid t^{-1} \in S\}$
has Lebesgue measure zero. -/
theorem volume_preimage_inv_Ioo_eq_zero {S : Set ℝ} (hS : volume S = 0) :
    volume {t ∈ Set.Ioo (0 : ℝ) 1 | t⁻¹ ∈ S} = 0 := by
  set A : Set ℝ := S ∩ Set.Ici 1
  have hA_null : volume A = 0 := measure_mono_null Set.inter_subset_left hS
  have hlip : LipschitzOnWith 1 (fun u : ℝ ↦ u⁻¹) A := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.2
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.2
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, inv_sub_inv hx0.ne' hy0.ne',
      abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx.2 hy.2)
  refine measure_mono_null (fun t ⟨⟨ht0, ht1⟩, htS⟩ ↦ ?_)
    (hlip.addHaar_image_eq_zero volume volume le_rfl hA_null)
  exact ⟨t⁻¹, ⟨htS, ((one_lt_inv₀ ht0).mpr ht1).le⟩, inv_inv t⟩

/-- If $S \subseteq \mathbb{R}$ has Lebesgue measure zero, then
$\{t \in (0, 1) \mid \{t^{-1}\} \in S\}$ has Lebesgue measure zero. -/
theorem volume_preimage_fract_inv_Ioo_eq_zero {S : Set ℝ} (hS : volume S = 0) :
    volume {t ∈ Set.Ioo (0 : ℝ) 1 | Int.fract t⁻¹ ∈ S} = 0 := by
  have hfract_null : volume {u : ℝ | Int.fract u ∈ S} = 0 := by
    have hsub : {u : ℝ | Int.fract u ∈ S} ⊆ ⋃ k : ℤ, (fun y : ℝ ↦ y + (k : ℝ)) '' S :=
      fun u hu ↦ mem_iUnion.mpr ⟨⌊u⌋, Int.fract u, hu, Int.fract_add_floor u⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    rw [image_add_right, measure_preimage_add_right]; exact hS
  exact volume_preimage_inv_Ioo_eq_zero (S := {u : ℝ | Int.fract u ∈ S}) hfract_null

/-- For $m > 1$, almost every $t \in (0, 1)$ satisfies `IsNormalInBase m (Int.fract t⁻¹)`. -/
theorem ae_restrict_Ioo_isNormalInBase_fract_inv {m : ℕ} (hm : 1 < m) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), IsNormalInBase m (Int.fract t⁻¹) := by
  have hIco := ae_restrict_Ico_isNormalInBase hm
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hIco
  have hpre := volume_preimage_fract_inv_Ioo_eq_zero hIco
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  refine measure_mono_null (fun t ht ↦ ?_) hpre
  exact ⟨ht.2, ht.1, Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- For $m > 1$, almost every $t \in (0, 1)$ is normal in base $m$ together with $\{t^{-1}\}$. -/
theorem ae_restrict_Ioo_isNormalInBase_and_inv {m : ℕ} (hm : 1 < m) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      IsNormalInBase m t ∧ IsNormalInBase m (Int.fract t⁻¹) :=
  (ae_restrict_Ioo_isNormalInBase hm).and (ae_restrict_Ioo_isNormalInBase_fract_inv hm)

/-- For $m > 1$, almost every $t \in (0, 1)$ and $\{t^{-1}\}$ both have universal base-$m$
digits. -/
theorem ae_restrict_Ioo_hasUniversalDigits_and_inv {m : ℕ} (hm : 1 < m) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      HasUniversalDigits m t ∧ HasUniversalDigits m (Int.fract t⁻¹) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_Ioo_isNormalInBase_and_inv hm] with t ht ⟨h1, h2⟩
  exact ⟨h1.hasUniversalDigits_of_mem_Ico (Set.Ioo_subset_Ico_self ht),
    h2.hasUniversalDigits_of_mem_Ico ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

/-- For every base $m > 1$, there exists $t \in (0, 1)$ such that both $t$ and $\{t^{-1}\}$ are
normal in base $m$. -/
theorem exists_mem_Ioo_isNormalInBase_and_inv {m : ℕ} (hm : 1 < m) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, IsNormalInBase m t ∧ IsNormalInBase m (Int.fract t⁻¹) := by
  have hne : volume.restrict (Set.Ioo (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    have h1 : (volume.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at h1; norm_num at h1
  have : NeBot (ae (volume.restrict (Set.Ioo (0 : ℝ) 1))) := ae_neBot.mpr hne
  exact ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_Ioo_isNormalInBase_and_inv hm)).exists

end BorelNormalNumber

end Real
