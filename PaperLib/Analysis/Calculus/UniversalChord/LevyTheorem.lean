module

public import PaperLib.Analysis.Calculus.UniversalChord.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lévy's Universal Chord Theorem and Higher-Dimensional Codomain Collapse

Building on `PaperLib.Analysis.Calculus.UniversalChord.Basic`, this module proves Lévy's
universal chord theorem on `[a, b]`, constructs explicit continuous equal-endpoint functions
avoiding every non-harmonic chord length `d ≠ (b - a) / n`, characterizes the universal
intersection over `PaperLib.Function.equalEndpointContinuousOn a b` as `{(b - a) / n | n > 0}`,
and proves collapse of the universal intersection to `{b - a}` for Euclidean codomains `ℝ^m`
(`m ≥ 2`).

## Main definitions

- `PaperLib.Function.nonHarmonicChordCounterexample`: explicit continuous equal-endpoint function
  omitting a non-harmonic chord length `d`.
- `PaperLib.Function.planarCircleMap`, `PaperLib.Function.euclideanLoopMap`: continuous
  equal-endpoint Euclidean loop maps into `ℝ^2` and `ℝ^m`.

## Main results

- `PaperLib.Function.exists_mem_Icc_abs_sub_eq_div_and_apply_eq`,
  `PaperLib.Function.div_natCast_mem_levelSetDistSet`: Lévy's universal chord theorem on `[a, b]`.
- `PaperLib.Function.exists_equalEndpointContinuousOn_notMem_levelSetDistSet`,
  `PaperLib.Function.biInter_equalEndpointContinuousOn_levelSetDistSet`: non-harmonic avoidance
  and exact universal intersection characterization.
- `PaperLib.Function.levelSetDistSet_planarCircleMap_Icc_two_pi`,
  `PaperLib.Function.biInter_equalEndpoint_euclideanSpace_levelSetDistSet`: collapse to `{b - a}`
  for Euclidean codomains `ℝ^m` (`m ≥ 2`).

## References

- R. P. Boas and Harold P. Boas, *A Primer of Real Functions*, American Mathematical Society,
  1996, DOI: 10.5948/upo9781614440130.
- Heinz Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven* (1937), in *Springer
  Collected Works in Mathematics*, 2001, DOI: 10.1007/978-3-642-40036-0_27.
- P. K. Sahoo and T. Riedel, *Mean Value Theorems and Functional Equations*, World Scientific,
  1998, DOI: 10.1142/3857.
-/

public section

namespace PaperLib.Function

section UniversalChord

/-- For any real-valued function $f$ continuous on $[a, b]$ ($a \le b$) with $f(a) = f(b)$ and any
positive integer $n > 0$, there exist $x, y \in [a, b]$ with $|x - y| = (b - a) / n$ and
$f(x) = f(y)$. -/
theorem exists_mem_Icc_abs_sub_eq_div_and_apply_eq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : f ∈ equalEndpointContinuousOn a b) {n : ℕ} (hn : 0 < n) :
    ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, |x - y| = (b - a) / n ∧ f x = f y := by
  rw [mem_equalEndpointContinuousOn_iff] at hf
  rcases hf with ⟨hf_cont, hfab⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set d : ℝ := (b - a) / n
  have hd_nonneg : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
  set g : ℝ → ℝ := fun x ↦ f (x + d) - f x
  have hg_cont : ContinuousOn g (Set.Icc a (b - d)) := by
    have hsub1 : Set.MapsTo (fun x ↦ x + d) (Set.Icc a (b - d)) (Set.Icc a b) := by
      rintro x ⟨hax, hxbd⟩
      exact ⟨by linarith, by linarith⟩
    have hsub2 : Set.Icc a (b - d) ⊆ Set.Icc a b := by
      rintro x ⟨hax, hxbd⟩
      exact ⟨hax, by linarith⟩
    exact (hf_cont.comp (continuous_id.add continuous_const).continuousOn hsub1).sub
      (hf_cont.mono hsub2)
  have hsum : ∑ k ∈ Finset.range n, g (a + k * d) = 0 := by
    have hterm : ∀ k : ℕ, g (a + k * d) = f (a + ↑(k + 1) * d) - f (a + k * d) := fun k ↦ by
      simp only [g, Nat.cast_add, Nat.cast_one]
      congr 2
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ f (a + k * d)) n]
    have han : a + (n : ℝ) * d = b := by
      simp only [d]
      field_simp [hn_ne]
      ring
    simp only [Nat.cast_zero, zero_mul, add_zero, han, hfab, sub_self]
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  have hex_le : ∃ k₁ ∈ Finset.range n, g (a + k₁ * d) ≤ 0 := by
    by_contra! hpos
    linarith [Finset.sum_pos hpos hne]
  have hex_ge : ∃ k₂ ∈ Finset.range n, 0 ≤ g (a + k₂ * d) := by
    by_contra! hneg
    linarith [Finset.sum_neg hneg hne]
  rcases hex_le with ⟨k₁, hk₁, hgk₁⟩
  rcases hex_ge with ⟨k₂, hk₂, hgk₂⟩
  have hk_mem : ∀ k ∈ Finset.range n, a + (k : ℝ) * d ∈ Set.Icc a (b - d) := by
    intro k hk
    have hkle : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hkd : (k : ℝ) * d ≤ b - a - d := by
      have h1 : ((k : ℝ) + 1) * d ≤ (n : ℝ) * d :=
        mul_le_mul_of_nonneg_right hkle hd_nonneg
      have h2 : (n : ℝ) * d = b - a := by
        simp only [d]
        field_simp [hn_ne]
      linarith
    exact ⟨by nlinarith, by linarith⟩
  have hx₁_mem : a + k₁ * d ∈ Set.Icc a (b - d) := hk_mem k₁ hk₁
  have hx₂_mem : a + k₂ * d ∈ Set.Icc a (b - d) := hk_mem k₂ hk₂
  have huIcc_sub : Set.uIcc (a + k₁ * d) (a + k₂ * d) ⊆ Set.Icc a (b - d) :=
    Set.uIcc_subset_Icc hx₁_mem hx₂_mem
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (g (a + k₁ * d)) (g (a + k₂ * d)) :=
    Set.mem_uIcc.mpr (Or.inl ⟨hgk₁, hgk₂⟩)
  obtain ⟨c, hc_uIcc, hgc⟩ :=
    intermediate_value_uIcc (hg_cont.mono huIcc_sub) h0_mem
  rcases huIcc_sub hc_uIcc with ⟨hac, hcbd⟩
  refine ⟨c, ⟨hac, by linarith⟩, c + d, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [show c - (c + d) = -d by ring, abs_neg, abs_of_nonneg hd_nonneg]
  · simp only [g] at hgc
    linarith

/-- For any nondegenerate closed interval $[a, b]$ ($a < b$), any $f \in C_{\mathbb{R}}([a, b])$,
and any positive integer $n > 0$, $(b - a) / n$ belongs to `PaperLib.Function.levelSetDistSet` on
$[a, b]$. -/
theorem div_natCast_mem_levelSetDistSet {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : f ∈ equalEndpointContinuousOn a b) {n : ℕ} (hn : 0 < n) :
    (b - a) / n ∈ levelSetDistSet f (Set.Icc a b) := by
  rw [mem_levelSetDistSet_real_iff]
  refine ⟨div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn), ?_⟩
  exact exists_mem_Icc_abs_sub_eq_div_and_apply_eq hab.le hf hn

end UniversalChord

section ConverseAndIntersection

/-- Explicit continuous witness function on $[a, b]$ with equal endpoint values $1$ constructed by
adding a linear drift to a $d$-periodic cosine wave so that chord length $d$ is never realized when
$d > 0$ does not divide $b - a$. -/
noncomputable def nonHarmonicChordCounterexample (a b d x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (x - a) / d) +
    (1 - Real.cos (2 * Real.pi * (b - a) / d)) * ((x - a) / (b - a))

lemma nonHarmonicChordCounterexample_def (a b d x : ℝ) :
    nonHarmonicChordCounterexample a b d x =
      Real.cos (2 * Real.pi * (x - a) / d) +
        (1 - Real.cos (2 * Real.pi * (b - a) / d)) * ((x - a) / (b - a)) := by
  unfold nonHarmonicChordCounterexample; rfl

@[grind =]
lemma nonHarmonicChordCounterexample_apply (a b d x : ℝ) :
    nonHarmonicChordCounterexample a b d x =
      Real.cos (2 * Real.pi * (x - a) / d) +
        (1 - Real.cos (2 * Real.pi * (b - a) / d)) * ((x - a) / (b - a)) := by
  unfold nonHarmonicChordCounterexample; rfl

/-- Whenever $a < b$, `PaperLib.Function.nonHarmonicChordCounterexample` belongs to
$C_{\mathbb{R}}([a, b])$. -/
theorem nonHarmonicChordCounterexample_mem_equalEndpointContinuousOn {a b : ℝ} (hab : a < b)
    (d : ℝ) :
    nonHarmonicChordCounterexample a b d ∈ equalEndpointContinuousOn a b := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [mem_equalEndpointContinuousOn_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (nonHarmonicChordCounterexample a b d) := by
      unfold nonHarmonicChordCounterexample
      fun_prop
    exact hcont.continuousOn
  · simp only [nonHarmonicChordCounterexample_apply, sub_self, mul_zero, zero_div, Real.cos_zero,
      div_self hba, mul_one]
    ring

/-- When $0 < d < b - a$ and $d \ne (b - a) / n$ for every $n > 0$, the witness
`PaperLib.Function.nonHarmonicChordCounterexample` omits $d$ from its level-set distance set on all
of $\mathbb{R}$ (and in particular on $[a, b]$). -/
theorem notMem_levelSetDistSet_nonHarmonicChordCounterexample {a b d : ℝ} (hd_pos : 0 < d)
    (hd_lt : d < b - a) (hd_not_div : ∀ n : ℕ, 0 < n → d ≠ (b - a) / n) :
    d ∉ levelSetDistSet (nonHarmonicChordCounterexample a b d) (Set.Icc a b) := by
  have hba_pos : 0 < b - a := lt_trans hd_pos hd_lt
  have hcos_ne : Real.cos (2 * Real.pi * (b - a) / d) ≠ 1 := by
    intro hcos
    rw [Real.cos_eq_one_iff] at hcos
    rcases hcos with ⟨k, hk⟩
    have h2pi_ne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    have hkd : (k : ℝ) = (b - a) / d := by
      apply mul_right_cancel₀ h2pi_ne
      calc
        (k : ℝ) * (2 * Real.pi) = 2 * Real.pi * (b - a) / d := hk
        _ = ((b - a) / d) * (2 * Real.pi) := by ring
    have hk_pos_real : (0 : ℝ) < k := by
      rw [hkd]
      exact div_pos hba_pos hd_pos
    have hk_pos : 0 < k := Int.cast_pos.mp hk_pos_real
    lift k to ℕ using hk_pos.le
    have hn_pos : 0 < k := by exact_mod_cast hk_pos
    have hd_eq : d = (b - a) / k := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hkd' : (k : ℝ) = (b - a) / d := by exact_mod_cast hkd
      field_simp [hd_pos.ne', hk_ne] at hkd' ⊢
      linarith
    exact hd_not_div k hn_pos hd_eq
  rw [mem_levelSetDistSet_real_iff_exists_add]
  rintro ⟨_, x, _, _, hfeq⟩
  have hper :
      Real.cos (2 * Real.pi * (x + d - a) / d) = Real.cos (2 * Real.pi * (x - a) / d) := by
    have harg : 2 * Real.pi * (x + d - a) / d = 2 * Real.pi * (x - a) / d + 2 * Real.pi := by
      field_simp [hd_pos.ne']
      ring
    rw [harg, Real.cos_add_two_pi]
  simp only [nonHarmonicChordCounterexample_apply] at hfeq
  rw [hper] at hfeq
  have hdiff :
      (1 - Real.cos (2 * Real.pi * (b - a) / d)) * (d / (b - a)) = 0 := by
    have hlin :
        (1 - Real.cos (2 * Real.pi * (b - a) / d)) * ((x + d - a) / (b - a)) -
          (1 - Real.cos (2 * Real.pi * (b - a) / d)) * ((x - a) / (b - a)) = 0 := by
      linarith
    calc
      (1 - Real.cos (2 * Real.pi * (b - a) / d)) * (d / (b - a)) =
          (1 - Real.cos (2 * Real.pi * (b - a) / d)) * ((x + d - a) / (b - a)) -
            (1 - Real.cos (2 * Real.pi * (b - a) / d)) * ((x - a) / (b - a)) := by
        field_simp [hba_pos.ne']
        ring
      _ = 0 := hlin
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact hcos_ne (by linarith)
  · exact (div_pos hd_pos hba_pos).ne' h2

/-- If $0 < d < b - a$ and $d \ne (b - a) / n$ for every $n \in \mathbb{N}$ with $n > 0$, there
exists $f \in C_{\mathbb{R}}([a, b])$ such that $d \notin D_f([a, b])$. -/
theorem exists_equalEndpointContinuousOn_notMem_levelSetDistSet {a b d : ℝ} (hd_pos : 0 < d)
    (hd_lt : d < b - a) (hd_not_div : ∀ n : ℕ, 0 < n → d ≠ (b - a) / n) :
    ∃ f ∈ equalEndpointContinuousOn a b, d ∉ levelSetDistSet f (Set.Icc a b) :=
  ⟨nonHarmonicChordCounterexample a b d,
    nonHarmonicChordCounterexample_mem_equalEndpointContinuousOn
      (sub_pos.mp (lt_trans hd_pos hd_lt)) d,
    notMem_levelSetDistSet_nonHarmonicChordCounterexample hd_pos hd_lt hd_not_div⟩

/-- On any nondegenerate closed interval $[a, b]$ ($a < b$), the intersection of $D_f([a, b])$ over
all $f \in C_{\mathbb{R}}([a, b])$ equals the set of harmonic subdivisions
$\{(b - a) / n \mid n \in \mathbb{N},\ n > 0\}$. -/
theorem biInter_equalEndpointContinuousOn_levelSetDistSet {a b : ℝ} (hab : a < b) :
    (⋂ f ∈ equalEndpointContinuousOn a b, levelSetDistSet f (Set.Icc a b)) =
      {d : ℝ | ∃ n : ℕ, 0 < n ∧ d = (b - a) / n} := by
  ext d
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun hall ↦ ?_, fun ⟨n, hn, hd⟩ f hf ↦ hd ▸ div_natCast_mem_levelSetDistSet hab hf hn⟩
  have hconst_mem : (fun _ : ℝ ↦ (0 : ℝ)) ∈ equalEndpointContinuousOn a b := by
    rw [mem_equalEndpointContinuousOn_iff]
    exact ⟨continuousOn_const, rfl⟩
  have hd_Ioc : d ∈ Set.Ioc 0 (b - a) :=
    levelSetDistSet_Icc_subset_Ioc _ a b (hall _ hconst_mem)
  rcases hd_Ioc.2.eq_or_lt with rfl | hd_lt
  · exact ⟨1, Nat.zero_lt_one, by simp⟩
  · by_contra! hnot
    obtain ⟨f, hf, hdf⟩ :=
      exists_equalEndpointContinuousOn_notMem_levelSetDistSet hd_Ioc.1 hd_lt hnot
    exact hdf (hall f hf)

end ConverseAndIntersection

section HigherDimCodomain

/-- Planar circle parameterization $x \mapsto (\cos x, \sin x)$ into Euclidean $2$-space. -/
noncomputable def planarCircleMap (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then Real.cos x else Real.sin x

lemma planarCircleMap_def (x : ℝ) :
    planarCircleMap x =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then Real.cos x else Real.sin x := by
  unfold planarCircleMap; rfl

@[simp]
lemma planarCircleMap_apply_zero (x : ℝ) : (planarCircleMap x).ofLp 0 = Real.cos x := by
  unfold planarCircleMap; rfl

@[simp]
lemma planarCircleMap_apply_one (x : ℝ) : (planarCircleMap x).ofLp 1 = Real.sin x := by
  unfold planarCircleMap; rfl

/-- `PaperLib.Function.planarCircleMap` is globally continuous on $\mathbb{R}$. -/
theorem continuous_planarCircleMap : Continuous planarCircleMap := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

/-- `PaperLib.Function.planarCircleMap` maps $0$ and $2\pi$ to the same point
$(1, 0) \in \mathbb{R}^2$. -/
theorem planarCircleMap_zero_eq_two_pi : planarCircleMap 0 = planarCircleMap (2 * Real.pi) := by
  ext i
  fin_cases i <;> simp

/-- On $[0, 2\pi]$, the planar loop $x \mapsto (\cos x, \sin x)$ realizes $\{2\pi\}$ as its exact
level-set distance set. -/
theorem levelSetDistSet_planarCircleMap_Icc_two_pi :
    levelSetDistSet planarCircleMap (Set.Icc 0 (2 * Real.pi)) = {2 * Real.pi} := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine Set.Subset.antisymm (fun d hd ↦ ?_) (Set.singleton_subset_iff.mpr ?_)
  · rw [mem_levelSetDistSet_real_iff_exists_add] at hd
    rcases hd with ⟨hd_pos, x, ⟨hx0, _⟩, ⟨_, hxd_le⟩, hfeq⟩
    have hcos : Real.cos (x + d) = Real.cos x := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hfeq
      simpa using h0
    have hsin : Real.sin (x + d) = Real.sin x := by
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hfeq
      simpa using h1
    have hcos_d : Real.cos d = 1 := by
      have hsub : Real.cos (x + d - x) = 1 := by
        rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
      simpa using hsub
    have hd_le : d ≤ 2 * Real.pi := by linarith
    rcases hd_le.eq_or_lt with rfl | hd_lt
    · exact Set.mem_singleton _
    · have hd0 : d = 0 :=
        (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hd_lt).mp hcos_d
      exact False.elim (hd_pos.ne' hd0)
  · simpa [sub_zero] using
      sub_mem_levelSetDistSet_Icc (f := planarCircleMap) h2pi planarCircleMap_zero_eq_two_pi

/-- Rescaled circle loop $[a, b] \to \mathbb{R}^m$ placing $\cos(2\pi(x - a)/(b - a))$ and
$\sin(2\pi(x - a)/(b - a))$ in the first two coordinates and $0$ in remaining coordinates. -/
noncomputable def euclideanLoopMap (m : ℕ) (a b x : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦
    if (i : ℕ) = 0 then Real.cos (2 * Real.pi * (x - a) / (b - a))
    else if (i : ℕ) = 1 then Real.sin (2 * Real.pi * (x - a) / (b - a))
    else 0

lemma euclideanLoopMap_def (m : ℕ) (a b x : ℝ) :
    euclideanLoopMap m a b x =
      WithLp.toLp 2 fun i : Fin m ↦
        if (i : ℕ) = 0 then Real.cos (2 * Real.pi * (x - a) / (b - a))
        else if (i : ℕ) = 1 then Real.sin (2 * Real.pi * (x - a) / (b - a))
        else 0 := by
  unfold euclideanLoopMap; rfl

@[simp]
lemma euclideanLoopMap_ofLp_apply (m : ℕ) (a b x : ℝ) (i : Fin m) :
    (euclideanLoopMap m a b x).ofLp i =
      if (i : ℕ) = 0 then Real.cos (2 * Real.pi * (x - a) / (b - a))
      else if (i : ℕ) = 1 then Real.sin (2 * Real.pi * (x - a) / (b - a))
      else 0 := by
  unfold euclideanLoopMap; rfl

/-- `PaperLib.Function.euclideanLoopMap` is continuous for all $m, a, b$. -/
theorem continuous_euclideanLoopMap (m : ℕ) (a b : ℝ) : Continuous (euclideanLoopMap m a b) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  split_ifs
  · fun_prop
  · fun_prop
  · exact continuous_const

/-- Whenever $a < b$, `PaperLib.Function.euclideanLoopMap` agrees at $a$ and $b$. -/
theorem euclideanLoopMap_endpoints_eq (m : ℕ) {a b : ℝ} (hab : a < b) :
    euclideanLoopMap m a b a = euclideanLoopMap m a b b := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  ext i
  simp only [euclideanLoopMap_ofLp_apply, sub_self, mul_zero, zero_div, Real.cos_zero,
    Real.sin_zero, mul_div_assoc, div_self hba, mul_one, Real.cos_two_pi, Real.sin_two_pi]

/-- For every Euclidean codomain dimension $m \ge 2$ and every $a < b$,
`PaperLib.Function.euclideanLoopMap` realizes $\{b - a\}$ as its exact level-set distance set on
$[a, b]$. -/
theorem levelSetDistSet_euclideanLoopMap_Icc {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (hab : a < b) :
    levelSetDistSet (euclideanLoopMap m a b) (Set.Icc a b) = {b - a} := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine Set.Subset.antisymm (fun d hd ↦ ?_) (Set.singleton_subset_iff.mpr ?_)
  · rw [mem_levelSetDistSet_real_iff_exists_add] at hd
    rcases hd with ⟨hd_pos, x, ⟨hax, _⟩, ⟨_, hxdb⟩, hfeq⟩
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hcos :
        Real.cos (2 * Real.pi * (x + d - a) / (b - a)) =
          Real.cos (2 * Real.pi * (x - a) / (b - a)) := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i0) hfeq
      simpa [i0] using h0
    have hsin :
        Real.sin (2 * Real.pi * (x + d - a) / (b - a)) =
          Real.sin (2 * Real.pi * (x - a) / (b - a)) := by
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i1) hfeq
      simpa [i1] using h1
    set θ : ℝ := 2 * Real.pi * d / (b - a)
    have hcos_θ : Real.cos θ = 1 := by
      have hdiff :
          2 * Real.pi * (x + d - a) / (b - a) - 2 * Real.pi * (x - a) / (b - a) = θ := by
        simp only [θ]
        field_simp [hba.ne']
        ring
      rw [← hdiff, Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    have hd_le : d ≤ b - a := by linarith
    rcases hd_le.eq_or_lt with rfl | hd_lt
    · exact Set.mem_singleton _
    · have hθ_pos : 0 < θ := by positivity
      have hθ_lt : θ < 2 * Real.pi := by
        simp only [θ]
        rw [mul_div_assoc]
        exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hba).mpr hd_lt)
      have hθ0 : θ = 0 :=
        (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hθ_lt).mp hcos_θ
      exact False.elim (hθ_pos.ne' hθ0)
  · exact sub_mem_levelSetDistSet_Icc hab (euclideanLoopMap_endpoints_eq m hab)

/-- When the codomain is Euclidean space $\mathbb{R}^m$ of dimension $m \ge 2$ and $a < b$, the
intersection of $D_f([a, b])$ over all continuous maps $f : \mathbb{R} \to \mathbb{R}^m$ on $[a, b]$
satisfying $f(a) = f(b)$ collapses to $\{b - a\}$. -/
theorem biInter_equalEndpoint_euclideanSpace_levelSetDistSet {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (hab : a < b) :
    (⋂ f ∈ {g : ℝ → EuclideanSpace ℝ (Fin m) | ContinuousOn g (Set.Icc a b) ∧ g a = g b},
        levelSetDistSet f (Set.Icc a b)) = {b - a} := by
  refine Set.Subset.antisymm (fun d hd ↦ ?_) (Set.singleton_subset_iff.mpr ?_)
  · rw [Set.mem_iInter₂] at hd
    have hmem :
        euclideanLoopMap m a b ∈
          {g : ℝ → EuclideanSpace ℝ (Fin m) | ContinuousOn g (Set.Icc a b) ∧ g a = g b} :=
      ⟨(continuous_euclideanLoopMap m a b).continuousOn, euclideanLoopMap_endpoints_eq m hab⟩
    rw [← levelSetDistSet_euclideanLoopMap_Icc hm hab]
    exact hd _ hmem
  · rw [Set.mem_iInter₂]
    rintro f ⟨_, hfab⟩
    exact sub_mem_levelSetDistSet_Icc hab hfab

end HigherDimCodomain

end PaperLib.Function
