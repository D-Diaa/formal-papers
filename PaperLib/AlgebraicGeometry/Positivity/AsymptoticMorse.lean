module

public import PaperLib.AlgebraicGeometry.Positivity.AsymptoticCohomology

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Asymptotic Holomorphic Morse Sums, Perturbation Invariance, and Serre Duality

Following Demailly's formulation of asymptotic cohomology and holomorphic Morse inequalities, this
module develops sequence-level sub-top-degree perturbation invariance, alternating Morse-sum
duality without limit-existence assumptions, the scheme-theoretic asymptotic holomorphic Morse sum
$\widehat{m}^q_{k,d}(X, a)$ on `LineBundleClass X`, and exact evaluations on projective space:

1. **Normalized cohomology ratios, $O(m^{d-1})$ invariance, and real Morse duality**:
   the degree-$d$ normalized ratio `normalizedCohomologyRatio`, invariance of both limits and
   upper limits under $O(m^{d-1})$ perturbations, the exact algebraic identity
   `alternatingMorseSum_eq_eulerChar_add_dual`, its $\limsup$ consequence
   `limsup_alternatingMorseSum_eq_add_dual` under asymptotic Riemann–Roch, and asymptotic
   Serre-duality transfer without assuming cohomology limits exist.
2. **Asymptotic holomorphic Morse sums on `LineBundleClass X`**:
   the signed truncated Euler characteristic `morseTruncatedSum` and its degree-$d$ upper limit
   `asymptoticMorseSum`, degree-zero agreement with `volume`, exact evaluation under degreewise
   limit existence, rescaling bounds under tensor powers $a^p$, cross-scheme $O(m^{d-1})$
   invariance (capturing Leray pullback invariance), and asymptotic Serre duality linking
   $\widehat{m}^q_{k,d}(X, a)$ to $(-1)^q I + \widehat{m}^{d-1-q}_{k,d}(X, a^{-1})$.
3. **Complete asymptotic Morse-sum table and witnesses on projective space $\mathbb{P}^d_k$**:
   degreewise cohomology limits `tendsto_normalizedCohomologyRatio_projTwistingClass`, asymptotic
   Riemann–Roch for $\chi_{\le d}(\mathbb{P}^d_k, [\mathcal{O}(n)]^m)$, the exact formula
   `asymptoticMorseSum_projTwistingClass` for all $d \ge 1$, $n \in \mathbb{Z}$, and
   $q \in \mathbb{N}$, and concrete `[Nontrivial]` witnesses attaining positive, zero, and
   negative Morse sums on $\mathbb{P}^1_{\mathbb{Q}}$ and $\mathbb{P}^2_{\mathbb{Q}}$.

## Main declarations

* `LineBundleClass.normalizedCohomologyRatio`, `LineBundleClass.alternatingMorseSum`,
  `LineBundleClass.totalEulerChar`
* `LineBundleClass.tendsto_normalizedCohomologyRatio_iff_of_sub_le`,
  `LineBundleClass.limsup_normalizedCohomologyRatio_eq_of_isBigO`
* `LineBundleClass.alternatingMorseSum_eq_eulerChar_add_dual`,
  `LineBundleClass.limsup_alternatingMorseSum_eq_add_dual`,
  `LineBundleClass.limsup_alternatingMorseSum_eq_add_dual_of_serreDuality`
* `LineBundleClass.morseTruncatedSum`, `LineBundleClass.asymptoticMorseSum`
* `LineBundleClass.asymptoticMorseSum_zero`,
  `LineBundleClass.asymptoticMorseSum_eq_sum_of_tendsto`,
  `LineBundleClass.asymptoticMorseSum_pow_le`,
  `LineBundleClass.asymptoticMorseSum_pow_eq_of_tendsto`
* `LineBundleClass.asymptoticCohomology_eq_of_cohomologyFinrank_sub_le`,
  `LineBundleClass.asymptoticMorseSum_eq_of_cohomologyFinrank_sub_le`,
  `LineBundleClass.asymptoticMorseSum_eq_add_inv_of_serreDuality`
* `LineBundleClass.tendsto_normalizedCohomologyRatio_projTwistingClass`,
  `LineBundleClass.asymptoticMorseSum_projTwistingClass`
-/

public section

open AlgebraicGeometry Filter
open PaperLib.AlgebraicGeometry.LineBundleClass
open scoped ENNReal NNReal Topology

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-! ### Part 1: Normalized Growth Ratios, $O(m^{d-1})$ Invariance, and Real Morse Duality -/

noncomputable section SequenceAsymptotics

/-- The degree-$d$ normalized cohomology growth ratio $d!\, f(m) / m^d$ of a real sequence
$f : \mathbb{N} \to \mathbb{R}$. -/
def normalizedCohomologyRatio (d : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  (d.factorial : ℝ) * f m / ((m : ℝ) ^ d)

theorem normalizedCohomologyRatio_def (d : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    normalizedCohomologyRatio d f m = (d.factorial : ℝ) * f m / ((m : ℝ) ^ d) := by rfl

@[simp, grind =]
theorem normalizedCohomologyRatio_zero (d m : ℕ) :
    normalizedCohomologyRatio d (fun _ ↦ 0) m = 0 := by
  simp [normalizedCohomologyRatio_def]

@[simp]
theorem normalizedCohomologyRatio_add (d : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    normalizedCohomologyRatio d (fun n ↦ f n + g n) m =
      normalizedCohomologyRatio d f m + normalizedCohomologyRatio d g m := by
  simp only [normalizedCohomologyRatio_def, mul_add, add_div]

@[simp]
theorem normalizedCohomologyRatio_sub (d : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    normalizedCohomologyRatio d (fun n ↦ f n - g n) m =
      normalizedCohomologyRatio d f m - normalizedCohomologyRatio d g m := by
  simp only [normalizedCohomologyRatio_def, mul_sub, sub_div]

@[simp]
theorem normalizedCohomologyRatio_const_mul (d : ℕ) (c : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    normalizedCohomologyRatio d (fun n ↦ c * f n) m = c * normalizedCohomologyRatio d f m := by
  simp only [normalizedCohomologyRatio_def]; ring

/-- `normalizedCohomologyRatio` distributes over finite sums of sequences. -/
theorem normalizedCohomologyRatio_sum {ι : Type*} (d : ℕ) (s : Finset ι) (h : ι → ℕ → ℝ) (m : ℕ) :
    normalizedCohomologyRatio d (fun n ↦ ∑ i ∈ s, h i n) m =
      ∑ i ∈ s, normalizedCohomologyRatio d (h i) m := by
  simp only [normalizedCohomologyRatio_def, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]

/-- A nonnegative sequence has nonnegative normalized cohomology ratios. -/
theorem normalizedCohomologyRatio_nonneg (d : ℕ) {f : ℕ → ℝ} {m : ℕ} (hf : 0 ≤ f m) :
    0 ≤ normalizedCohomologyRatio d f m := by
  rw [normalizedCohomologyRatio_def]; positivity

private lemma limsup_add_of_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u)
    (hv : Filter.Tendsto v Filter.atTop (𝓝 L)) :
    Filter.limsup (fun m ↦ u m + v m) Filter.atTop = Filter.limsup u Filter.atTop + L := by
  have hv_le := hv.isBoundedUnder_le
  have hv_ge := hv.isBoundedUnder_ge
  refine le_antisymm ?_ ?_
  · calc
      Filter.limsup (fun m ↦ u m + v m) Filter.atTop
        = Filter.limsup (v + u) Filter.atTop :=
            Filter.limsup_congr (Eventually.of_forall fun m ↦ add_comm (u m) (v m))
      _ ≤ Filter.limsup v Filter.atTop + Filter.limsup u Filter.atTop :=
            limsup_add_le hv_ge hv_le hu_cobdd hu_bdd
      _ = Filter.limsup u Filter.atTop + L := by rw [hv.limsup_eq, add_comm]
  · calc
      Filter.limsup u Filter.atTop + L
        = Filter.limsup u Filter.atTop + Filter.liminf v Filter.atTop := by rw [hv.liminf_eq]
      _ ≤ Filter.limsup (u + v) Filter.atTop := le_limsup_add hu_bdd hu_cobdd hv_le hv_ge

private lemma limsup_const_mul_nonneg {c : ℝ} (hc : 0 ≤ c) {u : ℕ → ℝ}
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u) :
    Filter.limsup (fun m ↦ c * u m) Filter.atTop = c * Filter.limsup u Filter.atTop :=
  (Monotone.map_limsSup_of_continuousAt (F := Filter.atTop.map u) (f := fun x : ℝ ↦ c * x)
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc) (continuous_const_mul c).continuousAt
    hu_bdd hu_cobdd).symm

/-- **Sub-top-degree vanishing.** If $d \ge 1$ and $|f(m)| \le C m^{d-1}$ for eventually all
$m \in \mathbb{N}$, then $d!\, f(m) / m^d \to 0$ as $m \to \infty$. -/
theorem tendsto_normalizedCohomologyRatio_zero_of_abs_le {d : ℕ} (hd : 1 ≤ d) {f : ℕ → ℝ}
    (hO : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop, |f m| ≤ C * (m : ℝ) ^ (d - 1)) :
    Filter.Tendsto (normalizedCohomologyRatio d f) Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hO
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * C / (m : ℝ)) Filter.atTop (𝓝 0))
  refine (hC.and (eventually_ge_atTop 1)).mono fun m ⟨hm, hm1⟩ ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
  have hpow : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  dsimp only [Function.comp_apply]
  rw [normalizedCohomologyRatio_def, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos hmd_pos]
  calc
    (d.factorial : ℝ) * |f m| / ((m : ℝ) ^ d)
      ≤ (d.factorial : ℝ) * (C * (m : ℝ) ^ (d - 1)) / ((m : ℝ) ^ d) := by gcongr
    _ = (d.factorial : ℝ) * C / (m : ℝ) := by
          rw [hpow]; have h1 : (m : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hm_pos (d - 1)).ne'
          have h2 : (m : ℝ) ≠ 0 := hm_pos.ne'; field_simp

/-- If $d \ge 1$ and $|f(m) - g(m)| \le C m^{d-1}$ eventually, then the normalized difference
$d!\, (f(m) - g(m)) / m^d$ tends to $0$ as $m \to \infty$. -/
theorem tendsto_normalizedCohomologyRatio_sub_zero {d : ℕ} (hd : 1 ≤ d) {f g : ℕ → ℝ}
    (hO : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop, |f m - g m| ≤ C * (m : ℝ) ^ (d - 1)) :
    Filter.Tendsto (fun m ↦ normalizedCohomologyRatio d (fun n ↦ f n - g n) m)
      Filter.atTop (𝓝 0) :=
  tendsto_normalizedCohomologyRatio_zero_of_abs_le hd hO

/-- **$O(m^{d-1})$ limit invariance.** If $d \ge 1$ and $|f(m) - g(m)| \le C m^{d-1}$ eventually,
then $d!\, f(m) / m^d \to L$ if and only if $d!\, g(m) / m^d \to L$. -/
theorem tendsto_normalizedCohomologyRatio_iff_of_sub_le {d : ℕ} (hd : 1 ≤ d)
    {f g : ℕ → ℝ} {L : ℝ}
    (hO : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop, |f m - g m| ≤ C * (m : ℝ) ^ (d - 1)) :
    Filter.Tendsto (normalizedCohomologyRatio d f) Filter.atTop (𝓝 L) ↔
      Filter.Tendsto (normalizedCohomologyRatio d g) Filter.atTop (𝓝 L) := by
  have hsub : Filter.Tendsto
      (fun m ↦ normalizedCohomologyRatio d f m - normalizedCohomologyRatio d g m)
      Filter.atTop (𝓝 0) := by
    simpa only [normalizedCohomologyRatio_sub] using
      tendsto_normalizedCohomologyRatio_sub_zero hd hO
  exact ⟨fun hf ↦ by simpa only [sub_zero, sub_sub_cancel] using hf.sub hsub,
    fun hg ↦ by simpa only [add_zero, add_sub_cancel] using hg.add hsub⟩

/-- **$O(m^{d-1})$ upper-limit invariance.** If $d \ge 1$, $|f(m) - g(m)| \le C m^{d-1}$
eventually, and the normalized sequence $d!\, g(m) / m^d$ is eventually bounded above and
cobounded above, then $\limsup_{m \to \infty} d!\, f(m) / m^d =
\limsup_{m \to \infty} d!\, g(m) / m^d$. -/
theorem limsup_normalizedCohomologyRatio_eq_of_isBigO {d : ℕ} (hd : 1 ≤ d) {f g : ℕ → ℝ}
    (hO : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop, |f m - g m| ≤ C * (m : ℝ) ^ (d - 1))
    (hg_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (normalizedCohomologyRatio d g))
    (hg_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (normalizedCohomologyRatio d g)) :
    Filter.limsup (normalizedCohomologyRatio d f) Filter.atTop =
      Filter.limsup (normalizedCohomologyRatio d g) Filter.atTop := by
  have hsub := tendsto_normalizedCohomologyRatio_sub_zero hd hO
  have hcongr : normalizedCohomologyRatio d f =
      fun m ↦ normalizedCohomologyRatio d g m +
        normalizedCohomologyRatio d (fun n ↦ f n - g n) m := by
    funext m; rw [normalizedCohomologyRatio_sub]; ring
  rw [hcongr, limsup_add_of_tendsto hg_bdd hg_cobdd hsub, add_zero]

/-- The real alternating holomorphic Morse sum $\sum_{j=0}^q (-1)^{q - j} h(j)$ through degree
$q$ of a real-valued cohomology table $h : \mathbb{N} \to \mathbb{R}$. -/
def alternatingMorseSum (q : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) * h j

theorem alternatingMorseSum_def (q : ℕ) (h : ℕ → ℝ) :
    alternatingMorseSum q h = ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) * h j := by rfl

@[simp, grind =]
theorem alternatingMorseSum_zero (h : ℕ → ℝ) : alternatingMorseSum 0 h = h 0 := by
  simp [alternatingMorseSum_def]

/-- One-step recursion for the alternating Morse sum:
$\sum_{j=0}^{q+1} (-1)^{q+1-j} h(j) = h(q+1) - \sum_{j=0}^q (-1)^{q-j} h(j)$. -/
theorem alternatingMorseSum_succ (q : ℕ) (h : ℕ → ℝ) :
    alternatingMorseSum (q + 1) h = h (q + 1) - alternatingMorseSum q h := by
  rw [alternatingMorseSum_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
    alternatingMorseSum_def, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show q + 1 - j = (q - j) + 1 by omega, pow_succ]; ring

/-- The truncated Euler characteristic $\sum_{j=0}^d (-1)^j h(j)$ through degree $d$ of a
real-valued cohomology table $h : \mathbb{N} \to \mathbb{R}$. -/
def totalEulerChar (d : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * h j

theorem totalEulerChar_def (d : ℕ) (h : ℕ → ℝ) :
    totalEulerChar d h = ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * h j := by rfl

@[simp, grind =]
theorem totalEulerChar_zero (h : ℕ → ℝ) : totalEulerChar 0 h = h 0 := by
  simp [totalEulerChar_def]

private lemma neg_one_pow_mul_eq_sub {R : Type*} [Ring R] {q j : ℕ} (hjq : j ≤ q) :
    (-1 : R) ^ q * (-1 : R) ^ j = (-1 : R) ^ (q - j) := by
  rw [← pow_add, show q + j = (q - j) + 2 * j by omega, pow_add, pow_mul]; norm_num

/-- At $q = d$, the alternating Morse sum equals $(-1)^d$ times the total Euler characteristic. -/
theorem alternatingMorseSum_eq_totalEulerChar (d : ℕ) (h : ℕ → ℝ) :
    alternatingMorseSum d h = (-1 : ℝ) ^ d * totalEulerChar d h := by
  rw [alternatingMorseSum_def, totalEulerChar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← mul_assoc, neg_one_pow_mul_eq_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- **Exact algebraic Morse-sum duality identity.** For any $q < d$ and any
$h : \mathbb{N} \to \mathbb{R}$,
$\sum_{j=0}^q (-1)^{q-j} h(j) = (-1)^q \sum_{j=0}^d (-1)^j h(j) +
\sum_{r=0}^{d-1-q} (-1)^{(d-1-q)-r} h(d-r)$. -/
theorem alternatingMorseSum_eq_eulerChar_add_dual {d q : ℕ} (hq : q < d) (h : ℕ → ℝ) :
    alternatingMorseSum q h =
      (-1 : ℝ) ^ q * totalEulerChar d h +
        alternatingMorseSum (d - 1 - q) (fun r ↦ h (d - r)) := by
  have hsplit : (-1 : ℝ) ^ q * totalEulerChar d h =
      alternatingMorseSum q h - alternatingMorseSum (d - 1 - q) (fun r ↦ h (d - r)) := by
    rw [totalEulerChar_def, show d + 1 = (q + 1) + (d - q) by omega, Finset.sum_range_add,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    have hfirst : ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ q * ((-1 : ℝ) ^ j * h j) =
        alternatingMorseSum q h := by
      rw [alternatingMorseSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc, neg_one_pow_mul_eq_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hsecond :
        ∑ k ∈ Finset.range (d - q), (-1 : ℝ) ^ q * ((-1 : ℝ) ^ (q + 1 + k) * h (q + 1 + k)) =
          -alternatingMorseSum (d - 1 - q) (fun r ↦ h (d - r)) := by
      rw [alternatingMorseSum_def, ← Finset.sum_neg_distrib,
        show d - 1 - q + 1 = d - q by omega,
        ← Finset.sum_range_reflect (fun r ↦ -((-1 : ℝ) ^ (d - 1 - q - r) * h (d - r))) (d - q)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k < d - q := Finset.mem_range.mp hk
      have hsign : (-1 : ℝ) ^ q * (-1 : ℝ) ^ (q + 1 + k) = -((-1 : ℝ) ^ k) := by
        rw [← pow_add, show q + (q + 1 + k) = 2 * q + 1 + k by omega, pow_add, pow_add, pow_mul]
        norm_num
      rw [show d - (d - q - 1 - k) = q + 1 + k by omega,
        show d - 1 - q - (d - q - 1 - k) = k by omega, ← mul_assoc, hsign, neg_mul]
    rw [hfirst, hsecond, sub_eq_add_neg]
  linarith

/-- If every sequence $m \mapsto h(m, j)$ ($0 \le j \le q$) satisfies an eventual bound
$|h(m, j)| \le C_j m^d$, then the normalized alternating Morse sum is eventually bounded above
and below (hence both bounded above and cobounded above). -/
theorem isBoundedUnder_normalizedCohomologyRatio_alternatingMorseSum {d q : ℕ} {h : ℕ → ℕ → ℝ}
    (hbdd : ∀ j ≤ q, ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop, |h m j| ≤ C * (m : ℝ) ^ d) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m ↦ normalizedCohomologyRatio d (fun n ↦ alternatingMorseSum q (h n)) m) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m ↦ normalizedCohomologyRatio d (fun n ↦ alternatingMorseSum q (h n)) m) := by
  choose C hC using hbdd
  let M : ℝ := (d.factorial : ℝ) * ∑ j ∈ (Finset.range (q + 1)).attach,
    max (C j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))) 0
  have hM : ∀ᶠ m : ℕ in Filter.atTop,
      |normalizedCohomologyRatio d (fun n ↦ alternatingMorseSum q (h n)) m| ≤ M := by
    have hall : ∀ᶠ m : ℕ in Filter.atTop, ∀ j : {j // j ∈ Finset.range (q + 1)},
        |h m j.1| ≤ C j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)) * (m : ℝ) ^ d :=
      Filter.eventually_all.mpr fun j ↦ hC j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))
    refine (hall.and (eventually_ge_atTop 1)).mono fun m ⟨hm, hm1⟩ ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
    rw [normalizedCohomologyRatio_def, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos hm_pos]
    have hsum_le : |alternatingMorseSum q (h m)| ≤
        (∑ j ∈ (Finset.range (q + 1)).attach,
          max (C j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))) 0) * (m : ℝ) ^ d := by
      rw [alternatingMorseSum_def, ← Finset.sum_attach (Finset.range (q + 1)), Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (hm j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm_pos.le)
    calc
      (d.factorial : ℝ) * |alternatingMorseSum q (h m)| / ((m : ℝ) ^ d)
        ≤ (d.factorial : ℝ) * ((∑ j ∈ (Finset.range (q + 1)).attach,
            max (C j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))) 0) * (m : ℝ) ^ d) /
              ((m : ℝ) ^ d) := by gcongr
      _ = M := by dsimp only [M]; field_simp [hm_pos.ne']
  exact ⟨⟨M, Filter.eventually_map.mpr (hM.mono fun _ hm ↦ (abs_le.mp hm).2)⟩,
    ⟨-M, Filter.eventually_map.mpr (hM.mono fun _ hm ↦ (abs_le.mp hm).1)⟩⟩

/-- **Asymptotic Morse-sum duality without limit existence.** Let $q < d$, assume the normalized
Euler characteristic $d!\, \chi_{\le d}(h_m) / m^d$ converges to $I \in \mathbb{R}$, and assume
the dual normalized alternating Morse sum is eventually bounded above and cobounded above. Then
$\limsup_{m \to \infty} d!\, M_q(h_m) / m^d =
(-1)^q I + \limsup_{m \to \infty} d!\, M_{d-1-q}(h_m(d - \cdot)) / m^d$. -/
theorem limsup_alternatingMorseSum_eq_add_dual {d q : ℕ} (hq : q < d) {h : ℕ → ℕ → ℝ} {I : ℝ}
    (hchi : Filter.Tendsto
      (fun m ↦ normalizedCohomologyRatio d (fun n ↦ totalEulerChar d (h n)) m)
      Filter.atTop (𝓝 I))
    (hdual_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun m ↦ normalizedCohomologyRatio d
        (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r))) m))
    (hdual_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun m ↦ normalizedCohomologyRatio d
        (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r))) m)) :
    Filter.limsup
        (fun m ↦ normalizedCohomologyRatio d (fun n ↦ alternatingMorseSum q (h n)) m)
        Filter.atTop =
      (-1 : ℝ) ^ q * I +
        Filter.limsup
          (fun m ↦ normalizedCohomologyRatio d
            (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r))) m)
          Filter.atTop := by
  have hcongr :
      (fun m ↦ normalizedCohomologyRatio d (fun n ↦ alternatingMorseSum q (h n)) m) =
        fun m ↦ normalizedCohomologyRatio d
            (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r))) m +
          (-1 : ℝ) ^ q * normalizedCohomologyRatio d (fun n ↦ totalEulerChar d (h n)) m := by
    funext m
    have halg := congrArg (fun x ↦ (d.factorial : ℝ) * x / ((m : ℝ) ^ d))
      (alternatingMorseSum_eq_eulerChar_add_dual hq (h m))
    simpa only [normalizedCohomologyRatio_def, mul_add, add_div, mul_left_comm, mul_div_assoc,
      add_comm] using halg
  rw [hcongr, limsup_add_of_tendsto hdual_bdd hdual_cobdd (hchi.const_mul ((-1 : ℝ) ^ q)),
    add_comm]

/-- **Single-degree asymptotic Serre duality for limits.** If $d \ge 1$ and
$|h^{\mathrm{dual}}(m, d - q) - h(m, q)| \le C m^{d-1}$ eventually, then the normalized degree-$q$
ratio of $h$ tends to $L$ if and only if the normalized degree-$(d-q)$ ratio of $h^{\mathrm{dual}}$
tends to $L$. -/
theorem tendsto_normalizedCohomologyRatio_iff_of_serreDuality {d q : ℕ} (hd : 1 ≤ d)
    {h hDual : ℕ → ℕ → ℝ} {L : ℝ}
    (hserre : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |hDual m (d - q) - h m q| ≤ C * (m : ℝ) ^ (d - 1)) :
    Filter.Tendsto (normalizedCohomologyRatio d (fun m ↦ h m q)) Filter.atTop (𝓝 L) ↔
      Filter.Tendsto (normalizedCohomologyRatio d (fun m ↦ hDual m (d - q))) Filter.atTop (𝓝 L) :=
  (tendsto_normalizedCohomologyRatio_iff_of_sub_le hd hserre).symm

/-- **Single-degree asymptotic Serre duality for upper limits.** If $d \ge 1$,
$|h^{\mathrm{dual}}(m, d - q) - h(m, q)| \le C m^{d-1}$ eventually, and the normalized degree-$q$
ratio of $h$ is eventually bounded above and cobounded above, then the two upper limits coincide.
-/
theorem limsup_normalizedCohomologyRatio_eq_of_serreDuality {d q : ℕ} (hd : 1 ≤ d)
    {h hDual : ℕ → ℕ → ℝ}
    (hserre : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |hDual m (d - q) - h m q| ≤ C * (m : ℝ) ^ (d - 1))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (normalizedCohomologyRatio d (fun m ↦ h m q)))
    (hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (normalizedCohomologyRatio d (fun m ↦ h m q))) :
    Filter.limsup (normalizedCohomologyRatio d (fun m ↦ h m q)) Filter.atTop =
      Filter.limsup (normalizedCohomologyRatio d (fun m ↦ hDual m (d - q))) Filter.atTop :=
  (limsup_normalizedCohomologyRatio_eq_of_isBigO hd hserre hbdd hcobdd).symm

private lemma abs_alternatingMorseSum_sub_le {q : ℕ} {f g : ℕ → ℕ → ℝ} {d : ℕ}
    (hO : ∀ r ≤ q, ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop, |f m r - g m r| ≤ C * (m : ℝ) ^ (d - 1)) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |alternatingMorseSum q (f m) - alternatingMorseSum q (g m)| ≤ C * (m : ℝ) ^ (d - 1) := by
  choose C hC using hO
  let S : ℝ := ∑ r ∈ (Finset.range (q + 1)).attach,
    max (C r.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2))) 0
  refine ⟨S, ?_⟩
  have hall : ∀ᶠ m : ℕ in Filter.atTop, ∀ r : {r // r ∈ Finset.range (q + 1)},
      |f m r.1 - g m r.1| ≤ C r.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)) *
        (m : ℝ) ^ (d - 1) :=
    Filter.eventually_all.mpr fun r ↦ hC r.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2))
  refine (hall.and (eventually_ge_atTop 1)).mono fun m ⟨hm, hm1⟩ ↦ ?_
  have hpow_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ (d - 1) := by positivity
  have hdiff : alternatingMorseSum q (f m) - alternatingMorseSum q (g m) =
      ∑ r ∈ (Finset.range (q + 1)).attach, (-1 : ℝ) ^ (q - r.1) * (f m r.1 - g m r.1) := by
    rw [alternatingMorseSum_def, alternatingMorseSum_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_attach (Finset.range (q + 1))]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff, show S * (m : ℝ) ^ (d - 1) = ∑ r ∈ (Finset.range (q + 1)).attach,
      max (C r.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2))) 0 * (m : ℝ) ^ (d - 1) by
    dsimp only [S]; rw [Finset.sum_mul]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact (hm r).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nonneg)

/-- **Asymptotic Morse-sum Serre duality without limit existence.** Let $1 \le d$ and $q < d$.
Assume the normalized Euler characteristic of $h$ tends to $I \in \mathbb{R}$, that
$h^{\mathrm{dual}}$ satisfies asymptotic Serre duality
$|h^{\mathrm{dual}}(m, r) - h(m, d - r)| \le C_r m^{d-1}$ for every $r \le d - 1 - q$, and that
the normalized dual Morse sum of $h^{\mathrm{dual}}$ is eventually bounded above and cobounded
above. Then $\limsup_{m \to \infty} d!\, M_q(h_m) / m^d =
(-1)^q I + \limsup_{m \to \infty} d!\, M_{d-1-q}(h^{\mathrm{dual}}_m) / m^d$. -/
theorem limsup_alternatingMorseSum_eq_add_dual_of_serreDuality {d q : ℕ} (hd : 1 ≤ d) (hq : q < d)
    {h hDual : ℕ → ℕ → ℝ} {I : ℝ}
    (hchi : Filter.Tendsto
      (fun m ↦ normalizedCohomologyRatio d (fun n ↦ totalEulerChar d (h n)) m)
      Filter.atTop (𝓝 I))
    (hserre : ∀ r ≤ d - 1 - q, ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |hDual m r - h m (d - r)| ≤ C * (m : ℝ) ^ (d - 1))
    (hdual_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun m ↦ normalizedCohomologyRatio d
        (fun n ↦ alternatingMorseSum (d - 1 - q) (hDual n)) m))
    (hdual_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun m ↦ normalizedCohomologyRatio d
        (fun n ↦ alternatingMorseSum (d - 1 - q) (hDual n)) m)) :
    Filter.limsup
        (fun m ↦ normalizedCohomologyRatio d (fun n ↦ alternatingMorseSum q (h n)) m)
        Filter.atTop =
      (-1 : ℝ) ^ q * I +
        Filter.limsup
          (fun m ↦ normalizedCohomologyRatio d
            (fun n ↦ alternatingMorseSum (d - 1 - q) (hDual n)) m)
          Filter.atTop := by
  have hO_dual : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |alternatingMorseSum (d - 1 - q) (fun r ↦ h m (d - r)) -
        alternatingMorseSum (d - 1 - q) (hDual m)| ≤ C * (m : ℝ) ^ (d - 1) := by
    refine abs_alternatingMorseSum_sub_le fun r hr ↦ ?_
    obtain ⟨C, hC⟩ := hserre r hr
    exact ⟨C, hC.mono fun _ hm ↦ by rwa [abs_sub_comm]⟩
  have hdiff_zero := tendsto_normalizedCohomologyRatio_sub_zero hd hO_dual
  have hcongr_dual :
      (fun m ↦ normalizedCohomologyRatio d
          (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r))) m) =
        fun m ↦ normalizedCohomologyRatio d
            (fun n ↦ alternatingMorseSum (d - 1 - q) (hDual n)) m +
          normalizedCohomologyRatio d
            (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r)) -
              alternatingMorseSum (d - 1 - q) (hDual n)) m := by
    funext m; rw [normalizedCohomologyRatio_sub]; ring
  have hh_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun m ↦ normalizedCohomologyRatio d
        (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r))) m) := by
    rw [hcongr_dual]
    exact Filter.isBoundedUnder_le_add hdual_bdd hdiff_zero.isBoundedUnder_le
  have hh_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun m ↦ normalizedCohomologyRatio d
        (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r))) m) := by
    rw [hcongr_dual]
    have hcomm :
        (fun m ↦ normalizedCohomologyRatio d
            (fun n ↦ alternatingMorseSum (d - 1 - q) (hDual n)) m +
          normalizedCohomologyRatio d
            (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r)) -
              alternatingMorseSum (d - 1 - q) (hDual n)) m) =
          (fun m ↦ normalizedCohomologyRatio d
            (fun n ↦ alternatingMorseSum (d - 1 - q) (fun r ↦ h n (d - r)) -
              alternatingMorseSum (d - 1 - q) (hDual n)) m) +
          (fun m ↦ normalizedCohomologyRatio d
            (fun n ↦ alternatingMorseSum (d - 1 - q) (hDual n)) m) := by
      funext m; exact add_comm _ _
    rw [hcomm]
    exact Filter.isCoboundedUnder_le_add hdiff_zero.isBoundedUnder_ge hdual_cobdd
  rw [limsup_alternatingMorseSum_eq_add_dual hq hchi hh_bdd hh_cobdd,
    limsup_normalizedCohomologyRatio_eq_of_isBigO hd hO_dual hdual_bdd hdual_cobdd]

end SequenceAsymptotics

/-! ### Part 2: Asymptotic Holomorphic Morse Sums on `LineBundleClass X` -/

noncomputable section PicardMorseSum

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The signed truncated Euler characteristic (holomorphic Morse sum)
$(-1)^q \chi_{\le q}(X, a) = \sum_{j=0}^q (-1)^{q - j} h^j_k(X, a) \in \mathbb{Z}$
of a Picard class $a \in \mathrm{Pic}(X)$ over a field $k$. -/
def morseTruncatedSum (q : ℕ) (a : LineBundleClass X) : ℤ :=
  (-1 : ℤ) ^ q * a.eulerCharThrough k q

theorem morseTruncatedSum_def (q : ℕ) (a : LineBundleClass X) :
    a.morseTruncatedSum k q = (-1 : ℤ) ^ q * a.eulerCharThrough k q := by rfl

/-- Explicit alternating-sum expansion of `morseTruncatedSum`:
$a.\mathrm{morseTruncatedSum}\; k\; q = \sum_{j=0}^q (-1)^{q - j} h^j_k(X, a)$. -/
theorem morseTruncatedSum_eq_sum (q : ℕ) (a : LineBundleClass X) :
    a.morseTruncatedSum k q =
      ∑ j ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - j) * (cohomologyFinrank k j a : ℤ) := by
  rw [morseTruncatedSum_def, eulerCharThrough_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← mul_assoc, neg_one_pow_mul_eq_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

@[simp, grind =]
theorem morseTruncatedSum_zero (a : LineBundleClass X) :
    a.morseTruncatedSum k 0 = cohomologyFinrank k 0 a := by
  simp [morseTruncatedSum_def, eulerCharThrough_def]

/-- One-step recursion for `morseTruncatedSum`:
$M_{q+1}(X, a) = h^{q+1}_k(X, a) - M_q(X, a)$. -/
theorem morseTruncatedSum_succ (q : ℕ) (a : LineBundleClass X) :
    a.morseTruncatedSum k (q + 1) =
      (cohomologyFinrank k (q + 1) a : ℤ) - a.morseTruncatedSum k q := by
  rw [morseTruncatedSum_eq_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
    morseTruncatedSum_eq_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show q + 1 - j = (q - j) + 1 by omega, pow_succ]; ring

/-- Casting `a.morseTruncatedSum k q` to $\mathbb{R}$ recovers `alternatingMorseSum` on
$j \mapsto h^j_k(X, a)$. -/
theorem cast_morseTruncatedSum_eq_alternatingMorseSum (q : ℕ) (a : LineBundleClass X) :
    (a.morseTruncatedSum k q : ℝ) =
      alternatingMorseSum q (fun j ↦ (cohomologyFinrank k j a : ℝ)) := by
  rw [morseTruncatedSum_eq_sum, alternatingMorseSum_def, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl

/-- Casting `a.eulerCharThrough k d` to $\mathbb{R}$ recovers `totalEulerChar` on
$j \mapsto h^j_k(X, a)$. -/
theorem cast_eulerCharThrough_eq_totalEulerChar (d : ℕ) (a : LineBundleClass X) :
    (a.eulerCharThrough k d : ℝ) =
      totalEulerChar d (fun j ↦ (cohomologyFinrank k j a : ℝ)) := by
  rw [eulerCharThrough_def, totalEulerChar_def, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl

/-- The degree-$d$ asymptotic holomorphic Morse sum of $a \in \mathrm{Pic}(X)$ through degree $q$:
$\widehat{m}^q_{k,d}(X, a) = \limsup_{m \to \infty} d!\, M_q(X, a^m) / m^d \in \mathbb{R}$. -/
def asymptoticMorseSum (d q : ℕ) (a : LineBundleClass X) : ℝ :=
  Filter.limsup
    (fun m : ℕ ↦ ((a ^ m).morseTruncatedSum k q : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
    Filter.atTop

theorem asymptoticMorseSum_def (d q : ℕ) (a : LineBundleClass X) :
    a.asymptoticMorseSum k d q =
      Filter.limsup
        (fun m : ℕ ↦ ((a ^ m).morseTruncatedSum k q : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
        Filter.atTop := by rfl

/-- Expressing `asymptoticMorseSum` in terms of `normalizedCohomologyRatio` and
`alternatingMorseSum`. -/
theorem asymptoticMorseSum_eq_limsup_normalizedCohomologyRatio (d q : ℕ) (a : LineBundleClass X) :
    a.asymptoticMorseSum k d q =
      Filter.limsup
        (fun m ↦ normalizedCohomologyRatio d
          (fun n ↦ alternatingMorseSum q (fun j ↦ (cohomologyFinrank k j (a ^ n) : ℝ))) m)
        Filter.atTop := by
  rw [asymptoticMorseSum_def]
  refine Filter.limsup_congr (Eventually.of_forall fun m ↦ ?_)
  rw [normalizedCohomologyRatio_def, ← cast_morseTruncatedSum_eq_alternatingMorseSum, mul_comm]

private lemma limsup_real_eq_toReal_limsup_ofReal {u : ℕ → ℝ}
    (h0 : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ u m)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u) :
    Filter.limsup u Filter.atTop =
      (Filter.limsup (fun m ↦ ENNReal.ofReal (u m)) Filter.atTop).toReal := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    (Filter.isBoundedUnder_of_eventually_ge h0).isCoboundedUnder_le
  have hL_nonneg : 0 ≤ Filter.limsup u Filter.atTop :=
    Filter.le_limsup_of_frequently_le h0.frequently hbdd
  have ⟨B, hB⟩ := hbdd
  have hB' : ∀ᶠ m : ℕ in Filter.atTop, u m ≤ B := Filter.eventually_map.mp hB
  let L_inf := Filter.limsup (fun m ↦ ENNReal.ofReal (u m)) Filter.atTop
  have htop : L_inf ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B))
    (Filter.limsup_le_of_le (by isBoundedDefault) (hB'.mono fun _ hm ↦ ENNReal.ofReal_le_ofReal hm))
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpos : 0 < L_inf.toReal + ε := by linarith [ENNReal.toReal_nonneg (a := L_inf)]
    have hlt : L_inf < ENNReal.ofReal (L_inf.toReal + ε) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
    exact Filter.limsup_le_of_le hcobdd
      ((Filter.eventually_lt_of_limsup_lt hlt).mono fun _ hm ↦
        ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hm).le)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : Filter.limsup u Filter.atTop < Filter.limsup u Filter.atTop + ε := by linarith
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        ENNReal.ofReal (u m) ≤ ENNReal.ofReal (Filter.limsup u Filter.atTop + ε) :=
      (Filter.eventually_lt_of_limsup_lt hlt hbdd).mono fun _ hm ↦ ENNReal.ofReal_le_ofReal hm.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (Filter.limsup_le_of_le (by isBoundedDefault) hev)).trans_eq
      (ENNReal.toReal_ofReal (by linarith))

private lemma ennreal_cohomologyRatio_eq_ofReal (d q : ℕ) (a : LineBundleClass X) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k q (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) =
        ENNReal.ofReal (normalizedCohomologyRatio d
          (fun n ↦ (cohomologyFinrank k q (a ^ n) : ℝ)) m) := by
  refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  rw [normalizedCohomologyRatio_def, ENNReal.ofReal_div_of_pos hm_pos,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast, mul_comm]

variable {k} in
private lemma isBoundedUnder_normalizedCohomologyRatio_of_ne_top
    {d q : ℕ} {a : LineBundleClass X} (ha : a.ennrealAsymptoticCohomology k d q ≠ ⊤) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (normalizedCohomologyRatio d (fun m ↦ (cohomologyFinrank k q (a ^ m) : ℝ))) := by
  obtain ⟨C, hC⟩ := (ennrealAsymptoticCohomology_ne_top_iff k d q a).mp ha
  refine ⟨(d.factorial : ℝ) * (C : ℝ), Filter.eventually_map.mpr ?_⟩
  refine (hC.and (eventually_ge_atTop 1)).mono fun m ⟨hm, hm1⟩ ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  dsimp only
  rw [normalizedCohomologyRatio_def, div_le_iff₀ hm_pos]
  calc
    (d.factorial : ℝ) * (cohomologyFinrank k q (a ^ m) : ℝ)
      ≤ (d.factorial : ℝ) * ((C : ℝ) * (m : ℝ) ^ d) := by gcongr
    _ = (d.factorial : ℝ) * (C : ℝ) * (m : ℝ) ^ d := by ring

variable {k} in
private lemma isCoboundedUnder_normalizedCohomologyRatio_nonneg
    (d q : ℕ) (a : LineBundleClass X) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (normalizedCohomologyRatio d (fun m ↦ (cohomologyFinrank k q (a ^ m) : ℝ))) :=
  (Filter.isBoundedUnder_of_eventually_ge (f := Filter.atTop)
    (u := normalizedCohomologyRatio d (fun m ↦ (cohomologyFinrank k q (a ^ m) : ℝ)))
    (Eventually.of_forall fun _ ↦
      normalizedCohomologyRatio_nonneg d (Nat.cast_nonneg _))).isCoboundedUnder_le

variable {k} in
private lemma isBoundedUnder_morseTruncatedSum_of_ne_top
    {d q : ℕ} {a : LineBundleClass X}
    (ha : ∀ j ≤ q, a.ennrealAsymptoticCohomology k d j ≠ ⊤) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m ↦ normalizedCohomologyRatio d
          (fun n ↦ alternatingMorseSum q (fun j ↦ (cohomologyFinrank k j (a ^ n) : ℝ))) m) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m ↦ normalizedCohomologyRatio d
          (fun n ↦ alternatingMorseSum q (fun j ↦ (cohomologyFinrank k j (a ^ n) : ℝ))) m) := by
  refine isBoundedUnder_normalizedCohomologyRatio_alternatingMorseSum fun j hj ↦ ?_
  obtain ⟨C, hC⟩ := (ennrealAsymptoticCohomology_ne_top_iff k d j a).mp (ha j hj)
  exact ⟨(C : ℝ), hC.mono fun _ hm ↦ by rwa [abs_of_nonneg (Nat.cast_nonneg _)]⟩

variable {k} in
/-- When $\widehat{h}^{q,\infty}_{k,d}(X, a) < \infty$, the real asymptotic cohomology invariant
equals the real upper limit of `normalizedCohomologyRatio`. -/
theorem asymptoticCohomology_eq_limsup {d q : ℕ} {a : LineBundleClass X}
    (ha : a.ennrealAsymptoticCohomology k d q ≠ ⊤) :
    a.asymptoticCohomology k d q =
      Filter.limsup (normalizedCohomologyRatio d (fun m ↦ (cohomologyFinrank k q (a ^ m) : ℝ)))
        Filter.atTop := by
  have h0 : ∀ᶠ m : ℕ in Filter.atTop,
      0 ≤ normalizedCohomologyRatio d (fun n ↦ (cohomologyFinrank k q (a ^ n) : ℝ)) m :=
    Eventually.of_forall fun _ ↦ normalizedCohomologyRatio_nonneg d (Nat.cast_nonneg _)
  rw [asymptoticCohomology_def, ennrealAsymptoticCohomology_def,
    Filter.limsup_congr (ennreal_cohomologyRatio_eq_ofReal k d q a),
    ← limsup_real_eq_toReal_limsup_ofReal h0
      (isBoundedUnder_normalizedCohomologyRatio_of_ne_top ha)]

variable {k} in
/-- When the normalized $q$-th cohomology ratio converges to $L \in \mathbb{R}$, one has
$0 \le L$, $\widehat{h}^{q,\infty}_{k,d}(X, a) = \mathrm{ofReal}(L)$, and
$\widehat{h}^q_{k,d}(X, a) = L$. -/
theorem asymptoticCohomology_eq_of_tendsto {d q : ℕ} {a : LineBundleClass X} {L : ℝ}
    (hL : Filter.Tendsto
      (normalizedCohomologyRatio d (fun m ↦ (cohomologyFinrank k q (a ^ m) : ℝ)))
      Filter.atTop (𝓝 L)) :
    0 ≤ L ∧ a.ennrealAsymptoticCohomology k d q = ENNReal.ofReal L ∧
      a.asymptoticCohomology k d q = L := by
  have hL0 : 0 ≤ L :=
    ge_of_tendsto' hL fun _ ↦ normalizedCohomologyRatio_nonneg d (Nat.cast_nonneg _)
  have hof : Filter.Tendsto
      (fun m ↦ ENNReal.ofReal
        (normalizedCohomologyRatio d (fun n ↦ (cohomologyFinrank k q (a ^ n) : ℝ)) m))
      Filter.atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.tendsto L).comp hL
  have henn : a.ennrealAsymptoticCohomology k d q = ENNReal.ofReal L := by
    rw [ennrealAsymptoticCohomology_def,
      Filter.limsup_congr (ennreal_cohomologyRatio_eq_ofReal k d q a), hof.limsup_eq]
  exact ⟨hL0, henn, by rw [asymptoticCohomology_def, henn, ENNReal.toReal_ofReal hL0]⟩

variable {k} in
/-- At $q = 0$, under finite extended volume $\mathrm{vol}^{\infty}_{k,d}(X, a) < \infty$, the
asymptotic holomorphic Morse sum agrees with the real volume $\mathrm{vol}_{k,d}(X, a)$. -/
theorem asymptoticMorseSum_zero {d : ℕ} {a : LineBundleClass X}
    (ha : ennrealVolume k d a ≠ ⊤) :
    a.asymptoticMorseSum k d 0 = volume k d a := by
  have ha0 : a.ennrealAsymptoticCohomology k d 0 ≠ ⊤ := by rwa [ennrealAsymptoticCohomology_zero]
  rw [← asymptoticCohomology_zero, asymptoticCohomology_eq_limsup ha0,
    asymptoticMorseSum_eq_limsup_normalizedCohomologyRatio]
  exact Filter.limsup_congr (Eventually.of_forall fun _ ↦ by simp [alternatingMorseSum_zero])

variable {k} in
/-- **Evaluation of `asymptoticMorseSum` under degreewise limits.** If for every $0 \le j \le q$
the normalized $j$-th cohomology ratio converges to $L_j \in \mathbb{R}$, then the normalized
Morse sum converges to $\sum_{j=0}^q (-1)^{q-j} L_j$, so
$\widehat{m}^q_{k,d}(X, a) = \sum_{j=0}^q (-1)^{q-j} L_j$, and $\widehat{h}^j_{k,d}(X, a) = L_j$
for every $j \le q$. -/
theorem asymptoticMorseSum_eq_sum_of_tendsto {d q : ℕ} {a : LineBundleClass X} {L : ℕ → ℝ}
    (hL : ∀ j ≤ q, Filter.Tendsto
      (normalizedCohomologyRatio d (fun m ↦ (cohomologyFinrank k j (a ^ m) : ℝ)))
      Filter.atTop (𝓝 (L j))) :
    Filter.Tendsto
        (fun m : ℕ ↦ ((a ^ m).morseTruncatedSum k q : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
        Filter.atTop (𝓝 (∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) * L j)) ∧
      a.asymptoticMorseSum k d q = ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) * L j ∧
      ∀ j ≤ q, a.asymptoticCohomology k d j = L j := by
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ ((a ^ m).morseTruncatedSum k q : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 (∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) * L j)) := by
    have hsum := tendsto_finsetSum (Finset.range (q + 1))
      (a := fun j ↦ (-1 : ℝ) ^ (q - j) * L j) fun j hj ↦
        (hL j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul ((-1 : ℝ) ^ (q - j))
    refine hsum.congr fun m ↦ ?_
    symm
    rw [cast_morseTruncatedSum_eq_alternatingMorseSum, alternatingMorseSum_def]
    simp only [normalizedCohomologyRatio_def, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨htend, by rw [asymptoticMorseSum_def, htend.limsup_eq],
    fun j hj ↦ (asymptoticCohomology_eq_of_tendsto (hL j hj)).2.2⟩

variable {k} in
/-- **Rescaling upper bound for asymptotic holomorphic Morse sums.** For $p \ge 1$, if $a$ has
bounded degree-$d$ $j$-th cohomology growth over $k$ for all $j \le q$, then
$\widehat{m}^q_{k,d}(X, a^p) \le p^d\, \widehat{m}^q_{k,d}(X, a)$. -/
theorem asymptoticMorseSum_pow_le {d q : ℕ} {a : LineBundleClass X}
    (ha : ∀ j ≤ q, a.HasBoundedCohomologyGrowth k d j) {p : ℕ} (hp : 0 < p) :
    (a ^ p).asymptoticMorseSum k d q ≤ (p : ℝ) ^ d * a.asymptoticMorseSum k d q := by
  let u : ℕ → ℝ := fun n ↦
    ((a ^ n).morseTruncatedSum k q : ℝ) * (d.factorial : ℝ) / ((n : ℝ) ^ d)
  have hu_eq : u = fun m ↦ normalizedCohomologyRatio d
      (fun n ↦ alternatingMorseSum q (fun j ↦ (cohomologyFinrank k j (a ^ n) : ℝ))) m := by
    funext m
    rw [normalizedCohomologyRatio_def, ← cast_morseTruncatedSum_eq_alternatingMorseSum, mul_comm]
  obtain ⟨hu_bdd, hu_bdd_ge⟩ := isBoundedUnder_morseTruncatedSum_of_ne_top
    (fun j hj ↦ (ha j hj).ennrealAsymptoticCohomology_ne_top)
  rw [← hu_eq] at hu_bdd hu_bdd_ge
  have htend : Filter.Tendsto (fun m : ℕ ↦ p * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left p h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hp⟩
  have hsub_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun m ↦ u (p * m)) := by
    obtain ⟨M, hM⟩ := hu_bdd
    exact ⟨M, Filter.eventually_map.mpr (htend.eventually (Filter.eventually_map.mp hM))⟩
  have hsub_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun m ↦ u (p * m)) := by
    obtain ⟨M, hM⟩ := hu_bdd_ge
    have hge : ∀ᶠ m : ℕ in Filter.atTop, M ≤ u (p * m) :=
      htend.eventually (Filter.eventually_map.mp hM)
    exact (Filter.isBoundedUnder_of_eventually_ge (f := Filter.atTop) (u := fun m ↦ u (p * m))
      (a := M) hge).isCoboundedUnder_le
  have hterm : ∀ᶠ m : ℕ in Filter.atTop,
      (((a ^ p) ^ m).morseTruncatedSum k q : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) =
        (p : ℝ) ^ d * u (p * m) := by
    refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
    have hp_ne : (p : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne')
    have hm_ne : (m : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    dsimp only [u]; rw [← pow_mul, Nat.cast_mul, mul_pow]; field_simp
  rw [asymptoticMorseSum_def, asymptoticMorseSum_def, Filter.limsup_congr hterm,
    limsup_const_mul_nonneg (by positivity) hsub_bdd hsub_cobdd]
  have hcomp_le : Filter.limsup (fun m ↦ u (p * m)) Filter.atTop ≤ Filter.limsup u Filter.atTop :=
    htend.limsup_comp_le_limsup (hvf := hsub_cobdd) (hg := hu_bdd)
  exact mul_le_mul_of_nonneg_left hcomp_le (by positivity)

variable {k} in
/-- **Exact rescaling homogeneity under limit existence.** If the normalized Morse sum of $a$
converges to $L \in \mathbb{R}$, then for every $p \ge 1$ the normalized Morse sum of $a^p$
converges to $p^d L$ and $\widehat{m}^q_{k,d}(X, a^p) = p^d\, \widehat{m}^q_{k,d}(X, a)$. -/
theorem asymptoticMorseSum_pow_eq_of_tendsto {d q : ℕ} {a : LineBundleClass X} {L : ℝ}
    (hL : Filter.Tendsto
      (fun m : ℕ ↦ ((a ^ m).morseTruncatedSum k q : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 L))
    {p : ℕ} (hp : 0 < p) :
    (a ^ p).asymptoticMorseSum k d q = (p : ℝ) ^ d * a.asymptoticMorseSum k d q := by
  have htend : Filter.Tendsto (fun m : ℕ ↦ p * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left p h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hp⟩
  have hsub : Filter.Tendsto
      (fun m : ℕ ↦ (((a ^ p) ^ m).morseTruncatedSum k q : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 ((p : ℝ) ^ d * L)) := by
    refine ((hL.comp htend).const_mul ((p : ℝ) ^ d)).congr' ?_
    refine (eventually_ge_atTop 1).mono fun m hm1 ↦ ?_
    have hp_ne : (p : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne')
    have hm_ne : (m : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    dsimp only [Function.comp_apply]; rw [← pow_mul, Nat.cast_mul, mul_pow]; field_simp
  rw [asymptoticMorseSum_def, asymptoticMorseSum_def, hsub.limsup_eq, hL.limsup_eq]

end PicardMorseSum

noncomputable section CrossSchemeInvarianceAndSerreDuality

variable {k : Type u} [Field k]

private lemma ennrealAsymptoticCohomology_eq_of_sub_le
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    {d q₁ q₂ : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X} {b : LineBundleClass Y}
    (hO : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |(cohomologyFinrank k q₂ (b ^ m) : ℝ) - (cohomologyFinrank k q₁ (a ^ m) : ℝ)| ≤
        C * (m : ℝ) ^ (d - 1)) :
    b.ennrealAsymptoticCohomology k d q₂ = a.ennrealAsymptoticCohomology k d q₁ := by
  have hne_top_imp : ∀ {X₁ Y₁ : Scheme.{u}} [Scheme.Over X₁ (Spec (.of k))]
      [Scheme.Over Y₁ (Spec (.of k))] {r₁ r₂ : ℕ}
      {a₁ : LineBundleClass X₁} {b₁ : LineBundleClass Y₁},
      (∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
        |(cohomologyFinrank k r₂ (b₁ ^ m) : ℝ) - (cohomologyFinrank k r₁ (a₁ ^ m) : ℝ)| ≤
          C * (m : ℝ) ^ (d - 1)) →
      a₁.ennrealAsymptoticCohomology k d r₁ ≠ ⊤ → b₁.ennrealAsymptoticCohomology k d r₂ ≠ ⊤ := by
    intro X₁ Y₁ _ _ r₁ r₂ a₁ b₁ ⟨C, hC⟩ ha₁
    obtain ⟨C₁, hC₁⟩ := (ennrealAsymptoticCohomology_ne_top_iff k d r₁ a₁).mp ha₁
    rw [ennrealAsymptoticCohomology_ne_top_iff]
    refine ⟨C₁ + Real.toNNReal C,
      ((hC.and hC₁).and (eventually_ge_atTop 1)).mono fun m ⟨⟨hdiff, ha_le⟩, hm1⟩ ↦ ?_⟩
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hpow_le : (m : ℝ) ^ (d - 1) ≤ (m : ℝ) ^ d := pow_le_pow_right₀ hm_ge (Nat.sub_le d 1)
    have h1 : (cohomologyFinrank k r₂ (b₁ ^ m) : ℝ) - (cohomologyFinrank k r₁ (a₁ ^ m) : ℝ) ≤
        max C 0 * (m : ℝ) ^ d :=
      ((le_abs_self _).trans hdiff).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0)))
    have hcoe : ((C₁ + Real.toNNReal C : ℝ≥0) : ℝ) = (C₁ : ℝ) + max C 0 := by
      rw [NNReal.coe_add, Real.coe_toNNReal']
    rw [hcoe]; linarith
  by_cases ha : a.ennrealAsymptoticCohomology k d q₁ = ⊤
  · by_contra hne
    obtain ⟨C, hC⟩ := hO
    exact hne_top_imp ⟨C, hC.mono fun _ hm ↦ by rwa [abs_sub_comm]⟩ (by rwa [ha] at hne) ha
  · have hb : b.ennrealAsymptoticCohomology k d q₂ ≠ ⊤ := hne_top_imp hO ha
    have hreal : b.asymptoticCohomology k d q₂ = a.asymptoticCohomology k d q₁ := by
      rw [asymptoticCohomology_eq_limsup hb, asymptoticCohomology_eq_limsup ha]
      exact limsup_normalizedCohomologyRatio_eq_of_isBigO hd hO
        (isBoundedUnder_normalizedCohomologyRatio_of_ne_top ha)
        (isCoboundedUnder_normalizedCohomologyRatio_nonneg d q₁ a)
    rw [← ofReal_asymptoticCohomology_eq hb, ← ofReal_asymptoticCohomology_eq ha, hreal]

/-- **Cross-scheme $O(m^{d-1})$ invariance of extended asymptotic cohomology.** Let $X$ and $Y$
be $k$-schemes, $d \ge 1$, $a \in \mathrm{Pic}(X)$, and $b \in \mathrm{Pic}(Y)$. If
$|h^q_k(Y, b^m) - h^q_k(X, a^m)| \le C m^{d-1}$ for eventually all $m \in \mathbb{N}$, then
$\widehat{h}^{q,\infty}_{k,d}(Y, b) = \widehat{h}^{q,\infty}_{k,d}(X, a)$. -/
theorem ennrealAsymptoticCohomology_eq_of_cohomologyFinrank_sub_le
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    {d q : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X} {b : LineBundleClass Y}
    (hO : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |(cohomologyFinrank k q (b ^ m) : ℝ) - (cohomologyFinrank k q (a ^ m) : ℝ)| ≤
        C * (m : ℝ) ^ (d - 1)) :
    b.ennrealAsymptoticCohomology k d q = a.ennrealAsymptoticCohomology k d q :=
  ennrealAsymptoticCohomology_eq_of_sub_le hd hO

/-- **Cross-scheme $O(m^{d-1})$ invariance of real asymptotic cohomology** (capturing Leray
pullback invariance along a morphism $f : Y \longrightarrow X$ when $b = f^* a$). -/
theorem asymptoticCohomology_eq_of_cohomologyFinrank_sub_le
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    {d q : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X} {b : LineBundleClass Y}
    (hO : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |(cohomologyFinrank k q (b ^ m) : ℝ) - (cohomologyFinrank k q (a ^ m) : ℝ)| ≤
        C * (m : ℝ) ^ (d - 1)) :
    b.asymptoticCohomology k d q = a.asymptoticCohomology k d q := by
  rw [asymptoticCohomology_def, asymptoticCohomology_def,
    ennrealAsymptoticCohomology_eq_of_cohomologyFinrank_sub_le hd hO]

/-- **Cross-scheme $O(m^{d-1})$ invariance of asymptotic holomorphic Morse sums.** Let $X$ and
$Y$ be $k$-schemes, $d \ge 1$, $a \in \mathrm{Pic}(X)$, and $b \in \mathrm{Pic}(Y)$. If $a$ has
bounded degree-$d$ $j$-th cohomology growth over $k$ and
$|h^j_k(Y, b^m) - h^j_k(X, a^m)| \le C_j m^{d-1}$ eventually for every $j \le q$, then
$\widehat{m}^q_{k,d}(Y, b) = \widehat{m}^q_{k,d}(X, a)$. -/
theorem asymptoticMorseSum_eq_of_cohomologyFinrank_sub_le
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    {d q : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X} {b : LineBundleClass Y}
    (ha : ∀ j ≤ q, a.HasBoundedCohomologyGrowth k d j)
    (hO : ∀ j ≤ q, ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |(cohomologyFinrank k j (b ^ m) : ℝ) - (cohomologyFinrank k j (a ^ m) : ℝ)| ≤
        C * (m : ℝ) ^ (d - 1)) :
    b.asymptoticMorseSum k d q = a.asymptoticMorseSum k d q := by
  rw [asymptoticMorseSum_eq_limsup_normalizedCohomologyRatio,
    asymptoticMorseSum_eq_limsup_normalizedCohomologyRatio]
  obtain ⟨ha_bdd, ha_bdd_ge⟩ := isBoundedUnder_morseTruncatedSum_of_ne_top
    (fun j hj ↦ (ha j hj).ennrealAsymptoticCohomology_ne_top)
  exact limsup_normalizedCohomologyRatio_eq_of_isBigO hd (abs_alternatingMorseSum_sub_le hO)
    ha_bdd ha_bdd_ge.isCoboundedUnder_le

/-- **Single-degree asymptotic Serre duality on `LineBundleClass X`.** If $d \ge 1$ and
$|h^{d-q}_k(X, (a^{-1})^m) - h^q_k(X, a^m)| \le C m^{d-1}$ eventually, then
$\widehat{h}^{d-q}_{k,d}(X, a^{-1}) = \widehat{h}^q_{k,d}(X, a)$. -/
theorem asymptoticCohomology_inv_eq_of_serreDuality
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {d q : ℕ} (hd : 1 ≤ d) {a : LineBundleClass X}
    (hserre : ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |(cohomologyFinrank k (d - q) ((a⁻¹) ^ m) : ℝ) - (cohomologyFinrank k q (a ^ m) : ℝ)| ≤
        C * (m : ℝ) ^ (d - 1)) :
    a⁻¹.asymptoticCohomology k d (d - q) = a.asymptoticCohomology k d q := by
  rw [asymptoticCohomology_def, asymptoticCohomology_def,
    ennrealAsymptoticCohomology_eq_of_sub_le hd hserre]

/-- **Asymptotic Morse-sum Serre duality on `LineBundleClass X` without limit existence.** Let
$1 \le d$ and $q < d$. Assume $d!\, \chi_{\le d}(X, a^m) / m^d \to I \in \mathbb{R}$, that
$a^{-1}$ has bounded degree-$d$ $r$-th cohomology growth over $k$ for all $r \le d - 1 - q$, and
that asymptotic Serre duality $|h^r_k(X, (a^{-1})^m) - h^{d-r}_k(X, a^m)| \le C_r m^{d-1}$ holds
eventually for every $r \le d - 1 - q$. Then
$\widehat{m}^q_{k,d}(X, a) = (-1)^q I + \widehat{m}^{d-1-q}_{k,d}(X, a^{-1})$. -/
theorem asymptoticMorseSum_eq_add_inv_of_serreDuality
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {d q : ℕ} (hd : 1 ≤ d) (hq : q < d)
    {a : LineBundleClass X} {I : ℝ}
    (hchi : Filter.Tendsto
      (fun m : ℕ ↦ (d.factorial : ℝ) * ((a ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 I))
    (hgrowth : ∀ r ≤ d - 1 - q, a⁻¹.HasBoundedCohomologyGrowth k d r)
    (hserre : ∀ r ≤ d - 1 - q, ∃ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |(cohomologyFinrank k r ((a⁻¹) ^ m) : ℝ) - (cohomologyFinrank k (d - r) (a ^ m) : ℝ)| ≤
        C * (m : ℝ) ^ (d - 1)) :
    a.asymptoticMorseSum k d q = (-1 : ℝ) ^ q * I + a⁻¹.asymptoticMorseSum k d (d - 1 - q) := by
  rw [asymptoticMorseSum_eq_limsup_normalizedCohomologyRatio,
    asymptoticMorseSum_eq_limsup_normalizedCohomologyRatio]
  have hchi' : Filter.Tendsto
      (fun m ↦ normalizedCohomologyRatio d
        (fun n ↦ totalEulerChar d (fun j ↦ (cohomologyFinrank k j (a ^ n) : ℝ))) m)
      Filter.atTop (𝓝 I) :=
    hchi.congr fun m ↦ by
      rw [normalizedCohomologyRatio_def, cast_eulerCharThrough_eq_totalEulerChar]
  obtain ⟨hdual_bdd, hdual_bdd_ge⟩ := isBoundedUnder_morseTruncatedSum_of_ne_top
    (fun r hr ↦ (hgrowth r hr).ennrealAsymptoticCohomology_ne_top)
  exact limsup_alternatingMorseSum_eq_add_dual_of_serreDuality hd hq hchi' hserre
    hdual_bdd hdual_bdd_ge.isCoboundedUnder_le

end CrossSchemeInvarianceAndSerreDuality

/-! ### Part 3: Complete Table and `[Nontrivial]` Witnesses on Projective Space $\mathbb{P}^d_k$ -/

noncomputable section ProjectiveSpaceMorse

open TauCeti.SymmetricAlgebra

private lemma natCard_negativeExponents_eq {κ : Type*} [Fintype κ] {r : ℕ}
    (hc : Fintype.card κ ≤ r) :
    Nat.card (negativeExponents κ (-(r : ℤ))) =
      (Fintype.card κ).multichoose (r - Fintype.card κ) := by
  classical
  let s : Finset (κ →₀ ℕ) := (Finset.univ : Finset κ).finsuppAntidiag (r - Fintype.card κ)
  let e : negativeExponents κ (-(r : ℤ)) ≃ s :=
    { toFun := fun x ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (-x.1 i - 1).toNat), by
          rw [Finset.mem_finsuppAntidiag]
          refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
          obtain ⟨hsum, hneg⟩ := mem_negativeExponents.mp x.2
          have hcast : ((∑ i : κ, (Finsupp.equivFunOnFinite.symm
                (fun i ↦ (-x.1 i - 1).toNat)) i : ℕ) : ℤ) =
              ((r - Fintype.card κ : ℕ) : ℤ) := by
            rw [Nat.cast_sum, Nat.cast_sub hc]
            have h1 : ∀ i : κ, (((-x.1 i - 1).toNat : ℕ) : ℤ) = -x.1 i - 1 := fun i ↦ by
              have := hneg i; omega
            simp_rw [Finsupp.equivFunOnFinite_symm_apply_apply, h1, sub_eq_add_neg,
              Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            ring
          exact Nat.cast_injective hcast⟩
      invFun := fun y ↦
        ⟨fun i ↦ -(y.1 i : ℤ) - 1, by
          have hy := (Finset.mem_finsuppAntidiag.mp y.2).1
          rw [mem_negativeExponents]
          refine ⟨?_, fun i ↦ by omega⟩
          simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Nat.cast_sum, hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          omega⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
        have := (mem_negativeExponents.mp x.2).2 i
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; omega
      right_inv := fun y ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]

private lemma tendsto_prod_shift_div (c : ℝ) (s : ℕ → ℝ) (d : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ ∏ j ∈ Finset.range d, (c + s j / (m : ℝ)))
      Filter.atTop (𝓝 (c ^ d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hfac : Filter.Tendsto (fun m : ℕ ↦ c + s d / (m : ℝ)) Filter.atTop (𝓝 (c + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa only [Finset.prod_range_succ, pow_succ, add_zero] using ih.mul hfac

section ProjMorseTable

variable (k : Type u) [Field k] {M : Type u} [AddCommMonoid M] [Module k M] {κ : Type*} [Fintype κ]

/-- **Degreewise asymptotic cohomology limits on projective space $\mathbb{P}^d_k$.** For
$d \ge 1$, a basis of $M$ of cardinality $d + 1$, $n \in \mathbb{Z}$, and $q \in \mathbb{N}$, the
normalized cohomology ratio $d!\, h^q_k(\mathbb{P}^d_k, [\mathcal{O}(n)]^m) / m^d$ converges to
$(\max(n, 0))^d$ at $q = 0$, $(\max(-n, 0))^d$ at $q = d$, and $0$ for $q \notin \{0, d\}$. -/
theorem tendsto_normalizedCohomologyRatio_projTwistingClass
    (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d) (hκ : Fintype.card κ = d + 1)
    (n : ℤ) (q : ℕ) :
    Filter.Tendsto
      (normalizedCohomologyRatio d
        (fun m : ℕ ↦ (cohomologyFinrank k q ((projTwistingClass k M n) ^ m) : ℝ)))
      Filter.atTop
      (𝓝 (if q = 0 then (max (n : ℝ) 0) ^ d
        else if q = d then (max (-n : ℝ) 0) ^ d
        else 0)) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hq0 : q = 0
  · subst hq0; simp only [↓reduceIte]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [max_eq_right (by exact_mod_cast hn.le : (n : ℝ) ≤ 0), zero_pow (by omega)]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun m hm1 ↦ ?_)
      have hmn : (m : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by omega) hn
      have : Subsingleton (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (homogeneousSubmodule k M) ((m : ℤ) * n)) 0) :=
        subsingleton_cohomology_zero_twistingSheaf_of_neg hmn b
      rw [normalizedCohomologyRatio_def, projTwistingClass_pow, projTwistingClass_def,
        cohomologyFinrank_mk, Module.finrank_zero_of_subsingleton]; simp
    · simp only [Int.cast_zero, max_self, zero_pow (by omega : d ≠ 0)]
      have h0 : Filter.Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) / ((m : ℝ) ^ d))
          Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop)
      refine h0.congr' ((eventually_ge_atTop 1).mono fun m _ ↦ ?_)
      rw [normalizedCohomologyRatio_def, projTwistingClass_pow, mul_zero, projTwistingClass_def,
        cohomologyFinrank_mk]
      have hrk : Module.finrank k (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (homogeneousSubmodule k M) (0 : ℕ)) 0) = 1 := by
        rw [finrank_cohomology_zero_twistingSheaf 0 b, hκ, Nat.multichoose_eq, add_zero,
          Nat.add_sub_cancel, Nat.choose_zero_right]
      change (d.factorial : ℝ) / ((m : ℝ) ^ d) = (d.factorial : ℝ) *
        (Module.finrank k (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (homogeneousSubmodule k M) (0 : ℕ)) 0) : ℝ) / ((m : ℝ) ^ d)
      rw [hrk, Nat.cast_one, mul_one]
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn.le⟩
      rw [Int.cast_natCast, max_eq_left (Nat.cast_nonneg a)]
      refine (tendsto_prod_shift_div (a : ℝ) (fun j ↦ ((j + 1 : ℕ) : ℝ)) d).congr'
        ((eventually_ge_atTop 1).mono fun m hm1 ↦ ?_)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [normalizedCohomologyRatio_def, projTwistingClass_pow,
        show (m : ℤ) * (a : ℤ) = ((m * a : ℕ) : ℤ) by push_cast; rfl,
        projTwistingClass_def, cohomologyFinrank_mk]
      have hrk := finrank_cohomology_zero_twistingSheaf (m * a) b
      rw [hκ] at hrk
      change ∏ j ∈ Finset.range d, ((a : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) =
        (d.factorial : ℝ) * (Module.finrank k (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (homogeneousSubmodule k M) ((m * a : ℕ) : ℤ)) 0) : ℝ) /
          ((m : ℝ) ^ d)
      rw [hrk]
      have hnum_nat : d.factorial * (d + 1).multichoose (m * a) =
          ∏ j ∈ Finset.range d, (m * a + 1 + j) := by
        rw [Nat.multichoose_eq, show d + 1 + m * a - 1 = m * a + 1 + d - 1 by omega,
          ← Nat.choose_symm_of_eq_add (by omega : m * a + 1 + d - 1 = d + m * a),
          ← Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_prod_range]
      have hnum : (d.factorial : ℝ) * ((d + 1).multichoose (m * a) : ℝ) =
          ∏ j ∈ Finset.range d, ((m * a + 1 + j : ℕ) : ℝ) := by exact_mod_cast hnum_nat
      have hden : ((m : ℝ) ^ d) = ∏ _j ∈ Finset.range d, (m : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hnum, hden, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; field_simp; ring
  simp only [hq0, ↓reduceIte]
  by_cases hqd : q = d
  · subst hqd; simp only [↓reduceIte]
    rcases le_or_gt 0 n with hn | hn
    · rw [max_eq_right (by exact_mod_cast neg_nonpos.mpr hn : (-n : ℝ) ≤ 0), zero_pow (by omega)]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun m hm1 ↦ ?_)
      have hmn : -(Fintype.card κ : ℤ) < (m : ℤ) * n := by
        have hnonneg : (0 : ℤ) ≤ (m : ℤ) * n := mul_nonneg (by omega) hn; omega
      have : Subsingleton (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (homogeneousSubmodule k M) ((m : ℤ) * n)) q) :=
        b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hmn (Nat.pos_of_ne_zero hq0)
      rw [normalizedCohomologyRatio_def, projTwistingClass_pow, projTwistingClass_def,
        cohomologyFinrank_mk, Module.finrank_zero_of_subsingleton]; simp
    · obtain ⟨c, hc_pos, rfl⟩ : ∃ c : ℕ, 1 ≤ c ∧ n = -(c : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
      obtain ⟨d', rfl⟩ : ∃ d' : ℕ, q = d' + 1 := ⟨q - 1, by omega⟩
      rw [Int.cast_neg, neg_neg, Int.cast_natCast, max_eq_left (Nat.cast_nonneg c)]
      refine (tendsto_prod_shift_div (c : ℝ) (fun j ↦ -(((d' + 1 - j : ℕ) : ℝ))) (d' + 1)).congr'
        ((eventually_ge_atTop (d' + 2)).mono fun m hm ↦ ?_)
      have hmc : d' + 2 ≤ m * c := le_trans hm (Nat.le_mul_of_pos_right m hc_pos)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [normalizedCohomologyRatio_def, projTwistingClass_pow,
        show (m : ℤ) * -(c : ℤ) = -((m * c : ℕ) : ℤ) by push_cast; ring,
        projTwistingClass_def, cohomologyFinrank_mk]
      have hrk := b.finrank_cohomology_top_twistingSheaf (-((m * c : ℕ) : ℤ))
        (by omega : Fintype.card κ = d' + 2)
      rw [natCard_negativeExponents_eq (by omega : Fintype.card κ ≤ m * c), hκ] at hrk
      change ∏ j ∈ Finset.range (d' + 1), ((c : ℝ) + -(((d' + 1 - j : ℕ) : ℝ)) / (m : ℝ)) =
        ((d' + 1).factorial : ℝ) * (Module.finrank k (Scheme.Modules.Cohomology
          (Proj.twistingSheaf (homogeneousSubmodule k M) (-((m * c : ℕ) : ℤ))) (d' + 1)) : ℝ) /
          ((m : ℝ) ^ (d' + 1))
      rw [hrk]
      have hprod_nat : (d' + 1).factorial * (d' + 2).multichoose (m * c - (d' + 2)) =
          ∏ j ∈ Finset.range (d' + 1), (m * c - (d' + 1 - j)) := by
        rw [Nat.multichoose_eq,
          show d' + 2 + (m * c - (d' + 2)) - 1 = m * c - (d' + 2) + 1 + (d' + 1) - 1 by omega,
          ← Nat.choose_symm_of_eq_add
            (by omega : m * c - (d' + 2) + 1 + (d' + 1) - 1 = d' + 1 + (m * c - (d' + 2))),
          ← Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_prod_range]
        exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
      have hnum : ((d' + 1).factorial : ℝ) * ((d' + 2).multichoose (m * c - (d' + 2)) : ℝ) =
          ∏ j ∈ Finset.range (d' + 1), ((m : ℝ) * (c : ℝ) - ((d' + 1 - j : ℕ) : ℝ)) := by
        have hcast := congrArg (Nat.cast : ℕ → ℝ) hprod_nat
        rw [Nat.cast_mul, Nat.cast_prod] at hcast
        refine hcast.trans (Finset.prod_congr rfl fun j hj ↦ ?_)
        have := Finset.mem_range.mp hj
        rw [Nat.cast_sub (by omega : d' + 1 - j ≤ m * c), Nat.cast_mul]
      have hden : ((m : ℝ) ^ (d' + 1)) = ∏ _j ∈ Finset.range (d' + 1), (m : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hnum, hden, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by field_simp; ring
  simp only [hqd, ↓reduceIte]
  refine tendsto_const_nhds.congr fun m ↦ ?_
  rw [normalizedCohomologyRatio_def, projTwistingClass_pow, projTwistingClass_def,
    cohomologyFinrank_mk]
  rcases lt_or_gt_of_ne hqd with hlt | hgt
  · have := b.subsingleton_cohomology_twistingSheaf_of_lt_card ((m : ℤ) * n)
      (Nat.pos_of_ne_zero hq0) (by omega)
    rw [Module.finrank_zero_of_subsingleton]; simp
  · have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    have := b.subsingleton_cohomology_proj_of_card_le
      (Proj.twistingSheaf (homogeneousSubmodule k M) ((m : ℤ) * n)) q (by omega)
    rw [Module.finrank_zero_of_subsingleton]; simp

private lemma projMorseSum_value {d : ℕ} (hd : 1 ≤ d) (n : ℤ) (q : ℕ) :
    ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - j) *
      (if j = 0 then (max (n : ℝ) 0) ^ d else if j = d then (max (-n : ℝ) 0) ^ d else 0) =
      if q < d then (-1 : ℝ) ^ q * (max (n : ℝ) 0) ^ d
      else (-1 : ℝ) ^ q * (n : ℝ) ^ d := by
  let L : ℕ → ℝ := fun j ↦
    if j = 0 then (max (n : ℝ) 0) ^ d else if j = d then (max (-n : ℝ) 0) ^ d else 0
  have h0mem : (0 : ℕ) ∈ Finset.range (q + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ q)
  rw [← Finset.add_sum_erase _ _ h0mem]
  by_cases hqd : q < d
  · simp only [hqd, ↓reduceIte]
    have hrest : ∑ j ∈ (Finset.range (q + 1)).erase 0, (-1 : ℝ) ^ (q - j) * L j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hlt : j < d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_erase.mp hj).2)) hqd
      simp [L, hj0, hlt.ne]
    change (-1 : ℝ) ^ (q - 0) * L 0 +
      ∑ j ∈ (Finset.range (q + 1)).erase 0, (-1 : ℝ) ^ (q - j) * L j = _
    rw [hrest, add_zero]
    simp [L]
  · simp only [hqd, ↓reduceIte]
    have hdq : d ≤ q := Nat.le_of_not_lt hqd
    have hdmem : d ∈ (Finset.range (q + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_of_le hdq)⟩
    rw [← Finset.add_sum_erase _ _ hdmem]
    have hrest : ∑ j ∈ ((Finset.range (q + 1)).erase 0).erase d, (-1 : ℝ) ^ (q - j) * L j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [L, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
    change (-1 : ℝ) ^ (q - 0) * L 0 + ((-1 : ℝ) ^ (q - d) * L d +
      ∑ j ∈ ((Finset.range (q + 1)).erase 0).erase d, (-1 : ℝ) ^ (q - j) * L j) = _
    rw [hrest, add_zero]
    simp only [L, ↓reduceIte, show d ≠ 0 by omega, Nat.sub_zero]
    rcases le_or_gt 0 n with hn | hn
    · rw [max_eq_left (by exact_mod_cast hn : (0 : ℝ) ≤ (n : ℝ)),
        max_eq_right (by exact_mod_cast neg_nonpos.mpr hn : (-n : ℝ) ≤ 0), zero_pow (by omega),
        mul_zero, add_zero]
    · rw [max_eq_right (by exact_mod_cast hn.le : (n : ℝ) ≤ 0), zero_pow (by omega), mul_zero,
        zero_add, max_eq_left (by exact_mod_cast (neg_pos.mpr hn).le : (0 : ℝ) ≤ (-n : ℝ)),
        show (-n : ℝ) ^ d = (-1 : ℝ) ^ d * (n : ℝ) ^ d by rw [← mul_pow]; ring, ← mul_assoc,
        ← pow_add, Nat.sub_add_cancel hdq]

/-- **Asymptotic Riemann–Roch on projective space $\mathbb{P}^d_k$.** For $d \ge 1$ and any
$n \in \mathbb{Z}$, $d!\, \chi_{\le d}(\mathbb{P}^d_k, [\mathcal{O}(n)]^m) / m^d \to n^d$ as
$m \to \infty$. -/
theorem tendsto_normalizedCohomologyRatio_eulerCharThrough_projTwistingClass
    (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d) (hκ : Fintype.card κ = d + 1) (n : ℤ) :
    Filter.Tendsto
      (fun m : ℕ ↦ (d.factorial : ℝ) * (((projTwistingClass k M n) ^ m).eulerCharThrough k d : ℝ) /
        ((m : ℝ) ^ d))
      Filter.atTop (𝓝 ((n : ℝ) ^ d)) := by
  let L : ℕ → ℝ := fun j ↦
    if j = 0 then (max (n : ℝ) 0) ^ d else if j = d then (max (-n : ℝ) 0) ^ d else 0
  have hM := (asymptoticMorseSum_eq_sum_of_tendsto (q := d) (L := L) fun j _ ↦
    tendsto_normalizedCohomologyRatio_projTwistingClass k b hd hκ n j).1
  rw [projMorseSum_value hd n d] at hM
  simp only [lt_irrefl, ↓reduceIte] at hM
  have hmul := hM.const_mul ((-1 : ℝ) ^ d)
  have hsq : (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d * (n : ℝ) ^ d) = (n : ℝ) ^ d := by
    rw [← mul_assoc, ← pow_add, show d + d = 2 * d by omega, pow_mul]; norm_num
  rw [hsq] at hmul
  refine hmul.congr fun m ↦ ?_
  rw [morseTruncatedSum_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hsq1 : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
    rw [← pow_add, show d + d = 2 * d by omega, pow_mul]; norm_num
  calc
    (-1 : ℝ) ^ d * (((-1 : ℝ) ^ d * (((projTwistingClass k M n) ^ m).eulerCharThrough k d : ℝ)) *
        (d.factorial : ℝ) / ((m : ℝ) ^ d))
      = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) *
          ((d.factorial : ℝ) * (((projTwistingClass k M n) ^ m).eulerCharThrough k d : ℝ) /
            ((m : ℝ) ^ d)) := by ring
    _ = (d.factorial : ℝ) * (((projTwistingClass k M n) ^ m).eulerCharThrough k d : ℝ) /
          ((m : ℝ) ^ d) := by rw [hsq1, one_mul]

/-- **Complete asymptotic holomorphic Morse-sum table on projective space $\mathbb{P}^d_k$.** For
$d \ge 1$, a basis of $M$ of cardinality $d + 1$, $n \in \mathbb{Z}$, and $q \in \mathbb{N}$,
$\widehat{m}^q_{k,d}(\mathbb{P}^d_k, [\mathcal{O}(n)])$ equals $(-1)^q (\max(n, 0))^d$ for
$q < d$ and $(-1)^q n^d$ for $q \ge d$. -/
theorem asymptoticMorseSum_projTwistingClass
    (b : Module.Basis κ k M) {d : ℕ} (hd : 1 ≤ d) (hκ : Fintype.card κ = d + 1)
    (n : ℤ) (q : ℕ) :
    (projTwistingClass k M n).asymptoticMorseSum k d q =
      if q < d then (-1 : ℝ) ^ q * (max (n : ℝ) 0) ^ d
      else (-1 : ℝ) ^ q * (n : ℝ) ^ d := by
  let L : ℕ → ℝ := fun j ↦
    if j = 0 then (max (n : ℝ) 0) ^ d else if j = d then (max (-n : ℝ) 0) ^ d else 0
  rw [(asymptoticMorseSum_eq_sum_of_tendsto (q := q) (L := L) fun j _ ↦
    tendsto_normalizedCohomologyRatio_projTwistingClass k b hd hκ n j).2.1]
  exact projMorseSum_value hd n q

end ProjMorseTable

section ProjectiveSpaceWitnesses

/-- Positive degree-$0$ Morse-sum witness on $\mathbb{P}^1_{\mathbb{Q}}$:
$\widehat{m}^0_{\mathbb{Q},1}(\mathbb{P}^1_{\mathbb{Q}}, [\mathcal{O}(1)]) = 1$. -/
theorem asymptoticMorseSum_zero_projTwistingClass_one_projectiveLine_rat :
    (projTwistingClass ℚ (Fin 2 → ℚ) 1).asymptoticMorseSum ℚ 1 0 = 1 := by
  have h := asymptoticMorseSum_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) 1 0
  norm_num at h; exact h

/-- Negative degree-$1$ Morse-sum witness on $\mathbb{P}^1_{\mathbb{Q}}$:
$\widehat{m}^1_{\mathbb{Q},1}(\mathbb{P}^1_{\mathbb{Q}}, [\mathcal{O}(1)]) = -1$. -/
theorem asymptoticMorseSum_one_projTwistingClass_one_projectiveLine_rat :
    (projTwistingClass ℚ (Fin 2 → ℚ) 1).asymptoticMorseSum ℚ 1 1 = -1 := by
  have h := asymptoticMorseSum_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) 1 1
  norm_num at h; exact h

/-- Positive degree-$1$ Morse-sum witness on $\mathbb{P}^1_{\mathbb{Q}}$:
$\widehat{m}^1_{\mathbb{Q},1}(\mathbb{P}^1_{\mathbb{Q}}, [\mathcal{O}(-1)]) = 1$. -/
theorem asymptoticMorseSum_one_projTwistingClass_neg_one_projectiveLine_rat :
    (projTwistingClass ℚ (Fin 2 → ℚ) (-1)).asymptoticMorseSum ℚ 1 1 = 1 := by
  have h := asymptoticMorseSum_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) (-1) 1
  norm_num at h; exact h

/-- Vanishing degree-$0$ Morse-sum witness on $\mathbb{P}^1_{\mathbb{Q}}$:
$\widehat{m}^0_{\mathbb{Q},1}(\mathbb{P}^1_{\mathbb{Q}}, [\mathcal{O}(-1)]) = 0$. -/
theorem asymptoticMorseSum_zero_projTwistingClass_neg_one_projectiveLine_rat :
    (projTwistingClass ℚ (Fin 2 → ℚ) (-1)).asymptoticMorseSum ℚ 1 0 = 0 := by
  have h := asymptoticMorseSum_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) (-1) 0
  norm_num at h; exact h

/-- Negative intermediate Morse-sum witness on $\mathbb{P}^2_{\mathbb{Q}}$:
$\widehat{m}^1_{\mathbb{Q},2}(\mathbb{P}^2_{\mathbb{Q}}, [\mathcal{O}(1)]) = -1$. -/
theorem asymptoticMorseSum_one_projTwistingClass_one_projectivePlane_rat :
    (projTwistingClass ℚ (Fin 3 → ℚ) 1).asymptoticMorseSum ℚ 2 1 = -1 := by
  have h := asymptoticMorseSum_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 3)) (by omega : 1 ≤ 2)
    (by simp : Fintype.card (Fin 3) = 2 + 1) 1 1
  norm_num at h; exact h

/-- Vanishing intermediate Morse-sum witness on $\mathbb{P}^2_{\mathbb{Q}}$:
$\widehat{m}^1_{\mathbb{Q},2}(\mathbb{P}^2_{\mathbb{Q}}, [\mathcal{O}(-1)]) = 0$. -/
theorem asymptoticMorseSum_one_projTwistingClass_neg_one_projectivePlane_rat :
    (projTwistingClass ℚ (Fin 3 → ℚ) (-1)).asymptoticMorseSum ℚ 2 1 = 0 := by
  have h := asymptoticMorseSum_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 3)) (by omega : 1 ≤ 2)
    (by simp : Fintype.card (Fin 3) = 2 + 1) (-1) 1
  norm_num at h; exact h

/-- Positive top-degree Morse-sum witness on $\mathbb{P}^2_{\mathbb{Q}}$:
$\widehat{m}^2_{\mathbb{Q},2}(\mathbb{P}^2_{\mathbb{Q}}, [\mathcal{O}(-1)]) = 1$. -/
theorem asymptoticMorseSum_two_projTwistingClass_neg_one_projectivePlane_rat :
    (projTwistingClass ℚ (Fin 3 → ℚ) (-1)).asymptoticMorseSum ℚ 2 2 = 1 := by
  have h := asymptoticMorseSum_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 3)) (by omega : 1 ≤ 2)
    (by simp : Fintype.card (Fin 3) = 2 + 1) (-1) 2
  norm_num at h; exact h

/-- Non-vacuity and sign-separation witness on $\mathbb{P}^1_{\mathbb{Q}}$: there exist Picard
classes attaining strictly positive, zero, and strictly negative asymptotic Morse sums. -/
theorem exists_asymptoticMorseSum_signs_projectiveLine_rat :
    (∃ a : LineBundleClass (projectiveLine ℚ), 0 < a.asymptoticMorseSum ℚ 1 1) ∧
      (∃ a : LineBundleClass (projectiveLine ℚ), a.asymptoticMorseSum ℚ 1 0 = 0) ∧
      (∃ a : LineBundleClass (projectiveLine ℚ), a.asymptoticMorseSum ℚ 1 1 < 0) :=
  ⟨⟨projTwistingClass ℚ (Fin 2 → ℚ) (-1), by
      rw [asymptoticMorseSum_one_projTwistingClass_neg_one_projectiveLine_rat]; norm_num⟩,
    ⟨projTwistingClass ℚ (Fin 2 → ℚ) (-1),
      asymptoticMorseSum_zero_projTwistingClass_neg_one_projectiveLine_rat⟩,
    ⟨projTwistingClass ℚ (Fin 2 → ℚ) 1, by
      rw [asymptoticMorseSum_one_projTwistingClass_one_projectiveLine_rat]; norm_num⟩⟩

/-- Non-vacuity and sign-separation witness on $\mathbb{P}^2_{\mathbb{Q}}$: there exist Picard
classes attaining strictly positive, zero, and strictly negative asymptotic Morse sums. -/
theorem exists_asymptoticMorseSum_signs_projectivePlane_rat :
    (∃ a : LineBundleClass (Proj (homogeneousSubmodule ℚ (Fin 3 → ℚ))),
        0 < a.asymptoticMorseSum ℚ 2 2) ∧
      (∃ a : LineBundleClass (Proj (homogeneousSubmodule ℚ (Fin 3 → ℚ))),
        a.asymptoticMorseSum ℚ 2 1 = 0) ∧
      (∃ a : LineBundleClass (Proj (homogeneousSubmodule ℚ (Fin 3 → ℚ))),
        a.asymptoticMorseSum ℚ 2 1 < 0) :=
  ⟨⟨projTwistingClass ℚ (Fin 3 → ℚ) (-1), by
      rw [asymptoticMorseSum_two_projTwistingClass_neg_one_projectivePlane_rat]; norm_num⟩,
    ⟨projTwistingClass ℚ (Fin 3 → ℚ) (-1),
      asymptoticMorseSum_one_projTwistingClass_neg_one_projectivePlane_rat⟩,
    ⟨projTwistingClass ℚ (Fin 3 → ℚ) 1, by
      rw [asymptoticMorseSum_one_projTwistingClass_one_projectivePlane_rat]; norm_num⟩⟩

end ProjectiveSpaceWitnesses

end ProjectiveSpaceMorse

end TauCeti.AlgebraicGeometry.LineBundleClass
