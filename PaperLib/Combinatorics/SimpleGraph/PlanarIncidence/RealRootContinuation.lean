module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real-Root Continuation for Bivariate Polynomials

Establishes Cauchy's root bound, gap-interval decomposition of $\mathbb{R} \setminus S$ for finite
sets $S \subset \mathbb{R}$, and global continuous real-root branch continuation for bivariate real
polynomials $P \in \mathbb{R}[X][Y]$ over open connected intervals avoiding zeros of the leading
coefficient and vertical tangencies ($P_x(y) = P_x'(y) = 0$).

## Main definitions

- `PaperLib.PlanarIncidence.polySlice`: univariate slice $y \mapsto P(x, y)$ of
  $P \in \mathbb{R}[X][Y]$.
- `PaperLib.PlanarIncidence.gapInterval`: the $m + 1$ open intervals forming
  $\mathbb{R} \setminus S$ for a finite set $S \subset \mathbb{R}$ of cardinality $m$.

## Main results

- `PaperLib.PlanarIncidence.exists_continuous_realRootBranches`: on any open preconnected set
  $J \subseteq \mathbb{R}$ where $P$'s leading coefficient is nonvanishing and every real root of
  $P(x, \cdot)$ is simple, the real roots of $P(x, \cdot)$ form $k \le \deg_Y(P)$ strictly ordered
  continuous functions $r_0 < \dots < r_{k-1}$ on $J$.

## References

- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **36**, Springer-Verlag, Berlin, 1998.
-/

public section

namespace PaperLib.PlanarIncidence

open Polynomial

section PolySlice

/-- Evaluate the $x$-variable of $P \in \mathbb{R}[X][Y]$ at $x \in \mathbb{R}$ to obtain a
univariate polynomial in $y$. -/
@[expose] noncomputable def polySlice (P : Polynomial (Polynomial ℝ)) (x : ℝ) : Polynomial ℝ :=
  P.map (Polynomial.evalRingHom x)

/-- Coefficient formula for `polySlice`. -/
@[simp]
theorem polySlice_coeff (P : Polynomial (Polynomial ℝ)) (x : ℝ) (j : ℕ) :
    (polySlice P x).coeff j = (P.coeff j).eval x := by
  simp [polySlice]

/-- `polySlice` on a constant polynomial in $Y$ evaluates its coefficient at $x$. -/
@[simp]
theorem polySlice_C (p : Polynomial ℝ) (x : ℝ) :
    polySlice (Polynomial.C p) x = Polynomial.C (p.eval x) := by
  simp [polySlice]

/-- `polySlice` preserves the indeterminate $Y$. -/
@[simp]
theorem polySlice_X (x : ℝ) : polySlice (Polynomial.X : Polynomial (Polynomial ℝ)) x =
    Polynomial.X := by
  simp [polySlice]

/-- `polySlice` is additive. -/
@[simp]
theorem polySlice_add (P Q : Polynomial (Polynomial ℝ)) (x : ℝ) :
    polySlice (P + Q) x = polySlice P x + polySlice Q x := by
  simp [polySlice]

/-- `polySlice` is multiplicative. -/
@[simp]
theorem polySlice_mul (P Q : Polynomial (Polynomial ℝ)) (x : ℝ) :
    polySlice (P * Q) x = polySlice P x * polySlice Q x := by
  simp [polySlice]

/-- `polySlice` commutes with the $Y$-derivative. -/
theorem polySlice_derivative (P : Polynomial (Polynomial ℝ)) (x : ℝ) :
    polySlice P.derivative x = (polySlice P x).derivative := by
  simp [polySlice, Polynomial.derivative_map]

/-- `polySlice P x` is nonzero whenever `P.leadingCoeff.eval x ≠ 0`. -/
theorem polySlice_ne_zero_of_leadingCoeff_ne_zero {P : Polynomial (Polynomial ℝ)} {x : ℝ}
    (hlc : P.leadingCoeff.eval x ≠ 0) : polySlice P x ≠ 0 := by
  intro h0
  have := congrArg (fun q : Polynomial ℝ ↦ q.coeff P.natDegree) h0
  simp only [polySlice_coeff, coeff_natDegree, coeff_zero] at this
  exact hlc this

/-- `natDegree` of `polySlice P x` equals `P.natDegree` when the leading coefficient is nonzero. -/
theorem polySlice_natDegree_eq {P : Polynomial (Polynomial ℝ)} {x : ℝ}
    (hlc : P.leadingCoeff.eval x ≠ 0) : (polySlice P x).natDegree = P.natDegree := by
  apply le_antisymm
  · exact Polynomial.natDegree_map_le
  · exact Polynomial.le_natDegree_of_ne_zero (by simpa [polySlice_coeff, coeff_natDegree] using hlc)

/-- Leading coefficient of `polySlice P x` when `P.leadingCoeff.eval x ≠ 0`. -/
theorem polySlice_leadingCoeff_eq {P : Polynomial (Polynomial ℝ)} {x : ℝ}
    (hlc : P.leadingCoeff.eval x ≠ 0) : (polySlice P x).leadingCoeff = P.leadingCoeff.eval x := by
  rw [Polynomial.leadingCoeff, polySlice_natDegree_eq hlc, polySlice_coeff,
    Polynomial.coeff_natDegree]

end PolySlice

section GapIntervals

/-- The `i`-th open interval in the complement $\mathbb{R} \setminus S$ of a finite set `S`. -/
noncomputable def gapInterval (S : Finset ℝ) (i : Fin (S.card + 1)) : Set ℝ :=
  if h0 : (S.sort (· ≤ ·)).length = 0 then Set.univ
  else if hi0 : i.1 = 0 then Set.Iio ((S.sort (· ≤ ·))[0]'(Nat.pos_of_ne_zero h0))
  else if hil : i.1 = (S.sort (· ≤ ·)).length then
    Set.Ioi ((S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(
      Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos))
  else
    have hlt : i.1 < (S.sort (· ≤ ·)).length := by
      have : (S.sort (· ≤ ·)).length = S.card := S.length_sort (· ≤ ·)
      omega
    Set.Ioo ((S.sort (· ≤ ·))[i.1 - 1]'(by omega)) ((S.sort (· ≤ ·))[i.1]'hlt)

private lemma sort_strictMono (S : Finset ℝ) :
    ∀ {a b : ℕ} (ha : a < (S.sort (· ≤ ·)).length) (hb : b < (S.sort (· ≤ ·)).length),
      a < b → (S.sort (· ≤ ·))[a]'ha < (S.sort (· ≤ ·))[b]'hb := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  intro a b ha hb hab
  have h1 : (S.sort (· ≤ ·))[a]'ha ≤ (S.sort (· ≤ ·))[b]'hb :=
    List.pairwise_iff_getElem.mp hle a b ha hb hab
  have h2 : (S.sort (· ≤ ·))[a]'ha ≠ (S.sort (· ≤ ·))[b]'hb := fun hEq ↦
    hab.ne ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  exact lt_of_le_of_ne h1 h2

/-- Every gap interval of a finite real set is open. -/
theorem isOpen_gapInterval (S : Finset ℝ) (i : Fin (S.card + 1)) : IsOpen (gapInterval S i) := by
  unfold gapInterval
  split_ifs
  · exact isOpen_univ
  · exact isOpen_Iio
  · exact isOpen_Ioi
  · exact isOpen_Ioo

/-- Every gap interval of a finite real set is convex. -/
theorem convex_gapInterval (S : Finset ℝ) (i : Fin (S.card + 1)) :
    Convex ℝ (gapInterval S i) := by
  unfold gapInterval
  split_ifs
  · exact convex_univ
  · exact convex_Iio _
  · exact convex_Ioi _
  · exact convex_Ioo _ _

/-- Every gap interval of a finite real set is preconnected. -/
theorem isPreconnected_gapInterval (S : Finset ℝ) (i : Fin (S.card + 1)) :
    IsPreconnected (gapInterval S i) :=
  (convex_gapInterval S i).isPreconnected

/-- Every gap interval of `S` is disjoint from `S`. -/
theorem notMem_of_mem_gapInterval {S : Finset ℝ} {i : Fin (S.card + 1)} {x : ℝ}
    (hx : x ∈ gapInterval S i) : x ∉ S := by
  intro hxS
  have hmem : x ∈ S.sort (· ≤ ·) := (S.mem_sort (· ≤ ·)).mpr hxS
  obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hmem
  unfold gapInterval at hx
  split_ifs at hx with h0 hi0 hil
  · omega
  · have hle : (S.sort (· ≤ ·))[0]'(Nat.pos_of_ne_zero h0) ≤ x := by
      rw [← hxk]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact le_rfl
      · exact (sort_strictMono S (Nat.pos_of_ne_zero h0) hk hpos).le
    exact (not_lt_of_ge hle) hx
  · have hge : x ≤ (S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(
        Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos) := by
      rw [← hxk]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with hEq | hlt
      · simp [hEq]
      · exact (sort_strictMono S hk _ hlt).le
    exact (not_lt_of_ge hge) hx
  · have hlt_i : i.1 < (S.sort (· ≤ ·)).length := by
      have := S.length_sort (· ≤ ·); omega
    rcases lt_or_ge k i.1 with hki | hik
    · have hle : x ≤ (S.sort (· ≤ ·))[i.1 - 1]'(by omega) := by
        rw [← hxk]
        rcases eq_or_lt_of_le (show k ≤ i.1 - 1 by omega) with hEq | hlt
        · simp [hEq]
        · exact (sort_strictMono S hk _ hlt).le
      exact (not_lt_of_ge hle) hx.1
    · have hge : (S.sort (· ≤ ·))[i.1]'hlt_i ≤ x := by
        rw [← hxk]
        rcases eq_or_lt_of_le hik with hEq | hlt
        · simp [hEq]
        · exact (sort_strictMono S hlt_i hk hlt).le
      exact (not_lt_of_ge hge) hx.2

/-- Distinct gap intervals of `S` are pairwise disjoint. -/
theorem pairwise_disjoint_gapInterval (S : Finset ℝ) :
    Pairwise fun i j : Fin (S.card + 1) ↦ Disjoint (gapInterval S i) (gapInterval S j) := by
  have hlen : (S.sort (· ≤ ·)).length = S.card := S.length_sort (· ≤ ·)
  have hlt_disj : ∀ i j : Fin (S.card + 1), i.1 < j.1 →
      Disjoint (gapInterval S i) (gapInterval S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    unfold gapInterval at hxi hxj
    split_ifs at hxi hxj with h0 hi0 hil hj0 hjl
    · omega
    · omega
    · have h1 : x < (S.sort (· ≤ ·))[0]'(Nat.pos_of_ne_zero h0) := hxi
      have h2 : (S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(
          Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos) < x := hxj
      have hle : (S.sort (· ≤ ·))[0]'(Nat.pos_of_ne_zero h0) ≤
          (S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(
            Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos) := by
        by_cases h1l : (S.sort (· ≤ ·)).length - 1 = 0
        · simp [show S.card - 1 = 0 by omega]
        · exact (sort_strictMono S _ _ (by omega)).le
      linarith
    · have h1 : x < (S.sort (· ≤ ·))[0]'(Nat.pos_of_ne_zero h0) := hxi
      have h2 : (S.sort (· ≤ ·))[j.1 - 1]'(by omega) < x := hxj.1
      have hle : (S.sort (· ≤ ·))[0]'(Nat.pos_of_ne_zero h0) ≤
          (S.sort (· ≤ ·))[j.1 - 1]'(by omega) := by
        by_cases hj1 : j.1 - 1 = 0
        · simp [hj1]
        · exact (sort_strictMono S _ _ (by omega)).le
      linarith
    · omega
    · omega
    · omega
    · omega
    · have h1 : x < (S.sort (· ≤ ·))[i.1]'(by omega) := hxi.2
      have h2 : (S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(
          Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos) < x := hxj
      have hle : (S.sort (· ≤ ·))[i.1]'(by omega) ≤
          (S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(
            Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos) := by
        rcases eq_or_lt_of_le (show i.1 ≤ (S.sort (· ≤ ·)).length - 1 by omega) with hEq | hlt
        · simp [hEq]
        · exact (sort_strictMono S _ _ hlt).le
      linarith
    · have h1 : x < (S.sort (· ≤ ·))[i.1]'(by omega) := hxi.2
      have h2 : (S.sort (· ≤ ·))[j.1 - 1]'(by omega) < x := hxj.1
      have hle : (S.sort (· ≤ ·))[i.1]'(by omega) ≤ (S.sort (· ≤ ·))[j.1 - 1]'(by omega) := by
        rcases eq_or_lt_of_le (show i.1 ≤ j.1 - 1 by omega) with hEq | hlt
        · simp [hEq]
        · exact (sort_strictMono S _ _ hlt).le
      linarith
  intro i j hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact hlt_disj i j h
  · exact (hlt_disj j i h).symm

/-- Every real number outside `S` lies in some `gapInterval S i`. -/
theorem exists_mem_gapInterval_of_notMem {S : Finset ℝ} {x : ℝ} (hx : x ∉ S) :
    ∃ i : Fin (S.card + 1), x ∈ gapInterval S i := by
  have hlen : (S.sort (· ≤ ·)).length = S.card := S.length_sort (· ≤ ·)
  set l := S.sort (· ≤ ·)
  by_cases h0 : l.length = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    unfold gapInterval; simp [l, h0]
  · have hpos : 0 < l.length := Nat.pos_of_ne_zero h0
    have hnotmem : x ∉ l := fun h ↦ hx ((S.mem_sort (· ≤ ·)).mp h)
    by_cases hgt : ∀ k : Fin l.length, l[k.1]'k.2 < x
    · refine ⟨⟨l.length, by omega⟩, ?_⟩
      unfold gapInterval
      have hne0 : l.length ≠ 0 := h0
      simp only [l, hne0, ↓reduceDIte]
      exact hgt ⟨l.length - 1, Nat.sub_lt hpos one_pos⟩
    · push Not at hgt
      let P : ℕ → Prop := fun k ↦ ∃ hk : k < l.length, x ≤ l[k]'hk
      have hP : ∃ k, P k := by obtain ⟨⟨k, hk⟩, hle⟩ := hgt; exact ⟨k, hk, hle⟩
      classical
      let k₀ := Nat.find hP
      obtain ⟨hk₀, hle₀⟩ := Nat.find_spec hP
      have hlt₀ : x < l[k₀]'hk₀ :=
        lt_of_le_of_ne hle₀ (fun hEq ↦ hnotmem (hEq ▸ List.getElem_mem hk₀))
      refine ⟨⟨k₀, by omega⟩, ?_⟩
      unfold gapInterval
      by_cases hk0 : k₀ = 0
      · simp only [l, h0, hk0, ↓reduceDIte]
        simpa [hk0] using hlt₀
      · have hnel : k₀ ≠ l.length := by omega
        simp only [l, h0, hk0, hnel, ↓reduceDIte]
        refine ⟨?_, hlt₀⟩
        have hmin := Nat.find_min hP (show k₀ - 1 < k₀ by omega)
        by_contra hle'
        push Not at hle'
        exact hmin ⟨by omega, hle'⟩

end GapIntervals

section RealRootContinuation

private lemma cauchy_root_bound {f : Polynomial ℝ} (hf : 1 ≤ f.natDegree) {y : ℝ}
    (hy : f.eval y = 0) :
    |y| ≤ 1 + (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) / |f.leadingCoeff| := by
  have hf0 : f ≠ 0 := by intro h0; simp [h0] at hf
  have hlc : |f.leadingCoeff| > 0 := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0)
  by_cases hy1 : |y| ≤ 1
  · have hnn : 0 ≤ (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) / |f.leadingCoeff| :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hlc.le
    linarith
  · push Not at hy1
    have hypos : 0 < |y| := by linarith
    have heval : f.eval y =
        (∑ j ∈ Finset.range f.natDegree, f.coeff j * y ^ j) + f.leadingCoeff * y ^ f.natDegree := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    rw [hy] at heval
    have hneg : f.leadingCoeff * y ^ f.natDegree =
        - ∑ j ∈ Finset.range f.natDegree, f.coeff j * y ^ j := by linarith
    have habs : |f.leadingCoeff| * |y| ^ f.natDegree ≤
        (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) * |y| ^ (f.natDegree - 1) := by
      calc |f.leadingCoeff| * |y| ^ f.natDegree
          = |f.leadingCoeff * y ^ f.natDegree| := by rw [abs_mul, abs_pow]
        _ = |∑ j ∈ Finset.range f.natDegree, f.coeff j * y ^ j| := by rw [hneg, abs_neg]
        _ ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j * y ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range f.natDegree, |f.coeff j| * |y| ^ j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow]
        _ ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j| * |y| ^ (f.natDegree - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact pow_le_pow_right₀ hy1.le (by have := Finset.mem_range.mp hj; omega)
        _ = (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) * |y| ^ (f.natDegree - 1) := by
            rw [Finset.sum_mul]
    have hpow : |y| ^ f.natDegree = |y| * |y| ^ (f.natDegree - 1) := by
      conv_lhs => rw [show f.natDegree = (f.natDegree - 1) + 1 by omega, pow_succ']
    rw [hpow, ← mul_assoc] at habs
    have hdiv : |f.leadingCoeff| * |y| ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j| :=
      le_of_mul_le_mul_right habs (pow_pos hypos _)
    have hle : |y| ≤ (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) / |f.leadingCoeff| := by
      rw [le_div_iff₀ hlc]; linarith
    linarith

private lemma exists_uniform_root_bound_Icc (P : Polynomial (Polynomial ℝ)) (hdeg : 1 ≤ P.natDegree)
    {a b : ℝ} (hab : a ≤ b) (hlc : ∀ x ∈ Set.Icc a b, P.leadingCoeff.eval x ≠ 0) :
    ∃ M : ℝ, 1 < M ∧ ∀ x ∈ Set.Icc a b, ∀ y : ℝ, (polySlice P x).eval y = 0 → |y| < M := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (continuous_abs.comp P.leadingCoeff.continuous).continuousOn
  set c := |P.leadingCoeff.eval xm|
  have hc : 0 < c := abs_pos.mpr (hlc xm hxm)
  have hcoeff_bd : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc a b, |(P.coeff j).eval x| ≤ B := by
    intro j
    obtain ⟨xM, hxM, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
      (continuous_abs.comp (P.coeff j).continuous).continuousOn
    exact ⟨|(P.coeff j).eval xM|, abs_nonneg _, fun x hx ↦ hmax hx⟩
  choose B hB0 hB using hcoeff_bd
  refine ⟨2 + (∑ j ∈ Finset.range P.natDegree, B j) / c, ?_, ?_⟩
  · have : 0 ≤ (∑ j ∈ Finset.range P.natDegree, B j) / c :=
      div_nonneg (Finset.sum_nonneg fun j _ ↦ hB0 j) hc.le
    linarith
  · intro x hx y hy
    have hlcx : P.leadingCoeff.eval x ≠ 0 := hlc x hx
    have hdegx : (polySlice P x).natDegree = P.natDegree := polySlice_natDegree_eq hlcx
    have hbound := cauchy_root_bound (hdegx ▸ hdeg) hy
    rw [hdegx, polySlice_leadingCoeff_eq hlcx] at hbound
    have hnum : (∑ j ∈ Finset.range P.natDegree, |(polySlice P x).coeff j|) ≤
        ∑ j ∈ Finset.range P.natDegree, B j :=
      Finset.sum_le_sum fun j _ ↦ by simpa [polySlice_coeff] using hB j x hx
    have hden : c ≤ |P.leadingCoeff.eval x| := hmin hx
    have hfrac : (∑ j ∈ Finset.range P.natDegree, |(polySlice P x).coeff j|) /
          |P.leadingCoeff.eval x| ≤ (∑ j ∈ Finset.range P.natDegree, B j) / c := by
      calc (∑ j ∈ Finset.range P.natDegree, |(polySlice P x).coeff j|) / |P.leadingCoeff.eval x|
          ≤ (∑ j ∈ Finset.range P.natDegree, B j) / |P.leadingCoeff.eval x| :=
            div_le_div_of_nonneg_right hnum (abs_nonneg _)
        _ ≤ (∑ j ∈ Finset.range P.natDegree, B j) / c :=
            div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hB0 j) hc hden
    linarith

private lemma exists_delta_uniform_eval_and_deriv (P : Polynomial (Polynomial ℝ))
    (x₀ M α : ℝ) (hM : 1 ≤ M) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - x₀| < δ → ∀ y ∈ Set.Icc (-M) M,
      |(polySlice P x).eval y - (polySlice P x₀).eval y| < α ∧
      |(polySlice P x).derivative.eval y - (polySlice P x₀).derivative.eval y| < α := by
  set d := P.natDegree with hd_def
  set K : ℝ := (d + 1 : ℝ) * ((d + 1 : ℝ) * M ^ d)
  have hK : 0 < K := by positivity
  have hε : 0 < α / K := div_pos hα hK
  have hcont : ∀ j : Fin (d + 1), ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - x₀| < δ →
      |(P.coeff j.1).eval x - (P.coeff j.1).eval x₀| < α / K := by
    intro j
    have hc := Metric.continuousAt_iff.mp ((P.coeff j.1).continuous.continuousAt (x := x₀))
      (α / K) hε
    obtain ⟨δ, hδ, h⟩ := hc
    exact ⟨δ, hδ, fun x hx ↦ by simpa [Real.dist_eq] using h (by simpa [Real.dist_eq] using hx)⟩
  choose δf hδf_pos hδf using hcont
  let S := (Finset.univ : Finset (Fin (d + 1))).image δf
  have hSne : S.Nonempty :=
    ⟨δf ⟨0, Nat.succ_pos d⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  refine ⟨S.min' hSne, ?_, ?_⟩
  · exact (Finset.lt_min'_iff S hSne).mpr fun r hr ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr; exact hδf_pos j
  · intro x hx y hy
    have hcoeff : ∀ j : Fin (d + 1), |(P.coeff j.1).eval x - (P.coeff j.1).eval x₀| < α / K := by
      intro j
      exact hδf j x (lt_of_lt_of_le hx (Finset.min'_le S _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
    have hyM : |y| ≤ M := abs_le.mpr hy
    have hpow : ∀ j ≤ d, |y| ^ j ≤ M ^ d := fun j hj ↦
      (pow_le_pow_left₀ (abs_nonneg y) hyM j).trans (pow_le_pow_right₀ hM hj)
    have hdeg_le : ∀ z : ℝ, (polySlice P z).natDegree ≤ d := fun z ↦
      Polynomial.natDegree_map_le
    have heval_sum : ∀ z : ℝ, (polySlice P z).eval y =
        ∑ j ∈ Finset.range (d + 1), (P.coeff j).eval z * y ^ j := by
      intro z
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg_le z))]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [polySlice_coeff]
    have hderiv_sum : ∀ z : ℝ, (polySlice P z).derivative.eval y =
        ∑ j ∈ Finset.range (d + 1), (j : ℝ) * (P.coeff j).eval z * y ^ (j - 1) := by
      intro z
      have hd_le : (polySlice P z).derivative.natDegree ≤ d :=
        (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hdeg_le z))
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd_le)]
      rcases hd_eq : d with _ | d'
      · simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, Nat.cast_zero,
          Polynomial.coeff_derivative, polySlice_coeff]
        have h1 : P.coeff 1 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h1]
      · conv_rhs => rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ]
        have htop : (polySlice P z).derivative.coeff (d' + 1) = 0 := by
          rw [Polynomial.coeff_derivative, polySlice_coeff]
          have : P.coeff (d' + 1 + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [this]
        rw [htop, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.coeff_derivative, polySlice_coeff]
        simp only [Nat.add_sub_cancel]; push_cast; ring
    constructor
    · rw [heval_sum x, heval_sum x₀, ← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.range (d + 1), ((P.coeff j).eval x * y ^ j - (P.coeff j).eval x₀ * y ^ j)|
          ≤ ∑ j ∈ Finset.range (d + 1), |((P.coeff j).eval x - (P.coeff j).eval x₀) * y ^ j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [sub_mul]
        _ < ∑ _j ∈ Finset.range (d + 1), (α / K) * M ^ d := by
            refine Finset.sum_lt_sum_of_nonempty
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero d)) fun j hj ↦ ?_
            have hjd : j < d + 1 := Finset.mem_range.mp hj
            rw [abs_mul, abs_pow]
            calc |(P.coeff j).eval x - (P.coeff j).eval x₀| * |y| ^ j
                ≤ |(P.coeff j).eval x - (P.coeff j).eval x₀| * M ^ d :=
                  mul_le_mul_of_nonneg_left (hpow j (by omega)) (abs_nonneg _)
              _ < (α / K) * M ^ d :=
                  mul_lt_mul_of_pos_right (hcoeff ⟨j, hjd⟩) (by positivity)
        _ ≤ α := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            have h1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast Nat.succ_pos d
            have hmul : (d + 1 : ℝ) * M ^ d ≤ K := by
              simp only [K]; nlinarith [show 0 ≤ (d + 1 : ℝ) * M ^ d by positivity]
            calc (d + 1 : ℝ) * (α / K * M ^ d)
                = α * (((d + 1 : ℝ) * M ^ d) / K) := by ring
              _ ≤ α * 1 := mul_le_mul_of_nonneg_left ((div_le_one hK).mpr hmul) hα.le
              _ = α := mul_one α
    · rw [hderiv_sum x, hderiv_sum x₀, ← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.range (d + 1),
              ((j : ℝ) * (P.coeff j).eval x * y ^ (j - 1) -
                (j : ℝ) * (P.coeff j).eval x₀ * y ^ (j - 1))|
          ≤ ∑ j ∈ Finset.range (d + 1),
              |(j : ℝ) * ((P.coeff j).eval x - (P.coeff j).eval x₀) * y ^ (j - 1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            have : (j : ℝ) * (P.coeff j).eval x * y ^ (j - 1) -
                (j : ℝ) * (P.coeff j).eval x₀ * y ^ (j - 1) =
                (j : ℝ) * ((P.coeff j).eval x - (P.coeff j).eval x₀) * y ^ (j - 1) := by ring
            rw [this]
        _ < ∑ _j ∈ Finset.range (d + 1), (d + 1 : ℝ) * (α / K) * M ^ d := by
            refine Finset.sum_lt_sum_of_nonempty
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero d)) fun j hj ↦ ?_
            have hjd : j < d + 1 := Finset.mem_range.mp hj
            rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
            have hjle : (j : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast (show j ≤ d + 1 by omega)
            have hc := hcoeff ⟨j, hjd⟩
            have hpow' : |y| ^ (j - 1) ≤ M ^ d := hpow (j - 1) (by omega)
            calc (j : ℝ) * |(P.coeff j).eval x - (P.coeff j).eval x₀| * |y| ^ (j - 1)
                ≤ (d + 1 : ℝ) * |(P.coeff j).eval x - (P.coeff j).eval x₀| * M ^ d := by
                  have h1 : (j : ℝ) * |(P.coeff j).eval x - (P.coeff j).eval x₀| ≤
                      (d + 1 : ℝ) * |(P.coeff j).eval x - (P.coeff j).eval x₀| :=
                    mul_le_mul_of_nonneg_right hjle (abs_nonneg _)
                  exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg y) _)).trans
                    (mul_le_mul_of_nonneg_left hpow' (by positivity))
              _ < (d + 1 : ℝ) * (α / K) * M ^ d := by
                  refine mul_lt_mul_of_pos_right
                    (mul_lt_mul_of_pos_left hc (by positivity)) (by positivity)
        _ = α := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            simp only [K]
            field_simp

private lemma list_eq_of_pairwise_lt_same_mem :
    ∀ {l₁ l₂ : List ℝ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x : ℝ, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b t₂ => exact (List.not_mem_nil ((hmem b).mpr (List.mem_cons_self ..))).elim
  | cons a t₁ ih =>
    intro l₂ hp₁ hp₂ hmem
    cases l₂ with
    | nil => exact (List.not_mem_nil ((hmem a).mp (List.mem_cons_self ..))).elim
    | cons b t₂ =>
      obtain ⟨ha_lt, ht₁⟩ := List.pairwise_cons.mp hp₁
      obtain ⟨hb_lt, ht₂⟩ := List.pairwise_cons.mp hp₂
      have hab : a = b := by
        have h1 : a = b ∨ a ∈ t₂ := List.mem_cons.mp ((hmem a).mp (List.mem_cons_self ..))
        have h2 : b = a ∨ b ∈ t₁ := List.mem_cons.mp ((hmem b).mpr (List.mem_cons_self ..))
        rcases h1 with rfl | ha₂
        · rfl
        · rcases h2 with rfl | hb₁
          · rfl
          · linarith [hb_lt a ha₂, ha_lt b hb₁]
      subst hab
      congr 1
      refine ih ht₁ ht₂ fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxt₁
        have hne : x ≠ a := (ha_lt x hxt₁).ne'
        exact (hx.mp (Or.inr hxt₁)).resolve_left hne
      · intro hxt₂
        have hne : x ≠ a := (hb_lt x hxt₂).ne'
        exact (hx.mpr (Or.inr hxt₂)).resolve_left hne

private lemma local_simple_root_continuation (P : Polynomial (Polynomial ℝ))
    {J : Set ℝ} (hJ_open : IsOpen J) (hdeg : 1 ≤ P.natDegree)
    (hlc : ∀ x ∈ J, P.leadingCoeff.eval x ≠ 0)
    (hsimple : ∀ x ∈ J, ∀ y : ℝ, (polySlice P x).eval y = 0 →
      (polySlice P x).derivative.eval y ≠ 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ J) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    let S₀ := (polySlice P x₀).roots.toFinset
    let ys := S₀.sort (· ≤ ·)
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x : ℝ, |x - x₀| < δ → x ∈ J) ∧
      (∀ x : ℝ, |x - x₀| < δ → ((polySlice P x).roots.toFinset).card = ys.length) ∧
      (∀ x : ℝ, |x - x₀| < δ → ∀ (i : Fin ys.length),
        ∃ hi : i.1 < (((polySlice P x).roots.toFinset).sort (· ≤ ·)).length,
          |(((polySlice P x).roots.toFinset).sort (· ≤ ·))[i.1]'hi - ys[i.1]'i.2| < η₀) := by
  intro S₀ ys
  have hne₀ : polySlice P x₀ ≠ 0 := polySlice_ne_zero_of_leadingCoeff_ne_zero (hlc x₀ hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open x₀ hx₀
  have hIcc_sub : Set.Icc (x₀ - ε / 2) (x₀ + ε / 2) ⊆ J := fun x hx ↦
    hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]))
  obtain ⟨M, hM, hMbound⟩ := exists_uniform_root_bound_Icc P hdeg (by linarith)
    (fun x hx ↦ hlc x (hIcc_sub hx))
  have hys_root : ∀ i : Fin ys.length, (polySlice P x₀).eval (ys[i.1]'i.2) = 0 := fun i ↦ by
    have hm : ys[i.1]'i.2 ∈ S₀ := (S₀.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2)
    exact (Polynomial.mem_roots hne₀).mp (Multiset.mem_toFinset.mp hm)
  have hys_bd : ∀ i : Fin ys.length, |ys[i.1]'i.2| < M := fun i ↦
    hMbound x₀ ⟨by linarith, by linarith⟩ _ (hys_root i)
  have hys_deriv : ∀ i : Fin ys.length,
      (polySlice P x₀).derivative.eval (ys[i.1]'i.2) ≠ 0 := fun i ↦
    hsimple x₀ hx₀ _ (hys_root i)
  -- Choose small radius `η ∈ (0, η₀]` isolating each root `ys[i]` with uniform derivative sign
  have hη_each : ∀ i : Fin ys.length, ∃ ηi : ℝ, 0 < ηi ∧ ηi ≤ η₀ ∧
      -M < ys[i.1]'i.2 - ηi ∧ ys[i.1]'i.2 + ηi < M ∧
      (∀ j : Fin ys.length, j ≠ i → 2 * ηi < |ys[i.1]'i.2 - ys[j.1]'j.2|) ∧
      (∀ y ∈ Set.Icc (ys[i.1]'i.2 - ηi) (ys[i.1]'i.2 + ηi),
        |(polySlice P x₀).derivative.eval y - (polySlice P x₀).derivative.eval (ys[i.1]'i.2)| ≤
          |(polySlice P x₀).derivative.eval (ys[i.1]'i.2)| / 2) := by
    intro i
    set yi := ys[i.1]'i.2
    set di := (polySlice P x₀).derivative.eval yi
    have hdi : 0 < |di| := abs_pos.mpr (hys_deriv i)
    obtain ⟨ρ, hρ, hcont_d⟩ := Metric.continuousAt_iff.mp
      ((polySlice P x₀).derivative.continuous.continuousAt (x := yi)) (|di| / 2) (by linarith)
    let others := (Finset.univ.erase i).image (fun j : Fin ys.length ↦ |yi - ys[j.1]'j.2| / 3)
    have hothers_pos : ∀ r ∈ others, 0 < r := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hne_val : yi ≠ ys[j.1]'j.2 := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact (sort_strictMono S₀ j.2 i.2 h).ne'
        · exact (sort_strictMono S₀ i.2 j.2 h).ne
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne_val)) (by norm_num)
    let cands : Finset ℝ :=
      {η₀, ρ / 2, (M - |yi|) / 2} ∪ others
    have hcands_ne : cands.Nonempty := ⟨η₀, by simp [cands]⟩
    refine ⟨cands.min' hcands_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Finset.lt_min'_iff cands hcands_ne).mpr fun r hr ↦ by
        simp only [cands, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with ((rfl | rfl | rfl) | hr)
        · exact hη₀
        · linarith
        · have := hys_bd i; linarith
        · exact hothers_pos r hr
    · exact Finset.min'_le cands _ (by simp [cands])
    · have hle : cands.min' hcands_ne ≤ (M - |yi|) / 2 := Finset.min'_le cands _ (by simp [cands])
      have := hys_bd i; have := abs_le.mp (le_refl |yi|); linarith [neg_abs_le yi]
    · have hle : cands.min' hcands_ne ≤ (M - |yi|) / 2 := Finset.min'_le cands _ (by simp [cands])
      have := hys_bd i; linarith [le_abs_self yi]
    · intro j hji
      have hmem : |yi - ys[j.1]'j.2| / 3 ∈ others :=
        Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩
      have hle : cands.min' hcands_ne ≤ |yi - ys[j.1]'j.2| / 3 :=
        Finset.min'_le cands _ (Finset.mem_union_right _ hmem)
      have hpos : 0 < |yi - ys[j.1]'j.2| / 3 := hothers_pos _ hmem
      linarith
    · intro y hy
      have hle : cands.min' hcands_ne ≤ ρ / 2 := Finset.min'_le cands _ (by simp [cands])
      have hdist : dist y yi < ρ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
      exact (by simpa [Real.dist_eq] using hcont_d hdist :
        |(polySlice P x₀).derivative.eval y - di| < |di| / 2).le
  choose ηf hηf_pos hηf_le hηf_lo hηf_hi hηf_sep hηf_deriv using hη_each
  let ηset : Finset ℝ := insert η₀ (Finset.univ.image ηf)
  set η : ℝ := ηset.min' ⟨η₀, by simp [ηset]⟩
  have hη_pos : 0 < η := (Finset.lt_min'_iff ηset _).mpr fun r hr ↦ by
    simp only [ηset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr
    rcases hr with rfl | ⟨i, rfl⟩
    · exact hη₀
    · exact hηf_pos i
  have hη_le_η₀ : η ≤ η₀ := Finset.min'_le ηset _ (by simp [ηset])
  have hη_le : ∀ i : Fin ys.length, η ≤ ηf i := fun i ↦
    Finset.min'_le ηset _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  -- Endpoint strict signs of `polySlice P x₀` at `ys[i] ± η`
  have hderiv_sign : ∀ i : Fin ys.length, ∀ y ∈ Set.Icc (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η),
      (0 < (polySlice P x₀).derivative.eval (ys[i.1]'i.2) →
        |(polySlice P x₀).derivative.eval (ys[i.1]'i.2)| / 2 ≤
          (polySlice P x₀).derivative.eval y) ∧
      ((polySlice P x₀).derivative.eval (ys[i.1]'i.2) < 0 →
        (polySlice P x₀).derivative.eval y ≤
          - |(polySlice P x₀).derivative.eval (ys[i.1]'i.2)| / 2) := by
    intro i y hy
    have hy' : y ∈ Set.Icc (ys[i.1]'i.2 - ηf i) (ys[i.1]'i.2 + ηf i) :=
      ⟨by linarith [hy.1, hη_le i], by linarith [hy.2, hη_le i]⟩
    have hd := hηf_deriv i y hy'
    rw [abs_le] at hd
    constructor
    · intro hp; rw [abs_of_pos hp] at hd ⊢; linarith
    · intro hn; rw [abs_of_neg hn] at hd ⊢; linarith
  have hend_sign : ∀ i : Fin ys.length,
      (0 < (polySlice P x₀).derivative.eval (ys[i.1]'i.2) →
        (polySlice P x₀).eval (ys[i.1]'i.2 - η) < 0 ∧
        0 < (polySlice P x₀).eval (ys[i.1]'i.2 + η)) ∧
      ((polySlice P x₀).derivative.eval (ys[i.1]'i.2) < 0 →
        0 < (polySlice P x₀).eval (ys[i.1]'i.2 - η) ∧
        (polySlice P x₀).eval (ys[i.1]'i.2 + η) < 0) := by
    intro i
    have hcont : ContinuousOn (fun y ↦ (polySlice P x₀).eval y)
        (Set.Icc (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η)) :=
      (polySlice P x₀).continuous.continuousOn
    constructor
    · intro hp
      have hsm : StrictMonoOn (fun y ↦ (polySlice P x₀).eval y)
          (Set.Icc (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun y hy ↦ ?_
        rw [((polySlice P x₀).hasDerivAt y).deriv]
        have hpos := (hderiv_sign i y (interior_subset hy)).1 hp
        have : 0 < |(polySlice P x₀).derivative.eval (ys[i.1]'i.2)| / 2 := by
          linarith [abs_pos.mpr (hys_deriv i)]
        linarith
      have hmid : ys[i.1]'i.2 ∈ Set.Icc (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η) :=
        ⟨by linarith, by linarith⟩
      rw [← hys_root i]
      exact ⟨hsm ⟨le_rfl, by linarith⟩ hmid (by linarith),
        hsm hmid ⟨by linarith, le_rfl⟩ (by linarith)⟩
    · intro hn
      have hsa : StrictAntiOn (fun y ↦ (polySlice P x₀).eval y)
          (Set.Icc (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun y hy ↦ ?_
        rw [((polySlice P x₀).hasDerivAt y).deriv]
        have hneg := (hderiv_sign i y (interior_subset hy)).2 hn
        have : 0 < |(polySlice P x₀).derivative.eval (ys[i.1]'i.2)| / 2 := by
          linarith [abs_pos.mpr (hys_deriv i)]
        linarith
      have hmid : ys[i.1]'i.2 ∈ Set.Icc (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η) :=
        ⟨by linarith, by linarith⟩
      rw [← hys_root i]
      exact ⟨hsa ⟨le_rfl, by linarith⟩ hmid (by linarith),
        hsa hmid ⟨by linarith, le_rfl⟩ (by linarith)⟩
  -- Lower bound on `K := [-M, M] \ ⋃ i, (ys[i] - η, ys[i] + η)`
  let K : Set ℝ := Set.Icc (-M) M \ ⋃ i : Fin ys.length, Set.Ioo (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η)
  have hK_min : ∃ mK : ℝ, 0 < mK ∧ ∀ y ∈ K, mK ≤ |(polySlice P x₀).eval y| := by
    by_cases hKne : K.Nonempty
    · have hKcomp : IsCompact K :=
        isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)
      obtain ⟨yK, hyK, hyKmin⟩ := hKcomp.exists_isMinOn hKne
        (continuous_abs.comp (polySlice P x₀).continuous).continuousOn
      refine ⟨|(polySlice P x₀).eval yK|, abs_pos.mpr fun h0 ↦ ?_, fun y hy ↦ hyKmin hy⟩
      have hmS : yK ∈ S₀ := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne₀).mpr h0)
      obtain ⟨k, hk, hky⟩ := List.getElem_of_mem ((S₀.mem_sort (· ≤ ·)).mpr hmS)
      exact hyK.2 (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, by rw [hky]; exact ⟨by linarith, by linarith⟩⟩)
    · exact ⟨1, one_pos, fun y hy ↦ (hKne ⟨y, hy⟩).elim⟩
  obtain ⟨mK, hmK_pos, hmK⟩ := hK_min
  -- Collect all positive tolerance margins for α
  let αset : Finset ℝ := insert mK
    ((Finset.univ.image fun i : Fin ys.length ↦ |(polySlice P x₀).eval (ys[i.1]'i.2 - η)|) ∪
     (Finset.univ.image fun i : Fin ys.length ↦ |(polySlice P x₀).eval (ys[i.1]'i.2 + η)|) ∪
     (Finset.univ.image fun i : Fin ys.length ↦
        |(polySlice P x₀).derivative.eval (ys[i.1]'i.2)| / 2))
  set α : ℝ := αset.min' ⟨mK, by simp [αset]⟩
  have hα_pos : 0 < α := (Finset.lt_min'_iff αset _).mpr fun r hr ↦ by
    simp only [αset, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hr
    rcases hr with rfl | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hmK_pos
    · rcases lt_or_gt_of_ne (hys_deriv i) with hn | hp
      · exact abs_pos.mpr ((hend_sign i).2 hn).1.ne'
      · exact abs_pos.mpr ((hend_sign i).1 hp).1.ne
    · rcases lt_or_gt_of_ne (hys_deriv i) with hn | hp
      · exact abs_pos.mpr ((hend_sign i).2 hn).2.ne
      · exact abs_pos.mpr ((hend_sign i).1 hp).2.ne'
    · exact div_pos (abs_pos.mpr (hys_deriv i)) two_pos
  have hα_mK : α ≤ mK := Finset.min'_le αset _ (by simp [αset])
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_uniform_eval_and_deriv P x₀ M α hM.le hα_pos
  set δ := min (ε / 2) δ₁
  have hδ_pos : 0 < δ := lt_min (by linarith) hδ₁_pos
  -- Core local property: for `|x - x₀| < δ`, `polySlice P x` has exactly 1 root in each
  -- `(ys[i] - η, ys[i] + η)` and no roots outside their union.
  have hloc : ∀ x : ℝ, |x - x₀| < δ →
      x ∈ J ∧
      (∀ i : Fin ys.length, ∃! z : ℝ,
        z ∈ Set.Ioo (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η) ∧ (polySlice P x).eval z = 0) ∧
      (∀ z : ℝ, (polySlice P x).eval z = 0 →
        ∃ i : Fin ys.length, z ∈ Set.Ioo (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η)) := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (x₀ - ε / 2) (x₀ + ε / 2) := by
      have h1 : |x - x₀| < ε / 2 := lt_of_lt_of_le hx (min_le_left _ _)
      rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
    have hxJ : x ∈ J := hIcc_sub hxIcc
    have hxδ₁ : |x - x₀| < δ₁ := lt_of_lt_of_le hx (min_le_right _ _)
    refine ⟨hxJ, ?_, ?_⟩
    · intro i
      have hsubM : Set.Icc (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η) ⊆ Set.Icc (-M) M := fun y hy ↦
        ⟨by linarith [hy.1, hηf_lo i, hη_le i], by linarith [hy.2, hηf_hi i, hη_le i]⟩
      have hα_l : α ≤ |(polySlice P x₀).eval (ys[i.1]'i.2 - η)| :=
        Finset.min'_le αset _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
      have hα_r : α ≤ |(polySlice P x₀).eval (ys[i.1]'i.2 + η)| :=
        Finset.min'_le αset _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
      have hα_d : α ≤ |(polySlice P x₀).derivative.eval (ys[i.1]'i.2)| / 2 :=
        Finset.min'_le αset _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
      have hl_pert := (hδ₁ x hxδ₁ (ys[i.1]'i.2 - η) (hsubM ⟨le_rfl, by linarith⟩)).1
      have hr_pert := (hδ₁ x hxδ₁ (ys[i.1]'i.2 + η) (hsubM ⟨by linarith, le_rfl⟩)).1
      rw [abs_lt] at hl_pert hr_pert
      rcases lt_or_gt_of_ne (hys_deriv i) with hneg | hpos
      · have ⟨hl0, hr0⟩ := (hend_sign i).2 hneg
        rw [abs_of_pos hl0] at hα_l; rw [abs_of_neg hr0] at hα_r
        have hlx : 0 < (polySlice P x).eval (ys[i.1]'i.2 - η) := by linarith
        have hrx : (polySlice P x).eval (ys[i.1]'i.2 + η) < 0 := by linarith
        have hroot : 0 ∈ Set.Icc ((polySlice P x).eval (ys[i.1]'i.2 + η))
            ((polySlice P x).eval (ys[i.1]'i.2 - η)) := ⟨hrx.le, hlx.le⟩
        obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc'
          (by linarith : ys[i.1]'i.2 - η ≤ ys[i.1]'i.2 + η)
          (polySlice P x).continuous.continuousOn hroot
        dsimp only at hz0
        have hzIoo : z ∈ Set.Ioo (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η) :=
          ⟨lt_of_le_of_ne hzIcc.1 (fun hEq ↦ by rw [hEq, hz0] at hlx; exact lt_irrefl 0 hlx),
           lt_of_le_of_ne hzIcc.2 (fun hEq ↦ by rw [← hEq, hz0] at hrx; exact lt_irrefl 0 hrx)⟩
        have hsa : StrictAntiOn (fun y ↦ (polySlice P x).eval y)
            (Set.Icc (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η)) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (polySlice P x).continuous.continuousOn
            fun y hy ↦ ?_
          rw [((polySlice P x).hasDerivAt y).deriv]
          have hd0 := (hderiv_sign i y (interior_subset hy)).2 hneg
          have hdp := (hδ₁ x hxδ₁ y (hsubM (interior_subset hy))).2
          rw [abs_lt] at hdp; linarith
        refine ⟨z, ⟨hzIoo, hz0⟩, fun z' ⟨hz'Ioo, hz'0⟩ ↦ ?_⟩
        exact hsa.injOn (Set.Ioo_subset_Icc_self hz'Ioo) hzIcc (hz'0.trans hz0.symm)
      · have ⟨hl0, hr0⟩ := (hend_sign i).1 hpos
        rw [abs_of_neg hl0] at hα_l; rw [abs_of_pos hr0] at hα_r
        have hlx : (polySlice P x).eval (ys[i.1]'i.2 - η) < 0 := by linarith
        have hrx : 0 < (polySlice P x).eval (ys[i.1]'i.2 + η) := by linarith
        have hroot : 0 ∈ Set.Icc ((polySlice P x).eval (ys[i.1]'i.2 - η))
            ((polySlice P x).eval (ys[i.1]'i.2 + η)) := ⟨hlx.le, hrx.le⟩
        obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc
          (by linarith : ys[i.1]'i.2 - η ≤ ys[i.1]'i.2 + η)
          (polySlice P x).continuous.continuousOn hroot
        dsimp only at hz0
        have hzIoo : z ∈ Set.Ioo (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η) :=
          ⟨lt_of_le_of_ne hzIcc.1 (fun hEq ↦ by rw [hEq, hz0] at hlx; exact lt_irrefl 0 hlx),
           lt_of_le_of_ne hzIcc.2 (fun hEq ↦ by rw [← hEq, hz0] at hrx; exact lt_irrefl 0 hrx)⟩
        have hsm : StrictMonoOn (fun y ↦ (polySlice P x).eval y)
            (Set.Icc (ys[i.1]'i.2 - η) (ys[i.1]'i.2 + η)) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (polySlice P x).continuous.continuousOn
            fun y hy ↦ ?_
          rw [((polySlice P x).hasDerivAt y).deriv]
          have hd0 := (hderiv_sign i y (interior_subset hy)).1 hpos
          have hdp := (hδ₁ x hxδ₁ y (hsubM (interior_subset hy))).2
          rw [abs_lt] at hdp; linarith
        refine ⟨z, ⟨hzIoo, hz0⟩, fun z' ⟨hz'Ioo, hz'0⟩ ↦ ?_⟩
        exact hsm.injOn (Set.Ioo_subset_Icc_self hz'Ioo) hzIcc (hz'0.trans hz0.symm)
    · intro z hz0
      have hzM : z ∈ Set.Icc (-M) M := abs_le.mp (hMbound x hxIcc z hz0).le
      by_contra hnot
      push Not at hnot
      have hzK : z ∈ K := ⟨hzM, fun hu ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu; exact hnot i hi⟩
      have hm := hmK z hzK
      have hp := (hδ₁ x hxδ₁ z hzM).1
      rw [hz0, zero_sub, abs_neg] at hp
      linarith
  refine ⟨δ, hδ_pos, fun x hx ↦ (hloc x hx).1, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxJ, hexuniq, hcover⟩ := hloc x hx
    have hnex : polySlice P x ≠ 0 := polySlice_ne_zero_of_leadingCoeff_ne_zero (hlc x hxJ)
    choose zf hzf hzf_uniq using hexuniq
    have hzf_strict : StrictMono zf := by
      intro i j hij
      have hsep := hηf_sep i j hij.ne'
      have hlt : ys[i.1]'i.2 < ys[j.1]'j.2 := sort_strictMono S₀ i.2 j.2 hij
      rw [abs_of_neg (sub_neg.mpr hlt)] at hsep
      linarith [(hzf i).1.2, (hzf j).1.1, hη_le i]
    have hS_eq : (polySlice P x).roots.toFinset = Finset.univ.image zf := by
      ext z
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hnex, Polynomial.IsRoot.def,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hz0
        obtain ⟨i, hi⟩ := hcover z hz0
        exact ⟨i, (hzf_uniq i z ⟨hi, hz0⟩).symm⟩
      · rintro ⟨i, rfl⟩; exact (hzf i).2
    rw [hS_eq, Finset.card_image_of_injective _ hzf_strict.injective, Finset.card_univ,
      Fintype.card_fin]
  · intro x hx i
    obtain ⟨hxJ, hexuniq, hcover⟩ := hloc x hx
    have hnex : polySlice P x ≠ 0 := polySlice_ne_zero_of_leadingCoeff_ne_zero (hlc x hxJ)
    choose zf hzf hzf_uniq using hexuniq
    have hzf_strict : StrictMono zf := by
      intro a b hab
      have hsep := hηf_sep a b hab.ne'
      have hlt : ys[a.1]'a.2 < ys[b.1]'b.2 := sort_strictMono S₀ a.2 b.2 hab
      rw [abs_of_neg (sub_neg.mpr hlt)] at hsep
      linarith [(hzf a).1.2, (hzf b).1.1, hη_le a]
    have hS_eq : (polySlice P x).roots.toFinset = Finset.univ.image zf := by
      ext z
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hnex, Polynomial.IsRoot.def,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hz0
        obtain ⟨k, hk⟩ := hcover z hz0
        exact ⟨k, (hzf_uniq k z ⟨hk, hz0⟩).symm⟩
      · rintro ⟨k, rfl⟩; exact (hzf k).2
    have hsort_eq : ((polySlice P x).roots.toFinset).sort (· ≤ ·) = List.ofFn zf := by
      refine list_eq_of_pairwise_lt_same_mem ?_ ?_ fun z ↦ ?_
      · exact List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦
          sort_strictMono ((polySlice P x).roots.toFinset) ha hb hab
      · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
        simp only [List.length_ofFn] at ha hb
        simp only [List.getElem_ofFn]
        exact hzf_strict (show (⟨a, ha⟩ : Fin ys.length) < ⟨b, hb⟩ from hab)
      · rw [Finset.mem_sort, hS_eq, Finset.mem_image, List.mem_ofFn]
        simp
    have hi' : i.1 < (((polySlice P x).roots.toFinset).sort (· ≤ ·)).length := by
      rw [hsort_eq, List.length_ofFn]; exact i.2
    refine ⟨hi', ?_⟩
    have hget : (((polySlice P x).roots.toFinset).sort (· ≤ ·))[i.1]'hi' = zf i := by
      simp [hsort_eq]
    rw [hget, abs_lt]
    exact ⟨by linarith [(hzf i).1.1], by linarith [(hzf i).1.2]⟩

/-- **Global continuous real-root continuation**: on any open preconnected set
$J \subseteq \mathbb{R}$ where `P.leadingCoeff.eval x ≠ 0` and every real root of `polySlice P x`
is simple, the real roots of `polySlice P x` form $k \le \deg_Y(P)$ strictly ordered continuous
functions on $J$. -/
theorem exists_continuous_realRootBranches (P : Polynomial (Polynomial ℝ))
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J) (hdeg : 1 ≤ P.natDegree)
    (hlc : ∀ x ∈ J, P.leadingCoeff.eval x ≠ 0)
    (hsimple : ∀ x ∈ J, ∀ y : ℝ, (polySlice P x).eval y = 0 →
      (polySlice P x).derivative.eval y ≠ 0) :
    ∃ (k : ℕ) (r : Fin k → ℝ → ℝ),
      k ≤ P.natDegree ∧
      (∀ i : Fin k, ContinuousOn (r i) J) ∧
      (∀ x ∈ J, StrictMono fun i : Fin k ↦ r i x) ∧
      (∀ x ∈ J, ∀ y : ℝ, (polySlice P x).eval y = 0 ↔ ∃ i : Fin k, r i x = y) := by
  by_cases hJne : J.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hJne
    set k := ((polySlice P x₀).roots.toFinset).card
    have hcard_const : ∀ x ∈ J, ((polySlice P x).roots.toFinset).card = k := by
      let U : Set ℝ := {x ∈ J | ((polySlice P x).roots.toFinset).card = k}
      let V : Set ℝ := {x ∈ J | ((polySlice P x).roots.toFinset).card ≠ k}
      have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun x hx ↦ by
        obtain ⟨δ, hδ, hsub, hceq, -⟩ :=
          local_simple_root_continuation P hJ_open hdeg hlc hsimple hx.1 one_pos
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        have hy' : |y - x| < δ := by simpa [Real.dist_eq] using hy
        refine ⟨hsub y hy', ?_⟩
        rw [hceq y hy', Finset.length_sort, hx.2]
      have hV_open : IsOpen V := Metric.isOpen_iff.mpr fun x hx ↦ by
        obtain ⟨δ, hδ, hsub, hceq, -⟩ :=
          local_simple_root_continuation P hJ_open hdeg hlc hsimple hx.1 one_pos
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        have hy' : |y - x| < δ := by simpa [Real.dist_eq] using hy
        refine ⟨hsub y hy', ?_⟩
        rw [hceq y hy', Finset.length_sort]; exact hx.2
      have hsub_UV : J ⊆ U ∪ V := fun x hx ↦ by
        by_cases h : ((polySlice P x).roots.toFinset).card = k
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      have hdisj : J ∩ (U ∩ V) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨_, hu, hv⟩ ↦
        hv.2 hu.2
      have hx₀U : (J ∩ U).Nonempty := ⟨x₀, hx₀, hx₀, rfl⟩
      have hVempty : ¬ (J ∩ V).Nonempty := fun hVne ↦ by
        have := hJ_conn U V hU_open hV_open hsub_UV hx₀U hVne
        rw [hdisj] at this; exact Set.not_nonempty_empty this
      intro x hx
      by_contra hne
      exact hVempty ⟨x, hx, hx, hne⟩
    have hk_le : k ≤ P.natDegree := by
      have h1 : ((polySlice P x₀).roots.toFinset).card ≤ (polySlice P x₀).roots.card :=
        Multiset.toFinset_card_le _
      have h2 := Polynomial.card_roots' (polySlice P x₀)
      rw [polySlice_natDegree_eq (hlc x₀ hx₀)] at h2
      exact h1.trans h2
    let r : Fin k → ℝ → ℝ := fun i x ↦ (((polySlice P x).roots.toFinset).sort (· ≤ ·)).getD i.1 0
    refine ⟨k, r, hk_le, ?_, ?_, ?_⟩
    · intro i
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      obtain ⟨δ, hδ, -, -, hnear⟩ :=
        local_simple_root_continuation P hJ_open hdeg hlc hsimple hx hε
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      have hy' : |y - x| < δ := by simpa [Real.dist_eq] using hdist
      have hlx : (((polySlice P x).roots.toFinset).sort (· ≤ ·)).length = k := by
        rw [Finset.length_sort, hcard_const x hx]
      have hix : i.1 < (((polySlice P x).roots.toFinset).sort (· ≤ ·)).length := by omega
      obtain ⟨hiy, hclose⟩ := hnear y hy' ⟨i.1, hix⟩
      have hrx : r i x = (((polySlice P x).roots.toFinset).sort (· ≤ ·))[i.1]'hix := by
        simp [r, List.getD, List.getElem?_eq_getElem hix]
      have hry : r i y = (((polySlice P y).roots.toFinset).sort (· ≤ ·))[i.1]'hiy := by
        simp [r, List.getD, List.getElem?_eq_getElem hiy]
      rw [Real.dist_eq, hry, hrx]
      exact hclose
    · intro x hx i j hij
      have hlx : (((polySlice P x).roots.toFinset).sort (· ≤ ·)).length = k := by
        rw [Finset.length_sort, hcard_const x hx]
      have hix : i.1 < (((polySlice P x).roots.toFinset).sort (· ≤ ·)).length := by omega
      have hjx : j.1 < (((polySlice P x).roots.toFinset).sort (· ≤ ·)).length := by omega
      have hri : r i x = (((polySlice P x).roots.toFinset).sort (· ≤ ·))[i.1]'hix := by
        simp [r, List.getD, List.getElem?_eq_getElem hix]
      have hrj : r j x = (((polySlice P x).roots.toFinset).sort (· ≤ ·))[j.1]'hjx := by
        simp [r, List.getD, List.getElem?_eq_getElem hjx]
      dsimp only
      rw [hri, hrj]
      exact sort_strictMono _ _ _ hij
    · intro x hx y
      have hnex : polySlice P x ≠ 0 := polySlice_ne_zero_of_leadingCoeff_ne_zero (hlc x hx)
      have hlx : (((polySlice P x).roots.toFinset).sort (· ≤ ·)).length = k := by
        rw [Finset.length_sort, hcard_const x hx]
      constructor
      · intro hy0
        have hm : y ∈ ((polySlice P x).roots.toFinset).sort (· ≤ ·) :=
          ((polySlice P x).roots.toFinset.mem_sort (· ≤ ·)).mpr
            (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnex).mpr hy0))
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
        refine ⟨⟨idx, by omega⟩, ?_⟩
        simpa [r, List.getD, List.getElem?_eq_getElem hidx] using hget
      · rintro ⟨i, rfl⟩
        have hix : i.1 < (((polySlice P x).roots.toFinset).sort (· ≤ ·)).length := by omega
        have hri : r i x = (((polySlice P x).roots.toFinset).sort (· ≤ ·))[i.1]'hix := by
          simp [r, List.getD, List.getElem?_eq_getElem hix]
        rw [hri]
        have hm := (((polySlice P x).roots.toFinset).mem_sort (· ≤ ·)).mp (List.getElem_mem hix)
        exact (Polynomial.mem_roots hnex).mp (Multiset.mem_toFinset.mp hm)
  · refine ⟨0, fun i ↦ Fin.elim0 i, Nat.zero_le _, fun i ↦ Fin.elim0 i,
      fun x hx ↦ (hJne ⟨x, hx⟩).elim, fun x hx ↦ (hJne ⟨x, hx⟩).elim⟩

end RealRootContinuation

end PaperLib.PlanarIncidence
