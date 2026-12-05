module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import PaperLib.Probability.RandomWalk.HalfSpacePoisson.HittingTime

/-!
# Discrete Half-Space Poisson Kernel, Harmonicity, and Poisson Integral Representation

This module constructs the `d`-dimensional discrete half-space Poisson kernel (`d ≥ 2`) from the
recursive `n`-step boundary hitting probabilities `hittingProbStep d n z x` of the simple
symmetric random walk on `ℤᵈ` started at `(0, z)` and stopped upon first hitting the boundary
hyperplane `z = 0`. It proves nonnegativity, finite-box support at each step `n`, symmetry in `x`,
unit total mass `∑' x, halfSpacePoissonKernel d z x = 1`, exact boundary values, discrete
harmonicity on `z ≥ 1`, the **discrete Poisson integral representation** for bounded discrete
harmonic functions, and the vertical **semigroup (Chapman–Kolmogorov) identity**.

## Main declarations

- `PaperLib.ProbabilityTheory.hittingProbStep`: recursive `n`-step hitting probability
  `P_d^{(n)}(z, x)` at horizontal position `x : Fin (d - 1) → ℤ` and height `z : ℕ`.
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel`: discrete half-space Poisson kernel
  `∑' n : ℕ, hittingProbStep d n z x`.
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_nonneg`,
  `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_neg`,
  `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_zero`,
  `PaperLib.ProbabilityTheory.summable_hittingProbStep_prod`,
  `PaperLib.ProbabilityTheory.summable_hittingProbStep`,
  `PaperLib.ProbabilityTheory.summable_halfSpacePoissonKernel`,
  `PaperLib.ProbabilityTheory.tsum_halfSpacePoissonKernel`.
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_harmonic`: exact discrete harmonicity on
  `z ≥ 1`.
- `PaperLib.ProbabilityTheory.discreteHarmonic_eq_tsum_halfSpacePoissonKernel`: uniqueness and
  Poisson integral representation for bounded discrete harmonic functions on the upper half-space.
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_add`: vertical semigroup identity
  `P_d(z₁ + z₂, x) = ∑' w, P_d(z₁, w) * P_d(z₂, x - w)`.
- Witnesses: `PaperLib.ProbabilityTheory.hittingProbStep_two_one_one_zero`,
  `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_two_zero_zero`,
  `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_two_one_zero_pos`,
  `PaperLib.ProbabilityTheory.not_poissonIntegral_of_nonHarmonic`.

## References

- K. Uchiyama, *Green's Functions for Random Walks on $\mathbb{Z}^N$*, Proc. London Math. Soc.
  77 (1998), 215–240. DOI `10.1112/s0024611598000458`.
- W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Mathematics,
  Cambridge University Press (2000). DOI `10.1017/cbo9780511470967`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

private def latticeBox (k n : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

private lemma mem_latticeBox_iff {k n : ℕ} {x : Fin k → ℤ} :
    x ∈ latticeBox k n ↔ ∀ j : Fin k, (x j).natAbs ≤ n := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma not_mem_latticeBox_shift {k n : ℕ} {x : Fin k → ℤ} {j₀ j : Fin k}
    (hj₀ : n + 1 < (x j₀).natAbs) (s : ℤ) (hs : s.natAbs ≤ 1) :
    x + Pi.single j s ∉ latticeBox k n := by
  rw [mem_latticeBox_iff]; push Not
  refine ⟨j₀, ?_⟩
  by_cases h : j₀ = j
  · subst h
    have hv : (x + (Pi.single j₀ s : Fin k → ℤ)) j₀ = x j₀ + s := by simp
    rw [hv]; omega
  · have hv : (x + (Pi.single j s : Fin k → ℤ)) j₀ = x j₀ := by simp [Pi.single_eq_of_ne h]
    rw [hv]; omega

/-- Recursive `n`-step boundary hitting probability `P_d^{(n)}(z, x)` for the `d`-dimensional
simple symmetric random walk started at `(0, z)` to first hit height `0` at step `n` and
horizontal position `x : Fin (d - 1) → ℤ`. -/
noncomputable def hittingProbStep (d : ℕ) : ℕ → ℕ → (Fin (d - 1) → ℤ) → ℝ
  | 0, 0, x => if x = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | _ + 1, 0, _ => 0
  | n + 1, z + 1, x =>
    (1 / (2 * (d : ℝ))) *
      (hittingProbStep d n (z + 2) x + hittingProbStep d n z x +
        ∑ j : Fin (d - 1), (hittingProbStep d n (z + 1) (x + Pi.single j 1) +
          hittingProbStep d n (z + 1) (x - Pi.single j 1)))

@[simp] theorem hittingProbStep_zero_zero (d : ℕ) (x : Fin (d - 1) → ℤ) :
    hittingProbStep d 0 0 x = if x = 0 then 1 else 0 := (rfl)

@[simp] theorem hittingProbStep_zero_succ (d z : ℕ) (x : Fin (d - 1) → ℤ) :
    hittingProbStep d 0 (z + 1) x = 0 := (rfl)

@[simp] theorem hittingProbStep_succ_zero (d n : ℕ) (x : Fin (d - 1) → ℤ) :
    hittingProbStep d (n + 1) 0 x = 0 := (rfl)

@[simp] theorem hittingProbStep_succ_succ (d n z : ℕ) (x : Fin (d - 1) → ℤ) :
    hittingProbStep d (n + 1) (z + 1) x =
      (1 / (2 * (d : ℝ))) *
        (hittingProbStep d n (z + 2) x + hittingProbStep d n z x +
          ∑ j : Fin (d - 1), (hittingProbStep d n (z + 1) (x + Pi.single j 1) +
            hittingProbStep d n (z + 1) (x - Pi.single j 1))) := (rfl)

theorem hittingProbStep_nonneg (d : ℕ) :
    ∀ n z (x : Fin (d - 1) → ℤ), 0 ≤ hittingProbStep d n z x := by
  intro n; induction n with
  | zero =>
    intro z x; cases z with
    | zero => simp only [hittingProbStep_zero_zero]; split_ifs <;> norm_num
    | succ z => simp
  | succ n ih =>
    intro z x; cases z with
    | zero => simp
    | succ z =>
      rw [hittingProbStep_succ_succ]
      exact mul_nonneg (by positivity)
        (add_nonneg (add_nonneg (ih _ _) (ih _ _))
          (Finset.sum_nonneg fun _ _ ↦ add_nonneg (ih _ _) (ih _ _)))

private lemma hittingProbStep_eq_zero_of_not_mem_box (d : ℕ) :
    ∀ n z (x : Fin (d - 1) → ℤ), x ∉ latticeBox (d - 1) n → hittingProbStep d n z x = 0 := by
  intro n; induction n with
  | zero =>
    intro z x hx
    rw [mem_latticeBox_iff] at hx; push Not at hx
    obtain ⟨j, hj⟩ := hx
    have hx0 : x ≠ 0 := fun h ↦ by subst h; simp at hj
    cases z <;> simp [hx0]
  | succ n ih =>
    intro z x hx; cases z with
    | zero => simp
    | succ z =>
      rw [mem_latticeBox_iff] at hx; push Not at hx
      obtain ⟨j₀, hj₀⟩ := hx
      have hbase : x ∉ latticeBox (d - 1) n := by
        rw [mem_latticeBox_iff]; push Not; exact ⟨j₀, by omega⟩
      rw [hittingProbStep_succ_succ, ih (z + 2) x hbase, ih z x hbase, zero_add, zero_add]
      have hsum : ∑ j : Fin (d - 1),
          (hittingProbStep d n (z + 1) (x + Pi.single j 1) +
            hittingProbStep d n (z + 1) (x - Pi.single j 1)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hp := not_mem_latticeBox_shift (j := j) hj₀ 1 (by decide)
          have hsub : x - Pi.single j (1 : ℤ) = x + Pi.single j (-1) := by
            ext l; by_cases hl : l = j <;> simp [hl]; omega
          have hm : x - Pi.single j (1 : ℤ) ∉ latticeBox (d - 1) n := by
            rw [hsub]; exact not_mem_latticeBox_shift (j := j) hj₀ (-1) (by decide)
          rw [ih (z + 1) _ hp, ih (z + 1) _ hm, add_zero]
      rw [hsum, mul_zero]

/-- `hittingProbStep d n z x` vanishes whenever `n < (x j).natAbs` for some coordinate `j`. -/
theorem hittingProbStep_eq_zero_of_lt (d n z : ℕ) {x : Fin (d - 1) → ℤ} {j : Fin (d - 1)}
    (hj : n < (x j).natAbs) : hittingProbStep d n z x = 0 :=
  hittingProbStep_eq_zero_of_not_mem_box d n z x
    (by rw [mem_latticeBox_iff]; push Not; exact ⟨j, hj⟩)

theorem summable_hittingProbStep_space (d n z : ℕ) :
    Summable (fun x : Fin (d - 1) → ℤ ↦ hittingProbStep d n z x) :=
  summable_of_ne_finset_zero (s := latticeBox (d - 1) n) fun x hx ↦
    hittingProbStep_eq_zero_of_not_mem_box d n z x hx

theorem hittingProbStep_neg (d : ℕ) :
    ∀ n z (x : Fin (d - 1) → ℤ), hittingProbStep d n z (-x) = hittingProbStep d n z x := by
  intro n; induction n with
  | zero => intro z x; cases z <;> simp
  | succ n ih =>
    intro z x; cases z with
    | zero => simp
    | succ z =>
      rw [hittingProbStep_succ_succ, hittingProbStep_succ_succ, ih (z + 2) x, ih z x]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show -x + Pi.single j 1 = -(x - Pi.single j 1) by abel,
        show -x - Pi.single j 1 = -(x + Pi.single j 1) by abel, ih, ih, add_comm]

private lemma hittingProbStep_marginal_rec {d : ℕ} (hd : 2 ≤ d) :
    (∑' x : Fin (d - 1) → ℤ, hittingProbStep d 0 0 x) = 1 ∧
    (∀ z, (∑' x : Fin (d - 1) → ℤ, hittingProbStep d 0 (z + 1) x) = 0) ∧
    (∀ n, (∑' x : Fin (d - 1) → ℤ, hittingProbStep d (n + 1) 0 x) = 0) ∧
    (∀ n z, (∑' x : Fin (d - 1) → ℤ, hittingProbStep d (n + 1) (z + 1) x) =
      ((1 / (d : ℝ)) / 2) *
        ((∑' x : Fin (d - 1) → ℤ, hittingProbStep d n (z + 2) x) +
          (∑' x : Fin (d - 1) → ℤ, hittingProbStep d n z x)) +
        (1 - 1 / (d : ℝ)) * (∑' x : Fin (d - 1) → ℤ, hittingProbStep d n (z + 1) x)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by simp [tsum_ite_eq], fun z ↦ by simp, fun n ↦ by simp, fun n z ↦ ?_⟩
  simp_rw [hittingProbStep_succ_succ]
  rw [tsum_mul_left]
  have hs1 := summable_hittingProbStep_space d n (z + 2)
  have hs2 := summable_hittingProbStep_space d n z
  have hsp : ∀ j : Fin (d - 1),
      Summable (fun x : Fin (d - 1) → ℤ ↦ hittingProbStep d n (z + 1) (x + Pi.single j 1)) :=
    fun j ↦ (summable_hittingProbStep_space d n (z + 1)).comp_injective
      (fun a b h ↦ by
        have h' := congrArg (· - (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)) h
        rwa [add_sub_cancel_right, add_sub_cancel_right] at h')
  have hsm : ∀ j : Fin (d - 1),
      Summable (fun x : Fin (d - 1) → ℤ ↦ hittingProbStep d n (z + 1) (x - Pi.single j 1)) :=
    fun j ↦ (summable_hittingProbStep_space d n (z + 1)).comp_injective
      (fun a b h ↦ by
        have h' := congrArg (· + (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)) h
        rwa [sub_add_cancel, sub_add_cancel] at h')
  have hssum : Summable (fun x : Fin (d - 1) → ℤ ↦
      ∑ j : Fin (d - 1), (hittingProbStep d n (z + 1) (x + Pi.single j 1) +
        hittingProbStep d n (z + 1) (x - Pi.single j 1))) :=
    summable_sum fun j _ ↦ (hsp j).add (hsm j)
  rw [(hs1.add hs2).tsum_add hssum, hs1.tsum_add hs2,
    Summable.tsum_finsetSum fun j _ ↦ (hsp j).add (hsm j)]
  have hcoord : ∑ j : Fin (d - 1), ∑' x : Fin (d - 1) → ℤ,
      (hittingProbStep d n (z + 1) (x + Pi.single j 1) +
        hittingProbStep d n (z + 1) (x - Pi.single j 1)) =
      2 * ((d - 1 : ℕ) : ℝ) * ∑' x : Fin (d - 1) → ℤ, hittingProbStep d n (z + 1) x := by
    have hterm : ∀ j : Fin (d - 1),
        ∑' x : Fin (d - 1) → ℤ, (hittingProbStep d n (z + 1) (x + Pi.single j 1) +
          hittingProbStep d n (z + 1) (x - Pi.single j 1)) =
        2 * ∑' x : Fin (d - 1) → ℤ, hittingProbStep d n (z + 1) x := fun j ↦ by
      have hp_eq : ∑' x : Fin (d - 1) → ℤ, hittingProbStep d n (z + 1) (x + Pi.single j 1) =
          ∑' x : Fin (d - 1) → ℤ, hittingProbStep d n (z + 1) x :=
        Eq.trans (tsum_congr fun _ ↦ rfl)
          ((Equiv.addRight (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)).tsum_eq
            (hittingProbStep d n (z + 1)))
      have hm_eq : ∑' x : Fin (d - 1) → ℤ, hittingProbStep d n (z + 1) (x - Pi.single j 1) =
          ∑' x : Fin (d - 1) → ℤ, hittingProbStep d n (z + 1) x :=
        Eq.trans (tsum_congr fun _ ↦ rfl)
          ((Equiv.subRight (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)).tsum_eq
            (hittingProbStep d n (z + 1)))
      rw [(hsp j).tsum_add (hsm j), hp_eq, hm_eq]
      ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hcoord, hdsub]
  field_simp [hd_pos.ne']

/-- Joint summability of `(n, x) ↦ hittingProbStep d n z x` (`d ≥ 2`). -/
theorem summable_hittingProbStep_prod {d : ℕ} (hd : 2 ≤ d) (z : ℕ) :
    Summable (fun p : ℕ × (Fin (d - 1) → ℤ) ↦ hittingProbStep d p.1 z p.2) := by
  obtain ⟨h00, h0s, hs0, hrec⟩ := hittingProbStep_marginal_rec hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm := (tsum_lazyHitRec_eq_one
    (M := fun n z' ↦ ∑' x : Fin (d - 1) → ℤ, hittingProbStep d n z' x)
    (p := 1 / (d : ℝ)) (by positivity)
    (by rw [div_le_one hd_pos]; exact_mod_cast (by omega : 1 ≤ d)) h00 h0s hs0 hrec z).1
  exact (summable_prod_of_nonneg (fun p ↦ hittingProbStep_nonneg d p.1 z p.2)).mpr
    ⟨fun n ↦ summable_hittingProbStep_space d n z, hm⟩

/-- The discrete half-space Poisson kernel `P_d(z, x) := ∑' n, hittingProbStep d n z x` for
a `d`-dimensional simple symmetric random walk (`d ≥ 2`). -/
noncomputable def halfSpacePoissonKernel (d z : ℕ) (x : Fin (d - 1) → ℤ) : ℝ :=
  ∑' n : ℕ, hittingProbStep d n z x

/-- Definitional expansion of `halfSpacePoissonKernel`. -/
theorem halfSpacePoissonKernel_def (d z : ℕ) (x : Fin (d - 1) → ℤ) :
    halfSpacePoissonKernel d z x = ∑' n : ℕ, hittingProbStep d n z x := (rfl)

theorem summable_hittingProbStep {d : ℕ} (hd : 2 ≤ d) (z : ℕ) (x : Fin (d - 1) → ℤ) :
    Summable (fun n : ℕ ↦ hittingProbStep d n z x) :=
  (summable_hittingProbStep_prod hd z).comp_injective (Prod.mk_left_injective x)

theorem halfSpacePoissonKernel_nonneg (d z : ℕ) (x : Fin (d - 1) → ℤ) :
    0 ≤ halfSpacePoissonKernel d z x :=
  tsum_nonneg fun n ↦ hittingProbStep_nonneg d n z x

theorem halfSpacePoissonKernel_neg (d z : ℕ) (x : Fin (d - 1) → ℤ) :
    halfSpacePoissonKernel d z (-x) = halfSpacePoissonKernel d z x := by
  rw [halfSpacePoissonKernel_def, halfSpacePoissonKernel_def]
  exact tsum_congr fun n ↦ hittingProbStep_neg d n z x

@[simp]
theorem halfSpacePoissonKernel_zero (d : ℕ) (x : Fin (d - 1) → ℤ) :
    halfSpacePoissonKernel d 0 x = if x = 0 then 1 else 0 := by
  rw [halfSpacePoissonKernel_def]
  have heq : (fun n : ℕ ↦ hittingProbStep d n 0 x) =
      fun n ↦ if n = 0 then (if x = 0 then (1 : ℝ) else 0) else 0 := funext fun n ↦ by
    cases n <;> simp
  rw [heq, tsum_ite_eq]

theorem summable_halfSpacePoissonKernel {d : ℕ} (hd : 2 ≤ d) (z : ℕ) :
    Summable (halfSpacePoissonKernel d z) :=
  (summable_hittingProbStep_prod hd z).prod_symm.prod

/-- Total mass of the discrete half-space Poisson kernel is `1` (`d ≥ 2`). -/
theorem tsum_halfSpacePoissonKernel {d : ℕ} (hd : 2 ≤ d) (z : ℕ) :
    ∑' x : Fin (d - 1) → ℤ, halfSpacePoissonKernel d z x = 1 := by
  obtain ⟨h00, h0s, hs0, hrec⟩ := hittingProbStep_marginal_rec hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm := (tsum_lazyHitRec_eq_one
    (M := fun n z' ↦ ∑' x : Fin (d - 1) → ℤ, hittingProbStep d n z' x)
    (p := 1 / (d : ℝ)) (by positivity)
    (by rw [div_le_one hd_pos]; exact_mod_cast (by omega : 1 ≤ d)) h00 h0s hs0 hrec z).2
  have hprod := summable_hittingProbStep_prod hd z
  calc
    ∑' x : Fin (d - 1) → ℤ, halfSpacePoissonKernel d z x
      = ∑' x : Fin (d - 1) → ℤ, ∑' n : ℕ, hittingProbStep d n z x := rfl
    _ = ∑' n : ℕ, ∑' x : Fin (d - 1) → ℤ, hittingProbStep d n z x :=
        Summable.tsum_comm' (f := fun n x ↦ hittingProbStep d n z x) hprod
          (fun n ↦ summable_hittingProbStep_space d n z)
          (fun x ↦ summable_hittingProbStep hd z x)
    _ = 1 := hm

/-- Discrete harmonicity of `halfSpacePoissonKernel d` on `z ≥ 1` (`d ≥ 2`). -/
theorem halfSpacePoissonKernel_harmonic {d : ℕ} (hd : 2 ≤ d) {z : ℕ} (hz : 1 ≤ z)
    (x : Fin (d - 1) → ℤ) :
    2 * (d : ℝ) * halfSpacePoissonKernel d z x =
      halfSpacePoissonKernel d (z + 1) x + halfSpacePoissonKernel d (z - 1) x +
        ∑ j : Fin (d - 1), (halfSpacePoissonKernel d z (x + Pi.single j 1) +
          halfSpacePoissonKernel d z (x - Pi.single j 1)) := by
  obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
  have hd_ne : (2 * (d : ℝ)) ≠ 0 := by positivity
  rw [show z'.succ - 1 = z' by omega, show z'.succ + 1 = z' + 2 by omega]
  rw [halfSpacePoissonKernel_def, (summable_hittingProbStep hd (z' + 1) x).tsum_eq_zero_add,
    hittingProbStep_zero_succ, zero_add]
  simp_rw [hittingProbStep_succ_succ]
  rw [tsum_mul_left]
  have hs1 := summable_hittingProbStep hd (z' + 2) x
  have hs2 := summable_hittingProbStep hd z' x
  have hsj : ∀ j : Fin (d - 1), Summable (fun n ↦
      hittingProbStep d n (z' + 1) (x + Pi.single j 1) +
        hittingProbStep d n (z' + 1) (x - Pi.single j 1)) := fun j ↦
    (summable_hittingProbStep hd (z' + 1) _).add (summable_hittingProbStep hd (z' + 1) _)
  rw [(hs1.add hs2).tsum_add (summable_sum fun j _ ↦ hsj j), hs1.tsum_add hs2,
    Summable.tsum_finsetSum fun j _ ↦ hsj j]
  simp_rw [show ∀ j : Fin (d - 1), ∑' n : ℕ, (hittingProbStep d n (z' + 1) (x + Pi.single j 1) +
      hittingProbStep d n (z' + 1) (x - Pi.single j 1)) =
      halfSpacePoissonKernel d (z' + 1) (x + Pi.single j 1) +
        halfSpacePoissonKernel d (z' + 1) (x - Pi.single j 1) from fun _ ↦
    (summable_hittingProbStep hd (z' + 1) _).tsum_add (summable_hittingProbStep hd (z' + 1) _)]
  rw [← halfSpacePoissonKernel_def, ← halfSpacePoissonKernel_def]
  field_simp [hd_ne]

/-- **Discrete Poisson integral representation**: every bounded function
`u : (Fin (d - 1) → ℤ) → ℕ → ℝ` that is discrete harmonic on `z ≥ 1` is uniquely represented as
the convolution of its boundary trace `u · 0` with `halfSpacePoissonKernel d`. -/
theorem discreteHarmonic_eq_tsum_halfSpacePoissonKernel {d : ℕ} (hd : 2 ≤ d)
    {u : (Fin (d - 1) → ℤ) → ℕ → ℝ} {M : ℝ} (hbd : ∀ x z, |u x z| ≤ M)
    (hharm : ∀ (x : Fin (d - 1) → ℤ) (z : ℕ),
      2 * (d : ℝ) * u x (z + 1) = u x (z + 2) + u x z +
        ∑ j : Fin (d - 1), (u (x + Pi.single j 1) (z + 1) + u (x - Pi.single j 1) (z + 1)))
    (x : Fin (d - 1) → ℤ) (z : ℕ) :
    Summable (fun w : Fin (d - 1) → ℤ ↦ halfSpacePoissonKernel d z w * u (x + w) 0) ∧
      u x z = ∑' w : Fin (d - 1) → ℤ, halfSpacePoissonKernel d z w * u (x + w) 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hjoint : Summable (fun p : ℕ × (Fin (d - 1) → ℤ) ↦
      hittingProbStep d p.1 z p.2 * u (x + p.2) 0) :=
    ((summable_hittingProbStep_prod hd z).mul_left M).of_norm_bounded fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hittingProbStep_nonneg d p.1 z p.2)]
      calc _ ≤ hittingProbStep d p.1 z p.2 * M :=
            mul_le_mul_of_nonneg_left (hbd _ _) (hittingProbStep_nonneg _ _ _ _)
        _ = M * hittingProbStep d p.1 z p.2 := mul_comm _ _
  have hsum_w : Summable (fun w : Fin (d - 1) → ℤ ↦
      halfSpacePoissonKernel d z w * u (x + w) 0) :=
    ((summable_halfSpacePoissonKernel hd z).mul_left M).of_norm_bounded fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfSpacePoissonKernel_nonneg d z w)]
      calc _ ≤ halfSpacePoissonKernel d z w * M :=
            mul_le_mul_of_nonneg_left (hbd _ _) (halfSpacePoissonKernel_nonneg _ _ _)
        _ = M * halfSpacePoissonKernel d z w := mul_comm _ _
  refine ⟨hsum_w, ?_⟩
  let P_part : ℕ → (Fin (d - 1) → ℤ) → ℕ → ℝ := fun n y z' ↦
    ∑ k ∈ Finset.range (n + 1), ∑' w : Fin (d - 1) → ℤ, hittingProbStep d k z' w * u (y + w) 0
  let surv : ℕ → ℕ → ℝ := fun n z' ↦
    1 - ∑ k ∈ Finset.range (n + 1), ∑' w : Fin (d - 1) → ℤ, hittingProbStep d k z' w
  have hrem_bd : ∀ n : ℕ, ∀ y z', |u y z' - P_part n y z'| ≤ M * surv n z' := by
    intro n; induction n with
    | zero =>
      intro y z'; cases z' with
      | zero => simp [P_part, surv, tsum_ite_eq]
      | succ z' => simp [P_part, surv, hbd y (z' + 1)]
    | succ n ih =>
      intro y z'; cases z' with
      | zero =>
        have h1 : P_part (n + 1) y 0 = u y 0 := by
          dsimp [P_part]; rw [Finset.sum_range_succ']; simp [tsum_ite_eq]
        have h2 : surv (n + 1) 0 = 0 := by
          dsimp [surv]; rw [Finset.sum_range_succ']; simp [tsum_ite_eq]
        rw [h1, h2, sub_self, abs_zero, mul_zero]
      | succ z' =>
        have hpart_rec : P_part (n + 1) y (z' + 1) = (1 / (2 * (d : ℝ))) *
            (P_part n y (z' + 2) + P_part n y z' +
              ∑ j : Fin (d - 1), (P_part n (y - Pi.single j 1) (z' + 1) +
                P_part n (y + Pi.single j 1) (z' + 1))) := by
          dsimp [P_part]
          rw [Finset.sum_range_succ']
          simp only [hittingProbStep_zero_succ, zero_mul, tsum_zero, add_zero]
          have hk_step : ∀ k : ℕ,
              ∑' w : Fin (d - 1) → ℤ, hittingProbStep d (k + 1) (z' + 1) w * u (y + w) 0 =
                (1 / (2 * (d : ℝ))) *
                  ((∑' w, hittingProbStep d k (z' + 2) w * u (y + w) 0) +
                    (∑' w, hittingProbStep d k z' w * u (y + w) 0) +
                    ∑ j : Fin (d - 1),
                      ((∑' w, hittingProbStep d k (z' + 1) w * u (y - Pi.single j 1 + w) 0) +
                        (∑' w, hittingProbStep d k (z' + 1) w * u (y + Pi.single j 1 + w) 0))) := by
            intro k
            have hfs : ∀ (z'' : ℕ) (v : Fin (d - 1) → ℤ),
                Summable (fun w ↦ hittingProbStep d k z'' (w + v) * u (y + w) 0) := fun z'' v ↦
              summable_of_ne_finset_zero (s := (latticeBox (d - 1) k).map
                (Equiv.subRight v).toEmbedding) fun w hw ↦ by
                  have hnot : w + v ∉ latticeBox (d - 1) k := fun hmem ↦ hw <|
                    Finset.mem_map.mpr ⟨w + v, hmem, add_sub_cancel_right w v⟩
                  rw [hittingProbStep_eq_zero_of_not_mem_box d k z'' (w + v) hnot, zero_mul]
            have h1 := hfs (z' + 2) 0; simp only [add_zero] at h1
            have h2 := hfs z' 0; simp only [add_zero] at h2
            have hp : ∀ j : Fin (d - 1), Summable (fun w ↦
                hittingProbStep d k (z' + 1) (w + Pi.single j 1) * u (y + w) 0) :=
              fun j ↦ hfs (z' + 1) (Pi.single j 1)
            have hm : ∀ j : Fin (d - 1), Summable (fun w ↦
                hittingProbStep d k (z' + 1) (w - Pi.single j 1) * u (y + w) 0) := fun j ↦ by
              simpa [sub_eq_add_neg] using hfs (z' + 1) (-Pi.single j 1)
            have heq : (fun w ↦ hittingProbStep d (k + 1) (z' + 1) w * u (y + w) 0) =
                fun w ↦ (1 / (2 * (d : ℝ))) *
                  (hittingProbStep d k (z' + 2) w * u (y + w) 0 +
                    hittingProbStep d k z' w * u (y + w) 0 +
                    ∑ j : Fin (d - 1),
                      (hittingProbStep d k (z' + 1) (w + Pi.single j 1) * u (y + w) 0 +
                        hittingProbStep d k (z' + 1) (w - Pi.single j 1) * u (y + w) 0)) :=
              funext fun w ↦ by
                rw [hittingProbStep_succ_succ, mul_assoc]
                congr 1
                rw [add_mul, add_mul, Finset.sum_mul]
                congr 1; exact Finset.sum_congr rfl fun j _ ↦ add_mul _ _ _
            rw [heq, tsum_mul_left,
              (h1.add h2).tsum_add (summable_sum fun j _ ↦ (hp j).add (hm j)),
              h1.tsum_add h2, Summable.tsum_finsetSum fun j _ ↦ (hp j).add (hm j)]
            congr 2
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(hp j).tsum_add (hm j)]
            have ha1 : ∑' w, hittingProbStep d k (z' + 1) (w + Pi.single j 1) * u (y + w) 0 =
                ∑' w, hittingProbStep d k (z' + 1) w * u (y - Pi.single j 1 + w) 0 := by
              refine Eq.trans ?_ ((Equiv.addRight (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)).tsum_eq
                (fun w ↦ hittingProbStep d k (z' + 1) w * u (y - Pi.single j 1 + w) 0))
              exact tsum_congr fun w ↦ by
                change hittingProbStep d k (z' + 1) (w + Pi.single j 1) * u (y + w) 0 =
                  hittingProbStep d k (z' + 1) (w + Pi.single j 1) *
                    u (y - Pi.single j 1 + (w + Pi.single j 1)) 0
                rw [show y - Pi.single j 1 + (w + Pi.single j 1) = y + w by abel]
            have ha2 : ∑' w, hittingProbStep d k (z' + 1) (w - Pi.single j 1) * u (y + w) 0 =
                ∑' w, hittingProbStep d k (z' + 1) w * u (y + Pi.single j 1 + w) 0 := by
              refine Eq.trans ?_ ((Equiv.subRight (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)).tsum_eq
                (fun w ↦ hittingProbStep d k (z' + 1) w * u (y + Pi.single j 1 + w) 0))
              exact tsum_congr fun w ↦ by
                change hittingProbStep d k (z' + 1) (w - Pi.single j 1) * u (y + w) 0 =
                  hittingProbStep d k (z' + 1) (w - Pi.single j 1) *
                    u (y + Pi.single j 1 + (w - Pi.single j 1)) 0
                rw [show y + Pi.single j 1 + (w - Pi.single j 1) = y + w by abel]
            rw [ha1, ha2]
          simp_rw [hk_step]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 2
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
        have hsurv_rec : surv (n + 1) (z' + 1) = (1 / (2 * (d : ℝ))) *
            (surv n (z' + 2) + surv n z' +
              ∑ _j : Fin (d - 1), (surv n (z' + 1) + surv n (z' + 1))) := by
          obtain ⟨_, _, _, hmr⟩ := hittingProbStep_marginal_rec hd
          dsimp [surv]
          rw [Finset.sum_range_succ']
          simp only [hittingProbStep_zero_succ, tsum_zero, add_zero]
          simp_rw [hmr _ z']
          have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdsub]
          field_simp [hd_pos.ne']; ring
        have hu_rec : u y (z' + 1) = (1 / (2 * (d : ℝ))) *
            (u y (z' + 2) + u y z' +
              ∑ j : Fin (d - 1), (u (y - Pi.single j 1) (z' + 1) +
                u (y + Pi.single j 1) (z' + 1))) := by
          have hh := hharm y z'
          have hcomm : ∑ j : Fin (d - 1), (u (y + Pi.single j 1) (z' + 1) +
              u (y - Pi.single j 1) (z' + 1)) =
            ∑ j : Fin (d - 1), (u (y - Pi.single j 1) (z' + 1) +
              u (y + Pi.single j 1) (z' + 1)) :=
            Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
          rw [hcomm] at hh
          field_simp [h2d_pos.ne']; linarith
        have hdiff : u y (z' + 1) - P_part (n + 1) y (z' + 1) = (1 / (2 * (d : ℝ))) *
            ((u y (z' + 2) - P_part n y (z' + 2)) + (u y z' - P_part n y z') +
              ∑ j : Fin (d - 1), ((u (y - Pi.single j 1) (z' + 1) -
                  P_part n (y - Pi.single j 1) (z' + 1)) +
                (u (y + Pi.single j 1) (z' + 1) - P_part n (y + Pi.single j 1) (z' + 1)))) := by
          rw [hu_rec, hpart_rec, ← mul_sub]
          congr 1
          rw [show ∀ a b c d' e f : ℝ, (a + b + c) - (d' + e + f) = (a - d') + (b - e) + (c - f)
            from fun _ _ _ _ _ _ ↦ by ring, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
        calc
          _ ≤ (1 / (2 * (d : ℝ))) * (|u y (z' + 2) - P_part n y (z' + 2)| +
                |u y z' - P_part n y z'| +
                ∑ j : Fin (d - 1), (|u (y - Pi.single j 1) (z' + 1) -
                    P_part n (y - Pi.single j 1) (z' + 1)| +
                  |u (y + Pi.single j 1) (z' + 1) - P_part n (y + Pi.single j 1) (z' + 1)|)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _)
          _ ≤ (1 / (2 * (d : ℝ))) * (M * surv n (z' + 2) + M * surv n z' +
                ∑ _j : Fin (d - 1), (M * surv n (z' + 1) + M * surv n (z' + 1))) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (add_le_add (ih _ _) (ih _ _))
                  (Finset.sum_le_sum fun _ _ ↦ add_le_add (ih _ _) (ih _ _))) (by positivity)
          _ = M * surv (n + 1) (z' + 1) := by
              rw [hsurv_rec]; simp_rw [← mul_add, ← Finset.mul_sum]; ring
  have hsurv_lim : Tendsto (fun n : ℕ ↦ surv n z) atTop (nhds 0) := by
    obtain ⟨h00, h0s, hs0, hrec⟩ := hittingProbStep_marginal_rec hd
    obtain ⟨hm_s, hm_t⟩ := tsum_lazyHitRec_eq_one
      (M := fun n z' ↦ ∑' w : Fin (d - 1) → ℤ, hittingProbStep d n z' w)
      (p := 1 / (d : ℝ)) (by positivity)
      (by rw [div_le_one hd_pos]; exact_mod_cast (by omega : 1 ≤ d)) h00 h0s hs0 hrec z
    have hlim := hm_s.hasSum.tendsto_sum_nat
    rw [hm_t] at hlim
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at hsub
    exact hsub
  have hP_to_u : Tendsto (fun n : ℕ ↦ P_part n x z) atTop (nhds (u x z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hsurv_lim.const_mul M)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hrem_bd n x z
  have hP_to_tsum : Tendsto (fun n : ℕ ↦ P_part n x z) atTop
      (nhds (∑' w : Fin (d - 1) → ℤ, halfSpacePoissonKernel d z w * u (x + w) 0)) := by
    have houter : Summable (fun k : ℕ ↦ ∑' w : Fin (d - 1) → ℤ,
        hittingProbStep d k z w * u (x + w) 0) := hjoint.prod
    have hval : ∑' k : ℕ, ∑' w : Fin (d - 1) → ℤ, hittingProbStep d k z w * u (x + w) 0 =
        ∑' w : Fin (d - 1) → ℤ, halfSpacePoissonKernel d z w * u (x + w) 0 := by
      refine Eq.trans (Summable.tsum_comm' (f := fun k w ↦ hittingProbStep d k z w * u (x + w) 0)
        hjoint (fun k ↦ hjoint.prod_factor k) (fun w ↦ hjoint.prod_symm.prod_factor w)).symm ?_
      exact tsum_congr fun w ↦ by rw [halfSpacePoissonKernel_def, ← tsum_mul_right]
    rw [← hval]
    exact houter.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hP_to_u hP_to_tsum

/-- Semigroup (Chapman–Kolmogorov) property of `halfSpacePoissonKernel d` (`d ≥ 2`). -/
theorem halfSpacePoissonKernel_add {d : ℕ} (hd : 2 ≤ d) (z₁ z₂ : ℕ) (x : Fin (d - 1) → ℤ) :
    halfSpacePoissonKernel d (z₁ + z₂) x =
      ∑' w : Fin (d - 1) → ℤ, halfSpacePoissonKernel d z₁ w *
        halfSpacePoissonKernel d z₂ (x - w) := by
  let u : (Fin (d - 1) → ℤ) → ℕ → ℝ := fun y z ↦ halfSpacePoissonKernel d (z + z₂) y
  have hbd : ∀ y z, |u y z| ≤ 1 := fun y z ↦ by
    dsimp [u]
    rw [abs_of_nonneg (halfSpacePoissonKernel_nonneg d (z + z₂) y),
      ← tsum_halfSpacePoissonKernel hd (z + z₂)]
    exact (summable_halfSpacePoissonKernel hd (z + z₂)).le_tsum y
      fun _ _ ↦ halfSpacePoissonKernel_nonneg _ _ _
  have hharm : ∀ y z, 2 * (d : ℝ) * u y (z + 1) = u y (z + 2) + u y z +
      ∑ j : Fin (d - 1), (u (y + Pi.single j 1) (z + 1) + u (y - Pi.single j 1) (z + 1)) := by
    intro y z
    dsimp [u]
    have h := halfSpacePoissonKernel_harmonic hd (z := z + 1 + z₂) (by omega) y
    simpa only [show z + 1 + z₂ + 1 = z + 2 + z₂ by omega,
      show z + 1 + z₂ - 1 = z + z₂ by omega] using h
  have hrep := (discreteHarmonic_eq_tsum_halfSpacePoissonKernel hd hbd hharm x z₁).2
  dsimp [u] at hrep
  rw [hrep, zero_add, ← (Equiv.neg (Fin (d - 1) → ℤ)).tsum_eq
    (fun w ↦ halfSpacePoissonKernel d z₁ w * halfSpacePoissonKernel d z₂ (x + w))]
  exact tsum_congr fun w ↦ by
    simp only [Equiv.neg_apply, halfSpacePoissonKernel_neg, ← sub_eq_add_neg]

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete witness for `d = 2, z = 1`: 1-step hitting probability at the origin is `1 / 4`. -/
theorem hittingProbStep_two_one_one_zero : hittingProbStep 2 1 1 0 = 1 / 4 := by
  simp [hittingProbStep_succ_succ]
  norm_num

/-- Concrete boundary witness: `halfSpacePoissonKernel 2 0 0 = 1`. -/
theorem halfSpacePoissonKernel_two_zero_zero : halfSpacePoissonKernel 2 0 0 = 1 := by
  simp

/-- Positivity witness at `d = 2, z = 1`: `halfSpacePoissonKernel 2 1 0 ≥ 1 / 4 > 0`. -/
theorem halfSpacePoissonKernel_two_one_zero_pos : 0 < halfSpacePoissonKernel 2 1 0 := by
  have hle : hittingProbStep 2 1 1 0 ≤ halfSpacePoissonKernel 2 1 0 :=
    (summable_hittingProbStep (d := 2) (by omega) 1 0).le_tsum 1 fun n _ ↦
      hittingProbStep_nonneg 2 n 1 0
  linarith [hittingProbStep_two_one_one_zero]

/-- Negative witness showing the harmonicity hypothesis in
`discreteHarmonic_eq_tsum_halfSpacePoissonKernel` cannot be dropped: `u x z := if z = 1 then 1
else 0` is bounded with zero boundary trace `u · 0 = 0`, yet `u 0 1 = 1 ≠ 0`. -/
theorem not_poissonIntegral_of_nonHarmonic :
    let u : (Fin 1 → ℤ) → ℕ → ℝ := fun _ z ↦ if z = 1 then 1 else 0
    (∀ x z, |u x z| ≤ 1) ∧
      u 0 1 ≠ ∑' w : Fin 1 → ℤ, halfSpacePoissonKernel 2 1 w * u (0 + w) 0 := by
  intro u
  refine ⟨fun _ z ↦ by dsimp [u]; split_ifs <;> norm_num, ?_⟩
  simp [u]

end Witnesses

end PaperLib.ProbabilityTheory
