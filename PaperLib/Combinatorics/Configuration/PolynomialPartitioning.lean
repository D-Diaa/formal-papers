module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import PaperLib.Combinatorics.Configuration.BorsukUlam

/-!
# Discrete & Polynomial Ham Sandwich, Polynomial Partitioning, and Line–Cell Bounds

Derives the discrete Stone–Tukey ham sandwich theorem from the Borsuk–Ulam theorem
(`PaperLib.Configuration.borsuk_ulam`) via continuous odd ramp approximations, proves the
polynomial ham sandwich theorem via the Veronese embedding, establishes the Guth–Katz iterated
polynomial partitioning theorems in 2D and 3D, and proves the line–cell crossing bound in
arbitrary dimension $d$. All results are proved under standard Lean axioms.

## Main definitions

No new public definitions are introduced; all public declarations are theorems formulated in
standard Mathlib terms (`MvPolynomial`, `Finset`, `Fin`, `ℝ`).

## Main results

- `PaperLib.Configuration.discrete_ham_sandwich`: the discrete Stone–Tukey ham sandwich theorem
  for $M$ finite point sets in $\mathbb{R}^M$.
- `PaperLib.Configuration.polynomial_ham_sandwich`: the polynomial ham sandwich theorem for $k$
  finite point sets in $\mathbb{R}^d$ whenever $k + 1 \le \binom{D + d}{d}$.
- `PaperLib.Configuration.polynomial_partitioning_2d`: iterated polynomial partitioning in
  $\mathbb{R}^2$ into $2^r$ sign cells with total degree $\le 8 \cdot (2^r)^{1/2}$.
- `PaperLib.Configuration.polynomial_partitioning_3d`: iterated polynomial partitioning in
  $\mathbb{R}^3$ into $2^r$ sign cells with total degree $\le 16 \cdot (2^r)^{1/3}$.
- `PaperLib.Configuration.card_roots_on_line_le_totalDegree`: a multivariate polynomial not
  vanishing identically along a line has at most $\deg f$ roots on that line.
- `PaperLib.Configuration.card_signCells_met_by_line_le`: a line not contained in any zero locus
  $Z(f_i)$ meets at most $(\sum_i \deg f_i) + 1$ sign cells.

## References

- A. H. Stone and J. W. Tukey, *Generalized "sandwich" theorems*, Duke Math. J. **9** (1942),
  356–359.
- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. (2) **181** (2015), no. 1, 155–190.
- L. Guth, *Polynomial Methods in Combinatorics*, University Lecture Series, vol. 64,
  American Mathematical Society, Providence, RI, 2016.
-/

namespace PaperLib.Configuration

open Finset Filter Topology

/-! ### Part 1: Discrete Stone–Tukey Ham Sandwich Theorem -/

private noncomputable def oddRamp (ε t : ℝ) : ℝ := max (-1) (min 1 (t / ε))

private lemma oddRamp_continuous {ε : ℝ} : Continuous (oddRamp ε) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const ε))

private lemma oddRamp_neg (ε t : ℝ) : oddRamp ε (-t) = -oddRamp ε t := by
  unfold oddRamp
  rw [neg_div, min_def, max_def, min_def, max_def]
  split_ifs <;> linarith

private lemma oddRamp_ge_neg_one (ε t : ℝ) : -1 ≤ oddRamp ε t := le_max_left _ _

private lemma oddRamp_eq_one_of_le {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : oddRamp ε t = 1 := by
  unfold oddRamp
  have h1 : (1 : ℝ) ≤ t / ε := (one_le_div hε).mpr ht
  rw [min_eq_left h1, max_eq_right (by norm_num)]

public section

/-- The discrete Stone–Tukey ham sandwich theorem: for any $M$ finite point sets in $\mathbb{R}^M$,
there exists a nonzero affine linear functional $x \mapsto \sum_i a_i x_i + b$ with at most
$|S_k| / 2$ points of each $S_k$ strictly on each side. -/
theorem discrete_ham_sandwich {M : ℕ} (S : Fin M → Finset (Fin M → ℝ)) :
    ∃ (a : Fin M → ℝ) (b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ k : Fin M,
        ((S k).filter fun x ↦ 0 < (∑ i, a i * x i) + b).card ≤ (S k).card / 2 ∧
        ((S k).filter fun x ↦ (∑ i, a i * x i) + b < 0).card ≤ (S k).card / 2 := by
  classical
  let L : (Fin (M + 1) → ℝ) → (Fin M → ℝ) → ℝ :=
    fun w x ↦ (∑ i : Fin M, w i.castSucc * x i) + w (Fin.last M)
  have hL_cont : ∀ x, Continuous (fun w ↦ L w x) := fun x ↦
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i.castSucc).mul continuous_const).add
      (continuous_apply (Fin.last M))
  have hL_neg : ∀ w x, L (-w) x = -L w x := fun w x ↦ by
    simp only [L, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring
  let eps : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have heps_pos : ∀ m, 0 < eps m := fun m ↦ by positivity
  have hex_w : ∀ m : ℕ, ∃ w : Fin (M + 1) → ℝ,
      ‖w‖ = 1 ∧ ∀ k : Fin M, ∑ x ∈ S k, oddRamp (eps m) (L w x) = 0 := by
    intro m
    let F : (Fin (M + 1) → ℝ) → (Fin M → ℝ) := fun w k ↦ ∑ x ∈ S k, oddRamp (eps m) (L w x)
    have hF_cont : Continuous F := continuous_pi fun k ↦
      continuous_finsetSum _ fun x _ ↦ oddRamp_continuous.comp (hL_cont x)
    have hF_odd : ∀ w, ‖w‖ = 1 → F (-w) = -F w := fun w _ ↦ by
      ext k; simp only [F, Pi.neg_apply, hL_neg, oddRamp_neg, Finset.sum_neg_distrib]
    obtain ⟨w, hw_norm, hw0⟩ := borsuk_ulam hF_cont hF_odd
    exact ⟨w, hw_norm, fun k ↦ congrFun hw0 k⟩
  choose w hw_norm hw_zero using hex_w
  have hcomp : IsCompact (Metric.sphere (0 : Fin (M + 1) → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨w₀, hw₀_mem, φ, hφ_mono, hw_lim⟩ :=
    hcomp.tendsto_subseq (fun m ↦ by simpa [Metric.mem_sphere] using hw_norm m)
  have hw₀_norm : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere] using hw₀_mem
  have hpos_half : ∀ (u : Fin (M + 1) → ℝ) (v : ℕ → Fin (M + 1) → ℝ),
      Tendsto v atTop (𝓝 u) →
      (∀ m k, ∑ x ∈ S k, oddRamp (eps (φ m)) (L (v m) x) = 0) →
      ∀ k : Fin M, ((S k).filter fun x ↦ 0 < L u x).card ≤ (S k).card / 2 := by
    intro u v hv_lim hv_zero k
    let P := (S k).filter fun x ↦ 0 < L u x
    change P.card ≤ (S k).card / 2
    by_cases hP : P.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image P (fun x ↦ L u x) hP
      have hδ_pos : 0 < L u x₀ := (mem_filter.mp hx₀).2
      have hev_L : ∀ x ∈ P, ∀ᶠ m in atTop, L u x₀ / 2 < L (v m) x := fun x hx ↦ by
        have hlim : Tendsto (fun m ↦ L (v m) x) atTop (𝓝 (L u x)) :=
          (hL_cont x).continuousAt.tendsto.comp hv_lim
        exact hlim.eventually (Ioi_mem_nhds (by linarith [hmin x hx]))
      have hev_all : ∀ᶠ m in atTop, ∀ x ∈ P, L u x₀ / 2 < L (v m) x :=
        (Filter.eventually_all_finset P).mpr hev_L
      have hev_eps : ∀ᶠ m in atTop, eps (φ m) < L u x₀ / 2 := by
        have hlim : Tendsto (fun m ↦ eps (φ m)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        exact hlim.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨m, hmL, hmeps⟩ := (hev_all.and hev_eps).exists
      have hsum_eq : ∑ x ∈ S k, oddRamp (eps (φ m)) (L (v m) x) =
          (∑ x ∈ P, oddRamp (eps (φ m)) (L (v m) x)) +
          (∑ x ∈ S k \ P, oddRamp (eps (φ m)) (L (v m) x)) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (filter_subset _ _)]
      have hP_sum : ∑ x ∈ P, oddRamp (eps (φ m)) (L (v m) x) = (P.card : ℝ) := by
        calc ∑ x ∈ P, oddRamp (eps (φ m)) (L (v m) x)
            = ∑ _x ∈ P, (1 : ℝ) := Finset.sum_congr rfl fun x hx ↦
                oddRamp_eq_one_of_le (heps_pos _) (le_of_lt (lt_trans hmeps (hmL x hx)))
          _ = (P.card : ℝ) := by simp
      have hQ_sum : -((S k \ P).card : ℝ) ≤ ∑ x ∈ S k \ P, oddRamp (eps (φ m)) (L (v m) x) := by
        calc -((S k \ P).card : ℝ) = ∑ _x ∈ S k \ P, (-1 : ℝ) := by simp
          _ ≤ ∑ x ∈ S k \ P, oddRamp (eps (φ m)) (L (v m) x) :=
              Finset.sum_le_sum fun x _ ↦ oddRamp_ge_neg_one _ _
      have h0 := hv_zero m k
      rw [hsum_eq, hP_sum] at h0
      have hcard_le : (P.card : ℝ) ≤ ((S k \ P).card : ℝ) := by linarith
      have hcard_nat : P.card ≤ (S k \ P).card := by exact_mod_cast hcard_le
      have hsdiff : (S k \ P).card = (S k).card - P.card :=
        Finset.card_sdiff_of_subset (filter_subset _ _)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hP, card_empty]; exact Nat.zero_le _
  refine ⟨fun i ↦ w₀ i.castSucc, w₀ (Fin.last M), ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · by_contra hboth; push Not at hboth
    have hw0 : w₀ = 0 := by
      ext j; cases j using Fin.lastCases with
      | last => exact hboth.2
      | cast i => exact congrFun hboth.1 i
    rw [hw0, norm_zero] at hw₀_norm; norm_num at hw₀_norm
  · exact hpos_half w₀ (w ∘ φ) hw_lim (fun m k ↦ hw_zero (φ m) k) k
  · have hneg_lim : Tendsto (fun m ↦ -w (φ m)) atTop (𝓝 (-w₀)) := hw_lim.neg
    have hneg_zero : ∀ m k, ∑ x ∈ S k, oddRamp (eps (φ m)) (L (-w (φ m)) x) = 0 := fun m k ↦ by
      simp only [hL_neg, oddRamp_neg, Finset.sum_neg_distrib, hw_zero (φ m) k, neg_zero]
    have h := hpos_half (-w₀) (fun m ↦ -w (φ m)) hneg_lim hneg_zero k
    have hflt : ((S k).filter fun x ↦ 0 < L (-w₀) x) =
        ((S k).filter fun x ↦ (∑ i, w₀ i.castSucc * x i) + w₀ (Fin.last M) < 0) :=
      Finset.filter_congr fun x _ ↦ by simp only [hL_neg, L, Left.neg_pos_iff]
    rwa [hflt] at h

end

/-! ### Part 2: Polynomial Ham Sandwich Theorem via Veronese Embedding -/

private def monomExps (d D : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (D + 1)).filter fun g ↦ (∑ i, g i) ≤ D

private lemma mem_monomExps {d D : ℕ} {g : Fin d → ℕ} :
    g ∈ monomExps d D ↔ (∑ i, g i) ≤ D := by
  simp only [monomExps, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h i
  have hi : g i ≤ ∑ j, g j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  omega

private lemma card_monomExps (d D : ℕ) : (monomExps d D).card = Nat.choose (D + d) d := by
  induction d generalizing D with
  | zero =>
    have h1 : monomExps 0 D = {Fin.elim0} := by
      ext g; rw [mem_monomExps, mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ by simp⟩
    rw [h1, card_singleton, Nat.choose_zero_right]
  | succ d ihd =>
    induction D with
    | zero =>
      have h1 : monomExps (d + 1) 0 = {0} := by
        ext g; rw [mem_monomExps, mem_singleton]
        constructor
        · intro h; ext i
          have := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
          simp only [Pi.zero_apply]; omega
        · rintro rfl; simp
      rw [h1, card_singleton, zero_add, Nat.choose_self]
    | succ D ihD =>
      let Z := (monomExps (d + 1) (D + 1)).filter fun g ↦ g (Fin.last d) = 0
      let P := (monomExps (d + 1) (D + 1)).filter fun g ↦ g (Fin.last d) ≠ 0
      have hZ_eq : Z = (monomExps d (D + 1)).image (fun g : Fin d → ℕ ↦ Fin.snoc g 0) := by
        ext g; simp only [Z, mem_filter, mem_monomExps, mem_image]; constructor
        · rintro ⟨hsum, hlast⟩
          refine ⟨fun i ↦ g i.castSucc, ?_, ?_⟩
          · rw [Fin.sum_univ_castSucc, hlast, add_zero] at hsum; exact hsum
          · ext i; cases i using Fin.lastCases <;> simp [hlast]
        · rintro ⟨g', hg', rfl⟩
          refine ⟨?_, by simp⟩
          rw [Fin.sum_univ_castSucc]; simpa using hg'
      have hZ_card : Z.card = (monomExps d (D + 1)).card := by
        rw [hZ_eq, Finset.card_image_of_injective]
        intro g₁ g₂ h; ext i; have := congrFun h i.castSucc; simpa using this
      let inc : (Fin (d + 1) → ℕ) → (Fin (d + 1) → ℕ) :=
        fun g ↦ Function.update g (Fin.last d) (g (Fin.last d) + 1)
      have hP_eq : P = (monomExps (d + 1) D).image inc := by
        ext g; simp only [P, mem_filter, mem_monomExps, mem_image]; constructor
        · rintro ⟨hsum, hnz⟩
          let g' := Function.update g (Fin.last d) (g (Fin.last d) - 1)
          refine ⟨g', ?_, ?_⟩
          · have h1 : (∑ i, g' i) + 1 = ∑ i, g i := by
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              have hcast : ∀ i : Fin d, g' i.castSucc = g i.castSucc := fun i ↦ by
                simp [g', Fin.castSucc_ne_last]
              simp_rw [hcast]; simp only [g', Function.update_self]; omega
            omega
          · ext i; by_cases hi : i = Fin.last d
            · subst hi; simp only [inc, g', Function.update_self]; omega
            · simp [inc, g', hi]
        · rintro ⟨g', hg', rfl⟩
          refine ⟨?_, by simp [inc]⟩
          have h1 : ∑ i, inc g' i = (∑ i, g' i) + 1 := by
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            have hcast : ∀ i : Fin d, inc g' i.castSucc = g' i.castSucc := fun i ↦ by
              simp [inc, Fin.castSucc_ne_last]
            simp_rw [hcast]; simp only [inc, Function.update_self]; ring
          omega
      have hP_card : P.card = (monomExps (d + 1) D).card := by
        rw [hP_eq, Finset.card_image_of_injective]
        intro g₁ g₂ h; ext i; by_cases hi : i = Fin.last d
        · subst hi; have := congrFun h (Fin.last d); simp only [inc, Function.update_self] at this
          omega
        · have := congrFun h i; simpa [inc, hi] using this
      have hpart : (monomExps (d + 1) (D + 1)).card = Z.card + P.card :=
        (Finset.card_filter_add_card_filter_not _).symm
      rw [hpart, hZ_card, hP_card, ihd (D + 1), ihD]
      have h1 : D + 1 + (d + 1) = (D + d + 1) + 1 := by omega
      have h2 : D + 1 + d = D + d + 1 := by omega
      have h3 : D + (d + 1) = D + d + 1 := by omega
      rw [h1, h2, h3]; exact (Nat.choose_succ_succ (D + d + 1) d).symm

public section

/-- The polynomial ham sandwich theorem: for any $k$ finite point sets in $\mathbb{R}^d$ with
$k + 1 \le \binom{D + d}{d}$, there exists a nonzero polynomial
$f \in \mathbb{R}[X_0, \dots, X_{d-1}]$ of total degree at most $D$ strictly bisecting
every $S_j$. -/
theorem polynomial_ham_sandwich {d D k : ℕ} (hk : k + 1 ≤ Nat.choose (D + d) d)
    (S : Fin k → Finset (Fin d → ℝ)) :
    ∃ f : MvPolynomial (Fin d) ℝ, f ≠ 0 ∧ f.totalDegree ≤ D ∧
      ∀ j : Fin k,
        ((S j).filter fun x ↦ 0 < MvPolynomial.eval x f).card ≤ (S j).card / 2 ∧
        ((S j).filter fun x ↦ MvPolynomial.eval x f < 0).card ≤ (S j).card / 2 := by
  classical
  cases D with
  | zero =>
    rw [zero_add, Nat.choose_self] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨1, one_ne_zero, by simp, fun j ↦ j.elim0⟩
  | succ D' =>
    let E' : Finset (Fin d → ℕ) := (monomExps d (D' + 1)).erase 0
    have h0_mem : (0 : Fin d → ℕ) ∈ monomExps d (D' + 1) := mem_monomExps.mpr (by simp)
    have hE'_card : E'.card = Nat.choose (D' + 1 + d) d - 1 := by
      rw [Finset.card_erase_of_mem h0_mem, card_monomExps]
    let M := E'.card
    have hkM : k ≤ M := by omega
    let e : Fin M ≃ {g : Fin d → ℕ // g ∈ E'} := (Fintype.equivFinOfCardEq (by simp [M])).symm
    let ver : (Fin d → ℝ) → (Fin M → ℝ) := fun x m ↦ ∏ i : Fin d, (x i) ^ ((e m).1 i)
    have hver_inj : Function.Injective ver := by
      intro x y hxy; ext i
      let ei : Fin d → ℕ := Pi.single i 1
      have hei_mem : ei ∈ E' := by
        refine mem_erase.mpr ⟨fun h ↦ by have := congrFun h i; simp [ei] at this,
          mem_monomExps.mpr ?_⟩
        simp [ei]
      let m : Fin M := e.symm ⟨ei, hei_mem⟩
      have hm := congrFun hxy m
      have hem : (e m).1 = ei := by simp [m]
      simp only [ver, hem, ei] at hm
      have hprod : ∀ z : Fin d → ℝ, ∏ j : Fin d, z j ^ (Pi.single i 1 : Fin d → ℕ) j = z i :=
        fun z ↦ by
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact absurd (mem_univ i) h
      rwa [hprod x, hprod y] at hm
    let T : Fin M → Finset (Fin M → ℝ) := fun j ↦
      if hj : j.1 < k then (S ⟨j.1, hj⟩).image ver else ∅
    obtain ⟨a, b, hab, hbis⟩ := discrete_ham_sandwich T
    let toFinsupp : (Fin d → ℕ) → (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
    have htoFinsupp_inj : Function.Injective toFinsupp := Finsupp.equivFunOnFinite.symm.injective
    have htoFinsupp_zero : toFinsupp 0 = 0 := by ext i; simp [toFinsupp]
    let f : MvPolynomial (Fin d) ℝ :=
      MvPolynomial.C b + ∑ m : Fin M, MvPolynomial.monomial (toFinsupp (e m).1) (a m)
    have heval : ∀ x : Fin d → ℝ,
        MvPolynomial.eval x f = (∑ m : Fin M, a m * ver x m) + b := fun x ↦ by
      simp only [f, map_add, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_monomial]
      have hterm : ∀ m : Fin M,
          a m * (toFinsupp (e m).1).prod (fun i n ↦ x i ^ n) = a m * ver x m := fun m ↦ by
        congr 1; rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
      simp_rw [hterm]; ring
    have hf_ne : f ≠ 0 := by
      have hne0_all : ∀ m : Fin M, toFinsupp (e m).1 ≠ 0 := fun m h ↦
        (mem_erase.mp (e m).2).1 (htoFinsupp_inj (h.trans htoFinsupp_zero.symm))
      rcases hab with ha | hb
      · obtain ⟨m₀, hm₀⟩ : ∃ m₀, a m₀ ≠ 0 := Function.ne_iff.mp ha
        intro hf0
        have hcoeff : f.coeff (toFinsupp (e m₀).1) = a m₀ := by
          dsimp only [f]
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            MvPolynomial.coeff_C_of_ne_zero (hne0_all m₀), zero_add, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single m₀]
          · rw [MvPolynomial.coeff_monomial]; simp
          · intro m _ hm
            have hne : toFinsupp (e m).1 ≠ toFinsupp (e m₀).1 := fun h ↦
              hm (e.injective (Subtype.ext (htoFinsupp_inj h)))
            rw [MvPolynomial.coeff_monomial]; simp [hne]
          · intro h; exact absurd (mem_univ m₀) h
        rw [hf0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff; exact hm₀ hcoeff.symm
      · intro hf0
        have hcoeff : f.coeff 0 = b := by
          dsimp only [f]
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
            MvPolynomial.coeff_sum]
          simp only [↓reduceIte]
          have hsum0 : ∑ m : Fin M,
              (MvPolynomial.monomial (toFinsupp (e m).1) (a m)).coeff 0 = 0 :=
            Finset.sum_eq_zero fun m _ ↦ by
              rw [MvPolynomial.coeff_monomial]; simp [hne0_all m]
          rw [hsum0, add_zero]
        rw [hf0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff; exact hb hcoeff.symm
    have hf_deg : f.totalDegree ≤ D' + 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun m _ ↦ ?_)
      refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
      have hsum : (toFinsupp (e m).1).sum (fun _ n ↦ n) = ∑ i : Fin d, (e m).1 i := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl
      exact hsum.le.trans (mem_monomExps.mp (erase_subset _ _ (e m).2))
    refine ⟨f, hf_ne, hf_deg, fun j ↦ ?_⟩
    let jm : Fin M := ⟨j.1, lt_of_lt_of_le j.2 hkM⟩
    have hTj : T jm = (S j).image ver := by simp [T, jm, j.2]
    have hcard_img : ((S j).image ver).card = (S j).card :=
      Finset.card_image_of_injective _ hver_inj
    have ⟨hpos, hneg⟩ := hbis jm
    rw [hTj, hcard_img] at hpos hneg
    have hflt_pos : (((S j).image ver).filter fun y ↦ 0 < (∑ m, a m * y m) + b).card =
        ((S j).filter fun x ↦ 0 < MvPolynomial.eval x f).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hver_inj]
      exact congrArg Finset.card (Finset.filter_congr fun x _ ↦ by simp [heval x])
    have hflt_neg : (((S j).image ver).filter fun y ↦ (∑ m, a m * y m) + b < 0).card =
        ((S j).filter fun x ↦ MvPolynomial.eval x f < 0).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hver_inj]
      exact congrArg Finset.card (Finset.filter_congr fun x _ ↦ by simp [heval x])
    rw [← hflt_pos, ← hflt_neg]; exact ⟨hpos, hneg⟩

end

/-! ### Part 3: Iterated Polynomial Partitioning in 2D and 3D -/

private lemma iterated_polynomial_partitioning {d : ℕ} (r : ℕ) (D : ℕ → ℕ)
    (hD : ∀ t < r, 2 ^ t + 1 ≤ Nat.choose (D t + d) d) (S : Finset (Fin d → ℝ)) :
    ∃ F : Fin r → MvPolynomial (Fin d) ℝ,
      (∀ i : Fin r, F i ≠ 0) ∧
      (∀ i : Fin r, (F i).totalDegree ≤ D i.1) ∧
      ∀ ε : Fin r → Bool,
        (S.filter fun x ↦ ∀ i : Fin r,
          if ε i then 0 < MvPolynomial.eval x (F i)
          else MvPolynomial.eval x (F i) < 0).card ≤ S.card / 2 ^ r := by
  classical
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ ?_⟩
    simp [Finset.filter_true_of_mem]
  | succ r ih =>
    obtain ⟨F, hFne, hFdeg, hFcell⟩ := ih (fun t ht ↦ hD t (Nat.lt_succ_of_lt ht))
    let cell : (Fin r → Bool) → Finset (Fin d → ℝ) := fun ε ↦
      S.filter fun x ↦ ∀ i : Fin r,
        if ε i then 0 < MvPolynomial.eval x (F i) else MvPolynomial.eval x (F i) < 0
    let equivB : Fin (2 ^ r) ≃ (Fin r → Bool) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    obtain ⟨g, hgne, hgdeg, hgbis⟩ :=
      polynomial_ham_sandwich (hD r (Nat.lt_succ_self r)) (fun j ↦ cell (equivB j))
    let F' : Fin (r + 1) → MvPolynomial (Fin d) ℝ := Fin.snoc F g
    refine ⟨F', ?_, ?_, ?_⟩
    · intro i; cases i using Fin.lastCases with
      | last => simpa [F'] using hgne
      | cast j => simpa [F'] using hFne j
    · intro i; cases i using Fin.lastCases with
      | last => simpa [F'] using hgdeg
      | cast j => simpa [F'] using hFdeg j
    · intro ε
      let ε₀ : Fin r → Bool := fun j ↦ ε j.castSucc
      have hflt : (S.filter fun x ↦ ∀ i : Fin (r + 1),
          if ε i then 0 < MvPolynomial.eval x (F' i) else MvPolynomial.eval x (F' i) < 0) =
          (cell ε₀).filter (fun x ↦
            if ε (Fin.last r) then 0 < MvPolynomial.eval x g
            else MvPolynomial.eval x g < 0) := by
        ext x; simp only [cell, mem_filter, and_assoc, and_congr_right_iff]; intro _
        constructor
        · intro h
          exact ⟨fun j ↦ by simpa [F', ε₀] using h j.castSucc,
            by simpa [F'] using h (Fin.last r)⟩
        · rintro ⟨h1, h2⟩ i; cases i using Fin.lastCases with
          | last => simpa [F'] using h2
          | cast j => simpa [F'] using h1 j
      rw [hflt]
      have hhalf : ((cell ε₀).filter fun x ↦
          if ε (Fin.last r) then 0 < MvPolynomial.eval x g
          else MvPolynomial.eval x g < 0).card ≤ (cell ε₀).card / 2 := by
        have h := hgbis (equivB.symm ε₀)
        rw [Equiv.apply_symm_apply] at h
        cases hlast : ε (Fin.last r)
        · simpa using h.2
        · simpa using h.1
      calc _ ≤ (cell ε₀).card / 2 := hhalf
        _ ≤ (S.card / 2 ^ r) / 2 := Nat.div_le_div_right (hFcell ε₀)
        _ = S.card / 2 ^ (r + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]

public section

/-- Iterated polynomial partitioning in $\mathbb{R}^2$: for any finite point set
$S \subset \mathbb{R}^2$ and $r \in \mathbb{N}$, there exist $r$ nonzero polynomials
$F_0, \dots, F_{r-1}$ of total degree sum at most $8 \cdot (2^r)^{1/2}$ such that each of the
$2^r$ strict sign cells contains at most $|S| / 2^r$ points of $S$. -/
theorem polynomial_partitioning_2d (r : ℕ) (S : Finset (Fin 2 → ℝ)) :
    ∃ F : Fin r → MvPolynomial (Fin 2) ℝ,
      (∀ i : Fin r, F i ≠ 0) ∧
      ((∑ i : Fin r, (F i).totalDegree : ℕ) : ℝ) ≤ 8 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ∧
      ∀ ε : Fin r → Bool,
        (S.filter fun x ↦ ∀ i : Fin r,
          if ε i then 0 < MvPolynomial.eval x (F i)
          else MvPolynomial.eval x (F i) < 0).card ≤ S.card / 2 ^ r := by
  let D : ℕ → ℕ := fun t ↦ Nat.sqrt (2 * 2 ^ t)
  have hD : ∀ t < r, 2 ^ t + 1 ≤ Nat.choose (D t + 2) 2 := fun t _ ↦ by
    have hlt : 2 * 2 ^ t < (D t + 1) * (D t + 1) := Nat.lt_succ_sqrt (2 * 2 ^ t)
    have hch : Nat.choose (D t + 2) 2 = (D t + 2) * (D t + 1) / 2 := by
      rw [Nat.choose_two_right]; simp
    rw [hch]
    have hprod : 2 * (2 ^ t + 1) ≤ (D t + 2) * (D t + 1) := by
      have h1 : (D t + 2) * (D t + 1) = (D t + 1) * (D t + 1) + (D t + 1) := by ring
      omega
    omega
  obtain ⟨F, hFne, hFdeg, hFcell⟩ := iterated_polynomial_partitioning r D hD S
  refine ⟨F, hFne, ?_, hFcell⟩
  let q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
  have hq_pos : 0 < q := by positivity
  have hq_sq : q ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hq_gt : (7 : ℝ) / 5 < q := by
    have h1 : ((7 : ℝ) / 5) ^ 2 < q ^ 2 := by rw [hq_sq]; norm_num
    nlinarith
  have hq_lt : q < 2 := by
    have h1 : q ^ 2 < 2 ^ 2 := by rw [hq_sq]; norm_num
    nlinarith
  have hD_le : ∀ t : ℕ, (D t : ℝ) ≤ q * q ^ t := fun t ↦ by
    have hsq : (D t : ℝ) ^ 2 ≤ (q * q ^ t) ^ 2 := by
      have hnat : (D t) ^ 2 ≤ 2 * 2 ^ t := by
        simpa [sq] using Nat.sqrt_le (2 * 2 ^ t)
      have hcast : ((D t : ℝ) ^ 2) ≤ 2 * (2 : ℝ) ^ t := by exact_mod_cast hnat
      calc (D t : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ t := hcast
        _ = q ^ 2 * (q ^ 2) ^ t := by rw [hq_sq]
        _ = (q * q ^ t) ^ 2 := by ring
    nlinarith [show (0 : ℝ) ≤ D t by positivity, show (0 : ℝ) ≤ q * q ^ t by positivity]
  have hsum_le : ((∑ i : Fin r, (F i).totalDegree : ℕ) : ℝ) ≤ ∑ t ∈ range r, q * q ^ t := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun i _ ↦
      le_trans (Nat.cast_le.mpr (hFdeg i)) (hD_le i.1)
  have hgeom : ∑ t ∈ range r, q * q ^ t = q * ((q ^ r - 1) / (q - 1)) := by
    rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt (by linarith))]
  have hqr : q ^ r = ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hbound : q * ((q ^ r - 1) / (q - 1)) ≤ 8 * q ^ r := by
    have hqm1 : (2 : ℝ) / 5 < q - 1 := by linarith
    have hqr_nn : (0 : ℝ) ≤ q ^ r := by positivity
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith [hsum_le, hgeom, hbound, hqr]

/-- Iterated polynomial partitioning in $\mathbb{R}^3$: for any finite point set
$S \subset \mathbb{R}^3$ and $r \in \mathbb{N}$, there exist $r$ nonzero polynomials
$F_0, \dots, F_{r-1}$ of total degree sum at most $16 \cdot (2^r)^{1/3}$ such that each of the
$2^r$ strict sign cells contains at most $|S| / 2^r$ points of $S$. -/
theorem polynomial_partitioning_3d (r : ℕ) (S : Finset (Fin 3 → ℝ)) :
    ∃ F : Fin r → MvPolynomial (Fin 3) ℝ,
      (∀ i : Fin r, F i ≠ 0) ∧
      ((∑ i : Fin r, (F i).totalDegree : ℕ) : ℝ) ≤ 16 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ∧
      ∀ ε : Fin r → Bool,
        (S.filter fun x ↦ ∀ i : Fin r,
          if ε i then 0 < MvPolynomial.eval x (F i)
          else MvPolynomial.eval x (F i) < 0).card ≤ S.card / 2 ^ r := by
  let D : ℕ → ℕ := fun t ↦ Nat.floor ((6 * (2 ^ t : ℝ)) ^ ((1 : ℝ) / 3))
  have hD : ∀ t < r, 2 ^ t + 1 ≤ Nat.choose (D t + 3) 3 := fun t _ ↦ by
    have hlt_real : (6 * (2 ^ t : ℝ)) ^ ((1 : ℝ) / 3) < (D t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcube_real : 6 * (2 ^ t : ℝ) < ((D t : ℝ) + 1) ^ 3 := by
      have h1 : ((6 * (2 ^ t : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < ((D t : ℝ) + 1) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hlt_real (by positivity) (by norm_num)
      have h2 : ((6 * (2 ^ t : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 6 * (2 ^ t : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hcube_nat : 6 * 2 ^ t < (D t + 1) ^ 3 := by exact_mod_cast hcube_real
    have hch : Nat.choose (D t + 3) 3 = (D t + 3) * (D t + 2) * (D t + 1) / 6 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      simp [Nat.descFactorial_succ, Nat.factorial]; ring_nf
    rw [hch]
    have hprod : 6 * (2 ^ t + 1) ≤ (D t + 3) * (D t + 2) * (D t + 1) := by
      have h1 : (D t + 3) * (D t + 2) * (D t + 1) =
          (D t + 1) ^ 3 + 3 * (D t) ^ 2 + 8 * D t + 5 := by ring
      omega
    omega
  obtain ⟨F, hFne, hFdeg, hFcell⟩ := iterated_polynomial_partitioning r D hD S
  refine ⟨F, hFne, ?_, hFcell⟩
  let q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  let c : ℝ := (6 : ℝ) ^ ((1 : ℝ) / 3)
  have hq_pos : 0 < q := by positivity
  have hc_pos : 0 < c := by positivity
  have hq_cu : q ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hc_cu : c ^ 3 = 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  have hq_gt : (5 : ℝ) / 4 < q := by
    by_contra h; push Not at h
    have h1 : q ^ 3 ≤ ((5 : ℝ) / 4) ^ 3 := pow_le_pow_left₀ (le_of_lt hq_pos) h 3
    rw [hq_cu] at h1; norm_num at h1
  have hc_lt : c < 2 := by
    by_contra h; push Not at h
    have h1 : (2 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hc_cu] at h1; norm_num at h1
  have hD_le : ∀ t : ℕ, (D t : ℝ) ≤ c * q ^ t := fun t ↦ by
    calc (D t : ℝ) ≤ (6 * (2 ^ t : ℝ)) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
      _ = (6 : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ t) ^ ((1 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = c * q ^ t := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hsum_le : ((∑ i : Fin r, (F i).totalDegree : ℕ) : ℝ) ≤ ∑ t ∈ range r, c * q ^ t := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun i _ ↦
      le_trans (Nat.cast_le.mpr (hFdeg i)) (hD_le i.1)
  have hgeom : ∑ t ∈ range r, c * q ^ t = c * ((q ^ r - 1) / (q - 1)) := by
    rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt (by linarith))]
  have hqr : q ^ r = ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hbound : c * ((q ^ r - 1) / (q - 1)) ≤ 16 * q ^ r := by
    have hqm1 : (1 : ℝ) / 4 < q - 1 := by linarith
    have hqr_nn : (0 : ℝ) ≤ q ^ r := by positivity
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith [hsum_le, hgeom, hbound, hqr]

end

/-! ### Part 4: Line–Polynomial Root Bound and Line–Cell Crossing Bound -/

private noncomputable def restrictToLine {d : ℕ} (p v : Fin d → ℝ)
    (f : MvPolynomial (Fin d) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) f

private lemma eval_restrictToLine {d : ℕ} (p v : Fin d → ℝ) (f : MvPolynomial (Fin d) ℝ) (t : ℝ) :
    (restrictToLine p v f).eval t = MvPolynomial.eval (fun i ↦ p i + t * v i) f := by
  have hhom : (Polynomial.evalRingHom t).comp
      (MvPolynomial.aeval (fun i : Fin d ↦
        Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X)).toRingHom =
      MvPolynomial.eval (fun i ↦ p i + t * v i) := by
    apply MvPolynomial.ringHom_ext'
    · ext r; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, MvPolynomial.eval_C]
    · intro i; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, mul_comm]
  exact RingHom.congr_fun hhom f

private lemma natDegree_restrictToLine_le {d : ℕ} (p v : Fin d → ℝ)
    (f : MvPolynomial (Fin d) ℝ) : (restrictToLine p v f).natDegree ≤ f.totalDegree := by
  unfold restrictToLine
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul,
    mul_one]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Finsupp.prod]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (f := fun i ↦
      ((Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) ^ s i).natDegree)
      (g := fun i ↦ s i) fun i _ ↦ ?_) (MvPolynomial.le_totalDegree hs)
  refine le_trans (Polynomial.natDegree_pow_le) ?_
  have hlin : (Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  exact le_trans (Nat.mul_le_mul_left (s i) hlin) (by simp)

public section

/-- Any multivariate polynomial $f \in \mathbb{R}[X_0,\dots,X_{d-1}]$ that does not vanish
identically along the affine line $t \mapsto p + t v$ has at most $\deg f$ roots on that line. -/
theorem card_roots_on_line_le_totalDegree {d : ℕ} (f : MvPolynomial (Fin d) ℝ)
    (p v : Fin d → ℝ)
    (hnot : ∃ t : ℝ, MvPolynomial.eval (fun i ↦ p i + t * v i) f ≠ 0) :
    ∀ T : Finset ℝ,
      (∀ t ∈ T, MvPolynomial.eval (fun i ↦ p i + t * v i) f = 0) →
      T.card ≤ f.totalDegree := by
  classical
  intro T hT
  let g := restrictToLine p v f
  have hg_ne : g ≠ 0 := by
    obtain ⟨t, ht⟩ := hnot; intro hg0
    have := eval_restrictToLine p v f t
    rw [show restrictToLine p v f = g from rfl, hg0, Polynomial.eval_zero] at this
    exact ht this.symm
  have hsub : T ⊆ g.roots.toFinset := fun t ht ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def,
      eval_restrictToLine]
    exact hT t ht
  calc T.card ≤ g.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
    _ ≤ g.natDegree := Polynomial.card_roots' g
    _ ≤ f.totalDegree := natDegree_restrictToLine_le p v f

/-- Line–cell crossing bound: any affine line $t \mapsto p + t v$ not contained in any zero locus
$Z(F_i)$ meets at most $(\sum_i \deg F_i) + 1$ strict sign cells of $(F_0, \dots, F_{r-1})$. -/
theorem card_signCells_met_by_line_le {d r : ℕ} (F : Fin r → MvPolynomial (Fin d) ℝ)
    (p v : Fin d → ℝ)
    (hnot : ∀ i : Fin r, ∃ t : ℝ, MvPolynomial.eval (fun j ↦ p j + t * v j) (F i) ≠ 0)
    (E : Finset (Fin r → Bool))
    (hE : ∀ ε ∈ E, ∃ t : ℝ, ∀ i : Fin r,
      if ε i then 0 < MvPolynomial.eval (fun j ↦ p j + t * v j) (F i)
      else MvPolynomial.eval (fun j ↦ p j + t * v j) (F i) < 0) :
    E.card ≤ (∑ i : Fin r, (F i).totalDegree) + 1 := by
  classical
  let γ : ℝ → (Fin d → ℝ) := fun t j ↦ p j + t * v j
  let cellPred : (Fin r → Bool) → ℝ → Prop := fun ε t ↦
    ∀ i : Fin r, if ε i then 0 < MvPolynomial.eval (γ t) (F i)
      else MvPolynomial.eval (γ t) (F i) < 0
  by_cases hE0 : E.card = 0
  · rw [hE0]; exact Nat.zero_le _
  let witness : (Fin r → Bool) → ℝ := fun ε ↦
    if h : ∃ t : ℝ, cellPred ε t then Classical.choose h else 0
  have hwit_spec : ∀ ε ∈ E, cellPred ε (witness ε) := fun ε hε ↦ by
    have hex : ∃ t : ℝ, cellPred ε t := hE ε hε
    simp only [witness, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hwit_inj : Set.InjOn witness (E : Set (Fin r → Bool)) := fun ε₁ hε₁ ε₂ hε₂ heq ↦ by
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, ε₁ i ≠ ε₂ i := Function.ne_iff.mp hne
    have h1 := hwit_spec ε₁ hε₁ i
    have h2 := hwit_spec ε₂ hε₂ i
    rw [heq] at h1
    cases hε1 : ε₁ i <;> cases hε2 : ε₂ i <;> simp_all <;> linarith
  let T : Finset ℝ := E.image witness
  have hT_card : T.card = E.card := Finset.card_image_of_injOn hwit_inj
  let m := T.card
  let s : Fin m ↪o ℝ := T.orderEmbOfFin rfl
  have hs_cell : ∀ k : Fin m, ∃ ε ∈ E, witness ε = s k := fun k ↦
    mem_image.mp (Finset.orderEmbOfFin_mem T rfl k)
  let εOf : Fin m → (Fin r → Bool) := fun k ↦ Classical.choose (hs_cell k)
  have hεOf_mem : ∀ k, εOf k ∈ E := fun k ↦ (Classical.choose_spec (hs_cell k)).1
  have hεOf_wit : ∀ k, witness (εOf k) = s k := fun k ↦ (Classical.choose_spec (hs_cell k)).2
  have hex_root : ∀ k : Fin (m - 1),
      ∃ z : ℝ, s ⟨k.1, by omega⟩ < z ∧ z < s ⟨k.1 + 1, by omega⟩ ∧
        ∃ i : Fin r, MvPolynomial.eval (γ z) (F i) = 0 := by
    intro k
    let k₁ : Fin m := ⟨k.1, by omega⟩
    let k₂ : Fin m := ⟨k.1 + 1, by omega⟩
    have hlt : s k₁ < s k₂ := s.strictMono (by change k.1 < k.1 + 1; omega)
    have hne : εOf k₁ ≠ εOf k₂ := fun heq ↦ ne_of_lt hlt (by rw [← hεOf_wit k₁, ← hεOf_wit k₂, heq])
    obtain ⟨i, hi⟩ : ∃ i, εOf k₁ i ≠ εOf k₂ i := Function.ne_iff.mp hne
    have h1 := hwit_spec (εOf k₁) (hεOf_mem k₁) i
    have h2 := hwit_spec (εOf k₂) (hεOf_mem k₂) i
    rw [hεOf_wit k₁] at h1; rw [hεOf_wit k₂] at h2
    let g := restrictToLine p v (F i)
    have hg_cont : ContinuousOn (fun t ↦ g.eval t) (Set.Icc (s k₁) (s k₂)) :=
      g.continuous.continuousOn
    have h0_mem : 0 ∈ Set.Ioo (g.eval (s k₁)) (g.eval (s k₂)) ∨
        0 ∈ Set.Ioo (g.eval (s k₂)) (g.eval (s k₁)) := by
      simp only [Set.mem_Ioo, g, eval_restrictToLine]
      cases hε1 : εOf k₁ i <;> cases hε2 : εOf k₂ i <;> simp_all [γ]
    rcases h0_mem with h0 | h0
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo (le_of_lt hlt) hg_cont h0
      exact ⟨z, hz.1, hz.2, i, by simpa [g, eval_restrictToLine] using hgz⟩
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo' (le_of_lt hlt) hg_cont h0
      exact ⟨z, hz.1, hz.2, i, by simpa [g, eval_restrictToLine] using hgz⟩
  let z : Fin (m - 1) → ℝ := fun k ↦ Classical.choose (hex_root k)
  have hz_lt : ∀ k : Fin (m - 1), s ⟨k.1, by omega⟩ < z k ∧ z k < s ⟨k.1 + 1, by omega⟩ :=
    fun k ↦ ⟨(Classical.choose_spec (hex_root k)).1, (Classical.choose_spec (hex_root k)).2.1⟩
  have hz_root : ∀ k : Fin (m - 1), ∃ i : Fin r, MvPolynomial.eval (γ (z k)) (F i) = 0 :=
    fun k ↦ (Classical.choose_spec (hex_root k)).2.2
  have hz_inj : Function.Injective z := fun k₁ k₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := (hz_lt k₁).2; have h2 := (hz_lt k₂).1
      have h3 : s ⟨k₁.1 + 1, by omega⟩ ≤ s ⟨k₂.1, by omega⟩ :=
        s.monotone (by change k₁.1 + 1 ≤ k₂.1; omega)
      linarith
    · have h1 := (hz_lt k₂).2; have h2 := (hz_lt k₁).1
      have h3 : s ⟨k₂.1 + 1, by omega⟩ ≤ s ⟨k₁.1, by omega⟩ :=
        s.monotone (by change k₂.1 + 1 ≤ k₁.1; omega)
      linarith
  let Z : Finset ℝ := Finset.univ.image z
  have hZ_card : Z.card = m - 1 := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
  have hZ_sub : Z ⊆ Finset.univ.biUnion fun i : Fin r ↦
      Z.filter fun t ↦ MvPolynomial.eval (γ t) (F i) = 0 := by
    intro t ht; rcases mem_image.mp ht with ⟨k, _, rfl⟩
    obtain ⟨i, hi⟩ := hz_root k
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨ht, hi⟩⟩
  have hZ_le : Z.card ≤ ∑ i : Fin r, (F i).totalDegree := by
    calc Z.card ≤ (Finset.univ.biUnion fun i : Fin r ↦
            Z.filter fun t ↦ MvPolynomial.eval (γ t) (F i) = 0).card := Finset.card_le_card hZ_sub
      _ ≤ ∑ i : Fin r, (Z.filter fun t ↦ MvPolynomial.eval (γ t) (F i) = 0).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i : Fin r, (F i).totalDegree := Finset.sum_le_sum fun i _ ↦
          card_roots_on_line_le_totalDegree (F i) p v (hnot i) _ (fun t ht ↦ (mem_filter.mp ht).2)
  omega

end

end PaperLib.Configuration
