module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lattice Ball Metric Entropy, Torus Line Uniformity, and Progression Alteration

Discrete geometry and probabilistic alteration machinery for thin-annulus constructions of
three-term progression-free subsets of $\{1, \dots, N\}$, following M. Elkin (2011), *An improved
construction of progression-free sets*, Israel J. Math. 184, 93--128, and B. Green and J. Wolf
(2010), *A note on Elkin's improvement of Behrend's construction*, in *Additive Number Theory:
Festschrift in Honor of Melvyn B. Nathanson*, Springer, New York, pp. 141--144.

## Overview

Elkin's thickening of Behrend's sphere into a thin Euclidean annulus of width $W$ permits only
short three-term progressions whose endpoints lie within squared distance $O(W)$. Green and Wolf
pass from $\mathbb{R}^d$ to $\{1, \dots, N\}$ by winding affine lines $n \mapsto (n \theta + \psi)$
modulo a prime $p$ across $\{0, \dots, p - 1\}^d$ and pruning surviving progressions:
1. **Chernoff metric entropy of integer balls** (`intBall`): using $\prod_j \sum_{z_j} e^{-t z_j^2}$
   at $t = d / (2 R^2)$ with cubic Taylor lower bounds and telescoping series, `#(intBall d R)` is
   at most $(10 R / \sqrt{d})^d$ for $d \ge 1$ and $R \ge \sqrt{d}$.
2. **Prime-modulus Kronecker line uniformity** (`torusGrid`, `torusParamBox`, `torusLineEval`):
   single-step evaluation is uniform on $\{0, \dots, p - 1\}^d$, and for prime $p$ and distinct
   indices below $p$, two-point evaluation is a bijection onto $(\{0, \dots, p - 1\}^d)^2$.
3. **Half-modulus midpoint lifting**: when $2 H \le p$ and evaluations along $n_1 + n_3 = 2 n_2$
   lie in $\{0, \dots, H - 1\}^d$, modular midpoints lift without wrap-around to $\mathbb{N}^d$.
4. **Deterministic $3$-AP pruning and first-moment alteration** (`nontrivialAP3Pairs`,
   `pruneThreeAPs`, `torusPullback`): pruning progression-initiating elements yields a $3$-AP-free
   subset controlled in expectation over `torusParamBox p d`.

## Main results

- `mem_intBall_of_nonneg`, `card_intBall_le`, `card_close_nat_vecs_le`: integer ball metric entropy.
- `card_torusParamBox_eval_mem`, `card_torusParamBox_pair_mem`, `card_torusParamBox_pair_rel_le`:
  $1$-point and prime-modulus $2$-point torus line uniformity and fiber bounds.
- `torusLineEval_midpoint_of_lt_half`, `torusLineEval_parallelogram_of_lt_half`: half-modulus lift.
- `pruneThreeAPs_threeAPFree`, `card_le_card_pruneThreeAPs_add_badPairs`,
  `exists_threeAPFree_subset_of_midpoint_close`: $3$-AP pruning and Green--Wolf alteration.
-/

@[expose] public section

open scoped Finset

namespace Additive.ConvexShell.LatticeBallTorus

/-! ### 1. Integer Euclidean Balls and Chernoff Metric Entropy -/

/-- The closed Euclidean lattice ball $\{z \in \mathbb{Z}^d : \sum_j z_j^2 \le R^2\}$ inside the
bounding integer cube $[-\lceil R \rceil, \lceil R \rceil]^d$. -/
noncomputable def intBall (d : ℕ) (R : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦
    Finset.Icc (-(Nat.ceil R : ℤ)) (Nat.ceil R : ℤ)).filter fun z ↦
      ∑ j : Fin d, (z j : ℝ) ^ 2 ≤ R ^ 2

/-- For $R \ge 0$, an integer vector $z \in \mathbb{Z}^d$ belongs to `intBall d R` if and only if
its squared Euclidean norm is at most $R^2$. -/
@[scoped simp]
theorem mem_intBall_of_nonneg {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {z : Fin d → ℤ} :
    z ∈ intBall d R ↔ ∑ j : Fin d, (z j : ℝ) ^ 2 ≤ R ^ 2 := by
  simp only [intBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun hz ↦ hz.2, fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  have hzi_sq : (z i : ℝ) ^ 2 ≤ R ^ 2 :=
    le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j : ℝ)) (Finset.mem_univ i)) hsum
  have hR_le_ceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
  have hceil_nonneg : (0 : ℝ) ≤ (Nat.ceil R : ℝ) := le_trans hR hR_le_ceil
  have habs_real : |(z i : ℝ)| ≤ (Nat.ceil R : ℝ) := by
    have habs_sq : |(z i : ℝ)| ^ 2 ≤ (Nat.ceil R : ℝ) ^ 2 := by
      rw [sq_abs]
      nlinarith
    nlinarith [abs_nonneg (z i : ℝ)]
  have hlow_real : ((-(Nat.ceil R : ℤ) : ℤ) : ℝ) ≤ (z i : ℝ) := by
    have h1 : -(Nat.ceil R : ℝ) ≤ (z i : ℝ) := (abs_le.mp habs_real).1
    simpa using h1
  have hhigh_real : (z i : ℝ) ≤ (((Nat.ceil R : ℤ) : ℤ) : ℝ) := by
    have h2 : (z i : ℝ) ≤ (Nat.ceil R : ℝ) := (abs_le.mp habs_real).2
    simpa using h2
  exact ⟨Int.cast_le.mp hlow_real, Int.cast_le.mp hhigh_real⟩

/-- The origin belongs to `intBall d R` whenever $R \ge 0$. -/
theorem zero_mem_intBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) : (0 : Fin d → ℤ) ∈ intBall d R := by
  rw [mem_intBall_of_nonneg hR]
  simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero]
  exact sq_nonneg R

/-- For $R \ge 0$, `intBall d R` is nonempty. -/
theorem intBall_nonempty {d : ℕ} {R : ℝ} (hR : 0 ≤ R) : (intBall d R).Nonempty :=
  ⟨0, zero_mem_intBall hR⟩

/-- `intBall d R` is symmetric under negation $z \mapsto -z$. -/
theorem neg_mem_intBall {d : ℕ} {R : ℝ} {z : Fin d → ℤ} (hz : z ∈ intBall d R) :
    (-z) ∈ intBall d R := by
  simp only [intBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    Pi.neg_apply, Int.cast_neg, neg_sq] at hz ⊢
  refine ⟨fun j ↦ ?_, hz.2⟩
  have hzj := hz.1 j
  omega

/-- Monotonicity of `intBall d R` in the radius $R$ for $0 \le R_1 \le R_2$. -/
lemma intBall_mono {d : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    intBall d R₁ ⊆ intBall d R₂ := by
  intro z hz
  rw [mem_intBall_of_nonneg hR₁] at hz
  rw [mem_intBall_of_nonneg (le_trans hR₁ hR)]
  exact le_trans hz (by nlinarith)

/-- In dimension $0$, `intBall 0 R` has cardinality $1$ for every $R \ge 0$. -/
theorem card_intBall_zero_dim {R : ℝ} (hR : 0 ≤ R) : #(intBall 0 R) = 1 := by
  have heq : intBall 0 R = {0} := by
    ext z
    rw [mem_intBall_of_nonneg hR, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun j ↦ Fin.elim0 j, fun _ ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact sq_nonneg R
  rw [heq, Finset.card_singleton]

/-- At radius $0$ in dimension $2$, `intBall 2 0` consists solely of the origin and has size $1$. -/
theorem card_intBall_two_zero : #(intBall 2 0) = 1 := by
  have heq : intBall 2 0 = {0} := by
    ext z
    rw [mem_intBall_of_nonneg le_rfl, Finset.mem_singleton, Fin.sum_univ_two]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have h0 : (z 0 : ℝ) = 0 := by nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ)]
      have h1 : (z 1 : ℝ) = 0 := by nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ)]
      ext j
      fin_cases j
      · exact Int.cast_eq_zero.mp h0
      · exact Int.cast_eq_zero.mp h1
    · rw [hz]
      norm_num
  rw [heq, Finset.card_singleton]

private lemma exp_half_le_rational : Real.exp (1 / 2 : ℝ) ≤ 4096 / 2401 := by
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
    have hlin := Real.add_one_le_exp (-1 / 8 : ℝ)
    linarith
  have hpow : 2401 / 4096 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hp := pow_le_pow_left₀ (by norm_num) h1 4
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact hp
  have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

private lemma linear_le_cubic_taylor {x : ℝ} (hx : 0 ≤ x) :
    13 / 5 * x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
  have hmul : 0 ≤ (x + 5) * (x - 21 / 20) ^ 2 := mul_nonneg (by linarith) (sq_nonneg (x - 21 / 20))
  nlinarith

private lemma cubic_taylor_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h
  linarith

private lemma exp_neg_le_inv_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (cubic_taylor_le_exp hx)

private lemma sum_telescoping_Icc (B N' : ℕ) (hBN : B ≤ N') :
    ∑ k ∈ Finset.Icc (B + 1) N', ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / (B : ℝ) - 1 / (N' : ℝ) := by
  induction N', hBN using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  | succ m hm ih =>
      have hsplit : Finset.Icc (B + 1) (m + 1) = insert (m + 1) (Finset.Icc (B + 1) m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc (B + 1) m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      push_cast
      ring

private lemma sum_pos_nat_gauss_le {s : ℝ} (hs : 1 ≤ s) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, Real.exp (-((k : ℝ) ^ 2 / (2 * s ^ 2))) ≤ 23 / 13 * s + 48 / 79 := by
  set B : ℕ := Nat.ceil s
  have hs_nonneg : 0 ≤ s := le_trans zero_le_one hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hs_le_B : s ≤ (B : ℝ) := Nat.le_ceil s
  have hB_lt : (B : ℝ) < s + 1 := Nat.ceil_lt_add_one hs_nonneg
  have hB_pos : 1 ≤ B := Nat.ceil_pos.mpr hs_pos
  set N' : ℕ := M + B + 1
  have hMN' : M ≤ N' := by omega
  have hBN' : B ≤ N' := by omega
  have hsub_sum :
      ∑ k ∈ Finset.Icc 1 M, Real.exp (-((k : ℝ) ^ 2 / (2 * s ^ 2))) ≤
        ∑ k ∈ Finset.Icc 1 N', Real.exp (-((k : ℝ) ^ 2 / (2 * s ^ 2))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Real.exp_nonneg _)
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1, le_trans hk.2 hMN'⟩
  have hpart1 : Finset.Icc 1 N' = Finset.Icc 1 B ∪ Finset.Icc (B + 1) N' := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 B) (Finset.Icc (B + 1) N') :=
    Finset.disjoint_left.mpr fun _ hk1 hk2 ↦ by
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
  have hpart2 : Finset.Icc 1 B = insert B (Finset.Icc 1 (B - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem_B : B ∉ Finset.Icc 1 (B - 1) := fun h ↦ by
    simp only [Finset.mem_Icc] at h
    omega
  have hhead_le : ∑ k ∈ Finset.Icc 1 (B - 1), Real.exp (-((k : ℝ) ^ 2 / (2 * s ^ 2))) ≤ s := by
    have hle_one :
        ∑ k ∈ Finset.Icc 1 (B - 1), Real.exp (-((k : ℝ) ^ 2 / (2 * s ^ 2))) ≤
          ∑ _k ∈ Finset.Icc 1 (B - 1), (1 : ℝ) :=
      Finset.sum_le_sum fun k _ ↦
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at hle_one
    have hcard_eq : B - 1 + 1 - 1 = B - 1 := by omega
    rw [hcard_eq, Nat.cast_sub hB_pos, Nat.cast_one] at hle_one
    linarith
  have hmid_le : Real.exp (-((B : ℝ) ^ 2 / (2 * s ^ 2))) ≤ 48 / 79 := by
    have hx_ge : (1 / 2 : ℝ) ≤ (B : ℝ) ^ 2 / (2 * s ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hexp_mono : Real.exp (-((B : ℝ) ^ 2 / (2 * s ^ 2))) ≤ Real.exp (-(1 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hhalf := exp_neg_le_inv_cubic (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    norm_num at hhalf
    exact le_trans hexp_mono hhalf
  have htail_le :
      ∑ k ∈ Finset.Icc (B + 1) N', Real.exp (-((k : ℝ) ^ 2 / (2 * s ^ 2))) ≤ 10 / 13 * s := by
    have hterm :
        ∀ k ∈ Finset.Icc (B + 1) N',
          Real.exp (-((k : ℝ) ^ 2 / (2 * s ^ 2))) ≤
            (10 * s ^ 2 / 13) * ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      set x : ℝ := (k : ℝ) ^ 2 / (2 * s ^ 2)
      have hx_nonneg : 0 ≤ x := by positivity
      have h1 := exp_neg_le_inv_cubic hx_nonneg
      have h2 := linear_le_cubic_taylor hx_nonneg
      have hkk : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hkk_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      have hx_lower :
          13 / (10 * s ^ 2) * ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
        have hdiv : ((k : ℝ) * ((k : ℝ) - 1)) / (2 * s ^ 2) ≤ x :=
          div_le_div_of_nonneg_right hkk (by positivity)
        have hrew :
            13 / (10 * s ^ 2) * ((k : ℝ) * ((k : ℝ) - 1)) =
              13 / 5 * (((k : ℝ) * ((k : ℝ) - 1)) / (2 * s ^ 2)) := by ring
        rw [hrew]
        exact le_trans (mul_le_mul_of_nonneg_left hdiv (by norm_num)) h2
      have hinv :
          1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6) ≤
            1 / (13 / (10 * s ^ 2) * ((k : ℝ) * ((k : ℝ) - 1))) := by
        rw [one_div, one_div]
        exact inv_anti₀ (by positivity) hx_lower
      have hdiff_eq :
          1 / (13 / (10 * s ^ 2) * ((k : ℝ) * ((k : ℝ) - 1))) =
            (10 * s ^ 2 / 13) * ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        have hk0 : (k : ℝ) ≠ 0 := by linarith
        have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
        have hs0 : s ≠ 0 := ne_of_gt hs_pos
        field_simp
        ring
      rw [← hdiff_eq]
      exact le_trans h1 hinv
    have hsum_step := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, sum_telescoping_Icc B N' hBN'] at hsum_step
    have hN'_inv : 0 ≤ (1 : ℝ) / (N' : ℝ) := by positivity
    have hsub_inv : (1 : ℝ) / (B : ℝ) - 1 / (N' : ℝ) ≤ 1 / s :=
      le_trans (by linarith) (one_div_le_one_div_of_le hs_pos hs_le_B)
    have hprod_le :
        (10 * s ^ 2 / 13) * ((1 : ℝ) / (B : ℝ) - 1 / (N' : ℝ)) ≤ (10 * s ^ 2 / 13) * (1 / s) :=
      mul_le_mul_of_nonneg_left hsub_inv (by positivity)
    have hsimp_rhs : (10 * s ^ 2 / 13) * (1 / s) = 10 / 13 * s := by
      have hs0 : s ≠ 0 := ne_of_gt hs_pos
      field_simp
    rw [hsimp_rhs] at hprod_le
    exact le_trans hsum_step hprod_le
  rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_insert hnotmem_B] at hsub_sum
  linarith

private lemma sum_Icc_int_gauss_le {s : ℝ} (hs : 1 ≤ s) (M : ℕ) :
    ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-((z : ℝ) ^ 2 / (2 * s ^ 2))) ≤
      5909 / 1027 * s := by
  set posSet : Finset ℤ := (Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ))
  set negSet : Finset ℤ := (Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ))
  have hpart : Finset.Icc (-(M : ℤ)) (M : ℤ) = insert (0 : ℤ) (posSet ∪ negSet) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, posSet, negSet,
      Finset.mem_image]
    refine ⟨fun _ ↦ ?_, ?_⟩
    · rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · exact Or.inr (Or.inr ⟨z.natAbs, by omega, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨z.natAbs, by omega, by omega⟩)
    · rintro (rfl | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩)
      · omega
      · omega
      · omega
  have h0_notmem : (0 : ℤ) ∉ posSet ∪ negSet := by
    simp only [Finset.mem_union, posSet, negSet, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨_, _, _⟩ | ⟨_, _, _⟩)
    · omega
    · omega
  have hdisj : Disjoint posSet negSet := Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rcases Finset.mem_image.mp hz1 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨k₂, hk₂, heq⟩
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  rw [hpart, Finset.sum_insert h0_notmem, Finset.sum_union hdisj]
  have h0_val : Real.exp (-(((0 : ℤ) : ℝ) ^ 2 / (2 * s ^ 2))) = 1 := by norm_num
  have hpos_inj : Set.InjOn (fun k : ℕ ↦ (k : ℤ)) ↑(Finset.Icc 1 M) :=
    fun _ _ _ _ h ↦ Nat.cast_injective h
  have hneg_inj : Set.InjOn (fun k : ℕ ↦ -(k : ℤ)) ↑(Finset.Icc 1 M) :=
    fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.mp h)
  have hpos_eq :
      ∑ z ∈ posSet, Real.exp (-((z : ℝ) ^ 2 / (2 * s ^ 2))) =
        ∑ k ∈ Finset.Icc 1 M, Real.exp (-((k : ℝ) ^ 2 / (2 * s ^ 2))) := by
    rw [Finset.sum_image hpos_inj]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hneg_eq :
      ∑ z ∈ negSet, Real.exp (-((z : ℝ) ^ 2 / (2 * s ^ 2))) =
        ∑ k ∈ Finset.Icc 1 M, Real.exp (-((k : ℝ) ^ 2 / (2 * s ^ 2))) := by
    rw [Finset.sum_image hneg_inj]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h0_val, hpos_eq, hneg_eq]
  linarith [sum_pos_nat_gauss_le hs M]

/-- **Chernoff Metric Entropy of Integer Euclidean Balls**: for $d \ge 1$ and $R \ge \sqrt{d}$,
the number of integer lattice points in `intBall d R` satisfies
$\#(\mathrm{intBall}\,d\,R) \le (10 R / \sqrt{d})^d$. -/
theorem card_intBall_le {d : ℕ} {R : ℝ} (hd : 1 ≤ d) (hR : Real.sqrt (d : ℝ) ≤ R) :
    (#(intBall d R) : ℝ) ≤ (10 * R / Real.sqrt (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hR_pos : 0 < R := lt_of_lt_of_le hsqrt_pos hR
  set s : ℝ := R / Real.sqrt (d : ℝ)
  have hs_ge_one : 1 ≤ s := (one_le_div hsqrt_pos).mpr hR
  set M : ℕ := Nat.ceil R
  set box1 : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcard_le_sum :
      (#(intBall d R) : ℝ) ≤
        ∑ z ∈ intBall d R,
          Real.exp ((d : ℝ) / 2 - (∑ j : Fin d, (z j : ℝ) ^ 2) / (2 * s ^ 2)) := by
    have h1 : (#(intBall d R) : ℝ) = ∑ _z ∈ intBall d R, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_le_sum fun z hz ↦ Real.one_le_exp_iff.mpr ?_
    rw [mem_intBall_of_nonneg (le_of_lt hR_pos)] at hz
    have hs_sq : 2 * s ^ 2 = 2 * R ^ 2 / (d : ℝ) := by
      simp only [s, div_pow, Real.sq_sqrt (le_of_lt hd_pos)]
      ring
    have hdiv := div_le_div_of_nonneg_right hz (show (0 : ℝ) ≤ 2 * s ^ 2 by positivity)
    have hR_div : R ^ 2 / (2 * s ^ 2) = (d : ℝ) / 2 := by
      rw [hs_sq]
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      field_simp
    linarith
  have hsub_box : intBall d R ⊆ Fintype.piFinset (fun _ : Fin d ↦ box1) := Finset.filter_subset _ _
  have hsum_le_box := Finset.sum_le_sum_of_subset_of_nonneg hsub_box
    (fun z _ _ ↦ Real.exp_nonneg ((d : ℝ) / 2 - (∑ j : Fin d, (z j : ℝ) ^ 2) / (2 * s ^ 2)))
  have hfactor :
      ∑ z ∈ Fintype.piFinset (fun _ : Fin d ↦ box1),
        Real.exp ((d : ℝ) / 2 - (∑ j : Fin d, (z j : ℝ) ^ 2) / (2 * s ^ 2)) =
      (Real.exp (1 / 2 : ℝ) * ∑ w ∈ box1, Real.exp (-((w : ℝ) ^ 2 / (2 * s ^ 2)))) ^ d := by
    have hterm_eq :
        ∀ z : Fin d → ℤ,
          Real.exp ((d : ℝ) / 2 - (∑ j : Fin d, (z j : ℝ) ^ 2) / (2 * s ^ 2)) =
            ∏ j : Fin d, (Real.exp (1 / 2 : ℝ) * Real.exp (-((z j : ℝ) ^ 2 / (2 * s ^ 2)))) := by
      intro z
      rw [show ∏ j : Fin d, (Real.exp (1 / 2 : ℝ) * Real.exp (-((z j : ℝ) ^ 2 / (2 * s ^ 2)))) =
        Real.exp (∑ j : Fin d, (1 / 2 - (z j : ℝ) ^ 2 / (2 * s ^ 2))) by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Real.exp_add]
          ring_nf]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      ring
    simp_rw [hterm_eq]
    rw [← Finset.prod_univ_sum (fun _ : Fin d ↦ box1)
      (fun (_ : Fin d) (w : ℤ) ↦ Real.exp (1 / 2 : ℝ) * Real.exp (-((w : ℝ) ^ 2 / (2 * s ^ 2))))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  have h1d_le :
      Real.exp (1 / 2 : ℝ) * ∑ w ∈ box1, Real.exp (-((w : ℝ) ^ 2 / (2 * s ^ 2))) ≤
        10 * R / Real.sqrt (d : ℝ) := by
    have hgauss_nonneg : 0 ≤ ∑ w ∈ box1, Real.exp (-((w : ℝ) ^ 2 / (2 * s ^ 2))) :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hmul := mul_le_mul exp_half_le_rational (sum_Icc_int_gauss_le hs_ge_one M)
      hgauss_nonneg (by norm_num)
    have h10s : 10 * s = 10 * R / Real.sqrt (d : ℝ) := by
      simp only [s]
      ring
    nlinarith
  have hbase_nonneg := mul_nonneg (Real.exp_nonneg (1 / 2 : ℝ))
    (Finset.sum_nonneg fun w (_ : w ∈ box1) ↦ Real.exp_nonneg (-((w : ℝ) ^ 2 / (2 * s ^ 2))))
  exact le_trans hcard_le_sum
    (le_trans (hfactor ▸ hsum_le_box) (pow_le_pow_left₀ hbase_nonneg h1d_le d))

/-! ### 2. Discrete Torus Grid, Parameter Box, and Close Natural Vectors -/

/-- The discrete $d$-dimensional box $\{0, \dots, p - 1\}^d$ of natural-valued coordinate vectors
representing the discrete torus $(\mathbb{Z}/p\mathbb{Z})^d$. -/
def torusGrid (p d : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range p

/-- Membership in `torusGrid p d` means every coordinate is strictly less than $p$. -/
@[scoped simp]
theorem mem_torusGrid {p d : ℕ} {u : Fin d → ℕ} :
    u ∈ torusGrid p d ↔ ∀ j : Fin d, u j < p := by
  simp [torusGrid]

/-- `torusGrid p d` has exact cardinality $p^d$. -/
@[scoped simp]
theorem card_torusGrid (p d : ℕ) : #(torusGrid p d) = p ^ d := by
  simp [torusGrid]

/-- For $p \ge 1$, the zero vector belongs to `torusGrid p d`. -/
theorem zero_mem_torusGrid {p d : ℕ} (hp : 1 ≤ p) : (0 : Fin d → ℕ) ∈ torusGrid p d := by
  rw [mem_torusGrid]
  exact fun _ ↦ hp

/-- For $p \ge 1$, `torusGrid p d` is nonempty. -/
theorem torusGrid_nonempty {p d : ℕ} (hp : 1 ≤ p) : (torusGrid p d).Nonempty :=
  ⟨0, zero_mem_torusGrid hp⟩

/-- Monotonicity of `torusGrid p d` in the side length $p$. -/
theorem torusGrid_mono {p₁ p₂ d : ℕ} (hp : p₁ ≤ p₂) : torusGrid p₁ d ⊆ torusGrid p₂ d := by
  intro u hu
  rw [mem_torusGrid] at hu ⊢
  exact fun j ↦ lt_of_lt_of_le (hu j) hp

/-- Concrete evaluation: `torusGrid 5 2` has $25$ elements. -/
theorem card_torusGrid_five_two : #(torusGrid 5 2) = 25 := by
  rw [card_torusGrid]
  norm_num

/-- The parameter box $(\{0, \dots, p - 1\}^d)^2$ of slope-intercept pairs $(\theta, \psi)$ for
modular Kronecker lines on the discrete torus. -/
def torusParamBox (p d : ℕ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
  torusGrid p d ×ˢ torusGrid p d

/-- Membership in `torusParamBox p d` decomposes into `torusGrid p d` membership on each factor. -/
@[scoped simp]
theorem mem_torusParamBox {p d : ℕ} {ω : (Fin d → ℕ) × (Fin d → ℕ)} :
    ω ∈ torusParamBox p d ↔ ω.1 ∈ torusGrid p d ∧ ω.2 ∈ torusGrid p d := by
  simp [torusParamBox]

/-- `torusParamBox p d` has exact cardinality $p^d \cdot p^d$. -/
@[scoped simp]
theorem card_torusParamBox (p d : ℕ) : #(torusParamBox p d) = p ^ d * p ^ d := by
  simp [torusParamBox]

/-- For $p \ge 1$, the origin pair $(0, 0)$ belongs to `torusParamBox p d`. -/
theorem zero_mem_torusParamBox {p d : ℕ} (hp : 1 ≤ p) :
    ((0, 0) : (Fin d → ℕ) × (Fin d → ℕ)) ∈ torusParamBox p d :=
  mem_torusParamBox.mpr ⟨zero_mem_torusGrid hp, zero_mem_torusGrid hp⟩

/-- For $p \ge 1$, `torusParamBox p d` is nonempty. -/
theorem torusParamBox_nonempty {p d : ℕ} (hp : 1 ≤ p) : (torusParamBox p d).Nonempty :=
  ⟨(0, 0), zero_mem_torusParamBox hp⟩

/-- Concrete evaluation: `torusParamBox 5 2` has $625$ elements. -/
theorem card_torusParamBox_five_two : #(torusParamBox 5 2) = 625 := by
  rw [card_torusParamBox]
  norm_num

/-- **Metric Entropy of Close Natural Vectors**: for $d \ge 1$, $W \ge d$, and any center
$u_0 : \mathrm{Fin}\,d \to \mathbb{N}$, the number of vectors $u \in \mathrm{torusGrid}\,M\,d$
satisfying $\sum_j (u_j - u_{0, j})^2 \le W$ is at most $(10 \sqrt{W} / \sqrt{d})^d$. -/
lemma card_close_nat_vecs_le {d M : ℕ} {W : ℝ} (hd : 1 ≤ d) (hW : (d : ℝ) ≤ W)
    (u₀ : Fin d → ℕ) :
    (#((torusGrid M d).filter fun u ↦
      ∑ j : Fin d, ((u j : ℝ) - (u₀ j : ℝ)) ^ 2 ≤ W) : ℝ) ≤
        (10 * Real.sqrt W / Real.sqrt (d : ℝ)) ^ d := by
  have hW_nonneg : 0 ≤ W := le_trans (Nat.cast_nonneg d) hW
  let shiftFn : (Fin d → ℕ) → (Fin d → ℤ) := fun u j ↦ (u j : ℤ) - (u₀ j : ℤ)
  have hinj :
      Set.InjOn shiftFn
        ↑((torusGrid M d).filter fun u ↦ ∑ j : Fin d, ((u j : ℝ) - (u₀ j : ℝ)) ^ 2 ≤ W) := by
    intro u₁ _ u₂ _ heq
    ext j
    have hj : (u₁ j : ℤ) - (u₀ j : ℤ) = (u₂ j : ℤ) - (u₀ j : ℤ) := congr_fun heq j
    omega
  have hmaps :
      ∀ u ∈ (torusGrid M d).filter (fun u ↦ ∑ j : Fin d, ((u j : ℝ) - (u₀ j : ℝ)) ^ 2 ≤ W),
        shiftFn u ∈ intBall d (Real.sqrt W) := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    rw [mem_intBall_of_nonneg (Real.sqrt_nonneg W), Real.sq_sqrt hW_nonneg]
    have hsum_eq :
        ∑ j : Fin d, (shiftFn u j : ℝ) ^ 2 = ∑ j : Fin d, ((u j : ℝ) - (u₀ j : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [shiftFn]
    rw [hsum_eq]
    exact hu.2
  have hcard_real :
      (#((torusGrid M d).filter fun u ↦ ∑ j : Fin d, ((u j : ℝ) - (u₀ j : ℝ)) ^ 2 ≤ W) : ℝ) ≤
        (#(intBall d (Real.sqrt W)) : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn shiftFn hmaps hinj
  exact le_trans hcard_real (card_intBall_le hd (Real.sqrt_le_sqrt hW))

/-! ### 3. Modular Kronecker Line Evaluation and Pairwise Uniformity -/

/-- Evaluation of the discrete modular affine line $n \mapsto (n \cdot \omega_1 + \omega_2) \bmod p$
coordinatewise on $(\mathbb{N}^d)^2$. -/
def torusLineEval (p : ℕ) {d : ℕ} (n : ℕ) (ω : (Fin d → ℕ) × (Fin d → ℕ)) : Fin d → ℕ :=
  fun j ↦ (n * ω.1 j + ω.2 j) % p

/-- Coordinatewise evaluation formula for `torusLineEval`. -/
@[scoped simp]
theorem torusLineEval_apply (p : ℕ) {d : ℕ} (n : ℕ) (ω : (Fin d → ℕ) × (Fin d → ℕ))
    (j : Fin d) :
    torusLineEval p n ω j = (n * ω.1 j + ω.2 j) % p :=
  rfl

/-- At step $n = 0$, `torusLineEval p 0 ω` recovers the intercept $\omega_2$ whenever
$\omega_2 \in \mathrm{torusGrid}\,p\,d$. -/
@[scoped simp]
theorem torusLineEval_zero_step (p : ℕ) {d : ℕ} {ω : (Fin d → ℕ) × (Fin d → ℕ)}
    (hψ : ω.2 ∈ torusGrid p d) :
    torusLineEval p 0 ω = ω.2 := by
  rw [mem_torusGrid] at hψ
  ext j
  simp only [torusLineEval_apply, zero_mul, zero_add]
  exact Nat.mod_eq_of_lt (hψ j)

/-- For $p \ge 1$, every evaluation of `torusLineEval p n ω` lies in `torusGrid p d`. -/
theorem torusLineEval_mem_torusGrid {p d : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (ω : (Fin d → ℕ) × (Fin d → ℕ)) :
    torusLineEval p n ω ∈ torusGrid p d :=
  mem_torusGrid.mpr fun _ ↦ Nat.mod_lt _ hp

/-- Periodicity of `torusLineEval` modulo $p$ along the step parameter $n$. -/
theorem torusLineEval_periodic (p : ℕ) {d : ℕ} (n k : ℕ) (ω : (Fin d → ℕ) × (Fin d → ℕ)) :
    torusLineEval p (n + k * p) ω = torusLineEval p n ω := by
  ext j
  simp only [torusLineEval_apply]
  have hexp : (n + k * p) * ω.1 j + ω.2 j = (n * ω.1 j + ω.2 j) + p * (k * ω.1 j) := by ring
  rw [hexp, Nat.add_mul_mod_self_left]

/-- Concrete evaluation of `torusLineEval` at $p = 5$, $d = 2$, and step $n = 3$. -/
theorem torusLineEval_five_two_concrete :
    torusLineEval 5 (d := 2) 3 (![2, 4], ![1, 3]) = ![2, 0] := by
  ext j
  fin_cases j
  · simp [torusLineEval]
  · simp [torusLineEval]

private def modShiftSub (p u a : ℕ) : ℕ :=
  (u + p - a % p) % p

private lemma modShiftSub_lt {p : ℕ} (hp : 1 ≤ p) (u a : ℕ) : modShiftSub p u a < p :=
  Nat.mod_lt _ hp

private lemma mul_mod_right_mod (a b p : ℕ) : (a * (b % p)) % p = (a * b) % p := by
  conv_lhs => rw [Nat.mul_mod]
  rw [Nat.mod_mod, ← Nat.mul_mod]

private lemma add_modShiftSub_mod {p u : ℕ} (hu : u < p) (a : ℕ) :
    (a + modShiftSub p u a) % p = u := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le u) hu
  have hmod_lt : a % p < p := Nat.mod_lt a hp
  unfold modShiftSub
  calc
    (a + (u + p - a % p) % p) % p
        = (a % p + (u + p - a % p) % p % p) % p := Nat.add_mod a ((u + p - a % p) % p) p
    _ = (a % p % p + (u + p - a % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
    _ = (a % p + (u + p - a % p)) % p := (Nat.add_mod (a % p) (u + p - a % p) p).symm
    _ = (u + p) % p := by
        congr 1
        omega
    _ = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma modShiftSub_add_mod {p y : ℕ} (hy : y < p) (a : ℕ) :
    modShiftSub p ((a + y) % p) a = y := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le y) hy
  have hr_lt : a % p < p := Nat.mod_lt a hp
  unfold modShiftSub
  rw [Nat.add_mod, Nat.mod_eq_of_lt hy]
  by_cases hlt : a % p + y < p
  · rw [Nat.mod_eq_of_lt hlt]
    have hsimp : a % p + y + p - a % p = y + p := by omega
    rw [hsimp, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · have hsub_lt : a % p + y - p < p := by omega
    have hsplit : a % p + y = (a % p + y - p) + p := by omega
    have hmod_eq : (a % p + y) % p = a % p + y - p := by
      conv_lhs => rw [hsplit]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod_eq]
    have hsimp : a % p + y - p + p - a % p = y := by omega
    rw [hsimp, Nat.mod_eq_of_lt hy]

private lemma exists_mul_mod_eq_one {p h : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime h p) :
    ∃ inv < p, (h * inv) % p = 1 := by
  have hbezout : ((h.gcd p : ℕ) : ℤ) = (h : ℤ) * h.gcdA p + (p : ℤ) * h.gcdB p :=
    Nat.gcd_eq_gcd_ab h p
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbezout
  set r : ℤ := h.gcdA p % (p : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg (h.gcdA p) (by omega)
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos (h.gcdA p) (by omega)
  set inv : ℕ := r.natAbs
  have hinv_cast : (inv : ℤ) = r := Int.natAbs_of_nonneg hr_nonneg
  have hinv_lt : inv < p := by
    have hlt_int : (inv : ℤ) < (p : ℤ) := by
      rw [hinv_cast]
      exact hr_lt
    exact Int.ofNat_lt.mp hlt_int
  refine ⟨inv, hinv_lt, ?_⟩
  have hmod_int : (((h * inv) % p : ℕ) : ℤ) = 1 := by
    push_cast
    rw [hinv_cast]
    calc
      ((h : ℤ) * (h.gcdA p % (p : ℤ))) % (p : ℤ)
          = ((h : ℤ) % (p : ℤ) * (h.gcdA p % (p : ℤ) % (p : ℤ))) % (p : ℤ) :=
            Int.mul_emod _ _ _
      _ = ((h : ℤ) * h.gcdA p) % (p : ℤ) := by rw [Int.emod_emod, ← Int.mul_emod]
      _ = (1 + (p : ℤ) * (-h.gcdB p)) % (p : ℤ) := by
            congr 1
            linarith
      _ = 1 := by
            rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt zero_le_one (by omega)]
  exact Int.ofNat.inj hmod_int

/-- **1-Point Torus Uniformity**: for $p \ge 1$, any step $n \in \mathbb{N}$, and any subset
$A \subseteq \mathrm{torusGrid}\,p\,d$, exactly $p^d \cdot \#A$ parameter pairs
$\omega \in \mathrm{torusParamBox}\,p\,d$ satisfy $\mathrm{torusLineEval}\,p\,n\,\omega \in A$. -/
theorem card_torusParamBox_eval_mem {p d : ℕ} (hp : 1 ≤ p) (n : ℕ)
    {A : Finset (Fin d → ℕ)} (hA : A ⊆ torusGrid p d) :
    #((torusParamBox p d).filter fun ω ↦ torusLineEval p n ω ∈ A) = p ^ d * #A := by
  have hbij :
      #((torusParamBox p d).filter fun ω ↦ torusLineEval p n ω ∈ A) = #(torusGrid p d ×ˢ A) := by
    refine Finset.card_bij (fun ω _ ↦ (ω.1, torusLineEval p n ω))
      (fun ω hω ↦ ?_) (fun ω₁ hω₁ ω₂ hω₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, mem_torusParamBox] at hω
      exact Finset.mem_product.mpr ⟨hω.1.1, hω.2⟩
    · simp only [Finset.mem_filter, mem_torusParamBox, mem_torusGrid] at hω₁ hω₂
      have hfst : ω₁.1 = ω₂.1 := (Prod.mk.inj heq).1
      have hsnd : torusLineEval p n ω₁ = torusLineEval p n ω₂ := (Prod.mk.inj heq).2
      ext j
      · exact congr_fun hfst j
      · have hj : (n * ω₁.1 j + ω₁.2 j) % p = (n * ω₂.1 j + ω₂.2 j) % p := congr_fun hsnd j
        rw [hfst] at hj
        have hlhs := modShiftSub_add_mod (hω₁.1.2 j) (n * ω₂.1 j)
        have hrhs := modShiftSub_add_mod (hω₂.1.2 j) (n * ω₂.1 j)
        rw [hj] at hlhs
        exact hlhs.symm.trans hrhs
    · simp only [Finset.mem_product] at hq
      have hq2_grid : ∀ j : Fin d, q.2 j < p := mem_torusGrid.mp (hA hq.2)
      let ψ : Fin d → ℕ := fun j ↦ modShiftSub p (q.2 j) (n * q.1 j)
      have hψ_grid : ψ ∈ torusGrid p d := mem_torusGrid.mpr fun j ↦ modShiftSub_lt hp _ _
      have heval : torusLineEval p n (q.1, ψ) = q.2 :=
        funext fun j ↦ add_modShiftSub_mod (hq2_grid j) (n * q.1 j)
      refine ⟨(q.1, ψ), ?_, by simp [heval]⟩
      simp only [Finset.mem_filter, mem_torusParamBox, heval]
      exact ⟨⟨hq.1, hψ_grid⟩, hq.2⟩
  rw [hbij, Finset.card_product, card_torusGrid]

/-- **Joint Two-Point Torus Bijection**: for prime $p$ and $n_1 < n_2 < p$, the joint evaluation map
$\omega \mapsto (\mathrm{torusLineEval}\,p\,n_2\,\omega, \mathrm{torusLineEval}\,p\,n_1\,\omega)$
is a bijection from `torusParamBox p d` onto `torusGrid p d ×ˢ torusGrid p d`, preserving the
cardinality of any decidable predicate $Q$. -/
theorem card_torusParamBox_pair_filter_eq {p d : ℕ} (hp : Nat.Prime p) {n₁ n₂ : ℕ}
    (hlt : n₁ < n₂) (hnp : n₂ < p)
    (Q : ((Fin d → ℕ) × (Fin d → ℕ)) → Prop) [DecidablePred Q] :
    #((torusParamBox p d).filter fun ω ↦ Q (torusLineEval p n₂ ω, torusLineEval p n₁ ω)) =
      #((torusGrid p d ×ˢ torusGrid p d).filter Q) := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp.two_le
  set h : ℕ := n₂ - n₁
  have hh_add : n₁ + h = n₂ := Nat.add_sub_of_le (le_of_lt hlt)
  have hnot_dvd : ¬ p ∣ h := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hcop : Nat.Coprime h p := (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm
  rcases exists_mul_mod_eq_one hp.two_le hcop with ⟨inv, _, hinv_mod⟩
  let invMap : (Fin d → ℕ) × (Fin d → ℕ) → (Fin d → ℕ) × (Fin d → ℕ) := fun q ↦
    let θ : Fin d → ℕ := fun j ↦ (inv * modShiftSub p (q.1 j) (q.2 j)) % p
    (θ, fun j ↦ modShiftSub p (q.2 j) (n₁ * θ j))
  have hright_inv :
      ∀ q ∈ torusGrid p d ×ˢ torusGrid p d,
        invMap q ∈ torusParamBox p d ∧
          (torusLineEval p n₂ (invMap q), torusLineEval p n₁ (invMap q)) = q := by
    intro q hq
    simp only [Finset.mem_product, mem_torusGrid] at hq
    have hθ_mem : (invMap q).1 ∈ torusGrid p d := mem_torusGrid.mpr fun _ ↦ Nat.mod_lt _ hp1
    have hψ_mem : (invMap q).2 ∈ torusGrid p d := mem_torusGrid.mpr fun _ ↦ modShiftSub_lt hp1 _ _
    have heval₁ : torusLineEval p n₁ (invMap q) = q.2 :=
      funext fun j ↦ add_modShiftSub_mod (hq.2 j) (n₁ * (invMap q).1 j)
    have heval₂ : torusLineEval p n₂ (invMap q) = q.1 := by
      ext j
      have hu1 : (n₁ * (invMap q).1 j + (invMap q).2 j) % p = q.2 j := congr_fun heval₁ j
      have hhθ : (h * (invMap q).1 j) % p = modShiftSub p (q.1 j) (q.2 j) := by
        simp only [invMap]
        rw [mul_mod_right_mod, ← mul_assoc, Nat.mul_mod, hinv_mod, one_mul, Nat.mod_mod,
          Nat.mod_eq_of_lt (modShiftSub_lt hp1 _ _)]
      simp only [torusLineEval_apply]
      rw [show n₂ * (invMap q).1 j + (invMap q).2 j =
        (n₁ * (invMap q).1 j + (invMap q).2 j) + h * (invMap q).1 j by
          rw [← hh_add]
          ring, Nat.add_mod, hu1, hhθ]
      exact add_modShiftSub_mod (hq.1 j) (q.2 j)
    exact ⟨mem_torusParamBox.mpr ⟨hθ_mem, hψ_mem⟩, Prod.ext heval₂ heval₁⟩
  have hleft_inv :
      ∀ ω ∈ torusParamBox p d, invMap (torusLineEval p n₂ ω, torusLineEval p n₁ ω) = ω := by
    intro ω hω
    simp only [mem_torusParamBox, mem_torusGrid] at hω
    have hθ_eq : (invMap (torusLineEval p n₂ ω, torusLineEval p n₁ ω)).1 = ω.1 := by
      ext j
      have hdiff_mod :
          modShiftSub p (torusLineEval p n₂ ω j) (torusLineEval p n₁ ω j) = (h * ω.1 j) % p := by
        rw [show torusLineEval p n₂ ω j = (torusLineEval p n₁ ω j + (h * ω.1 j) % p) % p by
          simp only [torusLineEval_apply]
          rw [show n₂ * ω.1 j + ω.2 j = (n₁ * ω.1 j + ω.2 j) + h * ω.1 j by
            rw [← hh_add]
            ring, Nat.add_mod]]
        exact modShiftSub_add_mod (Nat.mod_lt (h * ω.1 j) hp1) (torusLineEval p n₁ ω j)
      simp only [invMap, hdiff_mod]
      rw [mul_mod_right_mod, show inv * (h * ω.1 j) = (h * inv) * ω.1 j by ring,
        Nat.mul_mod, hinv_mod, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (hω.1 j)]
    have hψ_eq : (invMap (torusLineEval p n₂ ω, torusLineEval p n₁ ω)).2 = ω.2 := by
      ext j
      change modShiftSub p (torusLineEval p n₁ ω j)
        (n₁ * (invMap (torusLineEval p n₂ ω, torusLineEval p n₁ ω)).1 j) = ω.2 j
      rw [hθ_eq, torusLineEval_apply]
      exact modShiftSub_add_mod (hω.2 j) (n₁ * ω.1 j)
    exact Prod.ext hθ_eq hψ_eq
  refine Finset.card_bij (fun ω _ ↦ (torusLineEval p n₂ ω, torusLineEval p n₁ ω))
    (fun ω hω ↦ ?_) (fun ω₁ hω₁ ω₂ hω₂ heq ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter] at hω ⊢
    exact ⟨Finset.mem_product.mpr
      ⟨torusLineEval_mem_torusGrid hp1 n₂ ω, torusLineEval_mem_torusGrid hp1 n₁ ω⟩, hω.2⟩
  · simp only [Finset.mem_filter] at hω₁ hω₂
    have h1 := hleft_inv ω₁ hω₁.1
    rw [heq] at h1
    exact h1.symm.trans (hleft_inv ω₂ hω₂.1)
  · simp only [Finset.mem_filter] at hq
    rcases hright_inv q hq.1 with ⟨hmem, heval⟩
    refine ⟨invMap q, ?_, heval⟩
    simp only [Finset.mem_filter, heval]
    exact ⟨hmem, hq.2⟩

/-- **2-Point Torus Exact Product Count**: for prime $p$, $n_1 < n_2 < p$, and subsets
$A, B \subseteq \mathrm{torusGrid}\,p\,d$, the number of parameters in `torusParamBox p d`
landing in $A$ at $n_2$ and in $B$ at $n_1$ is $\#A \cdot \#B$. -/
theorem card_torusParamBox_pair_mem {p d : ℕ} (hp : Nat.Prime p) {n₁ n₂ : ℕ}
    (hlt : n₁ < n₂) (hnp : n₂ < p)
    {A B : Finset (Fin d → ℕ)} (hA : A ⊆ torusGrid p d) (hB : B ⊆ torusGrid p d) :
    #((torusParamBox p d).filter fun ω ↦
      torusLineEval p n₂ ω ∈ A ∧ torusLineEval p n₁ ω ∈ B) = #A * #B := by
  have hbij := card_torusParamBox_pair_filter_eq (d := d) hp hlt hnp
    (fun q ↦ q.1 ∈ A ∧ q.2 ∈ B)
  have hprod :
      ((torusGrid p d ×ˢ torusGrid p d).filter fun q ↦ q.1 ∈ A ∧ q.2 ∈ B) = A ×ˢ B := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hA h.1, hB h.2⟩, h⟩⟩
  rw [hbij, hprod, Finset.card_product]

/-- Symmetric two-point product count for distinct steps $n_1 \ne n_2$ in $\{0, \dots, p - 1\}$. -/
theorem card_torusParamBox_pair_mem_of_ne {p d : ℕ} (hp : Nat.Prime p) {n₁ n₂ : ℕ}
    (hne : n₁ ≠ n₂) (hn₁ : n₁ < p) (hn₂ : n₂ < p)
    {A B : Finset (Fin d → ℕ)} (hA : A ⊆ torusGrid p d) (hB : B ⊆ torusGrid p d) :
    #((torusParamBox p d).filter fun ω ↦
      torusLineEval p n₂ ω ∈ A ∧ torusLineEval p n₁ ω ∈ B) = #A * #B := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact card_torusParamBox_pair_mem hp hlt hn₂ hA hB
  · rw [show ((torusParamBox p d).filter fun ω ↦
        torusLineEval p n₂ ω ∈ A ∧ torusLineEval p n₁ ω ∈ B) =
      ((torusParamBox p d).filter fun ω ↦
        torusLineEval p n₁ ω ∈ B ∧ torusLineEval p n₂ ω ∈ A) by
        ext ω
        simp only [Finset.mem_filter, and_comm],
      card_torusParamBox_pair_mem hp hgt hn₁ hB hA, Nat.mul_comm]

/-- Exact fiber-sum decomposition for two-point evaluations with a relation $P(u_2, u_1)$. -/
theorem card_torusParamBox_pair_rel_eq_sum {p d : ℕ} (hp : Nat.Prime p) {n₁ n₂ : ℕ}
    (hlt : n₁ < n₂) (hnp : n₂ < p) {A : Finset (Fin d → ℕ)} (hA : A ⊆ torusGrid p d)
    (P : (Fin d → ℕ) → (Fin d → ℕ) → Prop) [DecidableRel P] :
    #((torusParamBox p d).filter fun ω ↦
      torusLineEval p n₂ ω ∈ A ∧ P (torusLineEval p n₂ ω) (torusLineEval p n₁ ω)) =
        ∑ u₂ ∈ A, #((torusGrid p d).filter fun u₁ ↦ P u₂ u₁) := by
  rw [card_torusParamBox_pair_filter_eq (d := d) hp hlt hnp (fun q ↦ q.1 ∈ A ∧ P q.1 q.2),
    show ((torusGrid p d ×ˢ torusGrid p d).filter fun q ↦ q.1 ∈ A ∧ P q.1 q.2) =
      (A ×ˢ torusGrid p d).filter (fun q ↦ P q.1 q.2) by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun h ↦ ⟨⟨h.2.1, h.1.2⟩, h.2.2⟩, fun h ↦ ⟨⟨hA h.1.1, h.1.2⟩, h.1.1, h.2⟩⟩,
    Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- **2-Point Dependent Fiber Bound**: if for every $u_2 \in A$, at most $K$ vectors
$u_1 \in \mathrm{torusGrid}\,p\,d$ satisfy $P(u_2, u_1)$, then at most $\#A \cdot K$ parameters
$\omega \in \mathrm{torusParamBox}\,p\,d$ satisfy $\mathrm{torusLineEval}\,p\,n_2\,\omega \in A$
and $P(\mathrm{torusLineEval}\,p\,n_2\,\omega, \mathrm{torusLineEval}\,p\,n_1\,\omega)$. -/
theorem card_torusParamBox_pair_rel_le {p d : ℕ} (hp : Nat.Prime p) {n₁ n₂ : ℕ}
    (hlt : n₁ < n₂) (hnp : n₂ < p) {A : Finset (Fin d → ℕ)} (hA : A ⊆ torusGrid p d)
    (P : (Fin d → ℕ) → (Fin d → ℕ) → Prop) [DecidableRel P] {K : ℕ}
    (hK : ∀ u₂ ∈ A, #((torusGrid p d).filter fun u₁ ↦ P u₂ u₁) ≤ K) :
    #((torusParamBox p d).filter fun ω ↦
      torusLineEval p n₂ ω ∈ A ∧ P (torusLineEval p n₂ ω) (torusLineEval p n₁ ω)) ≤ #A * K := by
  rw [card_torusParamBox_pair_rel_eq_sum hp hlt hnp hA P]
  exact le_trans (Finset.sum_le_sum hK) (by rw [Finset.sum_const, smul_eq_mul])

/-! ### 4. Half-Modulus Non-Wrap-Around Midpoint Lifting -/

/-- Along any three-term arithmetic progression $n_1 + n_3 = 2 n_2$ in $\mathbb{N}$, the torus line
evaluations satisfy the coordinatewise modular midpoint congruence
$(u_{1, j} + u_{3, j}) \bmod p = (2 u_{2, j}) \bmod p$. -/
theorem torusLineEval_midpoint_mod (p : ℕ) {d : ℕ} {n₁ n₂ n₃ : ℕ} (hap : n₁ + n₃ = 2 * n₂)
    (ω : (Fin d → ℕ) × (Fin d → ℕ)) (j : Fin d) :
    (torusLineEval p n₁ ω j + torusLineEval p n₃ ω j) % p =
      (2 * torusLineEval p n₂ ω j) % p := by
  simp only [torusLineEval_apply]
  rw [← Nat.add_mod]
  have hlin₁ :
      (n₁ * ω.1 j + ω.2 j) + (n₃ * ω.1 j + ω.2 j) = (n₁ + n₃) * ω.1 j + 2 * ω.2 j := by ring
  rw [hlin₁, hap]
  have hlin₂ : 2 * n₂ * ω.1 j + 2 * ω.2 j = 2 * (n₂ * ω.1 j + ω.2 j) := by ring
  rw [hlin₂, mul_mod_right_mod]

/-- **Half-Modulus Non-Wrap-Around Midpoint Lift**: when $2 H \le p$ and all three torus line
evaluations along $n_1 + n_3 = 2 n_2$ have coordinates strictly below $H$, the modular midpoint
congruence lifts without wrap-around to the exact $\mathbb{N}$-identity
$u_{1, j} + u_{3, j} = 2 u_{2, j}$ for every $j : \mathrm{Fin}\,d$. -/
theorem torusLineEval_midpoint_of_lt_half {p d H : ℕ} (h2H : 2 * H ≤ p)
    {n₁ n₂ n₃ : ℕ} (hap : n₁ + n₃ = 2 * n₂)
    {ω : (Fin d → ℕ) × (Fin d → ℕ)}
    (h₁ : ∀ j : Fin d, torusLineEval p n₁ ω j < H)
    (h₂ : ∀ j : Fin d, torusLineEval p n₂ ω j < H)
    (h₃ : ∀ j : Fin d, torusLineEval p n₃ ω j < H) :
    ∀ j : Fin d,
      torusLineEval p n₁ ω j + torusLineEval p n₃ ω j =
        2 * torusLineEval p n₂ ω j := by
  intro j
  have hmod := torusLineEval_midpoint_mod p hap ω j
  have h1j := h₁ j
  have h2j := h₂ j
  have h3j := h₃ j
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod

/-- **Euclidean Parallelogram Identity for Half-Modulus Torus Progressions**: when $2 H \le p$ and
the evaluations at $n_1 + n_3 = 2 n_2$ lie in $\{0, \dots, H - 1\}^d$, the squared Euclidean
distance between the first two evaluations relative to any $c : \mathrm{Fin}\,d \to \mathbb{R}$
satisfies $\|u_1 - u_2\|^2 = \frac{1}{2}(\|u_1 - c\|^2 + \|u_3 - c\|^2) - \|u_2 - c\|^2$. -/
theorem torusLineEval_parallelogram_of_lt_half {p d H : ℕ} (h2H : 2 * H ≤ p)
    {n₁ n₂ n₃ : ℕ} (hap : n₁ + n₃ = 2 * n₂) {ω : (Fin d → ℕ) × (Fin d → ℕ)}
    (h₁ : ∀ j : Fin d, torusLineEval p n₁ ω j < H) (h₂ : ∀ j : Fin d, torusLineEval p n₂ ω j < H)
    (h₃ : ∀ j : Fin d, torusLineEval p n₃ ω j < H) (c : Fin d → ℝ) :
    ∑ j : Fin d, ((torusLineEval p n₁ ω j : ℝ) - (torusLineEval p n₂ ω j : ℝ)) ^ 2 =
      (∑ j : Fin d, ((torusLineEval p n₁ ω j : ℝ) - c j) ^ 2 +
        ∑ j : Fin d, ((torusLineEval p n₃ ω j : ℝ) - c j) ^ 2) / 2 -
          ∑ j : Fin d, ((torusLineEval p n₂ ω j : ℝ) - c j) ^ 2 := by
  have hmid := torusLineEval_midpoint_of_lt_half h2H hap h₁ h₂ h₃
  have hcoord : ∀ j : Fin d,
      ((torusLineEval p n₁ ω j : ℝ) - (torusLineEval p n₂ ω j : ℝ)) ^ 2 =
        (((torusLineEval p n₁ ω j : ℝ) - c j) ^ 2 +
          ((torusLineEval p n₃ ω j : ℝ) - c j) ^ 2) / 2 -
            ((torusLineEval p n₂ ω j : ℝ) - c j) ^ 2 := fun j ↦ by
    have hj_real : (torusLineEval p n₁ ω j : ℝ) + (torusLineEval p n₃ ω j : ℝ) =
        2 * (torusLineEval p n₂ ω j : ℝ) := by exact_mod_cast hmid j
    rw [show (torusLineEval p n₃ ω j : ℝ) =
      2 * (torusLineEval p n₂ ω j : ℝ) - (torusLineEval p n₁ ω j : ℝ) by linarith]
    ring
  simp_rw [hcoord, Finset.sum_sub_distrib]
  congr 1
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]

/-! ### 5. Three-Term Progression Pairs and Deterministic Pruning -/

/-- The finite set of ordered pairs $(a, b) \in \{1, \dots, N\}^2$ with $a < b$ whose three-term
progression completion $2 b - a$ also lies in $\{1, \dots, N\}$. -/
def nontrivialAP3Pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦
    q.1 < q.2 ∧ 2 * q.2 - q.1 ≤ N

/-- Membership characterization for `nontrivialAP3Pairs N`. -/
@[scoped simp]
theorem mem_nontrivialAP3Pairs {N : ℕ} {q : ℕ × ℕ} :
    q ∈ nontrivialAP3Pairs N ↔ 1 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ N ∧ 2 * q.2 - q.1 ≤ N := by
  simp only [nontrivialAP3Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨h1, _⟩, ⟨_, h4⟩⟩, hlt, h3⟩ ↦ ⟨h1, hlt, h4, h3⟩, ?_⟩
  rintro ⟨h1, hlt, h4, h3⟩
  exact ⟨⟨⟨h1, by omega⟩, ⟨by omega, h4⟩⟩, hlt, h3⟩

/-- Every pair $(a, b) \in \mathrm{nontrivialAP3Pairs}\,N$ determines a third term
$c = 2 b - a \in \{1, \dots, N\}$ satisfying $a + c = 2 b$. -/
theorem third_term_mem_Icc_of_mem_nontrivialAP3Pairs {N : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ nontrivialAP3Pairs N) :
    2 * q.2 - q.1 ∈ Finset.Icc 1 N ∧ q.1 + (2 * q.2 - q.1) = 2 * q.2 := by
  rw [mem_nontrivialAP3Pairs] at hq
  rw [Finset.mem_Icc]
  omega

/-- At $N = 0$, `nontrivialAP3Pairs 0` is empty. -/
@[scoped simp]
theorem nontrivialAP3Pairs_zero : nontrivialAP3Pairs 0 = ∅ := by
  ext q
  simp only [mem_nontrivialAP3Pairs, Finset.notMem_empty, iff_false]
  omega

/-- Monotonicity of `nontrivialAP3Pairs N` in the interval bound $N$. -/
theorem nontrivialAP3Pairs_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    nontrivialAP3Pairs N₁ ⊆ nontrivialAP3Pairs N₂ := by
  intro q hq
  rw [mem_nontrivialAP3Pairs] at hq ⊢
  exact ⟨hq.1, hq.2.1, le_trans hq.2.2.1 hN, le_trans hq.2.2.2 hN⟩

/-- For $N \ge 3$, the pair $(1, 2)$ (representing the progression $(1, 2, 3)$) belongs to
`nontrivialAP3Pairs N`. -/
theorem one_two_mem_nontrivialAP3Pairs {N : ℕ} (hN : 3 ≤ N) :
    (1, 2) ∈ nontrivialAP3Pairs N := by
  rw [mem_nontrivialAP3Pairs]
  omega

/-- Concrete evaluation: `nontrivialAP3Pairs 5` consists of the $4$ pairs
$(1, 2), (1, 3), (2, 3), (3, 4)$. -/
theorem card_nontrivialAP3Pairs_five : #(nontrivialAP3Pairs 5) = 4 := by
  decide

/-- Sharper off-diagonal upper bound: $2 \cdot \#(\mathrm{nontrivialAP3Pairs}\,N) + N \le N^2$. -/
theorem two_mul_card_nontrivialAP3Pairs_le (N : ℕ) :
    2 * #(nontrivialAP3Pairs N) + N ≤ N ^ 2 := by
  set P := nontrivialAP3Pairs N
  set Pswap := P.image Prod.swap
  set diag := (Finset.Icc 1 N).image (fun x : ℕ ↦ (x, x))
  have hdisj_swap : Disjoint P Pswap := Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
    rcases Finset.mem_image.mp hq2 with ⟨r, hr, rfl⟩
    rw [mem_nontrivialAP3Pairs] at hq1 hr
    simp only [Prod.swap] at hq1
    omega
  have hdisj_diag : Disjoint (P ∪ Pswap) diag := Finset.disjoint_left.mpr fun q hq hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨x, _, rfl⟩
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · have h1 := mem_nontrivialAP3Pairs.mp hq1
      omega
    · rcases Finset.mem_image.mp hq2 with ⟨r, hr, heq⟩
      have h1 := mem_nontrivialAP3Pairs.mp hr
      have h2 : r.2 = x := (Prod.mk.inj heq).1
      have h3 : r.1 = x := (Prod.mk.inj heq).2
      omega
  have hsub_box : (P ∪ Pswap) ∪ diag ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := fun q hq ↦ by
    rcases Finset.mem_union.mp hq with hps | hd
    · rcases Finset.mem_union.mp hps with hp1 | hp2
      · exact (Finset.mem_filter.mp hp1).1
      · rcases Finset.mem_image.mp hp2 with ⟨r, hr, rfl⟩
        have hr_box := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
        exact Finset.mem_product.mpr ⟨hr_box.2, hr_box.1⟩
    · rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
      exact Finset.mem_product.mpr ⟨hx, hx⟩
  have hcard_le := Finset.card_le_card hsub_box
  rw [Finset.card_union_of_disjoint hdisj_diag, Finset.card_union_of_disjoint hdisj_swap,
    Finset.card_product, Nat.card_Icc, Finset.card_image_of_injective P Prod.swap_injective]
    at hcard_le
  have hdiag_card : #diag = N := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Icc]
    omega
  have hN1 : N + 1 - 1 = N := by omega
  rw [hdiag_card, hN1, ← sq] at hcard_le
  omega

/-- Quadratic upper bound `#(nontrivialAP3Pairs N) ≤ N ^ 2`. -/
theorem card_nontrivialAP3Pairs_le (N : ℕ) : #(nontrivialAP3Pairs N) ≤ N ^ 2 := by
  have hsub : nontrivialAP3Pairs N ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := Finset.filter_subset _ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_product, Nat.card_Icc] at hle
  have hN : N + 1 - 1 = N := by omega
  rw [hN, ← sq] at hle
  exact hle

/-- Deterministic $3$-AP pruning of a finite set $S_0 \subseteq \mathbb{N}$: retains $a \in S_0$
that do not initiate any nontrivial three-term progression $(a, b, 2 b - a)$ inside $S_0$. -/
def pruneThreeAPs (S₀ : Finset ℕ) : Finset ℕ :=
  S₀.filter fun a ↦ ∀ b ∈ S₀, a < b → 2 * b - a ∉ S₀

/-- Membership characterization for `pruneThreeAPs S₀`. -/
@[scoped simp]
theorem mem_pruneThreeAPs {S₀ : Finset ℕ} {a : ℕ} :
    a ∈ pruneThreeAPs S₀ ↔ a ∈ S₀ ∧ ∀ b ∈ S₀, a < b → 2 * b - a ∉ S₀ :=
  Finset.mem_filter

/-- Pruning the empty set yields the empty set. -/
@[scoped simp]
theorem pruneThreeAPs_empty : pruneThreeAPs ∅ = ∅ := by
  simp [pruneThreeAPs]

/-- Every singleton $\{a\}$ is unchanged by `pruneThreeAPs`. -/
theorem pruneThreeAPs_singleton (a : ℕ) : pruneThreeAPs {a} = {a} := by
  ext x
  rw [mem_pruneThreeAPs, Finset.mem_singleton]
  refine ⟨fun hx ↦ hx.1, ?_⟩
  rintro rfl
  refine ⟨rfl, fun b hb hlt ↦ ?_⟩
  rw [Finset.mem_singleton] at hb
  omega

/-- Concrete evaluation: pruning $\{1, 2, 3, 5\}$ removes $1$ (which starts $(1, 2, 3)$ and
$(1, 3, 5)$) and retains the $3$-AP-free subset $\{2, 3, 5\}$. -/
theorem pruneThreeAPs_five_concrete : pruneThreeAPs {1, 2, 3, 5} = {2, 3, 5} := by
  decide

/-- `pruneThreeAPs S₀` is always a subset of `S₀`. -/
theorem pruneThreeAPs_subset (S₀ : Finset ℕ) : pruneThreeAPs S₀ ⊆ S₀ :=
  Finset.filter_subset _ S₀

/-- **Progression-Freeness of `pruneThreeAPs`**: any three elements $a, b, c$ in `pruneThreeAPs S₀`
satisfying $a + c = 2 b$ must all coincide ($a = b \land c = b$). -/
theorem pruneThreeAPs_threeAPFree {S₀ : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ pruneThreeAPs S₀) (hb : b ∈ pruneThreeAPs S₀) (hc : c ∈ pruneThreeAPs S₀)
    (hap : a + c = 2 * b) :
    a = b ∧ c = b := by
  rw [mem_pruneThreeAPs] at ha hb hc
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hc_eq : 2 * b - a = c := by omega
    have hnot := ha.2 b hb.1 hab
    rw [hc_eq] at hnot
    exact False.elim (hnot hc.1)
  · exact ⟨rfl, by omega⟩
  · have hcb : c < b := by omega
    have ha_eq : 2 * b - c = a := by omega
    have hnot := hc.2 b hb.1 hcb
    rw [ha_eq] at hnot
    exact False.elim (hnot ha.1)

/-- `pruneThreeAPs` is idempotent: pruning an already pruned set leaves it unchanged. -/
theorem pruneThreeAPs_idem (S₀ : Finset ℕ) :
    pruneThreeAPs (pruneThreeAPs S₀) = pruneThreeAPs S₀ := by
  ext a
  rw [mem_pruneThreeAPs]
  refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun b hb hlt hmem ↦ ?_⟩⟩
  have hap : a + (2 * b - a) = 2 * b := by omega
  have heq := (pruneThreeAPs_threeAPFree ha hb hmem hap).1
  omega

/-- **Alteration Cardinality Lower Bound**: for every $S_0 \subseteq \{1, \dots, N\}$, the size of
$S_0$ is bounded above by `#(pruneThreeAPs S₀)` plus the number of pairs
$(a, b) \in \mathrm{nontrivialAP3Pairs}\,N$ whose three-term progression $(a, b, 2 b - a)$ lies
entirely in $S_0$. -/
theorem card_le_card_pruneThreeAPs_add_badPairs {N : ℕ} {S₀ : Finset ℕ}
    (hS₀ : S₀ ⊆ Finset.Icc 1 N) :
    #S₀ ≤ #(pruneThreeAPs S₀) +
      #((nontrivialAP3Pairs N).filter fun q ↦
        q.1 ∈ S₀ ∧ q.2 ∈ S₀ ∧ 2 * q.2 - q.1 ∈ S₀) := by
  set remSet : Finset ℕ := S₀.filter fun a ↦ ¬ ∀ b ∈ S₀, a < b → 2 * b - a ∉ S₀
  have hpart : #(pruneThreeAPs S₀) + #remSet = #S₀ := by
    have hunion : pruneThreeAPs S₀ ∪ remSet = S₀ := by
      ext a
      rw [Finset.mem_union, mem_pruneThreeAPs, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1), fun ha ↦
        if hP : ∀ b ∈ S₀, a < b → 2 * b - a ∉ S₀ then Or.inl ⟨ha, hP⟩ else Or.inr ⟨ha, hP⟩⟩
    have hdisj : Disjoint (pruneThreeAPs S₀) remSet := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact (Finset.mem_filter.mp ha2).2 (mem_pruneThreeAPs.mp ha1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let witnessSet : ℕ → Finset ℕ := fun a ↦ S₀.filter fun b ↦ a < b ∧ 2 * b - a ∈ S₀
  let pickPair : ℕ → ℕ × ℕ := fun a ↦
    if h : (witnessSet a).Nonempty then (a, (witnessSet a).min' h) else (a, 0)
  have hinj : Set.InjOn pickPair ↑remSet := fun a₁ _ a₂ _ heq ↦ by
    have hfst : (pickPair a₁).1 = (pickPair a₂).1 := (Prod.mk.inj heq).1
    have h1 : (pickPair a₁).1 = a₁ := by
      by_cases h : (witnessSet a₁).Nonempty
      · simp [pickPair, h]
      · simp [pickPair, h]
    have h2 : (pickPair a₂).1 = a₂ := by
      by_cases h : (witnessSet a₂).Nonempty
      · simp [pickPair, h]
      · simp [pickPair, h]
    exact h1.symm.trans (hfst.trans h2)
  have hmaps : ∀ a ∈ remSet, pickPair a ∈ (nontrivialAP3Pairs N).filter fun q ↦
      q.1 ∈ S₀ ∧ q.2 ∈ S₀ ∧ 2 * q.2 - q.1 ∈ S₀ := fun a ha ↦ by
    simp only [remSet, Finset.mem_filter] at ha
    have hne : (witnessSet a).Nonempty := by
      by_contra hemp
      exact ha.2 fun b hb hlt hc ↦
        Finset.notMem_empty b (Finset.not_nonempty_iff_eq_empty.mp hemp ▸
          Finset.mem_filter.mpr ⟨hb, hlt, hc⟩)
    have hpick : pickPair a = (a, (witnessSet a).min' hne) := by simp [pickPair, hne]
    rw [hpick]
    have hb := Finset.mem_filter.mp (Finset.min'_mem (witnessSet a) hne)
    rw [Finset.mem_filter, mem_nontrivialAP3Pairs]
    exact ⟨⟨(Finset.mem_Icc.mp (hS₀ ha.1)).1, hb.2.1, (Finset.mem_Icc.mp (hS₀ hb.1)).2,
      (Finset.mem_Icc.mp (hS₀ hb.2.2)).2⟩, ha.1, hb.1, hb.2.2⟩
  have hrem_le := Finset.card_le_card_of_injOn pickPair hmaps hinj
  omega

/-! ### 6. First-Moment Torus Pullback and Probabilistic Alteration -/

/-- The pullback subset $\{n \in \{1, \dots, N\} : \mathrm{torusLineEval}\,p\,n\,\omega \in A\}$
along the modular Kronecker line with parameter $\omega$. -/
def torusPullback (p : ℕ) {d : ℕ} (N : ℕ) (A : Finset (Fin d → ℕ))
    (ω : (Fin d → ℕ) × (Fin d → ℕ)) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n ↦ torusLineEval p n ω ∈ A

/-- Membership characterization for `torusPullback p N A ω`. -/
@[scoped simp]
theorem mem_torusPullback {p d N : ℕ} {A : Finset (Fin d → ℕ)}
    {ω : (Fin d → ℕ) × (Fin d → ℕ)} {n : ℕ} :
    n ∈ torusPullback p N A ω ↔ n ∈ Finset.Icc 1 N ∧ torusLineEval p n ω ∈ A :=
  Finset.mem_filter

/-- Every `torusPullback p N A ω` is contained in $\{1, \dots, N\}$. -/
theorem torusPullback_subset_Icc (p : ℕ) {d : ℕ} (N : ℕ) (A : Finset (Fin d → ℕ))
    (ω : (Fin d → ℕ) × (Fin d → ℕ)) :
    torusPullback p N A ω ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- Pulling back the full torus grid `torusGrid p d` for $p \ge 1$ recovers `Finset.Icc 1 N`. -/
theorem torusPullback_grid_eq_Icc {p d : ℕ} (hp : 1 ≤ p) (N : ℕ)
    (ω : (Fin d → ℕ) × (Fin d → ℕ)) :
    torusPullback p N (torusGrid p d) ω = Finset.Icc 1 N := by
  ext n
  rw [mem_torusPullback]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, torusLineEval_mem_torusGrid hp n ω⟩⟩

/-- Concrete evaluation: at $\omega = (0, 0)$, pulling back $\{0\}$ modulo $5$ on $\{1, 2, 3, 4\}$
yields the entire interval `Finset.Icc 1 4`. -/
theorem torusPullback_five_two_concrete :
    torusPullback 5 (d := 2) 4 {0} (0, 0) = Finset.Icc 1 4 := by
  ext n
  rw [mem_torusPullback, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, fun hn ↦ ⟨hn, ?_⟩⟩
  ext j
  simp [torusLineEval]

/-- **First-Moment Pullback Sum**: summing `#(torusPullback p N A ω)` across all
$\omega \in \mathrm{torusParamBox}\,p\,d$ equals $N \cdot (p^d \cdot \#A)$. -/
theorem sum_card_torusPullback_eq {p d : ℕ} (hp : 1 ≤ p) (N : ℕ)
    {A : Finset (Fin d → ℕ)} (hA : A ⊆ torusGrid p d) :
    ∑ ω ∈ torusParamBox p d, #(torusPullback p N A ω) = N * (p ^ d * #A) := by
  have hswap :
      ∑ ω ∈ torusParamBox p d, #(torusPullback p N A ω) =
        ∑ n ∈ Finset.Icc 1 N, #((torusParamBox p d).filter fun ω ↦ torusLineEval p n ω ∈ A) := by
    simp only [torusPullback, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.sum_congr rfl (fun n _ ↦ card_torusParamBox_eval_mem hp n hA),
    Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  have hN : N + 1 - 1 = N := by omega
  rw [hN]

/-- **Expected Bad Progression Bound**: if $p$ is prime, $N < p$, $2 H \le p$,
$A \subseteq \{0, \dots, H - 1\}^d$, and any midpoint relation $u_1 + u_3 = 2 u_2$ in $A$ implies
$P(u_2, u_1)$ where each $P$-fiber has size at most $K$, then the total number of surviving $3$-AP
pairs across `torusParamBox p d` is at most `#(nontrivialAP3Pairs N) * (#A * K)`. -/
theorem sum_badPairs_torusPullback_le {p d H N K : ℕ} (hp : Nat.Prime p)
    (hNp : N < p) (h2H : 2 * H ≤ p)
    {A : Finset (Fin d → ℕ)} (hA : A ⊆ torusGrid p d)
    (hAH : ∀ u ∈ A, ∀ j : Fin d, u j < H)
    (P : (Fin d → ℕ) → (Fin d → ℕ) → Prop) [DecidableRel P]
    (hmid : ∀ u₁ ∈ A, ∀ u₂ ∈ A, ∀ u₃ ∈ A,
      (∀ j : Fin d, u₁ j + u₃ j = 2 * u₂ j) → P u₂ u₁)
    (hK : ∀ u₂ ∈ A, #((torusGrid p d).filter fun u₁ ↦ P u₂ u₁) ≤ K) :
    ∑ ω ∈ torusParamBox p d,
      #((nontrivialAP3Pairs N).filter fun q ↦
        q.1 ∈ torusPullback p N A ω ∧
          q.2 ∈ torusPullback p N A ω ∧
          2 * q.2 - q.1 ∈ torusPullback p N A ω) ≤
      #(nontrivialAP3Pairs N) * (#A * K) := by
  let badRel : ((Fin d → ℕ) × (Fin d → ℕ)) → ℕ × ℕ → Prop := fun ω q ↦
    q.1 ∈ torusPullback p N A ω ∧ q.2 ∈ torusPullback p N A ω ∧
      2 * q.2 - q.1 ∈ torusPullback p N A ω
  have hswap :
      ∑ ω ∈ torusParamBox p d, #((nontrivialAP3Pairs N).filter (badRel ω)) =
        ∑ q ∈ nontrivialAP3Pairs N, #((torusParamBox p d).filter fun ω ↦ badRel ω q) := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  change ∑ ω ∈ torusParamBox p d, #((nontrivialAP3Pairs N).filter (badRel ω)) ≤ _
  rw [hswap]
  have hq_bound :
      ∀ q ∈ nontrivialAP3Pairs N, #((torusParamBox p d).filter fun ω ↦ badRel ω q) ≤ #A * K := by
    intro q hq
    have hthird := third_term_mem_Icc_of_mem_nontrivialAP3Pairs hq
    rw [mem_nontrivialAP3Pairs] at hq
    have hsub_rel :
        ((torusParamBox p d).filter fun ω ↦ badRel ω q) ⊆
          ((torusParamBox p d).filter fun ω ↦
            torusLineEval p q.2 ω ∈ A ∧
              P (torusLineEval p q.2 ω) (torusLineEval p q.1 ω)) := by
      intro ω hω
      simp only [Finset.mem_filter, badRel, mem_torusPullback] at hω ⊢
      rcases hω with ⟨hω_box, ⟨_, hu₁⟩, ⟨_, hu₂⟩, ⟨_, hu₃⟩⟩
      have hm := torusLineEval_midpoint_of_lt_half h2H hthird.2
        (hAH _ hu₁) (hAH _ hu₂) (hAH _ hu₃)
      exact ⟨hω_box, hu₂, hmid _ hu₁ _ hu₂ _ hu₃ hm⟩
    exact le_trans (Finset.card_le_card hsub_rel)
      (card_torusParamBox_pair_rel_le hp hq.2.1 (lt_of_le_of_lt hq.2.2.1 hNp) hA P hK)
  calc
    ∑ q ∈ nontrivialAP3Pairs N, #((torusParamBox p d).filter fun ω ↦ badRel ω q)
        ≤ ∑ _q ∈ nontrivialAP3Pairs N, (#A * K) := Finset.sum_le_sum hq_bound
    _ = #(nontrivialAP3Pairs N) * (#A * K) := by rw [Finset.sum_const, smul_eq_mul]

/-- **Probabilistic Alteration Existence Bound**: under the hypotheses of
`sum_badPairs_torusPullback_le`, there exists a parameter $\omega \in \mathrm{torusParamBox}\,p\,d$
whose pruned pullback $S = \mathrm{pruneThreeAPs}(\mathrm{torusPullback}\,p\,N\,A\,\omega)$ obeys
$N \cdot (p^d \cdot \#A) \le (p^d \cdot p^d) \cdot \#S + N^2 \cdot (\#A \cdot K)$. -/
theorem exists_torusPullback_pruned_card_bound {p d H N K : ℕ} (hp : Nat.Prime p)
    (hNp : N < p) (h2H : 2 * H ≤ p)
    {A : Finset (Fin d → ℕ)} (hA : A ⊆ torusGrid p d)
    (hAH : ∀ u ∈ A, ∀ j : Fin d, u j < H)
    (P : (Fin d → ℕ) → (Fin d → ℕ) → Prop) [DecidableRel P]
    (hmid : ∀ u₁ ∈ A, ∀ u₂ ∈ A, ∀ u₃ ∈ A,
      (∀ j : Fin d, u₁ j + u₃ j = 2 * u₂ j) → P u₂ u₁)
    (hK : ∀ u₂ ∈ A, #((torusGrid p d).filter fun u₁ ↦ P u₂ u₁) ≤ K) :
    ∃ ω ∈ torusParamBox p d,
      N * (p ^ d * #A) ≤
        (p ^ d * p ^ d) * #(pruneThreeAPs (torusPullback p N A ω)) + N ^ 2 * (#A * K) := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp.two_le
  have hsum_S₀ := sum_card_torusPullback_eq hp1 N hA
  have hsum_bad := sum_badPairs_torusPullback_le hp hNp h2H hA hAH P hmid hK
  have hbad_N2 := Nat.mul_le_mul_right (#A * K) (card_nontrivialAP3Pairs_le N)
  have hpointwise := Finset.sum_le_sum fun ω (_ : ω ∈ torusParamBox p d) ↦
    card_le_card_pruneThreeAPs_add_badPairs (torusPullback_subset_Icc p N A ω)
  rw [Finset.sum_add_distrib, hsum_S₀] at hpointwise
  have htotal :
      N * (p ^ d * #A) ≤
        (∑ ω ∈ torusParamBox p d, #(pruneThreeAPs (torusPullback p N A ω))) + N ^ 2 * (#A * K) :=
    le_trans hpointwise (Nat.add_le_add_left (le_trans hsum_bad hbad_N2) _)
  by_contra hnone
  simp only [not_exists, not_and, not_le] at hnone
  have hstrict_sum := Finset.sum_lt_sum_of_nonempty (torusParamBox_nonempty hp1) hnone
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
    card_torusParamBox, smul_eq_mul, smul_eq_mul] at hstrict_sum
  have hmul_total := Nat.mul_le_mul_left (p ^ d * p ^ d) htotal
  rw [Nat.mul_add] at hmul_total
  omega

/-- **Green--Wolf Torus Alteration Theorem for Midpoint-Close Shells**: if $d \ge 1$, $W \ge d$,
$p$ is prime, $N < p$, $2 H \le p$, and $A \subseteq \{0, \dots, H - 1\}^d$ has the property that
every midpoint triple $u_1 + u_3 = 2 u_2$ in $A$ satisfies $\sum_j (u_{1, j} - u_{2, j})^2 \le W$,
then $\{1, \dots, N\}$ contains a $3$-AP-free subset $S$ with
$\frac{N \cdot \#A}{p^d} - \frac{N^2 \cdot \#A}{p^{2 d}} (10 \sqrt{W} / \sqrt{d})^d \le \#S$. -/
lemma exists_threeAPFree_subset_of_midpoint_close {p d H N : ℕ} {W : ℝ}
    (hd : 1 ≤ d) (hW : (d : ℝ) ≤ W) (hp : Nat.Prime p) (hNp : N < p) (h2H : 2 * H ≤ p)
    {A : Finset (Fin d → ℕ)} (hA : A ⊆ torusGrid p d)
    (hAH : ∀ u ∈ A, ∀ j : Fin d, u j < H)
    (hclose : ∀ u₁ ∈ A, ∀ u₂ ∈ A, ∀ u₃ ∈ A,
      (∀ j : Fin d, u₁ j + u₃ j = 2 * u₂ j) →
        ∑ j : Fin d, ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 ≤ W) :
    ∃ S : Finset ℕ,
      S ⊆ Finset.Icc 1 N ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b ∧ c = b) ∧
        ((N : ℝ) * (#A : ℝ)) / (p : ℝ) ^ d -
          ((N : ℝ) ^ 2 * (#A : ℝ)) / ((p : ℝ) ^ d * (p : ℝ) ^ d) *
            (10 * Real.sqrt W / Real.sqrt (d : ℝ)) ^ d ≤ (#S : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_nonneg : 0 ≤ W := le_trans (le_of_lt hd_pos) hW
  set Bnd : ℝ := (10 * Real.sqrt W / Real.sqrt (d : ℝ)) ^ d
  have hBnd_nonneg : 0 ≤ Bnd := by positivity
  set K : ℕ := Nat.floor Bnd
  have hK_real : (K : ℝ) ≤ Bnd := Nat.floor_le hBnd_nonneg
  let P : (Fin d → ℕ) → (Fin d → ℕ) → Prop := fun u₂ u₁ ↦
    ∑ j : Fin d, ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 ≤ W
  have hK_fib : ∀ u₂ ∈ A, #((torusGrid p d).filter fun u₁ ↦ P u₂ u₁) ≤ K := fun u₂ _ ↦
    Nat.le_floor (card_close_nat_vecs_le (M := p) hd hW u₂)
  rcases exists_torusPullback_pruned_card_bound hp hNp h2H hA hAH P hclose hK_fib with
    ⟨ω, _, hcard_nat⟩
  set S : Finset ℕ := pruneThreeAPs (torusPullback p N A ω)
  refine ⟨S, le_trans (pruneThreeAPs_subset _) (torusPullback_subset_Icc p N A ω),
    fun a ha b hb c hc hap ↦ pruneThreeAPs_threeAPFree ha hb hc hap, ?_⟩
  have hcard_real :
      (N : ℝ) * ((p : ℝ) ^ d * (#A : ℝ)) ≤
        ((p : ℝ) ^ d * (p : ℝ) ^ d) * (#S : ℝ) + (N : ℝ) ^ 2 * ((#A : ℝ) * (K : ℝ)) := by
    exact_mod_cast hcard_nat
  have hK_mul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hK_real (Nat.cast_nonneg #A))
    (show (0 : ℝ) ≤ (N : ℝ) ^ 2 by positivity)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos hp_pos d
  have hdiv := (div_le_iff₀ (mul_pos hpd_pos hpd_pos)).mpr (show
    (N : ℝ) * ((p : ℝ) ^ d * (#A : ℝ)) - (N : ℝ) ^ 2 * ((#A : ℝ) * Bnd) ≤
      (#S : ℝ) * ((p : ℝ) ^ d * (p : ℝ) ^ d) by linarith)
  have hpd_ne : (p : ℝ) ^ d ≠ 0 := ne_of_gt hpd_pos
  have hlhs_eq :
      ((N : ℝ) * ((p : ℝ) ^ d * (#A : ℝ)) - (N : ℝ) ^ 2 * ((#A : ℝ) * Bnd)) /
          ((p : ℝ) ^ d * (p : ℝ) ^ d) =
        ((N : ℝ) * (#A : ℝ)) / (p : ℝ) ^ d -
          ((N : ℝ) ^ 2 * (#A : ℝ)) / ((p : ℝ) ^ d * (p : ℝ) ^ d) * Bnd := by field_simp
  rwa [hlhs_eq] at hdiv

end Additive.ConvexShell.LatticeBallTorus

end
