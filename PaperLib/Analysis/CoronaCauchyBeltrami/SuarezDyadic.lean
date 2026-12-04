module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezGeometry

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polar Dyadic Tiling, Carleson Separation, and Zero-Set Partitions on $B(0, 1)$

Building on `PaperLib.Analysis.CoronaCauchyBeltrami.SuarezGeometry`, this module develops the
(under standard Lean axioms) dyadic Carleson-box machinery on the unit disc $B(0, 1) \subset
\mathbb{C}$:

1. **Polar dyadic tiling**: radial generations $n(z)$ ($2^{-(n+1)} < 1 - \|z\| \le 2^{-n}$),
   normalized polar angles $\mathrm{dyadicAngle}(z) \in [0, 1)$, dyadic top-halves $T(n, k)$,
   Carleson boxes $Q(n, k)$, uniform hyperbolic diameter on $T(n, k)$, and combinatorial
   disjoint-interval summation (`Complex.dyadic_disjoint_sum_le`).
2. **20-coloring & separation**: `Complex.dyadicCellColor` separates distinct cells of the same
   color by at least $1/2$ in pseudohyperbolic distance.
3. **Carleson + separation $\implies$ uniform finite Blaschke product lower bound**
   (`Complex.finset_prod_ge_of_carleson_and_separated`): feeds directly into Peter Jones
   interpolation (`Complex.exists_hInfty_apply_eq_of_finset_prod_ge`).
4. **Zero-set Carleson partition**
   (`Complex.exists_finite_partition_finset_prod_ge_of_sup_lowerBound`): partitions the zeros of
   $f \in H^\infty_b(B(0, 1))$ on a region where $\sup_{D_{\mathrm{ph}}(a, R_1)} |f| \ge \eta$
   into finitely many uniformly separated sets.

## Main declarations

- `Complex.dyadicRadGen`, `Complex.dyadicAngle`, `Complex.dyadicAngIdx`,
  `Complex.dyadicCellTop`, `Complex.dyadicCarlesonBox`, `Complex.cellSub`,
  `Complex.dyadicCellColor`
- `Complex.dyadic_disjoint_sum_le`, `Complex.pseudoHyperbolicExpr_le_of_same_dyadicCellTop`,
  `Complex.half_le_pseudoHyperbolicExpr_of_same_color_ne_cell`
- `Complex.finset_prod_ge_of_carleson_and_separated`
- `Complex.exists_finite_partition_finset_prod_ge_of_sup_lowerBound`
-/

@[expose] public section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace Complex

section DyadicCarlesonTiling

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (s₁ := t a) (s₂ := s.biUnion t) (f := f) fun b hb ↦ by
      rcases Finset.mem_union.mp hb with hba | hbs
      · exact hf a (Finset.mem_insert_self a s) b hba
      · obtain ⟨a', ha', hba'⟩ := Finset.mem_biUnion.mp hbs
        exact hf a' (Finset.mem_insert_of_mem ha') b hba'
    have h2 := ih fun a' ha' b hb ↦ hf a' (Finset.mem_insert_of_mem ha') b hb
    linarith

/-- Radial dyadic generation $n(z) \in \mathbb{N}$ of $z \in B(0, 1)$, uniquely characterized by
$2^{-(n+1)} < 1 - \|z\| \le 2^{-n}$. Returns `0` for $\|z\| \ge 1$. -/
noncomputable def dyadicRadGen (z : ℂ) : ℕ :=
  by
    classical
    exact if hz : ‖z‖ < 1 then
      Nat.find (show ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < 1 - ‖z‖ from by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hz) (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨n, by rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]⟩)
    else 0

/-- Explicit formula for `Complex.dyadicRadGen`. -/
theorem dyadicRadGen_def (z : ℂ) :
    dyadicRadGen z =
      by
        classical
        exact if hz : ‖z‖ < 1 then
          Nat.find (show ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < 1 - ‖z‖ from by
            obtain ⟨n, hn⟩ :=
              exists_pow_lt_of_lt_one (sub_pos.mpr hz) (by norm_num : (1 / 2 : ℝ) < 1)
            exact ⟨n, by rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]⟩)
        else 0 :=
  rfl

/-- Radial shell bounds $2^{-(n+1)} < 1 - \|z\| \le 2^{-n}$ for $n = \mathrm{dyadicRadGen}(z)$. -/
theorem dyadicRadGen_bounds {z : ℂ} (hz : ‖z‖ < 1) :
    (1 / 2 : ℝ) ^ (dyadicRadGen z + 1) < 1 - ‖z‖ ∧
      1 - ‖z‖ ≤ (1 / 2 : ℝ) ^ (dyadicRadGen z) := by
  classical
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < 1 - ‖z‖ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hz) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]⟩
  have hdef : dyadicRadGen z = Nat.find hex := by
    rw [dyadicRadGen_def, dite_eq_left_of_eq_true (eq_true hz)]
  rw [hdef]
  refine ⟨Nat.find_spec hex, ?_⟩
  cases hN : Nat.find hex with
  | zero => simp [norm_nonneg z]
  | succ m =>
    have hmin : ¬ (1 / 2 : ℝ) ^ (m + 1) < 1 - ‖z‖ :=
      Nat.find_min hex (by omega : m < Nat.find hex)
    exact not_lt.mp hmin

/-- Normalized polar angle $\mathrm{dyadicAngle}(z) \in [0, 1)$ satisfying
$z = \|z\| \exp(i (2\pi \cdot \mathrm{dyadicAngle}(z) - \pi))$. -/
noncomputable def dyadicAngle (z : ℂ) : ℝ :=
  by
    classical
    exact if Complex.arg z = Real.pi then 0 else (Complex.arg z + Real.pi) / (2 * Real.pi)

/-- Explicit formula for `Complex.dyadicAngle`. -/
theorem dyadicAngle_def (z : ℂ) :
    dyadicAngle z =
      by
        classical
        exact if Complex.arg z = Real.pi then 0
          else (Complex.arg z + Real.pi) / (2 * Real.pi) := rfl

/-- Range $[0, 1)$ of `Complex.dyadicAngle`. -/
theorem dyadicAngle_mem_Ico (z : ℂ) : dyadicAngle z ∈ Ico (0 : ℝ) 1 := by
  classical
  rw [dyadicAngle_def]
  split_ifs with h
  · exact ⟨le_rfl, zero_lt_one⟩
  · have hpi := Real.pi_pos
    have hlo := Complex.neg_pi_lt_arg z
    have hhi := lt_of_le_of_ne (Complex.arg_le_pi z) h
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Polar representation of $z \in \mathbb{C}$ using `Complex.dyadicAngle`. -/
theorem eq_norm_mul_exp_dyadicAngle (z : ℂ) :
    z = (‖z‖ : ℂ) *
      Complex.exp (((2 * Real.pi * dyadicAngle z - Real.pi : ℝ) : ℂ) * Complex.I) := by
  classical
  have harg : Complex.exp (((2 * Real.pi * dyadicAngle z - Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    rw [dyadicAngle_def]
    split_ifs with h
    · rw [h]
      simp only [mul_zero, zero_sub, Complex.ofReal_neg, neg_mul]
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq : 2 * Real.pi * ((Complex.arg z + Real.pi) / (2 * Real.pi)) - Real.pi =
          Complex.arg z := by field_simp [hpi]; ring
      rw [heq]
  rw [harg, Complex.norm_mul_exp_arg_mul_I]

/-- Angular dyadic cell index $k(z) = \lfloor 2^n \cdot \mathrm{dyadicAngle}(z) \rfloor$ at
generation $n$. -/
noncomputable def dyadicAngIdx (n : ℕ) (z : ℂ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ n * dyadicAngle z)

/-- Explicit formula for `Complex.dyadicAngIdx`. -/
theorem dyadicAngIdx_def (n : ℕ) (z : ℂ) :
    dyadicAngIdx n z = Nat.floor ((2 : ℝ) ^ n * dyadicAngle z) := rfl

/-- Bounds $k \cdot 2^{-n} \le \mathrm{dyadicAngle}(z) < (k + 1) \cdot 2^{-n}$ and $k < 2^n$ for
$k = \mathrm{dyadicAngIdx}(n, z)$. -/
theorem dyadicAngIdx_bounds (n : ℕ) (z : ℂ) :
    dyadicAngIdx n z < 2 ^ n ∧
      (dyadicAngIdx n z : ℝ) * (1 / 2 : ℝ) ^ n ≤ dyadicAngle z ∧
      dyadicAngle z < ((dyadicAngIdx n z : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
  have hmem := dyadicAngle_mem_Ico z
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnn : 0 ≤ (2 : ℝ) ^ n * dyadicAngle z := mul_nonneg h2pos.le hmem.1
  have hlt : (2 : ℝ) ^ n * dyadicAngle z < (2 ^ n : ℕ) := by
    push_cast
    exact (mul_lt_mul_iff_right₀ h2pos).mpr hmem.2 |>.trans_eq (mul_one _)
  have hk_lt : dyadicAngIdx n z < 2 ^ n := by
    rw [dyadicAngIdx_def]
    exact (Nat.floor_lt hnn).mpr hlt
  have h1 : (dyadicAngIdx n z : ℝ) ≤ (2 : ℝ) ^ n * dyadicAngle z := Nat.floor_le hnn
  have h2 : (2 : ℝ) ^ n * dyadicAngle z < (dyadicAngIdx n z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hinv : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
  refine ⟨hk_lt, ?_, ?_⟩
  · rw [hinv, mul_inv_le_iff₀ h2pos]; linarith
  · rw [hinv, lt_mul_inv_iff₀ h2pos]; linarith

/-- Top half $T(n, k)$ of the dyadic cell $(n, k)$ in $B(0, 1)$. -/
def dyadicCellTop (n k : ℕ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | dyadicRadGen z = n ∧ dyadicAngIdx n z = k}

/-- Membership characterization for `Complex.dyadicCellTop`. -/
@[simp]
theorem mem_dyadicCellTop_iff {n k : ℕ} {z : ℂ} :
    z ∈ dyadicCellTop n k ↔ z ∈ ball (0 : ℂ) 1 ∧ dyadicRadGen z = n ∧ dyadicAngIdx n z = k :=
  Iff.rfl

/-- Carleson box $Q(n, k)$ above the dyadic arc $[k 2^{-n}, (k + 1) 2^{-n})$. -/
def dyadicCarlesonBox (n k : ℕ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | 1 - ‖z‖ ≤ (1 / 2 : ℝ) ^ n ∧ dyadicAngIdx n z = k}

/-- Membership characterization for `Complex.dyadicCarlesonBox`. -/
@[simp]
theorem mem_dyadicCarlesonBox_iff {n k : ℕ} {z : ℂ} :
    z ∈ dyadicCarlesonBox n k ↔
      z ∈ ball (0 : ℂ) 1 ∧ 1 - ‖z‖ ≤ (1 / 2 : ℝ) ^ n ∧ dyadicAngIdx n z = k :=
  Iff.rfl

/-- Every point of $T(n, k)$ belongs to $Q(n, k)$. -/
theorem dyadicCellTop_subset_dyadicCarlesonBox (n k : ℕ) :
    dyadicCellTop n k ⊆ dyadicCarlesonBox n k := by
  rintro z ⟨hz, hn, hk⟩
  exact ⟨hz, hn ▸ (dyadicRadGen_bounds (mem_ball_zero_iff.mp hz)).2, hk⟩

/-- Ancestor relation on dyadic cells: $(m, j) \preceq (n, k)$ iff $n \le m$ and
$\lfloor j / 2^{m - n} \rfloor = k$. -/
def cellSub (p q : ℕ × ℕ) : Prop :=
  q.1 ≤ p.1 ∧ p.2 / 2 ^ (p.1 - q.1) = q.2

/-- Explicit characterization of `Complex.cellSub`. -/
@[simp]
theorem cellSub_iff (p q : ℕ × ℕ) :
    cellSub p q ↔ q.1 ≤ p.1 ∧ p.2 / 2 ^ (p.1 - q.1) = q.2 := Iff.rfl

private lemma dyadicSub_refl (p : ℕ × ℕ) : cellSub p p := by simp

private lemma dyadicSub_trans {p q r : ℕ × ℕ} (hpq : cellSub p q) (hqr : cellSub q r) :
    cellSub p r := by
  have h1 := hpq.1
  have h2 := hqr.1
  refine ⟨h2.trans h1, ?_⟩
  have hexp : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := by omega
  rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, hpq.2, hqr.2]

private lemma dyadicSub_antisymm {p q : ℕ × ℕ} (hpq : cellSub p q) (hqp : cellSub q p) :
    p = q := by
  have h1 : p.1 = q.1 := le_antisymm hqp.1 hpq.1
  have h2 : p.2 = q.2 := by
    have := hpq.2
    rw [h1, Nat.sub_self, pow_zero, Nat.div_one] at this
    exact this
  exact Prod.ext h1 h2

private lemma dyadicAngIdx_eq_div_of_le {m n : ℕ} (hnm : n ≤ m) (z : ℂ) :
    dyadicAngIdx n z = dyadicAngIdx m z / 2 ^ (m - n) := by
  set km := dyadicAngIdx m z
  set kn := dyadicAngIdx n z
  set d := 2 ^ (m - n)
  have hd_pos : 0 < d := by positivity
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ n * (d : ℝ) := by
    dsimp only [d]; push_cast; rw [← pow_add, Nat.add_sub_of_le hnm]
  have h1 : (km : ℝ) ≤ (2 : ℝ) ^ m * dyadicAngle z :=
    Nat.floor_le (mul_nonneg (by positivity) (dyadicAngle_mem_Ico z).1)
  have h2 : (2 : ℝ) ^ m * dyadicAngle z < (km : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : (kn : ℝ) ≤ (2 : ℝ) ^ n * dyadicAngle z :=
    Nat.floor_le (mul_nonneg (by positivity) (dyadicAngle_mem_Ico z).1)
  have h4 : (2 : ℝ) ^ n * dyadicAngle z < (kn : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : kn * d ≤ km := by
    have hlt_r : ((kn * d : ℕ) : ℝ) < (km : ℝ) + 1 := by
      push_cast; rw [hpow] at h2; nlinarith [show (0 : ℝ) < (d : ℝ) by positivity]
    have hlt_n : kn * d < km + 1 := by exact_mod_cast hlt_r
    omega
  have hhi : km < (kn + 1) * d := by
    have hlt_r : (km : ℝ) < (((kn + 1) * d : ℕ) : ℝ) := by
      push_cast; rw [hpow] at h1; nlinarith [show (0 : ℝ) < (d : ℝ) by positivity]
    exact_mod_cast hlt_r
  symm
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd_pos).mpr hhi))
    ((Nat.le_div_iff_mul_le hd_pos).mpr hlo)

/-- Membership in $Q(n, k)$ is equivalent to the cell of $z$ being a descendant of $(n, k)$. -/
theorem mem_dyadicCarlesonBox_iff_dyadicSub {n k : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z ∈ dyadicCarlesonBox n k ↔
      cellSub (dyadicRadGen z, dyadicAngIdx (dyadicRadGen z) z) (n, k) := by
  have hrad := dyadicRadGen_bounds (mem_ball_zero_iff.mp hz)
  constructor
  · rintro ⟨_, hle, hk⟩
    have hnm : n ≤ dyadicRadGen z := by
      by_contra hlt
      push Not at hlt
      have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (dyadicRadGen z + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    exact ⟨hnm, (dyadicAngIdx_eq_div_of_le hnm z).symm.trans hk⟩
  · rintro ⟨hnm, hdiv⟩
    refine ⟨hz, hrad.2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm), ?_⟩
    rw [dyadicAngIdx_eq_div_of_le hnm z, hdiv]

/-- Purely combinatorial disjoint dyadic-interval sum bound: if $M$ is a finite set of pairwise
incomparable dyadic cells contained in $(n, k)$, then $\sum_{p \in M} 2^{-p_1} \le 2^{-n}$. -/
theorem dyadic_disjoint_sum_le {n k : ℕ} {M : Finset (ℕ × ℕ)}
    (hsub : ∀ p ∈ M, cellSub p (n, k))
    (hincomp : ∀ p ∈ M, ∀ q ∈ M, cellSub p q → p = q) :
    ∑ p ∈ M, (1 / 2 : ℝ) ^ p.1 ≤ (1 / 2 : ℝ) ^ n := by
  classical
  let L : ℕ := max n (M.sup Prod.fst)
  have hnL : n ≤ L := le_max_left _ _
  have hpL : ∀ p ∈ M, p.1 ≤ L := fun p hp ↦
    (Finset.le_sup (f := Prod.fst) hp).trans (le_max_right _ _)
  let seg : ℕ × ℕ → Finset ℕ := fun p ↦
    Finset.Ico (p.2 * 2 ^ (L - p.1)) ((p.2 + 1) * 2 ^ (L - p.1))
  have hseg_div : ∀ p ∈ M, ∀ x ∈ seg p, x / 2 ^ (L - p.1) = p.2 := fun p _ x hx ↦ by
    rw [Finset.mem_Ico] at hx
    have hpos : 0 < 2 ^ (L - p.1) := by positivity
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr hx.2))
      ((Nat.le_div_iff_mul_le hpos).mpr hx.1)
  have hdisj : (M : Set (ℕ × ℕ)).PairwiseDisjoint seg := by
    intro p hp q hq hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxp hxq
    have hpx := hseg_div p hp x hxp
    have hqx := hseg_div q hq x hxq
    rcases le_total p.1 q.1 with hle | hle
    · have hsub_qp : cellSub q p := by
        refine ⟨hle, ?_⟩
        have hexp : L - p.1 = (L - q.1) + (q.1 - p.1) := by
          have := hpL p hp; have := hpL q hq; omega
        rw [← hqx, Nat.div_div_eq_div_mul, ← pow_add, ← hexp, hpx]
      exact hpq (hincomp q hq p hp hsub_qp).symm
    · have hsub_pq : cellSub p q := by
        refine ⟨hle, ?_⟩
        have hexp : L - q.1 = (L - p.1) + (p.1 - q.1) := by
          have := hpL p hp; have := hpL q hq; omega
        rw [← hpx, Nat.div_div_eq_div_mul, ← pow_add, ← hexp, hqx]
      exact hpq (hincomp p hp q hq hsub_pq)
  have hbiUnion_sub : M.biUnion seg ⊆ seg (n, k) := by
    intro x hx
    obtain ⟨p, hpM, hxp⟩ := Finset.mem_biUnion.mp hx
    have hpx := hseg_div p hpM x hxp
    have hpn := hsub p hpM
    have hnp : n ≤ p.1 := hpn.1
    have hpL_le : p.1 ≤ L := hpL p hpM
    have hexp : L - n = (L - p.1) + (p.1 - n) := by omega
    have hdiv_x : x / 2 ^ (L - n) = k := by
      rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, hpx, hpn.2]
    have hpos : 0 < 2 ^ (L - n) := by positivity
    rw [Finset.mem_Ico]
    exact ⟨by rw [← hdiv_x]; exact Nat.div_mul_le_self x _,
      by rw [← hdiv_x]; exact (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)⟩
  have hcard : ∑ p ∈ M, 2 ^ (L - p.1) ≤ 2 ^ (L - n) := by
    have h1 : (M.biUnion seg).card = ∑ p ∈ M, (seg p).card := Finset.card_biUnion hdisj
    have h2 : (M.biUnion seg).card ≤ (seg (n, k)).card := Finset.card_le_card hbiUnion_sub
    have h3 : ∀ p : ℕ × ℕ, (seg p).card = 2 ^ (L - p.1) := fun p ↦ by
      dsimp only [seg]
      rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [h1, h3] at h2
    simpa [h3] using h2
  have hcard_r : ∑ p ∈ M, ((2 : ℝ) ^ (L - p.1)) ≤ (2 : ℝ) ^ (L - n) := by
    exact_mod_cast hcard
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hterm : ∀ p ∈ M, (1 / 2 : ℝ) ^ p.1 = (2 : ℝ) ^ (L - p.1) / (2 : ℝ) ^ L := by
    intro p hp
    have hle := hpL p hp
    rw [one_div, inv_pow, eq_div_iff h2L.ne',
      show (2 : ℝ) ^ L = (2 : ℝ) ^ (L - p.1) * (2 : ℝ) ^ p.1 by
        rw [← pow_add, Nat.sub_add_cancel hle]]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    show (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (L - n) / (2 : ℝ) ^ L by
      rw [one_div, inv_pow, eq_div_iff h2L.ne',
        show (2 : ℝ) ^ L = (2 : ℝ) ^ (L - n) * (2 : ℝ) ^ n by
          rw [← pow_add, Nat.sub_add_cancel hnL]]
      field_simp]
  exact div_le_div_of_nonneg_right hcard_r h2L.le

private lemma norm_exp_I_sub_exp_I_le (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ ≤ |α - β| := by
  have h1 : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp (((α + β) / 2 : ℝ) * Complex.I) *
        (Complex.exp (((α - β) / 2 : ℝ) * Complex.I) -
          Complex.exp (-(((α - β) / 2 : ℝ) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  have h2 : Complex.exp (((α - β) / 2 : ℝ) * Complex.I) -
      Complex.exp (-(((α - β) / 2 : ℝ) * Complex.I)) =
      ((2 * Real.sin ((α - β) / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, show -((((α - β) / 2 : ℝ) : ℂ) * Complex.I) =
        (((-((α - β) / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin := Real.abs_sin_le_abs (x := (α - β) / 2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
  linarith

/-- Euclidean diameter bound on a Carleson box $Q(n, k)$: for all $z, w \in Q(n, k)$,
$\|z - w\| \le 9 \cdot 2^{-n}$. -/
theorem norm_sub_le_of_mem_dyadicCarlesonBox {n k : ℕ} {z w : ℂ}
    (hz : z ∈ dyadicCarlesonBox n k) (hw : w ∈ dyadicCarlesonBox n k) :
    ‖z - w‖ ≤ 9 * (1 / 2 : ℝ) ^ n := by
  have hzb := dyadicAngIdx_bounds n z
  have hwb := dyadicAngIdx_bounds n w
  rw [hz.2.2] at hzb
  rw [hw.2.2] at hwb
  have hdt : |dyadicAngle z - dyadicAngle w| ≤ (1 / 2 : ℝ) ^ n :=
    abs_sub_le_iff.mpr ⟨by linarith [hzb.2.2, hwb.2.1], by linarith [hwb.2.2, hzb.2.1]⟩
  have hpi : Real.pi < 4 := Real.pi_lt_four
  let e_z := Complex.exp (((2 * Real.pi * dyadicAngle z - Real.pi : ℝ) : ℂ) * Complex.I)
  let e_w := Complex.exp (((2 * Real.pi * dyadicAngle w - Real.pi : ℝ) : ℂ) * Complex.I)
  have hez : ‖e_z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he_diff : ‖e_z - e_w‖ ≤ 8 * (1 / 2 : ℝ) ^ n := by
    have h1 := norm_exp_I_sub_exp_I_le (2 * Real.pi * dyadicAngle z - Real.pi)
      (2 * Real.pi * dyadicAngle w - Real.pi)
    have h2 : |(2 * Real.pi * dyadicAngle z - Real.pi) - (2 * Real.pi * dyadicAngle w - Real.pi)| =
        2 * Real.pi * |dyadicAngle z - dyadicAngle w| := by
      rw [show (2 * Real.pi * dyadicAngle z - Real.pi) - (2 * Real.pi * dyadicAngle w - Real.pi) =
          (2 * Real.pi) * (dyadicAngle z - dyadicAngle w) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [h2] at h1
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    nlinarith [abs_nonneg (dyadicAngle z - dyadicAngle w)]
  have hdecomp : z - w =
      ((‖z‖ - ‖w‖ : ℝ) : ℂ) * e_z + (‖w‖ : ℂ) * (e_z - e_w) := by
    conv_lhs => rw [eq_norm_mul_exp_dyadicAngle z, eq_norm_mul_exp_dyadicAngle w]
    dsimp only [e_z, e_w]
    push_cast
    ring
  have hdr : |‖z‖ - ‖w‖| ≤ (1 / 2 : ℝ) ^ n := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
    exact abs_sub_le_iff.mpr ⟨by linarith [hw.2.1], by linarith [hz.2.1]⟩
  calc ‖z - w‖
      ≤ ‖((‖z‖ - ‖w‖ : ℝ) : ℂ) * e_z‖ + ‖(‖w‖ : ℂ) * (e_z - e_w)‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = |‖z‖ - ‖w‖| * 1 + ‖w‖ * ‖e_z - e_w‖ := by
        rw [norm_mul, norm_mul, hez, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_of_nonneg (norm_nonneg w)]
    _ ≤ (1 / 2 : ℝ) ^ n * 1 + 1 * (8 * (1 / 2 : ℝ) ^ n) := by
        have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw.1).le
        nlinarith [norm_nonneg (e_z - e_w)]
    _ = 9 * (1 / 2 : ℝ) ^ n := by ring

/-- Uniform pseudohyperbolic diameter bound on every dyadic top-half $T(n, k)$:
$\rho(z, w) \le \sqrt{499/500} < 1$. -/
theorem pseudoHyperbolicExpr_le_of_same_dyadicCellTop {n k : ℕ} {z w : ℂ}
    (hz : z ∈ dyadicCellTop n k) (hw : w ∈ dyadicCellTop n k) :
    TauCeti.pseudoHyperbolicExpr z w ≤ Real.sqrt (499 / 500) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have hzr := dyadicRadGen_bounds hz_lt
  have hwr := dyadicRadGen_bounds hw_lt
  rw [hz.2.1] at hzr
  rw [hw.2.1] at hwr
  have hzw : ‖z - w‖ ≤ 9 * (1 / 2 : ℝ) ^ n := norm_sub_le_of_mem_dyadicCarlesonBox
    (dyadicCellTop_subset_dyadicCarlesonBox n k hz)
    (dyadicCellTop_subset_dyadicCarlesonBox n k hw)
  have hden_le : ‖1 - starRingEnd ℂ w * z‖ ≤ 11 * (1 / 2 : ℝ) ^ n := by
    have hident : 1 - starRingEnd ℂ w * z =
        ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ w * (w - z) := by
      push_cast; rw [← Complex.mul_conj']; ring
    calc ‖1 - starRingEnd ℂ w * z‖
        ≤ ‖((1 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ + ‖starRingEnd ℂ w * (w - z)‖ := by
          rw [hident]; exact norm_add_le _ _
      _ = (1 - ‖w‖ ^ 2) + ‖w‖ * ‖z - w‖ := by
          rw [Complex.norm_of_nonneg (by nlinarith [norm_nonneg w]), norm_mul, Complex.norm_conj,
            norm_sub_rev]
      _ ≤ 2 * (1 / 2 : ℝ) ^ n + 1 * (9 * (1 / 2 : ℝ) ^ n) := by
          nlinarith [norm_nonneg w, hwr.2, norm_nonneg (z - w)]
      _ = 11 * (1 / 2 : ℝ) ^ n := by ring
  have hnum_ge :
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have hz1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hzr.1]
    have hw1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwr.1]
    have hmul := mul_le_mul hz1 hw1 (by positivity) (by nlinarith [norm_nonneg z])
    have hpow : (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) =
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by rw [pow_succ]; ring
    linarith
  have hden_pos : 0 < ‖1 - starRingEnd ℂ w * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz_lt.le hw_lt
  have h1sub : (1 / 500 : ℝ) ≤ 1 - TauCeti.pseudoHyperbolicExpr z w ^ 2 := by
    rw [one_sub_pseudoHyperbolicExpr_sq hz_lt hw_lt]
    have h1 : (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 / (11 * (1 / 2 : ℝ) ^ n) ^ 2 ≤
        (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 :=
      (div_le_div_of_nonneg_right hnum_ge (by positivity)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (by nlinarith [norm_nonneg z])
          (by nlinarith [norm_nonneg w])) (pow_pos hden_pos 2)
          (pow_le_pow_left₀ hden_pos.le hden_le 2))
    have h2 : (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 / (11 * (1 / 2 : ℝ) ^ n) ^ 2 = 1 / 484 := by
      have hp : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hp]
      norm_num
    linarith
  have hsq : TauCeti.pseudoHyperbolicExpr z w ^ 2 ≤ 499 / 500 := by linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma two_mul_le_norm_one_sub_conj_mul_of_angle_sep {a b : ℂ} {d : ℝ}
    (ha_lo : 1 / 2 ≤ ‖a‖) (hb_lo : 1 / 2 ≤ ‖b‖) (hd0 : 0 ≤ d)
    (hd1 : d ≤ |dyadicAngle a - dyadicAngle b|)
    (hd2 : d ≤ 1 - |dyadicAngle a - dyadicAngle b|) :
    2 * d ≤ ‖1 - starRingEnd ℂ a * b‖ := by
  let ta := dyadicAngle a
  let tb := dyadicAngle b
  have hta := dyadicAngle_mem_Ico a
  have htb := dyadicAngle_mem_Ico b
  have habs_lt1 : |ta - tb| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hta.2, htb.1],
    by linarith [htb.2, hta.1]⟩
  have hprod : starRingEnd ℂ a * b =
      ((‖a‖ * ‖b‖ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (tb - ta) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [eq_norm_mul_exp_dyadicAngle a, eq_norm_mul_exp_dyadicAngle b]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc (‖a‖ : ℂ) *
            Complex.exp (((2 * Real.pi * dyadicAngle a - Real.pi : ℝ) : ℂ) * -Complex.I) *
            ((‖b‖ : ℂ) *
              Complex.exp (((2 * Real.pi * dyadicAngle b - Real.pi : ℝ) : ℂ) * Complex.I))
        = ((‖a‖ : ℂ) * (‖b‖ : ℂ)) *
            (Complex.exp (((2 * Real.pi * dyadicAngle a - Real.pi : ℝ) : ℂ) * -Complex.I) *
              Complex.exp (((2 * Real.pi * dyadicAngle b - Real.pi : ℝ) : ℂ) * Complex.I)) := by
          ring
      _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (tb - ta) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.ofReal_mul, ← Complex.exp_add]
          congr 2
          dsimp only [ta, tb]
          push_cast
          ring
  let r : ℝ := ‖a‖ * ‖b‖
  let φ : ℝ := 2 * Real.pi * (tb - ta)
  have hr_ge : 1 / 4 ≤ r := by dsimp only [r]; nlinarith
  have hnorm_sq : ‖1 - starRingEnd ℂ a * b‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * (Real.sin (φ / 2)) ^ 2 := by
    rw [hprod, Complex.exp_mul_I]
    have hre : (1 - (r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)).re =
        1 - r * Real.cos φ := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have him : (1 - (r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)).im =
        -(r * Real.sin φ) := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcs : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hcos : Real.cos φ = 1 - 2 * (Real.sin (φ / 2)) ^ 2 := by
      have := Real.cos_two_mul (φ / 2)
      rw [mul_div_cancel₀ φ (by norm_num : (2 : ℝ) ≠ 0)] at this
      have := Real.cos_sq_add_sin_sq (φ / 2)
      linarith
    nlinarith
  have hsin_ge : 2 * d ≤ |Real.sin (φ / 2)| := by
    have hφ2 : φ / 2 = Real.pi * (tb - ta) := by dsimp only [φ]; ring
    have habs_sin : |Real.sin (φ / 2)| = |Real.sin (Real.pi * |ta - tb|)| := by
      rw [hφ2]
      rcases le_total ta tb with h | h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [abs_of_nonneg (sub_nonneg.mpr h),
          show Real.pi * (tb - ta) = -(Real.pi * (ta - tb)) by ring, Real.sin_neg, abs_neg]
    rw [habs_sin]
    let x : ℝ := min |ta - tb| (1 - |ta - tb|)
    have hx_nn : 0 ≤ x := le_min (abs_nonneg _) (by linarith)
    have hx_le : x ≤ 1 / 2 := by
      by_cases h : |ta - tb| ≤ 1 / 2
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have hdx : d ≤ x := le_min hd1 hd2
    have hsin_eq : Real.sin (Real.pi * |ta - tb|) = Real.sin (Real.pi * x) := by
      by_cases h : |ta - tb| ≤ 1 - |ta - tb|
      · simp [x, min_eq_left h]
      · simp only [x, min_eq_right (le_of_not_ge h)]
        rw [mul_sub, mul_one, Real.sin_pi_sub]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rw [hsin_eq, abs_of_nonneg hsin_nn]
    have hmul := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith [Real.pi_pos])
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [hpi_ne]
    linarith
  have hsq : (2 * d) ^ 2 ≤ ‖1 - starRingEnd ℂ a * b‖ ^ 2 := by
    rw [hnorm_sq]
    have h1 : (2 * d) ^ 2 ≤ (Real.sin (φ / 2)) ^ 2 := by
      have := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hsin_ge
      rwa [sq_abs] at this
    nlinarith [sq_nonneg (1 - r), sq_nonneg (Real.sin (φ / 2))]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

/-- 20-coloring of dyadic cells $(n, k)$ into `Fin 4 × Fin 5` separating distinct cells of the
same color by at least $1/2$ in pseudohyperbolic distance. -/
def dyadicCellColor (n k : ℕ) : Fin 4 × Fin 5 :=
  (⟨n % 4, Nat.mod_lt n (by norm_num)⟩,
   if 2 ^ n ≤ 5 then ⟨k % 5, Nat.mod_lt k (by norm_num)⟩
   else if k + 1 = 2 ^ n then ⟨4, by norm_num⟩
   else if k + 2 = 2 ^ n then ⟨3, by norm_num⟩
   else ⟨k % 3, (Nat.mod_lt k (by norm_num)).trans (by norm_num)⟩)

/-- Definitional formula for `Complex.dyadicCellColor`. -/
theorem dyadicCellColor_def (n k : ℕ) :
    dyadicCellColor n k =
      (⟨n % 4, Nat.mod_lt n (by norm_num)⟩,
       if 2 ^ n ≤ 5 then ⟨k % 5, Nat.mod_lt k (by norm_num)⟩
       else if k + 1 = 2 ^ n then ⟨4, by norm_num⟩
       else if k + 2 = 2 ^ n then ⟨3, by norm_num⟩
       else ⟨k % 3, (Nat.mod_lt k (by norm_num)).trans (by norm_num)⟩) := rfl

/-- Distinct dyadic cells with the same `dyadicCellColor` have pairwise pseudohyperbolic distance
at least $1/2$. -/
theorem half_le_pseudoHyperbolicExpr_of_same_color_ne_cell {n₁ k₁ n₂ k₂ : ℕ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ dyadicCellTop n₁ k₁) (hz₂ : z₂ ∈ dyadicCellTop n₂ k₂)
    (hcol : dyadicCellColor n₁ k₁ = dyadicCellColor n₂ k₂)
    (hne : (n₁, k₁) ≠ (n₂, k₂)) :
    1 / 2 ≤ TauCeti.pseudoHyperbolicExpr z₁ z₂ := by
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁.1
  have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂.1
  have hr₁ := dyadicRadGen_bounds hz₁_lt; rw [hz₁.2.1] at hr₁
  have hr₂ := dyadicRadGen_bounds hz₂_lt; rw [hz₂.2.1] at hr₂
  have hcol1 : n₁ % 4 = n₂ % 4 := by
    have := congrArg (fun p : Fin 4 × Fin 5 ↦ p.1.1) hcol
    simpa [dyadicCellColor] using this
  by_cases hn_eq : n₁ = n₂
  · subst hn_eq
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (Prod.ext rfl h)
    have hk₁_lt : k₁ < 2 ^ n₁ := hz₁.2.2 ▸ (dyadicAngIdx_bounds n₁ z₁).1
    have hk₂_lt : k₂ < 2 ^ n₁ := hz₂.2.2 ▸ (dyadicAngIdx_bounds n₁ z₂).1
    have hcol2 := congrArg (fun p : Fin 4 × Fin 5 ↦ p.2.1) hcol
    dsimp only [dyadicCellColor] at hcol2
    by_cases h5 : 2 ^ n₁ ≤ 5
    · simp only [h5, ↓reduceIte] at hcol2
      have h1 : k₁ % 5 = k₁ := Nat.mod_eq_of_lt (by omega)
      have h2 : k₂ % 5 = k₂ := Nat.mod_eq_of_lt (by omega)
      omega
    · simp only [h5, ↓reduceIte] at hcol2
      have hn3 : 3 ≤ n₁ := by
        by_contra hlt; push Not at hlt
        have : 2 ^ n₁ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hk_gap :
          (k₁ + 3 ≤ k₂ ∧ k₂ + 2 < 2 ^ n₁) ∨ (k₂ + 3 ≤ k₁ ∧ k₁ + 2 < 2 ^ n₁) := by
        split_ifs at hcol2 <;> simp only at hcol2 <;> omega
      have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n₁ := by positivity
      have hsep : 2 * (1 / 2 : ℝ) ^ n₁ ≤ |dyadicAngle z₁ - dyadicAngle z₂| ∧
          2 * (1 / 2 : ℝ) ^ n₁ ≤ 1 - |dyadicAngle z₁ - dyadicAngle z₂| := by
        have hb₁ := dyadicAngIdx_bounds n₁ z₁; rw [hz₁.2.2] at hb₁
        have hb₂ := dyadicAngIdx_bounds n₁ z₂; rw [hz₂.2.2] at hb₂
        have hpow_eq : (2 ^ n₁ : ℝ) * (1 / 2 : ℝ) ^ n₁ = 1 := by
          rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
        rcases hk_gap with ⟨hgap, htop⟩ | ⟨hgap, htop⟩
        · have hdiff_lo : 2 * (1 / 2 : ℝ) ^ n₁ ≤ dyadicAngle z₂ - dyadicAngle z₁ := by
            have hk12 : (k₁ : ℝ) + 3 ≤ (k₂ : ℝ) := by exact_mod_cast hgap
            nlinarith [hb₁.2.2, hb₂.2.1]
          have hdiff_hi : dyadicAngle z₂ - dyadicAngle z₁ ≤ 1 - 2 * (1 / 2 : ℝ) ^ n₁ := by
            have hk2top : (k₂ : ℝ) + 3 ≤ (2 ^ n₁ : ℝ) := by exact_mod_cast htop
            have hk1_nn : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
            nlinarith [hb₁.2.1, hb₂.2.2, hpow_eq]
          have habs :
              |dyadicAngle z₁ - dyadicAngle z₂| = dyadicAngle z₂ - dyadicAngle z₁ := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          rw [habs]; exact ⟨hdiff_lo, by linarith⟩
        · have hdiff_lo : 2 * (1 / 2 : ℝ) ^ n₁ ≤ dyadicAngle z₁ - dyadicAngle z₂ := by
            have hk21 : (k₂ : ℝ) + 3 ≤ (k₁ : ℝ) := by exact_mod_cast hgap
            nlinarith [hb₂.2.2, hb₁.2.1]
          have hdiff_hi : dyadicAngle z₁ - dyadicAngle z₂ ≤ 1 - 2 * (1 / 2 : ℝ) ^ n₁ := by
            have hk1top : (k₁ : ℝ) + 3 ≤ (2 ^ n₁ : ℝ) := by exact_mod_cast htop
            have hk2_nn : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
            nlinarith [hb₂.2.1, hb₁.2.2, hpow_eq]
          have habs :
              |dyadicAngle z₁ - dyadicAngle z₂| = dyadicAngle z₁ - dyadicAngle z₂ :=
            abs_of_nonneg (by linarith)
          rw [habs]; exact ⟨hdiff_lo, by linarith⟩
      have h12_n : (1 / 2 : ℝ) ^ n₁ ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ n₁)).trans_eq
          (pow_one _)
      have hz₁_lo : 1 / 2 ≤ ‖z₁‖ := by linarith [hr₁.2]
      have hz₂_lo : 1 / 2 ≤ ‖z₂‖ := by linarith [hr₂.2]
      have hden_ge : 4 * (1 / 2 : ℝ) ^ n₁ ≤ ‖1 - starRingEnd ℂ z₂ * z₁‖ := by
        have h := two_mul_le_norm_one_sub_conj_mul_of_angle_sep (d := 2 * (1 / 2 : ℝ) ^ n₁)
          hz₂_lo hz₁_lo (by positivity) (by rw [abs_sub_comm]; exact hsep.1)
          (by rw [abs_sub_comm]; exact hsep.2)
        linarith
      have h1sub : 1 - TauCeti.pseudoHyperbolicExpr z₁ z₂ ^ 2 ≤ 1 / 4 := by
        rw [one_sub_pseudoHyperbolicExpr_sq hz₁_lt hz₂_lt]
        have hnum : (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) ≤ 4 * ((1 / 2 : ℝ) ^ n₁) ^ 2 := by
          have ha1 : 1 - ‖z₁‖ ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ n₁ := by
            nlinarith [norm_nonneg z₁, hr₁.2]
          have hb1 : 1 - ‖z₂‖ ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ n₁ := by
            nlinarith [norm_nonneg z₂, hr₂.2]
          have hmul := mul_le_mul ha1 hb1 (by nlinarith [norm_nonneg z₂]) (by positivity)
          linarith
        have hden_pos : 0 < ‖1 - starRingEnd ℂ z₂ * z₁‖ :=
          TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz₁_lt.le hz₂_lt
        calc (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / ‖1 - starRingEnd ℂ z₂ * z₁‖ ^ 2
            ≤ 4 * ((1 / 2 : ℝ) ^ n₁) ^ 2 / ‖1 - starRingEnd ℂ z₂ * z₁‖ ^ 2 :=
              div_le_div_of_nonneg_right hnum (pow_pos hden_pos 2).le
          _ ≤ 4 * ((1 / 2 : ℝ) ^ n₁) ^ 2 / (4 * (1 / 2 : ℝ) ^ n₁) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ (by positivity) hden_ge 2)
          _ = 1 / 4 := by
              have hp : (1 / 2 : ℝ) ^ n₁ ≠ 0 := by positivity
              field_simp [hp]
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ TauCeti.pseudoHyperbolicExpr z₁ z₂ ^ 2 := by linarith
      exact (sq_le_sq₀ (by norm_num) (TauCeti.pseudoHyperbolicExpr_nonneg _ _)).mp hsq
  · have haux : ∀ {m₁ m₂ : ℕ} {w₁ w₂ : ℂ}, ‖w₁‖ < 1 → ‖w₂‖ < 1 →
        (1 / 2 : ℝ) ^ (m₁ + 1) < 1 - ‖w₁‖ → 1 - ‖w₂‖ ≤ (1 / 2 : ℝ) ^ m₂ →
        m₁ + 4 ≤ m₂ → 1 / 2 ≤ TauCeti.pseudoHyperbolicExpr w₁ w₂ := by
      intro m₁ m₂ w₁ w₂ hw₁ hw₂ hr1 hr2 hgap
      have hratio : 1 - ‖w₂‖ ≤ (1 / 8 : ℝ) * (1 - ‖w₁‖) := by
        have hpow : (1 / 2 : ℝ) ^ m₂ ≤ (1 / 2 : ℝ) ^ (m₁ + 4) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hgap
        have hrew : (1 / 2 : ℝ) ^ (m₁ + 4) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (m₁ + 1) := by
          rw [show m₁ + 4 = (m₁ + 1) + 3 by omega, pow_add]; norm_num; ring
        linarith
      have hden_ge : 1 - ‖w₁‖ ≤ ‖1 - starRingEnd ℂ w₂ * w₁‖ := by
        have htri := norm_sub_le (1 - starRingEnd ℂ w₂ * w₁) (-(starRingEnd ℂ w₂ * w₁))
        rw [show (1 - starRingEnd ℂ w₂ * w₁) - (-(starRingEnd ℂ w₂ * w₁)) = 1 by ring,
          norm_one, norm_neg, norm_mul, Complex.norm_conj] at htri
        nlinarith [norm_nonneg w₁, norm_nonneg w₂]
      have h1sub : 1 - TauCeti.pseudoHyperbolicExpr w₁ w₂ ^ 2 ≤ 1 / 2 := by
        rw [one_sub_pseudoHyperbolicExpr_sq hw₁ hw₂]
        have hden_pos : 0 < ‖1 - starRingEnd ℂ w₂ * w₁‖ :=
          TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw₁.le hw₂
        have ha1 : 1 - ‖w₁‖ ^ 2 ≤ 2 * (1 - ‖w₁‖) := by nlinarith [norm_nonneg w₁]
        have hb1 : 1 - ‖w₂‖ ^ 2 ≤ 2 * (1 - ‖w₂‖) := by nlinarith [norm_nonneg w₂]
        have hnum : (1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2) ≤ 4 * (1 - ‖w₁‖) * (1 - ‖w₂‖) := by
          have hm := mul_le_mul ha1 hb1 (by nlinarith [norm_nonneg w₂])
            (by linarith [sub_pos.mpr hw₁])
          linarith
        have hnum_nn : 0 ≤ 4 * (1 - ‖w₁‖) * (1 - ‖w₂‖) := by
          have := sub_pos.mpr hw₁; have := sub_pos.mpr hw₂; positivity
        calc (1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2) / ‖1 - starRingEnd ℂ w₂ * w₁‖ ^ 2
            ≤ 4 * (1 - ‖w₁‖) * (1 - ‖w₂‖) / (1 - ‖w₁‖) ^ 2 :=
              (div_le_div_of_nonneg_right hnum (pow_pos hden_pos 2).le).trans
                (div_le_div_of_nonneg_left hnum_nn (pow_pos (sub_pos.mpr hw₁) 2)
                  (pow_le_pow_left₀ (sub_pos.mpr hw₁).le hden_ge 2))
          _ ≤ 4 * (1 - ‖w₁‖) * ((1 / 8 : ℝ) * (1 - ‖w₁‖)) / (1 - ‖w₁‖) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hratio (by linarith [sub_pos.mpr hw₁]))
                (pow_pos (sub_pos.mpr hw₁) 2).le
          _ = 1 / 2 := by
              have hne : 1 - ‖w₁‖ ≠ 0 := (sub_pos.mpr hw₁).ne'
              field_simp [hne]
              norm_num
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ TauCeti.pseudoHyperbolicExpr w₁ w₂ ^ 2 := by linarith
      exact (sq_le_sq₀ (by norm_num) (TauCeti.pseudoHyperbolicExpr_nonneg _ _)).mp hsq
    rcases lt_or_gt_of_ne hn_eq with hlt | hgt
    · exact haux hz₁_lt hz₂_lt hr₁.1 hr₂.2 (by omega)
    · rw [TauCeti.pseudoHyperbolicExpr_comm]
      exact haux hz₂_lt hz₁_lt hr₂.1 hr₁.2 (by omega)

/-- **Carleson + hyperbolic separation $\implies$ uniform finite Blaschke product lower bound**:
if $S \subset B(0, 1)$ has pairwise pseudohyperbolic separation $\ge 1/2$ and Carleson constant
$C > 0$ on every dyadic box $Q(n, k)$, then for every finite $F \subseteq S$ and $a \in F$,
$e^{-192 C} \le \prod_{b \in F.\mathrm{erase}\ a} \rho(b, a)$. -/
theorem finset_prod_ge_of_carleson_and_separated {S : Set ℂ} {C : ℝ}
    (hS : S ⊆ ball (0 : ℂ) 1) (hC : 0 < C)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 / 2 ≤ TauCeti.pseudoHyperbolicExpr a b)
    (hcarl : ∀ n k : ℕ, k < 2 ^ n → ∀ F : Finset ℂ,
      (↑F : Set ℂ) ⊆ S ∩ dyadicCarlesonBox n k →
      ∑ b ∈ F, (1 - ‖b‖) ≤ C * (1 / 2 : ℝ) ^ n) :
    ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ S → ∀ a ∈ F,
      Real.exp (-192 * C) ≤ ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a := by
  classical
  intro F hFS a haF
  have haS : a ∈ S := hFS haF
  have ha_ball : a ∈ ball (0 : ℂ) 1 := hS haS
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_ball
  let n₀ : ℕ := dyadicRadGen a
  have hra := dyadicRadGen_bounds ha_lt
  have h1a_gt : (1 / 2 : ℝ) ^ (n₀ + 1) < 1 - ‖a‖ := hra.1
  have h1a_le : 1 - ‖a‖ ≤ (1 / 2 : ℝ) ^ n₀ := hra.2
  let B : ℕ → Set ℂ := fun m ↦
    let L := n₀ - m
    let k := dyadicAngIdx L a
    let N := 2 ^ L
    dyadicCarlesonBox L k ∪ dyadicCarlesonBox L ((k + 1) % N) ∪
      dyadicCarlesonBox L ((k + N - 1) % N)
  have hB_carl : ∀ m ≤ n₀, ∀ G : Finset ℂ, (↑G : Set ℂ) ⊆ S ∩ B m →
      ∑ b ∈ G, (1 - ‖b‖) ≤ 3 * C * (1 / 2 : ℝ) ^ (n₀ - m) := by
    intro m _ G hG
    let L := n₀ - m
    let k := dyadicAngIdx L a
    let N := 2 ^ L
    have hN : 0 < N := by positivity
    have hk_lt : k < N := (dyadicAngIdx_bounds L a).1
    let G₁ := G.filter fun b ↦ b ∈ dyadicCarlesonBox L k
    let G₂ := G.filter fun b ↦ b ∈ dyadicCarlesonBox L ((k + 1) % N)
    let G₃ := G.filter fun b ↦ b ∈ dyadicCarlesonBox L ((k + N - 1) % N)
    have hG_sub : G ⊆ G₁ ∪ G₂ ∪ G₃ := fun b hb ↦ by
      have hbm := (hG hb).2
      simp only [B, Set.mem_union] at hbm
      simp only [Finset.mem_union, Finset.mem_filter, G₁, G₂, G₃]
      rcases hbm with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨hb, h1⟩)
      · exact Or.inl (Or.inr ⟨hb, h2⟩)
      · exact Or.inr ⟨hb, h3⟩
    have hnn : ∀ b ∈ G₁ ∪ G₂ ∪ G₃, 0 ≤ 1 - ‖b‖ := fun b hb ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, G₁, G₂, G₃] at hb
      have hbG : b ∈ G := by rcases hb with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
      exact sub_nonneg.mpr (mem_ball_zero_iff.mp (hS (hG hbG).1)).le
    have hle1 : ∑ b ∈ G₁, (1 - ‖b‖) ≤ C * (1 / 2 : ℝ) ^ L :=
      hcarl L k hk_lt G₁ fun b hb ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hb; exact ⟨(hG hb.1).1, hb.2⟩
    have hle2 : ∑ b ∈ G₂, (1 - ‖b‖) ≤ C * (1 / 2 : ℝ) ^ L :=
      hcarl L ((k + 1) % N) (Nat.mod_lt _ hN) G₂ fun b hb ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hb; exact ⟨(hG hb.1).1, hb.2⟩
    have hle3 : ∑ b ∈ G₃, (1 - ‖b‖) ≤ C * (1 / 2 : ℝ) ^ L :=
      hcarl L ((k + N - 1) % N) (Nat.mod_lt _ hN) G₃ fun b hb ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hb; exact ⟨(hG hb.1).1, hb.2⟩
    have hsum_le : ∑ b ∈ G, (1 - ‖b‖) ≤
        ∑ b ∈ G₁, (1 - ‖b‖) + ∑ b ∈ G₂, (1 - ‖b‖) + ∑ b ∈ G₃, (1 - ‖b‖) := by
      have h12 : ∑ b ∈ G₁ ∪ G₂, (1 - ‖b‖) ≤
          ∑ b ∈ G₁, (1 - ‖b‖) + ∑ b ∈ G₂, (1 - ‖b‖) :=
        sum_union_le_of_nonneg fun b hb ↦ hnn b (Finset.mem_union_left _ hb)
      have h123 : ∑ b ∈ G₁ ∪ G₂ ∪ G₃, (1 - ‖b‖) ≤
          ∑ b ∈ G₁ ∪ G₂, (1 - ‖b‖) + ∑ b ∈ G₃, (1 - ‖b‖) :=
        sum_union_le_of_nonneg hnn
      have hsub_le : ∑ b ∈ G, (1 - ‖b‖) ≤ ∑ b ∈ G₁ ∪ G₂ ∪ G₃, (1 - ‖b‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun b hb _ ↦ hnn b hb
      linarith
    linarith
  have hB_top : ball (0 : ℂ) 1 ⊆ B n₀ := fun b hb ↦ by
    have h1 : b ∈ dyadicCarlesonBox 0 0 := by
      refine ⟨hb, ?_, ?_⟩
      · simp [norm_nonneg b]
      · have := (dyadicAngIdx_bounds 0 b).1; omega
    have hk0 : dyadicAngIdx 0 a = 0 := by have := (dyadicAngIdx_bounds 0 a).1; omega
    simp only [B, Nat.sub_self, hk0, Set.mem_union]
    exact Or.inl (Or.inl h1)
  have hden_ring : ∀ m, 1 ≤ m → m ≤ n₀ → ∀ b ∈ ball (0 : ℂ) 1, b ∉ B (m - 1) →
      (1 / 2 : ℝ) ^ (n₀ - m + 1) ≤ ‖1 - starRingEnd ℂ a * b‖ := by
    intro m hm1 hmn b hb hb_not
    let L := n₀ - m + 1
    have hL_eq : n₀ - (m - 1) = L := by omega
    have hL_ge1 : 1 ≤ L := by omega
    by_cases hr : (1 / 2 : ℝ) ^ L < 1 - ‖b‖
    · have htri := norm_sub_le (1 - starRingEnd ℂ a * b) (-(starRingEnd ℂ a * b))
      rw [show (1 - starRingEnd ℂ a * b) - (-(starRingEnd ℂ a * b)) = 1 by ring,
        norm_one, norm_neg, norm_mul, Complex.norm_conj] at htri
      have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
      nlinarith [norm_nonneg a, norm_nonneg b]
    · push Not at hr
      have h12_L : (1 / 2 : ℝ) ^ L ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hL_ge1).trans_eq (pow_one _)
      have h12_n0 : (1 / 2 : ℝ) ^ n₀ ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ n₀)).trans_eq
          (pow_one _)
      have ha_lo : 1 / 2 ≤ ‖a‖ := by linarith
      have hb_lo : 1 / 2 ≤ ‖b‖ := by linarith
      let ka := dyadicAngIdx L a
      let kb := dyadicAngIdx L b
      let N := 2 ^ L
      have hka_lt : ka < N := (dyadicAngIdx_bounds L a).1
      have hkb_lt : kb < N := (dyadicAngIdx_bounds L b).1
      have hne1 : kb ≠ ka := fun h ↦ hb_not <| by
        simp only [B, hL_eq, Set.mem_union]
        exact Or.inl (Or.inl ⟨hb, hr, h⟩)
      have hne2 : kb ≠ (ka + 1) % N := fun h ↦ hb_not <| by
        simp only [B, hL_eq, Set.mem_union]
        exact Or.inl (Or.inr ⟨hb, hr, h⟩)
      have hne3 : kb ≠ (ka + N - 1) % N := fun h ↦ hb_not <| by
        simp only [B, hL_eq, Set.mem_union]
        exact Or.inr ⟨hb, hr, h⟩
      have hN_ge4 : 4 ≤ N := by
        by_contra hlt; push Not at hlt
        have hN_eq : N = 2 := by
          rcases eq_or_lt_of_le hL_ge1 with hL1 | hL2
          · simp [N, ← hL1]
          · have : 4 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ L)
            omega
        have : ka < 2 := by omega
        have : kb < 2 := by omega
        have : kb ≠ (ka + 1) % 2 := by rwa [hN_eq] at hne2
        omega
      have hba := dyadicAngIdx_bounds L a
      have hbb := dyadicAngIdx_bounds L b
      have hpow_eq : (N : ℝ) * (1 / 2 : ℝ) ^ L = 1 := by
        dsimp only [N]; push_cast; rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      have hgap :
          (ka + 2 ≤ kb ∧ kb + 2 ≤ ka + N) ∨ (kb + 2 ≤ ka ∧ ka + 2 ≤ kb + N) := by
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · right; constructor
          · by_contra h; push Not at h
            have h1 : ka = kb + 1 := by omega
            have h2 : (ka + N - 1) % N = kb := by
              have : ka + N - 1 = kb + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hkb_lt]
            rw [h2] at hne3; exact hne3 rfl
          · by_contra h; push Not at h
            have h1 : ka = kb + N - 1 := by omega
            have h2 : (ka + 1) % N = kb := by
              have : ka + 1 = kb + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hkb_lt]
            rw [h2] at hne2; exact hne2 rfl
        · left; constructor
          · by_contra h; push Not at h
            have h1 : kb = ka + 1 := by omega
            have h2 : (ka + 1) % N = ka + 1 := Nat.mod_eq_of_lt (by omega)
            rw [h2] at hne2; exact hne2 h1
          · by_contra h; push Not at h
            have h1 : kb = ka + N - 1 := by omega
            have h2 : (ka + N - 1) % N = ka + N - 1 := Nat.mod_eq_of_lt (by omega)
            rw [h2] at hne3; exact hne3 h1
      have hpL_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ L := by positivity
      have hsep_ab : (1 / 2 : ℝ) ^ L ≤ |dyadicAngle a - dyadicAngle b| ∧
          (1 / 2 : ℝ) ^ L ≤ 1 - |dyadicAngle a - dyadicAngle b| := by
        rcases hgap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1r : (ka : ℝ) + 2 ≤ (kb : ℝ) := by exact_mod_cast h1
          have h2r : (kb : ℝ) + 2 ≤ (ka : ℝ) + (N : ℝ) := by exact_mod_cast h2
          have hlo : (1 / 2 : ℝ) ^ L ≤ dyadicAngle b - dyadicAngle a := by
            nlinarith [hba.2.2, hbb.2.1]
          have hhi : dyadicAngle b - dyadicAngle a ≤ 1 - (1 / 2 : ℝ) ^ L := by
            nlinarith [hba.2.1, hbb.2.2, hpow_eq]
          have habs : |dyadicAngle a - dyadicAngle b| = dyadicAngle b - dyadicAngle a := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          rw [habs]; exact ⟨hlo, by linarith⟩
        · have h1r : (kb : ℝ) + 2 ≤ (ka : ℝ) := by exact_mod_cast h1
          have h2r : (ka : ℝ) + 2 ≤ (kb : ℝ) + (N : ℝ) := by exact_mod_cast h2
          have hlo : (1 / 2 : ℝ) ^ L ≤ dyadicAngle a - dyadicAngle b := by
            nlinarith [hbb.2.2, hba.2.1]
          have hhi : dyadicAngle a - dyadicAngle b ≤ 1 - (1 / 2 : ℝ) ^ L := by
            nlinarith [hbb.2.1, hba.2.2, hpow_eq]
          have habs : |dyadicAngle a - dyadicAngle b| = dyadicAngle a - dyadicAngle b :=
            abs_of_nonneg (by linarith)
          rw [habs]; exact ⟨hlo, by linarith⟩
      have h2 := two_mul_le_norm_one_sub_conj_mul_of_angle_sep ha_lo hb_lo (by positivity)
        hsep_ab.1 hsep_ab.2
      linarith
  let F' := F.erase a
  let R₀ := F'.filter fun b ↦ b ∈ B 0
  let R : ℕ → Finset ℂ := fun m ↦ F'.filter fun b ↦ b ∈ B m ∧ b ∉ B (m - 1)
  have hcov : F' ⊆ R₀ ∪ (Finset.Icc 1 n₀).biUnion R := by
    intro b hb
    have hb_ball : b ∈ ball (0 : ℂ) 1 := hS (hFS (Finset.mem_of_mem_erase hb))
    have hex : ∃ m : ℕ, b ∈ B m := ⟨n₀, hB_top hb_ball⟩
    let m₀ := Nat.find hex
    have hm₀_mem : b ∈ B m₀ := Nat.find_spec hex
    have hm₀_le : m₀ ≤ n₀ := Nat.find_min' hex (hB_top hb_ball)
    rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h0 ▸ hm₀_mem⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨m₀, Finset.mem_Icc.mpr ⟨hpos, hm₀_le⟩,
          Finset.mem_filter.mpr ⟨hb, hm₀_mem, Nat.find_min hex (by omega : m₀ - 1 < m₀)⟩⟩)
  let term : ℂ → ℝ := fun b ↦
    (1 - ‖a‖) * (1 - ‖b‖) / ‖1 - starRingEnd ℂ a * b‖ ^ 2
  have hterm_nn : ∀ b ∈ F', 0 ≤ term b := fun b hb ↦ by
    have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp (hS (hFS (Finset.mem_of_mem_erase hb)))
    dsimp only [term]; positivity
  have hR₀_sum : ∑ b ∈ R₀, term b ≤ 12 * C := by
    have h1 : ∑ b ∈ R₀, term b ≤
        ((1 - ‖a‖) / ((1 / 2 : ℝ) ^ (n₀ + 1)) ^ 2) * ∑ b ∈ R₀, (1 - ‖b‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp (hS (hFS (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp hb).1)))
      have hden_ge : (1 / 2 : ℝ) ^ (n₀ + 1) ≤ ‖1 - starRingEnd ℂ a * b‖ := by
        have htri := norm_sub_le (1 - starRingEnd ℂ a * b) (-(starRingEnd ℂ a * b))
        rw [show (1 - starRingEnd ℂ a * b) - (-(starRingEnd ℂ a * b)) = 1 by ring,
          norm_one, norm_neg, norm_mul, Complex.norm_conj] at htri
        nlinarith [norm_nonneg a, norm_nonneg b]
      dsimp only [term]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (sub_pos.mpr ha_lt).le (sub_pos.mpr hb_lt).le)
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_ge 2)
    have hcarl0 : ∑ b ∈ R₀, (1 - ‖b‖) ≤ 3 * C * (1 / 2 : ℝ) ^ n₀ := by
      have := hB_carl 0 (Nat.zero_le n₀) R₀ fun b hb ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hb
        exact ⟨hFS (Finset.mem_of_mem_erase hb.1), hb.2⟩
      simpa using this
    have hcoeff :
        (1 - ‖a‖) / ((1 / 2 : ℝ) ^ (n₀ + 1)) ^ 2 ≤ 4 / (1 / 2 : ℝ) ^ n₀ := by
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ n₀ := by positivity
      have hsq : ((1 / 2 : ℝ) ^ (n₀ + 1)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n₀) ^ 2 := by
        rw [pow_succ]; ring
      rw [hsq, div_le_div_iff₀ (by positivity) hp]
      nlinarith
    calc ∑ b ∈ R₀, term b
        ≤ ((1 - ‖a‖) / ((1 / 2 : ℝ) ^ (n₀ + 1)) ^ 2) * (3 * C * (1 / 2 : ℝ) ^ n₀) :=
          h1.trans (mul_le_mul_of_nonneg_left hcarl0 (by positivity))
      _ ≤ (4 / (1 / 2 : ℝ) ^ n₀) * (3 * C * (1 / 2 : ℝ) ^ n₀) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 12 * C := by
          have hp : (1 / 2 : ℝ) ^ n₀ ≠ 0 := by positivity
          field_simp [hp]
          ring
  have hRm_sum :
      ∀ m ∈ Finset.Icc 1 n₀, ∑ b ∈ R m, term b ≤ 12 * C * (1 / 2 : ℝ) ^ m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have h1 : ∑ b ∈ R m, term b ≤
        ((1 - ‖a‖) / ((1 / 2 : ℝ) ^ (n₀ - m + 1)) ^ 2) * ∑ b ∈ R m, (1 - ‖b‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      rw [Finset.mem_filter] at hb
      have hb_ball : b ∈ ball (0 : ℂ) 1 := hS (hFS (Finset.mem_of_mem_erase hb.1))
      have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb_ball
      have hden_ge := hden_ring m hm.1 hm.2 b hb_ball hb.2.2
      dsimp only [term]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (sub_pos.mpr ha_lt).le (sub_pos.mpr hb_lt).le)
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_ge 2)
    have hcarlm : ∑ b ∈ R m, (1 - ‖b‖) ≤ 3 * C * (1 / 2 : ℝ) ^ (n₀ - m) :=
      hB_carl m hm.2 (R m) fun b hb ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hb
        exact ⟨hFS (Finset.mem_of_mem_erase hb.1), hb.2.1⟩
    have hpow_m : (1 / 2 : ℝ) ^ n₀ = (1 / 2 : ℝ) ^ (n₀ - m) * (1 / 2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm.2]
    calc ∑ b ∈ R m, term b
        ≤ ((1 - ‖a‖) / ((1 / 2 : ℝ) ^ (n₀ - m + 1)) ^ 2) *
            (3 * C * (1 / 2 : ℝ) ^ (n₀ - m)) :=
          h1.trans (mul_le_mul_of_nonneg_left hcarlm (by positivity))
      _ ≤ ((1 / 2 : ℝ) ^ n₀ / ((1 / 2 : ℝ) ^ (n₀ - m + 1)) ^ 2) *
            (3 * C * (1 / 2 : ℝ) ^ (n₀ - m)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h1a_le (by positivity)) (by positivity)
      _ = 12 * C * (1 / 2 : ℝ) ^ m := by
          rw [hpow_m, pow_succ]
          have hp : (1 / 2 : ℝ) ^ (n₀ - m) ≠ 0 := by positivity
          field_simp [hp]
          ring
  have hgeom : ∑ m ∈ Finset.Icc 1 n₀, (1 / 2 : ℝ) ^ m ≤ 1 := by
    have hclosed :
        ∀ j : ℕ, ∑ m ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ m = 1 - (1 / 2 : ℝ) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ r ihr =>
        have hs : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihr, pow_succ]; ring
    rw [hclosed]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n₀ by positivity]
  have hsum_term : ∑ b ∈ F', term b ≤ 24 * C := by
    have hnn_union :
        ∀ b ∈ R₀ ∪ (Finset.Icc 1 n₀).biUnion R, 0 ≤ term b := fun b hb ↦ by
      rw [Finset.mem_union] at hb
      rcases hb with h0 | hm
      · exact hterm_nn b (Finset.mem_filter.mp h0).1
      · obtain ⟨_, _, hbm⟩ := Finset.mem_biUnion.mp hm
        exact hterm_nn b (Finset.mem_filter.mp hbm).1
    have h1 :
        ∑ b ∈ F', term b ≤ ∑ b ∈ R₀, term b + ∑ m ∈ Finset.Icc 1 n₀, ∑ b ∈ R m, term b := by
      calc ∑ b ∈ F', term b
          ≤ ∑ b ∈ R₀ ∪ (Finset.Icc 1 n₀).biUnion R, term b :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun b hb _ ↦ hnn_union b hb
        _ ≤ ∑ b ∈ R₀, term b + ∑ b ∈ (Finset.Icc 1 n₀).biUnion R, term b :=
            sum_union_le_of_nonneg hnn_union
        _ ≤ ∑ b ∈ R₀, term b + ∑ m ∈ Finset.Icc 1 n₀, ∑ b ∈ R m, term b := by
            gcongr
            exact sum_biUnion_le_of_nonneg fun _ _ b hb ↦
              hterm_nn b (Finset.mem_filter.mp hb).1
    have h2 : ∑ m ∈ Finset.Icc 1 n₀, ∑ b ∈ R m, term b ≤ 12 * C := by
      calc ∑ m ∈ Finset.Icc 1 n₀, ∑ b ∈ R m, term b
          ≤ ∑ m ∈ Finset.Icc 1 n₀, (12 * C * (1 / 2 : ℝ) ^ m) := Finset.sum_le_sum hRm_sum
        _ = 12 * C * ∑ m ∈ Finset.Icc 1 n₀, (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
        _ ≤ 12 * C * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 12 * C := mul_one _
    linarith
  have hlog_sum : ∑ b ∈ F', (-Real.log (TauCeti.pseudoHyperbolicExpr b a)) ≤ 192 * C := by
    have hpt :
        ∀ b ∈ F', -Real.log (TauCeti.pseudoHyperbolicExpr b a) ≤ 8 * term b := fun b hb ↦ by
      have hb_mem := Finset.mem_erase.mp hb
      have hbS : b ∈ S := hFS hb_mem.2
      have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp (hS hbS)
      have hph_ge : 1 / 2 ≤ TauCeti.pseudoHyperbolicExpr b a := hsep b hbS a haS hb_mem.1
      have hph_pos : 0 < TauCeti.pseudoHyperbolicExpr b a := by linarith
      have hlog1 : -Real.log (TauCeti.pseudoHyperbolicExpr b a) ≤
          2 * (1 - TauCeti.pseudoHyperbolicExpr b a ^ 2) := by
        have hinv : Real.log ((TauCeti.pseudoHyperbolicExpr b a ^ 2)⁻¹) ≤
            (TauCeti.pseudoHyperbolicExpr b a ^ 2)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr (pow_pos hph_pos 2))
        rw [Real.log_inv, Real.log_pow] at hinv
        push_cast at hinv
        have hph2_ge : (1 / 4 : ℝ) ≤ TauCeti.pseudoHyperbolicExpr b a ^ 2 := by nlinarith
        have hinv_le : (TauCeti.pseudoHyperbolicExpr b a ^ 2)⁻¹ - 1 ≤
            4 * (1 - TauCeti.pseudoHyperbolicExpr b a ^ 2) := by
          have h1 : (TauCeti.pseudoHyperbolicExpr b a ^ 2)⁻¹ - 1 =
              (1 - TauCeti.pseudoHyperbolicExpr b a ^ 2) /
                TauCeti.pseudoHyperbolicExpr b a ^ 2 := by
            field_simp [pow_ne_zero 2 hph_pos.ne']
          rw [h1, div_le_iff₀ (pow_pos hph_pos 2)]
          have hle1 : TauCeti.pseudoHyperbolicExpr b a ^ 2 ≤ 1 := by
            have := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hb_lt ha_lt
            nlinarith
          nlinarith
        linarith
      have hsq_le : 1 - TauCeti.pseudoHyperbolicExpr b a ^ 2 ≤ 4 * term b := by
        rw [one_sub_pseudoHyperbolicExpr_sq hb_lt ha_lt]
        dsimp only [term]
        have ha1 : 1 - ‖a‖ ^ 2 ≤ 2 * (1 - ‖a‖) := by nlinarith [norm_nonneg a]
        have hb1 : 1 - ‖b‖ ^ 2 ≤ 2 * (1 - ‖b‖) := by nlinarith [norm_nonneg b]
        have hnum : (1 - ‖b‖ ^ 2) * (1 - ‖a‖ ^ 2) ≤ 4 * ((1 - ‖a‖) * (1 - ‖b‖)) := by
          have hm := mul_le_mul hb1 ha1 (by nlinarith [norm_nonneg a])
            (by linarith [sub_pos.mpr hb_lt])
          linarith
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
      linarith
    calc ∑ b ∈ F', (-Real.log (TauCeti.pseudoHyperbolicExpr b a))
        ≤ ∑ b ∈ F', (8 * term b) := Finset.sum_le_sum hpt
      _ = 8 * ∑ b ∈ F', term b := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * (24 * C) := by linarith
      _ = 192 * C := by ring
  have hph_pos_all : ∀ b ∈ F', 0 < TauCeti.pseudoHyperbolicExpr b a := fun b hb ↦ by
    have hb_mem := Finset.mem_erase.mp hb
    linarith [hsep b (hFS hb_mem.2) a haS hb_mem.1]
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun b hb ↦ (hph_pos_all b hb).ne')] at hlog_sum
  have h1 := Real.exp_le_exp.mpr (show -192 * C ≤ Real.log (∏ b ∈ F',
    TauCeti.pseudoHyperbolicExpr b a) by linarith)
  rwa [Real.exp_log (Finset.prod_pos hph_pos_all)] at h1

/-- **Finite Carleson-separated partition of zero sets on supremum-lower-bound regions**:
for $f \in H^\infty_b(B(0, 1))$, $R_1 \in [0, 1)$, and $\eta > 0$, the zero set
$\{a \in B(0, 1) : f(a) = 0 \land \exists w,\ \rho(a, w) \le R_1 \land \eta \le \|f(w)\|\}$
is covered by finitely many sets $S_0, \dots, S_{K-1}$ each satisfying the uniform
finite-Blaschke-product separation condition required by Peter Jones interpolation. -/
theorem exists_finite_partition_finset_prod_ge_of_sup_lowerBound
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {R₁ η : ℝ} (hR₁0 : 0 ≤ R₁) (hR₁1 : R₁ < 1)
    (hη : 0 < η) :
    ∃ (K : ℕ) (S : Fin K → Set ℂ) (δ : ℝ),
      0 < δ ∧
      ∃ hS : ∀ i, S i ⊆ ball (0 : ℂ) 1,
        (∀ (i : Fin K) (a : ℂ) (ha : a ∈ S i), f.1 ⟨a, hS i ha⟩ = 0) ∧
        (∀ a : ball (0 : ℂ) 1, f.1 a = 0 →
          (∃ w : ball (0 : ℂ) 1,
            TauCeti.pseudoHyperbolicExpr a.1 w.1 ≤ R₁ ∧ η ≤ ‖f.1 w‖) →
          ∃ i : Fin K, a.1 ∈ S i) ∧
        (∀ i : Fin K, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ S i → ∀ a ∈ F,
          δ ≤ ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a) := by
  classical
  let Z : Set ℂ := {a : ℂ | ∃ ha : a ∈ ball (0 : ℂ) 1, f.1 ⟨a, ha⟩ = 0 ∧
    ∃ w : ball (0 : ℂ) 1, TauCeti.pseudoHyperbolicExpr a w.1 ≤ R₁ ∧ η ≤ ‖f.1 w‖}
  have hZ_ball : Z ⊆ ball (0 : ℂ) 1 := fun _ ha ↦ ha.1
  have hZ_zero : ∀ a (ha : a ∈ Z), f.1 ⟨a, hZ_ball ha⟩ = 0 := fun _ ha ↦ ha.2.1
  let M : ℝ := max ‖f‖ η + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right ‖f‖ η]
  have hf_M : ‖f‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖f‖ η]
  have hη_lt_M : η < M := by dsimp only [M]; linarith [le_max_right ‖f‖ η]
  have hlog_pos : 0 < Real.log (M / η) := Real.log_pos ((one_lt_div hη).mpr hη_lt_M)
  let r_cell : ℝ := Real.sqrt (499 / 500)
  have hr_cell_nn : 0 ≤ r_cell := Real.sqrt_nonneg _
  have hr_cell_lt1 : r_cell < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; norm_num
  let R₂ : ℝ := (r_cell + R₁) / (1 + r_cell * R₁)
  have hR₂_lt1 : R₂ < 1 := by
    dsimp only [R₂]
    rw [div_lt_one (by positivity)]
    nlinarith
  have hR₂_nn : 0 ≤ R₂ := by dsimp only [R₂]; positivity
  have h1mR₂ : 0 < 1 - R₂ ^ 2 := by nlinarith
  let N₀ : ℕ := Nat.floor (2 * Real.log (M / η) / (1 - R₂ ^ 2)) + 1
  have hcell_card : ∀ n k : ℕ, ∀ F : Finset ℂ,
      (↑F : Set ℂ) ⊆ Z ∩ dyadicCellTop n k → F.card ≤ N₀ := by
    intro n k F hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀F⟩
    · simp
    have ha₀Z : a₀ ∈ Z := (hF ha₀F).1
    have ha₀T : a₀ ∈ dyadicCellTop n k := (hF ha₀F).2
    obtain ⟨ha₀_ball, _, w₀, hw₀_ph, hw₀_ge⟩ := ha₀Z
    have hF_ball : (↑F : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun b hb ↦ hZ_ball (hF hb).1
    have hsum := sum_one_sub_pseudoHyperbolicExpr_sq_le_two_log hM_pos hη hf_M hF_ball
      (fun b hb ↦ hZ_zero b (hF hb).1) hw₀_ge
    have hterm_ge :
        ∀ b ∈ F, 1 - R₂ ^ 2 ≤ 1 - TauCeti.pseudoHyperbolicExpr w₀.1 b ^ 2 := by
      intro b hb
      have hbT : b ∈ dyadicCellTop n k := (hF hb).2
      have hba : TauCeti.pseudoHyperbolicExpr b a₀ ≤ r_cell :=
        pseudoHyperbolicExpr_le_of_same_dyadicCellTop hbT ha₀T
      have htri := pseudoHyperbolicExpr_triangle_strong (mem_ball_zero_iff.mp (hF_ball hb))
        (mem_ball_zero_iff.mp w₀.2) (mem_ball_zero_iff.mp ha₀_ball)
      have hmono :
          (TauCeti.pseudoHyperbolicExpr b a₀ + TauCeti.pseudoHyperbolicExpr a₀ w₀.1) /
            (1 + TauCeti.pseudoHyperbolicExpr b a₀ *
              TauCeti.pseudoHyperbolicExpr a₀ w₀.1) ≤ R₂ := by
        dsimp only [R₂]
        have hx0 := TauCeti.pseudoHyperbolicExpr_nonneg b a₀
        have hy0 := TauCeti.pseudoHyperbolicExpr_nonneg a₀ w₀.1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (TauCeti.pseudoHyperbolicExpr b a₀ - r_cell) *
            (1 - TauCeti.pseudoHyperbolicExpr a₀ w₀.1 * R₁) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
        have h2 : (TauCeti.pseudoHyperbolicExpr a₀ w₀.1 - R₁) *
            (1 - TauCeti.pseudoHyperbolicExpr b a₀ * r_cell) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
        nlinarith
      have hwb : TauCeti.pseudoHyperbolicExpr w₀.1 b ≤ R₂ := by
        rw [TauCeti.pseudoHyperbolicExpr_comm]; exact htri.trans hmono
      nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w₀.1 b]
    have hcard_le : (F.card : ℝ) * (1 - R₂ ^ 2) ≤ 2 * Real.log (M / η) := by
      calc (F.card : ℝ) * (1 - R₂ ^ 2)
          = ∑ _b ∈ F, (1 - R₂ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ F, (1 - TauCeti.pseudoHyperbolicExpr w₀.1 b ^ 2) :=
            Finset.sum_le_sum hterm_ge
        _ ≤ 2 * Real.log (M / η) := hsum
    have hdiv : (F.card : ℝ) ≤ 2 * Real.log (M / η) / (1 - R₂ ^ 2) :=
      (le_div_iff₀ h1mR₂).mpr hcard_le
    have hfl := Nat.le_floor hdiv
    omega
  let K₁ : ℝ := 4 / (1 - R₁) ^ 2 + 9
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  let c₁ : ℝ := (1 - R₁) / (4 * (1 + R₁) * K₁ ^ 2)
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]; have : 0 < 1 - R₁ := sub_pos.mpr hR₁1; positivity
  let C₀ : ℝ := 2 * Real.log (M / η) / c₁
  have hC₀_pos : 0 < C₀ := div_pos (by positivity) hc₁_pos
  have hcarl_Z : ∀ n k : ℕ, k < 2 ^ n → ∀ F : Finset ℂ,
      (↑F : Set ℂ) ⊆ Z ∩ dyadicCarlesonBox n k →
      ∑ b ∈ F, (1 - ‖b‖) ≤ C₀ * (1 / 2 : ℝ) ^ n := by
    intro n k _ F hF
    let cellOf : ℂ → ℕ × ℕ := fun b ↦ (dyadicRadGen b, dyadicAngIdx (dyadicRadGen b) b)
    let Cset : Finset (ℕ × ℕ) := F.image cellOf
    let Mset : Finset (ℕ × ℕ) := Cset.filter fun p ↦ ∀ q ∈ Cset, cellSub p q → p = q
    have hC_sub : ∀ p ∈ Cset, cellSub p (n, k) := fun p hp ↦ by
      obtain ⟨b, hbF, rfl⟩ := Finset.mem_image.mp hp
      exact (mem_dyadicCarlesonBox_iff_dyadicSub (hZ_ball (hF hbF).1)).mp (hF hbF).2
    have hM_sub : ∀ p ∈ Mset, cellSub p (n, k) := fun p hp ↦
      hC_sub p (Finset.mem_filter.mp hp).1
    have hM_incomp :
        ∀ p ∈ Mset, ∀ q ∈ Mset, cellSub p q → p = q := fun p hp q hq hsub ↦
      (Finset.mem_filter.mp hp).2 q (Finset.mem_filter.mp hq).1 hsub
    have hM_sum : ∑ p ∈ Mset, (1 / 2 : ℝ) ^ p.1 ≤ (1 / 2 : ℝ) ^ n :=
      dyadic_disjoint_sum_le hM_sub hM_incomp
    have hF_cov :
        F ⊆ Mset.biUnion fun p ↦ F.filter fun b ↦ b ∈ dyadicCarlesonBox p.1 p.2 := by
      intro b hbF
      have hanc_ne : (Cset.filter fun q ↦ cellSub (cellOf b) q).Nonempty :=
        ⟨cellOf b, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨b, hbF, rfl⟩, dyadicSub_refl _⟩⟩
      obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image _ Prod.fst hanc_ne
      rw [Finset.mem_filter] at hp_mem
      have hpM : p ∈ Mset := by
        refine Finset.mem_filter.mpr ⟨hp_mem.1, fun q hq hpq ↦ ?_⟩
        have hbq : cellSub (cellOf b) q := dyadicSub_trans hp_mem.2 hpq
        have hle : p.1 ≤ q.1 := hp_min q (Finset.mem_filter.mpr ⟨hq, hbq⟩)
        exact dyadicSub_antisymm hpq ⟨hle, by
          have heq : p.1 = q.1 := le_antisymm hle hpq.1
          have := hpq.2
          rw [heq, Nat.sub_self, pow_zero, Nat.div_one] at this
          rw [heq, Nat.sub_self, pow_zero, Nat.div_one, this]⟩
      refine Finset.mem_biUnion.mpr ⟨p, hpM, Finset.mem_filter.mpr ⟨hbF, ?_⟩⟩
      exact (mem_dyadicCarlesonBox_iff_dyadicSub (hZ_ball (hF hbF).1)).mpr hp_mem.2
    have hbox_bd : ∀ p ∈ Mset,
        ∑ b ∈ F.filter (fun b ↦ b ∈ dyadicCarlesonBox p.1 p.2), (1 - ‖b‖) ≤
          C₀ * (1 / 2 : ℝ) ^ p.1 := by
      intro p hpM
      have hpC : p ∈ Cset := (Finset.mem_filter.mp hpM).1
      obtain ⟨a₀, ha₀F, ha₀p⟩ := Finset.mem_image.mp hpC
      obtain ⟨ha₀_ball, _, w₀, hw₀_ph, hw₀_ge⟩ := (hF ha₀F).1
      have ha₀_lt : ‖a₀‖ < 1 := mem_ball_zero_iff.mp ha₀_ball
      have hw₀_lt : ‖w₀.1‖ < 1 := mem_ball_zero_iff.mp w₀.2
      have hra₀ := dyadicRadGen_bounds ha₀_lt
      have hp1 : dyadicRadGen a₀ = p.1 := congrArg Prod.fst ha₀p
      have hp2 : dyadicAngIdx p.1 a₀ = p.2 := by rw [← hp1]; exact congrArg Prod.snd ha₀p
      rw [hp1] at hra₀
      have ha₀Q : a₀ ∈ dyadicCarlesonBox p.1 p.2 := ⟨ha₀_ball, hra₀.2, hp2⟩
      have hnb :=
        norm_and_dist_bounds_of_pseudoHyperbolicExpr_le ha₀_lt hw₀_lt hR₁0 hR₁1 hw₀_ph
      let Fp := F.filter fun b ↦ b ∈ dyadicCarlesonBox p.1 p.2
      have hFp_ball : (↑Fp : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun b hb ↦
        hZ_ball (hF (Finset.mem_filter.mp hb).1).1
      have hsum_p := sum_one_sub_pseudoHyperbolicExpr_sq_le_two_log hM_pos hη hf_M hFp_ball
        (fun b hb ↦ hZ_zero b (hF (Finset.mem_filter.mp hb).1).1) hw₀_ge
      have hterm_p : ∀ b ∈ Fp,
          c₁ * (2 : ℝ) ^ p.1 * (1 - ‖b‖) ≤
            1 - TauCeti.pseudoHyperbolicExpr w₀.1 b ^ 2 := by
        intro b hb
        have hbQ : b ∈ dyadicCarlesonBox p.1 p.2 := (Finset.mem_filter.mp hb).2
        have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hbQ.1
        have hba_dist : ‖b - a₀‖ ≤ 9 * (1 / 2 : ℝ) ^ p.1 :=
          norm_sub_le_of_mem_dyadicCarlesonBox hbQ ha₀Q
        have h3 : ‖a₀ - w₀.1‖ ≤ 2 / (1 - R₁) ^ 2 * (1 / 2 : ℝ) ^ p.1 :=
          hnb.2.2.2.trans (mul_le_mul_of_nonneg_left hra₀.2 (by positivity))
        have hden_le : ‖1 - starRingEnd ℂ b * w₀.1‖ ≤ K₁ * (1 / 2 : ℝ) ^ p.1 := by
          have hident : 1 - starRingEnd ℂ b * w₀.1 =
              ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ b * (b - a₀) +
                starRingEnd ℂ b * (a₀ - w₀.1) := by
            push_cast; rw [← Complex.mul_conj']; ring
          have ht1 := norm_add_le (((1 - ‖b‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ b * (b - a₀))
            (starRingEnd ℂ b * (a₀ - w₀.1))
          have ht2 := norm_add_le ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) (starRingEnd ℂ b * (b - a₀))
          have hb2 : ‖((1 - ‖b‖ ^ 2 : ℝ) : ℂ)‖ ≤ 2 * (1 / 2 : ℝ) ^ p.1 := by
            rw [Complex.norm_of_nonneg (by nlinarith [norm_nonneg b])]
            nlinarith [norm_nonneg b, hbQ.2.1]
          have hb_ba : ‖starRingEnd ℂ b * (b - a₀)‖ ≤ 9 * (1 / 2 : ℝ) ^ p.1 := by
            rw [norm_mul, Complex.norm_conj]
            exact (mul_le_of_le_one_left (norm_nonneg _) hb_lt.le).trans hba_dist
          have hb_aw : ‖starRingEnd ℂ b * (a₀ - w₀.1)‖ ≤
              2 / (1 - R₁) ^ 2 * (1 / 2 : ℝ) ^ p.1 := by
            rw [norm_mul, Complex.norm_conj]
            exact (mul_le_of_le_one_left (norm_nonneg _) hb_lt.le).trans h3
          have h2le : 2 ≤ 2 / (1 - R₁) ^ 2 := by
            rw [le_div_iff₀ (pow_pos (sub_pos.mpr hR₁1) 2)]
            nlinarith
          have hp_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p.1 := by positivity
          have h2mul : 2 * (1 / 2 : ℝ) ^ p.1 ≤ 2 / (1 - R₁) ^ 2 * (1 / 2 : ℝ) ^ p.1 :=
            mul_le_mul_of_nonneg_right h2le hp_nn
          rw [hident]
          dsimp only [K₁]
          have hsum_eq :
              2 / (1 - R₁) ^ 2 * (1 / 2 : ℝ) ^ p.1 + 9 * (1 / 2 : ℝ) ^ p.1 +
                2 / (1 - R₁) ^ 2 * (1 / 2 : ℝ) ^ p.1 =
                (4 / (1 - R₁) ^ 2 + 9) * (1 / 2 : ℝ) ^ p.1 := by ring
          linarith only [ht1, ht2, hb2, hb_ba, hb_aw, h2mul, hsum_eq]
        have hw₀_lo :
            (1 - R₁) / (4 * (1 + R₁)) * (1 / 2 : ℝ) ^ p.1 ≤ 1 - ‖w₀.1‖ ^ 2 := by
          have h1 : (1 - R₁) / (2 * (1 + R₁)) * (1 / 2 : ℝ) ^ (p.1 + 1) ≤ 1 - ‖w₀.1‖ :=
            (mul_le_mul_of_nonneg_left hra₀.1.le
              (by have := sub_pos.mpr hR₁1; positivity)).trans hnb.1
          have h2 : 1 - ‖w₀.1‖ ≤ 1 - ‖w₀.1‖ ^ 2 := by
            nlinarith only [norm_nonneg w₀.1, hw₀_lt]
          rw [pow_succ] at h1
          have h1pR_ne : (1 + R₁ : ℝ) ≠ 0 := by linarith only [hR₁0]
          have hpow_eq : (1 - R₁) / (4 * (1 + R₁)) * (1 / 2 : ℝ) ^ p.1 =
              (1 - R₁) / (2 * (1 + R₁)) * ((1 / 2 : ℝ) ^ p.1 * (1 / 2)) := by
            field_simp [h1pR_ne]
            ring
          linarith only [h1, h2, hpow_eq]
        have hden_pos : 0 < ‖1 - starRingEnd ℂ b * w₀.1‖ :=
          TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw₀_lt.le hb_lt
        rw [one_sub_pseudoHyperbolicExpr_sq hw₀_lt hb_lt]
        have hnum_ge : (1 - R₁) / (4 * (1 + R₁)) * (1 / 2 : ℝ) ^ p.1 * (1 - ‖b‖) ≤
            (1 - ‖w₀.1‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
          have hb1 : 1 - ‖b‖ ≤ 1 - ‖b‖ ^ 2 := by nlinarith only [norm_nonneg b, hb_lt]
          exact mul_le_mul hw₀_lo hb1 (sub_pos.mpr hb_lt).le
            (by nlinarith only [norm_nonneg w₀.1, hw₀_lt])
        calc c₁ * (2 : ℝ) ^ p.1 * (1 - ‖b‖)
            = ((1 - R₁) / (4 * (1 + R₁)) * (1 / 2 : ℝ) ^ p.1 * (1 - ‖b‖)) /
                (K₁ * (1 / 2 : ℝ) ^ p.1) ^ 2 := by
              dsimp only [c₁]
              have hp2_ne : (2 : ℝ) ^ p.1 ≠ 0 := by positivity
              have h1pR : 1 + R₁ ≠ 0 := by linarith only [hR₁0]
              rw [one_div, inv_pow]
              field_simp [hp2_ne, h1pR, hK₁_pos.ne']
          _ ≤ ((1 - ‖w₀.1‖ ^ 2) * (1 - ‖b‖ ^ 2)) / (K₁ * (1 / 2 : ℝ) ^ p.1) ^ 2 :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
          _ ≤ ((1 - ‖w₀.1‖ ^ 2) * (1 - ‖b‖ ^ 2)) /
                ‖1 - starRingEnd ℂ b * w₀.1‖ ^ 2 :=
              div_le_div_of_nonneg_left
                (mul_nonneg (by nlinarith only [norm_nonneg w₀.1, hw₀_lt])
                  (by nlinarith only [norm_nonneg b, hb_lt]))
                (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)
      have hmul_sum :
          c₁ * (2 : ℝ) ^ p.1 * ∑ b ∈ Fp, (1 - ‖b‖) ≤ 2 * Real.log (M / η) := by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum hterm_p).trans hsum_p
      have hpos : 0 < c₁ * (2 : ℝ) ^ p.1 := by positivity
      calc ∑ b ∈ Fp, (1 - ‖b‖)
          ≤ 2 * Real.log (M / η) / (c₁ * (2 : ℝ) ^ p.1) := (le_div_iff₀' hpos).mpr hmul_sum
        _ = C₀ * (1 / 2 : ℝ) ^ p.1 := by
            dsimp only [C₀]
            rw [one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
    calc ∑ b ∈ F, (1 - ‖b‖)
        ≤ ∑ b ∈ Mset.biUnion (fun p ↦ F.filter fun b ↦ b ∈ dyadicCarlesonBox p.1 p.2),
            (1 - ‖b‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_cov fun b hb _ ↦ by
            obtain ⟨_, _, hbf⟩ := Finset.mem_biUnion.mp hb
            have hlt := mem_ball_zero_iff.mp (hZ_ball (hF (Finset.mem_filter.mp hbf).1).1)
            exact sub_nonneg.mpr hlt.le
      _ ≤ ∑ p ∈ Mset,
            ∑ b ∈ F.filter (fun b ↦ b ∈ dyadicCarlesonBox p.1 p.2), (1 - ‖b‖) :=
          sum_biUnion_le_of_nonneg fun _ _ b hb ↦
            sub_nonneg.mpr (mem_ball_zero_iff.mp
              (hZ_ball (hF (Finset.mem_filter.mp hb).1).1)).le
      _ ≤ ∑ p ∈ Mset, (C₀ * (1 / 2 : ℝ) ^ p.1) := Finset.sum_le_sum hbox_bd
      _ = C₀ * ∑ p ∈ Mset, (1 / 2 : ℝ) ^ p.1 := (Finset.mul_sum _ _ _).symm
      _ ≤ C₀ * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hM_sum hC₀_pos.le
  have hcell_fin : ∀ n k : ℕ, (Z ∩ dyadicCellTop n k).Finite := fun n k ↦ by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N₀ + 1)
    have := hcell_card n k F hFsub
    omega
  let colorMap : Z → (Fin 4 × Fin 5) × Fin N₀ := fun a ↦
    let n := dyadicRadGen a.1
    let k := dyadicAngIdx n a.1
    have haT : a.1 ∈ (hcell_fin n k).toFinset :=
      (hcell_fin n k).mem_toFinset.mpr ⟨a.2, hZ_ball a.2, rfl, rfl⟩
    have hcard_le : (hcell_fin n k).toFinset.card ≤ N₀ :=
      hcell_card n k (hcell_fin n k).toFinset (by rw [Set.Finite.coe_toFinset])
    (dyadicCellColor n k,
      Fin.castLE hcard_le ((hcell_fin n k).toFinset.equivFin ⟨a.1, haT⟩))
  let eIdx : ((Fin 4 × Fin 5) × Fin N₀) ≃ Fin (20 * N₀) :=
    ((finProdFinEquiv.trans (Equiv.refl (Fin 20))).prodCongr (Equiv.refl (Fin N₀))).trans
      finProdFinEquiv
  let S : Fin (20 * N₀) → Set ℂ := fun i ↦
    {a : ℂ | ∃ ha : a ∈ Z, eIdx (colorMap ⟨a, ha⟩) = i}
  refine ⟨20 * N₀, S, Real.exp (-192 * C₀), Real.exp_pos _,
    fun i a ha ↦ hZ_ball ha.1,
    fun i a ha ↦ hZ_zero a ha.1,
    fun a ha0 hsup ↦
      ⟨eIdx (colorMap ⟨a.1, ⟨a.2, ha0, hsup⟩⟩), ⟨⟨a.2, ha0, hsup⟩, rfl⟩⟩,
    fun i ↦ ?_⟩
  refine finset_prod_ge_of_carleson_and_separated (fun a ha ↦ hZ_ball ha.1) hC₀_pos ?_ ?_
  · intro a ha b hb hab
    rcases ha with ⟨haZ, ha_col⟩
    rcases hb with ⟨hbZ, hb_col⟩
    have hcol_eq : colorMap ⟨a, haZ⟩ = colorMap ⟨b, hbZ⟩ :=
      eIdx.injective (ha_col.trans hb_col.symm)
    let na := dyadicRadGen a; let ka := dyadicAngIdx na a
    let nb := dyadicRadGen b; let kb := dyadicAngIdx nb b
    have hcell_ne : (na, ka) ≠ (nb, kb) := fun hcell_eq ↦ by
      have hn : na = nb := congrArg Prod.fst hcell_eq
      have hk : ka = kb := congrArg Prod.snd hcell_eq
      have hslot := congrArg (fun p : (Fin 4 × Fin 5) × Fin N₀ ↦ p.2.1) hcol_eq
      dsimp only [colorMap] at hslot
      have haT : a ∈ (hcell_fin na ka).toFinset :=
        (hcell_fin na ka).mem_toFinset.mpr ⟨haZ, hZ_ball haZ, rfl, rfl⟩
      have hbT : b ∈ (hcell_fin na ka).toFinset :=
        (hcell_fin na ka).mem_toFinset.mpr ⟨hbZ, hZ_ball hbZ, hn.symm, hn ▸ hk.symm⟩
      have hdep : ∀ (n₁ k₁ n₂ k₂ : ℕ) (_ : n₁ = n₂) (_ : k₁ = k₂)
          (h₁ : b ∈ (hcell_fin n₁ k₁).toFinset) (h₂ : b ∈ (hcell_fin n₂ k₂).toFinset),
          ((hcell_fin n₁ k₁).toFinset.equivFin ⟨b, h₁⟩).1 =
            ((hcell_fin n₂ k₂).toFinset.equivFin ⟨b, h₂⟩).1 := by
        rintro n₁ k₁ _ _ rfl rfl _ _; rfl
      have hEq := hdep nb kb na ka hn.symm hk.symm
        ((hcell_fin nb kb).mem_toFinset.mpr ⟨hbZ, hZ_ball hbZ, rfl, rfl⟩) hbT
      have hslot' : ((hcell_fin na ka).toFinset.equivFin ⟨a, haT⟩).1 =
          ((hcell_fin na ka).toFinset.equivFin ⟨b, hbT⟩).1 := by
        change ((hcell_fin na ka).toFinset.equivFin ⟨a, haT⟩).1 =
          ((hcell_fin nb kb).toFinset.equivFin
            ⟨b, (hcell_fin nb kb).mem_toFinset.mpr ⟨hbZ, hZ_ball hbZ, rfl, rfl⟩⟩).1 at hslot
        exact hslot.trans hEq
      have heq_sub : (⟨a, haT⟩ : (hcell_fin na ka).toFinset) = ⟨b, hbT⟩ :=
        (hcell_fin na ka).toFinset.equivFin.injective (Fin.ext hslot')
      exact hab (congrArg Subtype.val heq_sub)
    have hcc : dyadicCellColor na ka = dyadicCellColor nb kb := congrArg Prod.fst hcol_eq
    exact half_le_pseudoHyperbolicExpr_of_same_color_ne_cell
      ⟨hZ_ball haZ, rfl, rfl⟩ ⟨hZ_ball hbZ, rfl, rfl⟩ hcc hcell_ne
  · intro n k hk F hF
    exact hcarl_Z n k hk F fun b hb ↦ ⟨(hF hb).1.1, (hF hb).2⟩

end DyadicCarlesonTiling

end Complex
