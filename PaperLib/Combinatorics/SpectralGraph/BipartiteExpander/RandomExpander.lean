module

public import PaperLib.Combinatorics.SpectralGraph.BipartiteExpander.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbalanced Lossless Bipartite Expanders via Finite Counting

Unconditional existence of arbitrarily unbalanced lossless combinatorial and unique-neighbor
bipartite expanders via Pinsker's finite counting method over uniform $d$-element left
neighborhoods, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Unconditional expander existence**:
  `BipartiteGraph.exists_combinatorialExpander_unbalanced`,
  `BipartiteGraph.exists_strongUniqueNeighborExpander_unbalanced`,
  `BipartiteGraph.exists_weakUniqueNeighborExpander_unbalanced`.
- **Concrete non-vacuity witnesses**:
  `BipartiteGraph.exists_strongUniqueNeighborExpander_unbalanced_witness`,
  `BipartiteGraph.exists_concrete_strongUniqueNeighborExpander_half`.
-/

public section

open Finset
open scoped BigOperators

namespace BipartiteGraph

/-! ### 1. Factorial and Falling-Factorial Binomial Bounds -/

section FactorialBinomialBounds

/-- For every integer $k \ge 1$, $(1 + 1 / k)^k \le 3$. -/
private lemma one_add_inv_pow_le_three {k : ℕ} (hk : 1 ≤ k) :
    (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have h3 : (Real.exp (1 / (k : ℝ))) ^ k = Real.exp 1 := by
    rw [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt hk_pos)]
  exact h2.trans (h3.trans_le (le_of_lt Real.exp_one_lt_three))

/-- Elementary Stirling-type lower bound on the factorial: $k^k \le k!\, 3^k$ for all
$k \in \mathbb{N}$. -/
private lemma pow_le_factorial_mul_three_pow (k : ℕ) :
    (k : ℝ) ^ k ≤ (k.factorial : ℝ) * (3 : ℝ) ^ k := by
  induction k with
  | zero =>
    norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num [Nat.factorial_succ]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hstep : ((k : ℝ) + 1) ^ k ≤ 3 * (k : ℝ) ^ k := by
        calc
          ((k : ℝ) + 1) ^ k = ((1 + 1 / (k : ℝ)) * (k : ℝ)) ^ k := by
            congr 1
            rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hk_pos)]
          _ = (1 + 1 / (k : ℝ)) ^ k * (k : ℝ) ^ k := mul_pow _ _ _
          _ ≤ 3 * (k : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (one_add_inv_pow_le_three hk) (by positivity)
      calc
        ((k + 1 : ℕ) : ℝ) ^ (k + 1)
            = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by
              push_cast
              rw [pow_succ']
        _ ≤ ((k : ℝ) + 1) * (3 * (k : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ ((k : ℝ) + 1) * (3 * ((k.factorial : ℝ) * (3 : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ih (by norm_num)) (by positivity)
        _ = (((k + 1) * k.factorial : ℕ) : ℝ) * (3 : ℝ) ^ (k + 1) := by
              push_cast
              rw [pow_succ']
              ring
        _ = ((k + 1).factorial : ℝ) * (3 : ℝ) ^ (k + 1) := by
              rw [Nat.factorial_succ]

/-- Upper bound $\binom{n}{s} \le (3 n / s)^s$ for all $n \in \mathbb{N}$ and $s \ge 1$. -/
private lemma choose_le_three_mul_div_pow (n s : ℕ) (hs : 1 ≤ s) :
    (Nat.choose n s : ℝ) ≤ (3 * (n : ℝ) / (s : ℝ)) ^ s := by
  have hnat : Nat.choose n s * s.factorial ≤ n ^ s := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact n.descFactorial_le_pow s
  have hreal : (Nat.choose n s : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := by
    exact_mod_cast hnat
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hmul : (Nat.choose n s : ℝ) * (s : ℝ) ^ s ≤ (3 * (n : ℝ)) ^ s := by
    calc
      (Nat.choose n s : ℝ) * (s : ℝ) ^ s
          ≤ (Nat.choose n s : ℝ) * ((s.factorial : ℝ) * (3 : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left (pow_le_factorial_mul_three_pow s) (Nat.cast_nonneg _)
      _ = ((Nat.choose n s : ℝ) * (s.factorial : ℝ)) * (3 : ℝ) ^ s := by ring
      _ ≤ (n : ℝ) ^ s * (3 : ℝ) ^ s := mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = (3 * (n : ℝ)) ^ s := by
            rw [← mul_pow]
            ring
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact hmul

/-- Falling-factorial monotonicity ratio: $(r)_d\, m^d \le r^d\, (m)_d$ whenever $d \le r \le m$. -/
private lemma descFactorial_mul_pow_le {r m d : ℕ} (hdr : d ≤ r) (hrm : r ≤ m) :
    r.descFactorial d * m ^ d ≤ r ^ d * m.descFactorial d := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hdr' : d ≤ r := Nat.le_of_succ_le hdr
    have hdm' : d ≤ m := hdr'.trans hrm
    have hstep : (r - d) * m ≤ r * (m - d) := by
      have h1 : (r - d) * m + d * m = r * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hdr']
      have h2 : r * (m - d) + r * d = r * m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdm']
      have h3 : r * d ≤ d * m := by
        rw [Nat.mul_comm d m]
        exact Nat.mul_le_mul_right d hrm
      omega
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ' m d, pow_succ' r d]
    calc
      (r - d) * r.descFactorial d * (m * m ^ d)
          = ((r - d) * m) * (r.descFactorial d * m ^ d) := by ring
      _ ≤ (r * (m - d)) * (r ^ d * m.descFactorial d) := Nat.mul_le_mul hstep (ih hdr')
      _ = r * r ^ d * ((m - d) * m.descFactorial d) := by ring

/-- Binomial ratio inequality $\binom{r}{d} m^d \le r^d \binom{m}{d}$ for all $r \le m$ and
$d \in \mathbb{N}$. -/
private lemma choose_mul_pow_le_pow_mul_choose {r m d : ℕ} (hrm : r ≤ m) :
    Nat.choose r d * m ^ d ≤ r ^ d * Nat.choose m d := by
  rcases lt_or_ge r d with hrd | hdr
  · rw [Nat.choose_eq_zero_of_lt hrd, zero_mul]
    exact Nat.zero_le _
  · refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos d)
    calc
      d.factorial * (Nat.choose r d * m ^ d)
          = (d.factorial * Nat.choose r d) * m ^ d := by ring
      _ = r.descFactorial d * m ^ d := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ r ^ d * m.descFactorial d := descFactorial_mul_pow_le hdr hrm
      _ = r ^ d * (d.factorial * Nat.choose m d) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = d.factorial * (r ^ d * Nat.choose m d) := by ring

end FactorialBinomialBounds

/-! ### 2. Uniform $d$-Subset Configuration Space and Bad-Event Counting -/

section UniformNeighborhoodCounting

/-- Configuration space $\binom{\mathrm{Fin}\, m}{d}^{\mathrm{Fin}\, n}$ of assignments of
$d$-element right neighborhoods to each of the $n$ left vertices. -/
private abbrev Config (n m d : ℕ) : Type :=
  Fin n → ↥((Finset.univ : Finset (Fin m)).powersetCard d)

/-- Cardinality of the configuration space: $|\Omega| = \binom{m}{d}^n$. -/
private lemma card_config (n m d : ℕ) :
    Fintype.card (Config n m d) = (Nat.choose m d) ^ n := by
  rw [Fintype.card_fun, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- The bipartite graph on $\mathrm{Fin}\, n$ and $\mathrm{Fin}\, m$ determined by a
left-neighborhood assignment $f \in \Omega$. -/
private def graphOf {n m d : ℕ} (f : Config n m d) : BipartiteGraph (Fin n) (Fin m) :=
  ofAdj (fun u v ↦ v ∈ (f u).1)

/-- In `graphOf f`, the left neighborhood of $u$ is precisely the assigned $d$-subset `(f u).1`. -/
private lemma graphOf_topNeighborFinset {n m d : ℕ} (f : Config n m d) (u : Fin n) :
    (graphOf f).topNeighborFinset u = (f u).1 := by
  ext v
  simp [graphOf]

/-- Every bipartite graph `graphOf f` is $d$-left-regular. -/
private lemma graphOf_isLeftRegular {n m d : ℕ} (f : Config n m d) :
    (graphOf f).IsLeftRegular d := by
  rw [isLeftRegular_iff_leftDegree]
  intro u
  rw [leftDegree_def, graphOf_topNeighborFinset]
  exact (Finset.mem_powersetCard.mp (f u).2).2

/-- Every bipartite graph `graphOf f` is $\beta$-unbalanced whenever $m \le \beta n$. -/
private lemma graphOf_isUnbalanced {n m d : ℕ} {β : ℝ} (hm : (m : ℝ) ≤ β * (n : ℝ))
    (f : Config n m d) :
    (graphOf f).IsUnbalanced β := by
  rw [isUnbalanced_iff, Fintype.card_fin, Fintype.card_fin]
  exact hm

/-- Every subset $A \subseteq \mathrm{Fin}\, m$ of size $|A| \le r \le m$ is contained in an
$r$-element subset $T \subseteq \mathrm{Fin}\, m$. -/
private lemma exists_superset_card_eq {m r : ℕ} (A : Finset (Fin m)) (hAr : #A ≤ r)
    (hrm : r ≤ m) :
    ∃ T : Finset (Fin m), A ⊆ T ∧ #T = r := by
  have hdiff : r - #A ≤ #(Finset.univ \ A) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦ (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
  refine ⟨A ∪ B, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hBcard]
  omega

/-- Configurations $f \in \Omega$ whose assigned neighborhoods on $S$ all lie inside $T$. -/
private noncomputable def badForST (n m d : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) :
    Finset (Config n m d) := by
  classical
  exact Finset.univ.filter (fun f ↦ ∀ u ∈ S, (f u).1 ⊆ T)

/-- Exact count of configurations mapping every $u \in S$ into $T$:
$\binom{|T|}{d}^{|S|} \binom{m}{d}^{n - |S|}$. -/
private lemma card_badForST (n m d : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) :
    #(badForST n m d S T) = (Nat.choose (#T) d) ^ (#S) * (Nat.choose m d) ^ (n - #S) := by
  classical
  let Um := (Finset.univ : Finset (Fin m)).powersetCard d
  let UT := T.powersetCard d
  let e : ↥(badForST n m d S T) ≃ (↥S → ↥UT) × (↥(Finset.univ \ S) → ↥Um) :=
    { toFun := fun x ↦
        (fun u ↦ ⟨(x.1 u.1).1, Finset.mem_powersetCard.mpr
          ⟨(Finset.mem_filter.mp x.2).2 u.1 u.2, (Finset.mem_powersetCard.mp (x.1 u.1).2).2⟩⟩,
         fun u ↦ x.1 u.1)
      invFun := fun p ↦
        ⟨fun u ↦
          if hu : u ∈ S then
            ⟨(p.1 ⟨u, hu⟩).1, Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp (p.1 ⟨u, hu⟩).2).2⟩⟩
          else
            p.2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu ↦ by
           dsimp only
           split_ifs
           exact (Finset.mem_powersetCard.mp (p.1 ⟨u, hu⟩).2).1⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        funext u
        dsimp only
        split_ifs with hu
        · exact Subtype.ext rfl
        · rfl
      right_inv := fun p ↦ by
        rcases p with ⟨g, h⟩
        apply Prod.ext
        · funext ⟨u, hu⟩
          apply Subtype.ext
          dsimp only
          split_ifs
          rfl
        · funext ⟨u, hu⟩
          have hu' : u ∉ S := (Finset.mem_sdiff.mp hu).2
          dsimp only
          split_ifs
          rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

/-- Set of configurations in $\Omega$ failing $(d, \delta, \alpha)$-combinatorial expansion. -/
private noncomputable def badConfigs (n m d : ℕ) (δ α : ℝ) : Finset (Config n m d) := by
  classical
  exact Finset.univ.filter (fun f ↦ ¬ (graphOf f).IsCombinatorialExpander d δ α)

/-- Covering of non-expanding configurations by triples $(s, S, T)$ with
$1 \le s \le \lfloor \delta n \rfloor$, $|S| = s$, $|T| = (d - 2) s$, and
$N_{G(f)}(S) \subseteq T$. -/
private lemma badConfigs_subset_biUnion {n m d q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hd : d = 4 * q)
    (hδm : ((d - 2 : ℕ) : ℝ) * (δ * (n : ℝ)) ≤ (m : ℝ)) :
    badConfigs n m d δ (1 - 1 / (2 * (q : ℝ))) ⊆
      (Finset.Icc 1 ⌊δ * (n : ℝ)⌋₊).biUnion fun s ↦
        ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion fun S ↦
          ((Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s)).biUnion fun T ↦
            badForST n m d S T := by
  classical
  intro f hf
  have hnot : ¬ (graphOf f).IsCombinatorialExpander d δ (1 - 1 / (2 * (q : ℝ))) :=
    (Finset.mem_filter.mp hf).2
  rw [isCombinatorialExpander_iff] at hnot
  push Not at hnot
  obtain ⟨S, hSne, hSlt, hNlt⟩ := hnot (graphOf_isLeftRegular f)
  rw [Fintype.card_fin] at hSlt
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_cast : (d : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hd
  have hd2_cast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
  have hαd : (1 - 1 / (2 * (q : ℝ))) * (d : ℝ) = ((d - 2 : ℕ) : ℝ) := by
    rw [hd_cast, hd2_cast, hd_cast]
    field_simp
    ring
  have hNlt_nat : #((graphOf f).rightNeighbors S) < (d - 2) * #S := by
    have hNlt' : (#((graphOf f).rightNeighbors S) : ℝ) < (((d - 2) * #S : ℕ) : ℝ) := by
      rw [Nat.cast_mul, ← hαd]
      exact hNlt
    exact Nat.cast_lt.mp hNlt'
  have hs1 : 1 ≤ #S := hSne.card_pos
  have hsK : #S ≤ ⌊δ * (n : ℝ)⌋₊ := Nat.le_floor (le_of_lt hSlt)
  have hrm : (d - 2) * #S ≤ m := by
    have hrm_real : (((d - 2) * #S : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (le_of_lt hSlt) (Nat.cast_nonneg _)).trans hδm
    exact Nat.cast_le.mp hrm_real
  obtain ⟨T, hNT, hTcard⟩ :=
    exists_superset_card_eq ((graphOf f).rightNeighbors S) (le_of_lt hNlt_nat) hrm
  rw [Finset.mem_biUnion]
  refine ⟨#S, Finset.mem_Icc.mpr ⟨hs1, hsK⟩, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun u hu v hv ↦ hNT ?_⟩
  exact ((graphOf f).mem_rightNeighbors_iff S v).mpr ⟨u, hu, hv⟩

/-- Union bound on the number of configurations in $\Omega$ failing combinatorial expansion. -/
private lemma card_badConfigs_le {n m d q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hd : d = 4 * q)
    (hδm : ((d - 2 : ℕ) : ℝ) * (δ * (n : ℝ)) ≤ (m : ℝ)) :
    #(badConfigs n m d δ (1 - 1 / (2 * (q : ℝ)))) ≤
      ∑ s ∈ Finset.Icc 1 ⌊δ * (n : ℝ)⌋₊,
        Nat.choose n s *
          (Nat.choose m ((d - 2) * s) *
            ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) := by
  refine (Finset.card_le_card (badConfigs_subset_biUnion hq hd hδm)).trans ?_
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
  refine Finset.card_biUnion_le.trans ?_
  have hS_term : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      #(((Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s)).biUnion
        (fun T ↦ badForST n m d S T)) ≤
      Nat.choose m ((d - 2) * s) *
        ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s)) := by
    intro S hS
    have hScard : #S = s := (Finset.mem_powersetCard.mp hS).2
    refine Finset.card_biUnion_le.trans_eq ?_
    calc
      ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s), #(badForST n m d S T)
          = ∑ _T ∈ (Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s),
              ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s)) := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hTcard : #T = (d - 2) * s := (Finset.mem_powersetCard.mp hT).2
            rw [card_badForST, hScard, hTcard]
      _ = #((Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s)) *
            ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose m ((d - 2) * s) *
            ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s)) := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        #(((Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s)).biUnion
          (fun T ↦ badForST n m d S T))
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (Nat.choose m ((d - 2) * s) *
              ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) :=
          Finset.sum_le_sum hS_term
    _ = #((Finset.univ : Finset (Fin n)).powersetCard s) *
          (Nat.choose m ((d - 2) * s) *
            ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose n s *
          (Nat.choose m ((d - 2) * s) *
            ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end UniformNeighborhoodCounting

/-! ### 3. Analytic Parameter Estimates and Existence Theorems -/

section AnalyticAndExistence

/-- Partial geometric sum bound $\sum_{s=1}^{K} 2^{-s} \le 1 - 2^{-K}$ for every
$K \in \mathbb{N}$. -/
private lemma sum_Icc_half_pow_le (K : ℕ) :
    ∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s ≤ 1 - (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hIcc, Finset.sum_insert hnotMem]
    have hpow : (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) := pow_succ _ K
    linarith

/-- Strict geometric tail bound $\sum_{s=1}^{K} 2^{-s} < 1$ for every $K \in \mathbb{N}$. -/
private lemma sum_Icc_half_pow_lt_one (K : ℕ) :
    ∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s < 1 := by
  have h1 := sum_Icc_half_pow_le K
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
  linarith

/-- Per-size bad-configuration bound: for each $1 \le s \le \delta n$, the $s$-th union-bound
summand is at most $2^{-s} \binom{m}{d}^n$. -/
private lemma badTerm_le_half_pow {n m d s : ℕ} {β δ : ℝ}
    (hβ0 : 0 < β) (hd8 : 8 ≤ d) (hdm : d ≤ m) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hsn_delta : (s : ℝ) ≤ δ * (n : ℝ))
    (hm_low : (β / 2) * (n : ℝ) < (m : ℝ))
    (hrm : (d - 2) * s ≤ m)
    (hδ_pos : 0 < δ)
    (hδ_eq : δ = β ^ 2 / (8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2)) :
    ((Nat.choose n s *
        (Nat.choose m ((d - 2) * s) *
          ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ s * ((Nat.choose m d : ℝ) ^ n) := by
  let r : ℕ := (d - 2) * s
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hs1.trans hsn)
  have hm_pos : (0 : ℝ) < (m : ℝ) := (by positivity : (0 : ℝ) < (β / 2) * (n : ℝ)).trans hm_low
  have hr1 : 1 ≤ r := Nat.mul_pos (by omega) hs1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hchoose_md_pos : (0 : ℝ) < (Nat.choose m d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hdm)
  have hchoose_rd_le : (Nat.choose r d : ℝ) ≤ ((r : ℝ) / (m : ℝ)) ^ d * (Nat.choose m d : ℝ) := by
    have hnat : (Nat.choose r d : ℝ) * (m : ℝ) ^ d ≤ (r : ℝ) ^ d * (Nat.choose m d : ℝ) := by
      exact_mod_cast choose_mul_pow_le_pow_mul_choose hrm
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact hnat
  have hchoose_rd_pow :
      (Nat.choose r d : ℝ) ^ s ≤ ((r : ℝ) / (m : ℝ)) ^ (d * s) * (Nat.choose m d : ℝ) ^ s := by
    calc
      (Nat.choose r d : ℝ) ^ s
          ≤ (((r : ℝ) / (m : ℝ)) ^ d * (Nat.choose m d : ℝ)) ^ s :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hchoose_rd_le s
      _ = ((r : ℝ) / (m : ℝ)) ^ (d * s) * (Nat.choose m d : ℝ) ^ s := by
            rw [mul_pow, ← pow_mul]
  have hds_eq : d * s = r + 2 * s := by
    dsimp only [r]
    have hd_split : d = (d - 2) + 2 := by omega
    calc
      d * s = ((d - 2) + 2) * s := by rw [← hd_split]
      _ = (d - 2) * s + 2 * s := by ring
  let base : ℝ := (3 * (n : ℝ) / (s : ℝ)) * (3 : ℝ) ^ (d - 2) * ((r : ℝ) / (m : ℝ)) ^ 2
  have hprod_le_base :
      (Nat.choose n s : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose r d : ℝ) ^ s ≤
        base ^ s * (Nat.choose m d : ℝ) ^ s := by
    have h1 := choose_le_three_mul_div_pow n s hs1
    have h2 := choose_le_three_mul_div_pow m r hr1
    have h12 :
        (Nat.choose n s : ℝ) * (Nat.choose m r : ℝ) ≤
          (3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (m : ℝ) / (r : ℝ)) ^ r :=
      mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    have h123 :
        (Nat.choose n s : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose r d : ℝ) ^ s ≤
          ((3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (m : ℝ) / (r : ℝ)) ^ r) *
            (((r : ℝ) / (m : ℝ)) ^ (d * s) * (Nat.choose m d : ℝ) ^ s) :=
      mul_le_mul h12 hchoose_rd_pow (by positivity) (by positivity)
    have hcancel :
        (3 * (m : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) / (m : ℝ)) ^ r = (3 : ℝ) ^ r := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hrearr :
        ((3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (m : ℝ) / (r : ℝ)) ^ r) *
          (((r : ℝ) / (m : ℝ)) ^ (d * s) * (Nat.choose m d : ℝ) ^ s) =
        base ^ s * (Nat.choose m d : ℝ) ^ s := by
      rw [hds_eq, pow_add ((r : ℝ) / (m : ℝ)) r (2 * s)]
      calc
        ((3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (m : ℝ) / (r : ℝ)) ^ r) *
            (((r : ℝ) / (m : ℝ)) ^ r * ((r : ℝ) / (m : ℝ)) ^ (2 * s) *
              (Nat.choose m d : ℝ) ^ s)
            = (3 * (n : ℝ) / (s : ℝ)) ^ s *
                ((3 * (m : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) / (m : ℝ)) ^ r) *
                ((r : ℝ) / (m : ℝ)) ^ (2 * s) * (Nat.choose m d : ℝ) ^ s := by ring
        _ = (3 * (n : ℝ) / (s : ℝ)) ^ s * (3 : ℝ) ^ r *
              ((r : ℝ) / (m : ℝ)) ^ (2 * s) * (Nat.choose m d : ℝ) ^ s := by rw [hcancel]
        _ = (3 * (n : ℝ) / (s : ℝ)) ^ s * ((3 : ℝ) ^ (d - 2)) ^ s *
              (((r : ℝ) / (m : ℝ)) ^ 2) ^ s * (Nat.choose m d : ℝ) ^ s := by
              dsimp only [r]
              rw [pow_mul (3 : ℝ) (d - 2) s, pow_mul ((r : ℝ) / (m : ℝ)) 2 s]
        _ = base ^ s * (Nat.choose m d : ℝ) ^ s := by
              dsimp only [base]
              rw [← mul_pow, ← mul_pow]
    exact h123.trans_eq hrearr
  have hbase_le : base ≤ 1 / 2 := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow3 : 3 * (3 : ℝ) ^ (d - 2) = (3 : ℝ) ^ (d - 1) := by
      have hd_sub : d - 1 = (d - 2) + 1 := by omega
      rw [hd_sub, pow_succ']
    have hbase_eq :
        base = (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2 *
          ((s : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) := by
      dsimp only [base, r]
      rw [Nat.cast_mul, ← hpow3]
      field_simp
    have hnum : (s : ℝ) * (n : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
      calc
        (s : ℝ) * (n : ℝ) ≤ (δ * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsn_delta (Nat.cast_nonneg n)
        _ = δ * (n : ℝ) ^ 2 := by ring
    have hden : (β ^ 2 / 4) * (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hsq : ((β / 2) * (n : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hm_low) 2
      linarith [show ((β / 2) * (n : ℝ)) ^ 2 = (β ^ 2 / 4) * (n : ℝ) ^ 2 by ring]
    have hfrac : (s : ℝ) * (n : ℝ) / (m : ℝ) ^ 2 ≤ 4 * δ / β ^ 2 := by
      have hdiv1 :
          (s : ℝ) * (n : ℝ) / (m : ℝ) ^ 2 ≤
            (δ * (n : ℝ) ^ 2) / ((β ^ 2 / 4) * (n : ℝ) ^ 2) := by
        calc
          (s : ℝ) * (n : ℝ) / (m : ℝ) ^ 2
              ≤ (δ * (n : ℝ) ^ 2) / (m : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (δ * (n : ℝ) ^ 2) / ((β ^ 2 / 4) * (n : ℝ) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hdiv2 : (δ * (n : ℝ) ^ 2) / ((β ^ 2 / 4) * (n : ℝ) ^ 2) = 4 * δ / β ^ 2 := by
        field_simp
      exact hdiv1.trans_eq hdiv2
    rw [hbase_eq]
    calc
      (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2 * ((s : ℝ) * (n : ℝ) / (m : ℝ) ^ 2)
          ≤ (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2 * (4 * δ / β ^ 2) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 1 / 2 := by
            rw [hδ_eq]
            field_simp
            ring
  have hbase_pow : base ^ s ≤ (1 / 2 : ℝ) ^ s :=
    pow_le_pow_left₀ (by positivity) hbase_le s
  have hpow_n :
      (Nat.choose m d : ℝ) ^ n =
        (Nat.choose m d : ℝ) ^ s * (Nat.choose m d : ℝ) ^ (n - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsn]
  push_cast
  rw [hpow_n]
  calc
    (Nat.choose n s : ℝ) *
        ((Nat.choose m ((d - 2) * s) : ℝ) *
          ((Nat.choose ((d - 2) * s) d : ℝ) ^ s * (Nat.choose m d : ℝ) ^ (n - s)))
        = ((Nat.choose n s : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose r d : ℝ) ^ s) *
            (Nat.choose m d : ℝ) ^ (n - s) := by
          dsimp only [r]
          ring
    _ ≤ (base ^ s * (Nat.choose m d : ℝ) ^ s) * (Nat.choose m d : ℝ) ^ (n - s) :=
          mul_le_mul_of_nonneg_right hprod_le_base (by positivity)
    _ ≤ ((1 / 2 : ℝ) ^ s * (Nat.choose m d : ℝ) ^ s) * (Nat.choose m d : ℝ) ^ (n - s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbase_pow (by positivity)) (by positivity)
    _ = (1 / 2 : ℝ) ^ s * ((Nat.choose m d : ℝ) ^ s * (Nat.choose m d : ℝ) ^ (n - s)) := by
          ring

/-- Existence of a good configuration $f \in \Omega$ whose bipartite graph `graphOf f` is a
$(d, \delta, 1 - 1 / (2 q))$-combinatorial expander. -/
private lemma exists_good_config {n m d q : ℕ} {β δ : ℝ}
    (hβ0 : 0 < β) (hq : 2 ≤ q) (hd : d = 4 * q)
    (hdm : d ≤ m) (hn1 : 1 ≤ n)
    (hm_low : (β / 2) * (n : ℝ) < (m : ℝ))
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hδm : ((d - 2 : ℕ) : ℝ) * (δ * (n : ℝ)) ≤ (m : ℝ))
    (hδ_eq : δ = β ^ 2 / (8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2)) :
    ∃ f : Config n m d,
      (graphOf f).IsCombinatorialExpander d δ (1 - 1 / (2 * (q : ℝ))) := by
  classical
  by_contra hno
  push Not at hno
  let K : ℕ := ⌊δ * (n : ℝ)⌋₊
  have hbad_univ : badConfigs n m d δ (1 - 1 / (2 * (q : ℝ))) = Finset.univ := by
    ext f
    exact ⟨fun _ ↦ Finset.mem_univ f,
      fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ f, hno f⟩⟩
  have hbad_card : #(badConfigs n m d δ (1 - 1 / (2 * (q : ℝ)))) = (Nat.choose m d) ^ n := by
    rw [hbad_univ, Finset.card_univ, card_config]
  have hd8 : 8 ≤ d := by omega
  have hchoose_md_pos : (0 : ℝ) < (Nat.choose m d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hdm)
  have hΩ_pos : (0 : ℝ) < (Nat.choose m d : ℝ) ^ n := by positivity
  have hsum_le :
      ((Nat.choose m d : ℝ) ^ n) ≤
        ∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s * ((Nat.choose m d : ℝ) ^ n) := by
    have hnat_raw :
        (Nat.choose m d) ^ n ≤
          ∑ s ∈ Finset.Icc 1 K,
            Nat.choose n s *
              (Nat.choose m ((d - 2) * s) *
                ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) := by
      rw [← hbad_card]
      exact card_badConfigs_le hq hd hδm
    have hnat :
        ((Nat.choose m d : ℝ) ^ n) ≤
          ((∑ s ∈ Finset.Icc 1 K,
            Nat.choose n s *
              (Nat.choose m ((d - 2) * s) *
                ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) : ℕ) : ℝ) := by
      exact_mod_cast hnat_raw
    rw [Nat.cast_sum] at hnat
    refine hnat.trans (Finset.sum_le_sum fun s hs ↦ ?_)
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsK : s ≤ K := (Finset.mem_Icc.mp hs).2
    have hsn_delta : (s : ℝ) ≤ δ * (n : ℝ) :=
      (Nat.cast_le.mpr hsK).trans (Nat.floor_le (by positivity))
    have hsn : s ≤ n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hsn_real : (s : ℝ) ≤ (n : ℝ) := by
        calc
          (s : ℝ) ≤ δ * (n : ℝ) := hsn_delta
          _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right (le_of_lt hδ_lt_one) (by positivity)
          _ = (n : ℝ) := one_mul _
      exact Nat.cast_le.mp hsn_real
    have hrm : (d - 2) * s ≤ m := by
      have hrm_real : (((d - 2) * s : ℕ) : ℝ) ≤ (m : ℝ) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left hsn_delta (Nat.cast_nonneg _)).trans hδm
      exact Nat.cast_le.mp hrm_real
    exact badTerm_le_half_pow hβ0 hd8 hdm hs1 hsn hsn_delta hm_low hrm hδ_pos hδ_eq
  have hlt : ((Nat.choose m d : ℝ) ^ n) < (Nat.choose m d : ℝ) ^ n := by
    calc
      (Nat.choose m d : ℝ) ^ n
          ≤ ∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s * ((Nat.choose m d : ℝ) ^ n) := hsum_le
      _ = (∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s) * ((Nat.choose m d : ℝ) ^ n) := by
            rw [← Finset.sum_mul]
      _ < 1 * ((Nat.choose m d : ℝ) ^ n) :=
            mul_lt_mul_of_pos_right (sum_Icc_half_pow_lt_one K) hΩ_pos
      _ = (Nat.choose m d : ℝ) ^ n := one_mul _
  exact lt_irrefl _ hlt

/-- Core existence theorem producing a single bipartite graph family that is simultaneously a
$(d, \delta, 1 - \varepsilon)$-combinatorial expander and a
$(d, \delta, 1 - \varepsilon)$-strong unique-neighbor expander. -/
private lemma exists_lossless_expander_core {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (δ : ℝ) (d n₀ : ℕ), 0 < δ ∧ 1 ≤ d ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (m : ℕ) (G : BipartiteGraph (Fin n) (Fin m)),
        G.IsLeftRegular d ∧ G.IsUnbalanced β ∧
          G.IsCombinatorialExpander d δ (1 - ε) ∧
          G.IsStrongUniqueNeighborExpander d δ (1 - ε) := by
  let q : ℕ := max 2 ⌈1 / ε⌉₊
  let d : ℕ := 4 * q
  let δ : ℝ := β ^ 2 / (8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2)
  let n₀ : ℕ := max 1 ⌈(2 * (d : ℝ)) / β⌉₊
  have hq2 : 2 ≤ q := le_max_left 2 ⌈1 / ε⌉₊
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_inv : 1 / (q : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (q : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (Nat.cast_le.mpr (le_max_right 2 _))
    rw [div_le_iff₀ hq_pos]
    have h1 : 1 ≤ (q : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    linarith
  have hd8 : 8 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := by
    have hpow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
    have hd2_ge : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ d - 2 by omega)
    have hden : (8 : ℝ) ≤ 8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2 := by
      calc
        (8 : ℝ) = 8 * 1 * 1 ^ 2 := by ring
        _ ≤ 8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2 := by gcongr
    have hβ_sq : β ^ 2 ≤ 1 := by nlinarith
    have hδ_le : δ ≤ 1 / 8 := by
      dsimp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hδ_d2 : ((d - 2 : ℕ) : ℝ) * δ ≤ β / 2 := by
    have hpow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
    have hd2_ge : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ d - 2 by omega)
    have hden : (8 : ℝ) ≤ 8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) := by
      calc
        (8 : ℝ) = 8 * 1 * 1 := by ring
        _ ≤ 8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) := by gcongr
    have hmul_eq :
        ((d - 2 : ℕ) : ℝ) * δ =
          β ^ 2 / (8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ)) := by
      dsimp only [δ]
      field_simp
    rw [hmul_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨δ, d, n₀, hδ_pos, hd1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ceil : (2 * (d : ℝ)) / β ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn))
  have h2d_le : 2 * (d : ℝ) ≤ β * (n : ℝ) := by
    linarith [(div_le_iff₀ hβ0).mp hn_ceil]
  let m : ℕ := ⌊β * (n : ℝ)⌋₊
  have hm_upper : (m : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (by positivity)
  have h2d_nat : 2 * d ≤ m := Nat.le_floor (by exact_mod_cast h2d_le)
  have hdm : d ≤ m := by omega
  have hm_low : (β / 2) * (n : ℝ) < (m : ℝ) := by
    have hlt1 : β * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hd_real : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd8
    linarith
  have hδm : ((d - 2 : ℕ) : ℝ) * (δ * (n : ℝ)) ≤ (m : ℝ) := by
    calc
      ((d - 2 : ℕ) : ℝ) * (δ * (n : ℝ))
          = (((d - 2 : ℕ) : ℝ) * δ) * (n : ℝ) := by ring
      _ ≤ (β / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ_d2 (by positivity)
      _ ≤ (m : ℝ) := le_of_lt hm_low
  obtain ⟨f, hf⟩ :=
    exists_good_config hβ0 hq2 rfl hdm hn1 hm_low hδ_pos hδ_lt_one hδm rfl
  refine ⟨m, graphOf f, graphOf_isLeftRegular f, graphOf_isUnbalanced hm_upper f, ?_, ?_⟩
  · have hα_comb : 1 - ε ≤ 1 - 1 / (2 * (q : ℝ)) := by
      have hhalf_le : 1 / (2 * (q : ℝ)) ≤ 1 / (q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    exact hf.mono_alpha hα_comb
  · have hun_raw := hf.isStrongUniqueNeighborExpander_of_one_sub
    have h2eq : 1 - 2 * (1 / (2 * (q : ℝ))) = 1 - 1 / (q : ℝ) := by
      field_simp
    rw [h2eq] at hun_raw
    exact hun_raw.mono_alpha (by linarith)

/-- Unconditional existence of arbitrarily unbalanced lossless combinatorial expanders:
for every $\varepsilon > 0$ and $\beta \in (0, 1]$, there exist $\delta > 0$ and integers
$d, n_0 \ge 1$ such that for every $n \ge n_0$, there exist $m \in \mathbb{N}$ and a
$d$-left-regular, $\beta$-unbalanced $(d, \delta, 1 - \varepsilon)$-combinatorial expander
on $\mathrm{Fin}\, n$ and $\mathrm{Fin}\, m$. -/
theorem exists_combinatorialExpander_unbalanced {ε β : ℝ} (hε : 0 < ε)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (δ : ℝ) (d n₀ : ℕ), 0 < δ ∧ 1 ≤ d ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (m : ℕ) (G : BipartiteGraph (Fin n) (Fin m)),
        G.IsLeftRegular d ∧ G.IsUnbalanced β ∧
          G.IsCombinatorialExpander d δ (1 - ε) := by
  obtain ⟨δ, d, n₀, hδ, hd, hgen⟩ := exists_lossless_expander_core hε hβ0 hβ1
  refine ⟨δ, d, n₀, hδ, hd, fun n hn ↦ ?_⟩
  obtain ⟨m, G, hreg, hunb, hcomb, _⟩ := hgen n hn
  exact ⟨m, G, hreg, hunb, hcomb⟩

/-- Unconditional existence of arbitrarily unbalanced lossless unique-neighbor expanders:
for every $\varepsilon > 0$ and $\beta \in (0, 1]$, there exist $\delta > 0$ and integers
$d, n_0 \ge 1$ such that for every $n \ge n_0$, there exist $m \in \mathbb{N}$ and a
$d$-left-regular, $\beta$-unbalanced $(d, \delta, 1 - \varepsilon)$-strong
unique-neighbor expander on $\mathrm{Fin}\, n$ and $\mathrm{Fin}\, m$. -/
theorem exists_strongUniqueNeighborExpander_unbalanced {ε β : ℝ} (hε : 0 < ε)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (δ : ℝ) (d n₀ : ℕ), 0 < δ ∧ 1 ≤ d ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (m : ℕ) (G : BipartiteGraph (Fin n) (Fin m)),
        G.IsLeftRegular d ∧ G.IsUnbalanced β ∧
          G.IsStrongUniqueNeighborExpander d δ (1 - ε) := by
  obtain ⟨δ, d, n₀, hδ, hd, hgen⟩ := exists_lossless_expander_core hε hβ0 hβ1
  refine ⟨δ, d, n₀, hδ, hd, fun n hn ↦ ?_⟩
  obtain ⟨m, G, hreg, hunb, _, hun⟩ := hgen n hn
  exact ⟨m, G, hreg, hunb, hun⟩

/-- Unconditional existence of arbitrarily unbalanced weak unique-neighbor expanders:
for every $\beta \in (0, 1]$, there exist $\delta > 0$ and integers $d, n_0 \ge 1$ such
that for every $n \ge n_0$, there exist $m \in \mathbb{N}$ and a $d$-left-regular,
$\beta$-unbalanced $(d, \delta)$-weak unique-neighbor expander on $\mathrm{Fin}\, n$ and
$\mathrm{Fin}\, m$. -/
theorem exists_weakUniqueNeighborExpander_unbalanced {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (δ : ℝ) (d n₀ : ℕ), 0 < δ ∧ 1 ≤ d ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (m : ℕ) (G : BipartiteGraph (Fin n) (Fin m)),
        G.IsLeftRegular d ∧ G.IsUnbalanced β ∧
          G.IsWeakUniqueNeighborExpander d δ := by
  obtain ⟨δ, d, n₀, hδ, hd, hgen⟩ :=
    exists_strongUniqueNeighborExpander_unbalanced (by norm_num : (0 : ℝ) < 1 / 3) hβ0 hβ1
  refine ⟨δ, d, n₀, hδ, hd, fun n hn ↦ ?_⟩
  obtain ⟨m, G, hreg, hunb, hun⟩ := hgen n hn
  exact ⟨m, G, hreg, hunb, hun.isWeakUniqueNeighborExpander (by norm_num) (by omega)⟩

/-- Concrete non-vacuity witness instantiating
`BipartiteGraph.exists_strongUniqueNeighborExpander_unbalanced` at $\varepsilon = 1 / 2$
and $\beta = 1 / 2$. -/
theorem exists_strongUniqueNeighborExpander_unbalanced_witness :
    ∃ (δ : ℝ) (d n₀ : ℕ), 0 < δ ∧ 1 ≤ d ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (m : ℕ) (G : BipartiteGraph (Fin n) (Fin m)),
        G.IsLeftRegular d ∧ G.IsUnbalanced (1 / 2) ∧
          G.IsStrongUniqueNeighborExpander d δ (1 - 1 / 2) :=
  exists_strongUniqueNeighborExpander_unbalanced (by norm_num) (by norm_num) (by norm_num)

/-- Single-graph non-vacuity witness at $\varepsilon = 1 / 2$ and $\beta = 1 / 2$ on
nonempty finite vertex sets (`1 ≤ n`, `1 ≤ m`, `1 ≤ d`, `0 < δ`). -/
theorem exists_concrete_strongUniqueNeighborExpander_half :
    ∃ (δ : ℝ) (d n m : ℕ) (G : BipartiteGraph (Fin n) (Fin m)),
      0 < δ ∧ 1 ≤ d ∧ 1 ≤ n ∧ 1 ≤ m ∧
        G.IsLeftRegular d ∧ G.IsUnbalanced (1 / 2) ∧
        G.IsStrongUniqueNeighborExpander d δ (1 / 2) := by
  obtain ⟨δ, d, n₀, hδ, hd, hgen⟩ := exists_strongUniqueNeighborExpander_unbalanced_witness
  let n : ℕ := max 1 n₀
  have hn : 1 ≤ n := le_max_left 1 n₀
  obtain ⟨m, G, hreg, hunb, hexp⟩ := hgen n (le_max_right 1 n₀)
  have hdeg : #(G.topNeighborFinset ⟨0, by omega⟩) = d := by
    rw [← leftDegree_def]
    exact hreg.leftDegree_eq ⟨0, by omega⟩
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < #(G.topNeighborFinset ⟨0, by omega⟩))
  have hm : 1 ≤ m := by
    have hv0 := v₀.isLt
    omega
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  exact ⟨δ, d, n, m, G, hδ, hd, hn, hm, hreg, hunb, hhalf ▸ hexp⟩

end AnalyticAndExistence

end BipartiteGraph
