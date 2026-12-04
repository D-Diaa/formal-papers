module

public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic.FinCases
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Stable Ordinal Patterns, Normalized Permutation Entropy, and Univariate Permutation Entropy

This module develops stable ordinal patterns (`PaperLib.InformationTheory.ordinalPattern`) over
arbitrary linear orders under the Cao–Tung–Gao–Protopopescu–Hively tie-breaking convention,
empirical ordinal-pattern distributions (`PaperLib.InformationTheory.patternFreq`) and normalized
permutation entropy (`PaperLib.InformationTheory.normalizedPermEntropy`) on finite index sets
together with their simplex bounds, zero/unit extremal characterizations, bijection and Cartesian
product-fiber invariance, boundary-perturbation estimates, and uniform-continuity convergence on
$[0, 1]^{\mathfrak{S}_m}$, and the Bandt–Pompe delay-embedding univariate permutation entropy
(`PaperLib.InformationTheory.permutationEntropy`).

## Main definitions

- `PaperLib.InformationTheory.ordinalPattern`: stable sorting permutation of a finite tuple.
- `PaperLib.InformationTheory.patternFreq`: empirical relative frequency of ordinal patterns.
- `PaperLib.InformationTheory.normalizedPermEntropy`: normalized Shannon entropy on
  $\mathfrak{S}_m$.
- `PaperLib.InformationTheory.timeEmbeddingWindows`, `PaperLib.InformationTheory.timeEmbeddingVec`,
  `PaperLib.InformationTheory.permutationEntropy`: Bandt–Pompe univariate delay-embedding
  permutation entropy.

## Main results

- `PaperLib.InformationTheory.monotone_comp_ordinalPattern`,
  `PaperLib.InformationTheory.isStable_ordinalPattern`,
  `PaperLib.InformationTheory.eq_ordinalPattern_iff`,
  `PaperLib.InformationTheory.ordinalPattern_eq_refl_iff_monotone`,
  `PaperLib.InformationTheory.ordinalPattern_eq_of_lt_iff`,
  `PaperLib.InformationTheory.ordinalPattern_comp_of_strictMono`,
  `PaperLib.InformationTheory.ordinalPattern_eq_revPerm_of_strictAnti`,
  `PaperLib.InformationTheory.ordinalPattern_affine_pos`,
  `PaperLib.InformationTheory.ordinalPattern_const`.
- `PaperLib.InformationTheory.isProbDist_patternFreq`,
  `PaperLib.InformationTheory.patternFreq_map_embedding`,
  `PaperLib.InformationTheory.patternFreq_equiv`,
  `PaperLib.InformationTheory.patternFreq_product_left`,
  `PaperLib.InformationTheory.abs_patternFreq_union_sub_le`.
- `PaperLib.InformationTheory.continuous_normalizedPermEntropy`,
  `PaperLib.InformationTheory.normalizedPermEntropy_nonneg_of_isProbDist`,
  `PaperLib.InformationTheory.normalizedPermEntropy_le_one_of_isProbDist`,
  `PaperLib.InformationTheory.normalizedPermEntropy_patternFreq_nonneg`,
  `PaperLib.InformationTheory.normalizedPermEntropy_patternFreq_le_one`,
  `PaperLib.InformationTheory.normalizedPermEntropy_patternFreq_eq_zero_iff`,
  `PaperLib.InformationTheory.normalizedPermEntropy_patternFreq_eq_one_iff`,
  `PaperLib.InformationTheory.tendsto_abs_normalizedPermEntropy_sub_zero`.
- `PaperLib.InformationTheory.card_timeEmbeddingWindows`,
  `PaperLib.InformationTheory.nonempty_timeEmbeddingWindows_iff`,
  `PaperLib.InformationTheory.timeEmbeddingVec_of_mem_windows`,
  `PaperLib.InformationTheory.permutationEntropy_nonneg`,
  `PaperLib.InformationTheory.permutationEntropy_le_one`,
  `PaperLib.InformationTheory.permutationEntropy_affine_pos`,
  `PaperLib.InformationTheory.permutationEntropy_eq_zero_of_monotone`,
  `PaperLib.InformationTheory.permutationEntropy_eq_zero_of_strictAnti`,
  `PaperLib.InformationTheory.permutationEntropy_vec_zero_one_two`,
  `PaperLib.InformationTheory.permutationEntropy_vec_zero_one_zero`.

## References

- C. Bandt and B. Pompe, *Permutation Entropy: A Natural Complexity Measure for Time Series*,
  Physical Review Letters 88 (2002), 174102. `doi:10.1103/physrevlett.88.174102`
- Y. Cao, W. Tung, J. B. Gao, V. A. Protopopescu, and L. M. Hively, *Detecting dynamical changes
  in time series using the permutation entropy*, Physical Review E 70 (2004), 046217.
  `doi:10.1103/physreve.70.046217`
- J. M. Amigó, M. B. Kennel, and L. Kocarev, *The permutation entropy rate equals the metric
  entropy rate for ergodic information sources and ergodic dynamical systems*, Physica D: Nonlinear
  Phenomena 210 (2005), 77–95. `doi:10.1016/j.physd.2005.07.006`
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley-Interscience, 2006.
  `doi:10.1002/047174882x`
-/

public section

open scoped BigOperators Topology
open Filter Finset InformationTheory ProbabilityTheory Set

namespace PaperLib.InformationTheory

/-! ### 1. Stable ordinal patterns -/

section OrdinalPattern

/-- The stable ordinal pattern (Cao–Tung–Gao–Protopopescu–Hively sorting permutation) of an
$m$-tuple $v : \mathrm{Fin}\,m \to \alpha$ over a linearly ordered type $\alpha$, defined as the
unique permutation $\pi \in \mathfrak{S}_m$ such that $v \circ \pi$ is monotone and $\pi$ breaks
ties by increasing index (`IsStable v π`). -/
def ordinalPattern {m : ℕ} {α : Type*} [LinearOrder α] (v : Fin m → α) : Equiv.Perm (Fin m) :=
  Tuple.sort v

/-- Definitional unfolding of `PaperLib.InformationTheory.ordinalPattern` as `Tuple.sort`. -/
lemma ordinalPattern_def {m : ℕ} {α : Type*} [LinearOrder α] (v : Fin m → α) :
    ordinalPattern v = Tuple.sort v := by rfl

/-- Permuting a tuple $v$ by its `PaperLib.InformationTheory.ordinalPattern` produces a
nondecreasing tuple. -/
theorem monotone_comp_ordinalPattern {m : ℕ} {α : Type*} [LinearOrder α] (v : Fin m → α) :
    Monotone (v ∘ ordinalPattern v) :=
  Tuple.monotone_sort v

/-- `PaperLib.InformationTheory.ordinalPattern` is stable: equal values preserve their original
index order. -/
theorem isStable_ordinalPattern {m : ℕ} {α : Type*} [LinearOrder α] (v : Fin m → α) :
    IsStable v (ordinalPattern v) :=
  Tuple.isStable_sort v

/-- Uniqueness characterization of `PaperLib.InformationTheory.ordinalPattern`: $\sigma = \Pi(v)$
if and only if $v \circ \sigma$ is monotone and $\sigma$ is stable for $v$. -/
theorem eq_ordinalPattern_iff {m : ℕ} {α : Type*} [LinearOrder α] {v : Fin m → α}
    {σ : Equiv.Perm (Fin m)} :
    σ = ordinalPattern v ↔ Monotone (v ∘ σ) ∧ IsStable v σ :=
  Tuple.eq_sort_iff

/-- `PaperLib.InformationTheory.ordinalPattern` equals `Equiv.refl (Fin m)` if and only if $v$ is
monotone. -/
theorem ordinalPattern_eq_refl_iff_monotone {m : ℕ} {α : Type*} [LinearOrder α] {v : Fin m → α} :
    ordinalPattern v = Equiv.refl (Fin m) ↔ Monotone v :=
  Tuple.sort_eq_refl_iff_monotone

/-- `PaperLib.InformationTheory.ordinalPattern` equals the identity permutation $1$ if and only if
$v$ is monotone. -/
theorem ordinalPattern_eq_one_iff_monotone {m : ℕ} {α : Type*} [LinearOrder α] {v : Fin m → α} :
    ordinalPattern v = 1 ↔ Monotone v :=
  Tuple.sort_eq_refl_iff_monotone

/-- Two $m$-tuples over (possibly distinct) linear orders share the same
`PaperLib.InformationTheory.ordinalPattern` whenever they induce the same strict pairwise
comparisons. -/
theorem ordinalPattern_eq_of_lt_iff {m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {v : Fin m → α} {w : Fin m → β} (h : ∀ i j, v i < v j ↔ w i < w j) :
    ordinalPattern v = ordinalPattern w := by
  have hle : ∀ i j, v i ≤ v j ↔ w i ≤ w j := fun i j ↦ by
    rw [← not_lt, ← not_lt, h j i]
  have heq : ∀ i j, v i = v j ↔ w i = w j := fun i j ↦ by
    rw [le_antisymm_iff, le_antisymm_iff, hle i j, hle j i]
  refine eq_ordinalPattern_iff.mpr ⟨fun a b hab ↦ ?_, fun a b hab hw ↦ ?_⟩
  · exact (hle _ _).mp (monotone_comp_ordinalPattern v hab)
  · exact isStable_ordinalPattern v hab ((heq _ _).mpr hw)

/-- Post-composing a tuple with a strictly monotone map preserves its
`PaperLib.InformationTheory.ordinalPattern`. -/
theorem ordinalPattern_comp_of_strictMono {m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {φ : α → β} (hφ : StrictMono φ) (v : Fin m → α) :
    ordinalPattern (φ ∘ v) = ordinalPattern v :=
  ordinalPattern_eq_of_lt_iff fun _ _ ↦ hφ.lt_iff_lt

/-- Any strictly decreasing tuple $v : \mathrm{Fin}\,m \to \alpha$ has ordinal pattern equal to the
reversal permutation `Fin.revPerm`. -/
theorem ordinalPattern_eq_revPerm_of_strictAnti {m : ℕ} {α : Type*} [LinearOrder α]
    {v : Fin m → α} (hv : StrictAnti v) :
    ordinalPattern v = Fin.revPerm := by
  symm
  refine eq_ordinalPattern_iff.mpr ⟨fun a b hab ↦ ?_, fun a b _ hveq ↦ ?_⟩
  · exact hv.antitone (Fin.rev_anti hab)
  · exact le_of_eq (hv.injective hveq)

/-- Positive affine transformations $t \mapsto a t + b$ ($a > 0$) preserve
`PaperLib.InformationTheory.ordinalPattern` on real tuples. -/
theorem ordinalPattern_affine_pos {m : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) (v : Fin m → ℝ) :
    ordinalPattern (fun i ↦ a * v i + b) = ordinalPattern v := by
  have hφ : StrictMono (fun t : ℝ ↦ a * t + b) := fun _ _ hlt ↦ by
    linarith [mul_lt_mul_of_pos_left hlt ha]
  exact ordinalPattern_comp_of_strictMono hφ v

/-- Every constant tuple has trivial ordinal pattern $1$. -/
@[simp]
theorem ordinalPattern_const {m : ℕ} {α : Type*} [LinearOrder α] (c : α) :
    ordinalPattern (fun _ : Fin m ↦ c) = 1 :=
  ordinalPattern_eq_one_iff_monotone.mpr monotone_const

end OrdinalPattern

/-! ### 2. Empirical pattern frequencies and normalized permutation entropy -/

section PatternFreqAndNormalizedEntropy

/-- Empirical relative frequency $p_{S, \mathrm{pat}}(\pi) = |\{i \in S \mid \mathrm{pat}(i) =
\pi\}| / |S|$ of a permutation pattern $\pi \in \mathfrak{S}_m$ across a finite index set $S$
(taking value $0$ when $S = \emptyset$). -/
noncomputable def patternFreq {ι : Type*} {m : ℕ} (S : Finset ι)
    (pat : ι → Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin m)) : ℝ :=
  (#(@Finset.filter ι (fun i ↦ pat i = π) (Classical.decPred _) S) : ℝ) / (#S : ℝ)

/-- Definitional unfolding of `PaperLib.InformationTheory.patternFreq`. -/
lemma patternFreq_def {ι : Type*} {m : ℕ} (S : Finset ι)
    (pat : ι → Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin m)) :
    patternFreq S pat π =
      (#(@Finset.filter ι (fun i ↦ pat i = π) (Classical.decPred _) S) : ℝ) / (#S : ℝ) := by rfl

/-- Expression of `PaperLib.InformationTheory.patternFreq` using the canonical `DecidableEq` filter
on `Equiv.Perm (Fin m)`. -/
lemma patternFreq_eq_filter_div {ι : Type*} {m : ℕ} (S : Finset ι)
    (pat : ι → Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin m)) :
    patternFreq S pat π = (#(S.filter (fun i ↦ pat i = π)) : ℝ) / (#S : ℝ) := by
  rw [patternFreq_def]
  congr 3
  exact Finset.filter_congr_decidable _ _ _

/-- Congruence of `PaperLib.InformationTheory.patternFreq` when two pattern assignments agree on
$S$. -/
theorem patternFreq_congr {ι : Type*} {m : ℕ} {S₁ S₂ : Finset ι} (hS : S₁ = S₂)
    {pat₁ pat₂ : ι → Equiv.Perm (Fin m)} (hpat : ∀ x ∈ S₁, pat₁ x = pat₂ x) :
    patternFreq S₁ pat₁ = patternFreq S₂ pat₂ := by
  subst hS
  funext π
  rw [patternFreq_eq_filter_div, patternFreq_eq_filter_div]
  congr 3
  exact Finset.filter_congr fun x hx ↦ by rw [hpat x hx]

/-- On the empty index set, `PaperLib.InformationTheory.patternFreq` vanishes identically. -/
@[simp, grind =]
theorem patternFreq_empty {ι : Type*} {m : ℕ} (pat : ι → Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin m)) :
    patternFreq (∅ : Finset ι) pat π = 0 := by
  simp [patternFreq_def]

/-- Empirical pattern frequencies are nonnegative. -/
theorem patternFreq_nonneg {ι : Type*} {m : ℕ} (S : Finset ι)
    (pat : ι → Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin m)) :
    0 ≤ patternFreq S pat π :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Empirical pattern frequencies are bounded above by $1$. -/
theorem patternFreq_le_one {ι : Type*} {m : ℕ} (S : Finset ι)
    (pat : ι → Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin m)) :
    patternFreq S pat π ≤ 1 := by
  rw [patternFreq_eq_filter_div]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- Over a nonempty finite set $S$, empirical pattern frequencies sum to $1$ across
$\mathfrak{S}_m$. -/
theorem sum_patternFreq_eq_one {ι : Type*} {m : ℕ} {S : Finset ι} (hS : S.Nonempty)
    (pat : ι → Equiv.Perm (Fin m)) :
    ∑ π : Equiv.Perm (Fin m), patternFreq S pat π = 1 := by
  simp_rw [patternFreq_eq_filter_div, ← Finset.sum_div]
  have hcard_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hfib : ∑ π : Equiv.Perm (Fin m), (#(S.filter (fun i ↦ pat i = π)) : ℝ) = (#S : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast
      (Finset.card_eq_sum_card_fiberwise (f := pat) (s := S) (t := Finset.univ)
        (fun i _ ↦ Finset.mem_univ (pat i))).symm
  rw [hfib, div_self hcard_pos.ne']

/-- Over a nonempty finite set $S$, `PaperLib.InformationTheory.patternFreq` forms a finite
probability distribution on $\mathfrak{S}_m$. -/
theorem isProbDist_patternFreq {ι : Type*} {m : ℕ} {S : Finset ι} (hS : S.Nonempty)
    (pat : ι → Equiv.Perm (Fin m)) :
    ProbabilityTheory.IsProbDist (patternFreq S pat) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨patternFreq_nonneg S pat, sum_patternFreq_eq_one hS pat⟩

/-- Mapping the finite index set $S$ along an embedding $e : \iota_1 \hookrightarrow \iota_2$ pulls
`PaperLib.InformationTheory.patternFreq` back to $\mathrm{pat} \circ e$. -/
theorem patternFreq_map_embedding {ι₁ ι₂ : Type*} {m : ℕ} (e : ι₁ ↪ ι₂) (S : Finset ι₁)
    (pat : ι₂ → Equiv.Perm (Fin m)) :
    patternFreq (S.map e) pat = patternFreq S (pat ∘ e) := by
  funext π
  rw [patternFreq_def, patternFreq_def, Finset.card_map]
  congr 2
  have hmap : @Finset.filter ι₂ (fun j ↦ pat j = π) (Classical.decPred _) (S.map e) =
      (@Finset.filter ι₁ (fun i ↦ (pat ∘ e) i = π) (Classical.decPred _) S).map e := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Function.comp_apply]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hpat⟩
      exact ⟨x, ⟨hx, hpat⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hpat⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hpat⟩
  rw [hmap, Finset.card_map]

/-- Bijection invariance of `PaperLib.InformationTheory.patternFreq`: if $S_2 = e(S_1)$ and
$\mathrm{pat}_2(e(x)) = \mathrm{pat}_1(x)$ on $S_1$, then
`patternFreq S₂ pat₂ = patternFreq S₁ pat₁`. -/
theorem patternFreq_equiv {ι₁ ι₂ : Type*} {m : ℕ} (e : ι₁ ≃ ι₂) (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (pat₁ : ι₁ → Equiv.Perm (Fin m)) (pat₂ : ι₂ → Equiv.Perm (Fin m))
    (hS : S₂ = S₁.map e.toEmbedding) (hpat : ∀ x ∈ S₁, pat₂ (e x) = pat₁ x) :
    patternFreq S₂ pat₂ = patternFreq S₁ pat₁ := by
  rw [hS, patternFreq_map_embedding]
  exact patternFreq_congr rfl fun x hx ↦ hpat x hx

/-- Cartesian fiber-replication invariance of `PaperLib.InformationTheory.patternFreq`: replicating
$S$ across any nonempty finite fiber $T$ preserves all empirical pattern frequencies. -/
theorem patternFreq_product_left {ι₁ ι₂ : Type*} {m : ℕ} (S : Finset ι₁) {T : Finset ι₂}
    (hT : T.Nonempty) (pat : ι₁ → Equiv.Perm (Fin m)) :
    patternFreq (S ×ˢ T) (fun p ↦ pat p.1) = patternFreq S pat := by
  funext π
  rw [patternFreq_def, patternFreq_def, Finset.card_product]
  have hprod : @Finset.filter (ι₁ × ι₂) (fun p ↦ pat p.1 = π) (Classical.decPred _) (S ×ˢ T) =
      (@Finset.filter ι₁ (fun x ↦ pat x = π) (Classical.decPred _) S) ×ˢ T := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  have hT_ne : (#T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  rw [hprod, Finset.card_product, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hT_ne]

/-- **Boundary-perturbation bound for empirical pattern frequencies**: if $S_{\mathrm{main}}$ and
$S_{\mathrm{bdry}}$ are disjoint with $|S_{\mathrm{main}}| = p N_0$, $|S_0| = N_0 \ge 1$,
$|S_{\mathrm{bdry}}| \le p$ ($p \ge 1$), and pattern $\pi$ replicates $p$-fold from $S_0$ to
$S_{\mathrm{main}}$, then adding $S_{\mathrm{bdry}}$ perturbs the empirical frequency of $\pi$ by
at most $1 / (N_0 + 1)$. -/
theorem abs_patternFreq_union_sub_le {ι₁ ι₂ : Type*} [DecidableEq ι₁] {m p N₀ : ℕ}
    {S_main S_bdry : Finset ι₁} {S₀ : Finset ι₂}
    (hdisj : Disjoint S_main S_bdry) (hp : 1 ≤ p) (hN₀ : 1 ≤ N₀)
    (hmain_card : #S_main = p * N₀) (hS₀_card : #S₀ = N₀) (hbdry_card : #S_bdry ≤ p)
    (pat : ι₁ → Equiv.Perm (Fin m)) (pat₀ : ι₂ → Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin m))
    (hcnt : #(@Finset.filter ι₁ (fun x ↦ pat x = π) (Classical.decPred _) S_main) =
      p * #(@Finset.filter ι₂ (fun y ↦ pat₀ y = π) (Classical.decPred _) S₀)) :
    |patternFreq (S_main ∪ S_bdry) pat π - patternFreq S₀ pat₀ π| ≤ 1 / (N₀ + 1 : ℝ) := by
  have hcnt' : #(S_main.filter (fun x ↦ pat x = π)) =
      p * #(S₀.filter (fun y ↦ pat₀ y = π)) := by
    have h1 : @Finset.filter ι₁ (fun x ↦ pat x = π) (Classical.decPred _) S_main =
        S_main.filter (fun x ↦ pat x = π) := Finset.filter_congr_decidable _ _ _
    have h2 : @Finset.filter ι₂ (fun y ↦ pat₀ y = π) (Classical.decPred _) S₀ =
        S₀.filter (fun y ↦ pat₀ y = π) := Finset.filter_congr_decidable _ _ _
    rwa [h1, h2] at hcnt
  set k₀ : ℕ := #(S₀.filter (fun y ↦ pat₀ y = π))
  set b : ℕ := #S_bdry
  set c : ℕ := #(S_bdry.filter (fun x ↦ pat x = π))
  have hk₀_le : (k₀ : ℝ) ≤ N₀ := by
    exact_mod_cast (Finset.card_filter_le S₀ (fun y ↦ pat₀ y = π)).trans_eq hS₀_card
  have hc_le : (c : ℝ) ≤ b := by
    exact_mod_cast Finset.card_filter_le S_bdry (fun x ↦ pat x = π)
  have hb_le : (b : ℝ) ≤ p := by exact_mod_cast hbdry_card
  have hp_pos : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hN₀_pos : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hk₀_nonneg : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have hc_nonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hb_nonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hunion_card : #(S_main ∪ S_bdry) = p * N₀ + b := by
    rw [Finset.card_union_of_disjoint hdisj, hmain_card]
  have hunion_filter : #((S_main ∪ S_bdry).filter (fun x ↦ pat x = π)) = p * k₀ + c := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hcnt']
  rw [patternFreq_eq_filter_div, patternFreq_eq_filter_div, hunion_filter, hunion_card, hS₀_card]
  push_cast
  have hden1 : (0 : ℝ) < (p : ℝ) * N₀ + b := by nlinarith
  have hden2 : (0 : ℝ) < N₀ := by linarith
  have hden3 : (0 : ℝ) < (N₀ : ℝ) + 1 := by linarith
  have hdiff_eq : ((p : ℝ) * k₀ + c) / ((p : ℝ) * N₀ + b) - (k₀ : ℝ) / N₀ =
      ((c : ℝ) * N₀ - (b : ℝ) * k₀) / (((p : ℝ) * N₀ + b) * N₀) := by
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hden1 hden2),
    div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
  have habs : |(c : ℝ) * N₀ - (b : ℝ) * k₀| ≤ (b : ℝ) * N₀ :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  calc |(c : ℝ) * N₀ - (b : ℝ) * k₀| * ((N₀ : ℝ) + 1)
      ≤ ((b : ℝ) * N₀) * ((N₀ : ℝ) + 1) := mul_le_mul_of_nonneg_right habs hden3.le
    _ = ((b : ℝ) * N₀ + b) * N₀ := by ring
    _ ≤ ((p : ℝ) * N₀ + b) * N₀ :=
      mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right hb_le hden2.le]) hden2.le
    _ = 1 * (((p : ℝ) * N₀ + b) * N₀) := by ring

/-- Normalized permutation entropy $\bar{H}(p) = H(p) / \log(m!)$ of a weight vector
$p : \mathfrak{S}_m \to \mathbb{R}$, dividing natural-base `InformationTheory.finiteShannonEntropy`
by $\log(m!)$. -/
noncomputable def normalizedPermEntropy {m : ℕ} (p : Equiv.Perm (Fin m) → ℝ) : ℝ :=
  finiteShannonEntropy p / Real.log (m.factorial : ℝ)

/-- Definitional unfolding of `PaperLib.InformationTheory.normalizedPermEntropy`. -/
lemma normalizedPermEntropy_def {m : ℕ} (p : Equiv.Perm (Fin m) → ℝ) :
    normalizedPermEntropy p = finiteShannonEntropy p / Real.log (m.factorial : ℝ) := by rfl

/-- `PaperLib.InformationTheory.normalizedPermEntropy` of the zero vector vanishes. -/
@[simp, grind =]
theorem normalizedPermEntropy_zero {m : ℕ} :
    normalizedPermEntropy (0 : Equiv.Perm (Fin m) → ℝ) = 0 := by
  simp [normalizedPermEntropy_def]

private lemma card_perm_fin_eq_factorial (m : ℕ) :
    Fintype.card (Equiv.Perm (Fin m)) = m.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

private lemma log_factorial_nonneg (m : ℕ) : 0 ≤ Real.log (m.factorial : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos m))

private lemma log_factorial_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log (m.factorial : ℝ) := by
  refine Real.log_pos ?_
  have h2 : 2 ≤ m.factorial := hm.trans (Nat.self_le_factorial m)
  exact_mod_cast lt_of_lt_of_le one_lt_two h2

/-- `PaperLib.InformationTheory.normalizedPermEntropy` is continuous on
$\mathbb{R}^{\mathfrak{S}_m}$. -/
@[fun_prop]
theorem continuous_normalizedPermEntropy {m : ℕ} :
    Continuous (normalizedPermEntropy (m := m)) := by
  have heq : (normalizedPermEntropy (m := m)) =
      fun p ↦ (∑ π : Equiv.Perm (Fin m), Real.negMulLog (p π)) / Real.log (m.factorial : ℝ) := by
    funext p
    rw [normalizedPermEntropy_def, finiteShannonEntropy_eq_sum_negMulLog]
  rw [heq]
  have hsum : ∀ s : Finset (Equiv.Perm (Fin m)),
      Continuous (fun p : Equiv.Perm (Fin m) → ℝ ↦ ∑ π ∈ s, Real.negMulLog (p π)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      have ha : Continuous (fun p : Equiv.Perm (Fin m) → ℝ ↦ Real.negMulLog (p a)) :=
        Real.continuous_negMulLog.comp (continuous_apply a)
      simpa only [Finset.sum_cons] using ha.fun_add ih
  exact (hsum Finset.univ).div_const _

/-- For every probability distribution $p$ on $\mathfrak{S}_m$,
`PaperLib.InformationTheory.normalizedPermEntropy p` is nonnegative. -/
theorem normalizedPermEntropy_nonneg_of_isProbDist {m : ℕ} {p : Equiv.Perm (Fin m) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    0 ≤ normalizedPermEntropy p :=
  div_nonneg (finiteShannonEntropy_nonneg hp) (log_factorial_nonneg m)

/-- For $m \ge 2$ and every probability distribution $p$ on $\mathfrak{S}_m$,
`PaperLib.InformationTheory.normalizedPermEntropy p ≤ 1`. -/
theorem normalizedPermEntropy_le_one_of_isProbDist {m : ℕ} (hm : 2 ≤ m)
    {p : Equiv.Perm (Fin m) → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    normalizedPermEntropy p ≤ 1 := by
  rw [normalizedPermEntropy_def, div_le_one (log_factorial_pos hm)]
  simpa [card_perm_fin_eq_factorial] using finiteShannonEntropy_le_log_card hp

/-- Empirical normalized permutation entropy is nonnegative for every finite set $S$ and pattern
assignment `pat`. -/
theorem normalizedPermEntropy_patternFreq_nonneg {ι : Type*} {m : ℕ} (S : Finset ι)
    (pat : ι → Equiv.Perm (Fin m)) :
    0 ≤ normalizedPermEntropy (patternFreq S pat) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hzero : patternFreq (∅ : Finset ι) pat = 0 := funext (patternFreq_empty pat)
    simp [hzero]
  · exact normalizedPermEntropy_nonneg_of_isProbDist (isProbDist_patternFreq hS pat)

/-- For $m \ge 2$ and nonempty $S$, empirical normalized permutation entropy is at most $1$. -/
theorem normalizedPermEntropy_patternFreq_le_one {ι : Type*} {m : ℕ} (hm : 2 ≤ m)
    {S : Finset ι} (hS : S.Nonempty) (pat : ι → Equiv.Perm (Fin m)) :
    normalizedPermEntropy (patternFreq S pat) ≤ 1 :=
  normalizedPermEntropy_le_one_of_isProbDist hm (isProbDist_patternFreq hS pat)

/-- If a pattern assignment `pat` is constant on $S$, its normalized permutation entropy
vanishes. -/
theorem normalizedPermEntropy_patternFreq_eq_zero_of_const {ι : Type*} {m : ℕ}
    (S : Finset ι) (pat : ι → Equiv.Perm (Fin m)) (π₀ : Equiv.Perm (Fin m))
    (hconst : ∀ i ∈ S, pat i = π₀) :
    normalizedPermEntropy (patternFreq S pat) = 0 := by
  rw [normalizedPermEntropy_def, finiteShannonEntropy_eq_sum_negMulLog]
  have hsum : ∑ π : Equiv.Perm (Fin m), Real.negMulLog (patternFreq S pat π) = 0 := by
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · by_cases hπ : π = π₀
      · subst hπ
        have hfilt : S.filter (fun i ↦ pat i = π) = S :=
          Finset.filter_true_of_mem hconst
        have hcard : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
        rw [patternFreq_eq_filter_div, hfilt, div_self hcard, Real.negMulLog_one]
      · have hfilt : S.filter (fun i ↦ pat i = π) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi hpat
          exact hπ (hpat.symm.trans (hconst i hi))
        rw [patternFreq_eq_filter_div, hfilt, Finset.card_empty, Nat.cast_zero, zero_div,
          Real.negMulLog_zero]
  rw [hsum, zero_div]

private lemma negMulLog_eq_zero_iff_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.negMulLog x = 0 ↔ x = 0 ∨ x = 1 := by
  simp only [Real.negMulLog, neg_mul, neg_eq_zero, mul_eq_zero, Real.log_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | rfl | rfl | hneg
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · linarith
  · rcases h with rfl | rfl <;> simp

/-- **Zero-entropy characterization**: for $m \ge 2$ and nonempty $S$,
`normalizedPermEntropy (patternFreq S pat) = 0` if and only if `pat` is constant on $S$. -/
theorem normalizedPermEntropy_patternFreq_eq_zero_iff {ι : Type*} {m : ℕ} (hm : 2 ≤ m)
    {S : Finset ι} (hS : S.Nonempty) {pat : ι → Equiv.Perm (Fin m)} :
    normalizedPermEntropy (patternFreq S pat) = 0 ↔ ∃ π, ∀ i ∈ S, pat i = π := by
  refine ⟨fun h0 ↦ ?_, fun ⟨π₀, hconst⟩ ↦
    normalizedPermEntropy_patternFreq_eq_zero_of_const S pat π₀ hconst⟩
  rw [normalizedPermEntropy_def, div_eq_zero_iff] at h0
  have hsh : finiteShannonEntropy (patternFreq S pat) = 0 :=
    h0.resolve_right (log_factorial_pos hm).ne'
  rw [finiteShannonEntropy_eq_sum_negMulLog] at hsh
  have hall : ∀ π : Equiv.Perm (Fin m),
      Real.negMulLog (patternFreq S pat π) = 0 := fun π ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦
      Real.negMulLog_nonneg (patternFreq_nonneg S pat σ) (patternFreq_le_one S pat σ)).mp hsh π
      (Finset.mem_univ π)
  have hS_pos : 0 < #S := hS.card_pos
  obtain ⟨i₀, hi₀⟩ := hS
  refine ⟨pat i₀, fun i hi ↦ ?_⟩
  have hmem : i₀ ∈ S.filter (fun j ↦ pat j = pat i₀) :=
    Finset.mem_filter.mpr ⟨hi₀, rfl⟩
  have hpos : 0 < patternFreq S pat (pat i₀) := by
    rw [patternFreq_eq_filter_div]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hmem⟩))
      (Nat.cast_pos.mpr hS_pos)
  have hor := (negMulLog_eq_zero_iff_of_mem_Icc
    (patternFreq_nonneg S pat (pat i₀)) (patternFreq_le_one S pat (pat i₀))).mp (hall (pat i₀))
  have heq1 : patternFreq S pat (pat i₀) = 1 := hor.resolve_left hpos.ne'
  rw [patternFreq_eq_filter_div, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hS_pos.ne')] at heq1
  have hcard_eq : #(S.filter (fun j ↦ pat j = pat i₀)) = #S := by
    exact_mod_cast heq1
  have hfilt_eq : S.filter (fun j ↦ pat j = pat i₀) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) hcard_eq.ge
  have hi_filt : i ∈ S.filter (fun j ↦ pat j = pat i₀) := by
    rwa [hfilt_eq]
  exact (Finset.mem_filter.mp hi_filt).2

/-- **Maximum-entropy characterization**: for $m \ge 2$ and nonempty $S$,
`normalizedPermEntropy (patternFreq S pat) = 1` if and only if `patternFreq S pat` is the uniform
distribution $(m!)^{-1}$ on $\mathfrak{S}_m$. -/
theorem normalizedPermEntropy_patternFreq_eq_one_iff {ι : Type*} {m : ℕ} (hm : 2 ≤ m)
    {S : Finset ι} (hS : S.Nonempty) {pat : ι → Equiv.Perm (Fin m)} :
    normalizedPermEntropy (patternFreq S pat) = 1 ↔
      ∀ π : Equiv.Perm (Fin m), patternFreq S pat π = (m.factorial : ℝ)⁻¹ := by
  rw [normalizedPermEntropy_def, div_eq_one_iff_eq (log_factorial_pos hm).ne',
    ← card_perm_fin_eq_factorial m,
    finiteShannonEntropy_eq_log_card_iff (isProbDist_patternFreq hS pat)]

/-- **Uniform-continuity convergence of normalized permutation entropy**: if families $p_k, q_k$
eventually take values in $[0, 1]^{\mathfrak{S}_m}$ and $p_k(\pi) - q_k(\pi) \to 0$ for every
$\pi \in \mathfrak{S}_m$, then $|\bar{H}(p_k) - \bar{H}(q_k)| \to 0$. -/
theorem tendsto_abs_normalizedPermEntropy_sub_zero {α : Type*} {l : Filter α} {m : ℕ}
    {p q : α → Equiv.Perm (Fin m) → ℝ}
    (hp : ∀ᶠ k in l, ∀ π, p k π ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ᶠ k in l, ∀ π, q k π ∈ Set.Icc (0 : ℝ) 1)
    (hdiff : ∀ π, Filter.Tendsto (fun k ↦ p k π - q k π) l (nhds 0)) :
    Filter.Tendsto (fun k ↦ |normalizedPermEntropy (p k) - normalizedPermEntropy (q k)|)
      l (nhds 0) := by
  let K : Set (Equiv.Perm (Fin m) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have huc : UniformContinuousOn (normalizedPermEntropy (m := m)) K :=
    hK.uniformContinuousOn_of_continuous continuous_normalizedPermEntropy.continuousOn
  have hsub : Filter.Tendsto (fun k ↦ p k - q k) l (nhds 0) :=
    tendsto_pi_nhds.mpr hdiff
  have hdist : Filter.Tendsto (fun k ↦ dist (p k) (q k)) l (nhds 0) := by
    simpa only [dist_eq_norm, Function.comp_def, Pi.sub_apply] using
      (continuous_norm.tendsto' (0 : Equiv.Perm (Fin m) → ℝ) 0 norm_zero).comp hsub
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have hlt_δ : ∀ᶠ k in l, dist (p k) (q k) < δ :=
    (Metric.tendsto_nhds.mp hdist δ hδ).mono fun k hk ↦ by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hk
  filter_upwards [hp, hq, hlt_δ] with k hpk hqk hdk
  have hmem_p : p k ∈ K := fun π _ ↦ hpk π
  have hmem_q : q k ∈ K := fun π _ ↦ hqk π
  have hval := hδ_uc (p k) hmem_p (q k) hmem_q hdk
  simpa [Real.dist_eq, abs_abs] using hval

end PatternFreqAndNormalizedEntropy

/-! ### 3. Bandt–Pompe univariate permutation entropy -/

section UnivariatePermutationEntropy

/-- Admissible starting indices $\{i \in \mathrm{Fin}\,n \mid i + (m - 1) L < n\}$ for delay-$L$,
dimension-$m$ time-delay embedding of a length-$n$ series. -/
def timeEmbeddingWindows (n m L : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.val + (m - 1) * L < n)

/-- Definitional unfolding of `PaperLib.InformationTheory.timeEmbeddingWindows`. -/
lemma timeEmbeddingWindows_def (n m L : ℕ) :
    timeEmbeddingWindows n m L =
      Finset.univ.filter (fun i : Fin n ↦ i.val + (m - 1) * L < n) := by rfl

@[simp, grind =]
lemma mem_timeEmbeddingWindows_iff {n m L : ℕ} {i : Fin n} :
    i ∈ timeEmbeddingWindows n m L ↔ i.val + (m - 1) * L < n := by
  simp [timeEmbeddingWindows_def]

/-- For $m \ge 1$, the number of admissible delay-$L$, dimension-$m$ windows in a length-$n$
series equals $n - (m - 1) L$. -/
theorem card_timeEmbeddingWindows {n m L : ℕ} (hm : 1 ≤ m) :
    #(timeEmbeddingWindows n m L) = n - (m - 1) * L := by
  cases m with
  | zero => exact absurd hm (Nat.not_succ_le_zero 0)
  | succ k =>
    simp only [Nat.add_sub_cancel]
    let f : Fin (n - k * L) ↪ Fin n :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : timeEmbeddingWindows n (k + 1) L = Finset.univ.map f := by
      ext i
      simp only [mem_timeEmbeddingWindows_iff, Nat.add_sub_cancel, Finset.mem_map, Finset.mem_univ,
        true_and]
      refine ⟨fun hi ↦ ⟨⟨i.val, by omega⟩, rfl⟩, ?_⟩
      rintro ⟨j, rfl⟩
      change j.val + k * L < n
      omega
    rw [hmap, Finset.card_map, Finset.card_fin]

/-- For $m \ge 1$, `PaperLib.InformationTheory.timeEmbeddingWindows n m L` is nonempty if and only
if $(m - 1) L < n$. -/
theorem nonempty_timeEmbeddingWindows_iff {n m L : ℕ} (hm : 1 ≤ m) :
    (timeEmbeddingWindows n m L).Nonempty ↔ (m - 1) * L < n := by
  rw [← Finset.card_pos, card_timeEmbeddingWindows hm, Nat.sub_pos_iff_lt]

/-- Delay-$L$, dimension-$m$ time-delay embedding vector $(x_{i + j L})_{j = 0}^{m - 1}$ of
$x : \mathrm{Fin}\,n \to \mathbb{R}$ at index $i$, extended by $0$ when $i + j L \ge n$. -/
def timeEmbeddingVec {n : ℕ} (x : Fin n → ℝ) (m L : ℕ) (i : Fin n) (j : Fin m) : ℝ :=
  if h : i.val + j.val * L < n then x ⟨i.val + j.val * L, h⟩ else 0

/-- Definitional unfolding of `PaperLib.InformationTheory.timeEmbeddingVec`. -/
lemma timeEmbeddingVec_def {n : ℕ} (x : Fin n → ℝ) (m L : ℕ) (i : Fin n) (j : Fin m) :
    timeEmbeddingVec x m L i j =
      if h : i.val + j.val * L < n then x ⟨i.val + j.val * L, h⟩ else 0 := by rfl

/-- Evaluation of `PaperLib.InformationTheory.timeEmbeddingVec` whenever $i + j L < n$. -/
theorem timeEmbeddingVec_eq_of_lt {n m L : ℕ} (x : Fin n → ℝ) (i : Fin n) (j : Fin m)
    (h : i.val + j.val * L < n) :
    timeEmbeddingVec x m L i j = x ⟨i.val + j.val * L, h⟩ := by
  simp [timeEmbeddingVec_def, h]

/-- Every index $i \in \mathrm{timeEmbeddingWindows}\,n\,m\,L$ and $j : \mathrm{Fin}\,m$ satisfies
$i + j L < n$. -/
theorem add_mul_lt_of_mem_timeEmbeddingWindows {n m L : ℕ} {i : Fin n}
    (hi : i ∈ timeEmbeddingWindows n m L) (j : Fin m) :
    i.val + j.val * L < n := by
  have hi' : i.val + (m - 1) * L < n := mem_timeEmbeddingWindows_iff.mp hi
  have hj : j.val * L ≤ (m - 1) * L := Nat.mul_le_mul_right L (Nat.le_sub_one_of_lt j.isLt)
  omega

/-- For any admissible window index $i \in \mathrm{timeEmbeddingWindows}\,n\,m\,L$ and
$j : \mathrm{Fin}\,m$, `timeEmbeddingVec x m L i j` equals $x_{i + j L}$. -/
theorem timeEmbeddingVec_of_mem_windows {n m L : ℕ} (x : Fin n → ℝ)
    {i : Fin n} (hi : i ∈ timeEmbeddingWindows n m L) (j : Fin m) :
    timeEmbeddingVec x m L i j =
      x ⟨i.val + j.val * L, add_mul_lt_of_mem_timeEmbeddingWindows hi j⟩ :=
  timeEmbeddingVec_eq_of_lt x i j (add_mul_lt_of_mem_timeEmbeddingWindows hi j)

/-- Bandt–Pompe univariate permutation entropy $\mathrm{PE}(x, m, L)$ of a finite real sequence
$x : \mathrm{Fin}\,n \to \mathbb{R}$ at embedding dimension $m$ and delay $L$. -/
noncomputable def permutationEntropy {n : ℕ} (x : Fin n → ℝ) (m L : ℕ) : ℝ :=
  normalizedPermEntropy (patternFreq (timeEmbeddingWindows n m L)
    (fun i ↦ ordinalPattern (timeEmbeddingVec x m L i)))

/-- Definitional unfolding of `PaperLib.InformationTheory.permutationEntropy`. -/
lemma permutationEntropy_def {n : ℕ} (x : Fin n → ℝ) (m L : ℕ) :
    permutationEntropy x m L =
      normalizedPermEntropy (patternFreq (timeEmbeddingWindows n m L)
        (fun i ↦ ordinalPattern (timeEmbeddingVec x m L i))) := by rfl

/-- Univariate permutation entropy is nonnegative for all $x$, $m$, and $L$. -/
theorem permutationEntropy_nonneg {n : ℕ} (x : Fin n → ℝ) (m L : ℕ) :
    0 ≤ permutationEntropy x m L :=
  normalizedPermEntropy_patternFreq_nonneg _ _

/-- For $m \ge 2$ and $(m - 1) L < n$, univariate permutation entropy is at most $1$. -/
theorem permutationEntropy_le_one {n m L : ℕ} (x : Fin n → ℝ) (hm : 2 ≤ m)
    (hwin : (m - 1) * L < n) :
    permutationEntropy x m L ≤ 1 :=
  normalizedPermEntropy_patternFreq_le_one hm
    ((nonempty_timeEmbeddingWindows_iff (by omega)).mpr hwin) _

/-- Positive affine transformations $t \mapsto a t + b$ ($a > 0$) leave univariate permutation
entropy invariant. -/
theorem permutationEntropy_affine_pos {n : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    (x : Fin n → ℝ) (m L : ℕ) :
    permutationEntropy (fun t ↦ a * x t + b) m L = permutationEntropy x m L := by
  rw [permutationEntropy_def, permutationEntropy_def]
  congr 1
  refine patternFreq_congr rfl fun i hi ↦ ?_
  have hvec : timeEmbeddingVec (fun t ↦ a * x t + b) m L i =
      fun j ↦ a * timeEmbeddingVec x m L i j + b := by
    funext j
    rw [timeEmbeddingVec_of_mem_windows _ hi j, timeEmbeddingVec_of_mem_windows _ hi j]
  rw [hvec, ordinalPattern_affine_pos ha b]

/-- For $m \ge 2$ and $(m - 1) L < n$, any nondecreasing sequence $x$ has zero permutation
entropy. -/
theorem permutationEntropy_eq_zero_of_monotone {n m L : ℕ} {x : Fin n → ℝ}
    (hm : 2 ≤ m) (hwin : (m - 1) * L < n) (hx : Monotone x) :
    permutationEntropy x m L = 0 := by
  have hS : (timeEmbeddingWindows n m L).Nonempty :=
    (nonempty_timeEmbeddingWindows_iff (by omega)).mpr hwin
  rw [permutationEntropy_def]
  refine (normalizedPermEntropy_patternFreq_eq_zero_iff hm hS).mpr ⟨1, fun i hi ↦ ?_⟩
  refine ordinalPattern_eq_one_iff_monotone.mpr fun j₁ j₂ hj ↦ ?_
  rw [timeEmbeddingVec_of_mem_windows x hi j₁, timeEmbeddingVec_of_mem_windows x hi j₂]
  exact hx (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right L hj) i.val))

/-- For $m \ge 2$, $L \ge 1$, and $(m - 1) L < n$, any strictly decreasing sequence $x$ has zero
permutation entropy. -/
theorem permutationEntropy_eq_zero_of_strictAnti {n m L : ℕ} {x : Fin n → ℝ}
    (hm : 2 ≤ m) (hL : 1 ≤ L) (hwin : (m - 1) * L < n) (hx : StrictAnti x) :
    permutationEntropy x m L = 0 := by
  have hS : (timeEmbeddingWindows n m L).Nonempty :=
    (nonempty_timeEmbeddingWindows_iff (by omega)).mpr hwin
  rw [permutationEntropy_def]
  refine (normalizedPermEntropy_patternFreq_eq_zero_iff hm hS).mpr ⟨Fin.revPerm, fun i hi ↦ ?_⟩
  refine ordinalPattern_eq_revPerm_of_strictAnti fun j₁ j₂ hj ↦ ?_
  rw [timeEmbeddingVec_of_mem_windows x hi j₁, timeEmbeddingVec_of_mem_windows x hi j₂]
  have hmul : j₁.val * L < j₂.val * L := Nat.mul_lt_mul_of_pos_right hj hL
  exact hx (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hmul i.val))

/-- Benchmark on $\mathbb{R}^3$: the strictly increasing sequence `![0, 1, 2]` has zero permutation
entropy at $m = 2$, $L = 1$. -/
theorem permutationEntropy_vec_zero_one_two :
    permutationEntropy ![0, 1, 2] 2 1 = 0 := by
  refine permutationEntropy_eq_zero_of_monotone (by omega) (by omega) fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Benchmark on $\mathbb{R}^3$: the alternating sequence `![0, 1, 0]` attains maximum permutation
entropy $1$ at $m = 2$, $L = 1$. -/
theorem permutationEntropy_vec_zero_one_zero :
    permutationEntropy ![0, 1, 0] 2 1 = 1 := by
  let x : Fin 3 → ℝ := ![0, 1, 0]
  have hwin_eq : timeEmbeddingWindows 3 2 1 = ({0, 1} : Finset (Fin 3)) := by
    ext i
    fin_cases i <;> simp
  have hS : (timeEmbeddingWindows 3 2 1).Nonempty := by
    rw [hwin_eq]
    exact ⟨0, by simp⟩
  have hpat0 : ordinalPattern (timeEmbeddingVec x 2 1 0) = 1 := by
    refine ordinalPattern_eq_one_iff_monotone.mpr fun j₁ j₂ hj ↦ ?_
    fin_cases j₁ <;> fin_cases j₂ <;> simp [x, timeEmbeddingVec_def] at hj ⊢
  have hpat1 : ordinalPattern (timeEmbeddingVec x 2 1 1) = Fin.revPerm := by
    refine ordinalPattern_eq_revPerm_of_strictAnti fun j₁ j₂ hj ↦ ?_
    fin_cases j₁ <;> fin_cases j₂ <;> simp [x, timeEmbeddingVec_def] at hj ⊢
  have hrev_ne : (Fin.revPerm : Equiv.Perm (Fin 2)) ≠ 1 := by
    intro h
    have h0 : (Fin.revPerm : Equiv.Perm (Fin 2)) 0 = (1 : Equiv.Perm (Fin 2)) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
    revert h0
    decide
  rw [permutationEntropy_def, normalizedPermEntropy_patternFreq_eq_one_iff (by omega) hS]
  intro π
  have hπ_cases : π = 1 ∨ π = Fin.revPerm := by
    have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := card_perm_fin_eq_factorial 2
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Fin.revPerm} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_univ, hcard, Finset.card_pair hrev_ne.symm]
    simpa [huniv] using Finset.mem_univ π
  let pat : Fin 3 → Equiv.Perm (Fin 2) := fun i ↦ ordinalPattern (timeEmbeddingVec x 2 1 i)
  change patternFreq (timeEmbeddingWindows 3 2 1) pat π = ((2 : ℕ).factorial : ℝ)⁻¹
  have hcard_win : #(timeEmbeddingWindows 3 2 1) = 2 := by
    rw [card_timeEmbeddingWindows (by omega)]
  rcases hπ_cases with rfl | rfl
  · have hfilt : (timeEmbeddingWindows 3 2 1).filter (fun i ↦ pat i = 1) = {0} := by
      ext i
      rw [Finset.mem_filter, hwin_eq]
      fin_cases i <;> simp [pat, hpat0, hpat1, hrev_ne]
    rw [patternFreq_eq_filter_div, hfilt, hcard_win]
    norm_num [Nat.factorial]
  · have hfilt : (timeEmbeddingWindows 3 2 1).filter (fun i ↦ pat i = Fin.revPerm) = {1} := by
      ext i
      rw [Finset.mem_filter, hwin_eq]
      fin_cases i <;> simp [pat, hpat0, hpat1, hrev_ne.symm]
    rw [patternFreq_eq_filter_div, hfilt, hcard_win]
    norm_num [Nat.factorial]

end UnivariatePermutationEntropy

end PaperLib.InformationTheory
