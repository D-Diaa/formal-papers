module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The Symmetrized Polydisc

Complex-analytic and algebraic foundations of the open and closed symmetrized $n$-discs
$\mathbb{G}_n, \Gamma_n \subseteq \mathbb{C}^n$ and their distinguished boundary $b\Gamma_n$:
elementary symmetric polynomial coordinates, root characterizations via monic characteristic
polynomials, the derivative scaling map and Gauss--Lucas reduction, Cohn's boundary
characterization, polynomial convexity of $\Gamma_n$, rational pencil bounds on $\Gamma_n$, and
scaled boundary embeddings into $b\Gamma_3$.

## Main declarations

* `PaperLib.SymmetrizedPolydisc.symmMap`: elementary symmetric map
  $\pi_n : \mathbb{C}^n \to \mathbb{C}^n$.
* `PaperLib.SymmetrizedPolydisc.closedSymmPolydisc`,
  `PaperLib.SymmetrizedPolydisc.openSymmPolydisc`,
  `PaperLib.SymmetrizedPolydisc.distinguishedBoundary`: $\Gamma_n$, $\mathbb{G}_n$, and $b\Gamma_n$.
* `PaperLib.SymmetrizedPolydisc.charPoly`, `PaperLib.SymmetrizedPolydisc.charPoly_symmMap`: monic
  characteristic polynomial associated with symmetric coordinates and Vieta's product formula.
* `PaperLib.SymmetrizedPolydisc.mem_closedSymmPolydisc_iff_roots`,
  `PaperLib.SymmetrizedPolydisc.mem_openSymmPolydisc_iff_roots`,
  `PaperLib.SymmetrizedPolydisc.mem_distinguishedBoundary_iff_roots`: root-locus characterizations.
* `PaperLib.SymmetrizedPolydisc.gammaWeight`, `PaperLib.SymmetrizedPolydisc.derivScaleMap`,
  `PaperLib.SymmetrizedPolydisc.derivative_charPoly_eq`,
  `PaperLib.SymmetrizedPolydisc.derivScaleMap_mem_closedSymmPolydisc`: derivative scaling map
  $\gamma$ and Gauss--Lucas reduction $\gamma(\Gamma_{n+1}) \subseteq \Gamma_n$.
* `PaperLib.SymmetrizedPolydisc.mem_distinguishedBoundary_iff_derivScaleMap`: Cohn's
  characterization of the distinguished boundary $b\Gamma_{n+1}$.
* `PaperLib.SymmetrizedPolydisc.homogSymmPoly`,
  `PaperLib.SymmetrizedPolydisc.polynomial_convexity_closedSymmPolydisc`,
  `PaperLib.SymmetrizedPolydisc.exists_mvPolynomial_norm_lt_on_closedSymmPolydisc`: Newton--Girard
  complete homogeneous symmetric polynomials and polynomial convexity of $\Gamma_n$.
* `PaperLib.SymmetrizedPolydisc.binomSum`, `PaperLib.SymmetrizedPolydisc.binomSum_eq_choose`,
  `PaperLib.SymmetrizedPolydisc.norm_choose_mul_last_sub_rev_le`,
  `PaperLib.SymmetrizedPolydisc.norm_choose_mul_pow_last_sub_rev_le`: binomial sum identity and
  rational pencil bounds on $\Gamma_{n+1}$.
* `PaperLib.SymmetrizedPolydisc.mem_closedSymmPolydisc_two_iff`,
  `PaperLib.SymmetrizedPolydisc.scaledSymm3_mem_distinguishedBoundary`: explicit Agler--Young
  inequality for $\Gamma_2$ and scaled symmetric embedding of $\mathbb{T}^3$ into $b\Gamma_3$.
-/

public section

namespace PaperLib.SymmetrizedPolydisc

open Filter Metric Polynomial Set Topology

section DomainsAndVieta

/-- The elementary symmetric map $\pi_n : \mathbb{C}^n \to \mathbb{C}^n$, whose $k$-th coordinate
($k \in \{0, \dots, n - 1\}$) is the $(k + 1)$-th elementary symmetric polynomial
$\sum_{|S| = k + 1} \prod_{j \in S} z_j$. -/
noncomputable def symmMap (n : ℕ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.1 + 1), ∏ j ∈ s, z j

/-- Definitional formula for `PaperLib.SymmetrizedPolydisc.symmMap`. -/
theorem symmMap_def (n : ℕ) (z : Fin n → ℂ) :
    symmMap n z =
      fun k ↦ ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.1 + 1), ∏ j ∈ s, z j := by
  rfl

@[simp, grind =] theorem symmMap_apply (n : ℕ) (z : Fin n → ℂ) (k : Fin n) :
    symmMap n z k =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.1 + 1), ∏ j ∈ s, z j := by
  rfl

@[simp] theorem symmMap_zero (n : ℕ) : symmMap n 0 = 0 := by
  ext k; simp only [symmMap_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hpos : 0 < s.card := by rw [(Finset.mem_powersetCard.mp hs).2]; exact Nat.succ_pos k.1
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  exact Finset.prod_eq_zero hj rfl

/-- The last coordinate of `symmMap (n + 1) z` is the full product $\prod_j z_j$. -/
theorem symmMap_last (n : ℕ) (z : Fin (n + 1) → ℂ) :
    symmMap (n + 1) z (Fin.last n) = ∏ j : Fin (n + 1), z j := by
  have hps : (Finset.univ : Finset (Fin (n + 1))).powersetCard (n + 1) = {Finset.univ} := by
    convert Finset.powersetCard_self (Finset.univ : Finset (Fin (n + 1))); simp
  rw [symmMap_apply, Fin.val_last, hps, Finset.sum_singleton]

/-- The initial coordinate of `symmMap (n + 1) z` is the sum $\sum_j z_j$. -/
theorem symmMap_zero_coord (n : ℕ) (z : Fin (n + 1) → ℂ) :
    symmMap (n + 1) z 0 = ∑ j : Fin (n + 1), z j := by
  simp [symmMap_apply, Finset.powersetCard_one]

/-- Homogeneous scaling of coordinates under `symmMap`. -/
theorem symmMap_smul (n : ℕ) (α : ℂ) (z : Fin n → ℂ) (k : Fin n) :
    symmMap n (fun i ↦ α * z i) k = α ^ (k.1 + 1) * symmMap n z k := by
  rw [symmMap_apply, symmMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

/-- Complex conjugation commutes coordinatewise with `symmMap`. -/
theorem symmMap_conj (n : ℕ) (z : Fin n → ℂ) (k : Fin n) :
    symmMap n (fun i ↦ star (z i)) k = star (symmMap n z k) := by
  simp only [symmMap_apply, RCLike.star_def, map_sum, map_prod]

/-- Permutation invariance of `symmMap`. -/
theorem symmMap_comp_equiv (n : ℕ) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ) :
    symmMap n (z ∘ σ) = symmMap n z := by
  ext k; simp only [symmMap_apply, Function.comp_apply]
  refine Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hs.2⟩
  · intro s₁ _ s₂ _ h; rwa [Finset.map_inj] at h
  · intro t ht; rw [Finset.mem_powersetCard] at ht
    refine ⟨t.map σ.symm.toEmbedding, ?_, by ext x; simp⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact ht.2⟩
  · intro s _; rw [Finset.prod_map]; rfl

/-- Continuity of the elementary symmetric map `symmMap n`. -/
theorem continuous_symmMap (n : ℕ) : Continuous (symmMap n) := by
  rw [continuous_pi_iff]; intro k; simp only [symmMap_apply]; fun_prop

/-- The closed symmetrized $n$-disc $\Gamma_n = \pi_n(\overline{\mathbb{D}}^n)$. -/
noncomputable def closedSymmPolydisc (n : ℕ) : Set (Fin n → ℂ) :=
  symmMap n '' {z : Fin n → ℂ | ∀ i, ‖z i‖ ≤ 1}

/-- Definitional formula for `PaperLib.SymmetrizedPolydisc.closedSymmPolydisc`. -/
theorem closedSymmPolydisc_def (n : ℕ) :
    closedSymmPolydisc n = symmMap n '' {z : Fin n → ℂ | ∀ i, ‖z i‖ ≤ 1} := by rfl

theorem mem_closedSymmPolydisc_iff (n : ℕ) (s : Fin n → ℂ) :
    s ∈ closedSymmPolydisc n ↔ ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ symmMap n z = s := by rfl

/-- The open symmetrized $n$-disc $\mathbb{G}_n = \pi_n(\mathbb{D}^n)$. -/
noncomputable def openSymmPolydisc (n : ℕ) : Set (Fin n → ℂ) :=
  symmMap n '' {z : Fin n → ℂ | ∀ i, ‖z i‖ < 1}

/-- Definitional formula for `PaperLib.SymmetrizedPolydisc.openSymmPolydisc`. -/
theorem openSymmPolydisc_def (n : ℕ) :
    openSymmPolydisc n = symmMap n '' {z : Fin n → ℂ | ∀ i, ‖z i‖ < 1} := by rfl

theorem mem_openSymmPolydisc_iff (n : ℕ) (s : Fin n → ℂ) :
    s ∈ openSymmPolydisc n ↔ ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ < 1) ∧ symmMap n z = s := by rfl

/-- The distinguished boundary $b\Gamma_n = \pi_n(\mathbb{T}^n)$ of the symmetrized $n$-disc. -/
noncomputable def distinguishedBoundary (n : ℕ) : Set (Fin n → ℂ) :=
  symmMap n '' {z : Fin n → ℂ | ∀ i, ‖z i‖ = 1}

/-- Definitional formula for `PaperLib.SymmetrizedPolydisc.distinguishedBoundary`. -/
theorem distinguishedBoundary_def (n : ℕ) :
    distinguishedBoundary n = symmMap n '' {z : Fin n → ℂ | ∀ i, ‖z i‖ = 1} := by rfl

theorem mem_distinguishedBoundary_iff (n : ℕ) (s : Fin n → ℂ) :
    s ∈ distinguishedBoundary n ↔ ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) ∧ symmMap n z = s := by rfl

/-- The monic degree-$n$ characteristic polynomial
$P_s(X) = X^n + \sum_{k=0}^{n-1} (-1)^{k+1} s_k X^{n - 1 - k}$ associated with
$s \in \mathbb{C}^n$. -/
noncomputable def charPoly (n : ℕ) (s : Fin n → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ n +
    ∑ k : Fin n, Polynomial.C ((-1 : ℂ) ^ (k.1 + 1) * s k) * Polynomial.X ^ (n - 1 - k.1)

/-- Definitional formula for `PaperLib.SymmetrizedPolydisc.charPoly`. -/
theorem charPoly_def (n : ℕ) (s : Fin n → ℂ) :
    charPoly n s =
      Polynomial.X ^ n +
        ∑ k : Fin n,
          Polynomial.C ((-1 : ℂ) ^ (k.1 + 1) * s k) * Polynomial.X ^ (n - 1 - k.1) := by rfl

@[simp] theorem charPoly_zero (s : Fin 0 → ℂ) : charPoly 0 s = 1 := by simp [charPoly_def]

private lemma coeff_charPoly_lt {n : ℕ} (s : Fin n → ℂ) {j : ℕ} (hj : j < n) :
    (charPoly n s).coeff j = (-1 : ℂ) ^ (n - j) * s ⟨n - 1 - j, by omega⟩ := by
  rw [charPoly_def, coeff_add, coeff_X_pow, ite_eq_right hj.ne, zero_add, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨n - 1 - j, by omega⟩]
  · rw [ite_eq_left (by simp; omega)]; congr 2; simp; omega
  · intro k _ hk; refine ite_eq_right fun heq ↦ hk (Fin.ext ?_)
    have hk_lt := k.2; simp only at heq ⊢; omega
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma coeff_charPoly_self (n : ℕ) (s : Fin n → ℂ) : (charPoly n s).coeff n = 1 := by
  rw [charPoly_def, coeff_add, coeff_X_pow_self, finsetSum_coeff]
  suffices ∑ k : Fin n,
      (Polynomial.C ((-1 : ℂ) ^ (k.1 + 1) * s k) * Polynomial.X ^ (n - 1 - k.1)).coeff n = 0 by
    rw [this, add_zero]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma coeff_charPoly_gt {n : ℕ} (s : Fin n → ℂ) {j : ℕ} (hj : n < j) :
    (charPoly n s).coeff j = 0 := by
  rw [charPoly_def, coeff_add, coeff_X_pow, ite_eq_right hj.ne', zero_add, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Coefficient of $X^{n - 1 - k}$ in `charPoly n s`. -/
theorem coeff_charPoly_sub (n : ℕ) (s : Fin n → ℂ) (k : Fin n) :
    (charPoly n s).coeff (n - 1 - k.1) = (-1 : ℂ) ^ (k.1 + 1) * s k := by
  rw [coeff_charPoly_lt s (by omega)]
  have hk : n - 1 - (n - 1 - k.1) = k.1 := by omega
  have hk' : n - (n - 1 - k.1) = k.1 + 1 := by omega
  rw [hk']; congr 1; exact congrArg s (Fin.ext hk)

@[simp] theorem natDegree_charPoly (n : ℕ) (s : Fin n → ℂ) : (charPoly n s).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ coeff_charPoly_gt s hj)
    (by rw [coeff_charPoly_self]; exact one_ne_zero)

/-- `charPoly n s` is monic for every $s \in \mathbb{C}^n$. -/
theorem monic_charPoly (n : ℕ) (s : Fin n → ℂ) : (charPoly n s).Monic := by
  rw [Monic, leadingCoeff, natDegree_charPoly, coeff_charPoly_self]

@[simp] theorem degree_charPoly (n : ℕ) (s : Fin n → ℂ) : (charPoly n s).degree = n := by
  rw [degree_eq_natDegree (monic_charPoly n s).ne_zero, natDegree_charPoly]

/-- `charPoly n` is injective: distinct symmetric-coordinate tuples define distinct polynomials. -/
theorem charPoly_injective (n : ℕ) : Function.Injective (charPoly n) := by
  intro s₁ s₂ h; ext k
  have hc : (charPoly n s₁).coeff (n - 1 - k.1) = (charPoly n s₂).coeff (n - 1 - k.1) :=
    congrArg (fun p ↦ p.coeff (n - 1 - k.1)) h
  rw [coeff_charPoly_sub, coeff_charPoly_sub] at hc
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc

private lemma eq_of_monic_of_natDegree_eq {p q : Polynomial ℂ} {m : ℕ}
    (hp : p.Monic) (hq : q.Monic) (hdp : p.natDegree = m) (hdq : q.natDegree = m)
    (hc : ∀ j < m, p.coeff j = q.coeff j) : p = q := by
  ext j
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · exact hc j hlt
  · have hp1 : p.coeff j = 1 := by rw [← hdp, coeff_natDegree, hp.leadingCoeff]
    have hq1 : q.coeff j = 1 := by rw [← hdq, coeff_natDegree, hq.leadingCoeff]
    rw [hp1, hq1]
  · rw [coeff_eq_zero_of_natDegree_lt (hdp ▸ hgt), coeff_eq_zero_of_natDegree_lt (hdq ▸ hgt)]

/-- **Vieta's identity**: the characteristic polynomial of `symmMap n z` factors as
$\prod_{i=0}^{n-1} (X - z_i)$. -/
theorem charPoly_symmMap (n : ℕ) (z : Fin n → ℂ) :
    charPoly n (symmMap n z) = ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i)) := by
  have hm_rhs : (∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (z i)
  have hd_rhs : (∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (z i)]; simp
  refine eq_of_monic_of_natDegree_eq (monic_charPoly n _) hm_rhs (natDegree_charPoly n _) hd_rhs
    fun j hj ↦ ?_
  rw [coeff_charPoly_lt _ hj]
  have hsub : (∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), (Polynomial.X + Polynomial.C (-z i)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [map_neg, sub_eq_add_neg]
  rw [hsub, Finset.prod_X_add_C_coeff Finset.univ (fun i ↦ -z i) (by simp; omega)]
  simp only [Finset.card_univ, Fintype.card_fin, symmMap_apply, Finset.mul_sum]
  have hnj : n - 1 - j + 1 = n - j := by omega
  rw [hnj]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [Finset.prod_neg, (Finset.mem_powersetCard.mp ht).2]

/-- Surjectivity of `symmMap n` onto $\mathbb{C}^n$ by algebraic closedness of $\mathbb{C}$. -/
theorem symmMap_surjective (n : ℕ) : Function.Surjective (symmMap n) := by
  intro s; set p := charPoly n s
  have hsp : p.Splits := IsAlgClosed.splits p
  have hm : p.Monic := monic_charPoly n s
  have hcard : p.roots.card = n := by rw [← hsp.natDegree_eq_card_roots, natDegree_charPoly]
  set L : List ℂ := p.roots.toList
  have hL : L.length = n := by rw [Multiset.length_toList, hcard]
  let z : Fin n → ℂ := fun i ↦ L[i.1]'(by omega)
  refine ⟨z, charPoly_injective n ?_⟩
  rw [charPoly_symmMap, Fin.prod_univ_def]
  have hmap : List.map (fun i : Fin n ↦ Polynomial.X - Polynomial.C (z i)) (List.finRange n) =
      L.map (fun a ↦ Polynomial.X - Polynomial.C a) :=
    List.ext_getElem (by simp [hL]) fun i hi₁ hi₂ ↦ by simp [z]
  rw [hmap, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  exact (hsp.eq_prod_roots_of_monic hm).symm

private lemma eval_charPoly_symmMap (n : ℕ) (z : Fin n → ℂ) (w : ℂ) :
    (charPoly n (symmMap n z)).eval w = ∏ i : Fin n, (w - z i) := by
  rw [charPoly_symmMap, eval_prod]; simp

private lemma eval_charPoly_symmMap_eq_zero_iff (n : ℕ) (z : Fin n → ℂ) (w : ℂ) :
    (charPoly n (symmMap n z)).eval w = 0 ↔ ∃ i : Fin n, w = z i := by
  rw [eval_charPoly_symmMap, Finset.prod_eq_zero_iff]; simp [sub_eq_zero]

private lemma exists_symmMap_eq_iff_roots (n : ℕ) (P : ℂ → Prop) (s : Fin n → ℂ) :
    (∃ z : Fin n → ℂ, (∀ i, P (z i)) ∧ symmMap n z = s) ↔
      ∀ w : ℂ, (charPoly n s).eval w = 0 → P w := by
  constructor
  · rintro ⟨z, hz, rfl⟩ w hw
    obtain ⟨i, rfl⟩ := (eval_charPoly_symmMap_eq_zero_iff n z w).mp hw; exact hz i
  · intro hroots; obtain ⟨z, rfl⟩ := symmMap_surjective n s
    exact ⟨z, fun i ↦ hroots (z i) ((eval_charPoly_symmMap_eq_zero_iff n z (z i)).mpr ⟨i, rfl⟩),
      rfl⟩

/-- Root characterization of the closed symmetrized polydisc $\Gamma_n$:
$s \in \Gamma_n$ if and only if every root $w$ of `charPoly n s` satisfies $\|w\| \le 1$. -/
theorem mem_closedSymmPolydisc_iff_roots (n : ℕ) (s : Fin n → ℂ) :
    s ∈ closedSymmPolydisc n ↔ ∀ w : ℂ, (charPoly n s).eval w = 0 → ‖w‖ ≤ 1 :=
  exists_symmMap_eq_iff_roots n (fun w ↦ ‖w‖ ≤ 1) s

/-- Root characterization of the open symmetrized polydisc $\mathbb{G}_n$:
$s \in \mathbb{G}_n$ if and only if every root $w$ of `charPoly n s` satisfies $\|w\| < 1$. -/
theorem mem_openSymmPolydisc_iff_roots (n : ℕ) (s : Fin n → ℂ) :
    s ∈ openSymmPolydisc n ↔ ∀ w : ℂ, (charPoly n s).eval w = 0 → ‖w‖ < 1 :=
  exists_symmMap_eq_iff_roots n (fun w ↦ ‖w‖ < 1) s

/-- Root characterization of the distinguished boundary $b\Gamma_n$:
$s \in b\Gamma_n$ if and only if every root $w$ of `charPoly n s` satisfies $\|w\| = 1$. -/
theorem mem_distinguishedBoundary_iff_roots (n : ℕ) (s : Fin n → ℂ) :
    s ∈ distinguishedBoundary n ↔ ∀ w : ℂ, (charPoly n s).eval w = 0 → ‖w‖ = 1 :=
  exists_symmMap_eq_iff_roots n (fun w ↦ ‖w‖ = 1) s

/-- The distinguished boundary $b\Gamma_n$ is contained in $\Gamma_n$. -/
theorem distinguishedBoundary_subset_closedSymmPolydisc (n : ℕ) :
    distinguishedBoundary n ⊆ closedSymmPolydisc n := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, fun i ↦ (hz i).le, rfl⟩

/-- The open symmetrized polydisc $\mathbb{G}_n$ is contained in $\Gamma_n$. -/
theorem openSymmPolydisc_subset_closedSymmPolydisc (n : ℕ) :
    openSymmPolydisc n ⊆ closedSymmPolydisc n := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, fun i ↦ (hz i).le, rfl⟩

/-- The closed symmetrized polydisc $\Gamma_n$ is compact. -/
theorem isCompact_closedSymmPolydisc (n : ℕ) : IsCompact (closedSymmPolydisc n) := by
  have heq : {z : Fin n → ℂ | ∀ i, ‖z i‖ ≤ 1} =
      Set.pi Set.univ fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) 1 := by ext z; simp
  rw [closedSymmPolydisc_def, heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1).image (continuous_symmMap n)

/-- The closed symmetrized polydisc $\Gamma_n$ is closed. -/
theorem isClosed_closedSymmPolydisc (n : ℕ) : IsClosed (closedSymmPolydisc n) :=
  (isCompact_closedSymmPolydisc n).isClosed

/-- The distinguished boundary $b\Gamma_n$ is compact. -/
theorem isCompact_distinguishedBoundary (n : ℕ) : IsCompact (distinguishedBoundary n) := by
  have heq : {z : Fin n → ℂ | ∀ i, ‖z i‖ = 1} =
      Set.pi Set.univ fun _ : Fin n ↦ Metric.sphere (0 : ℂ) 1 := by ext z; simp
  rw [distinguishedBoundary_def, heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1).image (continuous_symmMap n)

/-- The distinguished boundary $b\Gamma_n$ is closed. -/
theorem isClosed_distinguishedBoundary (n : ℕ) : IsClosed (distinguishedBoundary n) :=
  (isCompact_distinguishedBoundary n).isClosed

/-- The origin belongs to $\mathbb{G}_n$. -/
theorem zero_mem_openSymmPolydisc (n : ℕ) : (0 : Fin n → ℂ) ∈ openSymmPolydisc n :=
  ⟨0, by simp, symmMap_zero n⟩

/-- The origin belongs to $\Gamma_n$. -/
theorem zero_mem_closedSymmPolydisc (n : ℕ) : (0 : Fin n → ℂ) ∈ closedSymmPolydisc n :=
  openSymmPolydisc_subset_closedSymmPolydisc n (zero_mem_openSymmPolydisc n)

/-- The open symmetrized polydisc $\mathbb{G}_n$ is nonempty. -/
theorem openSymmPolydisc_nonempty (n : ℕ) : (openSymmPolydisc n).Nonempty :=
  ⟨0, zero_mem_openSymmPolydisc n⟩

/-- The closed symmetrized polydisc $\Gamma_n$ is nonempty. -/
theorem closedSymmPolydisc_nonempty (n : ℕ) : (closedSymmPolydisc n).Nonempty :=
  ⟨0, zero_mem_closedSymmPolydisc n⟩

/-- The distinguished boundary $b\Gamma_n$ is nonempty. -/
theorem distinguishedBoundary_nonempty (n : ℕ) : (distinguishedBoundary n).Nonempty :=
  ⟨symmMap n fun _ ↦ 1, fun _ ↦ 1, by simp, rfl⟩

private lemma prod_real_le_prod {ι : Type*} (t : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ f i) (hle : ∀ i ∈ t, f i ≤ g i) : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a u)
    have hale := hle a (Finset.mem_insert_self a u)
    have hule := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
    have hu0 := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hale hule hu0 (ha0.trans hale)

private lemma prod_real_le_one {ι : Type*} (t : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) : ∏ i ∈ t, f i ≤ 1 :=
  (prod_real_le_prod t h0 h1).trans_eq (by simp)

/-- Coordinatewise binomial norm bound on $\Gamma_n$: $\|s_k\| \le \binom{n}{k + 1}$. -/
theorem norm_coord_le_choose {n : ℕ} {s : Fin n → ℂ} (hs : s ∈ closedSymmPolydisc n)
    (k : Fin n) : ‖s k‖ ≤ (n.choose (k.1 + 1) : ℝ) := by
  obtain ⟨z, hz, rfl⟩ := hs
  calc
    ‖symmMap n z k‖ ≤
        ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.1 + 1), ‖∏ j ∈ t, z j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _t ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.1 + 1), (1 : ℝ) :=
      Finset.sum_le_sum fun t _ ↦ by
        rw [norm_prod]; exact prod_real_le_one t (fun j _ ↦ norm_nonneg _) fun j _ ↦ hz j
    _ = (n.choose (k.1 + 1) : ℝ) := by simp [Finset.card_powersetCard]

/-- Strict coordinatewise binomial norm bound on $\mathbb{G}_n$: $\|s_k\| < \binom{n}{k + 1}$. -/
theorem norm_coord_lt_choose {n : ℕ} {s : Fin n → ℂ} (hs : s ∈ openSymmPolydisc n)
    (k : Fin n) : ‖s k‖ < (n.choose (k.1 + 1) : ℝ) := by
  obtain ⟨z, hz, rfl⟩ := hs
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard (k.1 + 1)).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]; omega
  calc
    ‖symmMap n z k‖ ≤
        ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.1 + 1), ‖∏ j ∈ t, z j‖ :=
      norm_sum_le _ _
    _ < ∑ _t ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.1 + 1), (1 : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun t ht ↦ ?_
      rw [norm_prod]
      have hpos : 0 < t.card := by rw [(Finset.mem_powersetCard.mp ht).2]; exact Nat.succ_pos k.1
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
      rw [← Finset.mul_prod_erase t (fun j ↦ ‖z j‖) hj₀]
      have hrest := prod_real_le_one (t.erase j₀) (fun j _ ↦ norm_nonneg _) fun j _ ↦ (hz j).le
      exact (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)).trans_lt (by simpa using hz j₀)
    _ = (n.choose (k.1 + 1) : ℝ) := by simp [Finset.card_powersetCard]

/-- Weighted homogeneous scaling preserves $\Gamma_n$ whenever $\|\alpha\| \le 1$. -/
theorem scale_mem_closedSymmPolydisc {n : ℕ} {s : Fin n → ℂ} (hs : s ∈ closedSymmPolydisc n)
    {α : ℂ} (hα : ‖α‖ ≤ 1) : (fun k ↦ α ^ (k.1 + 1) * s k) ∈ closedSymmPolydisc n := by
  obtain ⟨z, hz, rfl⟩ := hs
  refine ⟨fun i ↦ α * z i, fun i ↦ ?_, funext fun k ↦ symmMap_smul n α z k⟩
  rw [norm_mul]; nlinarith [norm_nonneg α, norm_nonneg (z i), hz i]

/-- Weighted unimodular scaling preserves $b\Gamma_n$ whenever $\|\alpha\| = 1$. -/
theorem scale_mem_distinguishedBoundary {n : ℕ} {s : Fin n → ℂ} (hs : s ∈ distinguishedBoundary n)
    {α : ℂ} (hα : ‖α‖ = 1) : (fun k ↦ α ^ (k.1 + 1) * s k) ∈ distinguishedBoundary n := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨fun i ↦ α * z i, fun i ↦ by rw [norm_mul, hα, hz i, mul_one],
    funext fun k ↦ symmMap_smul n α z k⟩

/-- Coordinatewise conjugation preserves $\Gamma_n$. -/
theorem conj_mem_closedSymmPolydisc {n : ℕ} {s : Fin n → ℂ} (hs : s ∈ closedSymmPolydisc n) :
    (fun k ↦ star (s k)) ∈ closedSymmPolydisc n := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨fun i ↦ star (z i), fun i ↦ by simpa using hz i, funext fun k ↦ symmMap_conj n z k⟩

/-- Coordinatewise conjugation preserves $b\Gamma_n$. -/
theorem conj_mem_distinguishedBoundary {n : ℕ} {s : Fin n → ℂ}
    (hs : s ∈ distinguishedBoundary n) : (fun k ↦ star (s k)) ∈ distinguishedBoundary n := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨fun i ↦ star (z i), fun i ↦ by simpa using hz i, funext fun k ↦ symmMap_conj n z k⟩

/-- On $b\Gamma_{n+1}$, the last coordinate has unit modulus. -/
theorem norm_last_eq_one_of_mem_distinguishedBoundary {n : ℕ} {s : Fin (n + 1) → ℂ}
    (hs : s ∈ distinguishedBoundary (n + 1)) : ‖s (Fin.last n)‖ = 1 := by
  obtain ⟨z, hz, rfl⟩ := hs; rw [symmMap_last, norm_prod]
  exact Finset.prod_eq_one fun j _ ↦ hz j

private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

/-- Symmetry identity on the distinguished boundary $b\Gamma_{n+1}$:
$s_k = \overline{s_{n - 1 - k}} \, s_n$ for all $k \in \mathrm{Fin}\, n$. -/
theorem coord_eq_star_rev_mul_last_of_mem_distinguishedBoundary {n : ℕ} {s : Fin (n + 1) → ℂ}
    (hs : s ∈ distinguishedBoundary (n + 1)) (k : Fin n) :
    s k.castSucc = star (s k.rev.castSucc) * s (Fin.last n) := by
  obtain ⟨z, hz, rfl⟩ := hs
  rw [symmMap_last, symmMap_apply, symmMap_apply, Fin.val_castSucc, Fin.val_castSucc, Fin.val_rev,
    RCLike.star_def, map_sum, Finset.sum_mul]
  have hrev : n - (k.1 + 1) + 1 = n - k.1 := by omega
  rw [hrev]
  refine (Finset.sum_bij (fun t _ ↦ tᶜ) ?_ ?_ ?_ ?_).symm
  · intro t ht; rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, ht.2]; omega⟩
  · intro t₁ _ t₂ _ h; exact compl_injective h
  · intro u hu; rw [Finset.mem_powersetCard] at hu
    refine ⟨uᶜ, ?_, compl_compl u⟩
    rw [Finset.mem_powersetCard, Finset.card_compl, Fintype.card_fin, hu.2]
    exact ⟨Finset.subset_univ _, by omega⟩
  · intro t _
    rw [map_prod, ← Finset.prod_mul_prod_compl t z, ← mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∏ j ∈ t, (starRingEnd ℂ) (z j) * z j = 1 :=
      Finset.prod_eq_one fun j _ ↦ star_mul_self_of_norm_eq_one (hz j)
    rw [h1, one_mul]

end DomainsAndVieta

section GaussLucasReduction

/-- The derivative scaling weight $\gamma_{n, i} = (n - i) / n$ (with truncated subtraction on
$\mathbb{N}$). -/
noncomputable def gammaWeight (n : ℕ) (i : ℕ) : ℝ := ((n - i : ℕ) : ℝ) / (n : ℝ)

/-- Definitional formula for `PaperLib.SymmetrizedPolydisc.gammaWeight`. -/
theorem gammaWeight_def (n i : ℕ) : gammaWeight n i = ((n - i : ℕ) : ℝ) / (n : ℝ) := by rfl

@[simp] theorem gammaWeight_self (n : ℕ) : gammaWeight n n = 0 := by simp [gammaWeight_def]

/-- `gammaWeight n i` is always nonnegative. -/
theorem gammaWeight_nonneg (n i : ℕ) : 0 ≤ gammaWeight n i := by rw [gammaWeight_def]; positivity

/-- Complementary weights $\gamma_{n, i} + \gamma_{n, n - i} = 1$ for $0 < n$ and $i \le n$. -/
theorem gammaWeight_add_sub {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    gammaWeight n i + gammaWeight n (n - i) = 1 := by
  rw [gammaWeight_def, gammaWeight_def, Nat.sub_sub_self hi, ← add_div]
  have hsum : ((n - i : ℕ) : ℝ) + (i : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- The derivative scaling map $\gamma_n : \mathbb{C}^{n+1} \to \mathbb{C}^n$ sending
$s \mapsto \left(\frac{n - k}{n + 1} s_k\right)_{k=0}^{n-1}$. -/
noncomputable def derivScaleMap (n : ℕ) (s : Fin (n + 1) → ℂ) : Fin n → ℂ :=
  fun k ↦ (gammaWeight (n + 1) (k.1 + 1) : ℂ) * s k.castSucc

/-- Definitional formula for `PaperLib.SymmetrizedPolydisc.derivScaleMap`. -/
theorem derivScaleMap_def (n : ℕ) (s : Fin (n + 1) → ℂ) :
    derivScaleMap n s = fun k ↦ (gammaWeight (n + 1) (k.1 + 1) : ℂ) * s k.castSucc := by rfl

@[simp, grind =] theorem derivScaleMap_apply (n : ℕ) (s : Fin (n + 1) → ℂ) (k : Fin n) :
    derivScaleMap n s k = (gammaWeight (n + 1) (k.1 + 1) : ℂ) * s k.castSucc := by rfl

/-- The derivative of `charPoly (n + 1) s` equals $(n + 1)$ times
`charPoly n (derivScaleMap n s)`. -/
theorem derivative_charPoly_eq (n : ℕ) (s : Fin (n + 1) → ℂ) :
    (charPoly (n + 1) s).derivative = (n + 1 : ℂ) • charPoly n (derivScaleMap n s) := by
  rw [charPoly_def, charPoly_def, derivative_add, derivative_X_pow, derivative_sum,
    Fin.sum_univ_castSucc]
  have hlast_zero :
      (Polynomial.C ((-1 : ℂ) ^ ((Fin.last n).1 + 1) * s (Fin.last n)) *
        Polynomial.X ^ (n + 1 - 1 - (Fin.last n).1)).derivative = 0 := by simp
  rw [hlast_zero, add_zero, smul_add, Finset.smul_sum]
  congr 1
  · rw [Polynomial.smul_eq_C_mul, map_add, map_natCast, map_one]; push_cast; rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : n + 1 - 1 - (k.castSucc : Fin (n + 1)).1 = (n - 1 - k.1) + 1 := by
      rw [Fin.val_castSucc]; omega
    rw [hk, derivative_C_mul_X_pow]
    simp only [derivScaleMap_apply, gammaWeight_def, Polynomial.smul_eq_C_mul, ← mul_assoc, ← C_mul]
    congr 2
    have hsub : n + 1 - (k.1 + 1) = n - 1 - k.1 + 1 := by omega
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [hsub, Fin.val_castSucc]; push_cast; field_simp [hne]

private lemma derivScaleMap_roots_mem_convex {n : ℕ} {s : Fin (n + 1) → ℂ} {U : Set ℂ}
    (hU : Convex ℝ U) (hs : ∀ z : ℂ, (charPoly (n + 1) s).eval z = 0 → z ∈ U)
    {w : ℂ} (hw : (charPoly n (derivScaleMap n s)).eval w = 0) : w ∈ U := by
  set P := charPoly (n + 1) s
  have hdeg : 0 < P.degree := by rw [degree_charPoly]; exact_mod_cast Nat.succ_pos n
  have hP'_ne : P.derivative ≠ 0 := by
    rw [derivative_charPoly_eq]
    exact smul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) (monic_charPoly n _).ne_zero
  have hw_mem : w ∈ P.derivative.rootSet ℂ := by
    rw [mem_rootSet]; refine ⟨hP'_ne, ?_⟩
    rw [coe_aeval_eq_eval, derivative_charPoly_eq, eval_smul, hw, smul_zero]
  have hsub : P.rootSet ℂ ⊆ U := fun z hz ↦ by
    rw [mem_rootSet, coe_aeval_eq_eval] at hz; exact hs z hz.2
  exact convexHull_min hsub hU (rootSet_derivative_subset_convexHull_rootSet hdeg hw_mem)

/-- **Gauss--Lucas reduction** for $\Gamma_{n+1}$: if $s \in \Gamma_{n+1}$, then
`derivScaleMap n s ∈ closedSymmPolydisc n`. -/
theorem derivScaleMap_mem_closedSymmPolydisc {n : ℕ} {s : Fin (n + 1) → ℂ}
    (hs : s ∈ closedSymmPolydisc (n + 1)) : derivScaleMap n s ∈ closedSymmPolydisc n := by
  rw [mem_closedSymmPolydisc_iff_roots] at hs ⊢; intro w hw
  exact mem_closedBall_zero_iff.mp (derivScaleMap_roots_mem_convex (convex_closedBall (0 : ℂ) 1)
    (fun z hz ↦ mem_closedBall_zero_iff.mpr (hs z hz)) hw)

/-- **Gauss--Lucas reduction** for $\mathbb{G}_{n+1}$: if $s \in \mathbb{G}_{n+1}$, then
`derivScaleMap n s ∈ openSymmPolydisc n`. -/
theorem derivScaleMap_mem_openSymmPolydisc {n : ℕ} {s : Fin (n + 1) → ℂ}
    (hs : s ∈ openSymmPolydisc (n + 1)) : derivScaleMap n s ∈ openSymmPolydisc n := by
  rw [mem_openSymmPolydisc_iff_roots] at hs ⊢; intro w hw
  exact mem_ball_zero_iff.mp (derivScaleMap_roots_mem_convex (convex_ball (0 : ℂ) 1)
    (fun z hz ↦ mem_ball_zero_iff.mpr (hs z hz)) hw)

end GaussLucasReduction

section CohnsTheorem

private lemma eval_finset_sum_complex {ι : Type*} (u : Finset ι) (g : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ u, g i).eval z = ∑ i ∈ u, (g i).eval z := map_sum (evalRingHom z) g u

private lemma prod_one_sub_star_mul_eq (n : ℕ) (w : Fin n → ℂ) (z : ℂ) :
    ∏ i : Fin n, (1 - star (w i) * z) =
      1 + ∑ j : Fin n, (-1 : ℂ) ^ (j.1 + 1) * star (symmMap n w j) * z ^ (j.1 + 1) := by
  have h1 : ∏ i : Fin n, (1 - star (w i) * z) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), (1 + (-star (w i) * z)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [h1, Finset.prod_one_add, Finset.sum_powerset]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hcard, ← Fin.sum_univ_eq_sum_range (fun m ↦
    ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ i ∈ t, -star (w i) * z) (n + 1),
    Fin.sum_univ_succ]
  simp only [Fin.val_zero, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
    Fin.val_succ]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symmMap_apply, star_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htc : t.card = j.1 + 1 := (Finset.mem_powersetCard.mp ht).2
  have hprod : ∏ i ∈ t, (-star (w i) * z) =
      (∏ i ∈ t, (-1 : ℂ)) * (∏ i ∈ t, star (w i)) * (∏ i ∈ t, z) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hprod, Finset.prod_const, Finset.prod_const, htc, RCLike.star_def, map_prod]

private lemma cohn_eval_identity {n : ℕ} {s : Fin (n + 1) → ℂ} {w : Fin n → ℂ}
    (hw : symmMap n w = derivScaleMap n s) (hlast : ‖s (Fin.last n)‖ = 1)
    (hsym : ∀ k : Fin n, s k.castSucc = star (s k.rev.castSucc) * s (Fin.last n)) (z : ℂ) :
    ((-1 : ℂ) ^ (n + 1) * star (s (Fin.last n))) * (charPoly (n + 1) s).eval z =
      ((-1 : ℂ) ^ (n + 1) * star (s (Fin.last n))) * z * (∏ i : Fin n, (z - w i)) +
        ∏ i : Fin n, (1 - star (w i) * z) := by
  set c : ℂ := (-1 : ℂ) ^ (n + 1) * star (s (Fin.last n))
  have hsn : star (s (Fin.last n)) * s (Fin.last n) = 1 := star_mul_self_of_norm_eq_one hlast
  have hcsn : c * s (Fin.last n) = (-1 : ℂ) ^ (n + 1) := by simp only [c, mul_assoc, hsn, mul_one]
  rw [← eval_charPoly_symmMap, hw, prod_one_sub_star_mul_eq, hw]
  rw [charPoly_def, eval_add, eval_pow, eval_X, eval_finset_sum_complex, Fin.sum_univ_castSucc]
  rw [charPoly_def, eval_add, eval_pow, eval_X, eval_finset_sum_complex]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Fin.val_last, Nat.add_sub_cancel,
    Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
  have hconst : c * ((-1 : ℂ) ^ (n + 1) * s (Fin.last n)) = 1 := by
    calc
      c * ((-1 : ℂ) ^ (n + 1) * s (Fin.last n)) = (-1 : ℂ) ^ (n + 1) * (c * s (Fin.last n)) := by
        ring
      _ = ((-1 : ℂ) * (-1)) ^ (n + 1) := by rw [hcsn, ← mul_pow]
      _ = 1 := by norm_num
  have hrev_sum :
      (∑ j : Fin n, (-1 : ℂ) ^ (j.1 + 1) * star (derivScaleMap n s j) * z ^ (j.1 + 1)) =
        ∑ k : Fin n, (-1 : ℂ) ^ (n - k.1) * star (derivScaleMap n s k.rev) * z ^ (n - k.1) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    have hj : j.1 + 1 = n - j.rev.1 := by rw [Fin.val_rev]; omega
    rw [Fin.revPerm_apply, Fin.rev_rev, hj]
  rw [hrev_sum, mul_add, mul_add, hconst, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hlead : c * z * z ^ n = c * z ^ (n + 1) := by rw [mul_assoc, ← pow_succ']
  rw [hlead]
  suffices hsum_eq :
      (∑ k : Fin n, c * ((-1 : ℂ) ^ (k.1 + 1) * s k.castSucc * z ^ (n - k.1))) =
        (∑ k : Fin n, c * z * ((-1 : ℂ) ^ (k.1 + 1) * derivScaleMap n s k * z ^ (n - 1 - k.1))) +
          ∑ k : Fin n, (-1 : ℂ) ^ (n - k.1) * star (derivScaleMap n s k.rev) * z ^ (n - k.1) by
    linear_combination hsum_eq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow1 : z * z ^ (n - 1 - k.1) = z ^ (n - k.1) := by rw [← pow_succ']; congr 1; omega
  have hsign : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (k.1 + 1) = (-1 : ℂ) ^ (n - k.1) := by
    have hsplit : n + 1 = (n - k.1) + (k.1 + 1) := by omega
    have hsq : (-1 : ℂ) ^ (k.1 + 1) * (-1 : ℂ) ^ (k.1 + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [hsplit, pow_add, mul_assoc, hsq, mul_one]
  have hcs_k : c * ((-1 : ℂ) ^ (k.1 + 1) * s k.castSucc) =
      (-1 : ℂ) ^ (n - k.1) * star (s k.rev.castSucc) := by
    rw [hsym k]
    calc
      c * ((-1 : ℂ) ^ (k.1 + 1) * (star (s k.rev.castSucc) * s (Fin.last n))) =
          ((c * s (Fin.last n)) * (-1 : ℂ) ^ (k.1 + 1)) * star (s k.rev.castSucc) := by ring
      _ = (-1 : ℂ) ^ (n - k.1) * star (s k.rev.castSucc) := by rw [hcsn, hsign]
  have hgsum :
      ((gammaWeight (n + 1) (k.1 + 1) : ℝ) : ℂ) +
        ((gammaWeight (n + 1) (k.rev.1 + 1) : ℝ) : ℂ) = 1 := by
    have hkrev : k.rev.1 + 1 = (n + 1) - (k.1 + 1) := by rw [Fin.val_rev]; omega
    rw [hkrev, ← Complex.ofReal_add, gammaWeight_add_sub (Nat.succ_pos n) (by omega),
      Complex.ofReal_one]
  simp only [derivScaleMap_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [show c * z * ((-1 : ℂ) ^ (k.1 + 1) *
        (((gammaWeight (n + 1) (k.1 + 1) : ℝ) : ℂ) * s k.castSucc) * z ^ (n - 1 - k.1)) =
      ((gammaWeight (n + 1) (k.1 + 1) : ℝ) : ℂ) *
        (c * ((-1 : ℂ) ^ (k.1 + 1) * s k.castSucc)) * (z * z ^ (n - 1 - k.1)) by ring,
    hpow1, hcs_k]
  calc
    c * ((-1 : ℂ) ^ (k.1 + 1) * s k.castSucc * z ^ (n - k.1)) =
        1 * ((-1 : ℂ) ^ (n - k.1) * (starRingEnd ℂ) (s k.rev.castSucc)) * z ^ (n - k.1) := by
      rw [← mul_assoc, hcs_k, one_mul, RCLike.star_def]
    _ = (((gammaWeight (n + 1) (k.1 + 1) : ℝ) : ℂ) +
          ((gammaWeight (n + 1) (k.rev.1 + 1) : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ (n - k.1) * (starRingEnd ℂ) (s k.rev.castSucc)) * z ^ (n - k.1) := by
      rw [hgsum]
    _ = _ := by simp only [RCLike.star_def]; ring

private lemma norm_one_sub_star_mul_le {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : ‖w‖ ≤ 1) :
    ‖1 - star w * z‖ ≤ ‖z - w‖ := by
  have hsq : ‖z - w‖ ^ 2 - ‖1 - star w * z‖ ^ 2 = (‖z‖ ^ 2 - 1) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, RCLike.star_def,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im]; ring
  have hnn : 0 ≤ (‖z‖ ^ 2 - 1) * (1 - ‖w‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
  exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2

/-- **Cohn's Theorem** characterizing the distinguished boundary $b\Gamma_{n+1}$:
$s \in b\Gamma_{n+1}$ if and only if $\gamma_n(s) \in \Gamma_n$, $\|s_n\| = 1$, and
$s_k = \overline{s_{n - 1 - k}} \, s_n$ for all $k \in \mathrm{Fin}\, n$. -/
theorem mem_distinguishedBoundary_iff_derivScaleMap (n : ℕ) (s : Fin (n + 1) → ℂ) :
    s ∈ distinguishedBoundary (n + 1) ↔
      derivScaleMap n s ∈ closedSymmPolydisc n ∧
        ‖s (Fin.last n)‖ = 1 ∧
        ∀ k : Fin n, s k.castSucc = star (s k.rev.castSucc) * s (Fin.last n) := by
  refine ⟨fun hs ↦ ⟨derivScaleMap_mem_closedSymmPolydisc
    (distinguishedBoundary_subset_closedSymmPolydisc (n + 1) hs),
    norm_last_eq_one_of_mem_distinguishedBoundary hs,
    coord_eq_star_rev_mul_last_of_mem_distinguishedBoundary hs⟩, ?_⟩
  rintro ⟨⟨w, hw_le, hw_eq⟩, hlast, hsym⟩
  have hs_closed : s ∈ closedSymmPolydisc (n + 1) := by
    rw [mem_closedSymmPolydisc_iff_roots]; intro z hz; by_contra! hgt
    have hid := cohn_eval_identity hw_eq hlast hsym z
    rw [hz, mul_zero] at hid
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hid.symm)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_star, hlast, one_mul,
      norm_prod] at hnorm
    have hprod_pos : 0 < ∏ i : Fin n, ‖z - w i‖ :=
      Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (by linarith [hw_le i]) (norm_sub_norm_le z (w i))
    have hprod_le : (∏ i : Fin n, ‖1 - star (w i) * z‖) ≤ ∏ i : Fin n, ‖z - w i‖ :=
      prod_real_le_prod Finset.univ (fun i _ ↦ norm_nonneg _)
        fun i _ ↦ norm_one_sub_star_mul_le hgt.le (hw_le i)
    linarith [mul_lt_mul_of_pos_right hgt hprod_pos]
  obtain ⟨z, hz_le, rfl⟩ := hs_closed
  refine ⟨z, fun j ↦ ?_, rfl⟩
  by_contra hne
  have hj_lt : ‖z j‖ < 1 := lt_of_le_of_ne (hz_le j) hne
  rw [symmMap_last, norm_prod,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ ‖z i‖) (Finset.mem_univ j)] at hlast
  have hrest : ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, ‖z i‖ ≤ 1 :=
    prod_real_le_one _ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hz_le i
  have hlt : ‖z j‖ * ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, ‖z i‖ < 1 :=
    (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)).trans_lt (by simpa using hj_lt)
  exact hlt.ne hlast
end CohnsTheorem

section PolynomialConvexity
/-- The $d$-th complete homogeneous symmetric polynomial expressed in the elementary symmetric
variables $X_0, \dots, X_{n-1}$ via the Newton--Girard recurrence $H_0 = 1$ and
$H_d = \sum_{k=1}^{\min(d, n)} (-1)^{k-1} X_{k-1} H_{d-k}$. -/
noncomputable def homogSymmPoly (n : ℕ) : ℕ → MvPolynomial (Fin n) ℂ
  | 0 => 1
  | d + 1 =>
    ∑ k : Fin n,
      if k.1 ≤ d then ((-1 : ℂ) ^ k.1) • (MvPolynomial.X k * homogSymmPoly n (d - k.1)) else 0
termination_by d => d
decreasing_by exact Nat.sub_lt_succ d k.1

@[simp] theorem homogSymmPoly_zero (n : ℕ) : homogSymmPoly n 0 = 1 := by rw [homogSymmPoly]

/-- Recurrence formula for `homogSymmPoly n (d + 1)`. -/
theorem homogSymmPoly_succ (n d : ℕ) :
    homogSymmPoly n (d + 1) =
      ∑ k : Fin n,
        if k.1 ≤ d then
          ((-1 : ℂ) ^ k.1) • (MvPolynomial.X k * homogSymmPoly n (d - k.1))
        else 0 := by rw [homogSymmPoly]

private noncomputable def completeSymm : ∀ n : ℕ, ℕ → (Fin n → ℂ) → ℂ
  | 0, d, _ => if d = 0 then 1 else 0
  | n + 1, d, z =>
    ∑ j ∈ Finset.range (d + 1), z (Fin.last n) ^ j * completeSymm n (d - j) (z ∘ Fin.castSucc)

private lemma norm_completeSymm_le :
    ∀ (n d : ℕ) (z : Fin n → ℂ), (∀ i, ‖z i‖ ≤ 1) → ‖completeSymm n d z‖ ≤ ((d : ℝ) + 1) ^ n
  | 0, d, _, _ => by simp only [completeSymm, pow_zero]; split_ifs <;> simp
  | n + 1, d, z, hz => by
    simp only [completeSymm]
    calc
      ‖∑ j ∈ Finset.range (d + 1),
          z (Fin.last n) ^ j * completeSymm n (d - j) (z ∘ Fin.castSucc)‖ ≤
          ∑ j ∈ Finset.range (d + 1),
            ‖z (Fin.last n) ^ j * completeSymm n (d - j) (z ∘ Fin.castSucc)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (d + 1), ((d : ℝ) + 1) ^ n :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, norm_pow]
          have h1 : ‖z (Fin.last n)‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (hz _)
          have h2 := norm_completeSymm_le n (d - j) _ fun i ↦ hz i.castSucc
          have h3 : (((d - j : ℕ) : ℝ) + 1) ^ n ≤ ((d : ℝ) + 1) ^ n :=
            pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le d j) 1) n
          exact (mul_le_mul h1 (h2.trans h3) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = ((d : ℝ) + 1) ^ (n + 1) := by simp [pow_succ']

private noncomputable def revCharPoly (n : ℕ) (s : Fin n → ℂ) : Polynomial ℂ :=
  1 + ∑ k : Fin n, Polynomial.C ((-1 : ℂ) ^ (k.1 + 1) * s k) * Polynomial.X ^ (k.1 + 1)

private lemma revCharPoly_symmMap (n : ℕ) (z : Fin n → ℂ) :
    revCharPoly n (symmMap n z) = ∏ i : Fin n, (1 - Polynomial.C (z i) * Polynomial.X) := by
  have h1 : (∏ i : Fin n, (1 - Polynomial.C (z i) * Polynomial.X)) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), (1 + Polynomial.C (-z i) * Polynomial.X) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [map_neg, neg_mul, sub_eq_add_neg]
  rw [h1, Finset.prod_one_add, Finset.sum_powerset]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hcard, ← Fin.sum_univ_eq_sum_range (fun m ↦
    ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ∏ i ∈ t, Polynomial.C (-z i) * Polynomial.X) (n + 1), Fin.sum_univ_succ]
  simp only [Fin.val_zero, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
    Fin.val_succ, revCharPoly]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [symmMap_apply, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htc : t.card = k.1 + 1 := (Finset.mem_powersetCard.mp ht).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, htc, ← map_prod, Finset.prod_neg, htc, map_mul]

private lemma coeff_revCharPoly_mul (n : ℕ) (s : Fin n → ℂ) (Q : Polynomial ℂ) (m : ℕ) :
    (revCharPoly n s * Q).coeff m =
      Q.coeff m +
        ∑ k : Fin n,
          if k.1 + 1 ≤ m then (-1 : ℂ) ^ (k.1 + 1) * s k * Q.coeff (m - (k.1 + 1)) else 0 := by
  rw [revCharPoly, add_mul, one_mul, Finset.sum_mul, coeff_add, finsetSum_coeff]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> ring

private lemma coeff_revCharPoly_zero (n : ℕ) (s : Fin n → ℂ) : (revCharPoly n s).coeff 0 = 1 := by
  simpa using coeff_revCharPoly_mul n s 1 0

private lemma coeff_revCharPoly_gt {n : ℕ} (s : Fin n → ℂ) {m : ℕ} (hmn : n < m) :
    (revCharPoly n s).coeff m = 0 := by
  rw [revCharPoly, coeff_add, coeff_one, ite_eq_right (by omega), zero_add, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

private noncomputable def truncGen (D : ℕ) (a : ℕ → ℂ) : Polynomial ℂ :=
  ∑ d ∈ Finset.range (D + 1), Polynomial.C (a d) * Polynomial.X ^ d

private lemma coeff_truncGen (D : ℕ) (a : ℕ → ℂ) (d : ℕ) :
    (truncGen D a).coeff d = if d ≤ D then a d else 0 := by
  rw [truncGen, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hd : d ≤ D
  · rw [ite_eq_left hd, Finset.sum_eq_single d]
    · simp
    · exact fun b _ hbd ↦ ite_eq_right hbd.symm
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right (by rw [Finset.mem_range] at hb; omega)

private lemma coeff_revCharPoly_mul_truncHomog (n : ℕ) (s : Fin n → ℂ) {D d : ℕ} (hd : d ≤ D) :
    (revCharPoly n s * truncGen D (fun j ↦ MvPolynomial.eval s (homogSymmPoly n j))).coeff d =
      if d = 0 then 1 else 0 := by
  rw [coeff_revCharPoly_mul]
  rcases d with _ | d
  · simp [coeff_truncGen]
  · rw [ite_eq_right (Nat.succ_ne_zero d), coeff_truncGen, ite_eq_left hd, homogSymmPoly_succ,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 ≤ d
    · have hk' : k.1 + 1 ≤ d + 1 := Nat.succ_le_succ hk
      rw [ite_eq_left hk, ite_eq_left hk', Nat.succ_sub_succ, coeff_truncGen,
        ite_eq_left (by omega)]
      simp only [Algebra.smul_def, map_mul, MvPolynomial.eval_X, map_pow, map_neg, map_one,
        MvPolynomial.algebraMap_eq]
      change ((-1 : ℂ) ^ k.1) * (s k * MvPolynomial.eval s (homogSymmPoly n (d - k.1))) +
        (-1 : ℂ) ^ (k.1 + 1) * s k * MvPolynomial.eval s (homogSymmPoly n (d - k.1)) = 0
      rw [pow_succ]; ring
    · rw [ite_eq_right hk, ite_eq_right (by omega : ¬ k.1 + 1 ≤ d + 1), map_zero, add_zero]

private lemma coeff_mul_eq_of_coeff_le_eq (A Q₁ Q₂ : Polynomial ℂ) {D : ℕ}
    (hQ : ∀ m ≤ D, Q₁.coeff m = Q₂.coeff m) {d : ℕ} (hd : d ≤ D) :
    (A * Q₁).coeff d = (A * Q₂).coeff d := by
  rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp; rw [hQ p.2 (by omega)]

private lemma coeff_prod_mul_truncComplete :
    ∀ (n : ℕ) (z : Fin n → ℂ) {D d : ℕ}, d ≤ D →
      ((∏ i : Fin n, (1 - Polynomial.C (z i) * Polynomial.X)) *
        truncGen D (fun j ↦ completeSymm n j z)).coeff d = if d = 0 then 1 else 0
  | 0, _, _, _, hd => by simp [coeff_truncGen, hd, completeSymm]
  | n + 1, z, D, d, hd => by
    rw [Fin.prod_univ_castSucc, mul_assoc]
    have hstep : ∀ m ≤ D,
        ((1 - Polynomial.C (z (Fin.last n)) * Polynomial.X) *
          truncGen D (fun j ↦ completeSymm (n + 1) j z)).coeff m =
        (truncGen D (fun j ↦ completeSymm n j (z ∘ Fin.castSucc))).coeff m := fun m hm ↦ by
      rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul]
      rcases m with _ | r
      · rw [coeff_X_mul_zero]; simp [coeff_truncGen, completeSymm]
      · rw [coeff_X_mul, coeff_truncGen, ite_eq_left hm, coeff_truncGen,
          ite_eq_left (by omega : r ≤ D), coeff_truncGen, ite_eq_left hm]
        simp only [completeSymm]; rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ', mul_assoc, ← Finset.mul_sum,
          Nat.succ_sub_succ_eq_sub]; ring
    rw [coeff_mul_eq_of_coeff_le_eq _ _ _ hstep hd]
    exact coeff_prod_mul_truncComplete n (z ∘ Fin.castSucc) hd

private lemma coeff_eq_of_coeff_zero_one_mul {A Q₁ Q₂ : Polynomial ℂ} (hA0 : A.coeff 0 = 1)
    {D : ℕ} (hmul : ∀ d ≤ D, (A * Q₁).coeff d = (A * Q₂).coeff d) :
    ∀ d ≤ D, Q₁.coeff d = Q₂.coeff d := by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    have hdiff : (A * (Q₁ - Q₂)).coeff d = 0 := by rw [mul_sub, coeff_sub, hmul d hd, sub_self]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ A.coeff i * (Q₁ - Q₂).coeff j) d, Finset.sum_range_succ', Nat.sub_zero, hA0,
      one_mul] at hdiff
    have hrest : ∑ k ∈ Finset.range d, A.coeff (k + 1) * (Q₁ - Q₂).coeff (d - (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [coeff_sub, ih (d - (k + 1)) (by omega) (by omega), sub_self, mul_zero]
    rw [hrest, zero_add, coeff_sub, sub_eq_zero] at hdiff; exact hdiff

private lemma eval_homogSymmPoly_symmMap (n d : ℕ) (z : Fin n → ℂ) :
    MvPolynomial.eval (symmMap n z) (homogSymmPoly n d) = completeSymm n d z := by
  have heq := coeff_eq_of_coeff_zero_one_mul (coeff_revCharPoly_zero n (symmMap n z))
    (D := d) (Q₁ := truncGen d (fun j ↦ MvPolynomial.eval (symmMap n z) (homogSymmPoly n j)))
    (Q₂ := truncGen d (fun j ↦ completeSymm n j z))
    (fun m hm ↦ by
      rw [coeff_revCharPoly_mul_truncHomog n _ hm, revCharPoly_symmMap,
        coeff_prod_mul_truncComplete n z hm]) d le_rfl
  simpa [coeff_truncGen] using heq

/-- Uniform polynomial degree bound on `homogSymmPoly n d` over $\Gamma_n$:
$\|H_d(s)\| \le (d + 1)^n$ for every $s \in \Gamma_n$. -/
theorem norm_eval_homogSymmPoly_le {n : ℕ} {s : Fin n → ℂ} (hs : s ∈ closedSymmPolydisc n)
    (d : ℕ) : ‖MvPolynomial.eval s (homogSymmPoly n d)‖ ≤ ((d : ℝ) + 1) ^ n := by
  obtain ⟨z, hz, rfl⟩ := hs; rw [eval_homogSymmPoly_symmMap]; exact norm_completeSymm_le n d z hz

private lemma exists_homogSymmPoly_gt_outside (n : ℕ) {w : Fin n → ℂ}
    (hw : w ∉ closedSymmPolydisc n) :
    ∃ d : ℕ, ((d : ℝ) + 1) ^ n < ‖MvPolynomial.eval w (homogSymmPoly n d)‖ := by
  by_contra! hle
  obtain ⟨ζ, hζ_eq⟩ := symmMap_surjective n w
  have hnot_all : ¬ ∀ i : Fin n, ‖ζ i‖ ≤ 1 := fun hall ↦ hw ⟨ζ, hall, hζ_eq⟩
  push Not at hnot_all; obtain ⟨i₀, hi₀⟩ := hnot_all; set r : ℂ := ζ i₀
  have hr_ne : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hi₀)
  have hrinv_lt : ‖r⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hi₀
  have hrev_eval_zero : (revCharPoly n w).eval r⁻¹ = 0 := by
    rw [← hζ_eq, revCharPoly_symmMap, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [r, mul_inv_cancel₀ hr_ne])
  set W : ℝ := ∑ k : Fin n, ‖w k‖
  have hineq : ∀ D : ℕ, 1 ≤ ((n : ℝ) * W) * (((D + 1 : ℕ) : ℝ) ^ n * ‖r⁻¹‖ ^ (D + 1)) := fun D ↦ by
    set F : Polynomial ℂ :=
      revCharPoly n w * truncGen D (fun j ↦ MvPolynomial.eval w (homogSymmPoly n j))
    have hF_gt : ∀ m > D + n, F.coeff m = 0 := fun m hm ↦ by
      rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : n < p.1
      · rw [coeff_revCharPoly_gt w hp1, zero_mul]
      · rw [coeff_truncGen, ite_eq_right (by omega), mul_zero]
    have hF_eq : F = 1 + ∑ j ∈ Finset.range n,
        Polynomial.C (F.coeff (D + 1 + j)) * Polynomial.X ^ (D + 1 + j) := by
      ext m
      rw [coeff_add, coeff_one, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
      by_cases hmD : m ≤ D
      · rw [coeff_revCharPoly_mul_truncHomog n w hmD]
        suffices ∑ j ∈ Finset.range n, (if m = D + 1 + j then F.coeff (D + 1 + j) else 0) = 0 by
          rw [this, add_zero]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
      · rw [ite_eq_right (by omega : ¬ m = 0), zero_add]
        by_cases hmn : m ≤ D + n
        · rw [Finset.sum_eq_single (m - (D + 1))]
          · have hm_eq : D + 1 + (m - (D + 1)) = m := by omega
            rw [hm_eq, ite_eq_left rfl]
          · exact fun j _ hj ↦ ite_eq_right (by omega)
          · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [hF_gt m (by omega)]
          exact (Finset.sum_eq_zero fun j hj ↦
            ite_eq_right (by rw [Finset.mem_range] at hj; omega)).symm
    have hF_eval : F.eval r⁻¹ = 0 := by rw [Polynomial.eval_mul, hrev_eval_zero, zero_mul]
    rw [hF_eq, eval_add, eval_one, eval_finset_sum_complex] at hF_eval
    have h1_eq : (-1 : ℂ) = ∑ j ∈ Finset.range n, F.coeff (D + 1 + j) * (r⁻¹) ^ (D + 1 + j) := by
      have hsum_eval :
          (∑ j ∈ Finset.range n,
            (Polynomial.C (F.coeff (D + 1 + j)) * Polynomial.X ^ (D + 1 + j)).eval r⁻¹) =
          ∑ j ∈ Finset.range n, F.coeff (D + 1 + j) * (r⁻¹) ^ (D + 1 + j) :=
        Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hsum_eval] at hF_eval; linear_combination -hF_eval
    have h1_le : (1 : ℝ) ≤ ∑ j ∈ Finset.range n, ‖F.coeff (D + 1 + j) * (r⁻¹) ^ (D + 1 + j)‖ := by
      have hn1 := congrArg norm h1_eq; rw [norm_neg, norm_one] at hn1; rw [hn1]
      exact norm_sum_le _ _
    have hF_coeff_le : ∀ j : ℕ, ‖F.coeff (D + 1 + j)‖ ≤ W * (((D + 1 : ℕ) : ℝ) ^ n) := fun j ↦ by
      rw [coeff_revCharPoly_mul, coeff_truncGen, ite_eq_right (by omega), zero_add]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm)
      split_ifs with hk
      · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, coeff_truncGen]
        split_ifs with hsub
        · refine mul_le_mul_of_nonneg_left ((hle _).trans (pow_le_pow_left₀ (by positivity) ?_ n))
            (norm_nonneg _)
          push_cast
          linarith [show ((D + 1 + j - (k.1 + 1) : ℕ) : ℝ) ≤ (D : ℝ) by exact_mod_cast hsub]
        · rw [norm_zero, mul_zero]; positivity
      · rw [norm_zero]; positivity
    calc (1 : ℝ) ≤ ∑ j ∈ Finset.range n, ‖F.coeff (D + 1 + j) * (r⁻¹) ^ (D + 1 + j)‖ := h1_le
      _ ≤ ∑ _j ∈ Finset.range n, W * (((D + 1 : ℕ) : ℝ) ^ n) * ‖r⁻¹‖ ^ (D + 1) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, norm_pow]
          have hpow_le : ‖r⁻¹‖ ^ (D + 1 + j) ≤ ‖r⁻¹‖ ^ (D + 1) := by
            rw [pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hrinv_lt.le)
          exact mul_le_mul (hF_coeff_le j) hpow_le (by positivity) (by positivity)
      _ = ((n : ℝ) * W) * (((D + 1 : ℕ) : ℝ) ^ n * ‖r⁻¹‖ ^ (D + 1)) := by simp [mul_assoc]
  have htend0 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ n * ‖r⁻¹‖ ^ M) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one n (norm_nonneg r⁻¹) hrinv_lt
  have htend :
      Tendsto (fun D : ℕ ↦ ((n : ℝ) * W) * (((D + 1 : ℕ) : ℝ) ^ n * ‖r⁻¹‖ ^ (D + 1)))
        atTop (𝓝 0) := by
    simpa [mul_zero] using (htend0.comp (tendsto_add_atTop_nat 1)).const_mul ((n : ℝ) * W)
  obtain ⟨D, hD⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [hineq D]

/-- **Polynomial convexity of the closed symmetrized polydisc $\Gamma_n$** (supremum form):
for every $w \notin \Gamma_n$, there exists a polynomial $p \in \mathbb{C}[X_0, \dots, X_{n-1}]$
such that $\sup_{s \in \Gamma_n} \|p(s)\| < \|p(w)\|$. -/
theorem polynomial_convexity_closedSymmPolydisc (n : ℕ) {w : Fin n → ℂ}
    (hw : w ∉ closedSymmPolydisc n) :
    ∃ p : MvPolynomial (Fin n) ℂ,
      (⨆ s : closedSymmPolydisc n, ‖MvPolynomial.eval s.1 p‖) < ‖MvPolynomial.eval w p‖ := by
  obtain ⟨d, hd⟩ := exists_homogSymmPoly_gt_outside n hw
  have : Nonempty (closedSymmPolydisc n) := (closedSymmPolydisc_nonempty n).to_subtype
  exact ⟨homogSymmPoly n d, lt_of_le_of_lt (ciSup_le fun s ↦ norm_eval_homogSymmPoly_le s.2 d) hd⟩

/-- **Polynomial convexity of the closed symmetrized polydisc $\Gamma_n$** (pointwise form):
for every $w \notin \Gamma_n$, there exists a polynomial $p \in \mathbb{C}[X_0, \dots, X_{n-1}]$
such that $\|p(s)\| < \|p(w)\|$ for all $s \in \Gamma_n$. -/
theorem exists_mvPolynomial_norm_lt_on_closedSymmPolydisc (n : ℕ) {w : Fin n → ℂ}
    (hw : w ∉ closedSymmPolydisc n) :
    ∃ p : MvPolynomial (Fin n) ℂ,
      ∀ s ∈ closedSymmPolydisc n, ‖MvPolynomial.eval s p‖ < ‖MvPolynomial.eval w p‖ := by
  obtain ⟨d, hd⟩ := exists_homogSymmPoly_gt_outside n hw
  exact ⟨homogSymmPoly n d, fun s hs ↦ (norm_eval_homogSymmPoly_le hs d).trans_lt hd⟩

end PolynomialConvexity

section RationalPencilAndBidisc

/-- Binomial sum $\binom{n - 1}{i} + \binom{n - 1}{n - i}$. -/
def binomSum (n i : ℕ) : ℕ := (n - 1).choose i + (n - 1).choose (n - i)

/-- Definitional formula for `PaperLib.SymmetrizedPolydisc.binomSum`. -/
theorem binomSum_def (n i : ℕ) :
    binomSum n i = (n - 1).choose i + (n - 1).choose (n - i) := by rfl

/-- Pascal-symmetry identity: for $1 \le i < n$, `binomSum n i = n.choose i`. -/
theorem binomSum_eq_choose {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) : binomSum n i = n.choose i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [binomSum_def, Nat.add_sub_cancel, Nat.succ_sub_succ, Nat.choose_symm (by omega : j ≤ m),
    add_comm, Nat.choose_succ_succ]

private lemma norm_le_on_closedPolydisc_of_torus {m : ℕ} {g : (Fin m → ℂ) → ℂ} {M : ℝ}
    (hdiff : ∀ (z : Fin m → ℂ), (∀ i, ‖z i‖ ≤ 1) → ∀ (i₀ : Fin m) (w : ℂ),
      ‖w‖ ≤ 1 → DifferentiableAt ℂ (fun ζ ↦ g (Function.update z i₀ ζ)) w)
    (htorus : ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ = 1) → ‖g z‖ ≤ M) :
    ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖g z‖ ≤ M := by
  suffices hstep : ∀ r ≤ m, ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      (∀ i : Fin m, r ≤ i.1 → ‖z i‖ = 1) → ‖g z‖ ≤ M from
    fun z hz ↦ hstep m le_rfl z hz fun i hi ↦ absurd i.2 (not_lt.mpr hi)
  intro r; induction r with
  | zero => exact fun _ z _ hge ↦ htorus z fun i ↦ hge i (Nat.zero_le _)
  | succ r ih =>
    intro hrm z hz hge; let i₀ : Fin m := ⟨r, hrm⟩
    set h : ℂ → ℂ := fun ζ ↦ g (Function.update z i₀ ζ)
    have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
      closure_ball (0 : ℂ) one_ne_zero
    have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 :=
      frontier_ball (0 : ℂ) one_ne_zero
    have hd : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) 1) :=
      ⟨fun w hw ↦ (hdiff z hz i₀ w (mem_ball_zero_iff.mp hw).le).differentiableWithinAt, by
        rw [hcl]; exact fun w hw ↦
          (hdiff z hz i₀ w (mem_closedBall_zero_iff.mp hw)).continuousAt.continuousWithinAt⟩
    have hbound : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖h w‖ ≤ M := fun w hw ↦ by
      rw [hfr, mem_sphere_zero_iff_norm] at hw
      refine ih (Nat.le_of_succ_le hrm) (Function.update z i₀ w) (fun j ↦ ?_) (fun j hj ↦ ?_)
      · rcases eq_or_ne j i₀ with rfl | hji <;> simp [*]
      · rcases eq_or_ne j i₀ with rfl | hji
        · simp [hw]
        · rw [Function.update_of_ne hji]
          exact hge j (by have : j.1 ≠ r := fun heq ↦ hji (Fin.ext heq); omega)
    have hmem : z i₀ ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [hcl, mem_closedBall_zero_iff]; exact hz i₀
    simpa [h, Function.update_eq_self] using
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hbound hmem

/-- **Rational pencil bound on $\Gamma_{n+1}$**: for every $s \in \Gamma_{n+1}$ and
$k \in \mathrm{Fin}\, n$,
$\|\binom{n + 1}{k + 1} s_n - s_{n - 1 - k}\| \le \|\binom{n + 1}{k + 1} - s_k\|$. -/
theorem norm_choose_mul_last_sub_rev_le {n : ℕ} {s : Fin (n + 1) → ℂ}
    (hs : s ∈ closedSymmPolydisc (n + 1)) (k : Fin n) :
    ‖((n + 1).choose (k.1 + 1) : ℂ) * s (Fin.last n) - s k.rev.castSucc‖ ≤
      ‖((n + 1).choose (k.1 + 1) : ℂ) - s k.castSucc‖ := by
  obtain ⟨z₀, hz₀, rfl⟩ := hs
  set N : ℝ := ((n + 1).choose (k.1 + 1) : ℝ)
  have hN_cast : ((n + 1).choose (k.1 + 1) : ℂ) = (N : ℂ) := by simp [N]
  rw [hN_cast]; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / 2; have hε : 0 < ε := half_pos hδ; set C : ℝ := N + ε
  let num : (Fin (n + 1) → ℂ) → ℂ :=
    fun z ↦ (C : ℂ) * symmMap (n + 1) z (Fin.last n) - symmMap (n + 1) z k.rev.castSucc
  let den : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ (C : ℂ) - symmMap (n + 1) z k.castSucc
  have hden_pos : ∀ z : Fin (n + 1) → ℂ, (∀ i, ‖z i‖ ≤ 1) → 0 < ‖den z‖ := fun z hz ↦ by
    have hcoord : ‖symmMap (n + 1) z k.castSucc‖ ≤ N := by
      simpa [N, Fin.val_castSucc] using
        norm_coord_le_choose (s := symmMap (n + 1) z) ⟨z, hz, rfl⟩ k.castSucc
    have hC_norm : ‖(C : ℂ)‖ = C := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hε.le)]
    calc 0 < ε := hε
      _ = C - N := by simp [C]
      _ ≤ ‖(C : ℂ)‖ - ‖symmMap (n + 1) z k.castSucc‖ := by linarith [hC_norm]
      _ ≤ ‖den z‖ := norm_sub_norm_le _ _
  have hdiff_num : Differentiable ℂ num := by simp only [num, symmMap_apply]; fun_prop
  have hdiff_den : Differentiable ℂ den := by simp only [den, symmMap_apply]; fun_prop
  have hf_le : ‖num z₀ / den z₀‖ ≤ 1 := by
    refine norm_le_on_closedPolydisc_of_torus (g := fun z ↦ num z / den z) (M := 1) ?_ ?_ z₀ hz₀
    · intro z hz i₀ w hw
      have hupd : Differentiable ℂ (fun ζ : ℂ ↦ Function.update z i₀ ζ) := by
        rw [differentiable_pi]; intro j
        rcases eq_or_ne j i₀ with rfl | hji <;> simp [Function.update_of_ne, *]
      have hz' : ∀ i, ‖Function.update z i₀ w i‖ ≤ 1 := fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hi <;> simp [*]
      exact (hdiff_num.differentiableAt.comp w hupd.differentiableAt).div
        (hdiff_den.differentiableAt.comp w hupd.differentiableAt) (norm_pos_iff.mp (hden_pos _ hz'))
    · intro z hz
      have hb : symmMap (n + 1) z ∈ distinguishedBoundary (n + 1) := ⟨z, hz, rfl⟩
      have hlast1 := norm_last_eq_one_of_mem_distinguishedBoundary hb
      have hrev_eq : symmMap (n + 1) z k.rev.castSucc =
          star (symmMap (n + 1) z k.castSucc) * symmMap (n + 1) z (Fin.last n) := by
        simpa [Fin.rev_rev] using coord_eq_star_rev_mul_last_of_mem_distinguishedBoundary hb k.rev
      have hnum_eq : num z = star (den z) * symmMap (n + 1) z (Fin.last n) := by
        simp only [num, den, hrev_eq, star_sub, RCLike.star_def, Complex.conj_ofReal]; ring
      rw [norm_div, hnum_eq, norm_mul, norm_star, hlast1, mul_one,
        div_self (hden_pos z fun i ↦ (hz i).le).ne']
  rw [norm_div, div_le_one (hden_pos z₀ hz₀)] at hf_le
  have hlast_le : ‖symmMap (n + 1) z₀ (Fin.last n)‖ ≤ 1 := by
    rw [symmMap_last, norm_prod]
    exact prod_real_le_one Finset.univ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hz₀ i
  have h1 : ‖(N : ℂ) * symmMap (n + 1) z₀ (Fin.last n) - symmMap (n + 1) z₀ k.rev.castSucc‖ ≤
      ‖num z₀‖ + ε := by
    rw [show (N : ℂ) * symmMap (n + 1) z₀ (Fin.last n) - symmMap (n + 1) z₀ k.rev.castSucc =
        num z₀ - (ε : ℂ) * symmMap (n + 1) z₀ (Fin.last n) by
      simp only [num, C, Complex.ofReal_add]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]; nlinarith
  have h2 : ‖den z₀‖ ≤ ‖(N : ℂ) - symmMap (n + 1) z₀ k.castSucc‖ + ε := by
    rw [show den z₀ = ((N : ℂ) - symmMap (n + 1) z₀ k.castSucc) + (ε : ℂ) by
      simp only [den, C, Complex.ofReal_add]; ring]
    refine (norm_add_le _ _).trans_eq ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have h2ε : 2 * ε = δ := by simp [ε]; ring
  linarith

/-- **Rotated and scaled rational pencil bound on $\Gamma_{n+1}$**: for every $s \in \Gamma_{n+1}$,
$\|\alpha\| \le 1$, and $k \in \mathrm{Fin}\, n$,
$\|\binom{n + 1}{k + 1} \alpha^{n + 1} s_n - \alpha^{n - k} s_{n - 1 - k}\| \le
\|\binom{n + 1}{k + 1} - \alpha^{k + 1} s_k\|$. -/
theorem norm_choose_mul_pow_last_sub_rev_le {n : ℕ} {s : Fin (n + 1) → ℂ}
    (hs : s ∈ closedSymmPolydisc (n + 1)) {α : ℂ} (hα : ‖α‖ ≤ 1) (k : Fin n) :
    ‖((n + 1).choose (k.1 + 1) : ℂ) * α ^ (n + 1) * s (Fin.last n) -
        α ^ (n - k.1) * s k.rev.castSucc‖ ≤
      ‖((n + 1).choose (k.1 + 1) : ℂ) - α ^ (k.1 + 1) * s k.castSucc‖ := by
  have hscale := norm_choose_mul_last_sub_rev_le (scale_mem_closedSymmPolydisc hs hα) k
  have hrev : k.rev.1 + 1 = n - k.1 := by rw [Fin.val_rev]; omega
  simpa only [Fin.val_last, Fin.val_castSucc, hrev, ← mul_assoc] using hscale

private lemma bidisc_norm_identity (z₁ z₂ : ℂ) :
    (1 - ‖z₁ * z₂‖ ^ 2) ^ 2 - ‖(z₁ + z₂) - star (z₁ + z₂) * (z₁ * z₂)‖ ^ 2 =
      (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) * ‖1 - z₁ * star z₂‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, RCLike.star_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]; ring

private lemma symmMap_two_coords (z : Fin 2 → ℂ) :
    symmMap 2 z 0 = z 0 + z 1 ∧ symmMap 2 z 1 = z 0 * z 1 :=
  ⟨by rw [symmMap_zero_coord 1 z, Fin.sum_univ_two], by
    change symmMap 2 z (Fin.last 1) = z 0 * z 1; rw [symmMap_last 1 z, Fin.prod_univ_two]⟩

private lemma norm_le_one_of_mul_lt_one_of_prod_nonneg {a b : ℂ}
    (hab : ‖a * b‖ < 1) (hnn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) : ‖a‖ ≤ 1 := by
  by_contra! hgt
  have hb_lt : ‖b‖ < 1 := by by_contra! hge; rw [norm_mul] at hab; nlinarith [norm_nonneg a]
  linarith [mul_neg_of_neg_of_pos (show 1 - ‖a‖ ^ 2 < 0 by nlinarith [norm_nonneg a])
    (show 0 < 1 - ‖b‖ ^ 2 by nlinarith [norm_nonneg b])]

/-- **Agler--Young characterization of the closed symmetrized bidisc $\Gamma_2$**:
$x \in \Gamma_2$ if and only if $\|x_0\| \le 2$ and
$\|x_0 - \overline{x_0} x_1\| + \|x_1\|^2 \le 1$. -/
theorem mem_closedSymmPolydisc_two_iff (x : Fin 2 → ℂ) :
    x ∈ closedSymmPolydisc 2 ↔ ‖x 0‖ ≤ 2 ∧ ‖x 0 - star (x 0) * x 1‖ + ‖x 1‖ ^ 2 ≤ 1 := by
  constructor
  · intro hx; refine ⟨by simpa using norm_coord_le_choose hx 0, ?_⟩
    obtain ⟨z, hz, rfl⟩ := hx; change ∀ i, ‖z i‖ ≤ 1 at hz
    obtain ⟨hs0, hs1⟩ := symmMap_two_coords z; rw [hs0, hs1]
    have hid := bidisc_norm_identity (z 0) (z 1)
    have hnn : 0 ≤ (1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2) * ‖1 - z 0 * star (z 1)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by nlinarith [norm_nonneg (z 0), hz 0])
        (by nlinarith [norm_nonneg (z 1), hz 1])) (sq_nonneg _)
    have hp_le : ‖z 0 * z 1‖ ≤ 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg (z 0), norm_nonneg (z 1), hz 0, hz 1]
    have hp1 : 0 ≤ 1 - ‖z 0 * z 1‖ ^ 2 := by nlinarith [norm_nonneg (z 0 * z 1)]
    have hsq : ‖(z 0 + z 1) - star (z 0 + z 1) * (z 0 * z 1)‖ ^ 2 ≤ (1 - ‖z 0 * z 1‖ ^ 2) ^ 2 := by
      linarith
    linarith [(abs_le_of_sq_le_sq' hsq hp1).2]
  · rintro ⟨hs_le, hineq⟩
    have hp_sq_le : ‖x 1‖ ^ 2 ≤ 1 ^ 2 := by linarith [norm_nonneg (x 0 - star (x 0) * x 1)]
    rcases lt_or_eq_of_le ((abs_le_of_sq_le_sq' hp_sq_le zero_le_one).2) with hp_lt | hp_eq
    · obtain ⟨z, rfl⟩ := symmMap_surjective 2 x
      obtain ⟨hs0, hs1⟩ := symmMap_two_coords z; rw [hs0, hs1] at hineq; rw [hs1] at hp_lt
      have hid := bidisc_norm_identity (z 0) (z 1)
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) (show ‖(z 0 + z 1) - star (z 0 + z 1) *
        (z 0 * z 1)‖ ≤ 1 - ‖z 0 * z 1‖ ^ 2 by linarith) 2
      have hlt_star : ‖z 0 * star (z 1)‖ < 1 := by rw [norm_mul, norm_star, ← norm_mul]; exact hp_lt
      have h1z_pos : 0 < ‖1 - z 0 * star (z 1)‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le
        (sub_pos.mpr hlt_star)
        (by simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (z 0 * star (z 1))))
      have hprod_nn : 0 ≤ (1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2) :=
        nonneg_of_mul_nonneg_left (by linarith) h1z_pos
      refine ⟨z, fun i ↦ ?_, rfl⟩
      fin_cases i
      · exact norm_le_one_of_mul_lt_one_of_prod_nonneg hp_lt hprod_nn
      · exact norm_le_one_of_mul_lt_one_of_prod_nonneg (by rwa [mul_comm]) (by rwa [mul_comm])
    · refine distinguishedBoundary_subset_closedSymmPolydisc 2 ?_
      rw [mem_distinguishedBoundary_iff_derivScaleMap]
      have hsub_zero : x 0 - star (x 0) * x 1 = 0 := by
        rw [← norm_le_zero_iff]; linarith [show ‖x 1‖ ^ 2 = 1 by rw [hp_eq, one_pow]]
      refine ⟨⟨fun _ ↦ derivScaleMap 1 x 0, fun _ ↦ ?_, ?_⟩, hp_eq, fun k ↦ ?_⟩
      · rw [derivScaleMap_apply, gammaWeight_def]; norm_num; linarith
      · ext j; fin_cases j; simp [Finset.powersetCard_one]
      · fin_cases k; simpa using sub_eq_zero.mp hsub_zero

/-- **Agler--Young characterization of the open symmetrized bidisc $\mathbb{G}_2$**:
$x \in \mathbb{G}_2$ if and only if $\|x_0 - \overline{x_0} x_1\| + \|x_1\|^2 < 1$. -/
theorem mem_openSymmPolydisc_two_iff (x : Fin 2 → ℂ) :
    x ∈ openSymmPolydisc 2 ↔ ‖x 0 - star (x 0) * x 1‖ + ‖x 1‖ ^ 2 < 1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩; change ∀ i, ‖z i‖ < 1 at hz
    obtain ⟨hs0, hs1⟩ := symmMap_two_coords z; rw [hs0, hs1]
    have hid := bidisc_norm_identity (z 0) (z 1)
    have hlt1 : ‖z 0 * star (z 1)‖ < 1 := by
      rw [norm_mul, norm_star]; nlinarith [norm_nonneg (z 0), norm_nonneg (z 1), hz 0, hz 1]
    have hpos3 : 0 < ‖1 - z 0 * star (z 1)‖ := lt_of_lt_of_le (sub_pos.mpr hlt1)
      (by simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (z 0 * star (z 1)))
    have hpos : 0 < (1 - ‖z 0 * z 1‖ ^ 2) ^ 2 -
        ‖(z 0 + z 1) - star (z 0 + z 1) * (z 0 * z 1)‖ ^ 2 := by
      rw [hid]
      exact mul_pos (mul_pos (by nlinarith [norm_nonneg (z 0), hz 0])
        (by nlinarith [norm_nonneg (z 1), hz 1])) (sq_pos_of_pos hpos3)
    have hp_lt : ‖z 0 * z 1‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg (z 0), norm_nonneg (z 1), hz 0, hz 1]
    have hp1 : 0 < 1 - ‖z 0 * z 1‖ ^ 2 := by nlinarith [norm_nonneg (z 0 * z 1)]
    have hsq : ‖(z 0 + z 1) - star (z 0 + z 1) * (z 0 * z 1)‖ ^ 2 < (1 - ‖z 0 * z 1‖ ^ 2) ^ 2 := by
      linarith
    linarith [(abs_lt_of_sq_lt_sq' hsq hp1.le).2]
  · intro hlt
    obtain ⟨z, rfl⟩ := symmMap_surjective 2 x
    obtain ⟨hs0, hs1⟩ := symmMap_two_coords z; rw [hs0, hs1] at hlt
    have hid := bidisc_norm_identity (z 0) (z 1)
    have hsq_lt : ‖(z 0 + z 1) - star (z 0 + z 1) * (z 0 * z 1)‖ ^ 2 <
        (1 - ‖z 0 * z 1‖ ^ 2) ^ 2 := pow_lt_pow_left₀ (by linarith) (norm_nonneg _) two_ne_zero
    have hmul_pos : 0 < (1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2) :=
      pos_of_mul_pos_left (by linarith) (sq_nonneg _)
    refine ⟨z, fun i ↦ ?_, rfl⟩
    rcases mul_pos_iff.mp hmul_pos with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · fin_cases i
      · dsimp; exact (abs_lt_of_sq_lt_sq' (show ‖z 0‖ ^ 2 < 1 ^ 2 by linarith) zero_le_one).2
      · dsimp; exact (abs_lt_of_sq_lt_sq' (show ‖z 1‖ ^ 2 < 1 ^ 2 by linarith) zero_le_one).2
    · have hz0 : 1 < ‖z 0‖ := (one_lt_sq_iff₀ (norm_nonneg (z 0))).mp (sub_neg.mp ha)
      have hz1 : 1 < ‖z 1‖ := (one_lt_sq_iff₀ (norm_nonneg (z 1))).mp (sub_neg.mp hb)
      have hp_gt : 1 < ‖z 0 * z 1‖ := by rw [norm_mul]; nlinarith
      linarith [norm_nonneg ((z 0 + z 1) - star (z 0 + z 1) * (z 0 * z 1)),
        show 1 < ‖z 0 * z 1‖ ^ 2 by nlinarith]

/-- **Scaled symmetric embedding into $b\Gamma_3$**: for unimodular $z_1, z_2, z_3 \in \mathbb{T}$,
$\left(\frac{z_1 + z_2 + z_3}{3}, \frac{z_1 z_2 + z_2 z_3 + z_3 z_1}{3}, z_1 z_2 z_3\right)
\in b\Gamma_3$. -/
theorem scaledSymm3_mem_distinguishedBoundary {z₁ z₂ z₃ : ℂ}
    (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (h₃ : ‖z₃‖ = 1) :
    ![(z₁ + z₂ + z₃) / 3, (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) / 3, z₁ * z₂ * z₃] ∈
      distinguishedBoundary 3 := by
  set v : Fin 3 → ℂ := ![(z₁ + z₂ + z₃) / 3, (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) / 3, z₁ * z₂ * z₃]
  rw [mem_distinguishedBoundary_iff_derivScaleMap]
  have hz1 := star_mul_self_of_norm_eq_one h₁
  have hz2 := star_mul_self_of_norm_eq_one h₂
  have hz3 := star_mul_self_of_norm_eq_one h₃
  have hpair (a b c : ℂ) (ha : star a * a = 1) (hb : star b * b = 1) :
      star (a * b) * (a * b * c) = c := by
    calc star (a * b) * (a * b * c) = (star a * a) * (star b * b) * c := by rw [star_mul']; ring
      _ = c := by rw [ha, hb]; ring
  have hsingle (a b c : ℂ) (ha : star a * a = 1) : star a * (a * b * c) = b * c := by
    calc star a * (a * b * c) = (star a * a) * (b * c) := by ring
      _ = b * c := by rw [ha, one_mul]
  refine ⟨?_, by change ‖z₁ * z₂ * z₃‖ = 1; simp [h₁, h₂, h₃], fun k ↦ ?_⟩
  · rw [mem_closedSymmPolydisc_two_iff]
    set s0 : ℂ := derivScaleMap 2 v 0; set p0 : ℂ := derivScaleMap 2 v 1
    have hs0_eq : s0 = (2 / 9 : ℂ) * (z₁ + z₂ + z₃) := by
      simp only [s0, v, derivScaleMap_apply, gammaWeight_def]; norm_num; ring
    have hp0_eq : p0 = (1 / 9 : ℂ) * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) := by
      simp only [p0, v, derivScaleMap_apply, gammaWeight_def]; norm_num; ring
    have hsum1 : ‖z₁ + z₂ + z₃‖ ≤ 3 :=
      (norm_add_le _ _).trans (by linarith [norm_add_le z₁ z₂, h₁, h₂, h₃])
    have hsum2 : ‖z₁ * z₂ + z₂ * z₃ + z₃ * z₁‖ ≤ 3 := by
      have hm12 : ‖z₁ * z₂‖ = 1 := by simp [h₁, h₂]
      have hm23 : ‖z₂ * z₃‖ = 1 := by simp [h₂, h₃]
      have hm31 : ‖z₃ * z₁‖ = 1 := by simp [h₃, h₁]
      exact (norm_add_le _ _).trans (by linarith [norm_add_le (z₁ * z₂) (z₂ * z₃)])
    have hs_le : ‖s0‖ ≤ 2 / 3 := by
      rw [hs0_eq, norm_mul]; have hc : ‖(2 / 9 : ℂ)‖ = (2 / 9 : ℝ) := by norm_num
      rw [hc]; linarith
    have hp_le : ‖p0‖ ≤ 1 / 3 := by
      rw [hp0_eq, norm_mul]; have hc : ‖(1 / 9 : ℂ)‖ = (1 / 9 : ℝ) := by norm_num
      rw [hc]; linarith
    refine ⟨by linarith, ?_⟩
    calc ‖s0 - star s0 * p0‖ + ‖p0‖ ^ 2 ≤ ‖s0‖ + ‖star s0 * p0‖ + ‖p0‖ ^ 2 := by
          linarith [norm_sub_le s0 (star s0 * p0)]
      _ = ‖s0‖ + ‖s0‖ * ‖p0‖ + ‖p0‖ ^ 2 := by rw [norm_mul, norm_star]
      _ ≤ 1 := by nlinarith [norm_nonneg s0, norm_nonneg p0]
  · have h3 : star ((3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by norm_num
    fin_cases k
    · change (z₁ + z₂ + z₃) / 3 = star ((z₁ * z₂ + z₂ * z₃ + z₃ * z₁) / 3) * (z₁ * z₂ * z₃)
      rw [div_eq_mul_inv (z₁ * z₂ + z₂ * z₃ + z₃ * z₁), star_mul', h3, star_add, star_add]
      calc (z₁ + z₂ + z₃) / 3 = (z₃ + z₁ + z₂) * (3 : ℂ)⁻¹ := by ring
        _ = (star (z₁ * z₂) * (z₁ * z₂ * z₃) + star (z₂ * z₃) * (z₂ * z₃ * z₁) +
              star (z₃ * z₁) * (z₃ * z₁ * z₂)) * (3 : ℂ)⁻¹ := by
          rw [hpair z₁ z₂ z₃ hz1 hz2, hpair z₂ z₃ z₁ hz2 hz3, hpair z₃ z₁ z₂ hz3 hz1]
        _ = _ := by ring
    · change (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) / 3 = star ((z₁ + z₂ + z₃) / 3) * (z₁ * z₂ * z₃)
      rw [div_eq_mul_inv (z₁ + z₂ + z₃), star_mul', h3, star_add, star_add]
      calc (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) / 3 = (z₂ * z₃ + z₃ * z₁ + z₁ * z₂) * (3 : ℂ)⁻¹ := by ring
        _ = (star z₁ * (z₁ * z₂ * z₃) + star z₂ * (z₂ * z₃ * z₁) +
              star z₃ * (z₃ * z₁ * z₂)) * (3 : ℂ)⁻¹ := by
          rw [hsingle z₁ z₂ z₃ hz1, hsingle z₂ z₃ z₁ hz2, hsingle z₃ z₁ z₂ hz3]
        _ = _ := by ring

end RationalPencilAndBidisc

section Witnesses
/-- Explicit distinguished-boundary witness: $(1, 1, 1) = \pi_3(1, i, -i) \in b\Gamma_3$. -/
theorem one_one_one_mem_distinguishedBoundary_three :
    ![(1 : ℂ), 1, 1] ∈ distinguishedBoundary 3 := by
  rw [mem_distinguishedBoundary_iff_derivScaleMap]
  refine ⟨?_, by norm_num, fun k ↦ by fin_cases k <;> norm_num⟩
  rw [mem_closedSymmPolydisc_two_iff]; simp only [derivScaleMap_apply, gammaWeight_def]; norm_num

/-- Explicit closed-polydisc witness: $(1, 1, 1) \in \Gamma_3$. -/
theorem one_one_one_mem_closedSymmPolydisc_three :
    ![(1 : ℂ), 1, 1] ∈ closedSymmPolydisc 3 :=
  distinguishedBoundary_subset_closedSymmPolydisc 3 one_one_one_mem_distinguishedBoundary_three

/-- Explicit scaled distinguished-boundary witness: $(1/3, 1/3, 1) \in b\Gamma_3$. -/
theorem third_third_one_mem_distinguishedBoundary_three :
    ![(1 : ℂ) / 3, 1 / 3, 1] ∈ distinguishedBoundary 3 := by
  have h := scaledSymm3_mem_distinguishedBoundary (z₁ := (1 : ℂ)) (z₂ := Complex.I)
    (z₃ := -Complex.I) (by simp) (by simp) (by simp)
  convert h using 1; ext k; fin_cases k <;> simp

/-- Explicit negative witness for $b\Gamma_3$: the origin lies in $\mathbb{G}_3 \subseteq \Gamma_3$
but not in $b\Gamma_3$. -/
theorem zero_notMem_distinguishedBoundary_three : (0 : Fin 3 → ℂ) ∉ distinguishedBoundary 3 :=
  fun h ↦ by have h1 := norm_last_eq_one_of_mem_distinguishedBoundary h; simp at h1

/-- Explicit negative witness for $\Gamma_3$: $(4, 0, 0) \notin \Gamma_3$. -/
theorem four_zero_zero_notMem_closedSymmPolydisc_three :
    ![(4 : ℂ), 0, 0] ∉ closedSymmPolydisc 3 := fun h ↦ by
  have hle := norm_coord_le_choose h 0; simp only [Fin.val_zero, zero_add] at hle
  have h4 : ‖(![(4 : ℂ), 0, 0] : Fin 3 → ℂ) 0‖ = 4 := by norm_num
  have hc : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
  linarith
end Witnesses
end PaperLib.SymmetrizedPolydisc
