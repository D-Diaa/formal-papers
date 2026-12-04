module

public import PaperLib.Topology.MetricSpace.BoxDimension

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Foias--Olson Bi-Hölder Euclidean Embedding Theorem

This module proves the Foias--Olson bi-Hölder Euclidean embedding theorem
(`Metric.exists_biHolder_embedding_of_upperBoxDim_lt`) in terms of upper box-counting dimension
(`Metric.upperBoxDim`), together with base-case bi-Lipschitz embeddings and dimension obstructions.
Throughout, the codomain `Fin N → ℝ` is equipped with its standard product ($\ell^\infty$) metric,
which is bi-Lipschitz equivalent to the Euclidean $\ell^2$ metric on $\mathbb{R}^N$.

## Main declarations

- `Metric.exists_biHolder_embedding_of_upperBoxDim_lt`: Foias--Olson (1996, Theorem 1.2; Robinson,
  2011, Theorem 9.16; Margaris--Robinson, 2019, Corollary 2.6) — every metric space $X$ satisfying
  $2\,\overline{\dim}_{\mathrm{B}}(X) < N$ admits a $1$-Lipschitz map
  $J \colon X \to (\mathbb{R}^N, d_\infty)$ with a Hölder-continuous inverse, i.e.,
  $c\,\mathrm{dist}(x, y)^A \le \mathrm{dist}(J(x), J(y)) \le \mathrm{dist}(x, y)$ for some
  constants $c > 0$ and $A \ge 1$.
- `Metric.exists_biHolder_embedding_of_finite`: bi-Lipschitz ($A = 1$) embedding into
  $(\mathbb{R}^N, d_\infty)$ ($N \ge 1$) for every finite metric space.
- `Metric.exists_biHolder_embedding_Icc_zero_one`: bi-Lipschitz ($A = 1$) embedding of
  $[0, 1] \subseteq \mathbb{R}$ into $(\mathbb{R}^3, d_\infty)$.
- `Metric.not_exists_biHolder_embedding_closedBall_lp_top`: obstruction showing that the closed
  unit ball of $\ell^\infty(\mathbb{N})$ admits no bi-Hölder embedding into any $\mathbb{R}^N$, so
  finite upper box-counting dimension cannot be dropped.
- `Metric.not_exists_biHolder_embedding_unitSquare_fin_one`: dimension obstruction showing that the
  unit square $[0, 1]^2$ ($\overline{\dim}_{\mathrm{B}}([0, 1]^2) = 2$) admits no bi-Hölder
  embedding into $\mathbb{R}^1$, showing that $N < \overline{\dim}_{\mathrm{B}}(X)$ fails (this
  tests the basic threshold $N \ge \overline{\dim}_{\mathrm{B}}(X)$ rather than the factor-of-$2$
  bound $N > 2\,\overline{\dim}_{\mathrm{B}}(X)$).

## Source correspondence

- C. Foias and E. J. Olson, *Finite fractal dimension and Hölder-Lipschitz parametrization*,
  Indiana Univ. Math. J. **45** (1996), no. 3, 603--616, Theorem 1.2.
- J. C. Robinson, *Dimensions, Embeddings, and Attractors*, Cambridge Tracts in Mathematics,
  vol. 186, Cambridge University Press, 2011, Theorem 9.16.
- A. Margaris and J. C. Robinson, *A sharp dimension estimate for the bi-Hölder embedding of
  compact metric spaces into Euclidean space*, Nonlinearity **32** (2019), no. 10, 3523--3547,
  Corollary 2.6.
-/

public section

open Set
open scoped ENNReal NNReal

namespace Metric

/-! ### Foias--Olson Bi-Hölder Embedding -/

section FoiasOlsonEmbedding

/-- Equally spaced grid point in $[-1, 1]$ with step size $2 / Q$. -/
private noncomputable def dyadicGrid (Q : ℕ) (m : Fin Q) : ℝ :=
  -1 + 2 * (m : ℝ) / (Q : ℝ)

private lemma dyadicGrid_mem_Icc {Q : ℕ} (m : Fin Q) :
    dyadicGrid Q m ∈ Set.Icc (-1 : ℝ) 1 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos m).ne')
  have hm_le : (m : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr m.isLt.le
  refine ⟨?_, ?_⟩
  · dsimp [dyadicGrid]
    linarith [div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) m.1)) hQ_pos.le]
  · dsimp [dyadicGrid]
    have hdiv : 2 * (m : ℝ) / (Q : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hQ_pos]
      linarith
    linarith

/-- At most $(\delta / c + 1 / Q) Q$ grid points in `Fin Q` fall into an open interval of radius
$\delta$ after scaling by $c > 0$ and shifting by $v$. -/
private lemma card_dyadicGrid_bad_le {Q : ℕ} (hQ : 0 < Q) (v c δ : ℝ)
    (hc : 0 < c) (hδ : 0 < δ) :
    (((Finset.univ : Finset (Fin Q)).filter fun m ↦ |v + c * dyadicGrid Q m| < δ).card : ℝ) ≤
      (δ / c + 1 / (Q : ℝ)) * (Q : ℝ) := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  set S : Finset (Fin Q) := Finset.univ.filter fun m ↦ |v + c * dyadicGrid Q m| < δ
  have hrhs : (δ / c + 1 / (Q : ℝ)) * (Q : ℝ) = δ / c * (Q : ℝ) + 1 := by
    field_simp [hQ_pos.ne']
  rw [hrhs]
  by_cases hS : S.Nonempty
  · let m₁ : Fin Q := S.min' hS
    let m₂ : Fin Q := S.max' hS
    have hm₁_mem : m₁ ∈ S := Finset.min'_mem S hS
    have hm₂_mem : m₂ ∈ S := Finset.max'_mem S hS
    have hm₁_le_m₂ : m₁.1 ≤ m₂.1 := Finset.min'_le S m₂ hm₂_mem
    have hcard_le : S.card ≤ m₂.1 + 1 - m₁.1 := by
      have hinj : Set.InjOn Fin.val (S : Set (Fin Q)) := fun _ _ _ _ h ↦ Fin.ext h
      have hmaps : Set.MapsTo Fin.val (S : Set (Fin Q))
          (Finset.Icc m₁.1 m₂.1 : Set ℕ) := fun m hm ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨Finset.min'_le S m hm, Finset.le_max' S m hm⟩
      simpa only [Nat.card_Icc] using Finset.card_le_card_of_injOn Fin.val hmaps hinj
    have hcard_real : (S.card : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) + 1 := by
      have hnat : (S.card : ℝ) ≤ ((m₂.1 + 1 - m₁.1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
      have hsub : ((m₂.1 + 1 - m₁.1 : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        ring
      linarith
    have h1 : |v + c * dyadicGrid Q m₁| < δ := (Finset.mem_filter.mp hm₁_mem).2
    have h2 : |v + c * dyadicGrid Q m₂| < δ := (Finset.mem_filter.mp hm₂_mem).2
    have hdiff_eq :
        (v + c * dyadicGrid Q m₂) - (v + c * dyadicGrid Q m₁) =
          c * (2 * ((m₂ : ℝ) - (m₁ : ℝ)) / (Q : ℝ)) := by
      dsimp [dyadicGrid]
      ring
    have hdiff_nonneg : 0 ≤ c * (2 * ((m₂ : ℝ) - (m₁ : ℝ)) / (Q : ℝ)) := by
      have hm_diff : (0 : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr hm₁_le_m₂)
      positivity
    have hdiff_lt : c * (2 * ((m₂ : ℝ) - (m₁ : ℝ)) / (Q : ℝ)) < 2 * δ := by
      calc
        c * (2 * ((m₂ : ℝ) - (m₁ : ℝ)) / (Q : ℝ))
            = |(v + c * dyadicGrid Q m₂) - (v + c * dyadicGrid Q m₁)| := by
                rw [hdiff_eq, abs_of_nonneg hdiff_nonneg]
        _ ≤ |v + c * dyadicGrid Q m₂| + |v + c * dyadicGrid Q m₁| := abs_sub _ _
        _ < δ + δ := add_lt_add h2 h1
        _ = 2 * δ := by ring
    have hgap_lt : (m₂ : ℝ) - (m₁ : ℝ) < δ / c * (Q : ℝ) := by
      have h2c_pos : 0 < 2 * c / (Q : ℝ) := by positivity
      have hrew : 2 * c / (Q : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) < 2 * δ := by
        linarith [show 2 * c / (Q : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) =
          c * (2 * ((m₂ : ℝ) - (m₁ : ℝ)) / (Q : ℝ)) by ring]
      have hdiv := (lt_div_iff₀' h2c_pos).mpr hrew
      have heq : 2 * δ / (2 * c / (Q : ℝ)) = δ / c * (Q : ℝ) := by
        field_simp [hc.ne', hQ_pos.ne']
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Product bound on the number of grid vectors in `(Fin Q)^N` whose scaled-and-shifted image lies
in the open $\ell^\infty$-ball of radius $\delta$. -/
private lemma card_pi_dyadicGrid_bad_le {N Q : ℕ} (hQ : 0 < Q) (v : Fin N → ℝ)
    (c δ r : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hr : δ / c + 1 / (Q : ℝ) ≤ r) :
    (((Finset.univ : Finset (Fin N → Fin Q)).filter
        fun y ↦ ∀ i : Fin N, |v i + c * dyadicGrid Q (y i)| < δ).card : ℝ) ≤
      r ^ N * (Fintype.card (Fin N → Fin Q) : ℝ) := by
  classical
  let S : Fin N → Finset (Fin Q) := fun i ↦
    Finset.univ.filter fun m ↦ |v i + c * dyadicGrid Q m| < δ
  have hfilter :
      (Finset.univ.filter fun y : Fin N → Fin Q ↦
        ∀ i : Fin N, |v i + c * dyadicGrid Q (y i)| < δ) = Fintype.piFinset S := by
    ext y
    simp [S, Fintype.mem_piFinset]
  rw [hfilter, Fintype.card_piFinset, Nat.cast_prod]
  have hr_nonneg : 0 ≤ r := le_trans (by positivity) hr
  have hQ_nonneg : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  calc
    ∏ i : Fin N, ((S i).card : ℝ)
        ≤ ∏ _i : Fin N, (r * (Q : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
            exact (card_dyadicGrid_bad_le hQ (v i) c δ hc hδ).trans
              (mul_le_mul_of_nonneg_right hr hQ_nonneg)
    _ = (r * (Q : ℝ)) ^ N := by simp
    _ = r ^ N * (Q : ℝ) ^ N := mul_pow r (Q : ℝ) N
    _ = r ^ N * (Fintype.card (Fin N → Fin Q) : ℝ) := by
          simp [Fintype.card_pi, Fintype.card_fin]

/-- Finite Fubini bound: if every fiber along an equivalence `γ ≃ α × β` has bad fraction at most
`p`, then the total bad fraction on `γ` is at most `p`. -/
private lemma card_filter_le_of_equiv_prod {α β γ : Type*} [Fintype α] [Finite β] [Fintype γ]
    (e : γ ≃ α × β) (P : γ → Prop) [DecidablePred P] (p : ℝ)
    (hfiber : ∀ b : β,
      (((Finset.univ : Finset α).filter fun a ↦ P (e.symm (a, b))).card : ℝ) ≤
        p * (Fintype.card α : ℝ)) :
    (((Finset.univ : Finset γ).filter P).card : ℝ) ≤ p * (Fintype.card γ : ℝ) := by
  classical
  let _ := Fintype.ofFinite β
  have hsum_eq :
      (((Finset.univ : Finset γ).filter P).card : ℝ) =
        ∑ b : β, (((Finset.univ : Finset α).filter fun a ↦ P (e.symm (a, b))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Fintype.sum_equiv e _ (fun x : α × β ↦ if P (e.symm x) then (1 : ℝ) else 0)
      (fun g ↦ by simp)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hsum_eq]
  calc
    ∑ b : β, (((Finset.univ : Finset α).filter fun a ↦ P (e.symm (a, b))).card : ℝ)
        ≤ ∑ _b : β, p * (Fintype.card α : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ hfiber b
    _ = (Fintype.card β : ℝ) * (p * (Fintype.card α : ℝ)) := by simp
    _ = p * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring
    _ = p * (Fintype.card γ : ℝ) := by
          rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]

/-- $1$-Lipschitz tent function $\varphi_\varepsilon(p, x) = \max(0, 2\varepsilon - d(x, p))$. -/
private def dyadicBump {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (p x : X) : ℝ :=
  max 0 (2 * ε - dist x p)

private lemma dyadicBump_nonneg {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (p x : X) :
    0 ≤ dyadicBump ε p x :=
  le_max_left _ _

private lemma dyadicBump_le {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 ≤ ε) (p x : X) :
    dyadicBump ε p x ≤ 2 * ε :=
  max_le (by linarith) (by linarith [dist_nonneg (x := x) (y := p)])

private lemma abs_dyadicBump_sub_le {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (p x y : X) :
    |dyadicBump ε p x - dyadicBump ε p y| ≤ dist x y := by
  have h1 : |max (0 : ℝ) (2 * ε - dist x p) - max 0 (2 * ε - dist y p)| ≤
      |(2 * ε - dist x p) - (2 * ε - dist y p)| := by
    rw [max_comm (0 : ℝ) (2 * ε - dist x p), max_comm (0 : ℝ) (2 * ε - dist y p)]
    exact abs_max_sub_max_le_abs (2 * ε - dist x p) (2 * ε - dist y p) 0
  have h2 : |(2 * ε - dist x p) - (2 * ε - dist y p)| = |dist x p - dist y p| := by
    rw [show (2 * ε - dist x p) - (2 * ε - dist y p) = -(dist x p - dist y p) by ring, abs_neg]
  exact (h1.trans_eq h2).trans (abs_dist_sub_le x y p)

private lemma dyadicBump_sub_ge {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {p u v : X}
    (hup : dist u p ≤ ε) (huv : 3 * ε ≤ dist u v) :
    ε ≤ dyadicBump ε p u - dyadicBump ε p v := by
  have hu : ε ≤ dyadicBump ε p u :=
    le_trans (by linarith) (le_max_right 0 (2 * ε - dist u p))
  have hvp : 2 * ε ≤ dist v p := by
    have htri := dist_triangle u p v
    rw [dist_comm p v] at htri
    linarith
  have hv : dyadicBump ε p v = 0 := max_eq_left (by linarith)
  linarith

/-- Every distance $d \in (0, D]$ with $D \ge 8$ lies in $[4 \cdot 2^{-k}, D \cdot 2^{-k}]$ for
some dyadic scale $k \in \mathbb{N}$. -/
private lemma exists_dyadic_scale {D d : ℝ} (hD : 8 ≤ D) (hd0 : 0 < d) (hdD : d ≤ D) :
    ∃ k : ℕ, 4 * ((2 : ℝ) ^ k)⁻¹ ≤ d ∧ d ≤ D * ((2 : ℝ) ^ k)⁻¹ := by
  classical
  by_cases h4 : 4 ≤ d
  · exact ⟨0, by simpa using h4, by simpa using hdD⟩
  · push Not at h4
    have hex : ∃ k : ℕ, 4 * ((2 : ℝ) ^ k)⁻¹ ≤ d := by
      obtain ⟨n, hn⟩ := exists_nat_gt (4 / d)
      refine ⟨n, ?_⟩
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h4d_lt : 4 / d < (2 : ℝ) ^ n := hn.trans hn_lt
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hmul : 4 < (2 : ℝ) ^ n * d := (div_lt_iff₀ hd0).mp h4d_lt
      rw [mul_inv_le_iff₀ hpow_pos]
      linarith
    let k : ℕ := Nat.find hex
    have hk : 4 * ((2 : ℝ) ^ k)⁻¹ ≤ d := Nat.find_spec hex
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0] at hk
      norm_num at hk
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hm : ¬ (4 * ((2 : ℝ) ^ m)⁻¹ ≤ d) :=
      Nat.find_min hex (show m < Nat.find hex by omega)
    push Not at hm
    refine ⟨m + 1, by rw [hm_eq] at hk; exact hk, ?_⟩
    have heq : 4 * ((2 : ℝ) ^ m)⁻¹ = 8 * ((2 : ℝ) ^ (m + 1))⁻¹ := by
      rw [pow_succ, mul_inv]
      ring
    have hpow_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by positivity
    calc
      d ≤ 4 * ((2 : ℝ) ^ m)⁻¹ := hm.le
      _ = 8 * ((2 : ℝ) ^ (m + 1))⁻¹ := heq
      _ ≤ D * ((2 : ℝ) ^ (m + 1))⁻¹ := mul_le_mul_of_nonneg_right hD hpow_nonneg

/-- Extract an indexed finite $\varepsilon$-net of cardinality at most $C \varepsilon^{-s}$ from
`Metric.HasBoxScaling`. -/
private lemma exists_finite_cover_of_hasBoxScaling {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {C s ε : ℝ≥0} (hCs : HasBoxScaling C s (Set.univ : Set X)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (m : ℕ) (pts : Fin m → X), 0 < m ∧
      (m : ℝ) ≤ (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) ∧
      ∀ x : X, ∃ p : Fin m, dist x (pts p) ≤ (ε : ℝ) := by
  classical
  have hbound := hCs.2 hε0 hε1
  have hne_top : coveringNumber ε (Set.univ : Set X) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.toENNReal_top] at hbound
    exact ENNReal.coe_ne_top (top_le_iff.mp hbound)
  have hfin : (minimalCover ε (Set.univ : Set X)).Finite := finite_minimalCover
  let F : Finset X := hfin.toFinset
  have hF_encard : (F.card : ℕ∞) = coveringNumber ε (Set.univ : Set X) := by
    rw [← hfin.encard_eq_coe_toFinset_card, encard_minimalCover hne_top]
  have hpos_cov : 0 < coveringNumber ε (Set.univ : Set X) :=
    coveringNumber_pos_iff.mpr Set.univ_nonempty
  have hm_pos : 0 < F.card := by
    rw [← hF_encard] at hpos_cov
    exact_mod_cast hpos_cov
  have hm_le : (F.card : ℝ) ≤ (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) := by
    have h1 : ((F.card : ℝ≥0) : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := by
      have hcast : ((F.card : ℝ≥0) : ℝ≥0∞) = (coveringNumber ε (Set.univ : Set X) : ℝ≥0∞) := by
        rw [← hF_encard, ENat.toENNReal_coe, ENNReal.coe_natCast]
      exact hcast.trans_le hbound
    have h2 : (F.card : ℝ≥0) ≤ C * ε⁻¹ ^ (s : ℝ) := ENNReal.coe_le_coe.mp h1
    have h3 : ((F.card : ℝ≥0) : ℝ) ≤ ((C * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h2
    simpa only [NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv] using h3
  let e : F ≃ Fin F.card := F.equivFin
  refine ⟨F.card, fun p ↦ (e.symm p).1, hm_pos, hm_le, fun x ↦ ?_⟩
  have hcov : IsCover ε (Set.univ : Set X) (minimalCover ε (Set.univ : Set X)) :=
    isCover_minimalCover hne_top
  rcases mem_iUnion₂.mp (hcov.subset_iUnion_closedBall (Set.mem_univ x)) with ⟨y, hy, hxy⟩
  have hyF : y ∈ F := hfin.mem_toFinset.mpr hy
  refine ⟨e ⟨y, hyF⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using Metric.mem_closedBall.mp hxy

/-- Core Foias--Olson embedding construction from explicit $(C, s)$-box scaling with
$2s < N$ and $C \ge 1$ on a nonempty metric space. -/
private lemma exists_biHolder_embedding_of_hasBoxScaling
    {X : Type*} [MetricSpace X] [Nonempty X] {N : ℕ} {C s : ℝ≥0}
    (hN : 2 * (s : ℝ) < (N : ℝ)) (hC1 : 1 ≤ (C : ℝ))
    (hCs : HasBoxScaling C s (Set.univ : Set X)) :
    ∃ (J : X → Fin N → ℝ) (c A : ℝ), 0 < c ∧ 1 ≤ A ∧
      ∀ x y : X, c * dist x y ^ A ≤ dist (J x) (J y) ∧ dist (J x) (J y) ≤ dist x y := by
  classical
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le zero_lt_one hC1
  have hγ_pos : 0 < (N : ℝ) - 2 * (s : ℝ) := sub_pos.mpr hN
  set γ : ℝ := (N : ℝ) - 2 * (s : ℝ)
  set A : ℝ := max 1 (((N : ℝ) * ((s : ℝ) + 2) + 1) / γ)
  have hA_one : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_one
  have hA_exp : (N : ℝ) * ((s : ℝ) + 2) + 1 ≤ A * γ := by
    have hle : ((N : ℝ) * ((s : ℝ) + 2) + 1) / γ ≤ A := le_max_right _ _
    exact (div_le_iff₀ hγ_pos).mp hle
  set M : ℝ := (C : ℝ) ^ 2 * (4 : ℝ) ^ (2 * (s : ℝ)) * (4 * (C : ℝ)) ^ N
  have hM_pos : 0 < M := by positivity
  set c₀ : ℝ := min 2 ((2 * M) ^ (-(γ⁻¹)))
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_two (Real.rpow_pos_of_pos (by positivity) _)
  have hc₀_le_two : c₀ ≤ 2 := min_le_left _ _
  have hc₀_bound : 2 * M * c₀ ^ γ ≤ 1 := by
    have h1 : c₀ ^ γ ≤ ((2 * M) ^ (-(γ⁻¹))) ^ γ :=
      Real.rpow_le_rpow hc₀_pos.le (min_le_right _ _) hγ_pos.le
    have h2 : ((2 * M) ^ (-(γ⁻¹))) ^ γ = (2 * M)⁻¹ := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * M),
        neg_mul, inv_mul_cancel₀ hγ_pos.ne', Real.rpow_neg_one]
    rw [h2] at h1
    calc
      2 * M * c₀ ^ γ ≤ 2 * M * (2 * M)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  -- Dyadic scales `ε k = 2⁻ᵏ` and fine net scales `δ k = c₀ * ε k ^ A`, `ρ k = δ k / 4`.
  let ε : ℕ → ℝ≥0 := fun k ↦ ((2 : ℝ≥0) ^ k)⁻¹
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ inv_pos.mpr (pow_pos zero_lt_two k)
  have hε_le_one : ∀ k : ℕ, ε k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))
  have hε_coe : ∀ k : ℕ, ((ε k : ℝ≥0) : ℝ) = ((2 : ℝ) ^ k)⁻¹ := fun k ↦ by
    simp [ε]
  let δ : ℕ → ℝ := fun k ↦ c₀ * ((ε k : ℝ≥0) : ℝ) ^ A
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦
    mul_pos hc₀_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (hε_pos k)) A)
  let ρ : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (δ k / 4)
  have hρ_coe : ∀ k : ℕ, ((ρ k : ℝ≥0) : ℝ) = δ k / 4 := fun k ↦
    Real.coe_toNNReal _ (by linarith [hδ_pos k])
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k ↦ by
    rw [← NNReal.coe_pos, hρ_coe]
    linarith [hδ_pos k]
  have h2ρ_le_ε : ∀ k : ℕ, 2 * ((ρ k : ℝ≥0) : ℝ) ≤ ((ε k : ℝ≥0) : ℝ) := fun k ↦ by
    rw [hρ_coe]
    have hpow_le : ((ε k : ℝ≥0) : ℝ) ^ A ≤ ((ε k : ℝ≥0) : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr (hε_pos k))
        (NNReal.coe_le_coe.mpr (hε_le_one k)) hA_one
      simpa only [Real.rpow_one] using h
    dsimp [δ]
    nlinarith [Real.rpow_nonneg (ε k).coe_nonneg A]
  have hρ_le_one : ∀ k : ℕ, ρ k ≤ 1 := fun k ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_one]
    have hε1 : ((ε k : ℝ≥0) : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (hε_le_one k)
    linarith [h2ρ_le_ε k, (ρ k).coe_nonneg]
  -- Extract coarse nets `F_k` at scale `ε k` and fine nets `G_k` at scale `ρ k`.
  have hF_ex : ∀ k : ℕ, ∃ (m : ℕ) (pts : Fin m → X), 0 < m ∧
      (m : ℝ) ≤ (C : ℝ) * ((ε k : ℝ≥0) : ℝ)⁻¹ ^ (s : ℝ) ∧
      ∀ x : X, ∃ p : Fin m, dist x (pts p) ≤ ((ε k : ℝ≥0) : ℝ) :=
    fun k ↦ exists_finite_cover_of_hasBoxScaling hCs (hε_pos k) (hε_le_one k)
  choose m pts hm_pos hm_le hpts_cov using hF_ex
  have hG_ex : ∀ k : ℕ, ∃ (g : ℕ) (gPts : Fin g → X), 0 < g ∧
      (g : ℝ) ≤ (C : ℝ) * ((ρ k : ℝ≥0) : ℝ)⁻¹ ^ (s : ℝ) ∧
      ∀ x : X, ∃ u : Fin g, dist x (gPts u) ≤ ((ρ k : ℝ≥0) : ℝ) :=
    fun k ↦ exists_finite_cover_of_hasBoxScaling hCs (hρ_pos k) (hρ_le_one k)
  choose gCard gPts _hg_pos hg_le hg_cov using hG_ex
  -- Weights `w k = 2^(-(k+1)) / m k` and discrete grid sizes `Q k`.
  let w : ℕ → ℝ := fun k ↦ ((1 : ℝ) / 2) ^ (k + 1) / (m k : ℝ)
  have hw_pos : ∀ k : ℕ, 0 < w k := fun k ↦
    div_pos (by positivity) (Nat.cast_pos.mpr (hm_pos k))
  have hwm : ∀ k : ℕ, w k * (m k : ℝ) = ((1 : ℝ) / 2) ^ (k + 1) := fun k ↦
    div_mul_cancel₀ _ (Nat.cast_pos.mpr (hm_pos k)).ne'
  have hwε_ge : ∀ k : ℕ,
      (2 * (C : ℝ))⁻¹ * ((2 : ℝ) ^ k) ^ (-((s : ℝ) + 2)) ≤ w k * ((ε k : ℝ≥0) : ℝ) := fun k ↦ by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hm_pos_r : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (hm_pos k)
    have hm_le' : (m k : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ k) ^ (s : ℝ) := by
      simpa only [hε_coe, inv_inv] using hm_le k
    have h1 : w k * ((ε k : ℝ≥0) : ℝ) =
        ((2 : ℝ) * (m k : ℝ) * ((2 : ℝ) ^ k) ^ (2 : ℝ))⁻¹ := by
      dsimp [w]
      rw [hε_coe, Real.rpow_two, pow_succ, one_div, inv_pow]
      field_simp [h2k_pos.ne', hm_pos_r.ne']
    have h2 : (2 * (C : ℝ))⁻¹ * ((2 : ℝ) ^ k) ^ (-((s : ℝ) + 2)) =
        (2 * ((C : ℝ) * ((2 : ℝ) ^ k) ^ (s : ℝ)) * ((2 : ℝ) ^ k) ^ (2 : ℝ))⁻¹ := by
      rw [Real.rpow_neg h2k_pos.le, Real.rpow_add h2k_pos]
      field_simp [h2k_pos.ne', hC_pos.ne']
    rw [h1, h2]
    refine inv_anti₀ (by positivity) ?_
    have hmul : 2 * (m k : ℝ) ≤ 2 * ((C : ℝ) * ((2 : ℝ) ^ k) ^ (s : ℝ)) := by linarith
    exact mul_le_mul_of_nonneg_right hmul (by positivity)
  let Q : ℕ → ℕ := fun k ↦ Nat.ceil (w k * ((ε k : ℝ≥0) : ℝ) / δ k) + 1
  have hQ_pos : ∀ k : ℕ, 0 < Q k := fun k ↦ Nat.succ_pos _
  have hQ_inv_le : ∀ k : ℕ,
      1 / (Q k : ℝ) ≤ δ k / (w k * ((ε k : ℝ≥0) : ℝ)) := fun k ↦ by
    have hwε_pos : 0 < w k * ((ε k : ℝ≥0) : ℝ) :=
      mul_pos (hw_pos k) (NNReal.coe_pos.mpr (hε_pos k))
    have hceil : w k * ((ε k : ℝ≥0) : ℝ) / δ k ≤ (Q k : ℝ) := by
      have h1 : w k * ((ε k : ℝ≥0) : ℝ) / δ k ≤ (Nat.ceil (w k * ((ε k : ℝ≥0) : ℝ) / δ k) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (w k * ((ε k : ℝ≥0) : ℝ) / δ k) : ℝ) ≤ (Q k : ℝ) := by
        dsimp [Q]; push_cast; linarith
      exact h1.trans h2
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hQ_pos k)) hwε_pos, one_mul]
    linarith [(div_le_iff₀ (hδ_pos k)).mp hceil]
  -- Per-scale union-bound estimate: `gCard k ^ 2 * (2 * δ k / (w k * ε k)) ^ N ≤ M * c₀^γ * 2⁻ᵏ`.
  have hscale_bound : ∀ k : ℕ,
      (gCard k : ℝ) ^ 2 * (2 * δ k / (w k * ((ε k : ℝ≥0) : ℝ))) ^ N ≤
        M * c₀ ^ γ * ((1 : ℝ) / 2) ^ k := fun k ↦ by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hwε_pos : 0 < w k * ((ε k : ℝ≥0) : ℝ) :=
      mul_pos (hw_pos k) (NNReal.coe_pos.mpr (hε_pos k))
    have hg_bound : (gCard k : ℝ) ^ 2 ≤
        (C : ℝ) ^ 2 * (4 : ℝ) ^ (2 * (s : ℝ)) * c₀ ^ (-(2 * (s : ℝ))) *
          ((2 : ℝ) ^ k) ^ (2 * A * (s : ℝ)) := by
      have hρ_inv : ((ρ k : ℝ≥0) : ℝ)⁻¹ = 4 * c₀⁻¹ * ((2 : ℝ) ^ k) ^ A := by
        rw [hρ_coe]
        dsimp [δ]
        rw [hε_coe, Real.inv_rpow h2k_pos.le]
        field_simp [hc₀_pos.ne', (Real.rpow_pos_of_pos h2k_pos A).ne']
      have hg1 : (gCard k : ℝ) ≤
          (C : ℝ) * ((4 : ℝ) ^ (s : ℝ) * c₀ ^ (-(s : ℝ)) * ((2 : ℝ) ^ k) ^ (A * (s : ℝ))) := by
        have hstep := hg_le k
        rw [hρ_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hc₀_pos.le, ← Real.rpow_neg hc₀_pos.le,
          ← Real.rpow_mul h2k_pos.le] at hstep
        exact hstep
      have hsq : (gCard k : ℝ) ^ 2 ≤
          ((C : ℝ) * ((4 : ℝ) ^ (s : ℝ) * c₀ ^ (-(s : ℝ)) * ((2 : ℝ) ^ k) ^ (A * (s : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hg1 2
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast ((4 : ℝ) ^ (s : ℝ)) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (c₀ ^ (-(s : ℝ))) 2, ← Real.rpow_mul hc₀_pos.le,
        ← Real.rpow_natCast (((2 : ℝ) ^ k) ^ (A * (s : ℝ))) 2, ← Real.rpow_mul h2k_pos.le]
      push_cast
      ring_nf
    have hfrac_bound : (2 * δ k / (w k * ((ε k : ℝ≥0) : ℝ))) ^ N ≤
        (4 * (C : ℝ)) ^ N * c₀ ^ (N : ℝ) *
          ((2 : ℝ) ^ k) ^ ((N : ℝ) * ((s : ℝ) + 2) - (N : ℝ) * A) := by
      have hfrac1 : 2 * δ k / (w k * ((ε k : ℝ≥0) : ℝ)) ≤
          4 * (C : ℝ) * c₀ * ((2 : ℝ) ^ k) ^ (((s : ℝ) + 2) - A) := by
        have hnum_nonneg : 0 ≤ 2 * δ k := by linarith [hδ_pos k]
        have hlow_pos : 0 < (2 * (C : ℝ))⁻¹ * ((2 : ℝ) ^ k) ^ (-((s : ℝ) + 2)) := by positivity
        have hdiv := div_le_div_of_nonneg_left hnum_nonneg hlow_pos (hwε_ge k)
        refine hdiv.trans_eq ?_
        dsimp [δ]
        rw [hε_coe, Real.inv_rpow h2k_pos.le, Real.rpow_neg h2k_pos.le,
          Real.rpow_sub h2k_pos]
        field_simp [hC_pos.ne', (Real.rpow_pos_of_pos h2k_pos _).ne']
        ring
      have hpow := pow_le_pow_left₀ (by positivity) hfrac1 N
      refine hpow.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast c₀ N,
        ← Real.rpow_natCast (((2 : ℝ) ^ k) ^ (((s : ℝ) + 2) - A)) N,
        ← Real.rpow_mul h2k_pos.le]
      ring_nf
    have hprod := mul_le_mul hg_bound hfrac_bound (by positivity) (by positivity)
    refine hprod.trans ?_
    have hc₀_combine : c₀ ^ (-(2 * (s : ℝ))) * c₀ ^ (N : ℝ) = c₀ ^ γ := by
      rw [← Real.rpow_add hc₀_pos]
      congr 1
      dsimp [γ]
      ring
    have h2k_combine :
        ((2 : ℝ) ^ k) ^ (2 * A * (s : ℝ)) *
            ((2 : ℝ) ^ k) ^ ((N : ℝ) * ((s : ℝ) + 2) - (N : ℝ) * A) =
          ((2 : ℝ) ^ k) ^ ((N : ℝ) * ((s : ℝ) + 2) - A * γ) := by
      rw [← Real.rpow_add h2k_pos]
      congr 1
      dsimp [γ]
      ring
    have h2k_le :
        ((2 : ℝ) ^ k) ^ ((N : ℝ) * ((s : ℝ) + 2) - A * γ) ≤ ((1 : ℝ) / 2) ^ k := by
      have hexp : (N : ℝ) * ((s : ℝ) + 2) - A * γ ≤ -1 := by linarith
      calc
        ((2 : ℝ) ^ k) ^ ((N : ℝ) * ((s : ℝ) + 2) - A * γ)
            ≤ ((2 : ℝ) ^ k) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2k_ge_one hexp
        _ = ((1 : ℝ) / 2) ^ k := by
              rw [Real.rpow_neg_one, one_div, inv_pow]
    have hrearr :
        (C : ℝ) ^ 2 * (4 : ℝ) ^ (2 * (s : ℝ)) * c₀ ^ (-(2 * (s : ℝ))) *
            ((2 : ℝ) ^ k) ^ (2 * A * (s : ℝ)) *
          ((4 * (C : ℝ)) ^ N * c₀ ^ (N : ℝ) *
            ((2 : ℝ) ^ k) ^ ((N : ℝ) * ((s : ℝ) + 2) - (N : ℝ) * A)) =
        M * c₀ ^ γ * ((2 : ℝ) ^ k) ^ ((N : ℝ) * ((s : ℝ) + 2) - A * γ) := by
      calc
        _ = ((C : ℝ) ^ 2 * (4 : ℝ) ^ (2 * (s : ℝ)) * (4 * (C : ℝ)) ^ N) *
              (c₀ ^ (-(2 * (s : ℝ))) * c₀ ^ (N : ℝ)) *
              (((2 : ℝ) ^ k) ^ (2 * A * (s : ℝ)) *
                ((2 : ℝ) ^ k) ^ ((N : ℝ) * ((s : ℝ) + 2) - (N : ℝ) * A)) := by ring
        _ = M * c₀ ^ γ * ((2 : ℝ) ^ k) ^ ((N : ℝ) * ((s : ℝ) + 2) - A * γ) := by
              rw [hc₀_combine, h2k_combine]
    rw [hrearr]
    exact mul_le_mul_of_nonneg_left h2k_le (by positivity)
  -- Compact parameter space `Ω` of all dyadic coefficients in `[-1, 1]`.
  let Ω := ∀ k : ℕ, Fin (m k) → Fin N → Set.Icc (-1 : ℝ) 1
  let term (a : Ω) (k : ℕ) (x : X) (i : Fin N) : ℝ :=
    w k * ∑ p : Fin (m k), (a k p i : ℝ) * dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x
  have hterm_abs : ∀ a k x i, |term a k x i| ≤ ((1 : ℝ) / 2) ^ k := fun a k x i ↦ by
    dsimp [term]
    rw [abs_mul, abs_of_pos (hw_pos k)]
    have hsum_le :
        |∑ p : Fin (m k), (a k p i : ℝ) * dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x| ≤
          (m k : ℝ) * (2 * ((ε k : ℝ≥0) : ℝ)) := by
      calc
        |∑ p : Fin (m k), (a k p i : ℝ) * dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x|
            ≤ ∑ p : Fin (m k),
                |(a k p i : ℝ) * dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin (m k), (2 * ((ε k : ℝ≥0) : ℝ)) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (dyadicBump_nonneg _ _ _)]
              have ha_le : |(a k p i : ℝ)| ≤ 1 := abs_le.mpr (a k p i).2
              have hb_le : dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x ≤
                  2 * ((ε k : ℝ≥0) : ℝ) := dyadicBump_le (ε k).coe_nonneg _ _
              calc
                |(a k p i : ℝ)| * dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x
                    ≤ 1 * (2 * ((ε k : ℝ≥0) : ℝ)) :=
                      mul_le_mul ha_le hb_le (dyadicBump_nonneg _ _ _) zero_le_one
                _ = 2 * ((ε k : ℝ≥0) : ℝ) := one_mul _
        _ = (m k : ℝ) * (2 * ((ε k : ℝ≥0) : ℝ)) := by simp
    calc
      w k * |∑ p : Fin (m k), (a k p i : ℝ) * dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x|
          ≤ w k * ((m k : ℝ) * (2 * ((ε k : ℝ≥0) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (hw_pos k).le
      _ = (w k * (m k : ℝ)) * (2 * ((ε k : ℝ≥0) : ℝ)) := by ring
      _ = ((1 : ℝ) / 2) ^ (k + 1) * (2 * ((ε k : ℝ≥0) : ℝ)) := by rw [hwm k]
      _ ≤ ((1 : ℝ) / 2) ^ (k + 1) * 2 := by
            have hε1 : ((ε k : ℝ≥0) : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (hε_le_one k)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((1 : ℝ) / 2) ^ k := by rw [pow_succ]; ring
  have hterm_summable : ∀ a x i, Summable fun k ↦ term a k x i := fun a x i ↦
    Summable.of_norm_bounded summable_geometric_two fun k ↦ by
      simpa only [Real.norm_eq_abs] using hterm_abs a k x i
  let J (a : Ω) (x : X) (i : Fin N) : ℝ := ∑' k : ℕ, term a k x i
  -- Every `a ∈ Ω` produces a 1-Lipschitz map `J a : X → Fin N → ℝ`.
  have hJ_lip : ∀ a : Ω, ∀ x y : X, dist (J a x) (J a y) ≤ dist x y := fun a x y ↦ by
    refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
    rw [Real.dist_eq]
    have hsub_eq : J a x i - J a y i = ∑' k : ℕ, (term a k x i - term a k y i) :=
      ((hterm_summable a x i).tsum_sub (hterm_summable a y i)).symm
    have hdiff_le : ∀ k : ℕ,
        |term a k x i - term a k y i| ≤ ((1 : ℝ) / 2) ^ (k + 1) * dist x y := fun k ↦ by
      have hrew : term a k x i - term a k y i =
          w k * ∑ p : Fin (m k), (a k p i : ℝ) *
            (dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x -
              dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) y) := by
        dsimp [term]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hrew, abs_mul, abs_of_pos (hw_pos k)]
      have hsum_le :
          |∑ p : Fin (m k), (a k p i : ℝ) *
              (dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x -
                dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) y)| ≤
            (m k : ℝ) * dist x y := by
        calc
          _ ≤ ∑ p : Fin (m k), |(a k p i : ℝ) *
                (dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x -
                  dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) y)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Fin (m k), dist x y := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                rw [abs_mul]
                calc
                  |(a k p i : ℝ)| * |dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x -
                      dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) y|
                      ≤ 1 * dist x y :=
                        mul_le_mul (abs_le.mpr (a k p i).2)
                          (abs_dyadicBump_sub_le _ _ _ _) (abs_nonneg _) zero_le_one
                  _ = dist x y := one_mul _
          _ = (m k : ℝ) * dist x y := by simp
      calc
        w k * |∑ p : Fin (m k), (a k p i : ℝ) *
            (dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x -
              dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) y)|
            ≤ w k * ((m k : ℝ) * dist x y) :=
              mul_le_mul_of_nonneg_left hsum_le (hw_pos k).le
        _ = (w k * (m k : ℝ)) * dist x y := by ring
        _ = ((1 : ℝ) / 2) ^ (k + 1) * dist x y := by rw [hwm k]
    have hsum_maj : Summable fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 1) * dist x y := by
      have h1 : Summable fun k : ℕ ↦ ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ k * dist x y :=
        (summable_geometric_two.mul_left ((1 : ℝ) / 2)).mul_right (dist x y)
      exact h1.congr fun k ↦ by rw [pow_succ']
    have hsum_val : (∑' k : ℕ, ((1 : ℝ) / 2) ^ (k + 1) * dist x y) = dist x y := by
      have h1 : (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 1) * dist x y) =
          fun k : ℕ ↦ ((1 : ℝ) / 2 * dist x y) * ((1 : ℝ) / 2) ^ k := by
        ext k; rw [pow_succ']; ring
      rw [h1, tsum_mul_left, tsum_geometric_two]
      ring
    rw [hsub_eq]
    have hdiff_summable : Summable fun k : ℕ ↦ |term a k x i - term a k y i| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdiff_le hsum_maj
    have hdiff_norm : Summable fun k : ℕ ↦ ‖term a k x i - term a k y i‖ := by
      simpa only [Real.norm_eq_abs] using hdiff_summable
    calc
      |∑' k : ℕ, (term a k x i - term a k y i)|
          ≤ ∑' k : ℕ, |term a k x i - term a k y i| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff_norm
      _ ≤ ∑' k : ℕ, ((1 : ℝ) / 2) ^ (k + 1) * dist x y :=
            Summable.tsum_le_tsum hdiff_le hdiff_summable hsum_maj
      _ = dist x y := hsum_val
  -- Continuity of `a ↦ J a x` on the compact product space `Ω`.
  have hJ_cont : ∀ x : X, Continuous fun a : Ω ↦ J a x := fun x ↦ by
    refine continuous_pi fun i ↦ ?_
    refine continuous_tsum (u := fun k ↦ ((1 : ℝ) / 2) ^ k) (fun k ↦ ?_)
      summable_geometric_two (fun k a ↦ by simpa only [Real.norm_eq_abs] using hterm_abs a k x i)
    refine continuous_const.mul ?_
    have hterm_cont : ∀ p : Fin (m k),
        Continuous fun a : Ω ↦
          (a k p i : ℝ) * dyadicBump ((ε k : ℝ≥0) : ℝ) (pts k p) x := fun p ↦ by
      have h1 : Continuous fun a : Ω ↦ a k := continuous_apply k
      have h2 : Continuous fun a : Ω ↦ a k p := (continuous_apply p).comp h1
      have h3 : Continuous fun a : Ω ↦ a k p i := (continuous_apply i).comp h2
      exact (continuous_subtype_val.comp h3).mul continuous_const
    refine Finset.induction_on (Finset.univ : Finset (Fin (m k)))
      (by simpa using continuous_const) fun p s hp hs ↦ ?_
    simp_rw [Finset.sum_insert hp]
    exact (hterm_cont p).add hs
  -- Good sets `E k ⊆ Ω` at each scale `k`.
  let E : ℕ → Set Ω := fun k ↦
    {a : Ω | ∀ u v : Fin (gCard k),
      3 * ((ε k : ℝ≥0) : ℝ) ≤ dist (gPts k u) (gPts k v) →
        δ k ≤ dist (J a (gPts k u)) (J a (gPts k v))}
  have hE_closed : ∀ k : ℕ, IsClosed (E k) := fun k ↦ by
    have hE_eq : E k = ⋂ (u : Fin (gCard k)) (v : Fin (gCard k))
        (_ : 3 * ((ε k : ℝ≥0) : ℝ) ≤ dist (gPts k u) (gPts k v)),
        {a : Ω | δ k ≤ dist (J a (gPts k u)) (J a (gPts k v))} := by
      ext a
      simp [E]
    rw [hE_eq]
    refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le continuous_const ((hJ_cont (gPts k u)).dist (hJ_cont (gPts k v)))
  -- Finite-truncation existence: for every `K : ℕ`, there exists `a ∈ ⋂ k ≤ K, E k`.
  have hfin_nonempty : ∀ K : ℕ, ∃ a : Ω, ∀ k ≤ K, a ∈ E k := fun K ↦ by
    let Grid := ∀ j : Fin (K + 1), Fin (m j.1) → Fin N → Fin (Q j.1)
    let embed (g : Grid) : Ω := fun k p i ↦
      if hk : k ≤ K then
        ⟨dyadicGrid (Q k) (g ⟨k, Nat.lt_succ_of_le hk⟩ p i), dyadicGrid_mem_Icc _⟩
      else
        ⟨0, by norm_num⟩
    have hJ_embed : ∀ (g : Grid) (x : X) (i : Fin N),
        J (embed g) x i = ∑ j : Fin (K + 1), term (embed g) j.1 x i := fun g x i ↦ by
      dsimp [J]
      rw [tsum_eq_sum (s := Finset.range (K + 1))]
      · rw [Fin.sum_univ_eq_sum_range (fun k ↦ term (embed g) k x i) (K + 1)]
      · intro k hk
        have hnot : ¬ k ≤ K := by
          simp only [Finset.mem_range, not_lt] at hk
          omega
        simp [term, embed, hnot]
    let badPair (k : Fin (K + 1)) (u v : Fin (gCard k.1)) : Finset Grid :=
      Finset.univ.filter fun g ↦
        3 * ((ε k.1 : ℝ≥0) : ℝ) ≤ dist (gPts k.1 u) (gPts k.1 v) ∧
          dist (J (embed g) (gPts k.1 u)) (J (embed g) (gPts k.1 v)) < δ k.1
    have hbad_pair_le : ∀ (k : Fin (K + 1)) (u v : Fin (gCard k.1)),
        ((badPair k u v).card : ℝ) ≤
          (2 * δ k.1 / (w k.1 * ((ε k.1 : ℝ≥0) : ℝ))) ^ N * (Fintype.card Grid : ℝ) := by
      intro k u v
      by_cases huv : 3 * ((ε k.1 : ℝ≥0) : ℝ) ≤ dist (gPts k.1 u) (gPts k.1 v)
      · obtain ⟨p₀, hp₀⟩ := hpts_cov k.1 (gPts k.1 u)
        let e₁ := Equiv.piSplitAt k (fun j : Fin (K + 1) ↦ Fin (m j.1) → Fin N → Fin (Q j.1))
        let e₂ := Equiv.piSplitAt p₀ (fun _ : Fin (m k.1) ↦ Fin N → Fin (Q k.1))
        let e := (e₁.trans (e₂.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
        let cCoeff : ℝ := w k.1 *
          (dyadicBump ((ε k.1 : ℝ≥0) : ℝ) (pts k.1 p₀) (gPts k.1 u) -
            dyadicBump ((ε k.1 : ℝ≥0) : ℝ) (pts k.1 p₀) (gPts k.1 v))
        have hcCoeff_ge : w k.1 * ((ε k.1 : ℝ≥0) : ℝ) ≤ cCoeff :=
          mul_le_mul_of_nonneg_left (dyadicBump_sub_ge hp₀ huv) (hw_pos k.1).le
        have hcCoeff_pos : 0 < cCoeff :=
          lt_of_lt_of_le (mul_pos (hw_pos k.1) (NNReal.coe_pos.mpr (hε_pos k.1))) hcCoeff_ge
        refine card_filter_le_of_equiv_prod e _ _ fun r ↦ ?_
        let restVal (i : Fin N) : ℝ :=
          w k.1 * ∑ p : {p : Fin (m k.1) // p ≠ p₀},
            dyadicGrid (Q k.1) (r.1 p i) *
              (dyadicBump ((ε k.1 : ℝ≥0) : ℝ) (pts k.1 p.1) (gPts k.1 u) -
                dyadicBump ((ε k.1 : ℝ≥0) : ℝ) (pts k.1 p.1) (gPts k.1 v)) +
          ∑ j : {j : Fin (K + 1) // j ≠ k}, w j.1.1 * ∑ p : Fin (m j.1.1),
            dyadicGrid (Q j.1.1) (r.2 j p i) *
              (dyadicBump ((ε j.1.1 : ℝ≥0) : ℝ) (pts j.1.1 p) (gPts k.1 u) -
                dyadicBump ((ε j.1.1 : ℝ≥0) : ℝ) (pts j.1.1 p) (gPts k.1 v))
        have hdecomp : ∀ (y : Fin N → Fin (Q k.1)) (i : Fin N),
            J (embed (e.symm (y, r))) (gPts k.1 u) i -
              J (embed (e.symm (y, r))) (gPts k.1 v) i =
              restVal i + cCoeff * dyadicGrid (Q k.1) (y i) := fun y i ↦ by
          rw [hJ_embed, hJ_embed, ← Finset.sum_sub_distrib]
          have hterm_sub : ∀ j : Fin (K + 1),
              term (embed (e.symm (y, r))) j.1 (gPts k.1 u) i -
                term (embed (e.symm (y, r))) j.1 (gPts k.1 v) i =
              w j.1 * ∑ p : Fin (m j.1),
                dyadicGrid (Q j.1) (e.symm (y, r) j p i) *
                  (dyadicBump ((ε j.1 : ℝ≥0) : ℝ) (pts j.1 p) (gPts k.1 u) -
                    dyadicBump ((ε j.1 : ℝ≥0) : ℝ) (pts j.1 p) (gPts k.1 v)) := fun j ↦ by
            dsimp [term, embed]
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [dite_eq_left (Nat.le_of_lt_succ j.isLt)]
            ring
          simp_rw [hterm_sub]
          rw [Fintype.sum_eq_add_sum_subtype_ne _ k,
            Fintype.sum_eq_add_sum_subtype_ne _ p₀, mul_add]
          have he_k_p₀ : e.symm (y, r) k p₀ = y := by
            simp [e, e₁, e₂]
          have he_k_ne : ∀ p : {p : Fin (m k.1) // p ≠ p₀},
              e.symm (y, r) k p.1 = r.1 p := fun p ↦ by
            simp [e, e₁, e₂, p.2]
          have he_ne : ∀ j : {j : Fin (K + 1) // j ≠ k},
              e.symm (y, r) j.1 = r.2 j := fun j ↦ by
            simp [e, e₁, e₂, j.2]
          simp_rw [he_k_p₀, he_k_ne, he_ne]
          dsimp [restVal, cCoeff]
          ring
        have hpred_eq :
            (Finset.univ.filter fun y : Fin N → Fin (Q k.1) ↦
              3 * ((ε k.1 : ℝ≥0) : ℝ) ≤ dist (gPts k.1 u) (gPts k.1 v) ∧
                dist (J (embed (e.symm (y, r))) (gPts k.1 u))
                  (J (embed (e.symm (y, r))) (gPts k.1 v)) < δ k.1) =
            Finset.univ.filter fun y : Fin N → Fin (Q k.1) ↦
              ∀ i : Fin N, |restVal i + cCoeff * dyadicGrid (Q k.1) (y i)| < δ k.1 := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, huv,
            dist_pi_lt_iff (hδ_pos k.1), Real.dist_eq, hdecomp]
        rw [hpred_eq]
        have hr_le : δ k.1 / cCoeff + 1 / (Q k.1 : ℝ) ≤
            2 * δ k.1 / (w k.1 * ((ε k.1 : ℝ≥0) : ℝ)) := by
          have h1 : δ k.1 / cCoeff ≤ δ k.1 / (w k.1 * ((ε k.1 : ℝ≥0) : ℝ)) :=
            div_le_div_of_nonneg_left (hδ_pos k.1).le
              (mul_pos (hw_pos k.1) (NNReal.coe_pos.mpr (hε_pos k.1))) hcCoeff_ge
          have h2 := hQ_inv_le k.1
          linarith [show 2 * δ k.1 / (w k.1 * ((ε k.1 : ℝ≥0) : ℝ)) =
            δ k.1 / (w k.1 * ((ε k.1 : ℝ≥0) : ℝ)) +
              δ k.1 / (w k.1 * ((ε k.1 : ℝ≥0) : ℝ)) by ring]
        exact card_pi_dyadicGrid_bad_le (hQ_pos k.1) restVal cCoeff (δ k.1) _
          hcCoeff_pos (hδ_pos k.1) hr_le
      · have hempty : badPair k u v = ∅ := by
          ext g
          simp [badPair, huv]
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        have hwε_pos : 0 < w k.1 * ((ε k.1 : ℝ≥0) : ℝ) :=
          mul_pos (hw_pos k.1) (NNReal.coe_pos.mpr (hε_pos k.1))
        have hδ_pos' := hδ_pos k.1
        positivity
    let badAll : Finset Grid :=
      Finset.univ.biUnion fun k : Fin (K + 1) ↦
        (Finset.univ : Finset (Fin (gCard k.1) × Fin (gCard k.1))).biUnion
          fun p ↦ badPair k p.1 p.2
    have hGrid_pos : (0 : ℝ) < (Fintype.card Grid : ℝ) := by
      have : Nonempty Grid := ⟨fun j _ _ ↦ ⟨0, hQ_pos j.1⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hbadAll_lt : (badAll.card : ℝ) < (Fintype.card Grid : ℝ) := by
      have h1 : (badAll.card : ℝ) ≤
          ∑ k : Fin (K + 1),
            ∑ p : Fin (gCard k.1) × Fin (gCard k.1), ((badPair k p.1 p.2).card : ℝ) := by
        have hc1 : badAll.card ≤
            ∑ k : Fin (K + 1),
              ((Finset.univ : Finset (Fin (gCard k.1) × Fin (gCard k.1))).biUnion
                fun p ↦ badPair k p.1 p.2).card := Finset.card_biUnion_le
        have hc2 : ∀ k : Fin (K + 1),
            ((Finset.univ : Finset (Fin (gCard k.1) × Fin (gCard k.1))).biUnion
                fun p ↦ badPair k p.1 p.2).card ≤
              ∑ p : Fin (gCard k.1) × Fin (gCard k.1), (badPair k p.1 p.2).card :=
          fun _ ↦ Finset.card_biUnion_le
        exact_mod_cast hc1.trans (Finset.sum_le_sum fun k _ ↦ hc2 k)
      have h2 :
          ∑ k : Fin (K + 1),
              ∑ p : Fin (gCard k.1) × Fin (gCard k.1), ((badPair k p.1 p.2).card : ℝ) ≤
            (∑ k : Fin (K + 1), M * c₀ ^ γ * ((1 : ℝ) / 2) ^ k.1) *
              (Fintype.card Grid : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc
          ∑ p : Fin (gCard k.1) × Fin (gCard k.1), ((badPair k p.1 p.2).card : ℝ)
              ≤ ∑ _p : Fin (gCard k.1) × Fin (gCard k.1),
                  (2 * δ k.1 / (w k.1 * ((ε k.1 : ℝ≥0) : ℝ))) ^ N * (Fintype.card Grid : ℝ) :=
                Finset.sum_le_sum fun p _ ↦ hbad_pair_le k p.1 p.2
          _ = ((gCard k.1 : ℝ) ^ 2 * (2 * δ k.1 / (w k.1 * ((ε k.1 : ℝ≥0) : ℝ))) ^ N) *
                (Fintype.card Grid : ℝ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
                ring
          _ ≤ M * c₀ ^ γ * ((1 : ℝ) / 2) ^ k.1 * (Fintype.card Grid : ℝ) :=
                mul_le_mul_of_nonneg_right (hscale_bound k.1) hGrid_pos.le
      have hgeom_lt : (∑ k : Fin (K + 1), ((1 : ℝ) / 2) ^ k.1) < 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((1 : ℝ) / 2) ^ k) (K + 1),
          geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
        have hpow_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ (K + 1) := by positivity
        have hrew : (((1 : ℝ) / 2) ^ (K + 1) - 1) / (1 / 2 - 1) =
            2 - 2 * ((1 : ℝ) / 2) ^ (K + 1) := by ring
        linarith
      have hsum_lt_one : (∑ k : Fin (K + 1), M * c₀ ^ γ * ((1 : ℝ) / 2) ^ k.1) < 1 := by
        rw [← Finset.mul_sum]
        calc
          M * c₀ ^ γ * (∑ k : Fin (K + 1), ((1 : ℝ) / 2) ^ k.1)
              < M * c₀ ^ γ * 2 := mul_lt_mul_of_pos_left hgeom_lt (by positivity)
          _ = 2 * M * c₀ ^ γ := by ring
          _ ≤ 1 := hc₀_bound
      calc
        (badAll.card : ℝ)
            ≤ (∑ k : Fin (K + 1), M * c₀ ^ γ * ((1 : ℝ) / 2) ^ k.1) *
                (Fintype.card Grid : ℝ) := h1.trans h2
        _ < 1 * (Fintype.card Grid : ℝ) := mul_lt_mul_of_pos_right hsum_lt_one hGrid_pos
        _ = (Fintype.card Grid : ℝ) := one_mul _
    have hcard_lt : badAll.card < (Finset.univ : Finset Grid).card := by
      rw [Finset.card_univ]
      exact_mod_cast hbadAll_lt
    have hdiff_nonempty : (Finset.univ \ badAll).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset Grid) ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact not_le_of_gt hcard_lt (Finset.card_le_card hsub)
    obtain ⟨g, hg⟩ := hdiff_nonempty
    have hg_not_bad : g ∉ badAll := (Finset.mem_sdiff.mp hg).2
    refine ⟨embed g, fun k hk u v huv ↦ ?_⟩
    by_contra! hlt
    apply hg_not_bad
    refine Finset.mem_biUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩
  -- Tychonoff compactness yields a single `a* ∈ ⋂ k, E k`.
  have hinter : (⋂ k : ℕ, E k).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (Set.univ : Set Ω) (⋂ k : ℕ, E k) := by
      simp [hempty]
    obtain ⟨t, ht⟩ := isCompact_iff_finite_subfamily_closed.mp isCompact_univ E hE_closed hdisj
    obtain ⟨a, ha⟩ := hfin_nonempty (t.sup id)
    have ha_mem : a ∈ ⋂ k ∈ t, E k :=
      Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hk ↦ ha k (Finset.le_sup (f := id) hk)
    exact Set.disjoint_left.mp ht (Set.mem_univ a) ha_mem
  obtain ⟨a, ha_all⟩ := hinter
  have haE : ∀ k : ℕ, a ∈ E k := fun k ↦ Set.mem_iInter.mp ha_all k
  -- Final bi-Hölder lower bound using bounded diameter `D ≥ 8`.
  obtain ⟨D₀, hD₀⟩ := Metric.isBounded_iff.mp hCs.1
  let D : ℝ := max D₀ 8
  have hD_ge_eight : 8 ≤ D := le_max_right D₀ 8
  have hD_pos : 0 < D := by linarith
  have hdist_le_D : ∀ x y : X, dist x y ≤ D := fun x y ↦
    (hD₀ (Set.mem_univ x) (Set.mem_univ y)).trans (le_max_left D₀ 8)
  let c : ℝ := c₀ / (2 * D ^ A)
  have hc_pos : 0 < c := div_pos hc₀_pos (by positivity)
  refine ⟨J a, c, A, hc_pos, hA_one, fun x y ↦ ⟨?_, hJ_lip a x y⟩⟩
  by_cases hxy : x = y
  · subst hxy
    rw [dist_self, Real.zero_rpow hA_pos.ne', mul_zero]
    exact dist_nonneg
  · have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
    obtain ⟨k, hk_low, hk_high⟩ :=
      exists_dyadic_scale hD_ge_eight hdist_pos (hdist_le_D x y)
    obtain ⟨u, hu⟩ := hg_cov k x
    obtain ⟨v, hv⟩ := hg_cov k y
    have hεk_eq : ((ε k : ℝ≥0) : ℝ) = ((2 : ℝ) ^ k)⁻¹ := hε_coe k
    have huv_ge : 3 * ((ε k : ℝ≥0) : ℝ) ≤ dist (gPts k u) (gPts k v) := by
      have htri1 := dist_triangle x (gPts k u) y
      have htri2 := dist_triangle (gPts k u) (gPts k v) y
      rw [dist_comm (gPts k v) y] at htri2
      have h2ρ := h2ρ_le_ε k
      linarith
    have hJuv : δ k ≤ dist (J a (gPts k u)) (J a (gPts k v)) := haE k u v huv_ge
    have hJxy : δ k / 2 ≤ dist (J a x) (J a y) := by
      have htri1 := dist_triangle (J a (gPts k u)) (J a x) (J a (gPts k v))
      have htri2 := dist_triangle (J a x) (J a y) (J a (gPts k v))
      rw [dist_comm (J a (gPts k u)) (J a x)] at htri1
      have hxu : dist (J a x) (J a (gPts k u)) ≤ ((ρ k : ℝ≥0) : ℝ) :=
        (hJ_lip a x (gPts k u)).trans hu
      have hyv : dist (J a y) (J a (gPts k v)) ≤ ((ρ k : ℝ≥0) : ℝ) :=
        (hJ_lip a y (gPts k v)).trans hv
      have hρ_eq := hρ_coe k
      linarith
    have hpow_le : dist x y ^ A ≤ D ^ A * ((ε k : ℝ≥0) : ℝ) ^ A := by
      rw [← Real.mul_rpow hD_pos.le (ε k).coe_nonneg]
      exact Real.rpow_le_rpow dist_nonneg (hεk_eq ▸ hk_high) hA_pos.le
    calc
      c * dist x y ^ A
          ≤ c * (D ^ A * ((ε k : ℝ≥0) : ℝ) ^ A) :=
            mul_le_mul_of_nonneg_left hpow_le hc_pos.le
      _ = δ k / 2 := by
            dsimp [c, δ]
            field_simp [(Real.rpow_pos_of_pos hD_pos A).ne']
      _ ≤ dist (J a x) (J a y) := hJxy

/-- **Foias--Olson Bi-Hölder Euclidean Embedding Theorem** (C. Foias and E. J. Olson,
"Finite fractal dimension and Hölder-Lipschitz parametrization", *Indiana Univ. Math. J.* **45**
(1996), no. 3, 603--616, Theorem 1.2; J. C. Robinson, *Dimensions, Embeddings, and Attractors*,
Cambridge Tracts in Math. **186**, Cambridge Univ. Press, 2011, Theorem 9.16; A. Margaris and
J. C. Robinson, *Nonlinearity* **32** (2019), no. 10, 3523--3547, Corollary 2.6): if a metric space
$X$ satisfies $2\,\overline{\dim}_{\mathrm{B}}(X) < N$ for $N \in \mathbb{N}$, then there exist a
map $J \colon X \to \mathbb{R}^N$ (where `Fin N → ℝ` carries the product $\ell^\infty$ metric) and
constants $c > 0$ and $A \ge 1$ such that
$c\,\mathrm{dist}(x, y)^A \le \mathrm{dist}(J(x), J(y)) \le \mathrm{dist}(x, y)$ for all
$x, y \in X$. -/
theorem exists_biHolder_embedding_of_upperBoxDim_lt.{u}
    {X : Type u} [MetricSpace X] {N : ℕ}
    (hN : 2 * upperBoxDim (Set.univ : Set X) < (N : ℝ≥0∞)) :
    ∃ (J : X → Fin N → ℝ) (c A : ℝ), 0 < c ∧ 1 ≤ A ∧
      ∀ x y : X, c * dist x y ^ A ≤ dist (J x) (J y) ∧ dist (J x) (J y) ≤ dist x y := by
  by_cases hne : Nonempty X
  · have hlt_div : upperBoxDim (Set.univ : Set X) < (N : ℝ≥0∞) / 2 := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
      exact hN
    obtain ⟨s, hs, C, hCs⟩ := exists_hasBoxScaling_of_upperBoxDim_lt hlt_div
    have h2s_lt : 2 * (s : ℝ) < (N : ℝ) := by
      have h1 : (2 : ℝ≥0∞) * (s : ℝ≥0∞) < (N : ℝ≥0∞) := by
        rw [mul_comm]
        exact (ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mp hs
      have h2 : (((2 * s : ℝ≥0) : ℝ≥0∞)) < ((N : ℝ≥0) : ℝ≥0∞) := by
        simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast] using h1
      have h3 : (2 * s : ℝ≥0) < (N : ℝ≥0) := ENNReal.coe_lt_coe.mp h2
      exact_mod_cast h3
    exact exists_biHolder_embedding_of_hasBoxScaling h2s_lt
      (by exact_mod_cast le_max_right C 1) (hCs.mono_const (le_max_left C 1))
  · refine ⟨fun _ _ ↦ 0, 1, 1, one_pos, le_rfl, fun x _ ↦ (hne ⟨x⟩).elim⟩

end FoiasOlsonEmbedding

/-! ### Unconditional Base-Case Embeddings -/

section BaseCases

/-- Every finite metric space $X$ admits an unconditional bi-Lipschitz ($A = 1$) embedding into
$\mathbb{R}^N$ for every $N \ge 1$. -/
theorem exists_biHolder_embedding_of_finite.{u}
    {X : Type u} [MetricSpace X] [Finite X] {N : ℕ} (hN : 1 ≤ N) :
    ∃ (J : X → Fin N → ℝ) (c A : ℝ), 0 < c ∧ 1 ≤ A ∧
      ∀ x y : X, c * dist x y ^ A ≤ dist (J x) (J y) ∧ dist (J x) (J y) ≤ dist x y := by
  classical
  let _ := Fintype.ofFinite X
  by_cases hSub : Subsingleton X
  · refine ⟨fun _ _ ↦ 0, 1, 1, one_pos, le_rfl, fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y, dist_self, dist_self, Real.zero_rpow one_ne_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · rw [not_subsingleton_iff_nontrivial] at hSub
    let P : Finset (X × X) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
    have hP : P.Nonempty := by
      obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
      exact ⟨(x₀, y₀), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxy₀⟩⟩
    let d_min : ℝ := P.inf' hP fun p ↦ dist p.1 p.2
    let d_max : ℝ := P.sup' hP fun p ↦ dist p.1 p.2
    have hd_min_pos : 0 < d_min :=
      (Finset.lt_inf'_iff hP).mpr fun p hp ↦ dist_pos.mpr (Finset.mem_filter.mp hp).2
    have hmem : ∀ {x y : X}, x ≠ y → (x, y) ∈ P := fun {x y} hxy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxy⟩
    have hd_min_le : ∀ {x y : X}, x ≠ y → d_min ≤ dist x y := fun {x y} hxy ↦
      Finset.inf'_le (fun p : X × X ↦ dist p.1 p.2) (hmem hxy)
    have hle_d_max : ∀ {x y : X}, x ≠ y → dist x y ≤ d_max := fun {x y} hxy ↦
      Finset.le_sup' (fun p : X × X ↦ dist p.1 p.2) (hmem hxy)
    have hd_max_pos : 0 < d_max := by
      obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
      exact (dist_pos.mpr hxy₀).trans_le (hle_d_max hxy₀)
    have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let s : ℝ := d_min / (Fintype.card X : ℝ)
    have hs_pos : 0 < s := div_pos hd_min_pos hcard_pos
    let J : X → Fin N → ℝ := fun x _ ↦ s * ((e x : ℕ) : ℝ)
    refine ⟨J, s / d_max, 1, div_pos hs_pos hd_max_pos, le_rfl, fun x y ↦ ?_⟩
    rw [Real.rpow_one]
    by_cases hxy : x = y
    · subst hxy
      simp only [dist_self, mul_zero, le_refl, and_self]
    · have he_ne : (e x : ℕ) ≠ (e y : ℕ) := fun h ↦ hxy (e.injective (Fin.ext h))
      have hdiff_ge_one : (1 : ℝ) ≤ |((e x : ℕ) : ℝ) - ((e y : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne he_ne with hlt | hgt
        · have hle : ((e x : ℕ) : ℝ) + 1 ≤ ((e y : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have hle : ((e y : ℕ) : ℝ) + 1 ≤ ((e x : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hdiff_le_card : |((e x : ℕ) : ℝ) - ((e y : ℕ) : ℝ)| ≤ (Fintype.card X : ℝ) := by
        have hx_lt : ((e x : ℕ) : ℝ) < (Fintype.card X : ℝ) := by
          exact_mod_cast (e x).isLt
        have hy_lt : ((e y : ℕ) : ℝ) < (Fintype.card X : ℝ) := by
          exact_mod_cast (e y).isLt
        exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (e y : ℕ)],
          by linarith [Nat.cast_nonneg (α := ℝ) (e x : ℕ)]⟩
      have hdist_eq : dist (J x) (J y) = s * |((e x : ℕ) : ℝ) - ((e y : ℕ) : ℝ)| := by
        refine le_antisymm ?_ ?_
        · refine (dist_pi_le_iff (by positivity)).mpr fun _ ↦ ?_
          dsimp [J]
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs_pos]
        · refine le_trans ?_ (dist_le_pi_dist (J x) (J y) ⟨0, hN⟩)
          dsimp [J]
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs_pos]
      rw [hdist_eq]
      refine ⟨?_, ?_⟩
      · calc
          s / d_max * dist x y ≤ s / d_max * d_max :=
            mul_le_mul_of_nonneg_left (hle_d_max hxy) (div_pos hs_pos hd_max_pos).le
          _ = s := div_mul_cancel₀ s hd_max_pos.ne'
          _ ≤ s * |((e x : ℕ) : ℝ) - ((e y : ℕ) : ℝ)| :=
            le_mul_of_one_le_right hs_pos.le hdiff_ge_one
      · calc
          s * |((e x : ℕ) : ℝ) - ((e y : ℕ) : ℝ)| ≤ s * (Fintype.card X : ℝ) :=
            mul_le_mul_of_nonneg_left hdiff_le_card hs_pos.le
          _ = d_min := div_mul_cancel₀ d_min hcard_pos.ne'
          _ ≤ dist x y := hd_min_le hxy

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ admits an unconditional bi-Lipschitz
($A = 1$) embedding into $\mathbb{R}^3$. -/
theorem exists_biHolder_embedding_Icc_zero_one :
    ∃ (J : Set.Icc (0 : ℝ) 1 → Fin 3 → ℝ) (c A : ℝ), 0 < c ∧ 1 ≤ A ∧
      ∀ x y : Set.Icc (0 : ℝ) 1,
        c * dist x y ^ A ≤ dist (J x) (J y) ∧ dist (J x) (J y) ≤ dist x y := by
  let J : Set.Icc (0 : ℝ) 1 → Fin 3 → ℝ := fun x _ ↦ x.1
  refine ⟨J, 1, 1, one_pos, le_rfl, fun x y ↦ ?_⟩
  have hdist : dist (J x) (J y) = dist x y := by
    refine le_antisymm ?_ ?_
    · exact (dist_pi_le_iff dist_nonneg).mpr fun _ ↦ le_rfl
    · exact dist_le_pi_dist (J x) (J y) 0
  rw [hdist, Real.rpow_one, one_mul]
  exact ⟨le_rfl, le_rfl⟩

end BaseCases

/-! ### Sharpness Obstructions -/

section Sharpness

/-- The closed unit ball of $\ell^\infty(\mathbb{N})$ admits no bi-Hölder embedding into
$\mathbb{R}^N$ for any $N \in \mathbb{N}$, showing that the finite upper box-counting dimension
hypothesis cannot be omitted. -/
theorem not_exists_biHolder_embedding_closedBall_lp_top :
    ∀ N : ℕ, ¬ ∃ (J : closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1 → Fin N → ℝ) (c A : ℝ),
      0 < c ∧ 1 ≤ A ∧ ∀ x y,
        c * dist x y ^ A ≤ dist (J x) (J y) ∧ dist (J x) (J y) ≤ dist x y := by
  rintro N ⟨J, c, A, hc_pos, hA_one, hJ⟩
  let x : ℕ → closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1 := fun n ↦
    ⟨lp.single ⊤ n (1 : ℝ), by
      rw [mem_closedBall, dist_zero_right,
        lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by simp) n 1, norm_one]⟩
  let x₀ : closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1 :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  have hmem_ball : ∀ n : ℕ, J (x n) ∈ closedBall (J x₀) 1 := fun n ↦ by
    rw [mem_closedBall]
    have hx_ball : dist (x n) x₀ ≤ 1 := by
      simpa only [x₀, Subtype.dist_eq, dist_zero_right] using (mem_closedBall.mp (x n).2)
    exact (hJ (x n) x₀).2.trans hx_ball
  have hcomp : IsCompact (closedBall (J x₀) (1 : ℝ)) := isCompact_closedBall (J x₀) 1
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact hmem_ball
  have hφ_cauchy : CauchySeq (fun k ↦ J (x (φ k))) := hφ_lim.cauchySeq
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hφ_cauchy c hc_pos
  have hdist_lt : dist (J (x (φ K))) (J (x (φ (K + 1)))) < c :=
    hK K le_rfl (K + 1) (Nat.le_succ K)
  have hφ_ne : φ K ≠ φ (K + 1) := (hφ_mono (Nat.lt_succ_self K)).ne
  have hdist_ge_one : 1 ≤ dist (x (φ K)) (x (φ (K + 1))) := by
    have hnorm := lp.norm_apply_le_norm ENNReal.top_ne_zero
      ((x (φ K)).1 - (x (φ (K + 1))).1) (φ K)
    rw [Subtype.dist_eq, dist_eq_norm]
    refine le_trans ?_ hnorm
    simp [x, Pi.single_eq_of_ne hφ_ne]
  have hA_nonneg : 0 ≤ A := zero_le_one.trans hA_one
  have hpow_ge_one : 1 ≤ dist (x (φ K)) (x (φ (K + 1))) ^ A :=
    Real.one_le_rpow hdist_ge_one hA_nonneg
  have hdist_ge_c : c ≤ dist (J (x (φ K))) (J (x (φ (K + 1)))) := by
    calc
      c = c * 1 := (mul_one c).symm
      _ ≤ c * dist (x (φ K)) (x (φ (K + 1))) ^ A :=
        mul_le_mul_of_nonneg_left hpow_ge_one hc_pos.le
      _ ≤ dist (J (x (φ K))) (J (x (φ (K + 1)))) := (hJ _ _).1
  exact not_le_of_gt hdist_lt hdist_ge_c

private lemma ivt_on_segment {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf_inj : Function.Injective f) {γ : ℝ → X} (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hf_cont : Continuous f) {w : X} (hw_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ w)
    (h_between : (f (γ 0) < f w ∧ f w < f (γ 1)) ∨ (f (γ 1) < f w ∧ f w < f (γ 0))) :
    False := by
  have hcomp_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1) := hf_cont.comp_continuousOn hγ_cont
  have hex : ∃ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) = f w := by
    rcases h_between with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc zero_le_one hcomp_cont ⟨h1.le, h2.le⟩
    · exact intermediate_value_Icc' zero_le_one hcomp_cont ⟨h1.le, h2.le⟩
  obtain ⟨t, ht, hft⟩ := hex
  exact hw_avoid t ht (hf_inj hft)

/-- The unit square $[0, 1]^2$ admits no bi-Hölder embedding into $\mathbb{R}^1$, showing that the
dimension condition $2\,\overline{\dim}_{\mathrm{B}}(X) < N$ cannot be relaxed to $N = 1$ when
$\overline{\dim}_{\mathrm{B}}(X) = 2$. -/
theorem not_exists_biHolder_embedding_unitSquare_fin_one :
    ¬ ∃ (J : Set.Icc (0 : Fin 2 → ℝ) 1 → Fin 1 → ℝ) (c A : ℝ),
      0 < c ∧ 1 ≤ A ∧ ∀ x y,
        c * dist x y ^ A ≤ dist (J x) (J y) ∧ dist (J x) (J y) ≤ dist x y := by
  rintro ⟨J, c, A, hc_pos, hA_one, hJ⟩
  let f : Set.Icc (0 : Fin 2 → ℝ) 1 → ℝ := fun x ↦ J x 0
  have hf_lips : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul]
    exact (dist_le_pi_dist (J x) (J y) 0).trans (hJ x y).2
  have hf_cont : Continuous f := hf_lips.continuous
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have hJ0 : dist (J x) (J y) = 0 := by
      refine le_antisymm ((dist_pi_le_iff le_rfl).mpr fun i ↦ ?_) dist_nonneg
      rw [Fin.fin_one_eq_zero i]
      exact (dist_eq_zero.mpr hxy).le
    have hle : c * dist x y ^ A ≤ 0 := (hJ x y).1.trans_eq hJ0
    have hpow_le : dist x y ^ A ≤ 0 := nonpos_of_mul_nonpos_right hle hc_pos
    have hpow_eq : dist x y ^ A = 0 := le_antisymm hpow_le (Real.rpow_nonneg dist_nonneg A)
    have hA_ne : A ≠ 0 := (zero_lt_one.trans_le hA_one).ne'
    exact dist_eq_zero.mp ((Real.rpow_eq_zero dist_nonneg hA_ne).mp hpow_eq)
  let mkPt : ℝ → ℝ → Set.Icc (0 : Fin 2 → ℝ) 1 := fun u v ↦
    ⟨![max 0 (min u 1), max 0 (min v 1)],
      ⟨fun i ↦ by fin_cases i <;> exact le_max_left _ _,
       fun i ↦ by fin_cases i <;> exact max_le zero_le_one (min_le_right _ _)⟩⟩
  have hmkPt_cont : Continuous (fun p : ℝ × ℝ ↦ mkPt p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const.max (continuous_id.fst.min continuous_const)
    · exact continuous_const.max (continuous_id.snd.min continuous_const)
  let a : Set.Icc (0 : Fin 2 → ℝ) 1 := mkPt 0 0
  let b : Set.Icc (0 : Fin 2 → ℝ) 1 := mkPt 1 0
  let c₀ : Set.Icc (0 : Fin 2 → ℝ) 1 := mkPt 0 1
  have ha_eq : a.1 = ![0, 0] := by
    ext i; fin_cases i <;> simp [a, mkPt]
  have hb_eq : b.1 = ![1, 0] := by
    ext i; fin_cases i <;> simp [b, mkPt]
  have hc_eq : c₀.1 = ![0, 1] := by
    ext i; fin_cases i <;> simp [c₀, mkPt]
  have hab : a ≠ b := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    rw [ha_eq, hb_eq] at h0
    norm_num at h0
  have hac : a ≠ c₀ := fun h ↦ by
    have h1 := congrFun (congrArg Subtype.val h) 1
    rw [ha_eq, hc_eq] at h1
    norm_num at h1
  have hbc : b ≠ c₀ := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    rw [hb_eq, hc_eq] at h0
    norm_num at h0
  have hfab : f a ≠ f b := fun h ↦ hab (hf_inj h)
  have hfac : f a ≠ f c₀ := fun h ↦ hac (hf_inj h)
  have hfbc : f b ≠ f c₀ := fun h ↦ hbc (hf_inj h)
  let γ_ab : ℝ → Set.Icc (0 : Fin 2 → ℝ) 1 := fun t ↦ mkPt t 0
  let γ_ac : ℝ → Set.Icc (0 : Fin 2 → ℝ) 1 := fun t ↦ mkPt 0 t
  let γ_bc : ℝ → Set.Icc (0 : Fin 2 → ℝ) 1 := fun t ↦ mkPt (1 - t) t
  have hγ_ab_cont : Continuous γ_ab :=
    hmkPt_cont.comp (continuous_id.prodMk continuous_const)
  have hγ_ac_cont : Continuous γ_ac :=
    hmkPt_cont.comp (continuous_const.prodMk continuous_id)
  have hγ_bc_cont : Continuous γ_bc :=
    hmkPt_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hγ_ab_0 : γ_ab 0 = a := rfl
  have hγ_ab_1 : γ_ab 1 = b := rfl
  have hγ_ac_0 : γ_ac 0 = a := rfl
  have hγ_ac_1 : γ_ac 1 = c₀ := rfl
  have hγ_bc_0 : γ_bc 0 = b := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [γ_bc, hb_eq, mkPt]
  have hγ_bc_1 : γ_bc 1 = c₀ := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [γ_bc, hc_eq, mkPt]
  have hγ_ab_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_ab t ≠ c₀ := fun t _ h ↦ by
    have h1 := congrFun (congrArg Subtype.val h) 1
    rw [hc_eq] at h1
    simp [γ_ab, mkPt] at h1
  have hγ_ac_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_ac t ≠ b := fun t _ h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    rw [hb_eq] at h0
    simp [γ_ac, mkPt] at h0
  have hγ_bc_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_bc t ≠ a := fun t ht h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    have h1 := congrFun (congrArg Subtype.val h) 1
    rw [ha_eq] at h0 h1
    simp only [γ_bc, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    rw [min_eq_left (sub_le_self 1 ht.1), max_eq_right (sub_nonneg.mpr ht.2)] at h0
    rw [min_eq_left ht.2, max_eq_right ht.1] at h1
    linarith
  rcases lt_or_gt_of_ne hfab with hab_lt | hba_lt
  · rcases lt_or_gt_of_ne hfac with hac_lt | hca_lt
    · rcases lt_or_gt_of_ne hfbc with hbc_lt | hcb_lt
      · exact ivt_on_segment hf_inj hγ_ac_cont.continuousOn hf_cont hγ_ac_avoid
          (Or.inl ⟨hγ_ac_0 ▸ hab_lt, hγ_ac_1 ▸ hbc_lt⟩)
      · exact ivt_on_segment hf_inj hγ_ab_cont.continuousOn hf_cont hγ_ab_avoid
          (Or.inl ⟨hγ_ab_0 ▸ hac_lt, hγ_ab_1 ▸ hcb_lt⟩)
    · exact ivt_on_segment hf_inj hγ_bc_cont.continuousOn hf_cont hγ_bc_avoid
        (Or.inr ⟨hγ_bc_1 ▸ hca_lt, hγ_bc_0 ▸ hab_lt⟩)
  · rcases lt_or_gt_of_ne hfac with hac_lt | hca_lt
    · exact ivt_on_segment hf_inj hγ_bc_cont.continuousOn hf_cont hγ_bc_avoid
        (Or.inl ⟨hγ_bc_0 ▸ hba_lt, hγ_bc_1 ▸ hac_lt⟩)
    · rcases lt_or_gt_of_ne hfbc with hbc_lt | hcb_lt
      · exact ivt_on_segment hf_inj hγ_ab_cont.continuousOn hf_cont hγ_ab_avoid
          (Or.inr ⟨hγ_ab_1 ▸ hbc_lt, hγ_ab_0 ▸ hca_lt⟩)
      · exact ivt_on_segment hf_inj hγ_ac_cont.continuousOn hf_cont hγ_ac_avoid
          (Or.inr ⟨hγ_ac_1 ▸ hcb_lt, hγ_ac_0 ▸ hba_lt⟩)

end Sharpness

end Metric

end
