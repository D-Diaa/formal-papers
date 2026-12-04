module

public import PaperLib.Combinatorics.SimpleGraph.UrsellMayer
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polymer Cluster Expansion and Multinomial Partition-to-Tuple Reduction

This module develops the formal polymer cluster expansion of a finite simple graph on canonical
`SimpleGraph` carriers (`PaperLib.SimpleGraph.ursellSum` and `SimpleGraph.incompatGraph`) and
establishes the multinomial identity relating unordered `Finpartition` sums over
vertex-multiplicity systems to ordered tuple sums of nonzero multiplicity vectors. All proofs use
only standard Lean axioms.

For a finite simple graph $G = (V, E)$, a cluster multi-index is a vertex-multiplicity function
$m : V \to \mathbb{N}$ with rational cluster coefficient
$$c_G(m) = \frac{\Phi(H_G(m))}{\prod_{v \in V} m(v)!},$$
where $H_G(m)$ is the incompatibility graph `SimpleGraph.incompatGraph G m` and $\Phi$ is
`PaperLib.SimpleGraph.ursellSum`. For complex fugacities $\lambda : V \to \mathbb{C}$, the cluster
term is $w_G(\lambda, m) = c_G(m) \prod_{v \in V} \lambda(v)^{m(v)}$ and the cluster series is
$F_G(\lambda) = \sum_{m : V \to \mathbb{N}} w_G(\lambda, m)$.

## Main declarations

- **Cluster multi-indices, coefficients, terms, and series**: `SimpleGraph.clustersOfSize`,
  `SimpleGraph.clustersOfSize_def`, `SimpleGraph.mem_clustersOfSize`, `SimpleGraph.clusterCoeff`,
  `SimpleGraph.clusterCoeff_def`, `SimpleGraph.clusterCoeff_zero`,
  `SimpleGraph.clusterCoeff_single`, `SimpleGraph.clusterTerm`, `SimpleGraph.clusterTerm_def`,
  `SimpleGraph.clusterTerm_zero`, `SimpleGraph.norm_clusterTerm`,
  `SimpleGraph.clusterDegreeCoeff`, `SimpleGraph.clusterDegreeCoeff_def`,
  `SimpleGraph.clusterDegreeCoeff_zero`, `SimpleGraph.clusterDegreeCoeff_one`,
  `SimpleGraph.clusterDegreeCoeff_two`, `SimpleGraph.clusterDegreeCoeff_unique`,
  `SimpleGraph.clusterSeries`, `SimpleGraph.clusterSeries_def`,
  `SimpleGraph.clusterSeries_eq_tsum_ne_zero`.
- **Multinomial partition-to-tuple reduction**: `SimpleGraph.clusterTupleSet`,
  `SimpleGraph.clusterTupleSet_def`, `SimpleGraph.mem_clusterTupleSet`,
  `SimpleGraph.finpartition_sum_eq_sum_ordered_tuples`.
- **Concrete witnesses**: `SimpleGraph.clusterDegreeCoeff_top_fin_two_two`,
  `SimpleGraph.clusterDegreeCoeff_bot_fin_two_two`,
  `SimpleGraph.clusterDegreeCoeff_bot_fin_one_two`.
-/

public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Cluster Multi-Indices, Coefficients, Terms, and Series -/

section ClusterDefinitions

variable {V : Type*}

/-- The finite set of vertex-multiplicity vectors `m : V → ℕ` of total degree `k`. -/
def clustersOfSize (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Finset (V → ℕ) :=
  (Fintype.piFinset fun _ : V ↦ Finset.range (k + 1)).filter fun m ↦ ∑ v : V, m v = k

/-- Unfolding identity for `SimpleGraph.clustersOfSize`. -/
theorem clustersOfSize_def (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    clustersOfSize V k =
      (Fintype.piFinset fun _ : V ↦ Finset.range (k + 1)).filter fun m ↦ ∑ v : V, m v = k := by
  rfl

/-- Membership characterization for `SimpleGraph.clustersOfSize`. -/
@[simp]
theorem mem_clustersOfSize [Fintype V] [DecidableEq V] {k : ℕ} {m : V → ℕ} :
    m ∈ clustersOfSize V k ↔ ∑ v : V, m v = k := by
  rw [clustersOfSize_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun v ↦ Finset.mem_range.mpr ?_, hsum⟩⟩
  have hle := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  omega

/-- The rational cluster coefficient $c_G(m) = \Phi(H_G(m)) / \prod_{v \in V} m(v)!$. -/
noncomputable def clusterCoeff [Fintype V] (G : SimpleGraph V) (m : V → ℕ) : ℚ :=
  (PaperLib.SimpleGraph.ursellSum (G.incompatGraph m) : ℚ) / ∏ v : V, ((m v).factorial : ℚ)

/-- Unfolding identity for `SimpleGraph.clusterCoeff`. -/
theorem clusterCoeff_def [Fintype V] (G : SimpleGraph V) (m : V → ℕ) :
    G.clusterCoeff m =
      (PaperLib.SimpleGraph.ursellSum (G.incompatGraph m) : ℚ) /
        ∏ v : V, ((m v).factorial : ℚ) := by
  rfl

/-- The zero multi-index has cluster coefficient `0`. -/
@[simp]
theorem clusterCoeff_zero [Fintype V] (G : SimpleGraph V) : G.clusterCoeff 0 = 0 := by
  rw [clusterCoeff_def]
  have : IsEmpty (Σ v : V, Fin ((0 : V → ℕ) v)) := ⟨fun ⟨_, i⟩ ↦ Fin.elim0 i⟩
  rw [PaperLib.SimpleGraph.ursellSum_of_isEmpty]; simp

/-- Any singleton multi-index `Pi.single v 1` has cluster coefficient `1`. -/
theorem clusterCoeff_single [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.clusterCoeff (Pi.single v 1) = 1 := by
  rw [clusterCoeff_def]
  have huniq : Unique (Σ w : V, Fin ((Pi.single v 1 : V → ℕ) w)) :=
    { default := ⟨v, ⟨0, by simp⟩⟩
      uniq := fun ⟨w, i⟩ ↦ by
        have hvw : w = v := by
          by_contra hne
          have h0 : (Pi.single v 1 : V → ℕ) w = 0 := Pi.single_eq_of_ne hne 1
          have := i.isLt; omega
        subst hvw
        have hi : i.val = 0 := by
          have h1 : (Pi.single w 1 : V → ℕ) w = 1 := Pi.single_eq_same w 1
          have := i.isLt; omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi)) }
  have hurs : PaperLib.SimpleGraph.ursellSum (G.incompatGraph (Pi.single v 1)) = 1 :=
    @PaperLib.SimpleGraph.ursellSum_of_unique _ _ huniq _
  have hfac : ∏ w : V, (((Pi.single v 1 : V → ℕ) w).factorial : ℚ) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by by_cases hw : w = v <;> simp [hw]
  rw [hurs, hfac]; norm_num

/-- The complex cluster term $w_G(\lambda, m) = c_G(m) \prod_{v \in V} \lambda(v)^{m(v)}$. -/
noncomputable def clusterTerm [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) (m : V → ℕ) : ℂ :=
  (G.clusterCoeff m : ℂ) * ∏ v : V, lam v ^ m v

/-- Unfolding identity for `SimpleGraph.clusterTerm`. -/
theorem clusterTerm_def [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) (m : V → ℕ) :
    G.clusterTerm lam m = (G.clusterCoeff m : ℂ) * ∏ v : V, lam v ^ m v := by
  rfl

/-- The zero multi-index contributes `0` to the cluster series. -/
@[simp]
theorem clusterTerm_zero [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) :
    G.clusterTerm lam 0 = 0 := by
  rw [clusterTerm_def, clusterCoeff_zero]; simp

/-- Norm formula for a single cluster term. -/
theorem norm_clusterTerm [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) (m : V → ℕ) :
    ‖G.clusterTerm lam m‖ = |(G.clusterCoeff m : ℝ)| * ∏ v : V, ‖lam v‖ ^ m v := by
  rw [clusterTerm_def, norm_mul, norm_prod, ← Complex.ofReal_ratCast, Complex.norm_real,
    Real.norm_eq_abs]
  exact congrArg _ (Finset.prod_congr rfl fun v _ ↦ norm_pow (lam v) (m v))

/-- The homogeneous degree-`k` cluster sum $\sum_{|m| = k} w_G(W, m)$. -/
noncomputable def clusterDegreeCoeff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (W : V → ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ clustersOfSize V k, G.clusterTerm W m

/-- Unfolding identity for `SimpleGraph.clusterDegreeCoeff`. -/
theorem clusterDegreeCoeff_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (W : V → ℂ) (k : ℕ) :
    G.clusterDegreeCoeff W k = ∑ m ∈ clustersOfSize V k, G.clusterTerm W m := by
  rfl

/-- The degree-`0` cluster coefficient vanishes. -/
@[simp]
theorem clusterDegreeCoeff_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : V → ℂ) :
    G.clusterDegreeCoeff W 0 = 0 := by
  rw [clusterDegreeCoeff_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [mem_clustersOfSize, Finset.sum_eq_zero_iff] at hm
  rw [show m = 0 from funext fun v ↦ hm v (Finset.mem_univ v), clusterTerm_zero]

private lemma sum_update_sub_one [Fintype V] [DecidableEq V] {m : V → ℕ} {u : V} (hu : 1 ≤ m u) :
    ∑ w : V, Function.update m u (m u - 1) w = (∑ w : V, m w) - 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u), Function.update_self]
  have hrest : ∑ w ∈ Finset.univ.erase u, Function.update m u (m u - 1) w =
      ∑ w ∈ Finset.univ.erase u, m w :=
    Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
  rw [hrest]; omega

private lemma eq_single_one_of_sum_eq_one [Fintype V] [DecidableEq V] {m : V → ℕ}
    (hm : ∑ v : V, m v = 1) : ∃ v : V, m = Pi.single v 1 := by
  have hex : ∃ v : V, 1 ≤ m v := by
    by_contra hall; push Not at hall
    have h0 : ∀ v, m v = 0 := fun v ↦ by have := hall v; omega
    simp [h0] at hm
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, funext fun w ↦ ?_⟩
  by_cases hw : w = v
  · subst hw
    have hle := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
    simp only [Pi.single_eq_same]; omega
  · have hsum0 : ∑ x : V, Function.update m v (m v - 1) x = 0 := by
      rw [sum_update_sub_one hv, hm]
    simpa [hw] using (Finset.sum_eq_zero_iff.mp hsum0) w (Finset.mem_univ w)

/-- The degree-`1` cluster coefficient equals the linear sum $\sum_{v \in V} W(v)$. -/
theorem clusterDegreeCoeff_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : V → ℂ) :
    G.clusterDegreeCoeff W 1 = ∑ v : V, W v := by
  rw [clusterDegreeCoeff_def]
  have hset : clustersOfSize V 1 = Finset.univ.image (fun v : V ↦ (Pi.single v 1 : V → ℕ)) := by
    ext m; simp only [mem_clustersOfSize, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ let ⟨v, hv⟩ := eq_single_one_of_sum_eq_one h; ⟨v, hv.symm⟩,
      fun ⟨v, hv⟩ ↦ by rw [← hv]; simp⟩
  rw [hset, Finset.sum_image (fun a _ b _ h ↦ by
    by_contra hab; have := congrFun h a; simp [Pi.single_eq_of_ne hab] at this)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [clusterTerm_def, clusterCoeff_single, Finset.prod_eq_single v
    (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw]) (fun h ↦ (h (Finset.mem_univ v)).elim)]
  simp

private lemma incompatGraph_single_two_ursellSum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) : PaperLib.SimpleGraph.ursellSum (G.incompatGraph (Pi.single v 2)) = -1 := by
  let e : (⊤ : SimpleGraph (Fin 2)) ≃g G.incompatGraph (Pi.single v 2) :=
    { toFun := fun i ↦ ⟨v, ⟨i.1, by simp [i.isLt]⟩⟩
      invFun := fun ⟨w, i⟩ ↦ ⟨i.1, by
        have hvw : w = v := by
          by_contra hne
          have h0 : (Pi.single v 2 : V → ℕ) w = 0 := Pi.single_eq_of_ne hne 2
          have := i.isLt; omega
        subst hvw; simpa using i.isLt⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun ⟨w, i⟩ ↦ by
        have hvw : w = v := by
          by_contra hne
          have h0 : (Pi.single v 2 : V → ℕ) w = 0 := Pi.single_eq_of_ne hne 2
          have := i.isLt; omega
        subst hvw; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
      map_rel_iff' := fun {i j} ↦ by
        simp only [top_adj, incompatGraph_adj, ne_eq]
        exact ⟨fun h hij ↦ h.1 (by subst hij; rfl), fun hij ↦ ⟨fun h ↦ hij (Fin.ext
          (congrArg (fun x : Σ w : V, Fin ((Pi.single v 2 : V → ℕ) w) ↦ x.2.1) h)), Or.inl rfl⟩⟩ }
  rw [← PaperLib.SimpleGraph.Iso.ursellSum_eq e, PaperLib.SimpleGraph.ursellSum_top_fin_two]

private lemma ursellSum_bot_fin_two :
    PaperLib.SimpleGraph.ursellSum (⊥ : SimpleGraph (Fin 2)) = 0 := by
  refine PaperLib.SimpleGraph.ursellSum_eq_zero_of_not_connected fun h ↦ ?_
  obtain ⟨w⟩ := h 0 1
  cases w with
  | cons hadj _ => exact hadj

private lemma incompatGraph_pair_ursellSum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    PaperLib.SimpleGraph.ursellSum (G.incompatGraph (Pi.single u 1 + Pi.single v 1)) =
      if G.Adj u v then -1 else 0 := by
  let m : V → ℕ := Pi.single u 1 + Pi.single v 1
  have hmu : m u = 1 := by simp [m, Pi.single_eq_of_ne huv]
  have hmv : m v = 1 := by simp [m, Pi.single_eq_of_ne huv.symm]
  have hm0 : ∀ w, w ≠ u → w ≠ v → m w = 0 := fun w hwu hwv ↦ by
    simp [m, Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hwv]
  let eEquiv : Fin 2 ≃ Σ w : V, Fin (m w) :=
    { toFun := fun i ↦ if i.1 = 0 then ⟨u, ⟨0, by omega⟩⟩ else ⟨v, ⟨0, by omega⟩⟩
      invFun := fun x ↦ if x.1 = u then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [huv.symm]
      right_inv := fun ⟨w, i⟩ ↦ by
        by_cases hwu : w = u
        · subst hwu
          have hi : i.1 = 0 := by have := i.isLt; omega
          simp only [↓reduceIte, Fin.val_zero]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm))
        · have hwv : w = v := by
            by_contra hne; have := hm0 w hwu hne; have := i.isLt; omega
          subst hwv
          have hi : i.1 = 0 := by have := i.isLt; omega
          simp only [hwu, ↓reduceIte, Fin.val_one, one_ne_zero]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm)) }
  by_cases hadj : G.Adj u v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    let e : (⊤ : SimpleGraph (Fin 2)) ≃g G.incompatGraph m :=
      { toEquiv := eEquiv
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;> simp [eEquiv, hadj, hadj.symm, huv, huv.symm] }
    rw [← PaperLib.SimpleGraph.Iso.ursellSum_eq e, PaperLib.SimpleGraph.ursellSum_top_fin_two]
  · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
    let e : (⊥ : SimpleGraph (Fin 2)) ≃g G.incompatGraph m :=
      { toEquiv := eEquiv
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;> simp [eEquiv, hadj, hadj', huv, huv.symm] }
    rw [← PaperLib.SimpleGraph.Iso.ursellSum_eq e, ursellSum_bot_fin_two]

/-- The degree-`2` cluster coefficient equals
$-\tfrac{1}{2}\sum_{v} W(v)^2 - \tfrac{1}{2}\sum_{v}\sum_{u \in N_G(v)} W(v) W(u)$. -/
theorem clusterDegreeCoeff_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → ℂ) :
    G.clusterDegreeCoeff W 2 =
      -(2⁻¹ * ∑ v : V, W v ^ 2 + 2⁻¹ * ∑ v : V, ∑ u ∈ G.neighborFinset v, W v * W u) := by
  let f : V × V → (V → ℕ) := fun p ↦ Pi.single p.1 1 + Pi.single p.2 1
  let h : V × V → ℂ := fun p ↦
    if p.1 = p.2 then -W p.1 ^ 2 else if G.Adj p.1 p.2 then -(W p.1 * W p.2) else 0
  have hsum_h : ∑ p : V × V, h p =
      -(∑ v : V, W v ^ 2 + ∑ v : V, ∑ u ∈ G.neighborFinset v, W v * W u) := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ v : V,
        ∑ u : V, h (v, u) = -W v ^ 2 + ∑ u ∈ G.neighborFinset v, -(W v * W u) := fun v ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hfilt : (Finset.univ.erase v).filter (G.Adj v) = G.neighborFinset v := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          mem_neighborFinset, and_iff_right_iff_imp]
        exact fun hadj ↦ hadj.ne.symm
      rw [show h (v, v) = -W v ^ 2 by simp [h], ← hfilt, Finset.sum_filter]
      exact congrArg _ (Finset.sum_congr rfl fun u hu ↦ by
        simp [h, (Finset.mem_erase.mp hu).1.symm])
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)), f p ∈ clustersOfSize V 2 := fun p _ ↦ by
    simp [mem_clustersOfSize, f, Finset.sum_add_distrib]
  have hterm : ∀ m ∈ clustersOfSize V 2,
      ∑ p ∈ Finset.univ.filter (fun p ↦ f p = m), h p = 2 * G.clusterTerm W m := by
    intro m hm; rw [mem_clustersOfSize] at hm
    have hex : ∃ u : V, 1 ≤ m u := by
      by_contra hall; push Not at hall
      have h0 : ∀ v, m v = 0 := fun v ↦ by have := hall v; omega
      simp [h0] at hm
    obtain ⟨u, hu⟩ := hex
    obtain ⟨v, hv⟩ := eq_single_one_of_sum_eq_one (by rw [sum_update_sub_one hu, hm])
    have hm_eq : m = Pi.single u 1 + Pi.single v 1 := funext fun w ↦ by
      have hw := congrFun hv w
      by_cases hwu : w = u
      · subst hwu; simp only [Function.update_self] at hw; simp [← hw]; omega
      · simp only [Function.update_of_ne hwu] at hw; simp [hw, hwu]
    subst hm_eq
    by_cases huv : u = v
    · subst huv
      have hm2 : (Pi.single u 1 + Pi.single u 1 : V → ℕ) = Pi.single u 2 :=
        funext fun w ↦ by by_cases hw : w = u <;> simp [hw]
      rw [hm2]
      have hfilt : Finset.univ.filter (fun p : V × V ↦ f p = Pi.single u 2) = {(u, u)} := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        refine ⟨fun hab ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by subst ha hb; exact hm2⟩
        · by_contra hne; have := congrFun hab a; simp [f, Pi.single_eq_of_ne hne] at this
        · by_contra hne; have := congrFun hab b; simp [f, Pi.single_eq_of_ne hne] at this
      rw [hfilt, Finset.sum_singleton, show h (u, u) = -W u ^ 2 by simp [h], clusterTerm_def,
        clusterCoeff_def, incompatGraph_single_two_ursellSum,
        Finset.prod_eq_single u (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw]) (by simp),
        Finset.prod_eq_single u (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw]) (by simp)]
      simp; ring
    · have huv' : u ≠ v := huv
      have hfilt : Finset.univ.filter (fun p : V × V ↦ f p = Pi.single u 1 + Pi.single v 1) =
          {(u, v), (v, u)} := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun hab ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact add_comm _ _]⟩
        have ha : a = u ∨ a = v := by
          by_contra hne; push Not at hne
          have := congrFun hab a
          simp [f, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2] at this
        have hb : b = u ∨ b = v := by
          by_contra hne; push Not at hne
          have := congrFun hab b
          simp [f, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2] at this
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · have := congrFun hab b; simp [f, huv'] at this
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · have := congrFun hab b; simp [f, huv'.symm] at this
      rw [hfilt, Finset.sum_pair (by simp [huv']), clusterTerm_def, clusterCoeff_def,
        incompatGraph_pair_ursellSum G huv']
      have hfac : ∏ w : V, (((Pi.single u 1 + Pi.single v 1 : V → ℕ) w).factorial : ℚ) = 1 :=
        Finset.prod_eq_one fun w _ ↦ by
          by_cases hwu : w = u
          · subst hwu; simp [Pi.single_eq_of_ne huv']
          · by_cases hwv : w = v
            · subst hwv; simp [Pi.single_eq_of_ne huv'.symm]
            · simp [Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hwv]
      have hprod : ∏ w : V, W w ^ (Pi.single u 1 + Pi.single v 1 : V → ℕ) w = W u * W v := by
        rw [← Finset.prod_subset (Finset.subset_univ ({u, v} : Finset V)) (fun w _ hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          simp [Pi.single_eq_of_ne hw.1, Pi.single_eq_of_ne hw.2]), Finset.prod_pair huv']
        simp [Pi.single_eq_of_ne huv', Pi.single_eq_of_ne huv'.symm]
      rw [hfac, hprod]
      by_cases hadj : G.Adj u v
      · simp only [h, huv', huv'.symm, ↓reduceIte, hadj, hadj.symm]; push_cast; ring
      · have hadj' : ¬ G.Adj v u := fun h' ↦ hadj h'.symm
        simp only [h, huv', huv'.symm, ↓reduceIte, hadj, hadj']; norm_num
  have h2 : 2 * G.clusterDegreeCoeff W 2 =
      -(∑ v : V, W v ^ 2 + ∑ v : V, ∑ u ∈ G.neighborFinset v, W v * W u) := by
    rw [← hsum_h, ← Finset.sum_fiberwise_of_maps_to hmaps h, clusterDegreeCoeff_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦ (hterm m hm).symm
  linear_combination (2⁻¹ : ℂ) * h2

/-- Single-vertex degree-`k` cluster coefficient formula: on a unique-vertex graph,
$\sum_{|m|=k} w_G(W, m) = \frac{(-1)^{k-1}}{k} W(\mathrm{default})^k$ for $k \ge 1$. -/
theorem clusterDegreeCoeff_unique [Fintype V] [DecidableEq V] [Unique V] (G : SimpleGraph V)
    (W : V → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    G.clusterDegreeCoeff W k = ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) * W default ^ k := by
  rw [clusterDegreeCoeff_def]
  have hset : clustersOfSize V k = {fun _ : V ↦ k} := by
    ext m; simp only [mem_clustersOfSize, Finset.mem_singleton, Fintype.sum_unique]
    exact ⟨fun h ↦ funext fun v ↦ by rw [Unique.eq_default v, h], fun h ↦ by rw [h]⟩
  rw [hset, Finset.sum_singleton, clusterTerm_def, clusterCoeff_def]
  let e : (⊤ : SimpleGraph (Fin k)) ≃g G.incompatGraph (fun _ : V ↦ k) :=
    { toFun := fun i ↦ ⟨default, i⟩
      invFun := fun x ↦ x.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, i⟩ ↦ Sigma.ext (Unique.eq_default v).symm HEq.rfl
      map_rel_iff' := fun {i j} ↦ by
        simp only [top_adj, incompatGraph_adj, ne_eq]
        exact ⟨fun h hij ↦ h.1 (by subst hij; rfl),
          fun hij ↦ ⟨fun h ↦ hij (by cases h; rfl), Or.inl rfl⟩⟩ }
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [← PaperLib.SimpleGraph.Iso.ursellSum_eq e, PaperLib.SimpleGraph.ursellSum_top,
    Fintype.card_fin, Fintype.prod_unique, Fintype.prod_unique]
  have hfac : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
    have hk' : k = (k - 1) + 1 := by omega
    have hkC : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast hk'.symm
    conv_lhs => rw [hk', Nat.factorial_succ]
    push_cast; rw [hkC]
  have hne : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast; rw [hfac]; field_simp [hne]

/-- The cluster series $F_G(\lambda) = \sum_{m : V \to \mathbb{N}} w_G(\lambda, m)$. -/
noncomputable def clusterSeries [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) : ℂ :=
  ∑' m : V → ℕ, G.clusterTerm lam m

/-- Unfolding identity for `SimpleGraph.clusterSeries`. -/
theorem clusterSeries_def [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) :
    G.clusterSeries lam = ∑' m : V → ℕ, G.clusterTerm lam m := by
  rfl

/-- Since the zero multi-index has cluster term `0`, `clusterSeries` equals the sum over nonzero
multi-indices. -/
theorem clusterSeries_eq_tsum_ne_zero [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) :
    G.clusterSeries lam = ∑' m : {m : V → ℕ // m ≠ 0}, G.clusterTerm lam m.1 := by
  rw [clusterSeries_def]
  exact (tsum_subtype_eq_of_support_subset (s := {m : V → ℕ | m ≠ 0})
    (fun _ hm h0 ↦ hm (by simp [h0]))).symm

end ClusterDefinitions

/-! ### 2. Multinomial Counting and Partition-to-Tuple Reduction -/

section PartitionCounting

variable {V : Type*}

private def sigmaFiberEquiv {n k : ℕ} {d : Fin k → ℕ}
    (σ : Fin n ≃ Σ j : Fin k, Fin (d j)) (j : Fin k) :
    {i : Fin n // (σ i).1 = j} ≃ Fin (d j) where
  toFun := fun ⟨i, hi⟩ ↦ Fin.cast (congrArg d hi) (σ i).2
  invFun := fun r ↦ ⟨σ.symm ⟨j, r⟩, by simp⟩
  left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| σ.injective <| by
    simp only [Equiv.apply_symm_apply]
    exact Sigma.ext hi.symm (by cases hi; rfl)
  right_inv := fun r ↦ Fin.ext <| by
    simp only [Fin.val_cast]
    exact congrArg (fun x : Σ j : Fin k, Fin (d j) ↦ x.2.1) (σ.apply_symm_apply ⟨j, r⟩)

private lemma card_fiber_colorings_mul_factorial {n k : ℕ} (d : Fin k → ℕ)
    (hd : ∑ j : Fin k, d j = n) :
    Fintype.card {c : Fin n → Fin k //
        ∀ j : Fin k, (Finset.univ.filter fun i : Fin n ↦ c i = j).card = d j} *
      ∏ j : Fin k, (d j).factorial = n.factorial := by
  let C := {c : Fin n → Fin k //
    ∀ j : Fin k, (Finset.univ.filter fun i : Fin n ↦ c i = j).card = d j}
  let E := Σ c : C, ∀ j : Fin k, {i : Fin n // c.1 i = j} ≃ Fin (d j)
  let e : (Fin n ≃ Σ j : Fin k, Fin (d j)) ≃ E :=
    { toFun := fun σ ↦
        ⟨⟨fun i ↦ (σ i).1, fun j ↦ by
            rw [← Fintype.card_subtype, Fintype.card_congr (sigmaFiberEquiv σ j),
              Fintype.card_fin]⟩,
          sigmaFiberEquiv σ⟩
      invFun := fun ⟨c, φ⟩ ↦
        { toFun := fun i ↦ ⟨c.1 i, φ (c.1 i) ⟨i, rfl⟩⟩
          invFun := fun ⟨j, r⟩ ↦ ((φ j).symm r).1
          left_inv := fun i ↦ by simp
          right_inv := fun ⟨j, r⟩ ↦ by
            dsimp only
            rcases hx : (φ j).symm r with ⟨i, hi⟩
            have h2 : φ j ⟨i, hi⟩ = r := hx ▸ (φ j).apply_symm_apply r
            cases hi
            exact Sigma.ext rfl (heq_of_eq h2) }
      left_inv := fun _ ↦ Equiv.ext fun _ ↦ Sigma.ext rfl (heq_of_eq rfl)
      right_inv := fun ⟨_, _⟩ ↦ Sigma.ext (Subtype.ext rfl) <|
        heq_of_eq <| funext fun _ ↦ Equiv.ext fun ⟨_, hi⟩ ↦ by cases hi; rfl }
  have h1 : Fintype.card (Fin n ≃ Σ j : Fin k, Fin (d j)) = n.factorial := by
    have eq1 : Fin n ≃ Σ j : Fin k, Fin (d j) := Fintype.equivOfCardEq (by simp [hd])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) eq1.symm),
      Fintype.card_perm, Fintype.card_fin]
  have h2 : Fintype.card E = Fintype.card C * ∏ j : Fin k, (d j).factorial := by
    rw [Fintype.card_sigma]
    have hconst : ∀ c : C,
        Fintype.card (∀ j : Fin k, {i : Fin n // c.1 i = j} ≃ Fin (d j)) =
          ∏ j : Fin k, (d j).factorial := fun c ↦ by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have eqj : {i : Fin n // c.1 i = j} ≃ Fin (d j) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_subtype, c.2 j, Fintype.card_fin])
      rw [Fintype.card_congr (Equiv.equivCongr eqj (Equiv.refl (Fin (d j)))),
        Fintype.card_perm, Fintype.card_fin]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← h2, ← Fintype.card_congr e, h1]

private noncomputable def finpartitionOfSurj {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (c : α → Fin k) (hsurj : Function.Surjective c) : Finpartition (Finset.univ : Finset α) where
  parts := Finset.univ.image fun j : Fin k ↦ Finset.univ.filter fun x : α ↦ c x = j
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxA hxB
    exact hAB (by rw [(Finset.mem_filter.mp hxA).2.symm.trans (Finset.mem_filter.mp hxB).2])
  sup_parts := by
    ext x; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, iff_true]
    exact ⟨_, ⟨c x, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq; obtain ⟨x, hx⟩ := hsurj j
    have hmem : x ∈ Finset.univ.filter fun y : α ↦ c y = j := by simp [hx]
    rw [heq] at hmem; exact Finset.notMem_empty x hmem

private lemma fiber_inj_of_surj {α : Type*} [Fintype α] {k : ℕ}
    {c : α → Fin k} (hsurj : Function.Surjective c) :
    Function.Injective (fun j : Fin k ↦ Finset.univ.filter fun x : α ↦ c x = j) := by
  intro i j hij; obtain ⟨x, hx⟩ := hsurj i
  have hmem : x ∈ (fun j : Fin k ↦ Finset.univ.filter fun y : α ↦ c y = j) i := by simp [hx]
  rw [hij] at hmem; exact hx.symm.trans (Finset.mem_filter.mp hmem).2

private lemma sum_finpartition_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {R : Type*} [CommSemiring R] (k : ℕ) (g : Finset α → R) :
    (k.factorial : R) *
        ∑ P : Finpartition (Finset.univ : Finset α) with P.parts.card = k,
          ∏ B ∈ P.parts, g B =
      ∑ c : {c : α → Fin k // Function.Surjective c},
        ∏ j : Fin k, g (Finset.univ.filter fun x : α ↦ c.1 x = j) := by
  classical
  let Surj := {c : α → Fin k // Function.Surjective c}
  let Φ : Surj → Finpartition (Finset.univ : Finset α) := fun c ↦ finpartitionOfSurj c.1 c.2
  have hmaps : ∀ c ∈ (Finset.univ : Finset Surj),
      Φ c ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset α) ↦ P.parts.card = k) :=
    fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only [Φ, finpartitionOfSurj]
      rw [Finset.card_image_of_injective _ (fiber_inj_of_surj c.2)]; simp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPcard : P.parts.card = k := (Finset.mem_filter.mp hP).2
  have hconst : ∀ c ∈ Finset.univ.filter (fun c : Surj ↦ Φ c = P),
      ∏ j : Fin k, g (Finset.univ.filter fun x : α ↦ c.1 x = j) = ∏ B ∈ P.parts, g B := by
    intro c hc; rw [← (Finset.mem_filter.mp hc).2]
    dsimp only [Φ, finpartitionOfSurj]
    exact (Finset.prod_image fun i _ j _ hij ↦ fiber_inj_of_surj c.2 hij).symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
  let fibEquiv : (P.parts ≃ Fin k) ≃ {c : Surj // Φ c = P} :=
    { toFun := fun σ ↦
        let c : α → Fin k := fun x ↦ σ ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩
        have hsurj : Function.Surjective c := fun j ↦ by
          obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts (σ.symm j).2
          have hsub : (⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩ : P.parts) = σ.symm j :=
            Subtype.ext (P.part_eq_of_mem (σ.symm j).2 hx)
          exact ⟨x, (congrArg σ hsub).trans (σ.apply_symm_apply j)⟩
        have hfib : ∀ j : Fin k,
            (Finset.univ.filter fun x : α ↦ c x = j) = (σ.symm j).1 := fun j ↦ by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
          refine ⟨fun hcx ↦ ?_, fun hx ↦ ?_⟩
          · have hsub : (⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩ : P.parts) = σ.symm j :=
              σ.injective (by simpa using hcx)
            have hval : P.part x = (σ.symm j).1 := congrArg Subtype.val hsub
            exact hval ▸ P.mem_part_self.mpr (Finset.mem_univ x)
          · have hsub : (⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩ : P.parts) = σ.symm j :=
              Subtype.ext (P.part_eq_of_mem (σ.symm j).2 hx)
            rw [hsub, σ.apply_symm_apply]
        ⟨⟨c, hsurj⟩, by
          ext B; simp only [Φ, finpartitionOfSurj, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (hfib j).symm ▸ (σ.symm j).2,
            fun hB ↦ ⟨σ ⟨B, hB⟩, by rw [hfib]; simp⟩⟩⟩
      invFun := fun ⟨⟨c, hsurj⟩, hPeq⟩ ↦
        { toFun := fun ⟨B, hB⟩ ↦ c (P.nonempty_of_mem_parts hB).choose
          invFun := fun j ↦ ⟨Finset.univ.filter fun x : α ↦ c x = j,
            hPeq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
          left_inv := fun ⟨B, hB⟩ ↦ Subtype.ext <| by
            dsimp only
            rcases Finset.mem_image.mp (hPeq.symm ▸ hB) with ⟨j, _, rfl⟩
            have hch : c (P.nonempty_of_mem_parts hB).choose = j :=
              (Finset.mem_filter.mp (P.nonempty_of_mem_parts hB).choose_spec).2
            rw [hch]
          right_inv := fun j ↦ by
            have hB : (Finset.univ.filter fun x : α ↦ c x = j) ∈ P.parts :=
              hPeq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
            exact (Finset.mem_filter.mp (P.nonempty_of_mem_parts hB).choose_spec).2 }
      left_inv := fun σ ↦ Equiv.ext fun ⟨B, hB⟩ ↦ by
        dsimp only
        have hsub : (⟨P.part (P.nonempty_of_mem_parts hB).choose,
            P.part_mem.mpr (Finset.mem_univ _)⟩ : P.parts) = ⟨B, hB⟩ :=
          Subtype.ext (P.part_eq_of_mem hB (P.nonempty_of_mem_parts hB).choose_spec)
        exact congrArg σ hsub
      right_inv := fun ⟨⟨c, hsurj⟩, hPeq⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
        dsimp only
        have hB : (Finset.univ.filter fun y : α ↦ c y = c x) ∈ P.parts :=
          hPeq ▸ Finset.mem_image.mpr ⟨c x, Finset.mem_univ _, rfl⟩
        have hpart : P.part x = Finset.univ.filter (fun y : α ↦ c y = c x) :=
          P.part_eq_of_mem hB (by simp)
        have hmem : (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ x))).choose ∈
            Finset.univ.filter (fun y : α ↦ c y = c x) :=
          hpart ▸ (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ x))).choose_spec
        exact (Finset.mem_filter.mp hmem).2 }
  rw [← Fintype.card_subtype, ← Fintype.card_congr fibEquiv]
  have eqP : P.parts ≃ Fin k := Fintype.equivOfCardEq (by simp [hPcard])
  rw [Fintype.card_congr (Equiv.equivCongr eqP (Equiv.refl (Fin k))),
    Fintype.card_perm, Fintype.card_fin]

/-- The finite set of ordered `k`-tuples of nonzero multiplicity vectors `t : Fin k → V → ℕ`
whose coordinatewise sum equals `M`. -/
def clusterTupleSet [Fintype V] [DecidableEq V] (M : V → ℕ) (k : ℕ) : Finset (Fin k → V → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦
    Fintype.piFinset fun v : V ↦ Finset.range (M v + 1)).filter
    (fun t : Fin k → V → ℕ ↦ (∀ j, t j ≠ 0) ∧ ∑ j : Fin k, t j = M)

/-- Unfolding identity for `SimpleGraph.clusterTupleSet`. -/
theorem clusterTupleSet_def [Fintype V] [DecidableEq V] (M : V → ℕ) (k : ℕ) :
    clusterTupleSet M k =
      (Fintype.piFinset fun _ : Fin k ↦
        Fintype.piFinset fun v : V ↦ Finset.range (M v + 1)).filter
        (fun t : Fin k → V → ℕ ↦ (∀ j, t j ≠ 0) ∧ ∑ j : Fin k, t j = M) := by
  rfl

/-- Membership characterization for `SimpleGraph.clusterTupleSet`. -/
@[simp]
theorem mem_clusterTupleSet [Fintype V] [DecidableEq V] {M : V → ℕ} {k : ℕ}
    {t : Fin k → V → ℕ} :
    t ∈ clusterTupleSet M k ↔ (∀ j, t j ≠ 0) ∧ ∑ j : Fin k, t j = M := by
  rw [clusterTupleSet_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mpr fun v ↦
    Finset.mem_range.mpr ?_, h⟩⟩
  have hv := congrFun h.2 v
  simp only [Finset.sum_apply] at hv
  have hle := Finset.single_le_sum (f := fun j' ↦ t j' v) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)
  omega

/-- Master multinomial identity relating unordered `Finpartition` sums on `Σ v, Fin (M v)` to
ordered `k`-tuple sums of nonzero multiplicity vectors summing to `M`. -/
theorem finpartition_sum_eq_sum_ordered_tuples [Fintype V] [DecidableEq V]
    {R : Type*} [Field R] [CharZero R] (M : V → ℕ) (k : ℕ) (g : (V → ℕ) → R) :
    (∏ v : V, ((M v).factorial : R))⁻¹ *
        ∑ P : Finpartition (Finset.univ : Finset (Σ v : V, Fin (M v))) with P.parts.card = k,
          ∏ B ∈ P.parts, g (fun v ↦ (B.filter (·.1 = v)).card) =
      (k.factorial : R)⁻¹ *
        ∑ t ∈ clusterTupleSet M k, ∏ j : Fin k, g (t j) / ∏ v : V, ((t j v).factorial : R) := by
  classical
  let α := Σ v : V, Fin (M v)
  let Surj := {c : α → Fin k // Function.Surjective c}
  let multOf : Surj → (Fin k → V → ℕ) := fun c j v ↦
    ((Finset.univ.filter fun x : α ↦ c.1 x = j).filter (·.1 = v)).card
  have hmult_eq : ∀ (c : Surj) (j : Fin k) (v : V),
      multOf c j v = (Finset.univ.filter fun i : Fin (M v) ↦ c.1 ⟨v, i⟩ = j).card := fun c j v ↦ by
    refine Finset.card_bij (fun x hx ↦ Fin.cast (congrArg M (Finset.mem_filter.mp hx).2) x.2)
      ?_ ?_ ?_
    · intro ⟨_, _⟩ hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨hc, rfl⟩; exact hc
    · intro ⟨_, _⟩ hx₁ ⟨_, _⟩ hx₂ heq
      rcases Finset.mem_filter.mp hx₁ with ⟨_, rfl⟩
      rcases Finset.mem_filter.mp hx₂ with ⟨_, rfl⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val heq)))
    · intro i hi; exact ⟨⟨v, i⟩, by simpa using hi, Fin.ext rfl⟩
  have hsum_mult : ∀ (c : Surj) (v : V), ∑ j : Fin k, multOf c j v = M v := fun c v ↦ by
    simp_rw [hmult_eq]
    simpa using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin (M v)))
      (Finset.univ : Finset (Fin k)) (fun i ↦ c.1 ⟨v, i⟩)
  have hmaps : ∀ c ∈ (Finset.univ : Finset Surj), multOf c ∈ clusterTupleSet M k := fun c _ ↦ by
    refine mem_clusterTupleSet.mpr ⟨fun j h0 ↦ ?_, funext fun v ↦ by
      simpa [Finset.sum_apply] using hsum_mult c v⟩
    obtain ⟨⟨v, i⟩, hvi⟩ := c.2 j
    have hpos : 0 < multOf c j v := by rw [hmult_eq]; exact Finset.card_pos.mpr ⟨i, by simp [hvi]⟩
    have hv0 : multOf c j v = 0 := congrFun h0 v
    omega
  have hfib_card : ∀ t ∈ clusterTupleSet M k,
      (Finset.univ.filter (fun c : Surj ↦ multOf c = t)).card *
        ∏ j : Fin k, ∏ v : V, (t j v).factorial = ∏ v : V, (M v).factorial := fun t ht ↦ by
    have ht' := mem_clusterTupleSet.mp ht
    let S := ∀ v : V, {cv : Fin (M v) → Fin k //
      ∀ j : Fin k, (Finset.univ.filter fun i : Fin (M v) ↦ cv i = j).card = t j v}
    let eS : {c : Surj // multOf c = t} ≃ S :=
      { toFun := fun ⟨c, hmt⟩ v ↦ ⟨fun i ↦ c.1 ⟨v, i⟩, fun j ↦ by rw [← hmult_eq c j v, hmt]⟩
        invFun := fun f ↦
          let c : α → Fin k := fun ⟨v, i⟩ ↦ (f v).1 i
          have hsurj : Function.Surjective c := fun j ↦ by
            have hex : ∃ v : V, t j v ≠ 0 := by
              by_contra hall; push Not at hall; exact ht'.1 j (funext hall)
            obtain ⟨v, hv⟩ := hex
            obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [(f v).2 j]; omega)
            exact ⟨⟨v, i⟩, by simpa [c] using hi⟩
          ⟨⟨c, hsurj⟩, funext fun j ↦ funext fun v ↦ by
            rw [hmult_eq ⟨c, hsurj⟩ j v]; exact (f v).2 j⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eS, Fintype.card_pi, Finset.prod_comm,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ card_fiber_colorings_mul_factorial (fun j ↦ t j v) ?_
    simpa [Finset.sum_apply] using congrFun ht'.2 v
  have hmain :
      (k.factorial : R) *
          ∑ P : Finpartition (Finset.univ : Finset α) with P.parts.card = k,
            ∏ B ∈ P.parts, g (fun v ↦ (B.filter (·.1 = v)).card) =
        (∏ v : V, ((M v).factorial : R)) *
          ∑ t ∈ clusterTupleSet M k,
            ∏ j : Fin k, g (t j) / ∏ v : V, ((t j v).factorial : R) := by
    rw [sum_finpartition_card_eq k (fun B : Finset α ↦ g (fun v ↦ (B.filter (·.1 = v)).card)),
      ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hconst : ∀ c ∈ Finset.univ.filter (fun c : Surj ↦ multOf c = t),
        ∏ j : Fin k, g (fun v ↦ ((Finset.univ.filter fun x : α ↦ c.1 x = j).filter
            (·.1 = v)).card) = ∏ j : Fin k, g (t j) := fun c hc ↦
      Finset.prod_congr rfl fun j _ ↦ congrArg g (congrFun (Finset.mem_filter.mp hc).2 j)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.prod_div_distrib]
    have hcardR : ((Finset.univ.filter (fun c : Surj ↦ multOf c = t)).card : R) *
        ∏ j : Fin k, ∏ v : V, ((t j v).factorial : R) = ∏ v : V, ((M v).factorial : R) := by
      exact_mod_cast hfib_card t ht
    have hden_ne : (∏ j : Fin k, ∏ v : V, ((t j v).factorial : R)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hden_ne]; rw [← hcardR]; ring
  have hk_ne : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hM_ne : (∏ v : V, ((M v).factorial : R)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 := congrArg (fun x : R ↦ (∏ v : V, ((M v).factorial : R))⁻¹ * ((k.factorial : R)⁻¹ * x))
    hmain
  field_simp [hk_ne, hM_ne] at h1 ⊢
  exact h1

end PartitionCounting

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Concrete witness: the degree-`2` cluster coefficient of $K_2$ at constant unit fugacity
equals `-2`. -/
theorem clusterDegreeCoeff_top_fin_two_two :
    (⊤ : SimpleGraph (Fin 2)).clusterDegreeCoeff (fun _ ↦ (1 : ℂ)) 2 = -2 := by
  rw [clusterDegreeCoeff_two]
  have hnbr : ∀ v : Fin 2, ∑ _u ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset v, (1 : ℂ) = 1 := by
    intro v
    have hc : ((⊤ : SimpleGraph (Fin 2)).neighborFinset v).card = 1 := by
      fin_cases v <;> decide
    simp only [Finset.sum_const, hc, one_smul]
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, hnbr]
  norm_num

/-- Concrete witness: the degree-`2` cluster coefficient of the edgeless graph on `Fin 2` at
constant unit fugacity equals `-1`. -/
theorem clusterDegreeCoeff_bot_fin_two_two :
    (⊥ : SimpleGraph (Fin 2)).clusterDegreeCoeff (fun _ ↦ (1 : ℂ)) 2 = -1 := by
  rw [clusterDegreeCoeff_two]
  simp

/-- Concrete witness: on a single vertex, the degree-`2` cluster coefficient at unit fugacity
equals `-1 / 2`. -/
theorem clusterDegreeCoeff_bot_fin_one_two :
    (⊥ : SimpleGraph (Fin 1)).clusterDegreeCoeff (fun _ ↦ (1 : ℂ)) 2 = -1 / 2 := by
  rw [clusterDegreeCoeff_unique (hk := by decide)]
  norm_num

end Witnesses

end SimpleGraph
