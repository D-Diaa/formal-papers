/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.GreenBounds
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Lazy Cayley Graphs and the Discrete Heisenberg Group

Left-invariant lazy Cayley graphs $(G, \mu_S)$ on infinite groups, upgrade of metric volume
doubling to the scale-invariant discrete $L^2$ Poincaré inequality $\mathrm{PI}(2)$ via geodesic
word telescoping, and specialization to the discrete Heisenberg group
$\mathbb{H}_3(\mathbb{Z}) = \mathrm{HeisenbergGroup}(\mathbb{Z})$ establishing standard
weighted-graph regularity, homogeneous quartic ball-volume growth $V(4)$, volume doubling, and
$\mathrm{PI}(2)$.

## Main declarations

* **General lazy Cayley graphs**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyWeight_self`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyWeight_symm`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.cayleyWeight_mul_left`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphAdj_cayleyWeight_adj_iff`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphDist_cayleyWeight_mul_left`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.vertexWeight_cayleyWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.volumeBall_cayleyWeight_eq_one`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isStandardWeightedGraph_cayleyWeight`, and
  `hasPoincareInequality_cayleyWeight_of_hasVolumeDoubling` (in
  `PaperLib.ProbabilityTheory.WeightedGraphWalk`; discrete $L^2$ Poincaré inequality).
* **Discrete Heisenberg group $\mathbb{H}_3(\mathbb{Z})$**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heisenbergGenA`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heisenbergGenB`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heisenbergGenC`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heisenbergGenC_eq_commutator`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heisenbergGenSet`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.inv_mem_heisenbergGenSet`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.one_notMem_heisenbergGenSet`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.closure_heisenbergGenSet_eq_top`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heisenbergWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heisenbergWeight_self`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heisenbergWeight_symm`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.heisenbergWeight_mul_left`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphDist_heisenbergWeight_mul_left`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.volumeBall_heisenbergWeight_eq_one`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.vertexWeight_heisenbergWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isStandardWeightedGraph_heisenbergWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeGrowth_heisenbergWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeDoubling_heisenbergWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasPoincareInequality_heisenbergWeight`.

## References

* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, Cambridge University Press (2017),
  doi:10.1017/9781107415690.
* T. Delmotte, *Parabolic Harnack inequality and estimates of Markov chains on graphs*,
  Rev. Mat. Iberoam. 15 (1999), 181–232, doi:10.4171/RMI/254.
* W. Hebisch and L. Saloff-Coste, *Gaussian estimates for Markov chains and random walks on
  groups*, Ann. Probab. 21 (1993), 673–709, doi:10.1214/aop/1176989263.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge University Press (2000),
  doi:10.1017/cbo9780511470967.
-/

public section

open TauCeti

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: General Lazy Cayley Graphs and $\mathrm{PI}(2)$ from Volume Doubling -/

section Aux

private lemma walk_dist_getVert_le {V : Type*} {Γ : SimpleGraph V} {u v : V}
    (w : Γ.Walk u v) : ∀ j ≤ w.length, Γ.dist u (w.getVert j) ≤ j
  | 0, _ => by simp
  | j + 1, hj1 => by
    have hadj : Γ.Adj (w.getVert j) (w.getVert (j + 1)) :=
      w.adj_getVert_succ (Nat.lt_of_succ_le hj1)
    have htri := hadj.reachable.dist_triangle_right u
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    exact le_trans htri (Nat.succ_le_succ (walk_dist_getVert_le w j (Nat.le_of_succ_le hj1)))

private lemma sum_range_sub_apply (g : ℕ → ℝ) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, (g j - g (j + 1)) = g 0 - g k
  | 0 => by simp
  | k + 1 => by rw [Finset.sum_range_succ, sum_range_sub_apply g k]; ring

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, (a i) ^ 2) - 2 * (∑ i ∈ s, a i) ^ 2 := by
    have hterm : ∀ i j : ι, (a i - a j) ^ 2 = (a i) ^ 2 + (a j) ^ 2 - 2 * a i * a j :=
      fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    have hcross : ∑ i ∈ s, ∑ j ∈ s, 2 * a i * a j = 2 * (∑ i ∈ s, a i) ^ 2 := by
      calc ∑ i ∈ s, ∑ j ∈ s, 2 * a i * a j
          = ∑ i ∈ s, (2 * a i) * ∑ j ∈ s, a j :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum s a (2 * a i)).symm
        _ = (∑ i ∈ s, 2 * a i) * ∑ j ∈ s, a j := (Finset.sum_mul s _ _).symm
        _ = 2 * (∑ i ∈ s, a i) ^ 2 := by rw [← Finset.mul_sum]; ring
    rw [hcross, ← Finset.mul_sum]
    ring
  linarith

end Aux

section CayleyGraph

variable {G : Type*} [Group G]

/-- Lazy Cayley graph edge weight $\mu_S(f, g)$ on a group $G$ associated to a subset
$S \subseteq G$: equal to $1$ if $f = g$ or $g^{-1} f \in S$, and $0$ otherwise. -/
noncomputable def cayleyWeight (S : Set G) (f g : G) : ℝ := by
  classical exact if f = g ∨ g⁻¹ * f ∈ S then 1 else 0

lemma cayleyWeight_def (S : Set G) (f g : G) :
    cayleyWeight S f g = (by classical exact if f = g ∨ g⁻¹ * f ∈ S then 1 else 0) := by rfl

/-- Unit self-loop weight $\mu_S(g, g) = 1$ on any lazy Cayley graph. -/
@[simp, grind =]
theorem cayleyWeight_self (S : Set G) (g : G) : cayleyWeight S g g = 1 := by
  classical simp [cayleyWeight_def]

/-- Symmetry $\mu_S(f, g) = \mu_S(g, f)$ of `cayleyWeight` whenever $S$ is closed under group
inversion. -/
theorem cayleyWeight_symm {S : Set G} (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) (f g : G) :
    cayleyWeight S f g = cayleyWeight S g f := by
  classical
  rw [cayleyWeight_def, cayleyWeight_def]
  have hiff : (f = g ∨ g⁻¹ * f ∈ S) ↔ (g = f ∨ f⁻¹ * g ∈ S) := by
    constructor <;> rintro (rfl | h)
    exacts [Or.inl rfl, Or.inr (by simpa [mul_inv_rev] using hs_symm _ h),
      Or.inl rfl, Or.inr (by simpa [mul_inv_rev] using hs_symm _ h)]
  simp only [hiff]

/-- Left-invariance $\mu_S(k f, k g) = \mu_S(f, g)$ of `cayleyWeight` under left group
translations. -/
theorem cayleyWeight_mul_left (S : Set G) (k f g : G) :
    cayleyWeight S (k * f) (k * g) = cayleyWeight S f g := by
  classical
  rw [cayleyWeight_def, cayleyWeight_def]
  have hmul : (k * g)⁻¹ * (k * f) = g⁻¹ * f := by group
  simp only [mul_right_inj, hmul]

/-- On a lazy Cayley graph with symmetric $S$ and $1 \notin S$, two vertices $f, g$ are adjacent in
`graphAdj (cayleyWeight S)` if and only if $f^{-1} g \in S$. -/
theorem graphAdj_cayleyWeight_adj_iff {S : Set G} (h1 : (1 : G) ∉ S)
    (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) (f g : G) :
    (graphAdj (cayleyWeight S)).Adj f g ↔ f⁻¹ * g ∈ S := by
  classical
  rw [graphAdj_adj_iff_of_symm (cayleyWeight_symm hs_symm), cayleyWeight_symm hs_symm f g,
    cayleyWeight_def]
  refine ⟨fun ⟨hne, hpos⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · split_ifs at hpos with hor
    · exact hor.resolve_left hne.symm
    · linarith
  · have hne : f ≠ g := fun hfg ↦ h1 (by simpa [hfg] using hmem)
    rw [ite_eq_left (Or.inr hmem)]
    exact ⟨hne, zero_lt_one⟩

private def mulLeftEquiv (k : G) : G ≃ G where
  toFun := (k * ·)
  invFun := (k⁻¹ * ·)
  left_inv := inv_mul_cancel_left k
  right_inv := mul_inv_cancel_left k

@[simp]
private lemma mulLeftEquiv_apply (k x : G) : mulLeftEquiv k x = k * x := rfl

private def cayleyMulLeftIso (S : Set G) (k : G) :
    graphAdj (cayleyWeight S) ≃g graphAdj (cayleyWeight S) where
  toEquiv := mulLeftEquiv k
  map_rel_iff' {f g} := by
    simp only [mulLeftEquiv_apply, graphAdj_adj_iff, ne_eq, mul_right_inj, cayleyWeight_mul_left]

/-- Left-invariance $d_{\mu_S}(k f, k g) = d_{\mu_S}(f, g)$ of combinatorial shortest-path
distance on `cayleyWeight S`. -/
theorem graphDist_cayleyWeight_mul_left (S : Set G) (k f g : G) :
    graphDist (cayleyWeight S) (k * f) (k * g) = graphDist (cayleyWeight S) f g := by
  rw [graphDist_def, graphDist_def, SimpleGraph.dist, SimpleGraph.dist]
  exact congrArg ENat.toNat ((cayleyMulLeftIso S k).edist_eq f g)

private lemma vertexWeight_cayleyWeight_mul_left (S : Set G) (k g : G) :
    vertexWeight (cayleyWeight S) (k * g) = vertexWeight (cayleyWeight S) g := by
  rw [vertexWeight_def, vertexWeight_def, ← (mulLeftEquiv k).tsum_eq]
  exact tsum_congr fun f ↦ cayleyWeight_mul_left S k g f

/-- For any finite subset $S \subseteq G$ with $1 \notin S$, every vertex of $(G, \mu_S)$ has
constant vertex weight $1 + |S|$. -/
theorem vertexWeight_cayleyWeight {S : Set G} (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (g : G) :
    vertexWeight (cayleyWeight S) g = 1 + (hs_fin.toFinset.card : ℝ) := by
  classical
  let N : Finset G := insert g (hs_fin.toFinset.image fun s ↦ g * s⁻¹)
  have hmem : ∀ f : G, f ∈ N ↔ g = f ∨ f⁻¹ * g ∈ S := fun f ↦ by
    simp only [N, Finset.mem_insert, Finset.mem_image, hs_fin.mem_toFinset]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (by simpa [mul_inv_rev] using hs)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr ⟨f⁻¹ * g, h, by group⟩
  have hg_not : g ∉ hs_fin.toFinset.image (fun s ↦ g * s⁻¹) := by
    simp only [Finset.mem_image, hs_fin.mem_toFinset, not_exists, not_and]
    intro s hs hgs
    have hs1 : s = 1 := inv_eq_one.mp (mul_left_cancel (a := g) (by simpa using hgs))
    exact h1 (hs1 ▸ hs)
  have hinj : Function.Injective (fun s : G ↦ g * s⁻¹) := fun s₁ s₂ h ↦
    inv_injective (mul_left_cancel h)
  have hcard : N.card = 1 + hs_fin.toFinset.card := by
    rw [Finset.card_insert_of_notMem hg_not, Finset.card_image_of_injective _ hinj, Nat.add_comm]
  rw [vertexWeight_def, tsum_eq_sum (s := N)]
  · have hval : ∀ f ∈ N, cayleyWeight S g f = 1 := fun f hf ↦ by
      rw [cayleyWeight_def, ite_eq_left_iff]
      exact fun hnot ↦ absurd ((hmem f).mp hf) hnot
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_add,
      Nat.cast_one]
  · intro f hf
    rw [cayleyWeight_def, ite_eq_right_iff]
    exact fun h ↦ absurd ((hmem f).mpr h) hf

/-- Left-invariance of ball volumes on a lazy Cayley graph:
$V_{\mu_S}(g, r) = V_{\mu_S}(1, r)$ for all $g \in G$ and $r \in \mathbb{R}$. -/
theorem volumeBall_cayleyWeight_eq_one (S : Set G) (g : G) (r : ℝ) :
    volumeBall (cayleyWeight S) g r = volumeBall (cayleyWeight S) 1 r := by
  rw [volumeBall_def, volumeBall_def, ← (mulLeftEquiv g).tsum_eq]
  refine tsum_congr fun z ↦ ?_
  rw [mulLeftEquiv_apply]
  have hmem : g * z ∈ closedBall (cayleyWeight S) g r ↔ z ∈ closedBall (cayleyWeight S) 1 r := by
    simp only [mem_closedBall_iff]
    have hd : graphDist (cayleyWeight S) g (g * z) = graphDist (cayleyWeight S) 1 z := by
      simpa using graphDist_cayleyWeight_mul_left S g 1 z
    rw [hd]
  by_cases hz : z ∈ closedBall (cayleyWeight S) 1 r
  · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz,
      vertexWeight_cayleyWeight_mul_left]
  · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]

/-- On any infinite group $G$, the lazy Cayley weight `cayleyWeight S` associated to a finite
symmetric generating set $S \subseteq G$ with $1 \notin S$ defines a standard weighted graph. -/
theorem isStandardWeightedGraph_cayleyWeight [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) :
    IsStandardWeightedGraph (cayleyWeight S) := by
  classical
  let m : ℝ := 1 + (hs_fin.toFinset.card : ℝ)
  have hm_pos : 0 < m := by positivity
  have hμ : IsWeightedGraph (cayleyWeight S) := by
    rw [isWeightedGraph_iff]
    refine ⟨fun _ _ ↦ by rw [cayleyWeight_def]; split_ifs <;> norm_num,
      cayleyWeight_symm hs_symm, fun g ↦ ?_,
      fun g ↦ by rw [vertexWeight_cayleyWeight hs_fin h1 g]; exact hm_pos⟩
    refine summable_of_hasFiniteSupport <|
      (insert g (hs_fin.toFinset.image (g * ·))).finite_toSet.subset fun f hf ↦ ?_
    rw [Finset.mem_coe]
    by_contra hnot
    apply hf
    rw [cayleyWeight_symm hs_symm g f, cayleyWeight_def, ite_eq_right_iff]
    rintro (rfl | hs)
    · exact False.elim (hnot (Finset.mem_insert_self f _))
    · exact False.elim (hnot (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨g⁻¹ * f, hs_fin.mem_toFinset.mpr hs, by simp⟩)))
  have hs_card_pos : 0 < hs_fin.toFinset.card := by
    by_contra h0
    have hemp : S = ∅ := by
      ext s
      simp [← hs_fin.mem_toFinset, Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)]
    have hbot : (⊤ : Subgroup G) = ⊥ := by rw [← hgen, hemp, Subgroup.closure_empty]
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact hx (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x))
  have hm_gt_one : 1 < m := by
    have h1le : (1 : ℝ) ≤ (hs_fin.toFinset.card : ℝ) := by exact_mod_cast hs_card_pos
    linarith
  have hcw : HasControlledWeights (cayleyWeight S) := by
    rw [hasControlledWeights_iff]
    refine ⟨m, hm_gt_one, fun x y hxy ↦ ?_⟩
    have hmem : x⁻¹ * y ∈ S := (graphAdj_cayleyWeight_adj_iff h1 hs_symm x y).mp hxy
    have hw1 : cayleyWeight S x y = 1 := by
      rw [cayleyWeight_symm hs_symm x y, cayleyWeight_def, ite_eq_left (Or.inr hmem)]
    rw [markovKernel_def, hw1, vertexWeight_cayleyWeight hs_fin h1 x]
  have hlazy : IsUniformlyLazy (cayleyWeight S) := by
    rw [isUniformlyLazy_iff]
    refine ⟨1 / m, by positivity, fun x ↦ ?_⟩
    rw [markovKernel_def, cayleyWeight_self, vertexWeight_cayleyWeight hs_fin h1 x]
  have hreach_mul : ∀ (k u v : G), (graphAdj (cayleyWeight S)).Reachable u v →
      (graphAdj (cayleyWeight S)).Reachable (k * u) (k * v) := by
    rintro k u v ⟨p⟩
    exact ⟨p.map (cayleyMulLeftIso S k).toHom⟩
  have hreach1 : ∀ g : G, (graphAdj (cayleyWeight S)).Reachable 1 g := fun g ↦ by
    have hg : g ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction (fun s hs ↦ ?_) (SimpleGraph.Reachable.refl 1)
      (fun x y _ _ ihx ihy ↦ ?_) (fun x _ ihx ↦ ?_) hg
    · exact ((graphAdj_cayleyWeight_adj_iff h1 hs_symm 1 s).mpr (by simpa using hs)).reachable
    · have hry : (graphAdj (cayleyWeight S)).Reachable x (x * y) := by
        simpa using hreach_mul x 1 y ihy
      exact ihx.trans hry
    · have hrx : (graphAdj (cayleyWeight S)).Reachable x⁻¹ 1 := by
        simpa using hreach_mul x⁻¹ 1 x ihx
      exact hrx.symm
  have hconn : (graphAdj (cayleyWeight S)).Connected :=
    ⟨fun f g ↦ (hreach1 f).symm.trans (hreach1 g)⟩
  rw [isStandardWeightedGraph_iff]
  exact ⟨hμ, inferInstance, hconn, hcw, hlazy⟩

/-- Every lazy Cayley graph $(G, \mu_S)$ on an infinite group with finite symmetric generating set
$S \not\ni 1$ satisfying volume doubling also satisfies the scale-invariant discrete $L^2$
Poincaré inequality $\mathrm{PI}(2)$ (with ball dilation factor $3$). -/
theorem hasPoincareInequality_cayleyWeight_of_hasVolumeDoubling [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) (hvd : HasVolumeDoubling (cayleyWeight S)) :
    HasPoincareInequality (cayleyWeight S) 2 := by
  classical
  let μ := cayleyWeight S
  have hstd : IsStandardWeightedGraph μ :=
    isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen
  have hμ : IsWeightedGraph μ := hstd.isWeightedGraph
  let m : ℝ := 1 + (hs_fin.toFinset.card : ℝ)
  have hm_pos : 0 < m := by positivity
  have hvw : ∀ x : G, vertexWeight μ x = m := vertexWeight_cayleyWeight hs_fin h1
  rcases (hasVolumeDoubling_iff μ).mp hvd with ⟨C_D, hCD, hvd_bound⟩
  rw [hasPoincareInequality_iff_finset hμ hstd.hasControlledWeights hstd.connected 2]
  refine ⟨2 * m * C_D, 3, by positivity, by norm_num, fun f x₀ r hr ↦ ?_⟩
  let hfin_r := finite_closedBall hμ hstd.hasControlledWeights hstd.connected x₀ r
  let B := hfin_r.toFinset
  let hfin_3r := finite_closedBall hμ hstd.hasControlledWeights hstd.connected x₀ (3 * r)
  let B3 := hfin_3r.toFinset
  let E : ℝ := ∑ u ∈ B3, ∑ v ∈ B3, (f u - f v) ^ 2 * μ u v
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hμ.nonneg u v)
  have hr2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := Real.rpow_natCast r 2
  rw [hr2]
  by_cases hr1 : r < 1
  · rw [sum_sq_sub_ballAvg_eq_pairwise hμ f hr.le hfin_r]
    have hsingle : ∀ x ∈ B, x = x₀ := fun x hx ↦ by
      have hd : (graphDist μ x₀ x : ℝ) ≤ r := (mem_closedBall_iff μ x₀ x r).mp
        (hfin_r.mem_toFinset.mp hx)
      have hd0 : graphDist μ x₀ x = 0 := by
        by_contra hne0
        have h1_le : (1 : ℝ) ≤ (graphDist μ x₀ x : ℝ) :=
          Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hne0)
        linarith
      exact ((graphDist_eq_zero_iff hstd.connected).mp hd0).symm
    have hzero : ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 * (vertexWeight μ x * vertexWeight μ y) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
        rw [hsingle x hx, hsingle y hy, sub_self]; ring
    rw [hzero, mul_zero]
    positivity
  · push Not at hr1
    let hfin_1_2r := finite_closedBall hμ hstd.hasControlledWeights hstd.connected 1 (2 * r)
    let B1_2r := hfin_1_2r.toFinset
    have hreindex : ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 ≤
        ∑ z ∈ B1_2r, ∑ x ∈ B, (f x - f (x * z)) ^ 2 := by
      rw [Finset.sum_comm (s := B1_2r) (t := B)]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hx_dist : (graphDist μ x₀ x : ℝ) ≤ r :=
        (mem_closedBall_iff μ x₀ x r).mp (hfin_r.mem_toFinset.mp hx)
      have hsub : B ⊆ B1_2r.image (fun z ↦ x * z) := fun y hy ↦ by
        have hy_dist : (graphDist μ x₀ y : ℝ) ≤ r :=
          (mem_closedBall_iff μ x₀ y r).mp (hfin_r.mem_toFinset.mp hy)
        refine Finset.mem_image.mpr ⟨x⁻¹ * y, hfin_1_2r.mem_toFinset.mpr ?_, by simp⟩
        rw [mem_closedBall_iff]
        have hd_eq : graphDist μ 1 (x⁻¹ * y) = graphDist μ x y := by
          simpa using (graphDist_cayleyWeight_mul_left S x 1 (x⁻¹ * y)).symm
        have htri : graphDist μ x y ≤ graphDist μ x₀ x + graphDist μ x₀ y := by
          simpa [graphDist_comm μ x x₀] using graphDist_triangle hstd.connected x x₀ y
        have htri_r : (graphDist μ x y : ℝ) ≤ (graphDist μ x₀ x : ℝ) + (graphDist μ x₀ y : ℝ) := by
          exact_mod_cast htri
        rw [hd_eq]
        linarith
      calc ∑ y ∈ B, (f x - f y) ^ 2
          ≤ ∑ y ∈ B1_2r.image (fun z ↦ x * z), (f x - f y) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        _ = ∑ z ∈ B1_2r, (f x - f (x * z)) ^ 2 :=
            Finset.sum_image fun z₁ _ z₂ _ h ↦ mul_left_cancel h
    have hz_bound : ∀ z ∈ B1_2r, ∑ x ∈ B, (f x - f (x * z)) ^ 2 ≤ 4 * r ^ 2 * E := by
      intro z hz
      have hz_dist : (graphDist μ 1 z : ℝ) ≤ 2 * r :=
        (mem_closedBall_iff μ 1 z (2 * r)).mp (hfin_1_2r.mem_toFinset.mp hz)
      obtain ⟨p, hp⟩ := hstd.connected.exists_walk_length_eq_dist 1 z
      let k := p.length
      have hk_eq : k = graphDist μ 1 z := by rw [graphDist_def]; exact hp
      have hk_le : (k : ℝ) ≤ 2 * r := hk_eq ▸ hz_dist
      have htele : ∀ x ∈ B, (f x - f (x * z)) ^ 2 ≤
          (2 * r) * ∑ j ∈ Finset.range k,
            (f (x * p.getVert j) - f (x * p.getVert (j + 1))) ^ 2 := by
        intro x _
        have hsum_eq : ∑ j ∈ Finset.range k,
            (f (x * p.getVert j) - f (x * p.getVert (j + 1))) = f x - f (x * z) := by
          have h := sum_range_sub_apply (fun j ↦ f (x * p.getVert j)) k
          simpa [k, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using h
        have hcs := sq_sum_le_card_mul_sum_sq (Finset.range k)
          (fun j ↦ f (x * p.getVert j) - f (x * p.getVert (j + 1)))
        rw [hsum_eq, Finset.card_range] at hcs
        exact le_trans hcs (mul_le_mul_of_nonneg_right hk_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hstep_le : ∀ j ∈ Finset.range k,
          ∑ x ∈ B, (f (x * p.getVert j) - f (x * p.getVert (j + 1))) ^ 2 ≤ E := by
        intro j hj
        have hj_lt : j < k := Finset.mem_range.mp hj
        let ψ : G → G × G := fun x ↦ (x * p.getVert j, x * p.getVert (j + 1))
        have hψ_inj : Function.Injective ψ := fun x₁ x₂ h ↦ mul_right_cancel (Prod.mk.inj h).1
        have hadj_j : (graphAdj μ).Adj (p.getVert j) (p.getVert (j + 1)) :=
          p.adj_getVert_succ hj_lt
        have hw_j : cayleyWeight S (p.getVert j) (p.getVert (j + 1)) = 1 := by
          have hmem_j := (graphAdj_cayleyWeight_adj_iff h1 hs_symm _ _).mp hadj_j
          rw [cayleyWeight_symm hs_symm, cayleyWeight_def, ite_eq_left (Or.inr hmem_j)]
        have hvert_in_B3 : ∀ x ∈ B, ∀ i ≤ k, x * p.getVert i ∈ B3 := by
          intro x hx i hi
          have hx_dist : (graphDist μ x₀ x : ℝ) ≤ r :=
            (mem_closedBall_iff μ x₀ x r).mp (hfin_r.mem_toFinset.mp hx)
          have hdi : graphDist μ 1 (p.getVert i) ≤ k := by
            rw [graphDist_def]
            exact le_trans (walk_dist_getVert_le p i hi) hi
          have hdx : graphDist μ x (x * p.getVert i) = graphDist μ 1 (p.getVert i) := by
            simpa using graphDist_cayleyWeight_mul_left S x 1 (p.getVert i)
          have htri := graphDist_triangle hstd.connected x₀ x (x * p.getVert i)
          have htri_r : (graphDist μ x₀ (x * p.getVert i) : ℝ) ≤
              (graphDist μ x₀ x : ℝ) + (graphDist μ 1 (p.getVert i) : ℝ) := by
            rw [← hdx]; exact_mod_cast htri
          have hdi_r : (graphDist μ 1 (p.getVert i) : ℝ) ≤ 2 * r :=
            le_trans (by exact_mod_cast hdi) hk_le
          exact hfin_3r.mem_toFinset.mpr ((mem_closedBall_iff μ x₀ _ (3 * r)).mpr (by linarith))
        have hψ_sub : B.image ψ ⊆ B3 ×ˢ B3 := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
          exact Finset.mem_product.mpr ⟨hvert_in_B3 x hx j (Nat.le_of_lt hj_lt),
            hvert_in_B3 x hx (j + 1) hj_lt⟩
        let gprod : G × G → ℝ := fun q ↦ (f q.1 - f q.2) ^ 2 * μ q.1 q.2
        have hterm_eq : ∀ x ∈ B,
            (f (x * p.getVert j) - f (x * p.getVert (j + 1))) ^ 2 = gprod (ψ x) := by
          intro x _
          change _ = _ * cayleyWeight S (x * p.getVert j) (x * p.getVert (j + 1))
          rw [cayleyWeight_mul_left, hw_j, mul_one]
        calc ∑ x ∈ B, (f (x * p.getVert j) - f (x * p.getVert (j + 1))) ^ 2
            = ∑ x ∈ B, gprod (ψ x) := Finset.sum_congr rfl hterm_eq
          _ = ∑ q ∈ B.image ψ, gprod q :=
              (Finset.sum_image (f := gprod) fun x₁ _ x₂ _ h ↦ hψ_inj h).symm
          _ ≤ ∑ q ∈ B3 ×ˢ B3, gprod q :=
              Finset.sum_le_sum_of_subset_of_nonneg hψ_sub
                fun q _ _ ↦ mul_nonneg (sq_nonneg _) (hμ.nonneg q.1 q.2)
          _ = E := Finset.sum_product B3 B3 gprod
      calc ∑ x ∈ B, (f x - f (x * z)) ^ 2
          ≤ ∑ x ∈ B, (2 * r) * ∑ j ∈ Finset.range k,
              (f (x * p.getVert j) - f (x * p.getVert (j + 1))) ^ 2 :=
            Finset.sum_le_sum htele
        _ = (2 * r) * ∑ j ∈ Finset.range k,
              ∑ x ∈ B, (f (x * p.getVert j) - f (x * p.getVert (j + 1))) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (2 * r) * ∑ _ ∈ Finset.range k, E :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_le) (by positivity)
        _ = (2 * r) * ((k : ℝ) * E) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * r) * ((2 * r) * E) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk_le hE_nonneg) (by positivity)
        _ = 4 * r ^ 2 * E := by ring
    have hB1_vol : (B1_2r.card : ℝ) * m = volumeBall μ 1 (2 * r) := by
      rw [volumeBall_eq_sum_finset hfin_1_2r]
      simp [B1_2r, hvw, Finset.sum_const, nsmul_eq_mul]
    have hV1r_pos : 0 < volumeBall μ 1 r := hstd.volumeBall_pos 1 hr.le
    have hVx0_eq : volumeBall μ x₀ r = volumeBall μ 1 r := volumeBall_cayleyWeight_eq_one S x₀ r
    have hB1_le : (B1_2r.card : ℝ) * m ≤ C_D * volumeBall μ 1 r := by
      rw [hB1_vol]; exact hvd_bound 1 r hr
    have hsum_pair : ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 ≤
        (B1_2r.card : ℝ) * (4 * r ^ 2 * E) := by
      calc ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2
          ≤ ∑ z ∈ B1_2r, ∑ x ∈ B, (f x - f (x * z)) ^ 2 := hreindex
        _ ≤ ∑ _ ∈ B1_2r, 4 * r ^ 2 * E := Finset.sum_le_sum hz_bound
        _ = (B1_2r.card : ℝ) * (4 * r ^ 2 * E) := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [sum_sq_sub_ballAvg_eq_pairwise hμ f hr.le hfin_r, hVx0_eq]
    have hpair_m : ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 * (vertexWeight μ x * vertexWeight μ y) =
        m ^ 2 * ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 := by
      simp_rw [hvw]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hpair_m]
    calc (2 * volumeBall μ 1 r)⁻¹ * (m ^ 2 * ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2)
        ≤ (2 * volumeBall μ 1 r)⁻¹ * (m ^ 2 * ((B1_2r.card : ℝ) * (4 * r ^ 2 * E))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_pair (by positivity))
            (by positivity)
      _ = (2 * volumeBall μ 1 r)⁻¹ * (m * ((B1_2r.card : ℝ) * m) * (4 * r ^ 2 * E)) := by ring
      _ ≤ (2 * volumeBall μ 1 r)⁻¹ * (m * (C_D * volumeBall μ 1 r) * (4 * r ^ 2 * E)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB1_le hm_pos.le)
              (by positivity))
            (by positivity)
      _ = ((2 * volumeBall μ 1 r)⁻¹ * (2 * volumeBall μ 1 r)) * (2 * m * C_D * r ^ 2 * E) := by
          ring
      _ = 2 * m * C_D * r ^ 2 * E := by rw [inv_mul_cancel₀ (by positivity), one_mul]

end CayleyGraph

/-! ### Section 2: Discrete Heisenberg Group $\mathbb{H}_3(\mathbb{Z})$ and $V(4)$ -/

section Heisenberg

/-- Standard generator $a = (1, 0, 0)$ of $\mathrm{HeisenbergGroup}(\mathbb{Z})$. -/
def heisenbergGenA : HeisenbergGroup ℤ := ⟨1, 0, 0⟩

lemma heisenbergGenA_def : heisenbergGenA = (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) := by rfl

/-- Standard generator $b = (0, 1, 0)$ of $\mathrm{HeisenbergGroup}(\mathbb{Z})$. -/
def heisenbergGenB : HeisenbergGroup ℤ := ⟨0, 1, 0⟩

lemma heisenbergGenB_def : heisenbergGenB = (⟨0, 1, 0⟩ : HeisenbergGroup ℤ) := by rfl

/-- Central commutator generator $c = (0, 0, 1)$ of $\mathrm{HeisenbergGroup}(\mathbb{Z})$. -/
def heisenbergGenC : HeisenbergGroup ℤ := ⟨0, 0, 1⟩

lemma heisenbergGenC_def : heisenbergGenC = (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) := by rfl

/-- The central generator $c$ equals the group commutator $a b a^{-1} b^{-1}$. -/
theorem heisenbergGenC_eq_commutator :
    heisenbergGenC = heisenbergGenA * heisenbergGenB * heisenbergGenA⁻¹ * heisenbergGenB⁻¹ := by
  ext <;> simp [heisenbergGenA_def, heisenbergGenB_def, heisenbergGenC_def]

/-- Symmetric six-element generating set $S_{\mathbb{H}} = \{a, a^{-1}, b, b^{-1}, c, c^{-1}\}$ of
$\mathrm{HeisenbergGroup}(\mathbb{Z})$. -/
def heisenbergGenSet : Set (HeisenbergGroup ℤ) :=
  {heisenbergGenA, heisenbergGenA⁻¹, heisenbergGenB, heisenbergGenB⁻¹,
    heisenbergGenC, heisenbergGenC⁻¹}

lemma heisenbergGenSet_def :
    heisenbergGenSet =
      {heisenbergGenA, heisenbergGenA⁻¹, heisenbergGenB, heisenbergGenB⁻¹,
        heisenbergGenC, heisenbergGenC⁻¹} := by rfl

/-- The generating set `heisenbergGenSet` is closed under group inversion. -/
theorem inv_mem_heisenbergGenSet {s : HeisenbergGroup ℤ} (hs : s ∈ heisenbergGenSet) :
    s⁻¹ ∈ heisenbergGenSet := by
  simp only [heisenbergGenSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Or.inr (Or.inl rfl), Or.inl (inv_inv _), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    Or.inr (Or.inr (Or.inl (inv_inv _))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (inv_inv _)))))]

/-- The identity element $1 = (0, 0, 0)$ does not belong to `heisenbergGenSet`. -/
theorem one_notMem_heisenbergGenSet : (1 : HeisenbergGroup ℤ) ∉ heisenbergGenSet := by
  simp only [heisenbergGenSet_def, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp [heisenbergGenA_def, heisenbergGenB_def, heisenbergGenC_def,
      HeisenbergGroup.ext_iff] at h

private lemma heisenbergGenA_zpow (k : ℤ) : heisenbergGenA ^ k = ⟨k, 0, 0⟩ := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩ <;>
    simp [zpow_neg, HeisenbergGroup.pow_eq, heisenbergGenA_def, HeisenbergGroup.ext_iff]

private lemma heisenbergGenB_zpow (k : ℤ) : heisenbergGenB ^ k = ⟨0, k, 0⟩ := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩ <;>
    simp [zpow_neg, HeisenbergGroup.pow_eq, heisenbergGenB_def, HeisenbergGroup.ext_iff]

private lemma heisenbergGenC_zpow (k : ℤ) : heisenbergGenC ^ k = ⟨0, 0, k⟩ := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩ <;>
    simp [zpow_neg, HeisenbergGroup.pow_eq, heisenbergGenC_def, HeisenbergGroup.ext_iff]

/-- The subgroup generated by `heisenbergGenSet` is all of
$\mathrm{HeisenbergGroup}(\mathbb{Z})$. -/
theorem closure_heisenbergGenSet_eq_top : Subgroup.closure heisenbergGenSet = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have hA : heisenbergGenA ∈ Subgroup.closure heisenbergGenSet :=
    Subgroup.subset_closure (by simp [heisenbergGenSet_def])
  have hB : heisenbergGenB ∈ Subgroup.closure heisenbergGenSet :=
    Subgroup.subset_closure (by simp [heisenbergGenSet_def])
  have hC : heisenbergGenC ∈ Subgroup.closure heisenbergGenSet :=
    Subgroup.subset_closure (by simp [heisenbergGenSet_def])
  have hfac : g = heisenbergGenA ^ g.x * heisenbergGenB ^ g.y *
      heisenbergGenC ^ (g.z - g.x * g.y) := by
    rw [heisenbergGenA_zpow, heisenbergGenB_zpow, heisenbergGenC_zpow]
    ext <;> simp
  rw [hfac]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hA _)
    (Subgroup.zpow_mem _ hB _)) (Subgroup.zpow_mem _ hC _)

private lemma finite_heisenbergGenSet : heisenbergGenSet.Finite := by
  rw [heisenbergGenSet_def]
  exact (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _

private lemma card_heisenbergGenSet_toFinset :
    finite_heisenbergGenSet.toFinset.card = 6 := by
  classical
  let F : Finset (HeisenbergGroup ℤ) :=
    {heisenbergGenA, heisenbergGenA⁻¹, heisenbergGenB, heisenbergGenB⁻¹,
      heisenbergGenC, heisenbergGenC⁻¹}
  have heq : finite_heisenbergGenSet.toFinset = F := by
    ext s; simp [F, heisenbergGenSet_def]
  have hdisj : ∀ (u : HeisenbergGroup ℤ) (s : Finset (HeisenbergGroup ℤ)),
      (∀ v ∈ s, u.x ≠ v.x ∨ u.y ≠ v.y ∨ u.z ≠ v.z) → u ∉ s := fun u s h hu ↦ by
    rcases h u hu with h' | h' | h' <;> exact h' rfl
  rw [heq]
  dsimp only [F]
  repeat rw [Finset.card_insert_of_notMem (hdisj _ _ fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      simp [heisenbergGenA_def, heisenbergGenB_def, heisenbergGenC_def])]
  rw [Finset.card_singleton]

private lemma infinite_heisenbergGroup_int : Infinite (HeisenbergGroup ℤ) :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨n, 0, 0⟩ : HeisenbergGroup ℤ))
    fun _ _ h ↦ by simpa using congrArg HeisenbergGroup.x h

/-- Lazy Cayley graph edge weight $\mu_{\mathbb{H}} = \mu_{S_{\mathbb{H}}}$ on
$\mathrm{HeisenbergGroup}(\mathbb{Z})$ with generating set `heisenbergGenSet`. -/
noncomputable def heisenbergWeight (f g : HeisenbergGroup ℤ) : ℝ :=
  cayleyWeight heisenbergGenSet f g

lemma heisenbergWeight_def (f g : HeisenbergGroup ℤ) :
    heisenbergWeight f g = by
      classical exact if f = g ∨ g⁻¹ * f ∈ heisenbergGenSet then 1 else 0 := by rfl

lemma heisenbergWeight_eq_cayleyWeight :
    heisenbergWeight = cayleyWeight heisenbergGenSet := by rfl

/-- Self-loop edge weight $\mu_{\mathbb{H}}(g, g) = 1$ on $\mathrm{HeisenbergGroup}(\mathbb{Z})$. -/
@[simp, grind =]
theorem heisenbergWeight_self (g : HeisenbergGroup ℤ) : heisenbergWeight g g = 1 :=
  cayleyWeight_self heisenbergGenSet g

/-- Symmetry $\mu_{\mathbb{H}}(f, g) = \mu_{\mathbb{H}}(g, f)$ of `heisenbergWeight`. -/
theorem heisenbergWeight_symm (f g : HeisenbergGroup ℤ) :
    heisenbergWeight f g = heisenbergWeight g f :=
  cayleyWeight_symm (fun _ ↦ inv_mem_heisenbergGenSet) f g

/-- Left-invariance $\mu_{\mathbb{H}}(k f, k g) = \mu_{\mathbb{H}}(f, g)$ of `heisenbergWeight`. -/
theorem heisenbergWeight_mul_left (k f g : HeisenbergGroup ℤ) :
    heisenbergWeight (k * f) (k * g) = heisenbergWeight f g :=
  cayleyWeight_mul_left heisenbergGenSet k f g

/-- Left-invariance $d_{\mu_{\mathbb{H}}}(k f, k g) = d_{\mu_{\mathbb{H}}}(f, g)$ of graph distance
on $\mathrm{HeisenbergGroup}(\mathbb{Z})$. -/
theorem graphDist_heisenbergWeight_mul_left (k f g : HeisenbergGroup ℤ) :
    graphDist heisenbergWeight (k * f) (k * g) = graphDist heisenbergWeight f g :=
  graphDist_cayleyWeight_mul_left heisenbergGenSet k f g

/-- Left-invariance $V_{\mu_{\mathbb{H}}}(g, r) = V_{\mu_{\mathbb{H}}}(1, r)$ of ball volumes on
$\mathrm{HeisenbergGroup}(\mathbb{Z})$. -/
theorem volumeBall_heisenbergWeight_eq_one (g : HeisenbergGroup ℤ) (r : ℝ) :
    volumeBall heisenbergWeight g r = volumeBall heisenbergWeight 1 r :=
  volumeBall_cayleyWeight_eq_one heisenbergGenSet g r

/-- Every vertex of $(\mathrm{HeisenbergGroup}(\mathbb{Z}), \mu_{\mathbb{H}})$ has constant vertex
weight $7$ (six generators plus unit self-loop). -/
theorem vertexWeight_heisenbergWeight (g : HeisenbergGroup ℤ) :
    vertexWeight heisenbergWeight g = 7 := by
  rw [heisenbergWeight_eq_cayleyWeight,
    vertexWeight_cayleyWeight finite_heisenbergGenSet one_notMem_heisenbergGenSet g,
    card_heisenbergGenSet_toFinset]
  norm_num

/-- The lazy Cayley graph $(\mathrm{HeisenbergGroup}(\mathbb{Z}), \mu_{\mathbb{H}})$ is a standard
weighted graph. -/
theorem isStandardWeightedGraph_heisenbergWeight :
    IsStandardWeightedGraph heisenbergWeight :=
  @isStandardWeightedGraph_cayleyWeight (HeisenbergGroup ℤ) _ infinite_heisenbergGroup_int
    heisenbergGenSet finite_heisenbergGenSet one_notMem_heisenbergGenSet
    (fun _ ↦ inv_mem_heisenbergGenSet) closure_heisenbergGenSet_eq_top

private lemma coord_bounds_of_dist_le :
    ∀ (n : ℕ) (g : HeisenbergGroup ℤ),
      graphDist heisenbergWeight 1 g ≤ n →
        |g.x| ≤ (n : ℤ) ∧ |g.y| ≤ (n : ℤ) ∧ |g.z| ≤ (n : ℤ) ^ 2
  | 0, g, hg => by
    have hconn := isStandardWeightedGraph_heisenbergWeight.connected
    have hg1 : g = 1 := ((graphDist_eq_zero_iff hconn).mp (Nat.le_zero.mp hg)).symm
    subst hg1
    simp
  | n + 1, g, hg => by
    by_cases hle : graphDist heisenbergWeight 1 g ≤ n
    · obtain ⟨hx, hy, hz⟩ := coord_bounds_of_dist_le n g hle
      push_cast
      exact ⟨by linarith, by linarith, by nlinarith⟩
    · have hconn := isStandardWeightedGraph_heisenbergWeight.connected
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 g
      have hp_rev : p.reverse.length = n + 1 := by
        rw [SimpleGraph.Walk.length_reverse, hp, ← graphDist_def]; omega
      cases hq : p.reverse with
      | nil => rw [hq] at hp_rev; simp at hp_rev
      | @cons _ u _ hadj q =>
        have hq_len : q.length = n := by rw [hq, SimpleGraph.Walk.length_cons] at hp_rev; omega
        have hdu : graphDist heisenbergWeight 1 u ≤ n := by
          have hd : graphDist heisenbergWeight u 1 ≤ q.length := by
            rw [graphDist_def]; exact SimpleGraph.dist_le q
          rw [graphDist_comm] at hd; omega
        obtain ⟨hux, huy, huz⟩ := coord_bounds_of_dist_le n u hdu
        have hs : u⁻¹ * g ∈ heisenbergGenSet :=
          (graphAdj_cayleyWeight_adj_iff one_notMem_heisenbergGenSet
            (fun _ ↦ inv_mem_heisenbergGenSet) u g).mp hadj.symm
        have hmul : g = u * (u⁻¹ * g) := by simp
        rw [hmul]
        simp only [heisenbergGenSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rw [abs_le] at hux huy huz
        rcases hs with hs | hs | hs | hs | hs | hs <;>
          rw [hs] <;>
          simp only [heisenbergGenA_def, heisenbergGenB_def, heisenbergGenC_def,
            HeisenbergGroup.inv_x, HeisenbergGroup.inv_y, HeisenbergGroup.inv_z,
            HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.mul_z,
            Nat.cast_add, Nat.cast_one, abs_le] <;>
          refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            ⟨by nlinarith, by nlinarith⟩⟩

private lemma graphDist_mul_pow_le (g : HeisenbergGroup ℤ) {s : HeisenbergGroup ℤ}
    (hs : s ∈ heisenbergGenSet) :
    ∀ m : ℕ, graphDist heisenbergWeight g (g * s ^ m) ≤ m
  | 0 => by simp
  | m + 1 => by
    have hconn := isStandardWeightedGraph_heisenbergWeight.connected
    have hstep_mem : (g * s ^ m)⁻¹ * (g * s ^ m * s) ∈ heisenbergGenSet := by
      have hgrp : (g * s ^ m)⁻¹ * (g * s ^ m * s) = s := by group
      rwa [hgrp]
    have hadj : (graphAdj heisenbergWeight).Adj (g * s ^ m) (g * s ^ m * s) :=
      (graphAdj_cayleyWeight_adj_iff one_notMem_heisenbergGenSet
        (fun _ ↦ inv_mem_heisenbergGenSet) (g * s ^ m) (g * s ^ m * s)).mpr hstep_mem
    have htri := graphDist_triangle hconn g (g * s ^ m) (g * s ^ m * s)
    rw [(graphDist_eq_one_iff _ _ _).mpr hadj] at htri
    rw [pow_succ, ← mul_assoc]
    exact le_trans htri (Nat.succ_le_succ (graphDist_mul_pow_le g hs m))

private lemma graphDist_mul_zpow_le (g : HeisenbergGroup ℤ) {s : HeisenbergGroup ℤ}
    (hs : s ∈ heisenbergGenSet) (k : ℤ) :
    graphDist heisenbergWeight g (g * s ^ k) ≤ k.natAbs := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using graphDist_mul_pow_le g hs m
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Int.natAbs_neg, Int.natAbs_natCast]
    exact graphDist_mul_pow_le g (inv_mem_heisenbergGenSet hs) m

private lemma graphDist_commutator_word_le (p q : ℤ) :
    graphDist heisenbergWeight 1 ⟨0, 0, p * q⟩ ≤ 2 * p.natAbs + 2 * q.natAbs := by
  have hconn := isStandardWeightedGraph_heisenbergWeight.connected
  have hA : heisenbergGenA ∈ heisenbergGenSet := by simp [heisenbergGenSet_def]
  have hB : heisenbergGenB ∈ heisenbergGenSet := by simp [heisenbergGenSet_def]
  let g₁ := (1 : HeisenbergGroup ℤ) * heisenbergGenA ^ p
  let g₂ := g₁ * heisenbergGenB ^ q
  let g₃ := g₂ * heisenbergGenA ^ (-p)
  let g₄ := g₃ * heisenbergGenB ^ (-q)
  have hg₄ : g₄ = ⟨0, 0, p * q⟩ := by
    simp only [g₄, g₃, g₂, g₁, heisenbergGenA_zpow, heisenbergGenB_zpow]
    ext <;> simp
  rw [← hg₄]
  have hd1 : graphDist heisenbergWeight 1 g₁ ≤ p.natAbs := graphDist_mul_zpow_le 1 hA p
  have hd2 : graphDist heisenbergWeight g₁ g₂ ≤ q.natAbs := graphDist_mul_zpow_le g₁ hB q
  have hd3 : graphDist heisenbergWeight g₂ g₃ ≤ p.natAbs :=
    Int.natAbs_neg p ▸ graphDist_mul_zpow_le g₂ hA (-p)
  have hd4 : graphDist heisenbergWeight g₃ g₄ ≤ q.natAbs :=
    Int.natAbs_neg q ▸ graphDist_mul_zpow_le g₃ hB (-q)
  have htri1 := graphDist_triangle hconn 1 g₁ g₂
  have htri2 := graphDist_triangle hconn 1 g₂ g₃
  have htri3 := graphDist_triangle hconn 1 g₃ g₄
  omega

private lemma graphDist_zAxis_le_five_mul {m : ℕ} (hm : 1 ≤ m) {w : ℤ}
    (hw : w.natAbs ≤ m ^ 2) :
    graphDist heisenbergWeight 1 ⟨0, 0, w⟩ ≤ 5 * m := by
  have hconn := isStandardWeightedGraph_heisenbergWeight.connected
  have hC : heisenbergGenC ∈ heisenbergGenSet := by simp [heisenbergGenSet_def]
  let n : ℕ := w.natAbs
  rcases eq_or_lt_of_le (show n ≤ m ^ 2 from hw) with hn_eq | hn_lt
  · rcases Int.natAbs_eq w with hw_pos | hw_neg
    · have hw_eq : (⟨0, 0, w⟩ : HeisenbergGroup ℤ) = ⟨0, 0, (m : ℤ) * (m : ℤ)⟩ :=
        HeisenbergGroup.ext rfl rfl <| by
          have hn_z : (w.natAbs : ℤ) = (m : ℤ) * (m : ℤ) := by
            have : w.natAbs = m * m := by simpa [n, sq] using hn_eq
            exact_mod_cast this
          linarith [hn_z]
      rw [hw_eq]
      have hd := graphDist_commutator_word_le (m : ℤ) (m : ℤ)
      simp only [Int.natAbs_natCast] at hd
      omega
    · have hw_eq : (⟨0, 0, w⟩ : HeisenbergGroup ℤ) = ⟨0, 0, (-(m : ℤ)) * (m : ℤ)⟩ :=
        HeisenbergGroup.ext rfl rfl <| by
          have hn_z : (w.natAbs : ℤ) = (m : ℤ) * (m : ℤ) := by
            have : w.natAbs = m * m := by simpa [n, sq] using hn_eq
            exact_mod_cast this
          linarith [hn_z]
      rw [hw_eq]
      have hd := graphDist_commutator_word_le (-(m : ℤ)) (m : ℤ)
      simp only [Int.natAbs_neg, Int.natAbs_natCast] at hd
      omega
  · let q : ℕ := n / m
    let s : ℕ := n % m
    have hdiv : m * q + s = n := Nat.div_add_mod n m
    have hq_lt : q < m := Nat.div_lt_of_lt_mul (by simpa [sq] using hn_lt)
    have hs_lt : s < m := Nat.mod_lt n (by omega)
    have hdiv_z : (m : ℤ) * (q : ℤ) + (s : ℤ) = (w.natAbs : ℤ) := by exact_mod_cast hdiv
    rcases Int.natAbs_eq w with hw_pos | hw_neg
    · have hprod : (⟨0, 0, (m : ℤ) * (q : ℤ)⟩ : HeisenbergGroup ℤ) *
          heisenbergGenC ^ (s : ℤ) = ⟨0, 0, w⟩ := by
        rw [heisenbergGenC_zpow]
        exact HeisenbergGroup.ext rfl rfl
          (by simp only [HeisenbergGroup.mul_z, mul_zero, add_zero]; linarith [hdiv_z])
      rw [← hprod]
      have hd1 := graphDist_commutator_word_le (m : ℤ) (q : ℤ)
      have hd2 := graphDist_mul_zpow_le ⟨0, 0, (m : ℤ) * (q : ℤ)⟩ hC (s : ℤ)
      simp only [Int.natAbs_natCast] at hd1 hd2
      have htri := graphDist_triangle hconn 1 ⟨0, 0, (m : ℤ) * (q : ℤ)⟩
        (⟨0, 0, (m : ℤ) * (q : ℤ)⟩ * heisenbergGenC ^ (s : ℤ))
      omega
    · have hprod : (⟨0, 0, (-(m : ℤ)) * (q : ℤ)⟩ : HeisenbergGroup ℤ) *
          heisenbergGenC ^ (-(s : ℤ)) = ⟨0, 0, w⟩ := by
        rw [heisenbergGenC_zpow]
        exact HeisenbergGroup.ext rfl rfl
          (by simp only [HeisenbergGroup.mul_z, mul_zero, add_zero]; linarith [hdiv_z])
      rw [← hprod]
      have hd1 := graphDist_commutator_word_le (-(m : ℤ)) (q : ℤ)
      have hd2 := graphDist_mul_zpow_le ⟨0, 0, (-(m : ℤ)) * (q : ℤ)⟩ hC (-(s : ℤ))
      simp only [Int.natAbs_neg, Int.natAbs_natCast] at hd1 hd2
      have htri := graphDist_triangle hconn 1 ⟨0, 0, (-(m : ℤ)) * (q : ℤ)⟩
        (⟨0, 0, (-(m : ℤ)) * (q : ℤ)⟩ * heisenbergGenC ^ (-(s : ℤ)))
      omega

private lemma graphDist_box_le_seven_mul {m : ℕ} (hm : 1 ≤ m) {x y z : ℤ}
    (hx0 : 0 ≤ x) (hxm : x ≤ m) (hy0 : 0 ≤ y) (hym : y ≤ m)
    (hz0 : 0 ≤ z) (hzm : z ≤ (m : ℤ) ^ 2) :
    graphDist heisenbergWeight 1 ⟨x, y, z⟩ ≤ 7 * m := by
  have hconn := isStandardWeightedGraph_heisenbergWeight.connected
  have hA : heisenbergGenA ∈ heisenbergGenSet := by simp [heisenbergGenSet_def]
  have hB : heisenbergGenB ∈ heisenbergGenSet := by simp [heisenbergGenSet_def]
  let w : ℤ := z - x * y
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hxym : x * y ≤ (m : ℤ) ^ 2 := by nlinarith
  have hw_abs : w.natAbs ≤ m ^ 2 := by
    have habs : |w| ≤ (m : ℤ) ^ 2 :=
      abs_le.mpr ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
    have hcast : (w.natAbs : ℤ) ≤ ((m ^ 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, Nat.cast_pow]; exact habs
    exact Int.ofNat_le.mp hcast
  have hdw : graphDist heisenbergWeight 1 ⟨0, 0, w⟩ ≤ 5 * m :=
    graphDist_zAxis_le_five_mul hm hw_abs
  let g₁ := (⟨0, 0, w⟩ : HeisenbergGroup ℤ) * heisenbergGenA ^ x
  let g₂ := g₁ * heisenbergGenB ^ y
  have hg₂ : g₂ = ⟨x, y, z⟩ := by
    simp only [g₂, g₁, w, heisenbergGenA_zpow, heisenbergGenB_zpow]
    ext <;> simp
  rw [← hg₂]
  have hx_nat : x.natAbs ≤ m := by
    have : (x.natAbs : ℤ) ≤ (m : ℤ) := by rwa [Int.natAbs_of_nonneg hx0]
    exact_mod_cast this
  have hy_nat : y.natAbs ≤ m := by
    have : (y.natAbs : ℤ) ≤ (m : ℤ) := by rwa [Int.natAbs_of_nonneg hy0]
    exact_mod_cast this
  have hdx : graphDist heisenbergWeight ⟨0, 0, w⟩ g₁ ≤ m :=
    le_trans (graphDist_mul_zpow_le ⟨0, 0, w⟩ hA x) hx_nat
  have hdy : graphDist heisenbergWeight g₁ g₂ ≤ m :=
    le_trans (graphDist_mul_zpow_le g₁ hB y) hy_nat
  have htri1 := graphDist_triangle hconn 1 ⟨0, 0, w⟩ g₁
  have htri2 := graphDist_triangle hconn 1 g₁ g₂
  omega

/-- The discrete Heisenberg group $(\mathrm{HeisenbergGroup}(\mathbb{Z}), \mu_{\mathbb{H}})$
satisfies homogeneous polynomial volume growth $V(4)$ of degree $4$. -/
theorem hasVolumeGrowth_heisenbergWeight : HasVolumeGrowth heisenbergWeight 4 := by
  classical
  have hstd := isStandardWeightedGraph_heisenbergWeight
  rw [hasVolumeGrowth_iff]
  refine ⟨by norm_num, 7 / (14 : ℝ) ^ 4, 189, by positivity, by norm_num, fun x r hr ↦ ?_⟩
  have hr4 : r ^ (4 : ℝ) = r ^ (4 : ℕ) := Real.rpow_natCast r 4
  rw [hr4, volumeBall_heisenbergWeight_eq_one x r]
  let hfin := hstd.finite_closedBall 1 r
  let B := hfin.toFinset
  have hvol_eq : volumeBall heisenbergWeight 1 r = 7 * (B.card : ℝ) := by
    rw [volumeBall_eq_sum_finset hfin]
    simp [B, vertexWeight_heisenbergWeight, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hvol_eq]
  refine ⟨?_, ?_⟩
  · by_cases hr7 : 7 ≤ r
    · let m : ℕ := Nat.floor (r / 7)
      have hm1 : 1 ≤ m := Nat.le_floor (by linarith)
      have hm_le : 7 * (m : ℝ) ≤ r := by
        have := Nat.floor_le (show 0 ≤ r / 7 by positivity)
        linarith
      have hm_ge : r / 14 ≤ (m : ℝ) := by
        have hlt := Nat.sub_one_lt_floor (r / 7)
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      let PosBox : Finset (ℤ × ℤ × ℤ) :=
        Finset.Icc (0 : ℤ) m ×ˢ
          (Finset.Icc (0 : ℤ) m ×ˢ Finset.Icc (0 : ℤ) ((m : ℤ) ^ 2))
      have hsub : PosBox.image HeisenbergGroup.equivProd.symm ⊆ B := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨⟨px, py, pz⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨hpx, hp2⟩
        rcases Finset.mem_product.mp hp2 with ⟨hpy, hpz⟩
        rcases Finset.mem_Icc.mp hpx with ⟨hx0, hxm⟩
        rcases Finset.mem_Icc.mp hpy with ⟨hy0, hym⟩
        rcases Finset.mem_Icc.mp hpz with ⟨hz0, hzm⟩
        refine hfin.mem_toFinset.mpr ((mem_closedBall_iff _ 1 _ r).mpr ?_)
        have hd := graphDist_box_le_seven_mul hm1 hx0 hxm hy0 hym hz0 hzm
        have hd_r : (graphDist heisenbergWeight 1 ⟨px, py, pz⟩ : ℝ) ≤ 7 * (m : ℝ) := by
          exact_mod_cast hd
        simpa using le_trans hd_r hm_le
      have hcard_box : m ^ 4 ≤ PosBox.card := by
        simp only [PosBox, Finset.card_product, Int.card_Icc]
        have hc1 : ((m : ℤ) + 1 - 0).toNat = m + 1 := by omega
        have hc2 : ((m : ℤ) ^ 2 + 1 - 0).toNat = m ^ 2 + 1 := by
          have hnn : 0 ≤ (m : ℤ) ^ 2 + 1 := by positivity
          have heq : (((m : ℤ) ^ 2 + 1).toNat : ℤ) = ((m ^ 2 + 1 : ℕ) : ℤ) := by
            rw [Int.toNat_of_nonneg hnn]; push_cast; ring
          simpa using Int.ofNat.inj heq
        rw [hc1, hc2]
        nlinarith
      have hcard_B : m ^ 4 ≤ B.card := le_trans hcard_box <| by
        rw [← Finset.card_image_of_injective PosBox HeisenbergGroup.equivProd.symm.injective]
        exact Finset.card_le_card hsub
      have hm4_r : (r / 14) ^ 4 ≤ (B.card : ℝ) := by
        calc (r / 14) ^ 4
            ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hm_ge 4
          _ ≤ (B.card : ℝ) := by exact_mod_cast hcard_B
      calc 7 / (14 : ℝ) ^ 4 * r ^ 4
          = 7 * (r / 14) ^ 4 := by ring
        _ ≤ 7 * (B.card : ℝ) := mul_le_mul_of_nonneg_left hm4_r (by positivity)
    · push Not at hr7
      have h1_mem : (1 : HeisenbergGroup ℤ) ∈ B :=
        hfin.mem_toFinset.mpr (self_mem_closedBall _ 1 (by positivity))
      have hcard1 : (1 : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
      have hr_pow : r ^ 4 ≤ (14 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith : r ≤ 14) 4
      calc 7 / (14 : ℝ) ^ 4 * r ^ 4
          ≤ 7 / (14 : ℝ) ^ 4 * (14 : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hr_pow (by positivity)
        _ = 7 * 1 := by norm_num
        _ ≤ 7 * (B.card : ℝ) := mul_le_mul_of_nonneg_left hcard1 (by positivity)
  · let R : ℕ := Nat.floor r
    have hR1 : 1 ≤ R := Nat.le_floor (by exact_mod_cast hr : ((1 : ℕ) : ℝ) ≤ r)
    have hR_le : (R : ℝ) ≤ r := Nat.floor_le (by positivity)
    let Box : Finset (ℤ × ℤ × ℤ) :=
      Finset.Icc (-(R : ℤ)) R ×ˢ
        (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-((R : ℤ) ^ 2)) ((R : ℤ) ^ 2))
    have hsub : B.image HeisenbergGroup.equivProd ⊆ Box := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
      rw [HeisenbergGroup.equivProd_apply]
      have hd_r : (graphDist heisenbergWeight 1 g : ℝ) ≤ r :=
        (mem_closedBall_iff _ 1 g r).mp (hfin.mem_toFinset.mp hg)
      have hd_R : graphDist heisenbergWeight 1 g ≤ R := Nat.le_floor hd_r
      obtain ⟨hx, hy, hz⟩ := coord_bounds_of_dist_le R g hd_R
      rw [abs_le] at hx hy hz
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hx,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hy, Finset.mem_Icc.mpr hz⟩⟩
    have hcard_box : Box.card = (2 * R + 1) * ((2 * R + 1) * (2 * R ^ 2 + 1)) := by
      simp only [Box, Finset.card_product, Int.card_Icc]
      have hc1 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
      have hc2 : ((R : ℤ) ^ 2 + 1 - -((R : ℤ) ^ 2)).toNat = 2 * R ^ 2 + 1 := by
        have hnn : 0 ≤ (R : ℤ) ^ 2 + 1 - -((R : ℤ) ^ 2) := by nlinarith
        have heq : (((R : ℤ) ^ 2 + 1 - -((R : ℤ) ^ 2)).toNat : ℤ) =
            ((2 * R ^ 2 + 1 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hnn]; push_cast; ring
        exact Int.ofNat.inj heq
      rw [hc1, hc2]
    have hcard_le : B.card ≤ (2 * R + 1) * ((2 * R + 1) * (2 * R ^ 2 + 1)) := by
      rw [← hcard_box, ← Finset.card_image_of_injective B HeisenbergGroup.equivProd.injective]
      exact Finset.card_le_card hsub
    have hcard_r : (B.card : ℝ) ≤ (2 * (R : ℝ) + 1) * ((2 * (R : ℝ) + 1) *
        (2 * (R : ℝ) ^ 2 + 1)) := by exact_mod_cast hcard_le
    have hR1_r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have h2R1 : 2 * (R : ℝ) + 1 ≤ 3 * r := by linarith
    have hR2_le : (R : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hR_le 2
    have hr2_ge1 : 1 ≤ r ^ 2 := by nlinarith
    have h2R2_1 : 2 * (R : ℝ) ^ 2 + 1 ≤ 3 * r ^ 2 := by linarith
    have hprod_le : (2 * (R : ℝ) + 1) * ((2 * (R : ℝ) + 1) * (2 * (R : ℝ) ^ 2 + 1)) ≤
        27 * r ^ 4 := by
      have hinner : (2 * (R : ℝ) + 1) * (2 * (R : ℝ) ^ 2 + 1) ≤ (3 * r) * (3 * r ^ 2) :=
        mul_le_mul h2R1 h2R2_1 (by positivity) (by positivity)
      calc (2 * (R : ℝ) + 1) * ((2 * (R : ℝ) + 1) * (2 * (R : ℝ) ^ 2 + 1))
          ≤ (3 * r) * ((3 * r) * (3 * r ^ 2)) :=
            mul_le_mul h2R1 hinner (by positivity) (by positivity)
        _ = 27 * r ^ 4 := by ring
    linarith

/-- The discrete Heisenberg group $(\mathrm{HeisenbergGroup}(\mathbb{Z}), \mu_{\mathbb{H}})$
satisfies metric volume doubling. -/
theorem hasVolumeDoubling_heisenbergWeight : HasVolumeDoubling heisenbergWeight :=
  hasVolumeDoubling_of_hasVolumeGrowth isStandardWeightedGraph_heisenbergWeight
    hasVolumeGrowth_heisenbergWeight

/-- The discrete Heisenberg group $(\mathrm{HeisenbergGroup}(\mathbb{Z}), \mu_{\mathbb{H}})$
satisfies the scale-invariant discrete $L^2$ Poincaré inequality $\mathrm{PI}(2)$. -/
theorem hasPoincareInequality_heisenbergWeight : HasPoincareInequality heisenbergWeight 2 :=
  @hasPoincareInequality_cayleyWeight_of_hasVolumeDoubling (HeisenbergGroup ℤ) _
    infinite_heisenbergGroup_int heisenbergGenSet finite_heisenbergGenSet
    one_notMem_heisenbergGenSet (fun _ ↦ inv_mem_heisenbergGenSet)
    closure_heisenbergGenSet_eq_top hasVolumeDoubling_heisenbergWeight

end Heisenberg

end PaperLib.ProbabilityTheory.WeightedGraphWalk
