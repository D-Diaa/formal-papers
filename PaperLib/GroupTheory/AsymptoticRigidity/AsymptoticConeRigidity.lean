module

public import PaperLib.GroupTheory.AsymptoticRigidity.AsymptoticConeGeodesic
public import Mathlib.Topology.MetricSpace.ProperSpace

import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup
import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Theorem
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Countable

/-!
# Properness, Separability, and Virtual-Nilpotence Rigidity of Asymptotic Cones

This module establishes the metric properness, separability, and virtual-nilpotence rigidity
theorem for sequential asymptotic cones `Group.AsymptoticCone S hS g N hN` along
`Filter.hyperfilter ℕ`:

1. **Properness, Separability, and Virtual-Nilpotence Rigidity**
   (`Group.AsymptoticCone.proper_separable_virtuallyNilpotent_tfae`): for any group `G`, finite
   symmetric generating set `S` containing `1`, observation center `g : Hyperext G`, and infinite
   scale `N : Hypernat`, the following are equivalent:
   - `ProperSpace (AsymptoticCone S hS g N hN)`;
   - `SeparableSpace (AsymptoticCone S hS g N hN)`;
   - `IsVirtuallyNilpotent G`.
2. Non-vacuity and hypothesis-sharpness witnesses on `Multiplicative ℤ` and `FreeGroup (Fin 2)`
   (`Group.AsymptoticCone.properSpace_int`,
   `Group.AsymptoticCone.not_properSpace_freeGroup_fin_two`,
   `Group.AsymptoticCone.not_separableSpace_freeGroup_fin_two`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Properness, separability, and virtual-nilpotence equivalence:
  `Group.AsymptoticCone.proper_separable_virtuallyNilpotent_tfae`,
  `Group.AsymptoticCone.properSpace_iff_isVirtuallyNilpotent`,
  `Group.AsymptoticCone.separableSpace_iff_isVirtuallyNilpotent`,
  `Group.AsymptoticCone.properSpace_iff_separableSpace`.
- Archetypes and sharpness witnesses:
  `Group.AsymptoticCone.properSpace_int`,
  `Group.AsymptoticCone.not_properSpace_freeGroup_fin_two`,
  `Group.AsymptoticCone.not_separableSpace_freeGroup_fin_two`.
-/

public section

open Filter MeasureTheory.HyperfiniteLoeb Set TopologicalSpace
open scoped NNReal Pointwise Topology

namespace Group

namespace AsymptoticCone

section PrivateHelpers

private lemma mk_nonneg_iff_not_isInfinite {x : ℝ*} :
    0 ≤ ArchimedeanClass.mk x ↔ ¬ Hyperreal.IsInfinite x := by
  rw [Hyperreal.isInfinite_iff_mk_neg, not_lt]

private lemma coe_lt_of_lt_stdPart {x : ℝ*} {r : ℝ}
    (hfin : 0 ≤ ArchimedeanClass.mk x) (hlt : r < ArchimedeanClass.stdPart x) :
    (r : ℝ*) < x := by
  by_contra! hle
  exact hlt.not_ge (ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom hfin hle)

private lemma not_isInfinite_add {x y : ℝ*}
    (hx : ¬ Hyperreal.IsInfinite x) (hy : ¬ Hyperreal.IsInfinite y) :
    ¬ Hyperreal.IsInfinite (x + y) := by
  intro hxy
  rw [Hyperreal.isInfinite_def] at hx hy hxy
  push Not at hx hy
  rcases hx with ⟨rx, hrx⟩
  rcases hy with ⟨ry, hry⟩
  have hle : |x + y| ≤ ((rx + ry : ℝ) : ℝ*) := by
    rw [Hyperreal.coe_add]
    exact (abs_add_le x y).trans (add_le_add hrx hry)
  exact (hxy (rx + ry)).not_ge hle

private lemma toHyperreal_pos_of_isInfinite {N : Hypernat} (hN : Hypernat.IsInfinite N) :
    (0 : ℝ*) < N.toHyperreal := by
  rw [Hypernat.toHyperreal_pos_iff]
  simpa using (Hypernat.isInfinite_def N).mp hN 0

private lemma hypernat_ofSeq_natCast (k : ℕ) :
    (Hyperext.ofSeq (fun _ ↦ k) : Hypernat) = (k : Hypernat) := by
  rw [Hyperext.ofSeq_def]; rfl

private lemma hypernat_ofSeq_mul (f g : ℕ → ℕ) :
    (Hyperext.ofSeq f : Hypernat) * Hyperext.ofSeq g = Hyperext.ofSeq (fun n ↦ f n * g n) := by
  rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def, Hyperext.ofSeq_def]; rfl

private lemma hypernat_ofSeq_le {f g : ℕ → ℕ} :
    (Hyperext.ofSeq f : Hypernat) ≤ Hyperext.ofSeq g ↔
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ≤ g n := by
  rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def, Filter.Germ.coe_le]; rfl

private lemma toHyperreal_hyperNatFloor_le {R : ℝ*} (hR : 0 ≤ R) :
    (hyperNatFloor R).toHyperreal ≤ R := by
  rcases Hyperreal.ofSeq_surjective R with ⟨f, rfl⟩
  rw [hyperNatFloor_ofSeq, Hypernat.toHyperreal_ofSeq, Hyperreal.ofSeq_le_ofSeq]
  exact (Hyperreal.ofSeq_le_ofSeq.mp hR).mono fun n hn ↦ Nat.floor_le hn

private lemma not_isInfinite_pair_dist {G : Type*} [Group G] {S : Set G} (hS : IsFiniteSymmGenSet S)
    {g : Hyperext G} {N : Hypernat}
    {x y : Hyperext G} (hx : IsFiniteScaledDist S g N x) (hy : IsFiniteScaledDist S g N y) :
    ¬ Hyperreal.IsInfinite ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) := by
  rw [isFiniteScaledDist_iff] at hx hy
  have htri : (hyperCayleyDist S x y).toHyperreal / N.toHyperreal ≤
      (hyperCayleyDist S x g).toHyperreal / N.toHyperreal +
        (hyperCayleyDist S y g).toHyperreal / N.toHyperreal := by
    rw [hyperCayleyDist_comm hS y g, ← add_div, ← Hypernat.toHyperreal_add]
    exact div_le_div_of_nonneg_right
      (Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_triangle hS x g y))
      N.toHyperreal_nonneg
  have hsum := not_isInfinite_add hx hy
  rw [Hyperreal.isInfinite_def] at hsum
  push Not at hsum
  rcases hsum with ⟨r, hr⟩
  refine Hyperreal.not_isInfinite_of_le_coe (r := r) ?_
  rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
  exact htri.trans ((le_abs_self _).trans hr)

private lemma exists_separated_seq_of_not_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hne : s.Nonempty) (hnot : ¬ TotallyBounded s) :
    ∃ (ε : ℝ) (q : ℕ → X), 0 < ε ∧ (∀ n, q n ∈ s) ∧ ∀ i j, i ≠ j → ε ≤ dist (q i) (q j) := by
  rw [Metric.totallyBounded_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hcover⟩
  rcases hne with ⟨x₀, hx₀⟩
  classical
  have hstep : ∀ t : Finset X, ∃ z ∈ s, ∀ y ∈ t, ε ≤ dist z y := by
    intro t
    obtain ⟨z, hzs, hznot⟩ := Set.not_subset.mp (hcover (t : Set X) t.finite_toSet)
    refine ⟨z, hzs, fun y hyt ↦ ?_⟩
    have hnotball : z ∉ Metric.ball y ε := fun hb ↦ hznot (Set.mem_biUnion hyt hb)
    simpa [Metric.mem_ball, not_lt] using hnotball
  let stepFn : (n : ℕ) → (∀ k < n, X) → X := fun n f ↦
    Classical.choose
      (hstep ((Finset.range n).attach.image fun k ↦ f k.1 (Finset.mem_range.mp k.2)))
  let q : ℕ → X := WellFounded.fix Nat.lt_wfRel.wf stepFn
  have hq_eq : ∀ n : ℕ, q n = stepFn n (fun k _ ↦ q k) :=
    fun n ↦ WellFounded.fix_eq Nat.lt_wfRel.wf stepFn n
  have hq_mem : ∀ n : ℕ, q n ∈ s := fun n ↦ by
    rw [hq_eq n]
    exact (Classical.choose_spec
      (hstep ((Finset.range n).attach.image fun k ↦ q k.1))).1
  have hq_lt : ∀ i j : ℕ, i < j → ε ≤ dist (q i) (q j) := fun i j hij ↦ by
    rw [dist_comm, hq_eq j]
    exact (Classical.choose_spec
      (hstep ((Finset.range j).attach.image fun k ↦ q k.1))).2 (q i)
      (Finset.mem_image.mpr ⟨⟨i, Finset.mem_range.mpr hij⟩, Finset.mem_attach _ _, rfl⟩)
  refine ⟨ε, q, hε, hq_mem, fun i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hq_lt i j hlt
  · exact (hij rfl).elim
  · rw [dist_comm]; exact hq_lt j i hgt

private lemma sum_two_pow_range_add_one (m : ℕ) :
    (∑ j ∈ Finset.range m, 2 ^ j) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
    ring

private lemma sum_two_pow_lt_of_subset_range {m : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range m) :
    ∑ j ∈ T, 2 ^ j < 2 ^ m := by
  have hle : ∑ j ∈ T, 2 ^ j ≤ ∑ j ∈ Finset.range m, 2 ^ j :=
    Finset.sum_le_sum_of_subset hT
  have hsum := sum_two_pow_range_add_one m
  omega

private lemma eq_of_sum_two_pow_eq {m : ℕ} :
    ∀ {S₁ S₂ : Finset ℕ}, S₁ ⊆ Finset.range m → S₂ ⊆ Finset.range m →
      ∑ j ∈ S₁, 2 ^ j = ∑ j ∈ S₂, 2 ^ j → S₁ = S₂ := by
  induction m with
  | zero =>
    intro S₁ S₂ h₁ h₂ _
    rw [Finset.range_zero, Finset.subset_empty] at h₁ h₂
    rw [h₁, h₂]
  | succ m ih =>
    intro S₁ S₂ h₁ h₂ heq
    have herase : ∀ {T : Finset ℕ}, T ⊆ Finset.range (m + 1) → T.erase m ⊆ Finset.range m := by
      intro T hT x hx
      have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hlt : x < m + 1 := Finset.mem_range.mp (hT (Finset.mem_erase.mp hx).2)
      exact Finset.mem_range.mpr (by omega)
    have hm_iff : m ∈ S₁ ↔ m ∈ S₂ := by
      constructor
      · intro hm₁
        by_contra hm₂
        have hsub₂ : S₂ ⊆ Finset.range m := fun x hx ↦ by
          have hlt := Finset.mem_range.mp (h₂ hx)
          have hne : x ≠ m := fun h ↦ hm₂ (h ▸ hx)
          exact Finset.mem_range.mpr (by omega)
        have hlt₂ := sum_two_pow_lt_of_subset_range hsub₂
        have hge₁ : 2 ^ m ≤ ∑ j ∈ S₁, 2 ^ j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm₁
        omega
      · intro hm₂
        by_contra hm₁
        have hsub₁ : S₁ ⊆ Finset.range m := fun x hx ↦ by
          have hlt := Finset.mem_range.mp (h₁ hx)
          have hne : x ≠ m := fun h ↦ hm₁ (h ▸ hx)
          exact Finset.mem_range.mpr (by omega)
        have hlt₁ := sum_two_pow_lt_of_subset_range hsub₁
        have hge₂ : 2 ^ m ≤ ∑ j ∈ S₂, 2 ^ j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm₂
        omega
    have heq_erase : ∑ j ∈ S₁.erase m, 2 ^ j = ∑ j ∈ S₂.erase m, 2 ^ j := by
      by_cases hm₁ : m ∈ S₁
      · have hm₂ : m ∈ S₂ := hm_iff.mp hm₁
        have hs₁ := Finset.add_sum_erase S₁ (fun j ↦ 2 ^ j) hm₁
        have hs₂ := Finset.add_sum_erase S₂ (fun j ↦ 2 ^ j) hm₂
        omega
      · have hm₂ : m ∉ S₂ := fun h ↦ hm₁ (hm_iff.mpr h)
        rwa [Finset.erase_eq_of_notMem hm₁, Finset.erase_eq_of_notMem hm₂]
    have her_eq := ih (herase h₁) (herase h₂) heq_erase
    ext x
    by_cases hxm : x = m
    · subst hxm; exact hm_iff
    · exact ⟨fun hx ↦ (Finset.mem_erase.mp (her_eq ▸ Finset.mem_erase.mpr ⟨hxm, hx⟩)).2,
        fun hx ↦ (Finset.mem_erase.mp (her_eq.symm ▸ Finset.mem_erase.mpr ⟨hxm, hx⟩)).2⟩

end PrivateHelpers

/-! ### Properness, Separability, and Virtual-Nilpotence Rigidity -/

section ProperConeRigidity

section WithGroupRigidity
variable {G : Type*} [Group G]

private lemma properSpace_of_totallyBounded_closedBall_basepoint
    {S : Set G} (hS : IsFiniteSymmGenSet S) (g : Hyperext G)
    (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (htb : ∀ R : ℝ, 1 ≤ R →
      TotallyBounded (Metric.closedBall (basepoint S hS g N hN) R)) :
    ProperSpace (AsymptoticCone S hS g N hN) := by
  refine ProperSpace.of_isCompact_closedBall_of_le 1 fun p r hr ↦ ?_
  let R : ℝ := r + dist p (basepoint S hS g N hN)
  have h1R : 1 ≤ R := by linarith [dist_nonneg (x := p) (y := basepoint S hS g N hN)]
  have hcomp_R : IsCompact (Metric.closedBall (basepoint S hS g N hN) R) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb R h1R, Metric.isClosed_closedBall.isComplete⟩
  refine hcomp_R.of_isClosed_subset Metric.isClosed_closedBall fun q hq ↦ ?_
  rw [Metric.mem_closedBall] at hq ⊢
  exact (dist_triangle q p (basepoint S hS g N hN)).trans (by linarith)

private lemma separableSpace_of_properSpace
    {S : Set G} (hS : IsFiniteSymmGenSet S) (g : Hyperext G)
    (N : Hypernat) (hN : Hypernat.IsInfinite N)
    [ProperSpace (AsymptoticCone S hS g N hN)] :
    SeparableSpace (AsymptoticCone S hS g N hN) := by
  let p₀ := basepoint S hS g N hN
  have hcov : ∀ n k : ℕ, ∃ t : Set (AsymptoticCone S hS g N hN),
      t.Finite ∧ Metric.closedBall p₀ (n + 1 : ℝ) ⊆
        ⋃ y ∈ t, Metric.ball y (1 / (k + 1 : ℝ)) :=
    fun n k ↦ Metric.totallyBounded_iff.mp
      (isCompact_closedBall p₀ (n + 1 : ℝ)).totallyBounded (1 / (k + 1 : ℝ)) (by positivity)
  choose t ht_fin ht_sub using hcov
  refine ⟨⟨⋃ n : ℕ, ⋃ k : ℕ, t n k,
    Set.countable_iUnion fun n ↦ Set.countable_iUnion fun k ↦ (ht_fin n k).countable,
    Metric.dense_iff.mpr fun x r hr ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (dist x p₀)
  obtain ⟨k, hk⟩ := exists_nat_gt r⁻¹
  have hkr : 1 / (k + 1 : ℝ) < r := by
    have hk1 : r⁻¹ < (k + 1 : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hk1 hr
    rwa [mul_inv_cancel₀ hr.ne'] at hmul
  have hx_ball : x ∈ Metric.closedBall p₀ (n + 1 : ℝ) := by
    rw [Metric.mem_closedBall]; linarith
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht_sub n k hx_ball)
  refine ⟨y, ?_, Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, hyt⟩⟩⟩
  rw [Metric.mem_ball, dist_comm]
  exact (Metric.mem_ball.mp hxy).trans hkr

private lemma properSpace_of_separableSpace
    {S : Set G} (hS : IsFiniteSymmGenSet S) (g : Hyperext G)
    (N : Hypernat) (hN : Hypernat.IsInfinite N)
    [SeparableSpace (AsymptoticCone S hS g N hN)] :
    ProperSpace (AsymptoticCone S hS g N hN) := by
  classical
  refine properSpace_of_totallyBounded_closedBall_basepoint hS g N hN fun R h1R ↦ ?_
  by_contra hnot_tb
  let p₀ := basepoint S hS g N hN
  have hne : (Metric.closedBall p₀ R).Nonempty :=
    ⟨p₀, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨ε, q, hε, hq_mem, hq_sep⟩ := exists_separated_seq_of_not_totallyBounded hne hnot_tb
  have hR0 : 0 ≤ R := by linarith
  have hball_eq : Metric.closedBall p₀ R =
      projSet S hS g N hN (hyperCayleyBall S g (hyperNatFloor ((R : ℝ*) * N.toHyperreal))) := by
    dsimp only [p₀]
    rw [basepoint_def]
    exact closedBall_mk_eq_projSet hS g N hN (isFiniteScaledDist_self S g N) hR0
  let M : Hypernat := hyperNatFloor ((R : ℝ*) * N.toHyperreal)
  let L : Hypernat := hyperNatFloor (((ε / 2 : ℝ) : ℝ*) * N.toHyperreal)
  have hNpos : (0 : ℝ*) < N.toHyperreal := toHyperreal_pos_of_isInfinite hN
  have hL_low : ((ε / 3 : ℝ) : ℝ*) * N.toHyperreal ≤ L.toHyperreal := by
    have hlt1 : (((ε / 2 : ℝ) : ℝ*) * N.toHyperreal) < L.toHyperreal + 1 := by
      rcases Hyperreal.ofSeq_surjective (((ε / 2 : ℝ) : ℝ*) * N.toHyperreal) with ⟨f, hf⟩
      dsimp only [L]
      rw [← hf, hyperNatFloor_ofSeq, Hypernat.toHyperreal_ofSeq]
      change Hyperreal.ofSeq f < Hyperreal.ofSeq (fun i ↦ (⌊f i⌋₊ : ℝ) + 1)
      exact Hyperreal.ofSeq_lt_ofSeq.mpr
        (Filter.Eventually.of_forall fun i ↦ Nat.lt_floor_add_one _)
    have h1_le : (1 : ℝ*) ≤ ((ε / 6 : ℝ) : ℝ*) * N.toHyperreal := by
      have hinf := (Hyperreal.isInfinite_def _).mp hN.toHyperreal_infinite (6 / ε)
      rw [abs_of_pos hNpos] at hinf
      have hpos6 : (0 : ℝ*) < ((ε / 6 : ℝ) : ℝ*) := Hyperreal.coe_pos.mpr (by positivity)
      have hmul := mul_lt_mul_of_pos_left hinf hpos6
      have hmul6 : (ε / 6) * (6 / ε) = 1 := by field_simp [hε.ne']
      have hc : ((ε / 6 : ℝ) : ℝ*) * ((6 / ε : ℝ) : ℝ*) = 1 := by
        rw [← Hyperreal.coe_mul, hmul6, Hyperreal.coe_one]
      exact (hc ▸ hmul).le
    have hsub6 : (ε / 2 : ℝ) - ε / 6 = ε / 3 := by ring
    have hsub : ((ε / 2 : ℝ) : ℝ*) * N.toHyperreal - ((ε / 6 : ℝ) : ℝ*) * N.toHyperreal =
        ((ε / 3 : ℝ) : ℝ*) * N.toHyperreal := by
      rw [← sub_mul, ← Hyperreal.coe_sub, hsub6]
    linarith
  have hL_pos : (0 : Hypernat) < L := by
    rw [← Hypernat.toHyperreal_pos_iff]
    exact (mul_pos (Hyperreal.coe_pos.mpr (by positivity)) hNpos).trans_le hL_low
  have hq_proj : ∀ k, ∃ (x : Hyperext G) (hx : IsFiniteScaledDist S g N x),
      x ∈ hyperCayleyBall S g M ∧ mk ⟨x, hx⟩ = q k := by
    intro k
    have hk := hq_mem k
    rwa [hball_eq, mem_projSet_iff] at hk
  choose x hx_fin hx_ball hx_mk using hq_proj
  have hx_sep : ∀ i j : ℕ, i ≠ j → L ≤ hyperCayleyDist S (x i) (x j) := by
    intro i j hij
    have hdist : ε / 2 < dist (mk (hS := hS) (hN := hN) ⟨x i, hx_fin i⟩) (mk ⟨x j, hx_fin j⟩) := by
      rw [hx_mk i, hx_mk j]
      linarith [hq_sep i j hij]
    rw [dist_mk] at hdist
    have hfin_ij :=
      mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS (hx_fin i) (hx_fin j))
    have hlt_ij : (((ε / 2 : ℝ) : ℝ*) <
        (hyperCayleyDist S (x i) (x j)).toHyperreal / N.toHyperreal) :=
      coe_lt_of_lt_stdPart hfin_ij hdist
    have hle_mul : ((ε / 2 : ℝ) : ℝ*) * N.toHyperreal ≤
        (hyperCayleyDist S (x i) (x j)).toHyperreal :=
      ((lt_div_iff₀ hNpos).mp hlt_ij).le
    have hfl_le : L.toHyperreal ≤ ((ε / 2 : ℝ) : ℝ*) * N.toHyperreal :=
      toHyperreal_hyperNatFloor_le
        (mul_nonneg (Hyperreal.coe_nonneg.mpr (by positivity)) N.toHyperreal_nonneg)
    exact Hypernat.toHyperreal_le_iff.mp (hfl_le.trans hle_mul)
  rcases Hyperext.ofSeq_surjective g with ⟨fg, hfg⟩
  rcases Hyperext.ofSeq_surjective M with ⟨fM, hfM⟩
  rcases Hyperext.ofSeq_surjective L with ⟨fL, hfL⟩
  choose fx hfx using fun k ↦ Hyperext.ofSeq_surjective (x k)
  let D : ℕ → Set (Hyperext (Finset G)) := fun m ↦
    Hyperext.internalSet fun i ↦
      {F : Finset G |
        (∀ a ∈ F, cayleyWordDist S (fg i) a ≤ fM i) ∧
        2 ^ m ≤ F.card ∧
        (F : Set G).Pairwise (fun a b ↦ fL i ≤ cayleyWordDist S a b)}
  have hD_int : ∀ m, Hyperext.IsInternal (D m) := fun _ ↦ Hyperext.isInternal_internalSet _
  have hD_anti : Antitone D := by
    intro m₁ m₂ hm
    refine Hyperext.internalSet_subset_iff.mpr (Filter.Eventually.of_forall fun i F hF ↦ ?_)
    exact ⟨hF.1, (Nat.pow_le_pow_right (by decide) hm).trans hF.2.1, hF.2.2⟩
  have hL_pos_ev : ∀ᶠ i in hyperfilter ℕ, 0 < fL i := by
    have h0 : (0 : Hypernat) = Hyperext.ofSeq (fun _ ↦ 0) := by rw [Hyperext.ofSeq_def]; rfl
    rw [h0, ← hfL, Hyperext.ofSeq_def, Hyperext.ofSeq_def, Filter.Germ.coe_lt] at hL_pos
    exact hL_pos
  have hD_fin : ∀ m : ℕ, (⋂ k ≤ m, D k).Nonempty := by
    intro m
    have hball_ev : ∀ k : Fin (2 ^ m),
        ∀ᶠ i in hyperfilter ℕ, cayleyWordDist S (fg i) (fx k.1 i) ≤ fM i := by
      intro k
      have hb := mem_hyperCayleyBall_iff.mp (hx_ball k.1)
      rw [← hfg, ← hfx k.1, ← hfM, hyperCayleyDist_ofSeq, hypernat_ofSeq_le] at hb
      exact hb
    have hsep_ev : ∀ k₁ : Fin (2 ^ m), ∀ k₂ : Fin (2 ^ m),
        ∀ᶠ i in hyperfilter ℕ, k₁ ≠ k₂ → fL i ≤ cayleyWordDist S (fx k₁.1 i) (fx k₂.1 i) := by
      intro k₁ k₂
      by_cases hne_k : k₁ = k₂
      · subst hne_k; exact Filter.Eventually.of_forall fun _ h ↦ (h rfl).elim
      · have hs := hx_sep k₁.1 k₂.1 (fun hv ↦ hne_k (Fin.ext hv))
        rw [← hfL, ← hfx k₁.1, ← hfx k₂.1, hyperCayleyDist_ofSeq, hypernat_ofSeq_le] at hs
        exact hs.mono fun _ h _ ↦ h
    have hall_ev : ∀ᶠ i in hyperfilter ℕ,
        0 < fL i ∧
        (∀ k : Fin (2 ^ m), cayleyWordDist S (fg i) (fx k.1 i) ≤ fM i) ∧
        (∀ k₁ k₂ : Fin (2 ^ m), k₁ ≠ k₂ →
          fL i ≤ cayleyWordDist S (fx k₁.1 i) (fx k₂.1 i)) :=
      hL_pos_ev.and ((Filter.eventually_all.mpr hball_ev).and
        (Filter.eventually_all.mpr fun k₁ ↦ Filter.eventually_all.mpr (hsep_ev k₁)))
    let Fseq : ℕ → Finset G := fun i ↦ Finset.univ.image (fun k : Fin (2 ^ m) ↦ fx k.1 i)
    have hmem_m : Hyperext.ofSeq Fseq ∈ D m := by
      rw [Hyperext.mem_internalSet_ofSeq]
      refine hall_ev.mono fun i ⟨hfLi, hbi, hsi⟩ ↦ ?_
      have hinj : Function.Injective (fun k : Fin (2 ^ m) ↦ fx k.1 i) := by
        intro k₁ k₂ heq
        dsimp only at heq
        by_contra hne_k
        have hle := hsi k₁ k₂ hne_k
        rw [heq, cayleyWordDist_self] at hle
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨k, -, rfl⟩
        exact hbi k
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · intro a ha b hb hab
        rcases Finset.mem_coe.mp ha |> Finset.mem_image.mp with ⟨k₁, -, rfl⟩
        rcases Finset.mem_coe.mp hb |> Finset.mem_image.mp with ⟨k₂, -, rfl⟩
        exact hsi k₁ k₂ (fun h ↦ hab (congrArg (fun k : Fin (2 ^ m) ↦ fx k.1 i) h))
    exact ⟨Hyperext.ofSeq Fseq, Set.mem_iInter₂.mpr fun k hk ↦ hD_anti hk hmem_m⟩
  obtain ⟨Fstar, hFstar⟩ := exists_mem_iInter_of_isInternal hD_int hD_fin
  rcases Hyperext.ofSeq_surjective Fstar with ⟨Fraw, rfl⟩
  let F : ℕ → Finset G := fun i ↦
    if (∀ a ∈ Fraw i, cayleyWordDist S (fg i) a ≤ fM i) ∧
       1 ≤ (Fraw i).card ∧
       ((Fraw i : Set G)).Pairwise (fun a b ↦ fL i ≤ cayleyWordDist S a b)
    then Fraw i
    else {fg i}
  have hF_card_pos : ∀ i, 1 ≤ (F i).card := by
    intro i; dsimp only [F]; split_ifs with h
    · exact h.2.1
    · simp
  have hF_ball : ∀ i, ∀ a ∈ F i, cayleyWordDist S (fg i) a ≤ fM i := by
    intro i a ha; dsimp only [F] at ha; split_ifs at ha with h
    · exact h.1 a ha
    · rw [Finset.mem_singleton.mp ha, cayleyWordDist_self]; exact Nat.zero_le _
  have hF_ev : ∀ m : ℕ, ∀ᶠ i in hyperfilter ℕ,
      2 ^ m ≤ (F i).card ∧
      ((F i : Set G)).Pairwise (fun a b ↦ fL i ≤ cayleyWordDist S a b) := by
    intro m
    have hm : Hyperext.ofSeq Fraw ∈ D m := Set.mem_iInter.mp hFstar m
    rw [Hyperext.mem_internalSet_ofSeq] at hm
    refine hm.mono fun i hi ↦ ?_
    have h1 : 1 ≤ (Fraw i).card := (Nat.one_le_pow m 2 (by decide)).trans hi.2.1
    have hcond : (∀ a ∈ Fraw i, cayleyWordDist S (fg i) a ≤ fM i) ∧
        1 ≤ (Fraw i).card ∧
        ((Fraw i : Set G)).Pairwise (fun a b ↦ fL i ≤ cayleyWordDist S a b) :=
      ⟨hi.1, h1, hi.2.2⟩
    have hFi : F i = Fraw i := by
      dsimp only [F]
      split_ifs
      rfl
    rw [hFi]
    exact ⟨hi.2.1, hi.2.2⟩
  let bitCode : ℕ → Set ℕ → ℕ := fun m σ ↦ ∑ j ∈ (Finset.range m).filter (· ∈ σ), 2 ^ j
  have hbit_lt : ∀ i (σ : Set ℕ), bitCode (Nat.log 2 (F i).card) σ < (F i).card := by
    intro i σ
    have hlt_pow : bitCode (Nat.log 2 (F i).card) σ < 2 ^ Nat.log 2 (F i).card :=
      sum_two_pow_lt_of_subset_range (Finset.filter_subset _ _)
    have hpow_le : 2 ^ Nat.log 2 (F i).card ≤ (F i).card :=
      Nat.pow_log_le_self 2 (Nat.ne_of_gt (hF_card_pos i))
    exact hlt_pow.trans_le hpow_le
  let pt : Set ℕ → Hyperext G := fun σ ↦
    Hyperext.ofSeq fun i ↦ ((F i).equivFin.symm ⟨bitCode (Nat.log 2 (F i).card) σ, hbit_lt i σ⟩).1
  have hMN : ¬ Hyperreal.IsInfinite (M.toHyperreal / N.toHyperreal) := by
    have hle : M.toHyperreal / N.toHyperreal ≤ (R : ℝ*) := by
      rw [div_le_iff₀ hNpos]
      exact toHyperreal_hyperNatFloor_le
        (mul_nonneg (Hyperreal.coe_nonneg.mpr hR0) N.toHyperreal_nonneg)
    refine Hyperreal.not_isInfinite_of_le_coe (r := R) ?_
    rwa [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
  have hpt_ball : ∀ σ : Set ℕ, pt σ ∈ hyperCayleyBall S g M := by
    intro σ
    rw [mem_hyperCayleyBall_iff, ← hfg, ← hfM, hyperCayleyDist_ofSeq, hypernat_ofSeq_le]
    exact Filter.Eventually.of_forall fun i ↦ hF_ball i _ ((F i).equivFin.symm _).2
  have hpt_fin : ∀ σ : Set ℕ, IsFiniteScaledDist S g N (pt σ) :=
    fun σ ↦ isFiniteScaledDist_of_mem_hyperCayleyBall hS hMN (hpt_ball σ)
  let p : Set ℕ → AsymptoticCone S hS g N hN := fun σ ↦ mk ⟨pt σ, hpt_fin σ⟩
  have hp_sep : ∀ σ τ : Set ℕ, σ ≠ τ → ε / 3 ≤ dist (p σ) (p τ) := by
    intro σ τ hστ
    have hex_j : ∃ j₀ : ℕ, ¬ (j₀ ∈ σ ↔ j₀ ∈ τ) := by
      by_contra hall; push Not at hall; exact hστ (Set.ext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hL_le : L ≤ hyperCayleyDist S (pt σ) (pt τ) := by
      rw [← hfL, hyperCayleyDist_ofSeq, hypernat_ofSeq_le]
      refine (hF_ev (j₀ + 1)).mono fun i ⟨hcard, hpair⟩ ↦ ?_
      have hj₀_lt : j₀ < Nat.log 2 (F i).card :=
        Nat.lt_of_succ_le (Nat.le_log_of_pow_le (by decide) hcard)
      have hcode_ne :
          bitCode (Nat.log 2 (F i).card) σ ≠ bitCode (Nat.log 2 (F i).card) τ := by
        intro hceq
        have hfeq := eq_of_sum_two_pow_eq (Finset.filter_subset _ _)
          (Finset.filter_subset _ _) hceq
        have hmem_iff : j₀ ∈ (Finset.range (Nat.log 2 (F i).card)).filter (· ∈ σ) ↔
            j₀ ∈ (Finset.range (Nat.log 2 (F i).card)).filter (· ∈ τ) := by rw [hfeq]
        simp only [Finset.mem_filter, Finset.mem_range, hj₀_lt, true_and] at hmem_iff
        exact hj₀ hmem_iff
      have hfin_ne :
          (⟨bitCode (Nat.log 2 (F i).card) σ, hbit_lt i σ⟩ : Fin (F i).card) ≠
          ⟨bitCode (Nat.log 2 (F i).card) τ, hbit_lt i τ⟩ :=
        fun h ↦ hcode_ne (congrArg Fin.val h)
      have hval_ne :
          ((F i).equivFin.symm ⟨bitCode (Nat.log 2 (F i).card) σ, hbit_lt i σ⟩).1 ≠
          ((F i).equivFin.symm ⟨bitCode (Nat.log 2 (F i).card) τ, hbit_lt i τ⟩).1 :=
        fun hv ↦ hfin_ne (((F i).equivFin.symm.injective) (Subtype.ext hv))
      exact hpair ((F i).equivFin.symm _).2 ((F i).equivFin.symm _).2 hval_ne
    dsimp only [p]
    rw [dist_mk]
    have hfin_στ :=
      mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS (hpt_fin σ) (hpt_fin τ))
    have hdiv_ge : ((ε / 3 : ℝ) : ℝ*) ≤
        (hyperCayleyDist S (pt σ) (pt τ)).toHyperreal / N.toHyperreal := by
      rw [le_div_iff₀ hNpos]
      exact hL_low.trans (Hypernat.toHyperreal_le_iff.mpr hL_le)
    have hfin_c : 0 ≤ ArchimedeanClass.mk ((ε / 3 : ℝ) : ℝ*) :=
      Hyperreal.archimedeanClassMk_coe_nonneg (ε / 3)
    have hstd := ArchimedeanClass.stdPart_monotoneOn hfin_c hfin_στ hdiv_ge
    rwa [Hyperreal.stdPart_coe] at hstd
  obtain ⟨C, hC_count, hC_dense⟩ := TopologicalSpace.exists_countable_dense
    (AsymptoticCone S hS g N hN)
  obtain ⟨enc, henc_inj⟩ := Set.countable_iff_exists_injOn.mp hC_count
  have hmeet : ∀ σ : Set ℕ, (C ∩ Metric.ball (p σ) (ε / 7)).Nonempty := by
    intro σ
    rw [Set.inter_comm]
    exact hC_dense.inter_open_nonempty _ Metric.isOpen_ball
      ⟨p σ, Metric.mem_ball_self (by positivity)⟩
  choose c hc using hmeet
  refine Function.cantor_injective (fun σ ↦ enc (c σ)) fun σ τ heq ↦ ?_
  have hc_eq : c σ = c τ := henc_inj (hc σ).1 (hc τ).1 heq
  by_contra hne_στ
  have h1 : dist (c σ) (p σ) < ε / 7 := Metric.mem_ball.mp (hc σ).2
  have h2 : dist (c τ) (p τ) < ε / 7 := Metric.mem_ball.mp (hc τ).2
  have h3 : ε / 3 ≤ dist (p σ) (p τ) := hp_sep σ τ hne_στ
  have htri : dist (p σ) (p τ) ≤ dist (p σ) (c σ) + dist (c τ) (p τ) := by
    simpa [hc_eq] using dist_triangle (p σ) (c σ) (p τ)
  rw [dist_comm (p σ) (c σ)] at htri
  linarith

private lemma isVirtuallyNilpotent_of_properSpace
    {S : Set G} (hS : IsFiniteSymmGenSet S) (g : Hyperext G)
    (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (hprop : ProperSpace (AsymptoticCone S hS g N hN)) :
    IsVirtuallyNilpotent G := by
  classical
  let e := (translateIsometryEquiv S hS g N hN).symm
  have : ProperSpace (AsymptoticCone S hS 1 N hN) :=
    e.isometry.antilipschitzWith.properSpace e.continuous e.surjective
  let p₀ := basepoint S hS 1 N hN
  obtain ⟨t₀, ht₀_fin, ht₀_cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall p₀ (3 / 2 : ℝ)).totallyBounded (1 / 3 : ℝ) (by positivity)
  let t : Finset (AsymptoticCone S hS 1 N hN) := insert p₀ ht₀_fin.toFinset
  let K : ℕ := t.card
  have hK1 : 1 ≤ (K : ℝ) := by
    have hpos : 0 < t.card := Finset.card_pos.mpr ⟨p₀, Finset.mem_insert_self _ _⟩
    exact_mod_cast hpos
  choose z_rep hz_rep using fun q : AsymptoticCone S hS 1 N hN ↦ surjective_mk q
  let m : Hypernat := hyperNatFloor (((1 / 2 : ℝ) : ℝ*) * N.toHyperreal)
  have hNpos : (0 : ℝ*) < N.toHyperreal := toHyperreal_pos_of_isInfinite hN
  have hm_low : ((1 / 3 : ℝ) : ℝ*) * N.toHyperreal ≤ m.toHyperreal := by
    have hlt1 : (((1 / 2 : ℝ) : ℝ*) * N.toHyperreal) < m.toHyperreal + 1 := by
      rcases Hyperreal.ofSeq_surjective (((1 / 2 : ℝ) : ℝ*) * N.toHyperreal) with ⟨f, hf⟩
      dsimp only [m]
      rw [← hf, hyperNatFloor_ofSeq, Hypernat.toHyperreal_ofSeq]
      change Hyperreal.ofSeq f < Hyperreal.ofSeq (fun i ↦ (⌊f i⌋₊ : ℝ) + 1)
      exact Hyperreal.ofSeq_lt_ofSeq.mpr
        (Filter.Eventually.of_forall fun i ↦ Nat.lt_floor_add_one _)
    have h1_le : (1 : ℝ*) ≤ ((1 / 6 : ℝ) : ℝ*) * N.toHyperreal := by
      have hinf := (Hyperreal.isInfinite_def _).mp hN.toHyperreal_infinite 6
      rw [abs_of_pos hNpos] at hinf
      have hmul := mul_lt_mul_of_pos_left hinf
        (Hyperreal.coe_pos.mpr (by positivity : (0 : ℝ) < 1 / 6))
      have hc : ((1 / 6 : ℝ) : ℝ*) * ((6 : ℝ) : ℝ*) = 1 := by
        rw [← Hyperreal.coe_mul]; norm_num
      exact (hc ▸ hmul).le
    have hsub13 : (1 / 2 : ℝ) - 1 / 6 = 1 / 3 := by norm_num
    have hsub : ((1 / 2 : ℝ) : ℝ*) * N.toHyperreal - ((1 / 6 : ℝ) : ℝ*) * N.toHyperreal =
        ((1 / 3 : ℝ) : ℝ*) * N.toHyperreal := by
      rw [← sub_mul, ← Hyperreal.coe_sub, hsub13]
    linarith
  have hm_inf : Hypernat.IsInfinite m := by
    rw [Hypernat.isInfinite_def]
    intro M₀
    rw [← Hypernat.toHyperreal_lt_iff]
    have hinf := (Hyperreal.isInfinite_def _).mp hN.toHyperreal_infinite (3 * (M₀ + 1 : ℝ))
    rw [abs_of_pos hNpos] at hinf
    have hmul := mul_lt_mul_of_pos_left hinf
      (Hyperreal.coe_pos.mpr (by positivity : (0 : ℝ) < 1 / 3))
    have hc_r : (1 / 3 : ℝ) * (3 * (M₀ + 1 : ℝ)) = M₀ + 1 := by ring
    have hc : ((1 / 3 : ℝ) : ℝ*) * ((3 * (M₀ + 1 : ℝ) : ℝ) : ℝ*) = ((M₀ + 1 : ℝ) : ℝ*) := by
      rw [← Hyperreal.coe_mul, hc_r]
    rw [hc] at hmul
    have hMcast : (M₀ : Hypernat).toHyperreal < ((M₀ + 1 : ℝ) : ℝ*) := by
      rw [Hypernat.toHyperreal_natCast, ← map_natCast Hyperreal.coeRingHom M₀]
      exact Hyperreal.coe_lt_coe.mpr (by linarith)
    exact hMcast.trans (hmul.trans_le hm_low)
  have hcov_hyp : hyperCayleyBall S 1 ((3 : Hypernat) * m) ⊆
      ⋃ q ∈ t, hyperCayleyBall S (z_rep q).1 m := by
    intro x hx
    have hm_up : m.toHyperreal ≤ ((1 / 2 : ℝ) : ℝ*) * N.toHyperreal :=
      toHyperreal_hyperNatFloor_le
        (mul_nonneg (Hyperreal.coe_nonneg.mpr (by positivity)) N.toHyperreal_nonneg)
    have hx_le : (hyperCayleyDist S 1 x).toHyperreal / N.toHyperreal ≤ ((3 / 2 : ℝ) : ℝ*) := by
      rw [div_le_iff₀ hNpos]
      have hx3 := Hypernat.toHyperreal_le_iff.mpr (mem_hyperCayleyBall_iff.mp hx)
      have h3m_hr : ((3 : Hypernat) * m).toHyperreal = ((3 : ℝ) : ℝ*) * m.toHyperreal := by
        rw [Hypernat.toHyperreal_mul]
        change Hypernat.toHyperreal ((3 : ℕ) : Hypernat) * m.toHyperreal = _
        rw [Hypernat.toHyperreal_natCast]; norm_num
      have h32 : (3 : ℝ) * (1 / 2) = 3 / 2 := by norm_num
      calc (hyperCayleyDist S 1 x).toHyperreal
          ≤ ((3 : ℝ) : ℝ*) * m.toHyperreal := by rwa [h3m_hr] at hx3
        _ ≤ ((3 : ℝ) : ℝ*) * (((1 / 2 : ℝ) : ℝ*) * N.toHyperreal) :=
            mul_le_mul_of_nonneg_left hm_up (Hyperreal.coe_nonneg.mpr (by positivity))
        _ = ((3 / 2 : ℝ) : ℝ*) * N.toHyperreal := by
            rw [← mul_assoc, ← Hyperreal.coe_mul, h32]
    have hx_fin : IsFiniteScaledDist S 1 N x := by
      rw [isFiniteScaledDist_iff, hyperCayleyDist_comm hS]
      refine Hyperreal.not_isInfinite_of_le_coe (r := 3 / 2) ?_
      rwa [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
    have hmk_ball : mk (hS := hS) (hN := hN) ⟨x, hx_fin⟩ ∈ Metric.closedBall p₀ (3 / 2 : ℝ) := by
      dsimp only [p₀]
      rw [Metric.mem_closedBall, dist_comm, basepoint_def, dist_mk]
      have hfin := mk_nonneg_iff_not_isInfinite.mpr
        (not_isInfinite_pair_dist hS (isFiniteScaledDist_self S 1 N) hx_fin)
      exact ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom hfin hx_le
    obtain ⟨q, hqt₀, hdist_q⟩ := Set.mem_iUnion₂.mp (ht₀_cov hmk_ball)
    have hqt : q ∈ t := Finset.mem_insert_of_mem (ht₀_fin.mem_toFinset.mpr hqt₀)
    refine Set.mem_iUnion₂.mpr ⟨q, hqt, ?_⟩
    rw [← hz_rep q, Metric.mem_ball, dist_comm, dist_mk] at hdist_q
    have hfin_qx := mk_nonneg_iff_not_isInfinite.mpr
      (not_isInfinite_pair_dist hS (z_rep q).2 hx_fin)
    have hlt_qx := ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom hfin_qx hdist_q
    have hle_m : (hyperCayleyDist S (z_rep q).1 x).toHyperreal ≤ m.toHyperreal :=
      ((div_lt_iff₀ hNpos).mp hlt_qx).le.trans hm_low
    exact mem_hyperCayleyBall_iff.mpr (Hypernat.toHyperreal_le_iff.mp hle_m)
  rcases Hyperext.ofSeq_surjective m with ⟨fm, hfm⟩
  choose fz hfz using fun q : AsymptoticCone S hS 1 N hN ↦ Hyperext.ofSeq_surjective (z_rep q).1
  have hcov_ev : ∀ᶠ i in hyperfilter ℕ,
      cayleyBall S (3 * fm i) ⊆ ⋃ q ∈ t, (fz q i * ·) '' cayleyBall S (fm i) := by
    by_contra hnot_ev
    have hex_ev : ∀ᶠ i in hyperfilter ℕ,
        ∃ a ∈ cayleyBall S (3 * fm i), a ∉ ⋃ q ∈ t, (fz q i * ·) '' cayleyBall S (fm i) := by
      refine (((hyperfilter ℕ).eventually_not).mpr hnot_ev).mono fun i hi ↦ ?_
      exact Set.not_subset.mp hi
    let fx : ℕ → G := fun i ↦
      if h : ∃ a ∈ cayleyBall S (3 * fm i), a ∉ ⋃ q ∈ t, (fz q i * ·) '' cayleyBall S (fm i)
      then Classical.choose h else 1
    have hfx_in : Hyperext.ofSeq fx ∈ hyperCayleyBall S 1 ((3 : Hypernat) * m) := by
      have h1_seq : (1 : Hyperext G) = Hyperext.ofSeq (fun _ ↦ 1) := by
        rw [Hyperext.ofSeq_def]; rfl
      have h3m_seq : (3 : Hypernat) * m = Hyperext.ofSeq (fun i ↦ 3 * fm i) := by
        rw [← hfm, Hyperext.ofSeq_def, Hyperext.ofSeq_def]
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [mem_hyperCayleyBall_iff, h1_seq, h3m_seq, hyperCayleyDist_ofSeq, hypernat_ofSeq_le]
      refine hex_ev.mono fun i hi ↦ ?_
      have hmem : fx i ∈ cayleyBall S (3 * fm i) := by
        simp only [fx, hi, ↓reduceDIte]
        exact (Classical.choose_spec hi).1
      rw [cayleyWordDist_one_left]
      exact cayleyWordLength_le_of_mem hmem
    obtain ⟨q, hqt, hfx_q⟩ := Set.mem_iUnion₂.mp (hcov_hyp hfx_in)
    rw [mem_hyperCayleyBall_iff, ← hfz q, ← hfm, hyperCayleyDist_ofSeq, hypernat_ofSeq_le] at hfx_q
    have hbot : ∀ᶠ _ in (hyperfilter ℕ : Filter ℕ), False :=
      (hex_ev.and hfx_q).mono fun i ⟨hi, hdi⟩ ↦ by
        have hnot_u : fx i ∉ ⋃ q' ∈ t, (fz q' i * ·) '' cayleyBall S (fm i) := by
          simp only [fx, hi, ↓reduceDIte]
          exact (Classical.choose_spec hi).2
        apply hnot_u
        refine Set.mem_iUnion₂.mpr ⟨q, hqt, (fz q i)⁻¹ * fx i, ?_, mul_inv_cancel_left _ _⟩
        exact (hS.cayleyWordLength_le_iff).mp (cayleyWordDist_def S (fz q i) (fx i) ▸ hdi)
    exact Filter.empty_notMem _ hbot
  obtain ⟨M_env, s, r, -, -, henv⟩ :=
    breuillardGreenTaoVirtualNilpotentEnvelope_iff.mp
      breuillardGreenTaoVirtualNilpotentEnvelope (one_le_pow₀ hK1 (n := 3))
  obtain ⟨M₀, hMM₀⟩ := exists_nat_ge M_env
  have hm_ge : ∀ᶠ i in hyperfilter ℕ, M₀ ≤ fm i := by
    have hlt := (Hypernat.isInfinite_def m).mp hm_inf M₀
    rw [← hfm, ← hypernat_ofSeq_natCast M₀, Hyperext.ofSeq_def, Hyperext.ofSeq_def,
      Filter.Germ.coe_lt] at hlt
    exact hlt.mono fun _ h ↦ h.le
  obtain ⟨i, hcov_i, hM₀_i⟩ := (hcov_ev.and hm_ge).exists
  let n : ℕ := fm i
  have hBfin : (S ^ n).Finite := cayleyBall_def S n ▸ finite_cayleyBall hS.finite n
  have hB1 : (1 : G) ∈ S ^ n := Set.one_mem_pow hS.one_mem
  have hBsymm : (S ^ n)⁻¹ = S ^ n := by rw [← inv_pow, hS.inv_eq_self]
  have hB3fin : ((S ^ n) ^ 3).Finite := cayleyBall_def (S ^ n) 3 ▸ finite_cayleyBall hBfin 3
  have hB3_le : (((S ^ n) ^ 3).ncard : ℝ) ≤ (K : ℝ) * ((S ^ n).ncard : ℝ) := by
    let B₀ : Finset G := hBfin.toFinset
    let U : Finset G := t.biUnion fun q ↦ B₀.image (fz q i * ·)
    have hsub_finset : hB3fin.toFinset ⊆ U := by
      intro a ha
      have ha3 : a ∈ cayleyBall S (3 * n) := by
        rw [cayleyBall_def, mul_comm 3 n, pow_mul]
        exact hB3fin.mem_toFinset.mp ha
      obtain ⟨q, hqt, b, hb, rfl⟩ := Set.mem_iUnion₂.mp (hcov_i ha3)
      rw [cayleyBall_def] at hb
      exact Finset.mem_biUnion.mpr
        ⟨q, hqt, Finset.mem_image.mpr ⟨b, hBfin.mem_toFinset.mpr hb, rfl⟩⟩
    have hcard_le : ((S ^ n) ^ 3).ncard ≤ K * (S ^ n).ncard := by
      have hc1 : ((S ^ n) ^ 3).ncard = hB3fin.toFinset.card :=
        (congrArg Set.ncard hB3fin.coe_toFinset.symm).trans (Set.ncard_coe_finset hB3fin.toFinset)
      have hc2 : (S ^ n).ncard = B₀.card :=
        (congrArg Set.ncard hBfin.coe_toFinset.symm).trans (Set.ncard_coe_finset B₀)
      rw [hc1, hc2]
      calc hB3fin.toFinset.card
          ≤ U.card := Finset.card_le_card hsub_finset
        _ ≤ ∑ q ∈ t, (B₀.image (fz q i * ·)).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ t, B₀.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = K * B₀.card := by simp [K]
    exact_mod_cast hcard_le
  have hAfin : ((S ^ n) ^ 2).Finite := cayleyBall_def (S ^ n) 2 ▸ finite_cayleyBall hBfin 2
  have hA : IsApproximateSubgroup ((K : ℝ) ^ 3) ((S ^ n) ^ 2) :=
    isApproximateSubgroup_sq_of_ncard_pow_three_le hBfin hB1 hBsymm hB3_le
  obtain ⟨G₀, H, hHnorm, henv₀⟩ := henv G ((S ^ n) ^ 2) hAfin hA
  obtain ⟨-, hHfin, -, -, hnil, ⟨Z, hZfin, -, hZM, hZcov⟩⟩ :=
    (isVirtuallyNilpotentEnvelope_iff _ _ _ _ _ _).mp henv₀
  have hZn : Z.ncard ≤ n := (Nat.cast_le.mp (hZM.trans hMM₀)).trans hM₀_i
  have hSn_cov : S ^ n ⊆ Z * (G₀ : Set G) := (Set.subset_pow hB1 (by decide)).trans hZcov
  have : G₀.FiniteIndex := finiteIndex_of_pow_subset_mul hS G₀ hZfin hZn hSn_cov
  obtain ⟨Γ, hΓfi, hΓnil⟩ := exists_finiteIndex_isNilpotentOfStep_of_quotient G₀ H hHfin hnil
  exact (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mpr ⟨Γ, s + 1, hΓfi, hΓnil⟩

private lemma properSpace_of_isVirtuallyNilpotent
    {S : Set G} (hS : IsFiniteSymmGenSet S) (g : Hyperext G)
    (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (hVN : IsVirtuallyNilpotent G) :
    ProperSpace (AsymptoticCone S hS g N hN) := by
  classical
  let e := translateIsometryEquiv S hS g N hN
  suffices h1 : ProperSpace (AsymptoticCone S hS 1 N hN) by
    exact e.isometry.antilipschitzWith.properSpace e.continuous e.surjective
  obtain ⟨Γ, s, hΓfi, hΓnil⟩ := (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mp hVN
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hgrowth⟩ := exists_cayleyGrowth_bounds_bassGuivarchStepSum hS Γ hΓnil
  let D : ℕ := PaperLib.Group.bassGuivarchStepSum Γ s
  refine properSpace_of_totallyBounded_closedBall_basepoint hS 1 N hN fun R h1R ↦ ?_
  by_contra hnot_tb
  let p₀ := basepoint S hS 1 N hN
  have hne : (Metric.closedBall p₀ R).Nonempty :=
    ⟨p₀, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨ε₀, q, hε₀, hq_mem, hq_sep⟩ := exists_separated_seq_of_not_totallyBounded hne hnot_tb
  let δ : ℝ := min ε₀ 1
  have hδ_pos : 0 < δ := lt_min hε₀ one_pos
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_sep : ∀ i j, i ≠ j → δ ≤ dist (q i) (q j) :=
    fun i j hij ↦ (min_le_left ε₀ 1).trans (hq_sep i j hij)
  have hR0 : 0 ≤ R := by linarith
  have hball_eq : Metric.closedBall p₀ R =
      projSet S hS 1 N hN (hyperCayleyBall S 1 (hyperNatFloor ((R : ℝ*) * N.toHyperreal))) := by
    dsimp only [p₀]
    rw [basepoint_def]
    exact closedBall_mk_eq_projSet hS 1 N hN (isFiniteScaledDist_self S 1 N) hR0
  let M : Hypernat := hyperNatFloor ((R : ℝ*) * N.toHyperreal)
  let L : Hypernat := hyperNatFloor (((δ / 4 : ℝ) : ℝ*) * N.toHyperreal)
  have hNpos : (0 : ℝ*) < N.toHyperreal := toHyperreal_pos_of_isInfinite hN
  have hmul8 : (δ / 8) * (8 / δ) = 1 := by field_simp [hδ_pos.ne']
  have hL_low : ((δ / 8 : ℝ) : ℝ*) * N.toHyperreal ≤ L.toHyperreal := by
    have hlt1 : (((δ / 4 : ℝ) : ℝ*) * N.toHyperreal) < L.toHyperreal + 1 := by
      rcases Hyperreal.ofSeq_surjective (((δ / 4 : ℝ) : ℝ*) * N.toHyperreal) with ⟨f, hf⟩
      dsimp only [L]
      rw [← hf, hyperNatFloor_ofSeq, Hypernat.toHyperreal_ofSeq]
      change Hyperreal.ofSeq f < Hyperreal.ofSeq (fun i ↦ (⌊f i⌋₊ : ℝ) + 1)
      exact Hyperreal.ofSeq_lt_ofSeq.mpr
        (Filter.Eventually.of_forall fun i ↦ Nat.lt_floor_add_one _)
    have h1_le : (1 : ℝ*) ≤ ((δ / 8 : ℝ) : ℝ*) * N.toHyperreal := by
      have hinf := (Hyperreal.isInfinite_def _).mp hN.toHyperreal_infinite (8 / δ)
      rw [abs_of_pos hNpos] at hinf
      have hmul := mul_lt_mul_of_pos_left hinf
        (Hyperreal.coe_pos.mpr (by positivity : (0 : ℝ) < δ / 8))
      have hc : ((δ / 8 : ℝ) : ℝ*) * ((8 / δ : ℝ) : ℝ*) = 1 := by
        rw [← Hyperreal.coe_mul, hmul8, Hyperreal.coe_one]
      exact (hc ▸ hmul).le
    have hsub8 : (δ / 4 : ℝ) - δ / 8 = δ / 8 := by ring
    have hsub : ((δ / 4 : ℝ) : ℝ*) * N.toHyperreal - ((δ / 8 : ℝ) : ℝ*) * N.toHyperreal =
        ((δ / 8 : ℝ) : ℝ*) * N.toHyperreal := by
      rw [← sub_mul, ← Hyperreal.coe_sub, hsub8]
    linarith
  have hL_up : L.toHyperreal ≤ ((δ / 4 : ℝ) : ℝ*) * N.toHyperreal :=
    toHyperreal_hyperNatFloor_le
      (mul_nonneg (Hyperreal.coe_nonneg.mpr (by positivity)) N.toHyperreal_nonneg)
  have hM_up : M.toHyperreal ≤ (R : ℝ*) * N.toHyperreal :=
    toHyperreal_hyperNatFloor_le
      (mul_nonneg (Hyperreal.coe_nonneg.mpr hR0) N.toHyperreal_nonneg)
  have hq_proj : ∀ k, ∃ (x : Hyperext G) (hx : IsFiniteScaledDist S 1 N x),
      x ∈ hyperCayleyBall S 1 M ∧ mk ⟨x, hx⟩ = q k := by
    intro k; have hk := hq_mem k; rwa [hball_eq, mem_projSet_iff] at hk
  choose x hx_fin hx_ball hx_mk using hq_proj
  have hx_sep : ∀ i j : ℕ, i ≠ j → (2 : Hypernat) * L + 1 ≤ hyperCayleyDist S (x i) (x j) := by
    intro i j hij
    have hdist : 3 * δ / 4 <
        dist (mk (hS := hS) (hN := hN) ⟨x i, hx_fin i⟩) (mk ⟨x j, hx_fin j⟩) := by
      rw [hx_mk i, hx_mk j]; linarith [hδ_sep i j hij]
    rw [dist_mk] at hdist
    have hfin_ij :=
      mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS (hx_fin i) (hx_fin j))
    have hlt_ij := coe_lt_of_lt_stdPart hfin_ij hdist
    have h34_le : ((3 * δ / 4 : ℝ) : ℝ*) * N.toHyperreal ≤
        (hyperCayleyDist S (x i) (x j)).toHyperreal :=
      ((lt_div_iff₀ hNpos).mp hlt_ij).le
    have h1_le : (1 : ℝ*) ≤ ((δ / 4 : ℝ) : ℝ*) * N.toHyperreal := by
      have h2 : ((δ / 8 : ℝ) : ℝ*) * N.toHyperreal ≤ ((δ / 4 : ℝ) : ℝ*) * N.toHyperreal :=
        mul_le_mul_of_nonneg_right (Hyperreal.coe_le_coe.mpr (by linarith)) N.toHyperreal_nonneg
      have hinf := (Hyperreal.isInfinite_def _).mp hN.toHyperreal_infinite (8 / δ)
      rw [abs_of_pos hNpos] at hinf
      have hmul := mul_lt_mul_of_pos_left hinf
        (Hyperreal.coe_pos.mpr (by positivity : (0 : ℝ) < δ / 8))
      have hc : ((δ / 8 : ℝ) : ℝ*) * ((8 / δ : ℝ) : ℝ*) = 1 := by
        rw [← Hyperreal.coe_mul, hmul8, Hyperreal.coe_one]
      exact ((hc ▸ hmul).le).trans h2
    have h2L1 : ((2 : Hypernat) * L + 1).toHyperreal ≤
        ((3 * δ / 4 : ℝ) : ℝ*) * N.toHyperreal := by
      have h2L1_hr : ((2 : Hypernat) * L + 1).toHyperreal =
          ((2 : ℝ) : ℝ*) * L.toHyperreal + 1 := by
        rw [Hypernat.toHyperreal_add, Hypernat.toHyperreal_mul]
        change Hypernat.toHyperreal ((2 : ℕ) : Hypernat) * L.toHyperreal +
          Hypernat.toHyperreal ((1 : ℕ) : Hypernat) = _
        rw [Hypernat.toHyperreal_natCast, Hypernat.toHyperreal_natCast]
        norm_num
      rw [h2L1_hr]
      have h2mul : ((2 : ℝ) : ℝ*) * L.toHyperreal ≤
          ((2 : ℝ) : ℝ*) * (((δ / 4 : ℝ) : ℝ*) * N.toHyperreal) :=
        mul_le_mul_of_nonneg_left hL_up (Hyperreal.coe_nonneg.mpr (by positivity))
      have h34_eq : (2 : ℝ) * (δ / 4) + δ / 4 = 3 * δ / 4 := by ring
      have heq_rhs : ((2 : ℝ) : ℝ*) * (((δ / 4 : ℝ) : ℝ*) * N.toHyperreal) +
          ((δ / 4 : ℝ) : ℝ*) * N.toHyperreal = ((3 * δ / 4 : ℝ) : ℝ*) * N.toHyperreal := by
        rw [← mul_assoc, ← Hyperreal.coe_mul, ← add_mul, ← Hyperreal.coe_add, h34_eq]
      linarith
    exact Hypernat.toHyperreal_le_iff.mp (h2L1.trans h34_le)
  let P : ℕ := ⌊(c₂ / c₁) * (8 * (R + 1) / δ) ^ D⌋₊ + 2
  rcases Hyperext.ofSeq_surjective N with ⟨fN, hfN⟩
  rcases Hyperext.ofSeq_surjective M with ⟨fM, hfM⟩
  rcases Hyperext.ofSeq_surjective L with ⟨fL, hfL⟩
  choose fx hfx using fun k : Fin P ↦ Hyperext.ofSeq_surjective (x k.1)
  have h1_seq : (1 : Hyperext G) = Hyperext.ofSeq (fun _ ↦ 1) := by
    rw [Hyperext.ofSeq_def]; rfl
  have hL_ge1 : ∀ᶠ i in hyperfilter ℕ, 1 ≤ fL i := by
    have hlt : (0 : Hypernat) < L := by
      rw [← Hypernat.toHyperreal_pos_iff]
      exact (mul_pos (Hyperreal.coe_pos.mpr (by positivity)) hNpos).trans_le hL_low
    have h0_seq : (0 : Hypernat) = Hyperext.ofSeq (fun _ ↦ 0) := by
      rw [Hyperext.ofSeq_def]; rfl
    rw [← hfL, h0_seq, Hyperext.ofSeq_def, Hyperext.ofSeq_def, Filter.Germ.coe_lt] at hlt
    exact hlt.mono fun _ h ↦ h
  have hL_low_ev : ∀ᶠ i in hyperfilter ℕ, (δ / 8) * (fN i : ℝ) ≤ (fL i : ℝ) := by
    rw [← hfN, ← hfL, Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq] at hL_low
    exact Hyperreal.ofSeq_le_ofSeq.mp hL_low
  have hL_up_ev : ∀ᶠ i in hyperfilter ℕ, (fL i : ℝ) ≤ (δ / 4) * (fN i : ℝ) := by
    rw [← hfN, ← hfL, Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq] at hL_up
    exact Hyperreal.ofSeq_le_ofSeq.mp hL_up
  have hM_up_ev : ∀ᶠ i in hyperfilter ℕ, (fM i : ℝ) ≤ R * (fN i : ℝ) := by
    rw [← hfN, ← hfM, Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq] at hM_up
    exact Hyperreal.ofSeq_le_ofSeq.mp hM_up
  have hball_ev : ∀ k : Fin P, ∀ᶠ i in hyperfilter ℕ, cayleyWordDist S 1 (fx k i) ≤ fM i := by
    intro k
    have hb := mem_hyperCayleyBall_iff.mp (hx_ball k.1)
    rw [h1_seq, ← hfx k, ← hfM, hyperCayleyDist_ofSeq, hypernat_ofSeq_le] at hb
    exact hb
  have hsep_ev : ∀ k₁ k₂ : Fin P,
      ∀ᶠ i in hyperfilter ℕ, k₁ ≠ k₂ → 2 * fL i + 1 ≤ cayleyWordDist S (fx k₁ i) (fx k₂ i) := by
    intro k₁ k₂
    by_cases hne_k : k₁ = k₂
    · subst hne_k; exact Filter.Eventually.of_forall fun _ h ↦ (h rfl).elim
    · have hs := hx_sep k₁.1 k₂.1 (fun hv ↦ hne_k (Fin.ext hv))
      have h2L1_eq : (2 : Hypernat) * L + 1 = Hyperext.ofSeq (fun i ↦ 2 * fL i + 1) := by
        rw [← hfL, Hyperext.ofSeq_def, Hyperext.ofSeq_def]
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [h2L1_eq, ← hfx k₁, ← hfx k₂, hyperCayleyDist_ofSeq, hypernat_ofSeq_le] at hs
      exact hs.mono fun _ h _ ↦ h
  have hall_ev := hL_ge1.and (hL_low_ev.and (hL_up_ev.and (hM_up_ev.and
    ((Filter.eventually_all.mpr hball_ev).and
      (Filter.eventually_all.mpr fun k₁ ↦ Filter.eventually_all.mpr (hsep_ev k₁))))))
  obtain ⟨i, hfL1, hfL_lo, hfL_hi, hfM_hi, hbi, hsi⟩ := hall_ev.exists
  have hBL_fin : (S ^ (fL i)).Finite := cayleyBall_def S (fL i) ▸ finite_cayleyBall hS.finite _
  have hBML_fin : (S ^ (fM i + fL i)).Finite :=
    cayleyBall_def S (fM i + fL i) ▸ finite_cayleyBall hS.finite _
  let B₀ : Finset G := hBL_fin.toFinset
  let B_big : Finset G := hBML_fin.toFinset
  let T : Fin P → Finset G := fun k ↦ B₀.image (fx k i * ·)
  have hT_disj : ((Finset.univ : Finset (Fin P)) : Set (Fin P)).PairwiseDisjoint T := by
    intro k₁ _ k₂ _ hne_k
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases Finset.mem_image.mp hz₁ with ⟨b₁, hb₁, hzb₁⟩
    rcases Finset.mem_image.mp hz₂ with ⟨b₂, hb₂, hzb₂⟩
    have hd₁ : cayleyWordDist S (fx k₁ i) z ≤ fL i := by
      rw [← hzb₁, cayleyWordDist_def, inv_mul_cancel_left]
      exact cayleyWordLength_le_of_mem (cayleyBall_def S (fL i) ▸ hBL_fin.mem_toFinset.mp hb₁)
    have hd₂ : cayleyWordDist S (fx k₂ i) z ≤ fL i := by
      rw [← hzb₂, cayleyWordDist_def, inv_mul_cancel_left]
      exact cayleyWordLength_le_of_mem (cayleyBall_def S (fL i) ▸ hBL_fin.mem_toFinset.mp hb₂)
    have htri := hS.cayleyWordDist_triangle (fx k₁ i) z (fx k₂ i)
    rw [hS.cayleyWordDist_comm z (fx k₂ i)] at htri
    have hge := hsi k₁ k₂ hne_k
    omega
  have hT_sub : Finset.univ.biUnion T ⊆ B_big := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨k, -, hzk⟩
    rcases Finset.mem_image.mp hzk with ⟨b, hb, rfl⟩
    have hd_k : cayleyWordDist S 1 (fx k i) ≤ fM i := hbi k
    have hd_b : cayleyWordDist S (fx k i) (fx k i * b) ≤ fL i := by
      rw [cayleyWordDist_def, inv_mul_cancel_left]
      exact cayleyWordLength_le_of_mem (cayleyBall_def S (fL i) ▸ hBL_fin.mem_toFinset.mp hb)
    have hd_tot : cayleyWordDist S 1 (fx k i * b) ≤ fM i + fL i :=
      (hS.cayleyWordDist_triangle 1 (fx k i) (fx k i * b)).trans (Nat.add_le_add hd_k hd_b)
    rw [cayleyWordDist_one_left, hS.cayleyWordLength_le_iff, cayleyBall_def] at hd_tot
    exact hBML_fin.mem_toFinset.mpr hd_tot
  have hcard_ineq : P * cayleyGrowth S (fL i) ≤ cayleyGrowth S (fM i + fL i) := by
    have h1 : (Finset.univ.biUnion T).card ≤ B_big.card := Finset.card_le_card hT_sub
    rw [Finset.card_biUnion hT_disj] at h1
    have h2 : ∑ k : Fin P, (T k).card = P * cayleyGrowth S (fL i) := by
      have htk : ∀ k : Fin P, (T k).card = cayleyGrowth S (fL i) := fun k ↦ by
        dsimp only [T]
        rw [Finset.card_image_of_injective _ (mul_right_injective (fx k i)),
          ← Set.ncard_coe_finset B₀, hBL_fin.coe_toFinset, ← cayleyGrowth_def]
      simp [htk]
    have h3 : B_big.card = cayleyGrowth S (fM i + fL i) := by
      rw [← Set.ncard_coe_finset B_big, hBML_fin.coe_toFinset, ← cayleyGrowth_def]
    omega
  have hlo := (hgrowth (fL i) hfL1).1
  have hhi := (hgrowth (fM i + fL i) (by omega)).2
  have hML_bound : (fM i + fL i : ℝ) ≤ (8 * (R + 1) / δ) * (fL i : ℝ) := by
    have h1 : (fM i + fL i : ℝ) ≤ (R + 1) * (fN i : ℝ) := by
      have hδ4 : (δ / 4) * (fN i : ℝ) ≤ 1 * (fN i : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    have h2 : (fN i : ℝ) ≤ (8 / δ) * (fL i : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hfL_lo (by positivity : (0 : ℝ) ≤ 8 / δ)
      have hc : (8 / δ) * (δ / 8) = 1 := by field_simp [hδ_pos.ne']
      linarith [show (8 / δ) * ((δ / 8) * (fN i : ℝ)) = fN i from by rw [← mul_assoc, hc, one_mul]]
    calc (fM i + fL i : ℝ)
        ≤ (R + 1) * (fN i : ℝ) := h1
      _ ≤ (R + 1) * ((8 / δ) * (fL i : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (8 * (R + 1) / δ) * (fL i : ℝ) := by ring
  have hpow_pos : (0 : ℝ) < (fL i : ℝ) ^ D := pow_pos (Nat.cast_pos.mpr (by omega)) D
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂
  have hP_le : (P : ℝ) ≤ (c₂ / c₁) * (8 * (R + 1) / δ) ^ D := by
    have hcast_ineq : (P : ℝ) * (cayleyGrowth S (fL i) : ℝ) ≤
        (cayleyGrowth S (fM i + fL i) : ℝ) := by
      exact_mod_cast hcard_ineq
    have hchain : (P : ℝ) * (c₁ * (fL i : ℝ) ^ D) ≤
        c₂ * ((8 * (R + 1) / δ) ^ D * (fL i : ℝ) ^ D) := by
      calc (P : ℝ) * (c₁ * (fL i : ℝ) ^ D)
          ≤ (P : ℝ) * (cayleyGrowth S (fL i) : ℝ) :=
            mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg P)
        _ ≤ (cayleyGrowth S (fM i + fL i) : ℝ) := hcast_ineq
        _ ≤ c₂ * ((fM i : ℝ) + (fL i : ℝ)) ^ D := by simpa [Nat.cast_add] using hhi
        _ ≤ c₂ * (((8 * (R + 1) / δ) * (fL i : ℝ)) ^ D) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hML_bound D) hc₂_pos.le
        _ = c₂ * ((8 * (R + 1) / δ) ^ D * (fL i : ℝ) ^ D) := by rw [mul_pow]
    have hcancel_L : (P : ℝ) * c₁ ≤ c₂ * (8 * (R + 1) / δ) ^ D :=
      le_of_mul_le_mul_right (by linarith) hpow_pos
    rw [← le_div_iff₀ hc₁] at hcancel_L
    exact hcancel_L.trans_eq (by ring)
  have hP_gt : (c₂ / c₁) * (8 * (R + 1) / δ) ^ D < (P : ℝ) := by
    dsimp only [P]
    push_cast
    linarith [Nat.lt_floor_add_one ((c₂ / c₁) * (8 * (R + 1) / δ) ^ D)]
  linarith

/-- **Properness, Separability, and Virtual-Nilpotence Rigidity of Asymptotic Cones**: for any
group `G`, finite symmetric generating set `S` containing `1`, observation center `g : Hyperext G`,
and infinite scale `N : Hypernat`, the following are equivalent:
1. `ProperSpace (AsymptoticCone S hS g N hN)`;
2. `SeparableSpace (AsymptoticCone S hS g N hN)`;
3. `IsVirtuallyNilpotent G`. -/
theorem proper_separable_virtuallyNilpotent_tfae (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    List.TFAE
      [ProperSpace (AsymptoticCone S hS g N hN),
       SeparableSpace (AsymptoticCone S hS g N hN),
       IsVirtuallyNilpotent G] := by
  tfae_have 1 → 2 := fun h ↦ @separableSpace_of_properSpace G _ S hS g N hN h
  tfae_have 2 → 1 := fun h ↦ @properSpace_of_separableSpace G _ S hS g N hN h
  tfae_have 1 → 3 := isVirtuallyNilpotent_of_properSpace hS g N hN
  tfae_have 3 → 1 := properSpace_of_isVirtuallyNilpotent hS g N hN
  tfae_finish

/-- `AsymptoticCone S hS g N hN` is a `ProperSpace` iff `G` is virtually nilpotent. -/
theorem properSpace_iff_isVirtuallyNilpotent (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    ProperSpace (AsymptoticCone S hS g N hN) ↔ IsVirtuallyNilpotent G :=
  ⟨isVirtuallyNilpotent_of_properSpace hS g N hN, properSpace_of_isVirtuallyNilpotent hS g N hN⟩

/-- `AsymptoticCone S hS g N hN` is a `SeparableSpace` iff `G` is virtually nilpotent. -/
theorem separableSpace_iff_isVirtuallyNilpotent (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    SeparableSpace (AsymptoticCone S hS g N hN) ↔ IsVirtuallyNilpotent G :=
  ⟨fun h ↦ isVirtuallyNilpotent_of_properSpace hS g N hN
      (@properSpace_of_separableSpace G _ S hS g N hN h),
   fun h ↦ @separableSpace_of_properSpace G _ S hS g N hN
      (properSpace_of_isVirtuallyNilpotent hS g N hN h)⟩

/-- On every asymptotic cone of a finitely generated group, `ProperSpace` and `SeparableSpace` are
equivalent. -/
theorem properSpace_iff_separableSpace (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    ProperSpace (AsymptoticCone S hS g N hN) ↔
      SeparableSpace (AsymptoticCone S hS g N hN) :=
  ⟨fun h ↦ @separableSpace_of_properSpace G _ S hS g N hN h,
   fun h ↦ @properSpace_of_separableSpace G _ S hS g N hN h⟩

end WithGroupRigidity

/-! ### Archetypes and Sharpness Witnesses -/

/-- Every asymptotic cone of `Multiplicative ℤ` is both proper and separable. -/
theorem properSpace_int (g : Hyperext (Multiplicative ℤ))
    (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    ProperSpace (AsymptoticCone intSymmGenSet isFiniteSymmGenSet_intSymmGenSet g N hN) ∧
      SeparableSpace (AsymptoticCone intSymmGenSet isFiniteSymmGenSet_intSymmGenSet g N hN) := by
  have hVN : IsVirtuallyNilpotent (Multiplicative ℤ) := ⟨⊤, inferInstance, inferInstance⟩
  exact ⟨(properSpace_iff_isVirtuallyNilpotent _ _ g N hN).mpr hVN,
    (separableSpace_iff_isVirtuallyNilpotent _ _ g N hN).mpr hVN⟩

/-- Hypothesis-sharpness witness on `FreeGroup (Fin 2)`: no asymptotic cone of `FreeGroup (Fin 2)`
is a `ProperSpace` (despite being complete and geodesic). -/
theorem not_properSpace_freeGroup_fin_two (g : Hyperext (FreeGroup (Fin 2)))
    (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    ¬ ProperSpace (AsymptoticCone freeGroupFin2SymmGenSet
        isFiniteSymmGenSet_freeGroupFin2SymmGenSet g N hN) :=
  fun h ↦ not_isVirtuallyNilpotent_freeGroup_fin_two
    ((properSpace_iff_isVirtuallyNilpotent _ _ g N hN).mp h)

/-- Hypothesis-sharpness witness on `FreeGroup (Fin 2)`: no asymptotic cone of `FreeGroup (Fin 2)`
is a `SeparableSpace`. -/
theorem not_separableSpace_freeGroup_fin_two (g : Hyperext (FreeGroup (Fin 2)))
    (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    ¬ SeparableSpace (AsymptoticCone freeGroupFin2SymmGenSet
        isFiniteSymmGenSet_freeGroupFin2SymmGenSet g N hN) :=
  fun h ↦ not_isVirtuallyNilpotent_freeGroup_fin_two
    ((separableSpace_iff_isVirtuallyNilpotent _ _ g N hN).mp h)

end ProperConeRigidity

end AsymptoticCone

end Group
