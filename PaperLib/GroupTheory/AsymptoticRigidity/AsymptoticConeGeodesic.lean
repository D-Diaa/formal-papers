module

public import PaperLib.GroupTheory.AsymptoticRigidity.AsymptoticCone
public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.Topology.MetricSpace.Length

/-!
# Completeness, Geodesicity, Symmetries, and Integer Isometry of Asymptotic Cones

This module establishes metric completeness, geodesicity, basepoint and generator symmetries, and
the isometric identification on `Multiplicative ℤ` for sequential asymptotic cones
`Group.AsymptoticCone S hS g N hN` along `Filter.hyperfilter ℕ`:

1. Metric completeness (`Group.AsymptoticCone.instCompleteSpace`) via countable saturation of
   hyperfinite Cayley balls and geodesicity (`Group.AsymptoticCone.instIsGeodesicSpace`) via
   rescaled discrete word prefixes.
2. Left-translation basepoint isometries (`Group.AsymptoticCone.translateIsometryEquiv`) and
   bi-Lipschitz equivalence across finite symmetric generating sets
   (`Group.AsymptoticCone.changeGenEquiv`,
   `Group.AsymptoticCone.exists_lipschitzWith_antilipschitzWith_changeGenEquiv`).
3. Isometric identification of the asymptotic cone of `Multiplicative ℤ` with `ℝ`
   (`Group.AsymptoticCone.intIsometryEquiv`, `Group.AsymptoticCone.intIsometryEquiv_one_mk`,
   `Group.AsymptoticCone.intIsometryEquiv_basepoint`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Completeness and geodesicity: `Group.AsymptoticCone.instCompleteSpace`,
  `Group.AsymptoticCone.instIsGeodesicSpace`.
- Basepoint and generator symmetries: `Group.AsymptoticCone.translateIsometryEquiv`,
  `Group.AsymptoticCone.translateIsometryEquiv_mk`,
  `Group.AsymptoticCone.translateIsometryEquiv_basepoint`,
  `Group.AsymptoticCone.changeGenEquiv`, `Group.AsymptoticCone.changeGenEquiv_mk`,
  `Group.AsymptoticCone.exists_lipschitzWith_antilipschitzWith_changeGenEquiv`.
- Integer cone isometry: `Group.AsymptoticCone.intIsometryEquiv`,
  `Group.AsymptoticCone.intIsometryEquiv_one_mk`,
  `Group.AsymptoticCone.intIsometryEquiv_basepoint`.
-/

public section

open Filter MeasureTheory.HyperfiniteLoeb Set
open scoped NNReal Pointwise Topology

namespace Group

namespace AsymptoticCone

section PrivateHelpers

private lemma mk_nonneg_iff_not_isInfinite {x : ℝ*} :
    0 ≤ ArchimedeanClass.mk x ↔ ¬ Hyperreal.IsInfinite x := by
  rw [Hyperreal.isInfinite_iff_mk_neg, not_lt]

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

private lemma stdPart_abs_eq {x : ℝ*} :
    ArchimedeanClass.stdPart |x| = |ArchimedeanClass.stdPart x| := by
  rcases le_or_gt 0 x with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg, abs_of_nonneg (ArchimedeanClass.stdPart_nonneg hnonneg)]
  · rw [abs_of_neg hneg, ArchimedeanClass.stdPart_neg,
      abs_of_nonpos (ArchimedeanClass.stdPart_nonpos hneg.le)]

private lemma toHyperreal_pos_of_isInfinite {N : Hypernat} (hN : Hypernat.IsInfinite N) :
    (0 : ℝ*) < N.toHyperreal := by
  rw [Hypernat.toHyperreal_pos_iff]
  simpa using (Hypernat.isInfinite_def N).mp hN 0

private lemma germMap_ofSeq {X Y : Type*} (h : X → Y) (f : ℕ → X) :
    Filter.Germ.map h (Hyperext.ofSeq f) = Hyperext.ofSeq (fun n ↦ h (f n)) := by
  rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def]; rfl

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

private lemma mul_toHyperreal_le_toHyperreal_hyperNatFloor {r : ℝ} (hr : 0 < r)
    {N : Hypernat} (hN : Hypernat.IsInfinite N) :
    (r : ℝ*) * N.toHyperreal ≤ (hyperNatFloor ((2 * r : ℝ*) * N.toHyperreal)).toHyperreal := by
  have hNpos : (0 : ℝ*) < N.toHyperreal := toHyperreal_pos_of_isInfinite hN
  have hlt1 : (2 * r : ℝ*) * N.toHyperreal <
      (hyperNatFloor ((2 * r : ℝ*) * N.toHyperreal)).toHyperreal + 1 := by
    rcases Hyperreal.ofSeq_surjective ((2 * r : ℝ*) * N.toHyperreal) with ⟨f, hf⟩
    rw [← hf, hyperNatFloor_ofSeq, Hypernat.toHyperreal_ofSeq]
    change Hyperreal.ofSeq f < Hyperreal.ofSeq (fun i ↦ (⌊f i⌋₊ : ℝ) + 1)
    exact Hyperreal.ofSeq_lt_ofSeq.mpr (Filter.Eventually.of_forall fun i ↦ Nat.lt_floor_add_one _)
  have h1_le : (1 : ℝ*) ≤ (r : ℝ*) * N.toHyperreal := by
    have hinf_rN : ((r⁻¹ : ℝ) : ℝ*) < N.toHyperreal := by
      have hinf := (Hyperreal.isInfinite_def _).mp hN.toHyperreal_infinite r⁻¹
      rwa [abs_of_pos hNpos] at hinf
    have hr' : (0 : ℝ*) < (r : ℝ*) := Hyperreal.coe_pos.mpr hr
    have hmul := mul_lt_mul_of_pos_left hinf_rN hr'
    have hc : (r : ℝ*) * ((r⁻¹ : ℝ) : ℝ*) = 1 := by
      rw [← Hyperreal.coe_mul, mul_inv_cancel₀ hr.ne', Hyperreal.coe_one]
    exact (hc ▸ hmul).le
  have hcast2r : ((2 * r : ℝ) : ℝ*) = (2 * r : ℝ*) := by push_cast; rfl
  have hcast2 : ((2 : ℝ) : ℝ*) = (2 : ℝ*) := by push_cast; rfl
  have h2r : (2 * r : ℝ*) * N.toHyperreal = 2 * ((r : ℝ*) * N.toHyperreal) := by
    rw [← hcast2r, Hyperreal.coe_mul, hcast2, mul_assoc]
  linarith

section GroupHelpers
variable {G : Type*} [Group G]

private lemma not_isInfinite_pair_dist {S : Set G} (hS : IsFiniteSymmGenSet S)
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

private lemma exists_word_of_mem_cayleyBall {S : Set G} :
    ∀ {n : ℕ} {g : G}, g ∈ cayleyBall S n →
      ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ l.prod = g
  | 0, _, hg => by
    rw [cayleyBall_zero, Set.mem_singleton_iff] at hg
    exact ⟨[], by simp, rfl, hg.symm⟩
  | n + 1, _, hg => by
    rw [cayleyBall_succ] at hg
    rcases hg with ⟨a, ha, s, hs, rfl⟩
    obtain ⟨l, hlS, hlen, hprod⟩ := exists_word_of_mem_cayleyBall ha
    refine ⟨l ++ [s], ?_, by simp [hlen], by simp [hprod]⟩
    intro x hx
    rcases List.mem_append.mp hx with hxl | hxs
    · exact hlS x hxl
    · rwa [List.mem_singleton.mp hxs]

private lemma prod_mem_cayleyBall_of_forall_mem {S : Set G} :
    ∀ {l : List G}, (∀ s ∈ l, s ∈ S) → l.prod ∈ cayleyBall S l.length
  | [], _ => by simp
  | s :: l, hl => by
    have hs : s ∈ S := hl s List.mem_cons_self
    have hrest : l.prod ∈ cayleyBall S l.length :=
      prod_mem_cayleyBall_of_forall_mem (fun a ha ↦ hl a (List.mem_cons_of_mem s ha))
    have hmul : s * l.prod ∈ S * cayleyBall S l.length := Set.mul_mem_mul hs hrest
    rw [cayleyBall_def, ← pow_succ'] at hmul
    simpa [cayleyBall_def, Nat.add_comm] using hmul

private lemma exists_word_of_cayleyWordDist {S : Set G} (hS : IsFiniteSymmGenSet S) (x y : G) :
    ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = cayleyWordDist S x y ∧ l.prod = x⁻¹ * y :=
  exists_word_of_mem_cayleyBall (cayleyWordDist_def S x y ▸ hS.mem_cayleyBall_cayleyWordLength _)

private lemma cayleyWordDist_le_of_word {S : Set G} {x y : G} {l : List G}
    (hlS : ∀ s ∈ l, s ∈ S) (hprod : x⁻¹ * y = l.prod) :
    cayleyWordDist S x y ≤ l.length :=
  cayleyWordLength_le_of_mem (hprod.symm ▸ prod_mem_cayleyBall_of_forall_mem hlS)

private lemma hyperCayleyDist_le_mul_of_le {S₁ S₂ : Set G} {K : ℕ}
    (hle : ∀ x y : G, cayleyWordDist S₂ x y ≤ K * cayleyWordDist S₁ x y)
    (x y : Hyperext G) :
    hyperCayleyDist S₂ x y ≤ (K : Hypernat) * hyperCayleyDist S₁ x y := by
  rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
  rcases Hyperext.ofSeq_surjective y with ⟨fy, rfl⟩
  rw [hyperCayleyDist_ofSeq, hyperCayleyDist_ofSeq, ← hypernat_ofSeq_natCast K,
    hypernat_ofSeq_mul, hypernat_ofSeq_le]
  exact Filter.Eventually.of_forall fun n ↦ hle (fx n) (fy n)

private lemma hyperCayleyDist_mul_self_right (S : Set G) (a b : Hyperext G) :
    hyperCayleyDist S (a * b) a = hyperCayleyDist S b 1 := by
  have h := hyperCayleyDist_mul_left S a b 1
  rwa [mul_one] at h

private lemma hyperCayleyDist_inv_mul_one (S : Set G) (a b : Hyperext G) :
    hyperCayleyDist S (a⁻¹ * b) 1 = hyperCayleyDist S b a := by
  have h := hyperCayleyDist_mul_left S a⁻¹ b a
  rwa [inv_mul_cancel] at h

end GroupHelpers

end PrivateHelpers

/-! ### Completeness, Geodesicity, and Cone Symmetries -/

section CompletenessAndSymmetries

variable {G : Type*} [Group G]

/-- **Completeness of the Asymptotic Cone**: `Group.AsymptoticCone S hS g N hN` is a complete
metric space. -/
instance instCompleteSpace (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    CompleteSpace (AsymptoticCone S hS g N hN) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  choose x_rep hx_rep using fun n ↦ surjective_mk (u n)
  obtain ⟨m, hm_mono, hm_bd⟩ : ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ k : ℕ, ∀ j ≥ m k, dist (u j) (u (m k)) < (1 / 2 : ℝ) ^ (k + 1) := by
    have hex : ∀ k : ℕ, ∃ M : ℕ, ∀ j ≥ M, ∀ l ≥ M, dist (u j) (u l) < (1 / 2 : ℝ) ^ (k + 1) :=
      fun k ↦ Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    choose M hM using hex
    let m : ℕ → ℕ := Nat.rec (M 0) (fun k prev ↦ max (prev + 1) (M (k + 1)))
    have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦
      (Nat.lt_succ_self (m k)).trans_le (le_max_left _ _)
    have hM_le : ∀ k : ℕ, M k ≤ m k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    exact ⟨m, hm_strict, fun k j hj ↦ hM k j ((hM_le k).trans hj) (m k) (hM_le k)⟩
  let y : ℕ → Hyperext G := fun k ↦ (x_rep (m k)).1
  have hy_fin : ∀ k : ℕ, IsFiniteScaledDist S g N (y k) := fun k ↦ (x_rep (m k)).2
  let r_k : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  let B : ℕ → Set (Hyperext G) := fun k ↦
    hyperCayleyBall S (y k) (hyperNatFloor ((2 * r_k k : ℝ*) * N.toHyperreal))
  have hB_int : ∀ k : ℕ, Hyperext.IsInternal (B k) :=
    fun k ↦ (isHyperfinite_hyperCayleyBall hS (y k) _).isInternal
  have hNpos : (0 : ℝ*) < N.toHyperreal := toHyperreal_pos_of_isInfinite hN
  have hB_fin : ∀ n : ℕ, (⋂ k ≤ n, B k).Nonempty := by
    intro n
    refine ⟨y n, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
    have hdist : dist (u (m n)) (u (m k)) < r_k k := hm_bd k (m n) (hm_mono.monotone hk)
    rw [← hx_rep (m n), ← hx_rep (m k), dist_comm, dist_mk] at hdist
    have hfin_kn := mk_nonneg_iff_not_isInfinite.mpr
      (not_isInfinite_pair_dist hS (hy_fin k) (hy_fin n))
    have hlt_kn : (hyperCayleyDist S (y k) (y n)).toHyperreal / N.toHyperreal <
        ((r_k k : ℝ) : ℝ*) :=
      ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom hfin_kn hdist
    have hle_mul : (hyperCayleyDist S (y k) (y n)).toHyperreal ≤ (r_k k : ℝ*) * N.toHyperreal :=
      (div_lt_iff₀ hNpos).mp hlt_kn |>.le
    have hle_fl : (hyperCayleyDist S (y k) (y n)).toHyperreal ≤
        (hyperNatFloor ((2 * r_k k : ℝ*) * N.toHyperreal)).toHyperreal :=
      hle_mul.trans
        (mul_toHyperreal_le_toHyperreal_hyperNatFloor (by dsimp only [r_k]; positivity) hN)
    exact mem_hyperCayleyBall_iff.mpr (Hypernat.toHyperreal_le_iff.mp hle_fl)
  obtain ⟨z, hz_inter⟩ := exists_mem_iInter_of_isInternal hB_int hB_fin
  have hz_mem : ∀ k : ℕ, z ∈ B k := fun k ↦ Set.mem_iInter.mp hz_inter k
  have hz_bound : ∀ k : ℕ,
      (hyperCayleyDist S (y k) z).toHyperreal / N.toHyperreal ≤ ((2 * r_k k : ℝ) : ℝ*) := by
    intro k
    have hnonneg : (0 : ℝ*) ≤ ((2 * r_k k : ℝ) : ℝ*) * N.toHyperreal :=
      mul_nonneg (Hyperreal.coe_nonneg.mpr (by dsimp only [r_k]; positivity)) N.toHyperreal_nonneg
    have hcast : ((2 * r_k k : ℝ) : ℝ*) = (2 * r_k k : ℝ*) := by push_cast; rfl
    have hle_fl : (hyperNatFloor ((2 * r_k k : ℝ*) * N.toHyperreal)).toHyperreal ≤
        ((2 * r_k k : ℝ) : ℝ*) * N.toHyperreal := by
      rw [hcast]
      exact toHyperreal_hyperNatFloor_le (hcast ▸ hnonneg)
    have hz_k : hyperCayleyDist S (y k) z ≤ hyperNatFloor ((2 * r_k k : ℝ*) * N.toHyperreal) :=
      mem_hyperCayleyBall_iff.mp (hz_mem k)
    rw [div_le_iff₀ hNpos]
    exact (Hypernat.toHyperreal_le_iff.mpr hz_k).trans hle_fl
  have hz_fin : IsFiniteScaledDist S g N z := by
    rw [isFiniteScaledDist_iff]
    have htri : (hyperCayleyDist S z g).toHyperreal / N.toHyperreal ≤
        (hyperCayleyDist S z (y 0)).toHyperreal / N.toHyperreal +
          (hyperCayleyDist S (y 0) g).toHyperreal / N.toHyperreal := by
      rw [← add_div, ← Hypernat.toHyperreal_add]
      exact div_le_div_of_nonneg_right
        (Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_triangle hS z (y 0) g))
        N.toHyperreal_nonneg
    have hzy0 :
        ¬ Hyperreal.IsInfinite ((hyperCayleyDist S z (y 0)).toHyperreal / N.toHyperreal) := by
      rw [hyperCayleyDist_comm hS]
      refine Hyperreal.not_isInfinite_of_le_coe (r := 2 * r_k 0) ?_
      rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
      exact hz_bound 0
    have hsum := not_isInfinite_add hzy0 (isFiniteScaledDist_iff.mp (hy_fin 0))
    intro hzinf
    rw [Hyperreal.isInfinite_def] at hsum hzinf
    push Not at hsum
    rcases hsum with ⟨r, hr⟩
    have hle_r : |(hyperCayleyDist S z g).toHyperreal / N.toHyperreal| ≤ (r : ℝ*) := by
      rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
      exact htri.trans ((le_abs_self _).trans hr)
    exact (hzinf r).not_ge hle_r
  refine ⟨mk ⟨z, hz_fin⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk_lt⟩ : ∃ k : ℕ, 3 * (1 / 2 : ℝ) ^ (k + 1) < ε := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun k : ℕ ↦ 3 * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      simpa using hpow.const_mul 3
    obtain ⟨k, hk⟩ := eventually_atTop.mp (h3.eventually (gt_mem_nhds hε))
    exact ⟨k, hk k le_rfl⟩
  refine ⟨m k, fun j hj ↦ ?_⟩
  have h1 : dist (u j) (u (m k)) < r_k k := hm_bd k j hj
  have h2 : dist (u (m k)) (mk ⟨z, hz_fin⟩) ≤ 2 * r_k k := by
    rw [← hx_rep (m k), dist_mk]
    have hfin := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS (hy_fin k) hz_fin)
    exact ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom hfin (hz_bound k)
  calc dist (u j) (mk ⟨z, hz_fin⟩)
      ≤ dist (u j) (u (m k)) + dist (u (m k)) (mk ⟨z, hz_fin⟩) := dist_triangle _ _ _
    _ < r_k k + 2 * r_k k := add_lt_add_of_lt_of_le h1 h2
    _ = 3 * (1 / 2 : ℝ) ^ (k + 1) := by dsimp only [r_k]; ring
    _ < ε := hk_lt

/-- **Geodesicity of the Asymptotic Cone**: `Group.AsymptoticCone S hS g N hN` is a geodesic
metric space (`TauCeti.IsGeodesicSpace`). -/
instance instIsGeodesicSpace (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    TauCeti.IsGeodesicSpace (AsymptoticCone S hS g N hN) := by
  refine ⟨fun p q ↦ ?_⟩
  rcases surjective_mk p with ⟨⟨x, hx⟩, rfl⟩
  rcases surjective_mk q with ⟨⟨y, hy⟩, rfl⟩
  rcases Hyperext.ofSeq_surjective x with ⟨fx, hfx⟩
  rcases Hyperext.ofSeq_surjective y with ⟨fy, hfy⟩
  rcases Hyperext.ofSeq_surjective N with ⟨fN, hfN⟩
  choose fw hfwS hfw_len hfw_prod using fun i ↦ exists_word_of_cayleyWordDist hS (fx i) (fy i)
  let pt : ℝ → Hyperext G := fun t ↦
    Hyperext.ofSeq fun i ↦
      fx i * ((fw i).take ⌊t * (cayleyWordDist S (fx i) (fy i) : ℝ)⌋₊).prod
  have hpt_dist_x : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      hyperCayleyDist S x (pt t) ≤
        hyperNatFloor ((t : ℝ*) * (hyperCayleyDist S x y).toHyperreal) := by
    intro t ht0 ht1
    subst hfx hfy
    have hmul :
        (t : ℝ*) * (hyperCayleyDist S (Hyperext.ofSeq fx) (Hyperext.ofSeq fy)).toHyperreal =
          Hyperreal.ofSeq (fun i ↦ t * (cayleyWordDist S (fx i) (fy i) : ℝ)) := by
      rw [hyperCayleyDist_ofSeq, Hypernat.toHyperreal_ofSeq]; rfl
    rw [hmul, hyperNatFloor_ofSeq, hyperCayleyDist_ofSeq, hypernat_ofSeq_le]
    refine Filter.Eventually.of_forall fun i ↦ ?_
    let ki : ℕ := ⌊t * (cayleyWordDist S (fx i) (fy i) : ℝ)⌋₊
    have htakeS : ∀ s ∈ (fw i).take ki, s ∈ S :=
      fun s hs ↦ hfwS i s (List.mem_of_mem_take hs)
    have hprod_i : (fx i)⁻¹ * (fx i * ((fw i).take ki).prod) = ((fw i).take ki).prod :=
      inv_mul_cancel_left _ _
    have hlen_le : ((fw i).take ki).length ≤ ki := by
      rw [List.length_take]
      omega
    exact (cayleyWordDist_le_of_word htakeS hprod_i).trans hlen_le
  have hpt_fin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsFiniteScaledDist S g N (pt t) := by
    intro t ht0 ht1
    have hle_ball : hyperCayleyDist S x (pt t) ≤ hyperCayleyDist S x y := by
      have h1 : (hyperCayleyDist S x (pt t)).toHyperreal ≤
          (t : ℝ*) * (hyperCayleyDist S x y).toHyperreal :=
        (Hypernat.toHyperreal_le_iff.mpr (hpt_dist_x t ht0 ht1)).trans
          (toHyperreal_hyperNatFloor_le (mul_nonneg (Hyperreal.coe_nonneg.mpr ht0)
            (Hypernat.toHyperreal_nonneg _)))
      have h2 : (t : ℝ*) * (hyperCayleyDist S x y).toHyperreal ≤
          (hyperCayleyDist S x y).toHyperreal := by
        simpa using mul_le_mul_of_nonneg_right (Hyperreal.coe_le_coe.mpr ht1)
          (Hypernat.toHyperreal_nonneg _)
      exact Hypernat.toHyperreal_le_iff.mp (h1.trans h2)
    have htri : (hyperCayleyDist S (pt t) g).toHyperreal / N.toHyperreal ≤
        (hyperCayleyDist S x y).toHyperreal / N.toHyperreal +
          (hyperCayleyDist S x g).toHyperreal / N.toHyperreal := by
      rw [← add_div, ← Hypernat.toHyperreal_add]
      refine div_le_div_of_nonneg_right (Hypernat.toHyperreal_le_iff.mpr ?_) N.toHyperreal_nonneg
      calc hyperCayleyDist S (pt t) g
          ≤ hyperCayleyDist S (pt t) x + hyperCayleyDist S x g :=
            hyperCayleyDist_triangle hS _ _ _
        _ = hyperCayleyDist S x (pt t) + hyperCayleyDist S x g := by
            rw [hyperCayleyDist_comm hS]
        _ ≤ hyperCayleyDist S x y + hyperCayleyDist S x g := add_le_add hle_ball le_rfl
    have hsum :=
      not_isInfinite_add (not_isInfinite_pair_dist hS hx hy) (isFiniteScaledDist_iff.mp hx)
    rw [isFiniteScaledDist_iff]
    intro hinf
    rw [Hyperreal.isInfinite_def] at hsum hinf
    push Not at hsum
    rcases hsum with ⟨r, hr⟩
    have hle_r : |(hyperCayleyDist S (pt t) g).toHyperreal / N.toHyperreal| ≤ (r : ℝ*) := by
      rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
      exact htri.trans ((le_abs_self _).trans hr)
    exact (hinf r).not_ge hle_r
  classical
  let γ : ℝ → AsymptoticCone S hS g N hN := fun t ↦
    if h : 0 ≤ t ∧ t ≤ 1 then mk ⟨pt t, hpt_fin t h.1 h.2⟩ else mk ⟨x, hx⟩
  have hγ_apply : ∀ t (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      γ t = mk ⟨pt t, hpt_fin t ht0 ht1⟩ := fun t ht0 ht1 ↦ by
    simp only [γ, ht0, ht1, and_self, ↓reduceDIte]
  have hγ0 : γ 0 = mk ⟨x, hx⟩ := by
    rw [hγ_apply 0 le_rfl zero_le_one, mk_eq_mk_iff, asymptoticConeRel_iff]
    change Hyperreal.IsInfinitesimal ((hyperCayleyDist S (pt 0) x).toHyperreal / N.toHyperreal)
    have hpt0 : pt 0 = x := by
      subst hfx
      dsimp only [pt]
      simp
    rw [hpt0, hyperCayleyDist_self, Hypernat.toHyperreal_zero, zero_div]
    exact Hyperreal.isInfinitesimal_zero
  have hγ1 : γ 1 = mk ⟨y, hy⟩ := by
    rw [hγ_apply 1 zero_le_one le_rfl, mk_eq_mk_iff, asymptoticConeRel_iff]
    change Hyperreal.IsInfinitesimal ((hyperCayleyDist S (pt 1) y).toHyperreal / N.toHyperreal)
    have hpt1 : pt 1 = y := by
      subst hfx hfy
      dsimp only [pt]
      rw [Hyperext.ofSeq_eq_ofSeq]
      refine Filter.Eventually.of_forall fun i ↦ ?_
      have hlen : (fw i).length ≤ ⌊(1 : ℝ) * (cayleyWordDist S (fx i) (fy i) : ℝ)⌋₊ := by
        simp [hfw_len i]
      rw [List.take_of_length_le hlen, hfw_prod i, mul_inv_cancel_left]
    rw [hpt1, hyperCayleyDist_self, Hypernat.toHyperreal_zero, zero_div]
    exact Hyperreal.isInfinitesimal_zero
  refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le hγ0 hγ1 fun s hs t ht hst ↦ ?_⟩
  rw [hγ_apply s hs.1 hs.2, hγ_apply t ht.1 ht.2, dist_mk, dist_mk]
  have hfin_st := mk_nonneg_iff_not_isInfinite.mpr
    (not_isInfinite_pair_dist hS (hpt_fin s hs.1 hs.2) (hpt_fin t ht.1 ht.2))
  have hdist_st : (hyperCayleyDist S (pt s) (pt t)).toHyperreal ≤
      ((t - s : ℝ) : ℝ*) * (hyperCayleyDist S x y).toHyperreal + 1 := by
    subst hfx hfy
    rw [hyperCayleyDist_ofSeq, hyperCayleyDist_ofSeq, Hypernat.toHyperreal_ofSeq,
      Hypernat.toHyperreal_ofSeq]
    have hadd_one : ((t - s : ℝ) : ℝ*) *
          Hyperreal.ofSeq (fun i ↦ (cayleyWordDist S (fx i) (fy i) : ℝ)) + 1 =
        Hyperreal.ofSeq (fun i ↦ (t - s) * (cayleyWordDist S (fx i) (fy i) : ℝ) + 1) := rfl
    rw [hadd_one, Hyperreal.ofSeq_le_ofSeq]
    refine Filter.Eventually.of_forall fun i ↦ ?_
    let m := cayleyWordDist S (fx i) (fy i)
    let ks := ⌊s * (m : ℝ)⌋₊
    let kt := ⌊t * (m : ℝ)⌋₊
    have hkst : ks ≤ kt := Nat.floor_mono (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg m))
    let seg := ((fw i).drop ks).take (kt - ks)
    have hsegS : ∀ a ∈ seg, a ∈ S :=
      fun a ha ↦ hfwS i a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
    have htake_split : (fw i).take kt = (fw i).take ks ++ seg := by
      have hkt_eq : kt = ks + (kt - ks) := (Nat.add_sub_cancel' hkst).symm
      rw [hkt_eq, List.take_add]
    have hprod_eq : (fx i * ((fw i).take ks).prod)⁻¹ * (fx i * ((fw i).take kt).prod) =
        seg.prod := by
      rw [htake_split, List.prod_append]
      group
    have hseg_len : seg.length ≤ kt - ks := by
      dsimp only [seg]
      rw [List.length_take]
      omega
    have hd_le : cayleyWordDist S (fx i * ((fw i).take ks).prod)
        (fx i * ((fw i).take kt).prod) ≤ kt - ks :=
      (cayleyWordDist_le_of_word hsegS hprod_eq).trans hseg_len
    have hks_gt : s * (m : ℝ) - 1 < (ks : ℝ) := by linarith [Nat.lt_floor_add_one (s * (m : ℝ))]
    have hkt_le_r : (kt : ℝ) ≤ t * (m : ℝ) := Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg m))
    have hsub_cast : ((kt - ks : ℕ) : ℝ) = (kt : ℝ) - (ks : ℝ) := Nat.cast_sub hkst
    have hd_real : (cayleyWordDist S (fx i * ((fw i).take ks).prod)
        (fx i * ((fw i).take kt).prod) : ℝ) ≤ ((kt - ks : ℕ) : ℝ) := by exact_mod_cast hd_le
    linarith
  have hdiv_le : (hyperCayleyDist S (pt s) (pt t)).toHyperreal / N.toHyperreal ≤
      ((t - s : ℝ) : ℝ*) * ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) +
        N.toHyperreal⁻¹ := by
    calc (hyperCayleyDist S (pt s) (pt t)).toHyperreal / N.toHyperreal
        ≤ (((t - s : ℝ) : ℝ*) * (hyperCayleyDist S x y).toHyperreal + 1) / N.toHyperreal :=
          div_le_div_of_nonneg_right hdist_st N.toHyperreal_nonneg
      _ = ((t - s : ℝ) : ℝ*) * ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) +
          N.toHyperreal⁻¹ := by rw [add_div, mul_div_assoc, one_div]
  have hfin_xy := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS hx hy)
  have hfin_ts : 0 ≤ ArchimedeanClass.mk ((t - s : ℝ) : ℝ*) :=
    Hyperreal.archimedeanClassMk_coe_nonneg (t - s)
  have hfin_prod : 0 ≤ ArchimedeanClass.mk
      (((t - s : ℝ) : ℝ*) * ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal)) := by
    rw [ArchimedeanClass.mk_mul]
    exact add_nonneg hfin_ts hfin_xy
  have hfin_inv : 0 ≤ ArchimedeanClass.mk N.toHyperreal⁻¹ :=
    (Hyperreal.isInfinitesimal_iff_mk_pos.mp hN.inv_toHyperreal_infinitesimal).le
  have hfin_rhs : 0 ≤ ArchimedeanClass.mk
      (((t - s : ℝ) : ℝ*) * ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) +
        N.toHyperreal⁻¹) := by
    have hnot1 := mk_nonneg_iff_not_isInfinite.mp hfin_prod
    have hnot2 := mk_nonneg_iff_not_isInfinite.mp hfin_inv
    exact mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_add hnot1 hnot2)
  calc ArchimedeanClass.stdPart ((hyperCayleyDist S (pt s) (pt t)).toHyperreal / N.toHyperreal)
      ≤ ArchimedeanClass.stdPart
          (((t - s : ℝ) : ℝ*) * ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) +
            N.toHyperreal⁻¹) :=
        ArchimedeanClass.stdPart_monotoneOn hfin_st hfin_rhs hdiv_le
    _ = ArchimedeanClass.stdPart
          (((t - s : ℝ) : ℝ*) * ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal)) +
          ArchimedeanClass.stdPart N.toHyperreal⁻¹ :=
        ArchimedeanClass.stdPart_add hfin_prod hfin_inv
    _ = (t - s) *
          ArchimedeanClass.stdPart ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) := by
        rw [ArchimedeanClass.stdPart_mul hfin_ts hfin_xy, Hyperreal.stdPart_coe,
          Hyperreal.stdPart_eq_zero_of_isInfinitesimal hN.inv_toHyperreal_infinitesimal, add_zero]

/-- **Left-Translation Isometry**: left multiplication by `g` induces a surjective isometry
`AsymptoticCone S hS 1 N hN ≃ᵢ AsymptoticCone S hS g N hN`. -/
noncomputable def translateIsometryEquiv (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    AsymptoticCone S hS 1 N hN ≃ᵢ AsymptoticCone S hS g N hN where
  toEquiv :=
    { toFun := Quotient.lift
        (fun x : {x : Hyperext G // IsFiniteScaledDist S 1 N x} ↦
          mk ⟨g * x.1, by
            rw [isFiniteScaledDist_iff, hyperCayleyDist_mul_self_right]
            exact isFiniteScaledDist_iff.mp x.2⟩)
        (fun x y hxy ↦ by
          rw [mk_eq_mk_iff, asymptoticConeRel_iff, hyperCayleyDist_mul_left]
          exact asymptoticConeRel_iff.mp ((asymptoticConeSubSetoid_equiv S hS 1 N hN _ _).mp hxy))
        ∘ AsymptoticCone.toQuot
      invFun := Quotient.lift
        (fun x : {x : Hyperext G // IsFiniteScaledDist S g N x} ↦
          mk ⟨g⁻¹ * x.1, by
            rw [isFiniteScaledDist_iff, hyperCayleyDist_inv_mul_one]
            exact isFiniteScaledDist_iff.mp x.2⟩)
        (fun x y hxy ↦ by
          rw [mk_eq_mk_iff, asymptoticConeRel_iff, hyperCayleyDist_mul_left]
          exact asymptoticConeRel_iff.mp ((asymptoticConeSubSetoid_equiv S hS g N hN _ _).mp hxy))
        ∘ AsymptoticCone.toQuot
      left_inv p := by
        induction p using ind with | _ x =>
        simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk, inv_mul_cancel_left]
      right_inv p := by
        induction p using ind with | _ x =>
        simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk, mul_inv_cancel_left] }
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    induction p using ind with | _ x =>
    induction q using ind with | _ y =>
    simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk, dist_mk, hyperCayleyDist_mul_left]

/-- Evaluation of `AsymptoticCone.translateIsometryEquiv` on quotient classes. -/
@[simp, grind =]
theorem translateIsometryEquiv_mk {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N}
    (x : {x : Hyperext G // IsFiniteScaledDist S 1 N x}) :
    translateIsometryEquiv S hS g N hN (mk x) =
      mk ⟨g * x.1, by
        rw [isFiniteScaledDist_iff, hyperCayleyDist_mul_self_right]
        exact isFiniteScaledDist_iff.mp x.2⟩ := by
  unfold translateIsometryEquiv
  change (Quotient.lift _ _ ∘ AsymptoticCone.toQuot) (mk x) = _
  simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk]

/-- `translateIsometryEquiv` maps `basepoint S hS 1 N hN` to `basepoint S hS g N hN`. -/
@[simp]
theorem translateIsometryEquiv_basepoint (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    translateIsometryEquiv S hS g N hN (basepoint S hS 1 N hN) = basepoint S hS g N hN := by
  rw [basepoint_def, basepoint_def, translateIsometryEquiv_mk, mk_eq_mk_iff, asymptoticConeRel_iff]
  change Hyperreal.IsInfinitesimal ((hyperCayleyDist S (g * 1) g).toHyperreal / N.toHyperreal)
  rw [mul_one, hyperCayleyDist_self, Hypernat.toHyperreal_zero, zero_div]
  exact Hyperreal.isInfinitesimal_zero

/-- Canonical bijection between asymptotic cones defined over two finite symmetric generating sets
`S₁` and `S₂` containing `1`. -/
noncomputable def changeGenEquiv {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    AsymptoticCone S₁ hS₁ g N hN ≃ AsymptoticCone S₂ hS₂ g N hN where
  toFun := Quotient.lift
    (fun x : {x : Hyperext G // IsFiniteScaledDist S₁ g N x} ↦
      mk ⟨x.1, (isFiniteScaledDist_iff_of_isFiniteSymmGenSet hS₁ hS₂ g N x.1).mp x.2⟩)
    (fun x y hxy ↦ by
      rw [mk_eq_mk_iff]
      exact (asymptoticConeRel_iff_of_isFiniteSymmGenSet hS₁ hS₂ N x.1 y.1).mp
        ((asymptoticConeSubSetoid_equiv S₁ hS₁ g N hN _ _).mp hxy))
    ∘ AsymptoticCone.toQuot
  invFun := Quotient.lift
    (fun x : {x : Hyperext G // IsFiniteScaledDist S₂ g N x} ↦
      mk ⟨x.1, (isFiniteScaledDist_iff_of_isFiniteSymmGenSet hS₁ hS₂ g N x.1).mpr x.2⟩)
    (fun x y hxy ↦ by
      rw [mk_eq_mk_iff]
      exact (asymptoticConeRel_iff_of_isFiniteSymmGenSet hS₁ hS₂ N x.1 y.1).mpr
        ((asymptoticConeSubSetoid_equiv S₂ hS₂ g N hN _ _).mp hxy))
    ∘ AsymptoticCone.toQuot
  left_inv p := by
    induction p using ind with | _ x =>
    simp
  right_inv p := by
    induction p using ind with | _ x =>
    simp

/-- Evaluation of `AsymptoticCone.changeGenEquiv` on quotient classes. -/
@[simp, grind =]
theorem changeGenEquiv_mk {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (x : {x : Hyperext G // IsFiniteScaledDist S₁ g N x}) :
    changeGenEquiv hS₁ hS₂ g N hN (mk x) =
      mk ⟨x.1, (isFiniteScaledDist_iff_of_isFiniteSymmGenSet hS₁ hS₂ g N x.1).mp x.2⟩ := by
  unfold changeGenEquiv
  change (Quotient.lift _ _ ∘ AsymptoticCone.toQuot) (mk x) = _
  simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk]

/-- **Bi-Lipschitz Equivalence Across Generating Sets**: `changeGenEquiv hS₁ hS₂ g N hN` is both
`LipschitzWith K` and `AntilipschitzWith K` for some `K ≥ 1`. -/
theorem exists_lipschitzWith_antilipschitzWith_changeGenEquiv {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    ∃ K : ℝ≥0, 1 ≤ K ∧
      LipschitzWith K (changeGenEquiv hS₁ hS₂ g N hN) ∧
      AntilipschitzWith K (changeGenEquiv hS₁ hS₂ g N hN) := by
  obtain ⟨L₁, hL₁, hle₁⟩ := exists_cayleyWordDist_le_mul hS₁ hS₂
  obtain ⟨L₂, hL₂, hle₂⟩ := exists_cayleyWordDist_le_mul hS₂ hS₁
  let L : ℕ := max L₁ L₂
  have hL : 1 ≤ L := hL₁.trans (le_max_left L₁ L₂)
  refine ⟨(L : ℝ≥0), by exact_mod_cast hL, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    induction p using ind with | _ x =>
    induction q using ind with | _ y =>
    rw [changeGenEquiv_mk, changeGenEquiv_mk, dist_mk, dist_mk]
    have hxy₁ := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS₁ x.2 y.2)
    have hxy₂ := mk_nonneg_iff_not_isInfinite.mpr
      (not_isInfinite_pair_dist hS₂
        ((isFiniteScaledDist_iff_of_isFiniteSymmGenSet hS₁ hS₂ g N x.1).mp x.2)
        ((isFiniteScaledDist_iff_of_isFiniteSymmGenSet hS₁ hS₂ g N y.1).mp y.2))
    have hL_cast : ((L : ℝ) : ℝ*) = (L : ℝ*) := map_natCast Hyperreal.coeRingHom L
    have hfin_L : 0 ≤ ArchimedeanClass.mk ((L : ℝ) : ℝ*) :=
      Hyperreal.archimedeanClassMk_coe_nonneg L
    have hfin_prod : 0 ≤ ArchimedeanClass.mk
        (((L : ℝ) : ℝ*) * ((hyperCayleyDist S₁ x.1 y.1).toHyperreal / N.toHyperreal)) := by
      rw [ArchimedeanClass.mk_mul]
      exact add_nonneg hfin_L hxy₁
    have hhyp := Hypernat.toHyperreal_le_iff.mpr
      (hyperCayleyDist_le_mul_of_le (fun a b ↦ (hle₁ a b).trans
        (Nat.mul_le_mul_right _ (le_max_left L₁ L₂))) x.1 y.1)
    rw [Hypernat.toHyperreal_mul, Hypernat.toHyperreal_natCast, ← hL_cast] at hhyp
    have hdiv : (hyperCayleyDist S₂ x.1 y.1).toHyperreal / N.toHyperreal ≤
        ((L : ℝ) : ℝ*) * ((hyperCayleyDist S₁ x.1 y.1).toHyperreal / N.toHyperreal) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hhyp N.toHyperreal_nonneg
    calc ArchimedeanClass.stdPart ((hyperCayleyDist S₂ x.1 y.1).toHyperreal / N.toHyperreal)
        ≤ ArchimedeanClass.stdPart
            (((L : ℝ) : ℝ*) * ((hyperCayleyDist S₁ x.1 y.1).toHyperreal / N.toHyperreal)) :=
          ArchimedeanClass.stdPart_monotoneOn hxy₂ hfin_prod hdiv
      _ = (L : ℝ) * ArchimedeanClass.stdPart
            ((hyperCayleyDist S₁ x.1 y.1).toHyperreal / N.toHyperreal) := by
          rw [ArchimedeanClass.stdPart_mul hfin_L hxy₁, Hyperreal.stdPart_coe]
  · refine AntilipschitzWith.of_le_mul_dist fun p q ↦ ?_
    induction p using ind with | _ x =>
    induction q using ind with | _ y =>
    rw [changeGenEquiv_mk, changeGenEquiv_mk, dist_mk, dist_mk]
    have hxy₁ := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS₁ x.2 y.2)
    have hxy₂ := mk_nonneg_iff_not_isInfinite.mpr
      (not_isInfinite_pair_dist hS₂
        ((isFiniteScaledDist_iff_of_isFiniteSymmGenSet hS₁ hS₂ g N x.1).mp x.2)
        ((isFiniteScaledDist_iff_of_isFiniteSymmGenSet hS₁ hS₂ g N y.1).mp y.2))
    have hL_cast : ((L : ℝ) : ℝ*) = (L : ℝ*) := map_natCast Hyperreal.coeRingHom L
    have hfin_L : 0 ≤ ArchimedeanClass.mk ((L : ℝ) : ℝ*) :=
      Hyperreal.archimedeanClassMk_coe_nonneg L
    have hfin_prod : 0 ≤ ArchimedeanClass.mk
        (((L : ℝ) : ℝ*) * ((hyperCayleyDist S₂ x.1 y.1).toHyperreal / N.toHyperreal)) := by
      rw [ArchimedeanClass.mk_mul]
      exact add_nonneg hfin_L hxy₂
    have hhyp := Hypernat.toHyperreal_le_iff.mpr
      (hyperCayleyDist_le_mul_of_le (fun a b ↦ (hle₂ a b).trans
        (Nat.mul_le_mul_right _ (le_max_right L₁ L₂))) x.1 y.1)
    rw [Hypernat.toHyperreal_mul, Hypernat.toHyperreal_natCast, ← hL_cast] at hhyp
    have hdiv : (hyperCayleyDist S₁ x.1 y.1).toHyperreal / N.toHyperreal ≤
        ((L : ℝ) : ℝ*) * ((hyperCayleyDist S₂ x.1 y.1).toHyperreal / N.toHyperreal) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hhyp N.toHyperreal_nonneg
    calc ArchimedeanClass.stdPart ((hyperCayleyDist S₁ x.1 y.1).toHyperreal / N.toHyperreal)
        ≤ ArchimedeanClass.stdPart
            (((L : ℝ) : ℝ*) * ((hyperCayleyDist S₂ x.1 y.1).toHyperreal / N.toHyperreal)) :=
          ArchimedeanClass.stdPart_monotoneOn hxy₁ hfin_prod hdiv
      _ = (L : ℝ) * ArchimedeanClass.stdPart
            ((hyperCayleyDist S₂ x.1 y.1).toHyperreal / N.toHyperreal) := by
          rw [ArchimedeanClass.stdPart_mul hfin_L hxy₂, Hyperreal.stdPart_coe]

end CompletenessAndSymmetries

/-! ### Isometric Identification of the Asymptotic Cone of `ℤ` -/

section IntCone

private lemma cayleyWordDist_intSymmGenSet (a b : Multiplicative ℤ) :
    cayleyWordDist intSymmGenSet a b = (b.toAdd - a.toAdd).natAbs := by
  rw [cayleyWordDist_def]
  have hdiff : (a⁻¹ * b).toAdd = b.toAdd - a.toAdd := by
    rw [toAdd_mul, toAdd_inv, neg_add_eq_sub]
  refine le_antisymm ?_ ?_
  · apply cayleyWordLength_le_of_mem
    have hmem : (a⁻¹ * b).toAdd ∈
        Set.Icc (-((b.toAdd - a.toAdd).natAbs : ℤ)) ((b.toAdd - a.toAdd).natAbs : ℤ) := by
      rw [hdiff, Set.mem_Icc]; omega
    have hball : ∀ n : ℕ, ∀ x : Multiplicative ℤ,
        x ∈ cayleyBall intSymmGenSet n ↔ x.toAdd ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := by
      intro n x
      refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
      · induction n generalizing x with
        | zero => rw [cayleyBall_zero, Set.mem_singleton_iff]; rintro rfl; simp
        | succ n ih =>
          rw [cayleyBall_succ]; rintro ⟨y, hy, s, hs, rfl⟩
          obtain ⟨hy1, hy2⟩ := ih y hy
          have hs_bd : s.toAdd ∈ Set.Icc (-1 : ℤ) 1 := by
            rcases mem_intSymmGenSet_iff.mp hs with rfl | rfl | rfl <;> simp
          obtain ⟨hs1, hs2⟩ := hs_bd
          rw [toAdd_mul, Set.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
      · let k : ℤ := x.toAdd
        have hnat : k.natAbs ≤ n := by omega
        by_cases hnonneg : 0 ≤ k
        · have hx_eq : (Multiplicative.ofAdd (1 : ℤ)) ^ k.natAbs = x :=
            Multiplicative.toAdd.injective
              (by rw [toAdd_pow, toAdd_ofAdd, nsmul_one, Int.natAbs_of_nonneg hnonneg])
          exact hx_eq ▸ cayleyBall_mono isFiniteSymmGenSet_intSymmGenSet.one_mem hnat
            (Set.pow_mem_pow (mem_intSymmGenSet_iff.mpr (Or.inl rfl)))
        · have hx_eq : (Multiplicative.ofAdd (-1 : ℤ)) ^ k.natAbs = x :=
            Multiplicative.toAdd.injective (by
              rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Int.ofNat_natAbs_of_nonpos (by omega)]
              change -k * -1 = k; ring)
          exact hx_eq ▸ cayleyBall_mono isFiniteSymmGenSet_intSymmGenSet.one_mem hnat
            (Set.pow_mem_pow (mem_intSymmGenSet_iff.mpr (Or.inr (Or.inl rfl))))
    exact (hball _ _).mpr hmem
  · have hmem := isFiniteSymmGenSet_intSymmGenSet.mem_cayleyBall_cayleyWordLength (a⁻¹ * b)
    have hball_le : ∀ n : ℕ, ∀ x : Multiplicative ℤ,
        x ∈ cayleyBall intSymmGenSet n → |x.toAdd| ≤ (n : ℤ) := by
      intro n x hx
      induction n generalizing x with
      | zero => rw [cayleyBall_zero, Set.mem_singleton_iff] at hx; subst hx; simp
      | succ n ih =>
        rw [cayleyBall_succ] at hx; rcases hx with ⟨y, hy, s, hs, rfl⟩
        have hy_le := ih y hy
        have hs_bd : |s.toAdd| ≤ 1 := by
          rcases mem_intSymmGenSet_iff.mp hs with rfl | rfl | rfl <;> simp
        rw [toAdd_mul, Nat.cast_add, Nat.cast_one]
        exact (abs_add_le _ _).trans (add_le_add hy_le hs_bd)
    have hle := hball_le _ _ hmem
    rw [hdiff] at hle
    obtain ⟨hle1, hle2⟩ := abs_le.mp hle
    omega

private noncomputable def toAddReal (x : Hyperext (Multiplicative ℤ)) : ℝ* :=
  Filter.Germ.map (fun z : Multiplicative ℤ ↦ (z.toAdd : ℝ)) x

private lemma toAddReal_ofSeq (f : ℕ → Multiplicative ℤ) :
    toAddReal (Hyperext.ofSeq f) = Hyperreal.ofSeq (fun i ↦ ((f i).toAdd : ℝ)) := by
  unfold toAddReal
  rw [Hyperext.ofSeq_def]
  rfl

private lemma toAddReal_one : toAddReal (1 : Hyperext (Multiplicative ℤ)) = 0 := by
  have h1eq : (1 : Hyperext (Multiplicative ℤ)) = Hyperext.ofSeq (fun _ ↦ 1) := by
    rw [Hyperext.ofSeq_def]; rfl
  rw [h1eq, toAddReal_ofSeq]
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma hyperreal_intCast_hyperCayleyDist_int (a b : Hyperext (Multiplicative ℤ)) :
    (hyperCayleyDist intSymmGenSet a b).toHyperreal = |toAddReal b - toAddReal a| := by
  rcases Hyperext.ofSeq_surjective a with ⟨fa, rfl⟩
  rcases Hyperext.ofSeq_surjective b with ⟨fb, rfl⟩
  rw [hyperCayleyDist_ofSeq, Hypernat.toHyperreal_ofSeq, toAddReal_ofSeq, toAddReal_ofSeq]
  change Hyperreal.ofSeq (fun i ↦ (cayleyWordDist intSymmGenSet (fa i) (fb i) : ℝ)) =
    Hyperreal.ofSeq (fun i ↦ |((fb i).toAdd : ℝ) - ((fa i).toAdd : ℝ)|)
  refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i ↦ ?_)
  dsimp only
  rw [cayleyWordDist_intSymmGenSet]
  let d : ℤ := (fb i).toAdd - (fa i).toAdd
  have hd_eq : ((fb i).toAdd : ℝ) - ((fa i).toAdd : ℝ) = (d : ℝ) := (Int.cast_sub _ _).symm
  rw [hd_eq]
  change ((d.natAbs : ℕ) : ℝ) = |(d : ℝ)|
  rcases le_total 0 d with hd | hd
  · have h1 : ((d.natAbs : ℕ) : ℤ) = d := Int.natAbs_of_nonneg hd
    have hd_real : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [← Int.cast_natCast, h1, abs_of_nonneg hd_real]
  · have h1 : ((d.natAbs : ℕ) : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd
    have hd_real : (d : ℝ) ≤ 0 := by exact_mod_cast hd
    rw [← Int.cast_natCast, h1, Int.cast_neg, abs_of_nonpos hd_real]

/-- **Isometric Identification of the Asymptotic Cone of `ℤ`**: for every basepoint `g` and
infinite scale `N`, `AsymptoticCone intSymmGenSet isFiniteSymmGenSet_intSymmGenSet g N hN` is
isometrically equivalent to `ℝ`. -/
noncomputable def intIsometryEquiv (g : Hyperext (Multiplicative ℤ))
    (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    AsymptoticCone intSymmGenSet isFiniteSymmGenSet_intSymmGenSet g N hN ≃ᵢ ℝ := by
  have habs_div : ∀ u : ℝ*, |u| / N.toHyperreal = |u / N.toHyperreal| := fun u ↦ by
    rw [abs_div, abs_of_nonneg N.toHyperreal_nonneg]
  have hfin_toAddReal : ∀ {x : Hyperext (Multiplicative ℤ)},
      IsFiniteScaledDist intSymmGenSet 1 N x →
      0 ≤ ArchimedeanClass.mk (toAddReal x / N.toHyperreal) := by
    intro x hx
    have hfin := isFiniteScaledDist_iff.mp hx
    rw [hyperreal_intCast_hyperCayleyDist_int, toAddReal_one, zero_sub, abs_neg, habs_div,
      Hyperreal.isInfinite_iff_mk_neg, not_lt, ArchimedeanClass.mk_abs] at hfin
    exact hfin
  have hNpos : (0 : ℝ*) < N.toHyperreal := toHyperreal_pos_of_isInfinite hN
  let invPt : ℝ → {x : Hyperext (Multiplicative ℤ) //
      IsFiniteScaledDist intSymmGenSet 1 N x} := fun r ↦
    ⟨Filter.Germ.map (fun n : ℕ ↦ Multiplicative.ofAdd ⌊r * (n : ℝ)⌋) N, by
      rcases Hyperext.ofSeq_surjective N with ⟨fN, hfN⟩
      rw [isFiniteScaledDist_iff, hyperreal_intCast_hyperCayleyDist_int, toAddReal_one, zero_sub,
        abs_neg]
      have hbd :
          |toAddReal (Filter.Germ.map (fun n : ℕ ↦ Multiplicative.ofAdd ⌊r * (n : ℝ)⌋) N)| /
            N.toHyperreal ≤ ((|r| + 1 : ℝ) : ℝ*) := by
        have hnum_le :
            |toAddReal (Filter.Germ.map (fun n : ℕ ↦ Multiplicative.ofAdd ⌊r * (n : ℝ)⌋) N)| ≤
              ((|r| : ℝ) : ℝ*) * N.toHyperreal + 1 := by
          rw [← hfN, germMap_ofSeq, toAddReal_ofSeq, Hypernat.toHyperreal_ofSeq]
          change Hyperreal.ofSeq
              (fun i ↦ |((Multiplicative.ofAdd ⌊r * (fN i : ℝ)⌋).toAdd : ℝ)|) ≤
            Hyperreal.ofSeq fun i ↦ |r| * (fN i : ℝ) + 1
          rw [Hyperreal.ofSeq_le_ofSeq]
          refine Filter.Eventually.of_forall fun i ↦ ?_
          rw [toAdd_ofAdd]
          have h1 : (⌊r * (fN i : ℝ)⌋ : ℝ) ≤ r * (fN i : ℝ) := Int.floor_le _
          have h2 : r * (fN i : ℝ) - 1 < (⌊r * (fN i : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
          have h3 : |r * (fN i : ℝ)| = |r| * (fN i : ℝ) := by
            rw [abs_mul, abs_of_nonneg (a := (fN i : ℝ)) (Nat.cast_nonneg (fN i))]
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (r * (fN i : ℝ))],
            by linarith [le_abs_self (r * (fN i : ℝ))]⟩
        have h1_inv : N.toHyperreal⁻¹ ≤ (1 : ℝ*) := by
          have hlt :=
            (Hyperreal.isInfinitesimal_def _).mp hN.inv_toHyperreal_infinitesimal 1 one_pos
          rw [abs_of_pos (inv_pos.mpr hNpos)] at hlt
          exact hlt.le
        calc |toAddReal (Filter.Germ.map (fun n : ℕ ↦ Multiplicative.ofAdd ⌊r * (n : ℝ)⌋) N)| /
              N.toHyperreal
            ≤ (((|r| : ℝ) : ℝ*) * N.toHyperreal + 1) / N.toHyperreal :=
              div_le_div_of_nonneg_right hnum_le N.toHyperreal_nonneg
          _ = ((|r| : ℝ) : ℝ*) + N.toHyperreal⁻¹ := by
              rw [add_div, mul_div_cancel_right₀ _ hNpos.ne', one_div]
          _ ≤ ((|r| : ℝ) : ℝ*) + 1 := add_le_add_right h1_inv _
          _ = ((|r| + 1 : ℝ) : ℝ*) := by push_cast; rfl
      refine Hyperreal.not_isInfinite_of_le_coe (r := |r| + 1) ?_
      rwa [abs_of_nonneg (div_nonneg (abs_nonneg _) N.toHyperreal_nonneg)]⟩
  have hinvPt_std : ∀ r : ℝ,
      ArchimedeanClass.stdPart (toAddReal (invPt r).1 / N.toHyperreal) = r := by
    intro r
    rcases Hyperext.ofSeq_surjective N with ⟨fN, hfN⟩
    have hinf : Hyperreal.IsInfinitesimal (toAddReal (invPt r).1 / N.toHyperreal - (r : ℝ*)) := by
      have hnum : |toAddReal (invPt r).1 - (r : ℝ*) * N.toHyperreal| ≤ 1 := by
        dsimp only [invPt]
        rw [← hfN, germMap_ofSeq, toAddReal_ofSeq, Hypernat.toHyperreal_ofSeq]
        change Hyperreal.ofSeq
          (fun i ↦ |((Multiplicative.ofAdd ⌊r * (fN i : ℝ)⌋).toAdd : ℝ) - r * (fN i : ℝ)|) ≤
          Hyperreal.ofSeq (fun _ ↦ 1)
        rw [Hyperreal.ofSeq_le_ofSeq]
        refine Filter.Eventually.of_forall fun i ↦ ?_
        rw [toAdd_ofAdd, abs_le]
        exact ⟨by linarith [Int.sub_one_lt_floor (r * (fN i : ℝ))],
          by linarith [Int.floor_le (r * (fN i : ℝ))]⟩
      refine hN.inv_toHyperreal_infinitesimal.of_abs_le ?_
      have heq : toAddReal (invPt r).1 / N.toHyperreal - (r : ℝ*) =
          (toAddReal (invPt r).1 - (r : ℝ*) * N.toHyperreal) / N.toHyperreal := by
        field_simp [hNpos.ne']
      rw [heq, abs_div, abs_of_pos hNpos, abs_of_pos (inv_pos.mpr hNpos), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_pos.mpr hNpos).le hnum
    have hfin := hfin_toAddReal (invPt r).2
    have hfin_r : 0 ≤ ArchimedeanClass.mk (r : ℝ*) := Hyperreal.archimedeanClassMk_coe_nonneg r
    have hzero := Hyperreal.stdPart_eq_zero_of_isInfinitesimal hinf
    rw [ArchimedeanClass.stdPart_sub hfin hfin_r, Hyperreal.stdPart_coe, sub_eq_zero] at hzero
    exact hzero
  let e1 : AsymptoticCone intSymmGenSet isFiniteSymmGenSet_intSymmGenSet 1 N hN ≃ᵢ ℝ :=
    { toEquiv :=
        { toFun := Quotient.lift
            (fun x : {x : Hyperext (Multiplicative ℤ) //
                IsFiniteScaledDist intSymmGenSet 1 N x} ↦
              ArchimedeanClass.stdPart (toAddReal x.1 / N.toHyperreal))
            (fun x y hxy ↦ by
              have hrel := (asymptoticConeSubSetoid_equiv intSymmGenSet
                isFiniteSymmGenSet_intSymmGenSet 1 N hN _ _).mp hxy
              rw [asymptoticConeRel_iff, hyperreal_intCast_hyperCayleyDist_int] at hrel
              have hdiff : Hyperreal.IsInfinitesimal
                  (toAddReal y.1 / N.toHyperreal - toAddReal x.1 / N.toHyperreal) := by
                rw [← sub_div]
                rwa [habs_div, Hyperreal.isInfinitesimal_abs] at hrel
              have hzero := Hyperreal.stdPart_eq_zero_of_isInfinitesimal hdiff
              rw [ArchimedeanClass.stdPart_sub (hfin_toAddReal y.2) (hfin_toAddReal x.2),
                sub_eq_zero] at hzero
              exact hzero.symm)
            ∘ AsymptoticCone.toQuot
          invFun := fun r ↦ mk (invPt r)
          left_inv p := by
            induction p using ind with | _ x =>
            simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk]
            rw [mk_eq_mk_iff, asymptoticConeRel_iff, hyperreal_intCast_hyperCayleyDist_int,
              habs_div, Hyperreal.isInfinitesimal_abs]
            let r₀ : ℝ := ArchimedeanClass.stdPart (toAddReal x.1 / N.toHyperreal)
            have hdiff1 : Hyperreal.IsInfinitesimal
                (toAddReal x.1 / N.toHyperreal - (r₀ : ℝ*)) :=
              Hyperreal.isInfinitesimal_sub_stdPart
                (mk_nonneg_iff_not_isInfinite.mp (hfin_toAddReal x.2))
            have hdiff2 : Hyperreal.IsInfinitesimal
                (toAddReal (invPt r₀).1 / N.toHyperreal - (r₀ : ℝ*)) := by
              have hstd := hinvPt_std r₀
              have hsub := Hyperreal.isInfinitesimal_sub_stdPart
                (mk_nonneg_iff_not_isInfinite.mp (hfin_toAddReal (invPt r₀).2))
              rwa [hstd] at hsub
            simpa only [sub_div, sub_sub_sub_cancel_right] using hdiff1.sub hdiff2
          right_inv r := by
            simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk]
            exact hinvPt_std r }
      isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
        induction p using ind with | _ x =>
        induction q using ind with | _ y =>
        simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk]
        change |ArchimedeanClass.stdPart (toAddReal x.1 / N.toHyperreal) -
            ArchimedeanClass.stdPart (toAddReal y.1 / N.toHyperreal)| =
          dist (mk x) (mk y)
        rw [dist_mk, hyperreal_intCast_hyperCayleyDist_int]
        have hxy : ArchimedeanClass.stdPart (toAddReal x.1 / N.toHyperreal) -
              ArchimedeanClass.stdPart (toAddReal y.1 / N.toHyperreal) =
            -(ArchimedeanClass.stdPart ((toAddReal y.1 - toAddReal x.1) / N.toHyperreal)) := by
          rw [sub_div, ArchimedeanClass.stdPart_sub (hfin_toAddReal y.2) (hfin_toAddReal x.2),
            neg_sub]
        rw [hxy, abs_neg, habs_div]
        exact stdPart_abs_eq.symm }
  exact
    (translateIsometryEquiv intSymmGenSet isFiniteSymmGenSet_intSymmGenSet g N hN).symm.trans e1

/-- Evaluation of `intIsometryEquiv 1 N hN` on sequence quotient representatives
`[Hyperext.ofSeq f]`: it returns the standard part of `f / N`. -/
@[simp]
theorem intIsometryEquiv_one_mk (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (f : ℕ → Multiplicative ℤ)
    (hf : IsFiniteScaledDist intSymmGenSet 1 N (Hyperext.ofSeq f)) :
    intIsometryEquiv 1 N hN
        (mk (hS := isFiniteSymmGenSet_intSymmGenSet) (hN := hN) ⟨Hyperext.ofSeq f, hf⟩) =
      ArchimedeanClass.stdPart
        (Hyperreal.ofSeq (fun n ↦ ((f n).toAdd : ℝ)) / N.toHyperreal) := by
  have hsymm :
      (translateIsometryEquiv intSymmGenSet isFiniteSymmGenSet_intSymmGenSet 1 N hN).symm
        (mk ⟨Hyperext.ofSeq f, hf⟩) = mk ⟨Hyperext.ofSeq f, hf⟩ := by
    apply (translateIsometryEquiv intSymmGenSet isFiniteSymmGenSet_intSymmGenSet 1 N hN).injective
    rw [IsometryEquiv.apply_symm_apply, translateIsometryEquiv_mk, mk_eq_mk_iff,
      asymptoticConeRel_iff]
    change Hyperreal.IsInfinitesimal
      ((hyperCayleyDist intSymmGenSet (Hyperext.ofSeq f) (1 * Hyperext.ofSeq f)).toHyperreal /
        N.toHyperreal)
    rw [one_mul, hyperCayleyDist_self, Hypernat.toHyperreal_zero, zero_div]
    exact Hyperreal.isInfinitesimal_zero
  unfold intIsometryEquiv
  dsimp only [IsometryEquiv.trans_apply]
  rw [hsymm]
  change (Quotient.lift _ _ ∘ AsymptoticCone.toQuot) (mk ⟨Hyperext.ofSeq f, hf⟩) = _
  simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk]
  rw [toAddReal_ofSeq]

/-- `intIsometryEquiv g N hN` sends `basepoint` to `0 : ℝ`. -/
@[simp]
theorem intIsometryEquiv_basepoint (g : Hyperext (Multiplicative ℤ))
    (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    intIsometryEquiv g N hN
        (basepoint intSymmGenSet isFiniteSymmGenSet_intSymmGenSet g N hN) = 0 := by
  have hsymm :
      (translateIsometryEquiv intSymmGenSet isFiniteSymmGenSet_intSymmGenSet g N hN).symm
        (basepoint intSymmGenSet isFiniteSymmGenSet_intSymmGenSet g N hN) =
        basepoint intSymmGenSet isFiniteSymmGenSet_intSymmGenSet 1 N hN := by
    apply (translateIsometryEquiv intSymmGenSet isFiniteSymmGenSet_intSymmGenSet g N hN).injective
    simp
  unfold intIsometryEquiv
  dsimp only [IsometryEquiv.trans_apply]
  rw [hsymm, basepoint_def]
  change (Quotient.lift _ _ ∘ AsymptoticCone.toQuot) (mk ⟨1, _⟩) = 0
  simp only [Function.comp_apply, toQuot_mk, Quotient.lift_mk]
  rw [toAddReal_one, zero_div]
  simp

end IntCone

end AsymptoticCone

end Group
