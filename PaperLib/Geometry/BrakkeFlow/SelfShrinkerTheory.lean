module

public import PaperLib.Geometry.BrakkeFlow.SphereEntropy
public import PaperLib.Geometry.GeometricFlow.AllardRegularity
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import PaperLib.Geometry.Riemannian.SelfShrinker

import PaperLib.MeasureTheory.Geometric.VarifoldExcess
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Self-Shrinker Hypersurfaces, Finite Ends, and `F`-Stationarity

Canonical, paper-independent definitions and verified API under standard Lean axioms for smooth
properly embedded self-shrinkers in `ℝ^{n+1}`, finite-end topology, `F`-stationary varifolds,
and flat vs. shifted hyperplane witnesses:

1. **Finite ends**: `HasFiniteEnds`, closed-ball characterization, bounded-set and subspace
   finiteness, and countable parallel lines counterexample.
2. **Properly embedded hypersurfaces and smooth self-shrinkers**: `IsProperlyEmbeddedHypersurface`,
   `IsSmoothSelfShrinkerHypersurface`, `IsFStationaryVarifoldOn`,
   `HasGeneralizedMeanCurvatureOn.isFStationaryVarifoldOn`, flat-plane self-shrinker witnesses,
   and shifted affine hyperplane non-stationarity witnesses.

## Main declarations

- `MeasureTheory.HasFiniteEnds`
- `MeasureTheory.IsProperlyEmbeddedHypersurface`
- `MeasureTheory.IsSmoothSelfShrinkerHypersurface`
- `MeasureTheory.IsFStationaryVarifoldOn`
- `MeasureTheory.HasGeneralizedMeanCurvatureOn.isFStationaryVarifoldOn`
- `MeasureTheory.not_isFStationaryVarifoldOn_shiftedPlane`
- `MeasureTheory.not_isSmoothSelfShrinkerHypersurface_shiftedPlane`
-/

public section

open PaperLib.MeasureTheory
open Bundle Filter Manifold Metric Module Set Topology
open scoped ENNReal InnerProductSpace Manifold NNReal

namespace MeasureTheory

/-! ### 1. Finite Ends, Properly Embedded Hypersurfaces, and Self-Shrinkers -/

section FiniteEnds

/-- A subset `S` of a topological space `X` has finite ends if there is a uniform `N : ℕ` bounding
the cardinality of any finite collection of pairwise distinct unbounded connected components of
`S \ K` for every compact set `K ⊆ X`. -/
def HasFiniteEnds {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ N : ℕ, ∀ K : Set X, IsCompact K → ∀ F : Finset (Set X),
    (∀ C ∈ F, IsConnected C ∧ C ⊆ S \ K ∧ ¬ IsCompact (closure C) ∧
      ∀ D : Set X, IsConnected D → D ⊆ S \ K → C ⊆ D → D = C) →
    F.card ≤ N

theorem hasFiniteEnds_def {X : Type*} [TopologicalSpace X] (S : Set X) :
    HasFiniteEnds S = (∃ N : ℕ, ∀ K : Set X, IsCompact K → ∀ F : Finset (Set X),
      (∀ C ∈ F, IsConnected C ∧ C ⊆ S \ K ∧ ¬ IsCompact (closure C) ∧
        ∀ D : Set X, IsConnected D → D ⊆ S \ K → C ⊆ D → D = C) →
      F.card ≤ N) := by rw [HasFiniteEnds]

@[simp] theorem hasFiniteEnds_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    HasFiniteEnds S ↔ ∃ N : ℕ, ∀ K : Set X, IsCompact K → ∀ F : Finset (Set X),
      (∀ C ∈ F, IsConnected C ∧ C ⊆ S \ K ∧ ¬ IsCompact (closure C) ∧
        ∀ D : Set X, IsConnected D → D ⊆ S \ K → C ⊆ D → D = C) →
      F.card ≤ N := by rw [HasFiniteEnds]

theorem HasFiniteEnds.card_le_of_closedBall {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS : HasFiniteEnds S) :
    ∃ N : ℕ, ∀ R : ℝ, ∀ F : Finset (Set E),
      (∀ C ∈ F, IsConnected C ∧ C ⊆ S \ Metric.closedBall 0 R ∧ ¬ Bornology.IsBounded C ∧
        ∀ D : Set E, IsConnected D → D ⊆ S \ Metric.closedBall 0 R → C ⊆ D → D = C) →
      F.card ≤ N := by
  obtain ⟨N, hN⟩ := hasFiniteEnds_iff.mp hS
  refine ⟨N, fun R F hF ↦ hN (Metric.closedBall 0 R) (isCompact_closedBall 0 R) F fun C hCF ↦ ?_⟩
  rcases hF C hCF with ⟨hconn, hsub, hunbd, hmax⟩
  exact ⟨hconn, hsub, fun hcomp ↦ hunbd (hcomp.isBounded.subset subset_closure), hmax⟩

theorem hasFiniteEnds_of_isBounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS : Bornology.IsBounded S) : HasFiniteEnds S := by
  refine hasFiniteEnds_iff.mpr ⟨0, fun K _ F hF ↦ ?_⟩
  by_contra hpos
  obtain ⟨C, hCF⟩ := Finset.card_pos.mp (Nat.lt_of_not_ge hpos)
  rcases hF C hCF with ⟨_, hCS, hnc, _⟩
  exact hnc (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, (hS.subset (hCS.trans Set.sdiff_subset)).closure⟩)

theorem hasFiniteEnds_empty {X : Type*} [TopologicalSpace X] :
    HasFiniteEnds (∅ : Set X) := by
  refine hasFiniteEnds_iff.mpr ⟨0, fun K _ F hF ↦ ?_⟩
  by_contra hpos
  obtain ⟨C, hCF⟩ := Finset.card_pos.mp (Nat.lt_of_not_ge hpos)
  rcases hF C hCF with ⟨hconn, hsub, _, _⟩
  obtain ⟨x, hx⟩ := hconn.nonempty
  exact (hsub hx).1

private lemma isConnected_norm_gt_of_two_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (hdim : 2 ≤ Module.finrank ℝ W)
    {R : ℝ} (hR : 0 ≤ R) : IsConnected {w : W | R < ‖w‖} := by
  classical
  let b := stdOrthonormalBasis ℝ W
  let base : W := (R + 1) • b ⟨0, by omega⟩
  have hbase_mem : base ∈ {w : W | R < ‖w‖} := by
    change R < ‖(R + 1) • b ⟨0, by omega⟩‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity), b.orthonormal.1 ⟨0, by omega⟩, mul_one]
    linarith
  have hrad : ∀ w : W, R < ‖w‖ → JoinedIn {u : W | R < ‖u‖} w (((R + 1) / ‖w‖) • w) := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hR hw
    refine ⟨⟨⟨fun t : unitInterval ↦ ((1 - (t : ℝ)) + (t : ℝ) * ((R + 1) / ‖w‖)) • w,
      by fun_prop⟩, by simp, by simp⟩, fun t ↦ ?_⟩
    change R < ‖((1 - (t : ℝ)) + (t : ℝ) * ((R + 1) / ‖w‖)) • w‖
    have hcoeff : 0 < (1 - (t : ℝ)) + (t : ℝ) * ((R + 1) / ‖w‖) := by
      have ht0 := t.2.1
      have ht1 := t.2.2
      by_cases ht : (t : ℝ) = 0
      · rw [ht]; norm_num
      · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
        have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
        positivity
    rw [norm_smul, Real.norm_of_nonneg hcoeff.le]
    have h1 : ((1 - (t : ℝ)) + (t : ℝ) * ((R + 1) / ‖w‖)) * ‖w‖ =
        (1 - (t : ℝ)) * ‖w‖ + (t : ℝ) * (R + 1) := by field_simp
    rw [h1]
    by_cases ht0 : (t : ℝ) = 0
    · rw [ht0]; linarith
    · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0); nlinarith [t.2.2]
  have hrank : (1 : Cardinal) < Module.rank ℝ W := by
    rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < Module.finrank ℝ W)
  have hsphere : IsPathConnected (Metric.sphere (0 : W) (R + 1)) :=
    isPathConnected_sphere hrank 0 (by positivity)
  refine IsPathConnected.isConnected ⟨base, hbase_mem, fun {w} hw ↦ ?_⟩
  have hmem1 : base ∈ Metric.sphere (0 : W) (R + 1) := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      b.orthonormal.1 ⟨0, by omega⟩, mul_one]
  have hmem2 : ((R + 1) / ‖w‖) • w ∈ Metric.sphere (0 : W) (R + 1) := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (lt_of_le_of_lt hR hw).ne']
  exact ((hsphere.joinedIn base hmem1 _ hmem2).mono fun u hu ↦ by
    rw [mem_sphere_zero_iff_norm] at hu; change R < ‖u‖; linarith).trans (hrad w hw).symm

/-- Every finite-dimensional linear subspace `W` of a finite-dimensional real inner product space
`E` has finite ends (at most `2` unbounded ends). -/
theorem hasFiniteEnds_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) : HasFiniteEnds (W : Set E) := by
  classical
  refine hasFiniteEnds_iff.mpr ⟨2, fun K hK F hF ↦ ?_⟩
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hK_sub : K ⊆ Metric.closedBall 0 R :=
    hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hcomp_disj : ∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ≠ C₂ → Disjoint C₁ C₂ := fun C₁ hC₁ C₂ hC₂ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases hF C₁ hC₁ with ⟨hc₁, hs₁, _, hm₁⟩; rcases hF C₂ hC₂ with ⟨hc₂, hs₂, _, hm₂⟩
      have hcu : IsConnected (C₁ ∪ C₂) := hc₁.union ⟨x, hx₁, hx₂⟩ hc₂
      exact hne ((hm₁ _ hcu (union_subset hs₁ hs₂) subset_union_left).symm.trans
        (hm₂ _ hcu (union_subset hs₁ hs₂) subset_union_right))
  have hcomp_exit : ∀ C ∈ F, ∃ w ∈ C, R < ‖w‖ := fun C hCF ↦ by
    rcases hF C hCF with ⟨_, _, hnc, _⟩
    by_contra! hbd
    exact hnc (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, ((isBounded_iff_subset_closedBall 0).mpr
        ⟨R, fun x hx ↦ mem_closedBall_zero_iff.mpr (hbd x hx)⟩).closure⟩)
  have hdim_cases : Module.finrank ℝ W = 0 ∨ Module.finrank ℝ W = 1 ∨
      2 ≤ Module.finrank ℝ W := by omega
  rcases hdim_cases with hd0 | hd1 | hd2
  · have hW0 : (W : Set E) = {0} := by ext x; simp [Submodule.finrank_eq_zero.mp hd0]
    by_contra hpos
    obtain ⟨C, hCF⟩ := Finset.card_pos.mp (Nat.lt_of_not_ge (by omega : ¬ F.card ≤ 0))
    obtain ⟨w, hwC, hwR⟩ := hcomp_exit C hCF
    have hw0 : w = 0 := by simpa [hW0] using ((hF C hCF).2.1 hwC).1
    rw [hw0, norm_zero] at hwR; linarith
  · let b := stdOrthonormalBasis ℝ W
    let v : E := (b ⟨0, by omega⟩ : E)
    have hvW : v ∈ W := (b ⟨0, by omega⟩).2
    have hv_norm : ‖v‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
    have hW_span : ∀ w ∈ W, ∃ c : ℝ, w = c • v := fun w hw ↦
      ⟨(b.repr ⟨w, hw⟩).ofLp ⟨0, by omega⟩, by
        have hrep := b.sum_repr ⟨w, hw⟩
        rw [Finset.sum_eq_single ⟨0, by omega⟩] at hrep
        · exact congrArg Subtype.val hrep.symm
        · intro j _ hj; exfalso; exact hj (Fin.ext (by omega))
        · intro hj; exact (hj (Finset.mem_univ _)).elim⟩
    let rayPos : Set E := (fun t : ℝ ↦ t • v) '' Ioi R
    let rayNeg : Set E := Neg.neg '' ((fun t : ℝ ↦ t • v) '' Ioi R)
    have hrayPos_conn : IsConnected rayPos := isConnected_Ioi.image _ (by fun_prop)
    have hrayNeg_conn : IsConnected rayNeg := hrayPos_conn.image _ continuous_neg.continuousOn
    have hrayPos_sub : rayPos ⊆ (W : Set E) \ K := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨W.smul_mem t hvW, fun htK ↦ ?_⟩
      have hnt := mem_closedBall_zero_iff.mp (hK_sub htK)
      rw [norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (hR.trans ht.le)] at hnt
      linarith [ht.out]
    have hrayNeg_sub : rayNeg ⊆ (W : Set E) \ K := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨W.neg_mem (W.smul_mem t hvW), fun htK ↦ ?_⟩
      have hnt := mem_closedBall_zero_iff.mp (hK_sub htK)
      rw [norm_neg, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (hR.trans ht.le)] at hnt
      linarith [ht.out]
    have hC_sub_ray : ∀ C ∈ F, rayPos ⊆ C ∨ rayNeg ⊆ C := fun C hCF ↦ by
      obtain ⟨w, hwC, hwR⟩ := hcomp_exit C hCF
      obtain ⟨c, rfl⟩ := hW_span w ((hF C hCF).2.1 hwC).1
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs] at hwR
      rcases hF C hCF with ⟨hconn, hsub, _, hmax⟩
      rcases le_or_gt 0 c with hc | hc
      · left; rw [abs_of_nonneg hc] at hwR
        rw [← hmax _ (hconn.union (t := rayPos) ⟨c • v, hwC, c, hwR, rfl⟩ hrayPos_conn)
          (union_subset hsub hrayPos_sub) subset_union_left]
        exact subset_union_right
      · right; rw [abs_of_neg hc] at hwR
        have hmem : c • v ∈ rayNeg := ⟨(-c) • v, ⟨-c, hwR, rfl⟩, by rw [neg_smul, neg_neg]⟩
        rw [← hmax _ (hconn.union (t := rayNeg) ⟨c • v, hwC, hmem⟩ hrayNeg_conn)
          (union_subset hsub hrayNeg_sub) subset_union_left]
        exact subset_union_right
    have hp_pos : (R + 1) • v ∈ rayPos := ⟨R + 1, lt_add_one R, rfl⟩
    have hp_neg : -((R + 1) • v) ∈ rayNeg := ⟨(R + 1) • v, hp_pos, rfl⟩
    let tag : Set E → Bool := fun C ↦ decide ((R + 1) • v ∈ C)
    have hinj : Set.InjOn tag F := fun C₁ hC₁ C₂ hC₂ htag ↦ by
      by_contra hne
      have hdisj := hcomp_disj C₁ hC₁ C₂ hC₂ hne
      rcases hC_sub_ray C₁ hC₁ with h1 | h1 <;> rcases hC_sub_ray C₂ hC₂ with h2 | h2
      · exact (Set.disjoint_left.mp hdisj) (h1 hp_pos) (h2 hp_pos)
      · have hb1 : tag C₁ = true := decide_eq_true (h1 hp_pos)
        have hb2 : tag C₂ = false := decide_eq_false fun hm ↦
          (Set.disjoint_left.mp hdisj) (h1 hp_pos) hm
        rw [hb1, hb2] at htag; cases htag
      · have hb1 : tag C₁ = false := decide_eq_false fun hm ↦
          (Set.disjoint_left.mp hdisj) hm (h2 hp_pos)
        have hb2 : tag C₂ = true := decide_eq_true (h2 hp_pos)
        rw [hb1, hb2] at htag; cases htag
      · exact (Set.disjoint_left.mp hdisj) (h1 hp_neg) (h2 hp_neg)
    simpa using Finset.card_le_card_of_injOn tag (fun _ _ ↦ Finset.mem_univ _) hinj
  · have hU_conn : IsConnected (Subtype.val '' {u : W | R < ‖u‖}) :=
      (isConnected_norm_gt_of_two_le hd2 hR).image _ continuous_subtype_val.continuousOn
    have hU_sub : Subtype.val '' {u : W | R < ‖u‖} ⊆ (W : Set E) \ K := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨u.2, fun huK ↦ ?_⟩
      have hnt := mem_closedBall_zero_iff.mp (hK_sub huK)
      change R < ‖u‖ at hu; have hu_norm : ‖(u : E)‖ = ‖u‖ := rfl; linarith
    have hU_in_C : ∀ C ∈ F, Subtype.val '' {u : W | R < ‖u‖} ⊆ C := fun C hCF ↦ by
      obtain ⟨w, hwC, hwR⟩ := hcomp_exit C hCF
      rcases hF C hCF with ⟨hconn, hsub, _, hmax⟩
      rw [← hmax _ (hconn.union (t := Subtype.val '' {u : W | R < ‖u‖})
          ⟨w, hwC, ⟨⟨w, (hsub hwC).1⟩, hwR, rfl⟩⟩ hU_conn)
        (union_subset hsub hU_sub) subset_union_left]
      exact subset_union_right
    obtain ⟨u₀, hu₀⟩ := hU_conn.nonempty
    refine le_trans (Finset.card_le_one.mpr fun C₁ hC₁ C₂ hC₂ ↦ ?_) (by norm_num)
    by_contra hne
    exact (Set.disjoint_left.mp (hcomp_disj C₁ hC₁ C₂ hC₂ hne))
      (hU_in_C C₁ hC₁ hu₀) (hU_in_C C₂ hC₂ hu₀)

theorem not_hasFiniteEnds_natLines :
    ¬ HasFiniteEnds {x : EuclideanSpace ℝ (Fin 2) | ∃ k : ℕ, x 0 = (k : ℝ)} := by
  intro hfin
  obtain ⟨N, hN⟩ := hasFiniteEnds_iff.mp hfin
  let L : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ {x | x 0 = (k : ℝ)}
  let F : Finset (Set (EuclideanSpace ℝ (Fin 2))) := (Finset.range (N + 1)).image L
  have hL_inj : Function.Injective L := fun k₁ k₂ heq ↦ by
    have hmem : EuclideanSpace.single (0 : Fin 2) (k₁ : ℝ) ∈ L k₂ := by rw [← heq]; simp [L]
    simpa [L] using hmem
  have hgap : ∀ a : ℕ, ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 = (a : ℝ) + 1 / 2 → x ∉ {z : EuclideanSpace ℝ (Fin 2) | ∃ j : ℕ, z 0 = (j : ℝ)} := by
    rintro a x hx ⟨j, hj⟩
    have haj : (a : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp (by linarith : (a : ℝ) < j))
    linarith
  have hF_le : F.card ≤ N := by
    refine hN ∅ isCompact_empty F fun C hCF ↦ ?_
    rcases Finset.mem_image.mp hCF with ⟨k, _, rfl⟩
    refine ⟨?_, fun x hx ↦ ⟨⟨k, hx⟩, notMem_empty x⟩, ?_, ?_⟩
    · let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun t ↦ EuclideanSpace.single (0 : Fin 2) (k : ℝ) + t • EuclideanSpace.single (1 : Fin 2) 1
      have himg : range γ = L k := by
        ext x; constructor
        · rintro ⟨t, rfl⟩; simp [L, γ]
        · intro hx; refine ⟨x 1, ?_⟩; ext i; fin_cases i
          · simpa [L, γ] using hx.symm
          · simp [γ]
      rw [← himg]
      exact isConnected_range (continuous_const.add (continuous_id.smul continuous_const))
    · intro hcomp
      obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
      let m : ℕ := Nat.ceil (max R 0) + 1
      let x : EuclideanSpace ℝ (Fin 2) :=
        EuclideanSpace.single (0 : Fin 2) (k : ℝ) + EuclideanSpace.single (1 : Fin 2) (m : ℝ)
      have hx_norm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_closure (by simp [L, x])))
      have hx1 : |x 1| ≤ ‖x‖ := PiLp.norm_apply_le x 1
      have hx1_eq : x 1 = (m : ℝ) := by simp [x]
      rw [hx1_eq, abs_of_nonneg (Nat.cast_nonneg m)] at hx1
      have hm_gt : max R 0 < (m : ℝ) := by
        have := Nat.le_ceil (max R 0)
        have hm_eq : (m : ℝ) = (Nat.ceil (max R 0) : ℝ) + 1 := by push_cast [m]; rfl
        linarith
      linarith [le_max_left R 0]
    · intro D hDconn hDsub hkD
      refine Subset.antisymm (fun x hxD ↦ ?_) hkD
      obtain ⟨m, hm⟩ := (hDsub hxD).1
      have himg_conn : IsConnected ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) '' D) :=
        hDconn.image _ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousOn
      have h0_mem : (k : ℝ) ∈ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) '' D :=
        ⟨EuclideanSpace.single (0 : Fin 2) (k : ℝ), hkD (by simp [L]), by simp⟩
      have hm_mem : (m : ℝ) ∈ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) '' D := ⟨x, hxD, hm⟩
      by_contra hxk
      rcases lt_or_gt_of_ne (fun heq ↦ hxk (hm.trans heq)) with hlt | hgt
      · have hmid : (m : ℝ) + 1 / 2 ∈ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) '' D :=
          himg_conn.Icc_subset hm_mem h0_mem ⟨by linarith, by
            have : (m : ℝ) + 1 ≤ (k : ℝ) := by
              exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hlt)
            linarith⟩
        obtain ⟨z, hzD, hz0⟩ := hmid
        exact hgap m z hz0 (hDsub hzD).1
      · have hmid : (k : ℝ) + 1 / 2 ∈ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) '' D :=
          himg_conn.Icc_subset h0_mem hm_mem ⟨by linarith, by
            have : (k : ℝ) + 1 ≤ (m : ℝ) := by
              exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hgt)
            linarith⟩
        obtain ⟨z, hzD, hz0⟩ := hmid
        exact hgap k z hz0 (hDsub hzD).1
  rw [Finset.card_image_of_injective _ hL_inj, Finset.card_range] at hF_le
  omega

end FiniteEnds

section SelfShrinkerHypersurface

private lemma isSmoothEmbeddedSubmanifoldIn_submodule {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hW : Module.finrank ℝ W = n) :
    IsSmoothEmbeddedSubmanifoldIn n Set.univ (W : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  set E := EuclideanSpace ℝ (Fin (n + 1))
  have hW_orth : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin, hW] at hsum; omega
  let bW_onb := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let bP_onb := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hW_orth)
  let bW : Fin n → E := fun i ↦ (bW_onb i : E)
  let ν : E := (bP_onb ⟨0, zero_lt_one⟩ : E)
  have hbW_mem : ∀ i, bW i ∈ W := fun i ↦ (bW_onb i).2
  have hν_mem : ν ∈ Wᗮ := (bP_onb ⟨0, zero_lt_one⟩).2
  have hbW_norm : ∀ i, ‖bW i‖ = 1 := fun i ↦ bW_onb.orthonormal.1 i
  have hbW_orth : ∀ {i j}, i ≠ j → ⟪bW i, bW j⟫_ℝ = 0 := fun hij ↦ bW_onb.orthonormal.2 hij
  have hν_norm : ‖ν‖ = 1 := bP_onb.orthonormal.1 ⟨0, zero_lt_one⟩
  have hbW_ν : ∀ i, ⟪bW i, ν⟫_ℝ = 0 := fun i ↦
    Submodule.inner_right_of_mem_orthogonal (hbW_mem i) hν_mem
  let e_n : Fin n → E := fun i ↦ EuclideanSpace.single ⟨i.val, by omega⟩ (1 : ℝ)
  let e_last : E := EuclideanSpace.single ⟨n, Nat.lt_succ_self n⟩ (1 : ℝ)
  have he_n_apply : ∀ (i : Fin n) (j : Fin (n + 1)),
      e_n i j = if (⟨i.val, by omega⟩ : Fin (n + 1)) = j then 1 else 0 := fun i j ↦ by
    simp [e_n, PiLp.single_apply, eq_comm]
  have he_last_apply : ∀ j : Fin (n + 1),
      e_last j = if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j then 1 else 0 := fun j ↦ by
    simp [e_last, PiLp.single_apply, eq_comm]
  let ψLin : E →ₗ[ℝ] E :=
    { toFun := fun y ↦ (∑ i : Fin n, ⟪bW i, y⟫_ℝ • e_n i) + ⟪ν, y⟫_ℝ • e_last
      map_add' := fun y₁ y₂ ↦ by
        simp only [inner_add_right, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c y ↦ by
        simp only [RingHom.id_apply, inner_smul_right, mul_smul, ← Finset.smul_sum, smul_add] }
  have hadd : ∀ (u v : E) (k : Fin (n + 1)), (u + v).ofLp k = u.ofLp k + v.ofLp k :=
    fun u v k ↦ by rw [PiLp.add_apply]
  have hsmul : ∀ (a : ℝ) (u : E) (k : Fin (n + 1)), (a • u).ofLp k = a * u.ofLp k :=
    fun a u k ↦ by rw [PiLp.smul_apply, smul_eq_mul]
  let ψ'Lin : E →ₗ[ℝ] E :=
    { toFun := fun z ↦
        (∑ i : Fin n, z ⟨i.val, by omega⟩ • bW i) + z ⟨n, Nat.lt_succ_self n⟩ • ν
      map_add' := fun z₁ z₂ ↦ by
        dsimp only
        simp_rw [hadd, add_smul, Finset.sum_add_distrib]
        abel_nf
      map_smul' := fun c z ↦ by
        dsimp only
        simp_rw [hsmul, mul_smul]
        rw [RingHom.id_apply, smul_add, Finset.smul_sum] }
  let ψ := ψLin.toContinuousLinearMap
  let ψ' := ψ'Lin.toContinuousLinearMap
  have hψ_lt : ∀ (y : E) (j : Fin n),
      (ψ y) ⟨j.val, by omega⟩ = ⟪bW j, y⟫_ℝ := fun y j ↦ by
    change ((∑ i : Fin n, ⟪bW i, y⟫_ℝ • e_n i) + ⟪ν, y⟫_ℝ • e_last) ⟨j.val, by omega⟩ = _
    rw [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hsum : ∑ i : Fin n, (⟪bW i, y⟫_ℝ • e_n i) ⟨j.val, by omega⟩ = ⟪bW j, y⟫_ℝ := by
      rw [Finset.sum_eq_single j]
      · simp_rw [hsmul, he_n_apply]; simp
      · intro i _ hij
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ ⟨j.val, by omega⟩ :=
          fun h ↦ hij (Fin.ext (by simpa [Fin.ext_iff] using h))
        simp_rw [hsmul, he_n_apply]; simp [hne]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨j.val, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; have := j.isLt; omega)
    rw [hsum]
    simp_rw [hsmul, he_last_apply]
    simp [hne_last]
  have hψ_last : ∀ y : E, (ψ y) ⟨n, Nat.lt_succ_self n⟩ = ⟪ν, y⟫_ℝ := fun y ↦ by
    change ((∑ i : Fin n, ⟪bW i, y⟫_ℝ • e_n i) + ⟪ν, y⟫_ℝ • e_last) ⟨n, Nat.lt_succ_self n⟩ = _
    rw [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hsum : ∑ i : Fin n, (⟪bW i, y⟫_ℝ • e_n i) ⟨n, Nat.lt_succ_self n⟩ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ne_of_val_ne (by dsimp; have := i.isLt; omega)
        simp_rw [hsmul, he_n_apply]; simp [hne]
    rw [hsum]
    simp_rw [hsmul, he_last_apply]
    simp
  have hproj_W : ∀ y : E, W.starProjection y = ∑ i : Fin n, ⟪bW i, y⟫_ℝ • bW i := fun y ↦ by
    have hrep := congrArg Subtype.val (bW_onb.sum_repr ⟨W.starProjection y,
      W.starProjection_apply_mem y⟩)
    rw [Submodule.coe_sum] at hrep
    change (∑ i : Fin n, (bW_onb.repr ⟨W.starProjection y,
      W.starProjection_apply_mem y⟩).ofLp i • bW i) = W.starProjection y at hrep
    rw [← hrep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [OrthonormalBasis.repr_apply_apply]
    have horth := Submodule.inner_right_of_mem_orthogonal (hbW_mem i)
      (W.sub_starProjection_mem_orthogonal y)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  have hproj_P : ∀ y : E, Wᗮ.starProjection y = ⟪ν, y⟫_ℝ • ν := fun y ↦ by
    have hrep := congrArg Subtype.val (bP_onb.sum_repr ⟨Wᗮ.starProjection y,
      Wᗮ.starProjection_apply_mem y⟩)
    rw [Fin.sum_univ_one] at hrep
    change (bP_onb.repr ⟨Wᗮ.starProjection y,
      Wᗮ.starProjection_apply_mem y⟩).ofLp ⟨0, zero_lt_one⟩ • ν =
      Wᗮ.starProjection y at hrep
    rw [← hrep]
    congr 1
    rw [OrthonormalBasis.repr_apply_apply]
    have horth := Submodule.inner_right_of_mem_orthogonal hν_mem
      (Wᗮ.sub_starProjection_mem_orthogonal y)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  have hψ'ψ : ∀ y, ψ' (ψ y) = y := fun y ↦ by
    change (∑ i : Fin n, (ψ y) ⟨i.val, by omega⟩ • bW i) +
      (ψ y) ⟨n, Nat.lt_succ_self n⟩ • ν = y
    simp_rw [hψ_lt, hψ_last, ← hproj_W y, ← hproj_P y]
    exact W.starProjection_add_starProjection_orthogonal y
  have hψψ' : ∀ z, ψ (ψ' z) = z := fun z ↦ by
    ext i
    by_cases h : i.val < n
    · have hi : i = ⟨i.val, Nat.lt_succ_of_lt h⟩ := rfl
      rw [hi, hψ_lt (ψ' z) ⟨i.val, h⟩]
      change ⟪bW ⟨i.val, h⟩, (∑ k : Fin n, z ⟨k.val, by omega⟩ • bW k) +
        z ⟨n, Nat.lt_succ_self n⟩ • ν⟫_ℝ = z ⟨i.val, Nat.lt_succ_of_lt h⟩
      rw [inner_add_right, inner_sum]
      have hsum : ∑ k : Fin n, ⟪bW ⟨i.val, h⟩, z ⟨k.val, by omega⟩ • bW k⟫_ℝ =
          z ⟨i.val, Nat.lt_succ_of_lt h⟩ := by
        rw [Finset.sum_eq_single ⟨i.val, h⟩]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, hbW_norm, one_pow, mul_one]
        · intro k _ hki; rw [inner_smul_right, hbW_orth (Ne.symm hki), mul_zero]
        · intro hi'; exact (hi' (Finset.mem_univ _)).elim
      rw [hsum, inner_smul_right, hbW_ν, mul_zero, add_zero]
    · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [hi, hψ_last]
      change ⟪ν, (∑ k : Fin n, z ⟨k.val, by omega⟩ • bW k) +
        z ⟨n, Nat.lt_succ_self n⟩ • ν⟫_ℝ = z ⟨n, Nat.lt_succ_self n⟩
      rw [inner_add_right, inner_sum]
      have hsum : ∑ k : Fin n, ⟪ν, z ⟨k.val, by omega⟩ • bW k⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [inner_smul_right, real_inner_comm, hbW_ν, mul_zero]
      rw [hsum, zero_add, inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
  refine isSmoothEmbeddedSubmanifoldIn_iff.mpr ⟨Nat.le_succ n, isOpen_univ, fun x _ ↦ ?_⟩
  refine ⟨univ, univ, ψ, ψ', isOpen_univ, isOpen_univ, mem_univ x, Subset.rfl,
    ψ.contDiff.contDiffOn, ψ'.contDiff.contDiffOn, mapsTo_id _, mapsTo_id _,
    fun y _ ↦ hψ'ψ y, fun z _ ↦ hψψ' z, fun y _ ↦ ⟨fun hy i hi ↦ ?_, fun hi ↦ ?_⟩⟩
  · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
    rw [hi_eq, hψ_last, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal hy hν_mem
  · have hn := hi ⟨n, Nat.lt_succ_self n⟩ le_rfl
    rw [hψ_last] at hn
    have hP0 : Wᗮ.starProjection y = 0 := by rw [hproj_P y, hn, zero_smul]
    have hsum := W.starProjection_add_starProjection_orthogonal y
    rw [hP0, add_zero] at hsum
    exact hsum ▸ W.starProjection_apply_mem y

/-- A subset `S ⊆ ℝ^{n+1}` is a smooth properly embedded hypersurface if it is closed, nonempty,
and a smooth embedded `n`-dimensional submanifold of `ℝ^{n+1}`. -/
def IsProperlyEmbeddedHypersurface (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsClosed S ∧ S.Nonempty ∧ IsSmoothEmbeddedSubmanifoldIn n Set.univ S

theorem isProperlyEmbeddedHypersurface_def (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsProperlyEmbeddedHypersurface n S =
      (IsClosed S ∧ S.Nonempty ∧ IsSmoothEmbeddedSubmanifoldIn n Set.univ S) := by
  rw [IsProperlyEmbeddedHypersurface]

@[simp] theorem isProperlyEmbeddedHypersurface_iff {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsProperlyEmbeddedHypersurface n S ↔
      IsClosed S ∧ S.Nonempty ∧ IsSmoothEmbeddedSubmanifoldIn n Set.univ S := by
  rw [IsProperlyEmbeddedHypersurface]

theorem isProperlyEmbeddedHypersurface_submodule {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hW : Module.finrank ℝ W = n) :
    IsProperlyEmbeddedHypersurface n (W : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  isProperlyEmbeddedHypersurface_iff.mpr
    ⟨W.isClosed_of_finiteDimensional, ⟨0, W.zero_mem⟩, isSmoothEmbeddedSubmanifoldIn_submodule W hW⟩

theorem isProperlyEmbeddedHypersurface_coordPlane (n : ℕ) :
    IsProperlyEmbeddedHypersurface n
      (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  isProperlyEmbeddedHypersurface_submodule _ (finrank_coordPlaneSubmodule (Nat.le_succ n))

theorem not_isProperlyEmbeddedHypersurface_empty (n : ℕ) :
    ¬ IsProperlyEmbeddedHypersurface n (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  fun h ↦ Set.not_nonempty_empty (isProperlyEmbeddedHypersurface_iff.mp h).2.1

theorem not_isProperlyEmbeddedHypersurface_ball (n : ℕ) :
    ¬ IsProperlyEmbeddedHypersurface n (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro h
  have hcl := (isProperlyEmbeddedHypersurface_iff.mp h).1
  have hmem : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈
      closure (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) one_ne_zero, mem_closedBall_zero_iff]
    simp
  rw [hcl.closure_eq, mem_ball_zero_iff] at hmem
  simp at hmem

/-- A smooth properly embedded hypersurface `S ⊆ ℝ^{n+1}` is a smooth self-shrinker hypersurface
if it has finite ends and its unit-multiplicity varifold has generalized mean curvature
`H(x) = -(1 / 2) x^⊥` almost everywhere. -/
def IsSmoothSelfShrinkerHypersurface (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsProperlyEmbeddedHypersurface n S ∧ HasFiniteEnds S ∧
    ∃ V : Measure (EuclideanSpace ℝ (Fin (n + 1)) ×
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))),
      IsUnitMultiplicityVarifoldOn n Set.univ V ∧
      varifoldWeight n V = μHE[n].restrict S ∧
      ∃ H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        HasGeneralizedMeanCurvatureOn n Set.univ V H ∧
        ∀ᵐ p ∂V, H p.1 = -(1 / 2 : ℝ) • p.2.orthCompl p.1

theorem isSmoothSelfShrinkerHypersurface_def (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsSmoothSelfShrinkerHypersurface n S =
      (IsProperlyEmbeddedHypersurface n S ∧ HasFiniteEnds S ∧
        ∃ V : Measure (EuclideanSpace ℝ (Fin (n + 1)) ×
          (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))),
          IsUnitMultiplicityVarifoldOn n Set.univ V ∧
          varifoldWeight n V = μHE[n].restrict S ∧
          ∃ H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
            HasGeneralizedMeanCurvatureOn n Set.univ V H ∧
            ∀ᵐ p ∂V, H p.1 = -(1 / 2 : ℝ) • p.2.orthCompl p.1) := by
  rw [IsSmoothSelfShrinkerHypersurface]

@[simp] theorem isSmoothSelfShrinkerHypersurface_iff {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsSmoothSelfShrinkerHypersurface n S ↔
      IsProperlyEmbeddedHypersurface n S ∧ HasFiniteEnds S ∧
        ∃ V : Measure (EuclideanSpace ℝ (Fin (n + 1)) ×
          (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))),
          IsUnitMultiplicityVarifoldOn n Set.univ V ∧
          varifoldWeight n V = μHE[n].restrict S ∧
          ∃ H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
            HasGeneralizedMeanCurvatureOn n Set.univ V H ∧
            ∀ᵐ p ∂V, H p.1 = -(1 / 2 : ℝ) • p.2.orthCompl p.1 := by
  rw [IsSmoothSelfShrinkerHypersurface]

theorem IsSmoothSelfShrinkerHypersurface.isProperlyEmbeddedHypersurface {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : IsSmoothSelfShrinkerHypersurface n S) :
    IsProperlyEmbeddedHypersurface n S :=
  (isSmoothSelfShrinkerHypersurface_iff.mp hS).1

theorem IsSmoothSelfShrinkerHypersurface.hasFiniteEnds {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : IsSmoothSelfShrinkerHypersurface n S) :
    HasFiniteEnds S :=
  (isSmoothSelfShrinkerHypersurface_iff.mp hS).2.1

/-- A `k`-varifold `V` on `Ω` is `F`-stationary on `Ω` if it is stationary for Colding–Minicozzi's
Gaussian `F`-functional `F_{0, 1}` under all compactly supported `C^1` variations
`X ∈ C^1_c(Ω; E)`. -/
def IsFStationaryVarifoldOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) : Prop :=
  IsVarifoldOn k Ω V ∧ ∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn Ω X →
    ∫ p, gaussianVarifoldWeight 0 1 p.1 *
      (tangentialDivergence p.2 X p.1 - (1 / 2 : ℝ) * ⟪p.1, X p.1⟫_ℝ) ∂V = 0

theorem isFStationaryVarifoldOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) :
    IsFStationaryVarifoldOn k Ω V =
      (IsVarifoldOn k Ω V ∧ ∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn Ω X →
        ∫ p, gaussianVarifoldWeight 0 1 p.1 *
          (tangentialDivergence p.2 X p.1 - (1 / 2 : ℝ) * ⟪p.1, X p.1⟫_ℝ) ∂V = 0) := by
  rw [IsFStationaryVarifoldOn]

@[simp] theorem isFStationaryVarifoldOn_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} :
    IsFStationaryVarifoldOn k Ω V ↔
      IsVarifoldOn k Ω V ∧ ∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn Ω X →
        ∫ p, gaussianVarifoldWeight 0 1 p.1 *
          (tangentialDivergence p.2 X p.1 - (1 / 2 : ℝ) * ⟪p.1, X p.1⟫_ℝ) ∂V = 0 := by
  rw [IsFStationaryVarifoldOn]

private lemma integrable_of_isCompact_support_varifold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {f : E × (E →L[ℝ] E) → ℝ} (hf_cont : Continuous f)
    (hf_supp : ∀ p, p.1 ∉ K → f p = 0) :
    Integrable f V := by
  rw [← hV.restrict_univ_prod_eq_self]
  let μ := V.restrict (univ ×ˢ projectionGrassmannian E k)
  let S : Set (E × (E →L[ℝ] E)) := K ×ˢ projectionGrassmannian E k
  have hS_comp : IsCompact S := hK.prod isCompact_projectionGrassmannian
  have hS_fin : μ S < ⊤ := lt_of_le_of_lt (Measure.restrict_apply_le _ _)
    (hV.measure_prod_lt_top hK hKΩ)
  obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hf_cont.continuousOn
  have hconst : IntegrableOn (fun _ ↦ max C 0) S μ := integrableOn_const hS_fin.ne
  refine (hconst.integrable_indicator hS_comp.isClosed.measurableSet).mono'
    hf_cont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_projectionGrassmannian)]
    with p hp
  by_cases hxp : p.1 ∈ K
  · have hpS : p ∈ S := ⟨hxp, hp.2⟩
    rw [indicator_of_mem hpS]; exact (hC p hpS).trans (le_max_left C 0)
  · have hp_nS : p ∉ S := fun h ↦ hxp h.1
    rw [indicator_of_notMem hp_nS, hf_supp p hxp, norm_zero]

theorem HasGeneralizedMeanCurvatureOn.isFStationaryVarifoldOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} {H : E → E}
    (hH : HasGeneralizedMeanCurvatureOn k Ω V H)
    (hshrink : ∀ᵐ p ∂V, H p.1 = -(1 / 2 : ℝ) • p.2.orthCompl p.1) :
    IsFStationaryVarifoldOn k Ω V := by
  have hvar : IsVarifoldOn k Ω V := (hasGeneralizedMeanCurvatureOn_iff.mp hH).1
  refine isFStationaryVarifoldOn_iff.mpr ⟨hvar, fun X hX ↦ ?_⟩
  rcases isC1CompactlySupportedOn_iff.mp hX with ⟨hX_c1, hX_supp, hX_Ω⟩
  have hshrink' : ∀ᵐ p ∂V, H p.1 = -(1 / (2 * (1 : ℝ))) • p.2.orthCompl (p.1 - 0) := by
    filter_upwards [hshrink] with p hp; simpa using hp
  have hid := (hH.integral_gaussianVarifoldWeight_of_selfShrinker 0 one_pos hshrink' hX).2
  have hint_div : Integrable (fun p : E × (E →L[ℝ] E) ↦
      gaussianVarifoldWeight 0 1 p.1 * tangentialDivergence p.2 X p.1) V :=
    integrable_of_isCompact_support_varifold hvar hX_supp.isCompact hX_Ω
      (((continuous_gaussianVarifoldWeight 0 1).comp continuous_fst).mul
        (continuous_tangentialDivergence hX_c1))
      fun _ hp ↦ by simp [tangentialDivergence_def, fderiv_of_notMem_tsupport ℝ hp]
  have hint_pos : Integrable (fun p : E × (E →L[ℝ] E) ↦
      gaussianVarifoldWeight 0 1 p.1 * ((1 / 2 : ℝ) * ⟪p.1, X p.1⟫_ℝ)) V :=
    integrable_of_isCompact_support_varifold hvar hX_supp.isCompact hX_Ω
      (((continuous_gaussianVarifoldWeight 0 1).comp continuous_fst).mul
        (continuous_const.mul (continuous_inner.comp
          (continuous_fst.prodMk (hX_c1.continuous.comp continuous_fst)))))
      fun _ hp ↦ by simp [image_eq_zero_of_notMem_tsupport hp]
  have hid' : ∫ p, gaussianVarifoldWeight 0 1 p.1 * tangentialDivergence p.2 X p.1 ∂V =
      ∫ p, gaussianVarifoldWeight 0 1 p.1 * ((1 / 2 : ℝ) * ⟪p.1, X p.1⟫_ℝ) ∂V := by
    rw [hid]; exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [real_inner_smul_left])
  have hsub := integral_sub hint_div hint_pos
  rw [hid', sub_self] at hsub
  rw [← hsub]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

theorem IsSmoothSelfShrinkerHypersurface.exists_isFStationaryVarifoldOn {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : IsSmoothSelfShrinkerHypersurface n S) :
    ∃ V : Measure (EuclideanSpace ℝ (Fin (n + 1)) ×
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))),
      IsUnitMultiplicityVarifoldOn n Set.univ V ∧
      varifoldWeight n V = μHE[n].restrict S ∧
      IsFStationaryVarifoldOn n Set.univ V := by
  obtain ⟨_, _, V, hunit, hwt, H, hH, hshrink⟩ := isSmoothSelfShrinkerHypersurface_iff.mp hS
  exact ⟨V, hunit, hwt, hH.isFStationaryVarifoldOn hshrink⟩

theorem isFStationaryVarifoldOn_flatPlaneVarifold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (W : Submodule ℝ E) (hW : Module.finrank ℝ W = k) :
    IsFStationaryVarifoldOn k Set.univ (flatPlaneVarifold k W) := by
  refine (hasGeneralizedMeanCurvatureOn_zero_iff.mpr
    (isStationaryVarifoldOn_flatPlaneVarifold W hW)).isFStationaryVarifoldOn ?_
  change ∀ᵐ p ∂flatPlaneVarifold k W, (0 : E) = -(1 / 2 : ℝ) • p.2.orthCompl p.1
  simp_rw [ContinuousLinearMap.orthCompl_apply]
  have hWm : MeasurableSet (W : Set E) := W.isClosed_of_finiteDimensional.measurableSet
  have hmeas : Measurable fun x : E ↦ (x, (W.starProjection : E →L[ℝ] E)) :=
    measurable_id.prodMk measurable_const
  have hcont_rhs : Continuous fun p : E × (E →L[ℝ] E) ↦ -(1 / 2 : ℝ) • (p.1 - p.2 p.1) :=
    (continuous_const : Continuous fun _ : E × (E →L[ℝ] E) ↦ -(1 / 2 : ℝ)).smul
      (continuous_fst.sub
        (isBoundedBilinearMap_apply.continuous.comp (continuous_snd.prodMk continuous_fst)))
  have hmeas_set : MeasurableSet {p : E × (E →L[ℝ] E) |
      (0 : E) = -(1 / 2 : ℝ) • (p.1 - p.2 p.1)}ᶜ :=
    (isClosed_eq continuous_const hcont_rhs).isOpen_compl.measurableSet
  rw [flatPlaneVarifold_def, ae_iff]
  change (Measure.map (fun x : E ↦ (x, (W.starProjection : E →L[ℝ] E)))
      (μHE[k].restrict (W : Set E)))
      {p : E × (E →L[ℝ] E) | (0 : E) = -(1 / 2 : ℝ) • (p.1 - p.2 p.1)}ᶜ = 0
  rw [Measure.map_apply hmeas hmeas_set, Measure.restrict_apply (hmeas hmeas_set)]
  have hinter : (fun x : E ↦ (x, (W.starProjection : E →L[ℝ] E))) ⁻¹'
      {p : E × (E →L[ℝ] E) | (0 : E) = -(1 / 2 : ℝ) • (p.1 - p.2 p.1)}ᶜ ∩ (W : Set E) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
      SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
    intro hne hxW
    apply hne
    rw [Submodule.starProjection_eq_self_iff.mpr hxW, sub_self, smul_zero]
  rw [hinter, measure_empty]

theorem isSmoothSelfShrinkerHypersurface_submodule {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hW : Module.finrank ℝ W = n) :
    IsSmoothSelfShrinkerHypersurface n (W : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  refine isSmoothSelfShrinkerHypersurface_iff.mpr
    ⟨isProperlyEmbeddedHypersurface_submodule W hW, hasFiniteEnds_submodule W,
      flatPlaneVarifold n W, ?_, varifoldWeight_flatPlaneVarifold W hW, 0,
      hasGeneralizedMeanCurvatureOn_zero_iff.mpr (isStationaryVarifoldOn_flatPlaneVarifold W hW),
      ?_⟩
  · refine isUnitMultiplicityVarifoldOn_iff.mpr ⟨isIntegralVarifoldOn_flatPlaneVarifold W hW, ?_⟩
    rw [varifoldWeight_flatPlaneVarifold W hW,
      ae_restrict_iff' W.isClosed_of_finiteDimensional.measurableSet]
    exact Eventually.of_forall fun x hx ↦ hasExactVarifoldDensityAt_flatPlaneVarifold W hW hx
  · change ∀ᵐ p ∂flatPlaneVarifold n W,
      (0 : EuclideanSpace ℝ (Fin (n + 1))) = -(1 / 2 : ℝ) • p.2.orthCompl p.1
    simp_rw [ContinuousLinearMap.orthCompl_apply]
    have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (x, (W.starProjection : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)))) := measurable_id.prodMk measurable_const
    have hcont_rhs : Continuous fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) ↦
        -(1 / 2 : ℝ) • (p.1 - p.2 p.1) :=
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin (n + 1)) ×
          (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) ↦
          -(1 / 2 : ℝ)).smul
        (continuous_fst.sub
          (isBoundedBilinearMap_apply.continuous.comp (continuous_snd.prodMk continuous_fst)))
    have hmeas_set : MeasurableSet {p : EuclideanSpace ℝ (Fin (n + 1)) ×
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) |
        (0 : EuclideanSpace ℝ (Fin (n + 1))) = -(1 / 2 : ℝ) • (p.1 - p.2 p.1)}ᶜ :=
      (isClosed_eq continuous_const hcont_rhs).isOpen_compl.measurableSet
    rw [flatPlaneVarifold_def, ae_iff]
    change (Measure.map (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (x, (W.starProjection : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)))))
        (μHE[n].restrict (W : Set (EuclideanSpace ℝ (Fin (n + 1))))))
        {p : EuclideanSpace ℝ (Fin (n + 1)) ×
          (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) |
          (0 : EuclideanSpace ℝ (Fin (n + 1))) = -(1 / 2 : ℝ) • (p.1 - p.2 p.1)}ᶜ = 0
    rw [Measure.map_apply hmeas hmeas_set, Measure.restrict_apply (hmeas hmeas_set)]
    have hinter : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (x, (W.starProjection : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))))) ⁻¹'
        {p : EuclideanSpace ℝ (Fin (n + 1)) ×
          (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) |
          (0 : EuclideanSpace ℝ (Fin (n + 1))) = -(1 / 2 : ℝ) • (p.1 - p.2 p.1)}ᶜ ∩
        (W : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
        SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
      intro hne hxW
      apply hne
      rw [Submodule.starProjection_eq_self_iff.mpr hxW, sub_self, smul_zero]
    rw [hinter, measure_empty]

theorem isSmoothSelfShrinkerHypersurface_coordPlane (n : ℕ) :
    IsSmoothSelfShrinkerHypersurface n
      (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  isSmoothSelfShrinkerHypersurface_submodule _ (finrank_coordPlaneSubmodule (Nat.le_succ n))

theorem not_isSmoothSelfShrinkerHypersurface_empty (n : ℕ) :
    ¬ IsSmoothSelfShrinkerHypersurface n (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  fun h ↦ not_isProperlyEmbeddedHypersurface_empty n h.isProperlyEmbeddedHypersurface

private lemma affinePlane_integral_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (W : Submodule ℝ E) (hW : Module.finrank ℝ W = k) {v : E} (hv : v ≠ 0) :
    let S' : Set E := (fun w ↦ w + v) '' (W : Set E)
    let χ : E → ℝ := fun x ↦ Real.smoothTransition (2 - ‖x - v‖ ^ 2)
    0 < ∫ x in S', gaussianVarifoldWeight 0 1 x * ((1 / 2 : ℝ) * (χ x * ‖v‖ ^ 2)) ∂μHE[k] := by
  intro S' χ
  let eW : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
  let Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp eW.toLinearIsometry
  let ψ : EuclideanSpace ℝ (Fin k) → E := fun u ↦ Φ u + v
  have hψ_iso : Isometry ψ := (isometry_add_right v).comp Φ.isometry
  have hψ_range : range ψ = S' := by
    ext x; constructor
    · rintro ⟨u, rfl⟩; exact ⟨Φ u, (eW u).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨eW.symm ⟨w, hw⟩, by simp [ψ, Φ]⟩
  have hmeas_S' : μHE[k].restrict S' =
      Measure.map ψ (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
    rw [← hψ_range, ← hψ_iso.map_euclideanHausdorffMeasure,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  let g : E → ℝ := fun x ↦ gaussianVarifoldWeight 0 1 x * ((1 / 2 : ℝ) * (χ x * ‖v‖ ^ 2))
  have hg_cont : Continuous g :=
    (continuous_gaussianVarifoldWeight 0 1).mul (continuous_const.mul
      ((Real.smoothTransition.continuous.comp
        (continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2))).mul
        continuous_const))
  have hgu_supp : HasCompactSupport (g ∘ ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 2) fun u hu ↦ ?_
    by_contra hu_ball; apply hu
    rw [mem_closedBall_zero_iff, not_le] at hu_ball
    have hsq : 4 < ‖ψ u - v‖ ^ 2 := by
      have hnorm_eq : ‖ψ u - v‖ = ‖u‖ := by simp [ψ, Φ.norm_map]
      rw [hnorm_eq]; nlinarith
    have hχ0 : χ (ψ u) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [g, hχ0]
  have hint_u : Integrable (g ∘ ψ) (volume : Measure (EuclideanSpace ℝ (Fin k))) :=
    (hg_cont.comp hψ_iso.continuous).integrable_of_hasCompactSupport hgu_supp
  rw [hmeas_S', integral_map hψ_iso.continuous.aemeasurable hg_cont.aestronglyMeasurable]
  let c : ℝ := Real.exp (-(1 + ‖v‖) ^ 2 / 4) * ((1 / 2 : ℝ) * ‖v‖ ^ 2)
  have hc_pos : 0 < c :=
    mul_pos (Real.exp_pos _) (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  have hball_le : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1, c ≤ (g ∘ ψ) u := by
    intro u hu; rw [mem_ball_zero_iff] at hu
    have hnorm_u : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have hχ_one : χ (ψ u) = 1 := by
      dsimp only [χ, ψ]; rw [add_sub_cancel_right, Φ.norm_map]
      exact Real.smoothTransition.one_of_one_le (by linarith)
    have hnorm_ψ : ‖ψ u‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by
      have htri : ‖ψ u‖ ≤ 1 + ‖v‖ :=
        (norm_add_le (Φ u) v).trans (by rw [Φ.norm_map]; linarith)
      nlinarith [norm_nonneg (ψ u), norm_nonneg v]
    have hexp_le : Real.exp (-(1 + ‖v‖) ^ 2 / 4) ≤ gaussianVarifoldWeight 0 1 (ψ u) := by
      rw [gaussianVarifoldWeight_apply, sub_zero, Real.exp_le_exp]; linarith
    calc c = Real.exp (-(1 + ‖v‖) ^ 2 / 4) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) := rfl
      _ ≤ gaussianVarifoldWeight 0 1 (ψ u) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (g ∘ ψ) u := by simp [g, hχ_one]
  have hset_le : ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1, (g ∘ ψ) u ∂volume ≤
      ∫ u, (g ∘ ψ) u ∂volume :=
    setIntegral_le_integral hint_u (Eventually.of_forall fun u ↦
      mul_nonneg (gaussianVarifoldWeight_nonneg 0 1 (ψ u))
        (mul_nonneg (by norm_num) (mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg ‖v‖))))
  have hconst_le := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    hint_u.integrableOn measurableSet_ball hball_le
  rw [setIntegral_const, smul_eq_mul] at hconst_le
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  exact lt_of_lt_of_le (mul_pos hvol_pos hc_pos) (hconst_le.trans hset_le)

theorem not_isFStationaryVarifoldOn_shiftedPlane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (W : Submodule ℝ E) (hW : Module.finrank ℝ W = k) {x₀ : E} (hx₀ : x₀ ∉ W) :
    let S' : Set E := (fun w ↦ w + x₀) '' (W : Set E)
    let V : Measure (E × (E →L[ℝ] E)) :=
      Measure.map (fun x ↦ (x, (W.starProjection : E →L[ℝ] E))) (μHE[k].restrict S')
    ¬ IsFStationaryVarifoldOn k Set.univ V := by
  intro S' V hstat
  let v : E := Wᗮ.starProjection x₀
  have hv_orth : v ∈ Wᗮ := Wᗮ.starProjection_apply_mem x₀
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hsum := W.starProjection_add_starProjection_orthogonal x₀
    change W.starProjection x₀ + v = x₀ at hsum
    rw [hv0, add_zero] at hsum
    exact hx₀ (hsum ▸ W.starProjection_apply_mem x₀)
  have hS'_eq : S' = (fun w ↦ w + v) '' (W : Set E) := by
    have hdiff : x₀ - v = W.starProjection x₀ :=
      sub_eq_of_eq_add (W.starProjection_add_starProjection_orthogonal x₀).symm
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w + W.starProjection x₀, W.add_mem hw (W.starProjection_apply_mem x₀),
        by rw [← hdiff]; abel_nf⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w - W.starProjection x₀, W.sub_mem hw (W.starProjection_apply_mem x₀),
        by rw [← hdiff]; abel_nf⟩
  let χ : E → ℝ := fun x ↦ Real.smoothTransition (2 - ‖x - v‖ ^ 2)
  let X : E → E := fun x ↦ χ x • v
  have hχ_c1 : ContDiff ℝ 1 χ :=
    (Real.smoothTransition.contDiff (n := 1)).comp
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hX_c1 : ContDiff ℝ 1 X := hχ_c1.smul contDiff_const
  have hX_supp : HasCompactSupport X := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v 2) fun x hx ↦ ?_
    by_contra hx_ball; apply hx
    rw [mem_closedBall, dist_eq_norm, not_le] at hx_ball
    have hsq : 4 < ‖x - v‖ ^ 2 := by nlinarith
    have hχ0 : χ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [X, hχ0]
  have hint0 := (isFStationaryVarifoldOn_iff.mp hstat).2
    (isC1CompactlySupportedOn_iff.mpr ⟨hX_c1, hX_supp, subset_univ _⟩)
  have hdiv_zero : ∀ x : E, tangentialDivergence (W.starProjection : E →L[ℝ] E) X x = 0 :=
    fun x ↦ by
    have hdf := (hχ_c1.differentiable one_ne_zero x).hasFDerivAt.smul_const v
    have hWv : W.starProjection v = 0 := by
      have h := W.starProjection_add_starProjection_orthogonal v
      rw [Wᗮ.starProjection_eq_self_iff.mpr hv_orth] at h
      exact add_eq_right.mp h
    have hcomp : (W.starProjection : E →L[ℝ] E).comp (fderiv ℝ X x) = 0 := by
      ext u
      rw [ContinuousLinearMap.comp_apply, hdf.fderiv, ContinuousLinearMap.smulRight_apply,
        map_smul, hWv, smul_zero, zero_apply]
    simp [tangentialDivergence_def, hcomp]
  have hmeas_map : Measurable fun x : E ↦ (x, (W.starProjection : E →L[ℝ] E)) :=
    measurable_id.prodMk measurable_const
  have hint_pos := affinePlane_integral_pos W hW hv_ne
  rw [← hS'_eq] at hint_pos
  have hcont_int : Continuous fun p : E × (E →L[ℝ] E) ↦
      gaussianVarifoldWeight 0 1 p.1 * (tangentialDivergence p.2 X p.1 -
        (1 / 2 : ℝ) * ⟪p.1, X p.1⟫_ℝ) :=
    ((continuous_gaussianVarifoldWeight 0 1).comp continuous_fst).mul
      ((continuous_tangentialDivergence hX_c1).sub
        (continuous_const.mul (continuous_inner.comp
          (continuous_fst.prodMk (hX_c1.continuous.comp continuous_fst)))))
  rw [integral_map hmeas_map.aemeasurable hcont_int.aestronglyMeasurable] at hint0
  have hae_eq : (fun x : E ↦ gaussianVarifoldWeight 0 1 x *
      (tangentialDivergence (W.starProjection : E →L[ℝ] E) X x -
        (1 / 2 : ℝ) * ⟪x, X x⟫_ℝ)) =ᵐ[μHE[k].restrict S']
      fun x ↦ -(gaussianVarifoldWeight 0 1 x * ((1 / 2 : ℝ) * (χ x * ‖v‖ ^ 2))) := by
    change ∀ᵐ x ∂μHE[k].restrict S', gaussianVarifoldWeight 0 1 x *
      (tangentialDivergence (W.starProjection : E →L[ℝ] E) X x - (1 / 2 : ℝ) * ⟪x, X x⟫_ℝ) =
      -(gaussianVarifoldWeight 0 1 x * ((1 / 2 : ℝ) * (χ x * ‖v‖ ^ 2)))
    rw [ae_restrict_iff' (by
      rw [hS'_eq]
      exact ((isometry_add_right v).isClosedEmbedding.isClosed_iff_image_isClosed.mp
        W.isClosed_of_finiteDimensional).measurableSet)]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [hS'_eq] at hx
    rcases hx with ⟨w, hw, rfl⟩
    rw [hdiv_zero]
    have hinner : ⟪w + v, X (w + v)⟫_ℝ = χ (w + v) * ‖v‖ ^ 2 := by
      simp only [X, inner_smul_right, inner_add_left,
        Submodule.inner_right_of_mem_orthogonal hw hv_orth, zero_add, real_inner_self_eq_norm_sq]
    rw [hinner]; ring
  rw [integral_congr_ae hae_eq, integral_neg] at hint0
  linarith

private lemma approxTangentPlane_affinePlane_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 1 ≤ n) (W P : Submodule ℝ E) (hW : Module.finrank ℝ W = n)
    {v : E} {M : Set E} (hdiff_null : μHE[n] (((fun w ↦ w + v) '' (W : Set E)) \ M) = 0)
    {x : E} (hxS' : x ∈ (fun w ↦ w + v) '' (W : Set E))
    (hP : IsApproximateTangentPlaneAt n M x P) : W = P := by
  let S' : Set E := (fun w ↦ w + v) '' (W : Set E)
  let eW : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
  let Φ : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp eW.toLinearIsometry
  refine Submodule.eq_of_le_of_finrank_eq (fun u huW ↦ ?_) (hW.trans hP.1.symm)
  by_contra huP
  have hu_ne : u ≠ 0 := fun hu0 ↦ huP (hu0 ▸ P.zero_mem)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set δ : ℝ := Metric.infDist u (P : Set E)
  have hδ_pos : 0 < δ :=
    (P.isClosed_of_finiteDimensional.notMem_iff_infDist_pos ⟨0, P.zero_mem⟩).mp huP
  set c : ℝ := min (1 / 4) (δ / (4 * ‖u‖))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le : c ≤ 1 / 4 := min_le_left _ _
  have hc_δ : c ≤ δ / (4 * ‖u‖) := min_le_right _ _
  set ε : ℝ := δ / (8 * ‖u‖)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hcone_lb : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal ((c / 2) ^ (m + 1)) ≤
        μHE[m + 1] {z ∈ M ∩ Metric.closedBall x r |
          ε * dist z x < Metric.infDist (z - x) (P : Set E)} /
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) := fun r hr ↦ by
    let yr : E := x + (r / (2 * ‖u‖)) • u
    have hyr_S' : yr ∈ S' := by
      rcases hxS' with ⟨w₀, hw₀, rfl⟩
      refine ⟨w₀ + (r / (2 * ‖u‖)) • u, W.add_mem hw₀ (W.smul_mem _ huW), ?_⟩
      dsimp only [yr]; abel
    let Br : Set E := Metric.closedBall yr (c * r)
    have hsub_cone : M ∩ Br ⊆ {z ∈ M ∩ Metric.closedBall x r |
        ε * dist z x < Metric.infDist (z - x) (P : Set E)} := by
      intro z ⟨hzM, hzBr⟩
      rw [mem_closedBall] at hzBr
      have hdyr : dist yr x = r / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      have hzx : dist z x ≤ r := by
        calc dist z x ≤ dist z yr + dist yr x := dist_triangle z yr x
          _ ≤ c * r + r / 2 := add_le_add hzBr hdyr.le
          _ ≤ (1 / 4) * r + r / 2 := by nlinarith
          _ ≤ r := by linarith
      have hinf_lb : (r / (4 * ‖u‖)) * δ ≤ Metric.infDist (z - x) (P : Set E) := by
        rw [Metric.infDist_eq_iInf]
        refine le_ciInf fun ⟨p, hpP⟩ ↦ ?_
        dsimp only
        have hpu : (r / (2 * ‖u‖)) * δ ≤ dist ((r / (2 * ‖u‖)) • u) p := by
          have hsub_eq : (r / (2 * ‖u‖)) • u - p = (r / (2 * ‖u‖)) • (u - (2 * ‖u‖ / r) • p) := by
            rw [smul_sub, smul_smul,
              show (r / (2 * ‖u‖)) * (2 * ‖u‖ / r) = 1 by field_simp, one_smul]
          rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            ((Metric.infDist_le_dist_of_mem (P.smul_mem _ hpP)).trans_eq (dist_eq_norm _ _))
            (by positivity)
        have htri_p : dist ((r / (2 * ‖u‖)) • u) p ≤ c * r + dist (z - x) p := by
          calc dist ((r / (2 * ‖u‖)) • u) p
              ≤ dist ((r / (2 * ‖u‖)) • u) (z - x) + dist (z - x) p := dist_triangle _ _ _
            _ = dist z yr + dist (z - x) p := by
                congr 1; rw [dist_eq_norm, dist_eq_norm, norm_sub_rev]
                congr 1; dsimp only [yr]; abel
            _ ≤ c * r + dist (z - x) p := add_le_add hzBr le_rfl
        have hcr_le : c * r ≤ (r / (4 * ‖u‖)) * δ :=
          (mul_le_mul_of_nonneg_right hc_δ hr.le).trans_eq (by ring)
        have h24 : (r / (2 * ‖u‖)) * δ = (r / (4 * ‖u‖)) * δ + (r / (4 * ‖u‖)) * δ := by ring
        linarith
      refine ⟨⟨hzM, mem_closedBall.mpr hzx⟩, ?_⟩
      calc ε * dist z x ≤ (δ / (8 * ‖u‖)) * r := mul_le_mul_of_nonneg_left hzx hε_pos.le
        _ < (r / (4 * ‖u‖)) * δ := by
            have h1 : (δ / (8 * ‖u‖)) * r = (r * δ) / (8 * ‖u‖) := by ring
            have h2 : (r / (4 * ‖u‖)) * δ = (r * δ) / (4 * ‖u‖) := by ring
            rw [h1, h2]
            exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
        _ ≤ Metric.infDist (z - x) (P : Set E) := hinf_lb
    have hS'_inter : S' ∩ Br =
        (fun w ↦ yr + w) '' ((W : Set E) ∩ Metric.closedBall 0 (c * r)) := by
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := hyr_S'
      ext z; constructor
      · rintro ⟨⟨w, hw, rfl⟩, hzBr⟩
        refine ⟨w - w₁, ⟨W.sub_mem hw hw₁, ?_⟩, by rw [← hw₁_eq]; dsimp only; module⟩
        simpa [Br, ← hw₁_eq, mem_closedBall, dist_eq_norm, add_sub_add_right_eq_sub] using hzBr
      · rintro ⟨w, ⟨hw, hwB⟩, rfl⟩
        refine ⟨⟨w₁ + w, W.add_mem hw₁ hw, by rw [← hw₁_eq]; dsimp only; module⟩, ?_⟩
        simpa [Br, ← hw₁_eq, mem_closedBall, dist_eq_norm, add_sub_add_right_eq_sub] using hwB
    have hmeas_Br : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (c * r)) ≤
        μHE[m + 1] (M ∩ Br) := by
      have himg_W : Φ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (c * r) =
          (W : Set E) ∩ Metric.closedBall 0 (c * r) := by
        ext z; constructor
        · rintro ⟨u', hu', rfl⟩
          exact ⟨(eW u').2, mem_closedBall_zero_iff.mpr
            (by simpa [Φ.norm_map] using mem_closedBall_zero_iff.mp hu')⟩
        · rintro ⟨hzW, hzB⟩
          refine ⟨eW.symm ⟨z, hzW⟩, mem_closedBall_zero_iff.mpr ?_, by simp [Φ]⟩
          simpa [LinearIsometryEquiv.norm_map] using mem_closedBall_zero_iff.mp hzB
      have hS'_vol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (c * r)) =
          μHE[m + 1] (S' ∩ Br) := by
        rw [hS'_inter, (isometry_add_left yr).euclideanHausdorffMeasure_image,
          ← himg_W, Φ.isometry.euclideanHausdorffMeasure_image,
          EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (c * r))
          ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (c * r)) :=
            measure_mono ball_subset_closedBall
        _ = μHE[m + 1] (S' ∩ Br) := hS'_vol
        _ ≤ μHE[m + 1] ((M ∩ Br) ∪ (S' \ M)) := measure_mono fun z ⟨hzS', hzBr⟩ ↦ by
            by_cases hzM : z ∈ M
            · exact Or.inl ⟨hzM, hzBr⟩
            · exact Or.inr ⟨hzS', hzM⟩
        _ ≤ μHE[m + 1] (M ∩ Br) + μHE[m + 1] (S' \ M) := measure_union_le _ _
        _ = μHE[m + 1] (M ∩ Br) := by rw [hdiff_null, add_zero]
    have hvol_cr : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (c * r)) =
        ENNReal.ofReal ((c * r) ^ (m + 1)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
      rw [Measure.addHaar_ball_of_pos volume _ (mul_pos hc_pos hr), finrank_euclideanSpace_fin]
    have hvol_2r : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r)) =
        ENNReal.ofReal ((2 * r) ^ (m + 1)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
      rw [Measure.addHaar_ball_of_pos volume _ (by positivity), finrank_euclideanSpace_fin]
    have hunit_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      measure_ball_pos volume 0 one_pos
    have hden_le : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r)) :=
      measure_mono (Metric.closedBall_subset_ball (by linarith))
    have hratio : ENNReal.ofReal ((c / 2) ^ (m + 1)) =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (c * r)) /
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r)) := by
      rw [hvol_cr, hvol_2r]
      have hpow : (c * r) ^ (m + 1) = (c / 2) ^ (m + 1) * (2 * r) ^ (m + 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow, ENNReal.ofReal_mul (pow_nonneg (by positivity) _), mul_assoc,
        ENNReal.mul_div_cancel_right]
      · exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos (by positivity) _)).ne' hunit_pos.ne'
      · exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
    calc ENNReal.ofReal ((c / 2) ^ (m + 1))
        = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (c * r)) /
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r)) := hratio
      _ ≤ μHE[m + 1] (M ∩ Br) /
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :=
            ENNReal.div_le_div hmeas_Br hden_le
      _ ≤ μHE[m + 1] {z ∈ M ∩ Metric.closedBall x r |
            ε * dist z x < Metric.infDist (z - x) (P : Set E)} /
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :=
            ENNReal.div_le_div_right (measure_mono hsub_cone) _
  have hlim_le : ENNReal.ofReal ((c / 2) ^ (m + 1)) ≤ 0 :=
    ge_of_tendsto (hP.2.2 ε hε_pos) (eventually_nhdsWithin_of_forall fun r (hr : r ∈ Ioi 0) ↦
      hcone_lb r hr)
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (pow_pos (by positivity) _)) hlim_le).false

theorem not_isSmoothSelfShrinkerHypersurface_shiftedPlane {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hW : Module.finrank ℝ W = n)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∉ W) :
    ¬ IsSmoothSelfShrinkerHypersurface n
      ((fun w ↦ w + x₀) '' (W : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  intro hS
  let E : Type := EuclideanSpace ℝ (Fin (n + 1))
  let S' : Set E := (fun w ↦ w + x₀) '' (W : Set E)
  obtain ⟨_, _, V, hunit, hwt, H, hH, hshrink⟩ := isSmoothSelfShrinkerHypersurface_iff.mp hS
  have hFstat := hH.isFStationaryVarifoldOn hshrink
  rcases isIntegralVarifoldOn_iff.mp hunit.isIntegralVarifoldOn with
    ⟨_, M, θ, Q, _, hMm, _, _, _, _, _, hQm, hQ_tan, hV_map⟩
  let μ : Measure E := (μHE[n].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞)
  have hQ_gr : ∀ᵐ x ∂μHE[n], x ∈ M → Q x ∈ projectionGrassmannian E n := by
    filter_upwards [hQ_tan] with x hx hxM
    obtain ⟨P, hP, hQx⟩ := hx hxM
    rw [hQx]
    exact starProjection_mem_projectionGrassmannian_iff.mpr hP.1
  have hμ_eq : μ = μHE[n].restrict S' := by
    dsimp only [S']
    rw [← hwt, hV_map, varifoldWeight_map_withDensity_eq hMm hQm hQ_gr]
  have hS'_closed : IsClosed S' := by
    dsimp only [S']
    exact (isometry_add_right x₀).isClosedEmbedding.isClosed_iff_image_isClosed.mp
      W.isClosed_of_finiteDimensional
  have hS'_meas : MeasurableSet S' := hS'_closed.measurableSet
  have hdiff_null : μHE[n] (S' \ M) = 0 := by
    have h1 : μHE[n] (S' \ M) = (μHE[n].restrict S') (S' \ M) := by
      rw [Measure.restrict_apply (hS'_meas.diff hMm), inter_eq_self_of_subset_left Set.sdiff_subset]
    rw [h1, ← hμ_eq, withDensity_apply _ (hS'_meas.diff hMm),
      Measure.restrict_restrict (hS'_meas.diff hMm)]
    rw [Set.inter_comm, Set.inter_sdiff_self]
    simp
  have hμ_Mc : μ Mᶜ = 0 := by
    rw [withDensity_apply _ hMm.compl, Measure.restrict_restrict hMm.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hμ_S'c : μ S'ᶜ = 0 := by
    rw [hμ_eq, Measure.restrict_apply hS'_meas.compl, compl_inter_self, measure_empty]
  have hQ_ae_W : ∀ᵐ x ∂μHE[n], x ∈ M → x ∈ S' → Q x = (W.starProjection : E →L[ℝ] E) := by
    filter_upwards [hQ_tan] with x hx hxM hxS'
    obtain ⟨P, hP, hQx⟩ := hx hxM
    by_cases hn0 : n = 0
    · subst hn0
      have hW0 : W = ⊥ := Submodule.finrank_eq_zero.mp hW
      have hP0 : P = ⊥ := Submodule.finrank_eq_zero.mp hP.1
      rw [hQx, hW0, hP0]
    · rw [hQx, approxTangentPlane_affinePlane_eq (Nat.pos_of_ne_zero hn0) W P hW
        hdiff_null hxS' hP]
  have hQ_ae_μ : Q =ᵐ[μ] fun _ ↦ (W.starProjection : E →L[ℝ] E) := by
    have hae1 : ∀ᵐ x ∂μ, x ∈ M → x ∈ S' → Q x = (W.starProjection : E →L[ℝ] E) := by
      rw [hμ_eq]; exact ae_restrict_of_ae hQ_ae_W
    have h1 : μ {a | a ∉ M} = 0 := hμ_Mc
    have h2 : μ {a | a ∉ S'} = 0 := hμ_S'c
    filter_upwards [ae_iff.mpr h1, ae_iff.mpr h2, hae1] with x hxM hxS' hxq
    exact hxq hxM hxS'
  have hV_eq : V = Measure.map (fun x ↦ (x, (W.starProjection : E →L[ℝ] E)))
      (μHE[n].restrict S') := by
    rw [hV_map]
    change Measure.map (fun x ↦ (x, Q x)) μ = _
    rw [hμ_eq]
    refine Measure.map_congr ?_
    rw [← hμ_eq]
    exact hQ_ae_μ.mono fun x hx ↦ Prod.ext rfl hx
  rw [hV_eq] at hFstat
  dsimp only [S'] at hFstat
  exact not_isFStationaryVarifoldOn_shiftedPlane W hW hx₀ hFstat

theorem not_isSmoothSelfShrinkerHypersurface_coordPlane_add_single (n : ℕ) :
    ¬ IsSmoothSelfShrinkerHypersurface n
      ((fun w ↦ w + EuclideanSpace.single ⟨n, Nat.lt_succ_self n⟩ (1 : ℝ)) ''
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  refine not_isSmoothSelfShrinkerHypersurface_shiftedPlane _
    (finrank_coordPlaneSubmodule (Nat.le_succ n)) fun hmem ↦ ?_
  have h0 := (mem_coordPlaneSubmodule_iff.mp hmem) ⟨n, Nat.lt_succ_self n⟩ le_rfl
  simp at h0

end SelfShrinkerHypersurface

end MeasureTheory
