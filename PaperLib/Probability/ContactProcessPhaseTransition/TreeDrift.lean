module

public import PaperLib.Probability.ContactProcessPhaseTransition.TreeBallLimit

/-!
# Horocycle Drift, Finite-Ball Grönwall Bounds, and Large-Degree Separation

This module establishes the finite-ball generator approximation and Grönwall drift framework for
the contact process on `SimpleGraph.regularTreeBranchGraph k` ($k \ge 2$), together with the
elementary large-degree strict separation $\lambda_c^{(1)} < \lambda_c^{(2)}$ for $k \ge 6$:

1. **Finite-ball radial moment & infinite-tree generator comparison**
   (`ProbabilityTheory.contactSemigroup_radialObs_le`,
   `ProbabilityTheory.contactGenerator_liftBall_eq_treeInfGen_sub`):
   compares `contactGenerator` on `treeClosedBall k .base R` with the infinite-tree finite-set
   generator `treeInfGen`, bounding boundary discrepancies via the radial exponential moment
   $\sum_{x \in \eta} \alpha^{\mathrm{dist}(o, x)}$.
2. **Drift bounds on $\lambda_c^{(2)}$ and $\lambda_c^{(1)}$**
   (`ProbabilityTheory.le_contactStrongCritRate_of_treeInfGen_le`,
   `ProbabilityTheory.contactCritRate_le_of_treeInfGen_ge`).
3. **Elementary separation for $k \ge 6$**
   (`ProbabilityTheory.contactCritRate_lt_contactStrongCritRate_of_six_le`):
   $1/(k - 1) < 1/(2\sqrt{k})$ yields strict separation via $|A|$ and
   $\sum_{x \in A} k^{-\ell(x)/2}$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Set Function
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### Finite-ball radial moment and infinite-tree generator comparison -/

section FiniteBallDrift

/-- Radial exponential observable $\sum_{x \in \eta} \alpha^{\mathrm{dist}(o, x)}$ on
`treeClosedBall k .base R`. -/
noncomputable def radialObs (k R : ℕ) (α : ℝ)
    (η : Finset ↥(treeClosedBall k .base R : Set (RegularTreeBranch k))) : ℝ :=
  ∑ x ∈ η, α ^ (regularTreeBranchGraph k).dist .base x.1

/-- Nonnegativity of `radialObs` for `α ≥ 0`. -/
theorem radialObs_nonneg (k R : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (η : Finset ↥(treeClosedBall k .base R : Set (RegularTreeBranch k))) :
    0 ≤ radialObs k R α η :=
  Finset.sum_nonneg fun _ _ ↦ pow_nonneg hα _

/-- Generator bound for `radialObs` on the induced ball graph `H_R`. -/
theorem contactGenerator_radialObs_le (k R : ℕ) {rate α : ℝ} (hr : 0 ≤ rate) (hα : 1 ≤ α)
    (η : Finset ↥(treeClosedBall k .base R : Set (RegularTreeBranch k))) :
    let H :=
      (regularTreeBranchGraph k).induce (treeClosedBall k .base R : Set (RegularTreeBranch k))
    contactGenerator H rate (radialObs k R α) η ≤
      (rate * ((k + 1 : ℕ) : ℝ) * α) * radialObs k R α η := by
  classical
  dsimp only
  let B := treeClosedBall k .base R
  let BS : Set (RegularTreeBranch k) := B
  let T := regularTreeBranchGraph k
  let H := T.induce BS
  have hconn : T.Connected := connected_regularTreeGraph (k + 1)
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  rw [contactGenerator_apply, max_eq_left hr]
  have hrec : ∑ u : ↥BS, (radialObs k R α (contactRecoveryJump u η) -
      radialObs k R α η) ≤ 0 := by
    refine Finset.sum_nonpos fun u _ ↦ ?_
    rw [contactRecoveryJump_def]
    by_cases hu : u ∈ η
    · have hsum := Finset.add_sum_erase η (fun x : ↥BS ↦ α ^ T.dist .base x.1) hu
      dsimp only [radialObs]
      linarith [pow_nonneg hα0 (T.dist .base u.1)]
    · rw [Finset.erase_eq_of_notMem hu, sub_self]
  have harr_u (u : ↥BS) :
      ∑ v : ↥BS, Set.indicator {p : ↥BS × ↥BS | H.Adj p.1 p.2}
        (fun p ↦
          radialObs k R α (contactArrowJump H p.1 p.2 η) - radialObs k R α η) (u, v) ≤
        if u ∈ η then ((k + 1 : ℕ) : ℝ) * α * α ^ T.dist .base u.1 else 0 := by
    by_cases hu : u ∈ η
    · simp only [hu, ↓reduceIte]
      have hterm (v : ↥BS) :
          Set.indicator {p : ↥BS × ↥BS | H.Adj p.1 p.2}
            (fun p ↦
              radialObs k R α (contactArrowJump H p.1 p.2 η) - radialObs k R α η) (u, v) ≤
            if H.Adj u v then α * α ^ T.dist .base u.1 else 0 := by
        by_cases hadj : H.Adj u v
        · rw [Set.indicator_of_mem (show (u, v) ∈ {p : _ × _ | H.Adj p.1 p.2} from hadj)]
          simp only [hadj, ↓reduceIte, contactArrowJump_def, hu, and_self]
          by_cases hv : v ∈ η
          · rw [Finset.insert_eq_of_mem hv, sub_self]
            exact mul_nonneg hα0 (pow_nonneg hα0 _)
          · dsimp only [radialObs]
            rw [Finset.sum_insert hv, add_sub_cancel_right]
            have hdist : T.dist .base v.1 ≤ T.dist .base u.1 + 1 :=
              hconn.dist_triangle.trans (Nat.add_le_add_left
                ((T.dist_eq_one_iff_adj.mpr hadj).le) _)
            calc
              α ^ T.dist .base v.1 ≤ α ^ (T.dist .base u.1 + 1) := pow_le_pow_right₀ hα hdist
              _ = α * α ^ T.dist .base u.1 := by rw [pow_succ, mul_comm]
        · rw [Set.indicator_of_notMem (show (u, v) ∉ {p : _ × _ | H.Adj p.1 p.2} from hadj)]
          simp [hadj]
      refine (Finset.sum_le_sum fun v _ ↦ hterm v).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hcard : (Finset.univ.filter fun v : ↥BS ↦ H.Adj u v).card ≤ k + 1 := by
        have hsub : (Finset.univ.filter fun v : ↥BS ↦ H.Adj u v).image Subtype.val ⊆
            T.neighborFinset u.1 := by
          intro y hy
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
          exact (mem_neighborFinset T u.1 v.1).mpr (Finset.mem_filter.mp hv).2
        have h1 := Finset.card_le_card hsub
        have hdeg : T.degree u.1 = k + 1 := degree_regularTreeGraph (k + 1) u.1
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          T.card_neighborFinset_eq_degree, hdeg] at h1
        exact h1
      have hcardR : ((Finset.univ.filter fun v : ↥BS ↦ H.Adj u v).card : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      have hnn : 0 ≤ α * α ^ T.dist .base u.1 := mul_nonneg hα0 (pow_nonneg hα0 _)
      nlinarith
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_nonpos fun v _ ↦ ?_
      by_cases hadj : H.Adj u v
      · rw [Set.indicator_of_mem (show (u, v) ∈ {p : _ × _ | H.Adj p.1 p.2} from hadj),
          contactArrowJump_def]
        simp [hu]
      · rw [Set.indicator_of_notMem (show (u, v) ∉ {p : _ × _ | H.Adj p.1 p.2} from hadj)]
  have harr : (∑ u : ↥BS, ∑ v : ↥BS,
      Set.indicator {p : ↥BS × ↥BS | H.Adj p.1 p.2}
        (fun p ↦
          radialObs k R α (contactArrowJump H p.1 p.2 η) - radialObs k R α η) (u, v)) ≤
      ((k + 1 : ℕ) : ℝ) * α * radialObs k R α η := by
    refine (Finset.sum_le_sum fun u _ ↦ harr_u u).trans ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    rfl
  have hm := mul_le_mul_of_nonneg_left harr hr
  linarith

/-- Grönwall bound for `radialObs` starting from `{base}` on `treeClosedBall k .base R`. -/
theorem contactSemigroup_radialObs_le (k R : ℕ) {rate α t : ℝ} (hr : 0 ≤ rate)
    (hα : 1 ≤ α) (ht : 0 ≤ t) :
    let B := treeClosedBall k .base R
    let H := (regularTreeBranchGraph k).induce (B : Set (RegularTreeBranch k))
    let oR : ↥(B : Set (RegularTreeBranch k)) :=
      ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
    contactSemigroup H rate t (radialObs k R α) {oR} ≤
      Real.exp (rate * ((k + 1 : ℕ) : ℝ) * α * t) := by
  dsimp only
  let B := treeClosedBall k .base R
  let H := (regularTreeBranchGraph k).induce (B : Set (RegularTreeBranch k))
  let oR : ↥(B : Set (RegularTreeBranch k)) :=
    ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
  let c : ℝ := rate * ((k + 1 : ℕ) : ℝ) * α
  let g : ℝ → ℝ := fun s ↦ contactSemigroup H rate s (radialObs k R α) {oR}
  let Ψ : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * g s
  have hg_deriv (s : ℝ) : HasDerivAt g
      (contactSemigroup H rate s (contactGenerator H rate (radialObs k R α)) {oR}) s :=
    hasDerivAt_jumpSemigroup_backward (contactJumpRate H rate) (radialObs k R α) {oR} s
  have hexp_deriv (s : ℝ) :
      HasDerivAt (fun r ↦ Real.exp (-c * r)) (-c * Real.exp (-c * s)) s := by
    simpa only [mul_one, mul_comm (Real.exp (-c * s)) (-c)] using
      ((hasDerivAt_id' s).const_mul (-c)).exp
  have hΨ_deriv (s : ℝ) : HasDerivAt Ψ
      ((-c * Real.exp (-c * s)) * g s +
        Real.exp (-c * s) *
          contactSemigroup H rate s (contactGenerator H rate (radialObs k R α)) {oR}) s :=
    (hexp_deriv s).mul (hg_deriv s)
  have hanti : AntitoneOn Ψ (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (continuous_iff_continuousAt.mpr fun s ↦ (hΨ_deriv s).continuousAt).continuousOn
      (Differentiable.differentiableOn fun s ↦ (hΨ_deriv s).differentiableAt) fun s hs ↦ ?_
    have hgle : contactSemigroup H rate s (contactGenerator H rate (radialObs k R α)) {oR} ≤
        c * g s := by
      refine (contactSemigroup_mono_fun H rate (interior_subset hs).1
        (g := c • radialObs k R α)
        (fun η ↦ contactGenerator_radialObs_le k R hr hα η) {oR}).trans ?_
      rw [contactSemigroup_def, map_smul, Pi.smul_apply, smul_eq_mul, ← contactSemigroup_def]
    rw [(hΨ_deriv s).deriv]
    nlinarith [Real.exp_pos (-c * s)]
  have hle : Real.exp (-c * t) * g t ≤ Real.exp (-c * 0) * g 0 :=
    hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : g 0 = 1 := by
    simp [g, radialObs, oR, SimpleGraph.dist_self]
  rw [mul_zero, Real.exp_zero, one_mul, hg0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (c * t))
  have hcancel : Real.exp (c * t) * (Real.exp (-c * t) * g t) = g t := by
    rw [← mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel, mul_one] at hmul
  exact hmul

/-- Lift a finite subset of `treeClosedBall k .base R` into `Finset (RegularTreeBranch k)`. -/
def liftBall (k R : ℕ)
    (η : Finset ↥(treeClosedBall k .base R : Set (RegularTreeBranch k))) :
    Finset (RegularTreeBranch k) :=
  η.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Evaluation of `liftBall` on `{base}`. -/
@[simp]
theorem liftBall_singleton_base (k R : ℕ) :
    liftBall k R ({⟨RegularTreeBranch.base,
      Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩} : Finset _) = {.base} := by
  simp [liftBall]

/-- `liftBall` maps `∅` to `∅`. -/
@[simp]
theorem liftBall_empty (k R : ℕ) : liftBall k R ∅ = ∅ := by
  simp [liftBall]

/-- `liftBall` commutes with `erase`. -/
theorem liftBall_erase (k R : ℕ)
    (u : ↥(treeClosedBall k .base R : Set (RegularTreeBranch k)))
    (η : Finset ↥(treeClosedBall k .base R : Set (RegularTreeBranch k))) :
    liftBall k R (η.erase u) = (liftBall k R η).erase u.1 := by
  ext x
  simp only [liftBall, Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
    exact ⟨fun h ↦ hne (Subtype.ext h), y, hy, rfl⟩
  · rintro ⟨hne, y, hy, rfl⟩
    exact ⟨y, ⟨fun h ↦ hne (congrArg Subtype.val h), hy⟩, rfl⟩

/-- `liftBall` commutes with `insert`. -/
theorem liftBall_insert (k R : ℕ)
    (v : ↥(treeClosedBall k .base R : Set (RegularTreeBranch k)))
    (η : Finset ↥(treeClosedBall k .base R : Set (RegularTreeBranch k))) :
    liftBall k R (insert v η) = insert v.1 (liftBall k R η) := by
  simp [liftBall]

/-- Infinite-tree contact generator evaluated on a finite configuration `A`. -/
noncomputable def treeInfGen (k : ℕ) (rate : ℝ) (F : Finset (RegularTreeBranch k) → ℝ)
    (A : Finset (RegularTreeBranch k)) : ℝ :=
  (∑ u ∈ A, (F (A.erase u) - F A)) +
    rate * ∑ u ∈ A,
      ∑ v ∈ (regularTreeBranchGraph k).neighborFinset u, (F (insert v A) - F A)

/-- Definitional unfolding of `treeInfGen`. -/
theorem treeInfGen_def (k : ℕ) (rate : ℝ) (F : Finset (RegularTreeBranch k) → ℝ)
    (A : Finset (RegularTreeBranch k)) :
    treeInfGen k rate F A =
      (∑ u ∈ A, (F (A.erase u) - F A)) +
        rate * ∑ u ∈ A,
          ∑ v ∈ (regularTreeBranchGraph k).neighborFinset u, (F (insert v A) - F A) :=
  rfl

/-- Exact comparison between `contactGenerator` on the finite ball `H_R` and `treeInfGen` on the
infinite tree: the only discrepancy consists of infection arrows from the boundary sphere
`dist .base u = R` to exterior neighbors `v ∉ B_R`. -/
theorem contactGenerator_liftBall_eq_treeInfGen_sub (k R : ℕ) {rate : ℝ} (hr : 0 ≤ rate)
    (F : Finset (RegularTreeBranch k) → ℝ)
    (η : Finset ↥(treeClosedBall k .base R : Set (RegularTreeBranch k))) :
    let B := treeClosedBall k .base R
    let T := regularTreeBranchGraph k
    let H := T.induce (B : Set (RegularTreeBranch k))
    contactGenerator H rate (fun ξ ↦ F (liftBall k R ξ)) η =
      treeInfGen k rate F (liftBall k R η) -
        rate * ∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
          ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
            (F (insert v (liftBall k R η)) - F (liftBall k R η)) := by
  classical
  dsimp only
  let B := treeClosedBall k .base R
  let BS : Set (RegularTreeBranch k) := B
  let T := regularTreeBranchGraph k
  let H := T.induce BS
  let A := liftBall k R η
  have hconn : T.Connected := connected_regularTreeGraph (k + 1)
  rw [contactGenerator_apply, max_eq_left hr]
  -- Recovery sums match identically
  have hrec_eq : ∑ u : ↥BS,
      (F (liftBall k R (contactRecoveryJump u η)) - F A) =
      ∑ u ∈ A, (F (A.erase u) - F A) := by
    have hfilt : ∑ u : ↥BS, (F (liftBall k R (contactRecoveryJump u η)) - F A) =
        ∑ u ∈ η, (F (A.erase u.1) - F A) := by
      rw [← Finset.sum_subset (Finset.subset_univ η)]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [contactRecoveryJump_def, liftBall_erase]
      · intro u _ hu
        rw [contactRecoveryJump_def, Finset.erase_eq_of_notMem hu, sub_self]
    rw [hfilt]
    dsimp only [A, liftBall]
    rw [Finset.sum_map]
    rfl
  -- Arrow sum on H_R equals arrow sum on T minus exterior boundary edges
  have harr_eq : (∑ u : ↥BS, ∑ v : ↥BS,
      Set.indicator {p : ↥BS × ↥BS | H.Adj p.1 p.2}
        (fun p ↦ F (liftBall k R (contactArrowJump H p.1 p.2 η)) - F A) (u, v)) =
      (∑ u ∈ A, ∑ v ∈ T.neighborFinset u, (F (insert v A) - F A)) -
        ∑ u ∈ A.filter (fun x ↦ T.dist .base x = R),
          ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B), (F (insert v A) - F A) := by
    -- Reduce outer sum over u : ↥B to u ∈ η
    have houter : (∑ u : ↥BS, ∑ v : ↥BS,
        Set.indicator {p : ↥BS × ↥BS | H.Adj p.1 p.2}
          (fun p ↦ F (liftBall k R (contactArrowJump H p.1 p.2 η)) - F A) (u, v)) =
        ∑ u ∈ η, ∑ v ∈ (T.neighborFinset u.1).filter (fun y ↦ y ∈ B),
          (F (insert v A) - F A) := by
      rw [← Finset.sum_subset (Finset.subset_univ η)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hinner : (∑ v : ↥BS,
            Set.indicator {p : ↥BS × ↥BS | H.Adj p.1 p.2}
              (fun p ↦ F (liftBall k R (contactArrowJump H p.1 p.2 η)) - F A) (u, v)) =
            ∑ v ∈ Finset.univ.filter (fun v : ↥BS ↦ H.Adj u v),
              (F (insert v.1 A) - F A) := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hadj : H.Adj u v := (Finset.mem_filter.mp hv).2
            rw [Set.indicator_of_mem (show (u, v) ∈ {p : _ × _ | H.Adj p.1 p.2} from hadj),
              contactArrowJump_def]
            simp only [hadj, hu, and_self, ↓reduceIte, liftBall_insert, A]
          · intro v _ hv
            have hnot : ¬ H.Adj u v :=
              fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
            rw [Set.indicator_of_notMem (show (u, v) ∉ {p : _ × _ | H.Adj p.1 p.2} from hnot)]
        rw [hinner]
        refine Finset.sum_bij (fun v _ ↦ v.1) ?_ ?_ ?_ ?_
        · intro v hv
          exact Finset.mem_filter.mpr
            ⟨(mem_neighborFinset T u.1 v.1).mpr (Finset.mem_filter.mp hv).2,
              Finset.mem_coe.mp v.2⟩
        · intro v₁ _ v₂ _ h; exact Subtype.ext h
        · intro y hy
          have hy' := Finset.mem_filter.mp hy
          refine ⟨⟨y, Finset.mem_coe.mpr hy'.2⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighborFinset T u.1 y).mp hy'.1⟩
        · intro v _; rfl
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hadj : H.Adj u v
        · rw [Set.indicator_of_mem (show (u, v) ∈ {p : _ × _ | H.Adj p.1 p.2} from hadj),
            contactArrowJump_def]
          simp [hu, A]
        · rw [Set.indicator_of_notMem (show (u, v) ∉ {p : _ × _ | H.Adj p.1 p.2} from hadj)]
    rw [houter]
    have hmap : (∑ u ∈ η, ∑ v ∈ (T.neighborFinset u.1).filter (fun y ↦ y ∈ B),
          (F (insert v A) - F A)) =
        ∑ u ∈ A, ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∈ B),
          (F (insert v A) - F A) := by
      dsimp only [A, liftBall]; rw [Finset.sum_map]; rfl
    rw [hmap]
    -- Split each neighborFinset u into y ∈ B and y ∉ B
    have hsplit (u : RegularTreeBranch k) :
        (∑ v ∈ T.neighborFinset u, (F (insert v A) - F A)) =
          (∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∈ B), (F (insert v A) - F A)) +
            (∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B), (F (insert v A) - F A)) :=
      (Finset.sum_filter_add_sum_filter_not (T.neighborFinset u) (fun y ↦ y ∈ B) _).symm
    have hsum_all : (∑ u ∈ A, ∑ v ∈ T.neighborFinset u, (F (insert v A) - F A)) =
        (∑ u ∈ A, ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∈ B),
          (F (insert v A) - F A)) +
          (∑ u ∈ A, ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
            (F (insert v A) - F A)) := by
      simp_rw [hsplit, Finset.sum_add_distrib]
    -- For u ∈ A with dist .base u ≠ R, all neighbors of u lie in B
    have hbdry : (∑ u ∈ A, ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
          (F (insert v A) - F A)) =
        ∑ u ∈ A.filter (fun x ↦ T.dist .base x = R),
          ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B), (F (insert v A) - F A) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun x ↦ T.dist .base x = R) A)]
      intro u hu hnot
      have hu_in_B : u ∈ B := by
        obtain ⟨u', _, rfl⟩ := Finset.mem_map.mp hu
        exact Finset.mem_coe.mp u'.2
      have hdu_le : T.dist .base u ≤ R := mem_treeClosedBall_iff.mp hu_in_B
      have hdu_ne : T.dist .base u ≠ R := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hu, h⟩)
      have hdu_lt : T.dist .base u + 1 ≤ R := by omega
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      exfalso
      have hv' := Finset.mem_filter.mp hv
      have hadj : T.Adj u v := (mem_neighborFinset T u v).mp hv'.1
      have hdv : T.dist .base v ≤ R :=
        (hconn.dist_triangle.trans (Nat.add_le_add_left
          ((T.dist_eq_one_iff_adj.mpr hadj).le) _)).trans hdu_lt
      exact hv'.2 (mem_treeClosedBall_iff.mpr hdv)
    linarith
  dsimp only [treeInfGen]
  rw [hrec_eq, harr_eq]
  ring

end FiniteBallDrift

/-! ### Drift criteria for $\lambda_c^{(2)}$ and $\lambda_c^{(1)}$ -/

section DriftCriteria

/-- **Supermartingale drift bound for $\lambda_c^{(2)}$**: if a nonnegative functional `F` on
finite sets of `regularTreeBranchGraph k` ($k \ge 2$) satisfies $F(A) \ge c_{\min}$ whenever
`.base ∈ A`, single-insertion bound $|F(\mathrm{insert}\ v\ A) - F(A)| \le M r^{\ell(u)}$ across
edges $u \sim v$ ($0 < r \le 1$), and `treeInfGen k rate F A ≤ -δ * F A` ($\delta > 0$), then
`ENNReal.ofReal rate ≤ contactStrongCritRate (regularTreeBranchGraph k) .base`. -/
theorem le_contactStrongCritRate_of_treeInfGen_le {k : ℕ} (hk : 2 ≤ k) {rate r δ c_min M : ℝ}
    (hr : 0 < rate) (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (hc : 0 < c_min) (hM : 0 ≤ M)
    (F : Finset (RegularTreeBranch k) → ℝ)
    (hF_nn : ∀ A, 0 ≤ F A)
    (hF_base : ∀ A, RegularTreeBranch.base ∈ A → c_min ≤ F A)
    (hF_step : ∀ A u v, u ∈ A → (regularTreeBranchGraph k).Adj u v →
      |F (insert v A) - F A| ≤ M * r ^ treeHorHeight u)
    (hF_drift : ∀ A, treeInfGen k rate F A ≤ -δ * F A) :
    ENNReal.ofReal rate ≤ contactStrongCritRate (regularTreeBranchGraph k) .base := by
  have hk1 : 1 ≤ k := by omega
  let T := regularTreeBranchGraph k
  let α : ℝ := 2 * r⁻¹
  have hα : 1 ≤ α := by
    have h1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1
    dsimp only [α]; linarith
  let C_err : ℝ := rate * ((k + 1 : ℕ) : ℝ) * M
  have hC_nn : 0 ≤ C_err := by positivity
  -- Prove exponential decay of root occupancy at every t ≥ 0
  refine le_contactStrongCritRate_of_exp_decay hk hr hδ (C := F {.base} / c_min) fun t ht ↦ ?_
  -- For each radius R, bound contactSemigroup H_R rate t W_R {oR}
  have hball_bound (R : ℕ) :
      let B := treeClosedBall k .base R
      let H := T.induce (B : Set (RegularTreeBranch k))
      let oR : ↥(B : Set (RegularTreeBranch k)) :=
        ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
      c_min * contactSemigroup H rate t (fun η ↦ if oR ∈ η then (1 : ℝ) else 0) {oR} ≤
        Real.exp (-δ * t) * F {.base} +
          (C_err * Real.exp (rate * ((k + 1 : ℕ) : ℝ) * α * t) / δ) * (1 / 2 : ℝ) ^ R := by
    dsimp only
    let B := treeClosedBall k .base R
    let BS : Set (RegularTreeBranch k) := B
    let H := T.induce BS
    let oR : ↥BS :=
      ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
    let WR : Finset ↥BS → ℝ := fun η ↦ F (liftBall k R η)
    let BR : ℝ := C_err * (1 / 2 : ℝ) ^ R
    have hBR_nn : 0 ≤ BR := mul_nonneg hC_nn (pow_nonneg (by norm_num) R)
    -- Pointwise generator bound on H_R
    have hgen_le (η : Finset ↥BS) :
        contactGenerator H rate WR η ≤ (-δ) * WR η + BR * radialObs k R α η := by
      rw [contactGenerator_liftBall_eq_treeInfGen_sub k R hr.le F η]
      have h1 := hF_drift (liftBall k R η)
      -- Bound negative of missing boundary sum
      have hbdry_le :
          -(rate * ∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
            ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
              (F (insert v (liftBall k R η)) - F (liftBall k R η))) ≤
          BR * radialObs k R α η := by
        have hsum_abs :
            -(∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
              ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
                (F (insert v (liftBall k R η)) - F (liftBall k R η))) ≤
            ∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
              ((k + 1 : ℕ) : ℝ) * (M * r ^ treeHorHeight u) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have huA : u ∈ liftBall k R η := (Finset.mem_filter.mp hu).1
          rw [← Finset.sum_neg_distrib]
          have hstep_v : ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
              -(F (insert v (liftBall k R η)) - F (liftBall k R η)) ≤
              ∑ _v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
                (M * r ^ treeHorHeight u) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hadj : T.Adj u v := (mem_neighborFinset T u v).mp (Finset.mem_filter.mp hv).1
            exact (neg_le_abs _).trans (hF_step (liftBall k R η) u v huA hadj)
          refine hstep_v.trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((T.neighborFinset u).filter (fun y ↦ y ∉ B)).card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) := by
            have hle := Finset.card_filter_le (T.neighborFinset u) (fun y ↦ y ∉ B)
            have hdeg : T.degree u = k + 1 := degree_regularTreeGraph (k + 1) u
            rw [T.card_neighborFinset_eq_degree, hdeg] at hle
            exact_mod_cast hle
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hM (zpow_nonneg hr0.le _))
        have hrad_le : ∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
            r ^ treeHorHeight u ≤ (1 / 2 : ℝ) ^ R * radialObs k R α η := by
          have hterm (u : RegularTreeBranch k)
              (hu : u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R)) :
              r ^ treeHorHeight u ≤ (1 / 2 : ℝ) ^ R * α ^ T.dist .base u := by
            have hdR : T.dist .base u = R := (Finset.mem_filter.mp hu).2
            have hz := zpow_treeHorHeight_le_inv_pow_dist hk1 hr0 hr1 u
            rw [hdR] at hz ⊢
            have hmul_eq : (1 / 2 : ℝ) ^ R * α ^ R = r⁻¹ ^ R := by
              rw [← mul_pow]
              congr 1
              dsimp only [α]; ring
            linarith
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) R)
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun x ↦ T.dist .base x = R) (liftBall k R η))
            (f := fun x ↦ α ^ T.dist .base x)
            (fun x _ _ ↦ pow_nonneg (zero_le_one.trans hα) _)
          refine hsub.trans ?_
          dsimp only [liftBall, radialObs]
          rw [Finset.sum_map]
          exact le_rfl
        have hpull : ∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
            ((k + 1 : ℕ) : ℝ) * (M * r ^ treeHorHeight u) =
            ((k + 1 : ℕ) : ℝ) * M *
              ∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
                r ^ treeHorHeight u := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
        rw [hpull] at hsum_abs
        have hcomb := hsum_abs.trans (mul_le_mul_of_nonneg_left hrad_le (by positivity))
        have hmul := mul_le_mul_of_nonneg_left hcomb hr.le
        dsimp only [BR, C_err]
        linarith
      dsimp only [WR]
      linarith
    -- Grönwall ODE bound via Ψ(s) = exp(δ s) * (u(s) - K_R / δ)
    let K_R : ℝ := BR * Real.exp (rate * ((k + 1 : ℕ) : ℝ) * α * t)
    have hKR_nn : 0 ≤ K_R := mul_nonneg hBR_nn (Real.exp_nonneg _)
    let u : ℝ → ℝ := fun s ↦ contactSemigroup H rate s WR {oR}
    let Ψ : ℝ → ℝ := fun s ↦ Real.exp (δ * s) * (u s - K_R / δ)
    have hu_deriv (s : ℝ) :
        HasDerivAt u (contactSemigroup H rate s (contactGenerator H rate WR) {oR}) s :=
      hasDerivAt_jumpSemigroup_backward (contactJumpRate H rate) WR {oR} s
    have hΨ_deriv (s : ℝ) : HasDerivAt Ψ
        ((δ * Real.exp (δ * s)) * (u s - K_R / δ) +
          Real.exp (δ * s) * contactSemigroup H rate s (contactGenerator H rate WR) {oR}) s := by
      have he : HasDerivAt (fun r ↦ Real.exp (δ * r)) (δ * Real.exp (δ * s)) s := by
        simpa only [mul_one, mul_comm (Real.exp (δ * s)) δ] using
          ((hasDerivAt_id' s).const_mul δ).exp
      exact he.mul ((hu_deriv s).sub_const (K_R / δ))
    have hanti : AntitoneOn Ψ (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (continuous_iff_continuousAt.mpr fun s ↦ (hΨ_deriv s).continuousAt).continuousOn
        (Differentiable.differentiableOn fun s ↦ (hΨ_deriv s).differentiableAt) fun s hs ↦ ?_
      have hs0 : 0 ≤ s := (interior_subset hs).1
      have hst : s ≤ t := (interior_subset hs).2
      have hgen_semi :
          contactSemigroup H rate s (contactGenerator H rate WR) {oR} ≤ (-δ) * u s + K_R := by
        have h1 := contactSemigroup_mono_fun H rate hs0
          (g := (-δ) • WR + BR • radialObs k R α) hgen_le {oR}
        rw [contactSemigroup_def, contactSemigroup_def, map_add, map_smul, map_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← contactSemigroup_def,
          ← contactSemigroup_def, ← contactSemigroup_def] at h1
        have hrad := contactSemigroup_radialObs_le k R hr.le hα hs0
        have hexp_le : Real.exp (rate * ((k + 1 : ℕ) : ℝ) * α * s) ≤
            Real.exp (rate * ((k + 1 : ℕ) : ℝ) * α * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst (by positivity))
        have h2 := mul_le_mul_of_nonneg_left (hrad.trans hexp_le) hBR_nn
        dsimp only [u, K_R]
        linarith
      rw [(hΨ_deriv s).deriv]
      have hmul_eq : (δ * Real.exp (δ * s)) * (u s - K_R / δ) +
          Real.exp (δ * s) * contactSemigroup H rate s (contactGenerator H rate WR) {oR} =
          Real.exp (δ * s) *
            (contactSemigroup H rate s (contactGenerator H rate WR) {oR} + δ * u s - K_R) := by
        field_simp [hδ.ne']
        ring
      rw [hmul_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
    have hΨ_le : Ψ t ≤ Ψ 0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hu0 : u 0 = F {.base} := by
      simp [u, WR, oR, liftBall]
    have hu_le : u t ≤ Real.exp (-δ * t) * F {.base} + K_R / δ := by
      dsimp only [Ψ] at hΨ_le
      rw [mul_zero, Real.exp_zero, one_mul, hu0] at hΨ_le
      have h1 : Real.exp (δ * t) * (u t - K_R / δ) ≤ F {.base} :=
        hΨ_le.trans (sub_le_self _ (div_nonneg hKR_nn hδ.le))
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-δ * t))
      have hcancel :
          Real.exp (-δ * t) * (Real.exp (δ * t) * (u t - K_R / δ)) = u t - K_R / δ := by
        rw [← mul_assoc, ← Real.exp_add, show -δ * t + δ * t = 0 by ring, Real.exp_zero,
          one_mul]
      rw [hcancel] at h2
      linarith
    -- Lower-bound u t by c_min * P(oR ∈ ξ_t)
    have hobs_le (η : Finset ↥BS) :
        (c_min • (fun ξ : Finset ↥BS ↦ if oR ∈ ξ then (1 : ℝ) else 0)) η ≤ WR η := by
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases ho : oR ∈ η
      · simp only [ho, ↓reduceIte, mul_one]
        refine hF_base (liftBall k R η) ?_
        exact Finset.mem_map.mpr ⟨oR, ho, rfl⟩
      · simp only [ho, ↓reduceIte, mul_zero]
        exact hF_nn _
    have hlower : c_min * contactSemigroup H rate t
        (fun ξ ↦ if oR ∈ ξ then (1 : ℝ) else 0) {oR} ≤ u t := by
      have h := contactSemigroup_mono_fun H rate ht hobs_le {oR}
      rwa [contactSemigroup_def, map_smul, Pi.smul_apply, smul_eq_mul,
        ← contactSemigroup_def] at h
    have hKR_eq : K_R / δ =
        (C_err * Real.exp (rate * ((k + 1 : ℕ) : ℝ) * α * t) / δ) * (1 / 2 : ℝ) ^ R := by
      dsimp only [K_R, BR]; ring
    linarith
  -- Pass to R → ∞
  have hlhs_tend : Tendsto (fun R : ℕ ↦
      let B := treeClosedBall k .base R
      let H := T.induce (B : Set (RegularTreeBranch k))
      let oR : ↥(B : Set (RegularTreeBranch k)) :=
        ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
      c_min * contactSemigroup H rate t (fun η ↦ if oR ∈ η then (1 : ℝ) else 0) {oR})
      atTop
      (𝓝 (c_min * (contactGraphicalMeasure (RegularTreeBranch k)).real
        {ω | RegularTreeBranch.base ∈
          (canonicalHarrisEnv rate ω).infectedSet T rate {.base} t}))
      := (tendsto_contactSemigroup_ball_rootOcc (k := k) (rate := rate) ht).const_mul c_min
  have hrhs_tend : Tendsto (fun R : ℕ ↦
      Real.exp (-δ * t) * F {.base} +
        (C_err * Real.exp (rate * ((k + 1 : ℕ) : ℝ) * α * t) / δ) * (1 / 2 : ℝ) ^ R)
      atTop (𝓝 (Real.exp (-δ * t) * F {.base})) := by
    have hhalf : Tendsto (fun R : ℕ ↦ (1 / 2 : ℝ) ^ R) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (hhalf.const_mul _)
  have hlim_le : c_min * (contactGraphicalMeasure (RegularTreeBranch k)).real
      {ω | RegularTreeBranch.base ∈
        (canonicalHarrisEnv rate ω).infectedSet T rate {.base} t} ≤
      Real.exp (-δ * t) * F {.base} :=
    le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hball_bound)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- Elementary second-order upper bound for `exp x` on `[-M, M]`. -/
private lemma exp_sub_one_sub_le_sq_mul_exp {x M : ℝ} (hx : |x| ≤ M) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp M := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  let h : ℝ → ℝ := fun s ↦ Real.exp s - 1 - s - s ^ 2 * Real.exp M
  let h' : ℝ → ℝ := fun s ↦ Real.exp s - 1 - 2 * s * Real.exp M
  have hd (s : ℝ) : HasDerivAt h (h' s) s := by
    have h1 : HasDerivAt (fun r ↦ Real.exp r - 1 - r) (Real.exp s - 1) s :=
      ((Real.hasDerivAt_exp s).sub_const 1).fun_sub (hasDerivAt_id' s)
    have h2 : HasDerivAt (fun r ↦ r ^ 2 * Real.exp M) (2 * s * Real.exp M) s := by
      simpa [pow_one] using (hasDerivAt_pow 2 s).mul_const (Real.exp M)
    exact h1.fun_sub h2
  have hd' (s : ℝ) : HasDerivAt h' (Real.exp s - 2 * Real.exp M) s := by
    have h1 : HasDerivAt (fun r ↦ Real.exp r - 1) (Real.exp s) s :=
      (Real.hasDerivAt_exp s).sub_const 1
    have h2 : HasDerivAt (fun r ↦ 2 * r * Real.exp M) (2 * Real.exp M) s := by
      have : (fun r ↦ 2 * r * Real.exp M) = fun r ↦ (2 * Real.exp M) * r := by
        ext r; ring
      rw [this]
      simpa using (hasDerivAt_id' s).const_mul (2 * Real.exp M)
    exact h1.fun_sub h2
  have h'anti : AntitoneOn h' (Set.Icc (-M) M) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-M) M)
      (continuous_iff_continuousAt.mpr fun s ↦ (hd' s).continuousAt).continuousOn
      (Differentiable.differentiableOn fun s ↦ (hd' s).differentiableAt) fun s hs ↦ ?_
    rw [(hd' s).deriv]
    have hsM : s ≤ M := (interior_subset hs).2
    have hex : Real.exp s ≤ Real.exp M := Real.exp_le_exp.mpr hsM
    linarith [Real.exp_pos M]
  have hh0 : h 0 = 0 := by simp [h]
  have hh'0 : h' 0 = 0 := by simp [h']
  have hle0 : h x ≤ 0 := by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hanti : AntitoneOn h (Set.Icc 0 M) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 M)
          (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn
          (Differentiable.differentiableOn fun s ↦ (hd s).differentiableAt) fun s hs ↦ ?_
        rw [(hd s).deriv, ← hh'0]
        have hs' := interior_subset hs
        exact h'anti ⟨by linarith, hM⟩ ⟨by linarith [hs'.1], hs'.2⟩ hs'.1
      rw [← hh0]
      exact hanti ⟨le_rfl, hM⟩ ⟨hx0, (abs_le.mp hx).2⟩ hx0
    · have hmono : MonotoneOn h (Set.Icc (-M) 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-M) 0)
          (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn
          (Differentiable.differentiableOn fun s ↦ (hd s).differentiableAt) fun s hs ↦ ?_
        rw [(hd s).deriv, ← hh'0]
        have hs' := interior_subset hs
        exact h'anti ⟨hs'.1, by linarith [hs'.2]⟩ ⟨by linarith, hM⟩ hs'.2
      rw [← hh0]
      exact hmono ⟨(abs_le.mp hx).1, hx0.le⟩ ⟨by linarith, le_rfl⟩ hx0.le
  dsimp only [h] at hle0
  linarith

/-- **Submartingale Lyapunov drift bound for $\lambda_c^{(1)}$**: if a nonnegative functional `E`
on finite sets of `regularTreeBranchGraph k` satisfies `E ∅ = 0`, `c₀ ≤ E {.base}` ($c_0 > 0$),
uniform single-flip bound `|Δ E| ≤ M`, and `δ * |A| ≤ treeInfGen k rate E A` ($\delta > 0$),
then `contactCritRate (regularTreeBranchGraph k) .base ≤ ENNReal.ofReal rate`. -/
theorem contactCritRate_le_of_treeInfGen_ge {k : ℕ} {rate δ c₀ M : ℝ}
    (hr : 0 < rate) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (E : Finset (RegularTreeBranch k) → ℝ)
    (hE_empty : E ∅ = 0)
    (hE_nn : ∀ A, 0 ≤ E A)
    (hE_base : c₀ ≤ E {.base})
    (hE_erase : ∀ A u, |E (A.erase u) - E A| ≤ M)
    (hE_insert : ∀ A v, |E (insert v A) - E A| ≤ M)
    (hE_drift : ∀ A, δ * (A.card : ℝ) ≤ treeInfGen k rate E A) :
    contactCritRate (regularTreeBranchGraph k) .base ≤ ENNReal.ofReal rate := by
  let T := regularTreeBranchGraph k
  let K : ℝ := (1 + rate * ((k + 1 : ℕ) : ℝ)) * (M ^ 2 + 1) * Real.exp M
  have hK_pos : 0 < K := by positivity
  let ε : ℝ := min 1 (δ / K)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ hK_pos)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hεK_le : ε * K ≤ δ := by
    have h1 : ε ≤ δ / K := min_le_right _ _
    exact (le_div_iff₀ hK_pos).mp h1
  let g : Finset (RegularTreeBranch k) → ℝ := fun A ↦ Real.exp (-ε * E A)
  -- Infinite-tree generator satisfies treeInfGen k rate g A ≤ 0 for every finite A
  have hg_inf (A : Finset (RegularTreeBranch k)) : treeInfGen k rate g A ≤ 0 := by
    have hdiff (B : Finset (RegularTreeBranch k)) (hB : |E B - E A| ≤ M) :
        g B - g A ≤ g A * (-ε * (E B - E A) + ε ^ 2 * M ^ 2 * Real.exp M) := by
      have hfac : g B - g A = g A * (Real.exp (-ε * (E B - E A)) - 1) := by
        dsimp only [g]
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      have habs : |-ε * (E B - E A)| ≤ M := by
        rw [abs_mul, abs_neg, abs_of_pos hε_pos]
        exact (mul_le_mul_of_nonneg_left hB hε_pos.le).trans
          ((mul_le_mul_of_nonneg_right hε_le1 hM).trans (by rw [one_mul]))
      have h1 := exp_sub_one_sub_le_sq_mul_exp habs
      have hsq : (-ε * (E B - E A)) ^ 2 ≤ ε ^ 2 * M ^ 2 := by
        have hsq1 : (E B - E A) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (E B - E A)]
          exact pow_le_pow_left₀ (abs_nonneg _) hB 2
        have : (-ε * (E B - E A)) ^ 2 = ε ^ 2 * (E B - E A) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hsq1 (sq_nonneg ε)
      nlinarith [Real.exp_nonneg M]
    have hrec : ∑ u ∈ A, (g (A.erase u) - g A) ≤
        g A * (-ε * (∑ u ∈ A, (E (A.erase u) - E A)) +
          (A.card : ℝ) * (ε ^ 2 * M ^ 2 * Real.exp M)) := by
      calc
        ∑ u ∈ A, (g (A.erase u) - g A)
            ≤ ∑ u ∈ A, g A * (-ε * (E (A.erase u) - E A) + ε ^ 2 * M ^ 2 * Real.exp M) :=
              Finset.sum_le_sum fun u _ ↦ hdiff (A.erase u) (hE_erase A u)
        _ = g A * ∑ u ∈ A, (-ε * (E (A.erase u) - E A) + ε ^ 2 * M ^ 2 * Real.exp M) :=
              (Finset.mul_sum _ _ _).symm
        _ = g A * (-ε * (∑ u ∈ A, (E (A.erase u) - E A)) +
              (A.card : ℝ) * (ε ^ 2 * M ^ 2 * Real.exp M)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hdeg (u : RegularTreeBranch k) : (T.neighborFinset u).card = k + 1 := by
      rw [T.card_neighborFinset_eq_degree]
      exact degree_regularTreeGraph (k + 1) u
    have harr : ∑ u ∈ A, ∑ v ∈ T.neighborFinset u, (g (insert v A) - g A) ≤
        g A * (-ε * (∑ u ∈ A, ∑ v ∈ T.neighborFinset u, (E (insert v A) - E A)) +
          ((k + 1 : ℕ) : ℝ) * (A.card : ℝ) * (ε ^ 2 * M ^ 2 * Real.exp M)) := by
      calc
        ∑ u ∈ A, ∑ v ∈ T.neighborFinset u, (g (insert v A) - g A)
            ≤ ∑ u ∈ A, ∑ v ∈ T.neighborFinset u,
                g A * (-ε * (E (insert v A) - E A) + ε ^ 2 * M ^ 2 * Real.exp M) :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
                hdiff (insert v A) (hE_insert A v)
        _ = g A * ∑ u ∈ A, ∑ v ∈ T.neighborFinset u,
                (-ε * (E (insert v A) - E A) + ε ^ 2 * M ^ 2 * Real.exp M) := by
              simp_rw [← Finset.mul_sum]
        _ = g A * (-ε * (∑ u ∈ A, ∑ v ∈ T.neighborFinset u, (E (insert v A) - E A)) +
              ((k + 1 : ℕ) : ℝ) * (A.card : ℝ) * (ε ^ 2 * M ^ 2 * Real.exp M)) := by
              congr 1
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                hdeg]
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
    have hcomb : treeInfGen k rate g A ≤
        g A * (-ε * treeInfGen k rate E A +
          (1 + rate * ((k + 1 : ℕ) : ℝ)) * (A.card : ℝ) * (ε ^ 2 * M ^ 2 * Real.exp M)) := by
      dsimp only [treeInfGen]
      have h2 := mul_le_mul_of_nonneg_left harr hr.le
      linarith
    have hM2_le : M ^ 2 * Real.exp M ≤ (M ^ 2 + 1) * Real.exp M :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg M)
    have hmain : -ε * treeInfGen k rate E A +
        (1 + rate * ((k + 1 : ℕ) : ℝ)) * (A.card : ℝ) *
          (ε ^ 2 * M ^ 2 * Real.exp M) ≤ 0 := by
      have h1 : -ε * treeInfGen k rate E A ≤ -ε * (δ * (A.card : ℝ)) := by
        nlinarith [hE_drift A]
      have h2 : (1 + rate * ((k + 1 : ℕ) : ℝ)) * (A.card : ℝ) *
          (ε ^ 2 * M ^ 2 * Real.exp M) ≤ (A.card : ℝ) * ε * (ε * K) := by
        dsimp only [K]
        have hnn : 0 ≤ (1 + rate * ((k + 1 : ℕ) : ℝ)) * (A.card : ℝ) * ε ^ 2 := by
          positivity
        nlinarith
      have h3 : (A.card : ℝ) * ε * (ε * K) ≤ (A.card : ℝ) * ε * δ :=
        mul_le_mul_of_nonneg_left hεK_le (by positivity)
      linarith
    exact hcomb.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hmain)
  -- For every t ≥ 0, prove 1 - exp(-ε c₀) ≤ P(ξ_t ≠ ∅) via finite-ball approximation
  have hsurv_ge (t : ℝ) (ht : 0 ≤ t) :
      1 - Real.exp (-ε * c₀) ≤
        (contactGraphicalMeasure (RegularTreeBranch k)).real
          {ω | ((canonicalHarrisEnv rate ω).infectedSet T rate {.base} t).Nonempty} := by
    have hball (R : ℕ) :
        1 - Real.exp (-ε * c₀) -
          (rate * ((k + 1 : ℕ) : ℝ) * Real.exp (rate * ((k + 1 : ℕ) : ℝ) * 2 * t) * t) *
            (1 / 2 : ℝ) ^ R ≤
        (contactGraphicalMeasure (RegularTreeBranch k)).real
          {ω | ((canonicalHarrisEnv rate ω).infectedSet T rate {.base} t).Nonempty} := by
      let B := treeClosedBall k .base R
      let BS : Set (RegularTreeBranch k) := B
      let H := T.induce BS
      let oR : ↥BS :=
        ⟨RegularTreeBranch.base, Finset.mem_coe.mpr (base_mem_treeClosedBall k R)⟩
      let gR : Finset ↥BS → ℝ := fun η ↦ g (liftBall k R η)
      let BR : ℝ := rate * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R
      have hBR_nn : 0 ≤ BR := by positivity
      have hgen_le (η : Finset ↥BS) :
          contactGenerator H rate gR η ≤ BR * radialObs k R 2 η := by
        rw [contactGenerator_liftBall_eq_treeInfGen_sub k R hr.le g η]
        have h1 := hg_inf (liftBall k R η)
        have hbdry :
            -(∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
              ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
                (g (insert v (liftBall k R η)) - g (liftBall k R η))) ≤
            ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R * radialObs k R 2 η := by
          rw [← Finset.sum_neg_distrib]
          have hstep : ∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
              -(∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
                (g (insert v (liftBall k R η)) - g (liftBall k R η))) ≤
              ∑ u ∈ (liftBall k R η).filter (fun x ↦ T.dist .base x = R),
                ((k + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ R * (2 : ℝ) ^ T.dist .base u) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hdR : T.dist .base u = R := (Finset.mem_filter.mp hu).2
            have hone : (1 / 2 : ℝ) ^ R * (2 : ℝ) ^ T.dist .base u = 1 := by
              rw [hdR, ← mul_pow]; norm_num
            rw [hone, mul_one, ← Finset.sum_neg_distrib]
            have hle1 : ∑ v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B),
                -(g (insert v (liftBall k R η)) - g (liftBall k R η)) ≤
                ∑ _v ∈ (T.neighborFinset u).filter (fun y ↦ y ∉ B), (1 : ℝ) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hg1 : 0 ≤ g (insert v (liftBall k R η)) := Real.exp_nonneg _
              have hg2 : g (liftBall k R η) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hE_nn (liftBall k R η)])
              linarith
            refine hle1.trans ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            have hle := Finset.card_filter_le (T.neighborFinset u) (fun y ↦ y ∉ B)
            have hdeg : T.degree u = k + 1 := degree_regularTreeGraph (k + 1) u
            rw [T.card_neighborFinset_eq_degree, hdeg] at hle
            exact_mod_cast hle
          refine hstep.trans ?_
          simp_rw [← mul_assoc, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun x ↦ T.dist .base x = R) (liftBall k R η))
            (f := fun x ↦ (2 : ℝ) ^ T.dist .base x)
            (fun x _ _ ↦ pow_nonneg (by norm_num) _)
          refine hsub.trans ?_
          dsimp only [liftBall, radialObs]
          rw [Finset.sum_map]
          exact le_rfl
        have h2 := mul_le_mul_of_nonneg_left hbdry hr.le
        dsimp only [BR]
        linarith
      -- Linear Grönwall bound via Φ(s) = v(s) - K'_R * s
      let K'_R : ℝ := BR * Real.exp (rate * ((k + 1 : ℕ) : ℝ) * 2 * t)
      let v : ℝ → ℝ := fun s ↦ contactSemigroup H rate s gR {oR}
      let Φ : ℝ → ℝ := fun s ↦ v s - K'_R * s
      have hv_deriv (s : ℝ) :
          HasDerivAt v (contactSemigroup H rate s (contactGenerator H rate gR) {oR}) s :=
        hasDerivAt_jumpSemigroup_backward (contactJumpRate H rate) gR {oR} s
      have hΦ_deriv (s : ℝ) : HasDerivAt Φ
          (contactSemigroup H rate s (contactGenerator H rate gR) {oR} - K'_R) s := by
        have hlin : HasDerivAt (fun r ↦ K'_R * r) K'_R s := by
          simpa using (hasDerivAt_id' s).const_mul K'_R
        exact (hv_deriv s).fun_sub hlin
      have hanti : AntitoneOn Φ (Set.Icc 0 t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
          (continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).continuousAt).continuousOn
          (Differentiable.differentiableOn fun s ↦ (hΦ_deriv s).differentiableAt) fun s hs ↦ ?_
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hst : s ≤ t := (interior_subset hs).2
        have h1 := contactSemigroup_mono_fun H rate hs0
          (g := BR • radialObs k R 2) hgen_le {oR}
        rw [contactSemigroup_def, contactSemigroup_def, map_smul, Pi.smul_apply, smul_eq_mul,
          ← contactSemigroup_def, ← contactSemigroup_def] at h1
        have hrad := contactSemigroup_radialObs_le k R hr.le (by norm_num : (1 : ℝ) ≤ 2) hs0
        have hexp_le : Real.exp (rate * ((k + 1 : ℕ) : ℝ) * 2 * s) ≤
            Real.exp (rate * ((k + 1 : ℕ) : ℝ) * 2 * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst (by positivity))
        have h2 := mul_le_mul_of_nonneg_left (hrad.trans hexp_le) hBR_nn
        rw [(hΦ_deriv s).deriv]
        dsimp only [K'_R]
        linarith
      have hΦ_le : Φ t ≤ Φ 0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      have hv0 : v 0 = Real.exp (-ε * E {.base}) := by
        simp [v, gR, g, oR, liftBall]
      have hv_le : v t ≤ Real.exp (-ε * c₀) + K'_R * t := by
        dsimp only [Φ] at hΦ_le
        rw [mul_zero, sub_zero, hv0] at hΦ_le
        have hex : Real.exp (-ε * E {.base}) ≤ Real.exp (-ε * c₀) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      -- 1 - contactSurvObs ≤ gR pointwise
      have h1sub_le (η : Finset ↥BS) : (1 : ℝ) - contactSurvObs η ≤ gR η := by
        by_cases hemp : η = ∅
        · subst hemp
          rw [contactSurvObs_empty]
          simp [gR, g, liftBall, hE_empty]
        · have hne : η.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          rw [contactSurvObs_of_nonempty hne, sub_self]
          exact Real.exp_nonneg _
      have hsemi_le : 1 - contactSemigroup H rate t contactSurvObs {oR} ≤ v t := by
        have h := contactSemigroup_mono_fun H rate ht
          (f := (fun _ ↦ (1 : ℝ)) - contactSurvObs) (g := gR) h1sub_le {oR}
        rw [contactSemigroup_def, map_sub, Pi.sub_apply, ← contactSemigroup_def,
          ← contactSemigroup_def, contactSemigroup_const] at h
        exact h
      have hball_le := contactSemigroup_ball_surv_le (k := k) R (rate := rate) ht
      have hK't_eq : K'_R * t =
          (rate * ((k + 1 : ℕ) : ℝ) * Real.exp (rate * ((k + 1 : ℕ) : ℝ) * 2 * t) * t) *
            (1 / 2 : ℝ) ^ R := by
        dsimp only [K'_R, BR]; ring
      linarith
    have hhalf : Tendsto (fun R : ℕ ↦ (1 / 2 : ℝ) ^ R) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have htend : Tendsto (fun R : ℕ ↦
        1 - Real.exp (-ε * c₀) -
          (rate * ((k + 1 : ℕ) : ℝ) * Real.exp (rate * ((k + 1 : ℕ) : ℝ) * 2 * t) * t) *
            (1 / 2 : ℝ) ^ R)
        atTop (𝓝 (1 - Real.exp (-ε * c₀))) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hhalf.const_mul _)
    exact le_of_tendsto htend (Eventually.of_forall hball)
  -- Take t = n → ∞ to get contactThetaVert T rate .base ≥ 1 - exp(-ε c₀) > 0
  have htheta_pos : 0 < contactThetaVert T rate .base := by
    rw [← contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    let Surv (n : ℕ) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
      {ω | ((canonicalHarrisEnv rate ω).infectedSet T rate {.base} (n : ℝ)).Nonempty}
    have hSurv_meas (n : ℕ) : MeasurableSet (Surv n) :=
      measurableSet_nonempty_infectedSet T rate {.base} measurable_const
    have hSurv_anti : Antitone Surv := fun n₁ n₂ hn ω ⟨x, u, hu, hp⟩ ↦ by
      obtain ⟨w, hp1, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid
        (Nat.cast_nonneg n₁) (Nat.cast_le.mpr hn)).mp hp
      exact ⟨w, u, hu, hp1⟩
    have hSurv_eq : globalSurvivalEvent T rate {.base} = ⋂ n : ℕ, Surv n := by
      ext ω
      simp only [mem_globalSurvivalEvent_iff, Set.mem_iInter, Surv, mem_ofPred_eq]
      constructor
      · intro h n; exact h (n : ℝ) (Nat.cast_nonneg n)
      · intro h t ht
        obtain ⟨n, hn⟩ := exists_nat_gt t
        obtain ⟨x, u, hu, hp⟩ := h n
        obtain ⟨w, hp1, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht hn.le).mp hp
        exact ⟨w, u, hu, hp1⟩
    have htend :
        Tendsto (fun n : ℕ ↦ (contactGraphicalMeasure (RegularTreeBranch k)).real (Surv n))
          atTop (𝓝 ((contactGraphicalMeasure (RegularTreeBranch k)).real
            (globalSurvivalEvent T rate {.base}))) := by
      rw [hSurv_eq, measureReal_def]
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (tendsto_measure_iInter_atTop (fun n ↦ (hSurv_meas n).nullMeasurableSet)
          hSurv_anti ⟨0, measure_ne_top _ _⟩)
    have hge : 1 - Real.exp (-ε * c₀) ≤ (contactGraphicalMeasure (RegularTreeBranch k)).real
        (globalSurvivalEvent T rate {.base}) :=
      ge_of_tendsto htend (Eventually.of_forall fun n ↦ hsurv_ge (n : ℝ) (Nat.cast_nonneg n))
    have hpos_c : 0 < 1 - Real.exp (-ε * c₀) := by
      have : Real.exp (-ε * c₀) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    linarith
  exact sInf_le ⟨rate, ⟨hr.le, htheta_pos⟩, rfl⟩

end DriftCriteria

/-! ### Elementary strict separation for $k \ge 6$ -/

section LargeDegreeSeparation

/-- **Elementary strict separation for $k \ge 6$**: on `regularTreeBranchGraph k` ($k \ge 6$),
$\lambda_c^{(1)} \le \lambda_1 < \lambda_2 \le \lambda_c^{(2)}$ via the cardinality functional
$E(A) = |A|$ and the horocycle-weighted functional $F(A) = \sum_{x \in A} k^{-\ell(x)/2}$ between
$1/(k - 1)$ and $1/(2\sqrt{k})$. -/
theorem contactCritRate_lt_contactStrongCritRate_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    contactCritRate (regularTreeBranchGraph k) .base <
      contactStrongCritRate (regularTreeBranchGraph k) .base := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hksub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  -- 2 * √k < k - 1 since (k - 1)^2 - 4k = k^2 - 6k + 1 ≥ 1 > 0
  have h2sq_lt : 2 * Real.sqrt (k : ℝ) < (k : ℝ) - 1 := by
    have hsq_lt : (2 * Real.sqrt (k : ℝ)) ^ 2 < ((k : ℝ) - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk_pos.le]
      nlinarith
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  let a : ℝ := 1 / ((k : ℝ) - 1)
  let b : ℝ := 1 / (2 * Real.sqrt (k : ℝ))
  have ha_pos : 0 < a := div_pos zero_lt_one hksub
  have hab : a < b := by
    dsimp only [a, b]
    exact one_div_lt_one_div_of_lt (by positivity) h2sq_lt
  let l1 : ℝ := (2 * a + b) / 3
  let l2 : ℝ := (a + 2 * b) / 3
  have hl1_pos : 0 < l1 := by dsimp only [l1]; linarith
  have hl1_gt_a : a < l1 := by dsimp only [l1]; linarith
  have hl1_lt_l2 : l1 < l2 := by dsimp only [l1, l2]; linarith
  have hl2_pos : 0 < l2 := hl1_pos.trans hl1_lt_l2
  have hl2_lt_b : l2 < b := by dsimp only [l2]; linarith
  -- Lower bound: λ₁ ≤ l1 via E(A) = |A|
  have hcrit_le : contactCritRate (regularTreeBranchGraph k) .base ≤ ENNReal.ofReal l1 := by
    let δ₁ : ℝ := l1 * ((k : ℝ) - 1) - 1
    have hδ₁_pos : 0 < δ₁ := by
      have h1 : 1 < l1 * ((k : ℝ) - 1) := by
        have := (div_lt_iff₀ hksub).mp hl1_gt_a
        linarith
      dsimp only [δ₁]; linarith
    refine contactCritRate_le_of_treeInfGen_ge (k := k) hl1_pos hδ₁_pos zero_lt_one zero_le_one
      (fun A ↦ (A.card : ℝ)) (by simp) (fun _ ↦ Nat.cast_nonneg _) (by simp) ?_ ?_ ?_
    · intro A u
      by_cases hu : u ∈ A
      · have hcard : (A.erase u).card + 1 = A.card := Finset.card_erase_add_one hu
        have : ((A.erase u).card : ℝ) - (A.card : ℝ) = -1 := by
          have : ((A.erase u).card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hcard
          linarith
        rw [this]; norm_num
      · rw [Finset.erase_eq_of_notMem hu, sub_self, abs_zero]; norm_num
    · intro A v
      by_cases hv : v ∈ A
      · rw [Finset.insert_eq_of_mem hv, sub_self, abs_zero]; norm_num
      · rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
        norm_num
    · intro A
      let T := regularTreeBranchGraph k
      dsimp only [treeInfGen]
      have hrec : ∑ u ∈ A, (((A.erase u).card : ℝ) - (A.card : ℝ)) = -(A.card : ℝ) := by
        have hterm (u : RegularTreeBranch k) (hu : u ∈ A) :
            (((A.erase u).card : ℝ) - (A.card : ℝ)) = -1 := by
          have hcard : (A.erase u).card + 1 = A.card := Finset.card_erase_add_one hu
          have : ((A.erase u).card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hcard
          linarith
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      have harr : ∑ u ∈ A, ∑ v ∈ T.neighborFinset u,
            (((insert v A).card : ℝ) - (A.card : ℝ)) ≥ ((k : ℝ) - 1) * (A.card : ℝ) := by
        have hinner (u : RegularTreeBranch k) :
            ∑ v ∈ T.neighborFinset u, (((insert v A).card : ℝ) - (A.card : ℝ)) =
              ((k + 1 : ℕ) : ℝ) - ((T.neighborFinset u ∩ A).card : ℝ) := by
          have hterm (v : RegularTreeBranch k) :
              (((insert v A).card : ℝ) - (A.card : ℝ)) = if v ∈ A then 0 else 1 := by
            by_cases hv : v ∈ A
            · simp [Finset.insert_eq_of_mem hv, hv]
            · simp [Finset.card_insert_of_notMem hv, hv]
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          have hpart := (T.neighborFinset u).card_filter_add_card_filter_not (fun v ↦ v ∈ A)
          have h1 : (T.neighborFinset u).filter (fun v ↦ v ∈ A) = T.neighborFinset u ∩ A := by
            ext v; simp
          have hdeg : T.degree u = k + 1 := degree_regularTreeGraph (k + 1) u
          rw [h1, T.card_neighborFinset_eq_degree, hdeg] at hpart
          have hpartR : ((T.neighborFinset u ∩ A).card : ℝ) +
              (((T.neighborFinset u).filter (fun v ↦ v ∉ A)).card : ℝ) =
                ((k + 1 : ℕ) : ℝ) := by
            exact_mod_cast hpart
          linarith
        simp_rw [hinner]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum,
          sum_card_neighbor_inter_eq_two_mul_parent hk1 A]
        have hpar_le :
            ((A.filter fun u ↦ treeHorParent hk1 u ∈ A).card : ℝ) ≤ (A.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le A _
        push_cast
        nlinarith
      rw [hrec]
      dsimp only [δ₁]
      nlinarith
  -- Upper bound: λ₂ ≥ l2 via F(A) = ∑ x ∈ A, (1 / √k)^{ℓ(x)}
  have hle_strong :
      ENNReal.ofReal l2 ≤ contactStrongCritRate (regularTreeBranchGraph k) .base := by
    let r : ℝ := 1 / Real.sqrt (k : ℝ)
    have hr0 : 0 < r := by dsimp only [r]; positivity
    have hr1 : r ≤ 1 := by
      dsimp only [r]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      exact (div_le_one hsq_pos).mpr hsq1
    let δ₂ : ℝ := 1 - l2 * (2 * Real.sqrt (k : ℝ))
    have hδ₂_pos : 0 < δ₂ := by
      have h1 : l2 * (2 * Real.sqrt (k : ℝ)) < 1 :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (k : ℝ))).mp hl2_lt_b
      dsimp only [δ₂]; linarith
    let F : Finset (RegularTreeBranch k) → ℝ := fun A ↦ ∑ x ∈ A, r ^ treeHorHeight x
    refine le_contactStrongCritRate_of_treeInfGen_le hk2 hl2_pos hr0 hr1 hδ₂_pos zero_lt_one
      (inv_nonneg.mpr hr0.le) F
      (fun A ↦ Finset.sum_nonneg fun _ _ ↦ zpow_nonneg hr0.le _)
      (fun A hbase ↦ ?_) (fun A u v _ hadj ↦ ?_) (fun A ↦ ?_)
    · have h1 := Finset.single_le_sum (f := fun x ↦ r ^ treeHorHeight x)
        (fun _ _ ↦ zpow_nonneg hr0.le _) hbase
      simpa only [treeHorHeight_base, zpow_zero] using h1
    · by_cases hv : v ∈ A
      · rw [Finset.insert_eq_of_mem hv, sub_self, abs_zero]
        exact mul_nonneg (inv_nonneg.mpr hr0.le) (zpow_nonneg hr0.le _)
      · dsimp only [F]
        rw [Finset.sum_insert hv, add_sub_cancel_right, abs_of_nonneg (zpow_nonneg hr0.le _)]
        have hdiff := abs_sub_treeHorHeight_of_adj hk1 hadj
        have hge : treeHorHeight u - 1 ≤ treeHorHeight v := by linarith [(abs_le.mp hdiff.le).1]
        calc
          r ^ treeHorHeight v ≤ r ^ (treeHorHeight u - 1) :=
            zpow_le_zpow_right_of_le_one₀ hr0 hr1 hge
          _ = r⁻¹ * r ^ treeHorHeight u := by
            rw [zpow_sub₀ hr0.ne', zpow_one, div_eq_inv_mul]
    · let T := regularTreeBranchGraph k
      dsimp only [treeInfGen]
      have hrec : ∑ u ∈ A, (F (A.erase u) - F A) = -F A := by
        have hterm (u : RegularTreeBranch k) (hu : u ∈ A) :
            F (A.erase u) - F A = -(r ^ treeHorHeight u) := by
          dsimp only [F]
          linarith [Finset.add_sum_erase A (fun x ↦ r ^ treeHorHeight x) hu]
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      have harr : ∑ u ∈ A, ∑ v ∈ T.neighborFinset u, (F (insert v A) - F A) ≤
          (2 * Real.sqrt (k : ℝ)) * F A := by
        have hinner (u : RegularTreeBranch k) :
            ∑ v ∈ T.neighborFinset u, (F (insert v A) - F A) ≤
              (2 * Real.sqrt (k : ℝ)) * r ^ treeHorHeight u := by
          have hterm (v : RegularTreeBranch k) : F (insert v A) - F A ≤ r ^ treeHorHeight v := by
            by_cases hv : v ∈ A
            · rw [Finset.insert_eq_of_mem hv, sub_self]; exact zpow_nonneg hr0.le _
            · dsimp only [F]; rw [Finset.sum_insert hv, add_sub_cancel_right]
          refine (Finset.sum_le_sum fun v _ ↦ hterm v).trans ?_
          rw [neighborFinset_regularTreeBranchGraph_eq_hor hk1 u]
          have hnot : treeHorParent hk1 u ∉ Finset.univ.image (treeHorChild u) := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro c hc; exact treeHorParent_ne_treeHorChild hk1 u c hc.symm
          rw [Finset.sum_insert hnot,
            Finset.sum_image (fun c₁ _ c₂ _ h ↦ injective_treeHorChild u h)]
          simp only [treeHorHeight_treeHorParent, treeHorHeight_treeHorChild, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [zpow_sub₀ hr0.ne', zpow_one, zpow_add₀ hr0.ne', zpow_one]
          have hfac : r ^ treeHorHeight u / r + (k : ℝ) * (r ^ treeHorHeight u * r) =
              (r⁻¹ + (k : ℝ) * r) * r ^ treeHorHeight u := by ring
          rw [hfac]
          have h2sq : r⁻¹ + (k : ℝ) * r = 2 * Real.sqrt (k : ℝ) := by
            dsimp only [r]
            field_simp [hsq_pos.ne']
            rw [Real.sq_sqrt hk_pos.le]
            ring
          rw [h2sq]
        refine (Finset.sum_le_sum fun u _ ↦ hinner u).trans ?_
        rw [← Finset.mul_sum]
      rw [hrec]
      have h2 := mul_le_mul_of_nonneg_left harr hl2_pos.le
      dsimp only [δ₂]
      linarith
  exact lt_of_le_of_lt hcrit_le (lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff hl2_pos).mpr hl1_lt_l2) hle_strong)

end LargeDegreeSeparation

end ProbabilityTheory
