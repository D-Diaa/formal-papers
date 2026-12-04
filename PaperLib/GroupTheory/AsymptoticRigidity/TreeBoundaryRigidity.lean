module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryAverage
public import PaperLib.GroupTheory.AsymptoticRigidity.TreeQuotientMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Boundary Sigma-Algebra Dichotomy and Stationary Hahn Rigidity (`TreeBoundaryRigidity`)

Pure-proofs under standard Lean axioms of the two core measure-theoretic rigidity theorems for the
Burger--Mozes
Factor Theorem on `AltTreeGroup X` (`3 ≤ |X|`):

1. **Boundary sigma-algebra dichotomy (`boundary_sigmaAlgebra_dichotomy`)**: every
   `AltTreeGroup X`-invariant Borel sub-sigma-algebra of `TreeBoundary X` containing all
   `visualMeasure X`-null Borel sets is either trivial or the full Borel sigma-algebra.
2. **Stationary measure & Hahn rigidity (`stationaryMeasure`, `hahn_rigidity`)**:
   `visualMeasure X` is the unique `stationaryMeasure X x₀`-stationary probability measure on
   `TreeBoundary X`, and no bounded non-constant stationary probability density exists on any
   ergodic quasi-measure-preserving `AltTreeGroup X`-probability space.
-/

@[expose] public section

open SimpleGraph Topology Filter MeasureTheory
open scoped ENNReal NNReal

namespace Group.BurgerMozes.TreeBoundary

/-! ### 3. Boundary Sigma-Algebra Dichotomy -/

section SigmaAlgebraDichotomy

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma condProb_avg_children (hX : 3 ≤ Fintype.card X) {A : Set (TreeBoundary X)}
    (hA : MeasurableSet A) (u : FreeGroup X) :
    ∑ w ∈ children u, condProb A w = ((children u).card : ℝ) * condProb A u := by
  have hX1 : 1 ≤ Fintype.card X := by omega
  have _ := isProbabilityMeasure_visualMeasure hX1
  let μ := visualMeasure X
  have hdisj : (children u : Set (FreeGroup X)).PairwiseDisjoint cyl := fun w₁ hw₁ w₂ hw₂ hne ↦
    cyl_disjoint_of_norm_eq
      ((mem_children_iff.mp hw₁).1.trans (mem_children_iff.mp hw₂).1.symm) hne
  have hcov : A ∩ cyl u = ⋃ w ∈ children u, (A ∩ cyl w) := by
    rw [cyl_eq_biUnion_children u, Set.inter_iUnion₂]
  have hdisjA : (children u : Set (FreeGroup X)).PairwiseDisjoint (fun w ↦ A ∩ cyl w) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦
      (hdisj hw₁ hw₂ hne).mono Set.inter_subset_right Set.inter_subset_right
  have hmeas_sum : μ (A ∩ cyl u) = ∑ w ∈ children u, μ (A ∩ cyl w) := by
    rw [hcov, measure_biUnion_finset hdisjA (fun w _ ↦ hA.inter (measurableSet_cyl w))]
  have hmeas_cyl : ∀ w ∈ children u,
      (μ (cyl u)).toReal = ((children u).card : ℝ) * (μ (cyl w)).toReal := fun w hw ↦ by
    have hcov_u : μ (cyl u) = ∑ w' ∈ children u, μ (cyl w') := by
      rw [cyl_eq_biUnion_children u, measure_biUnion_finset hdisj (fun w' _ ↦ measurableSet_cyl w')]
    have heq_w : ∀ w' ∈ children u, μ (cyl w') = μ (cyl w) := fun w' hw' ↦ by
      rw [visualMeasure_cyl hX1 (ne_one_of_mem_children hw'),
        visualMeasure_cyl hX1 (ne_one_of_mem_children hw),
        (mem_children_iff.mp hw').1, (mem_children_iff.mp hw).1]
    rw [hcov_u, Finset.sum_congr rfl heq_w, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hne : (children u).Nonempty := by
    have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨ξ, hξ⟩ := cyl_nonempty u
    rw [cyl_eq_biUnion_children u] at hξ
    rcases Set.mem_iUnion₂.mp hξ with ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  obtain ⟨w₀, hw₀⟩ := hne
  have hpos_w₀ : 0 < (μ (cyl w₀)).toReal := visualMeasure_cyl_toReal_pos hX1 w₀
  have hcard_pos : (0 : ℝ) < ((children u).card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos ⟨w₀, hw₀⟩
  have hterm : ∀ w ∈ children u,
      condProb A w = (μ (A ∩ cyl w)).toReal / (μ (cyl w₀)).toReal := fun w hw ↦ by
    rw [condProb_def]
    have heq : μ (cyl w) = μ (cyl w₀) := by
      rw [visualMeasure_cyl hX1 (ne_one_of_mem_children hw),
        visualMeasure_cyl hX1 (ne_one_of_mem_children hw₀),
        (mem_children_iff.mp hw).1, (mem_children_iff.mp hw₀).1]
    rw [heq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    ← ENNReal.toReal_sum (fun w _ ↦ measure_ne_top μ _), ← hmeas_sum]
  rw [condProb_def, hmeas_cyl w₀ hw₀]
  field_simp [ne_of_gt hpos_w₀, ne_of_gt hcard_pos]
  rfl

omit [Fintype X] in
private lemma toWord_parent_eq_take {u : FreeGroup X} (hu : u ≠ 1) :
    (parent u).toWord = u.toWord.take (FreeGroup.norm u - 1) := by
  have h2 : u⁻¹.toWord = parentStep u hu :: (parent u)⁻¹.toWord :=
    toWord_inv_parent_cons hu
  have hinv : ∀ w : FreeGroup X, w.toWord = (w⁻¹.toWord).reverse.map invLetter := fun w ↦ by
    have h := FreeGroup.toWord_inv (x := w⁻¹)
    rw [inv_inv] at h
    rw [h]
    simp [FreeGroup.invRev]
  rw [hinv u, h2, List.reverse_cons, List.map_append, ← hinv (parent u)]
  have hnp := norm_parent_add_one hu
  have hlen : (parent u).toWord.length = FreeGroup.norm u - 1 := by
    change FreeGroup.norm (parent u) = _; omega
  rw [← hlen, List.take_left]

omit [Fintype X] in
private lemma toWord_parent_iter_eq_take :
    ∀ (k : ℕ) (u : FreeGroup X), k ≤ FreeGroup.norm u →
      (parent^[k] u).toWord = u.toWord.take (FreeGroup.norm u - k)
  | 0, u, _ => by simp [FreeGroup.norm]
  | k + 1, u, hk => by
    have hu1 : u ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hk; omega
    have hnp := norm_parent_add_one hu1
    rw [Function.iterate_succ_apply, toWord_parent_iter_eq_take k (parent u) (by omega),
      toWord_parent_eq_take hu1, List.take_take, min_eq_left (by omega)]
    congr 1
    omega

lemma hypShift_inv_preimage_cyl_pow (x₀ : X) {r : ℕ} (hr : 1 ≤ r) :
    (fun ξ : TreeBoundary X ↦ (AltTreeGroup.hypShift x₀)⁻¹ • ξ) ⁻¹'
      cyl ((FreeGroup.of x₀) ^ r) = cyl ((FreeGroup.of x₀) ^ (r + 2)) := by
  let a := AltTreeGroup.hypShift x₀
  have ha1 : FreeGroup.norm (a 1) = 2 := by
    have h1 := AltTreeGroup.hypShift_pow_apply x₀ 1 1
    rw [pow_one, mul_one, show (2 : ℤ) * (1 : ℕ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast] at h1
    change FreeGroup.norm (a 1) = 2
    rw [h1, AltTreeGroup.norm_of_pow]
  have ha_app : ∀ u : FreeGroup X, a u = (FreeGroup.of x₀) ^ 2 * u := fun u ↦ by
    have h1 := AltTreeGroup.hypShift_pow_apply x₀ 1 u
    rw [pow_one, show (2 : ℤ) * (1 : ℕ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast] at h1
    exact h1
  have hainv_pow : a⁻¹ ((FreeGroup.of x₀) ^ (r + 2)) = (FreeGroup.of x₀) ^ r := by
    apply a.toIso.injective
    rw [a.apply_inv_apply, ha_app, ← pow_add, add_comm]
  ext ξ
  simp only [Set.mem_preimage]
  constructor
  · intro hη
    let η := a⁻¹ • ξ
    have hξ_eq : ξ = a • η := (smul_inv_smul a ξ).symm
    have hη_mem : η ∈ cyl ((FreeGroup.of x₀) ^ r) := hη
    rw [mem_cyl_iff, AltTreeGroup.norm_of_pow] at hη_mem
    let m := r + 2
    let v := ray η m
    have hpar_v : parent^[2] v = (FreeGroup.of x₀) ^ r := by
      have h := parent_iter_ray η 2 r
      rwa [hη_mem] at h
    have hv_take : v.toWord.take r = List.replicate r (x₀, true) := by
      have h1 := toWord_parent_iter_eq_take 2 v (by rw [norm_ray]; omega)
      rw [hpar_v, norm_ray, show m - 2 = r by omega, AltTreeGroup.toWord_of_pow] at h1
      exact h1.symm
    have hv_head : ∃ tl, v.toWord = (x₀, true) :: tl := by
      cases hw : v.toWord with
      | nil =>
        rw [hw, List.take_nil] at hv_take
        have hlen := congrArg List.length hv_take
        simp at hlen
        omega
      | cons hd tl =>
        refine ⟨tl, ?_⟩
        have h0 := congrArg (fun l : List (X × Bool) ↦ l[0]?) hv_take
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [hw, List.take_succ_cons] at h0
        simp only [List.replicate_succ, List.getElem?_cons_zero, Option.some.injEq] at h0
        rw [h0]
    rcases hv_head with ⟨tl, htl⟩
    have hword_av : (a v).toWord = (x₀, true) :: (x₀, true) :: v.toWord := by
      rw [ha_app, pow_two, mul_assoc]
      have h1 : FreeGroup.of x₀ * v = signedGen (x₀, true) * v := rfl
      have hstep1 : (FreeGroup.of x₀ * v).toWord = (x₀, true) :: v.toWord := by
        rw [h1, toWord_signedGen_mul, htl]
        simp
      have h2 : FreeGroup.of x₀ * (FreeGroup.of x₀ * v) =
          signedGen (x₀, true) * (FreeGroup.of x₀ * v) := rfl
      rw [h2, toWord_signedGen_mul, hstep1]
      simp
    have hnorm_av : FreeGroup.norm (a v) = r + 4 := by
      change (a v).toWord.length = r + 4
      rw [hword_av]
      have hv_len : v.toWord.length = r + 2 := norm_ray η m
      simp [hv_len]
    have hray_av := ray_smul_map_ray a η (m := m) (by omega)
    rw [hnorm_av] at hray_av
    rw [hξ_eq, mem_cyl_iff, AltTreeGroup.norm_of_pow]
    have hpar_av := parent_iter_ray (a • η) 2 (r + 2)
    rw [hray_av] at hpar_av
    rw [← hpar_av]
    apply FreeGroup.toWord_injective
    rw [toWord_parent_iter_eq_take 2 (a v) (by omega), hnorm_av, show r + 4 - 2 = r + 2 by omega,
      hword_av, AltTreeGroup.toWord_of_pow, List.take_succ_cons, List.take_succ_cons, hv_take]
    simp [List.replicate_succ]
  · intro hξ
    have hmem := smul_mem_cyl_of_le a⁻¹ (u := (FreeGroup.of x₀) ^ (r + 2))
      (by rw [norm_inv_one, ha1, AltTreeGroup.norm_of_pow]; omega) hξ
    rwa [hainv_pow] at hmem

/-- **Boundary Sigma-Algebra Dichotomy**: Every `AltTreeGroup X`-invariant Borel sub-sigma-algebra
`ℱ` of `TreeBoundary X` containing all `visualMeasure X`-null Borel sets is either trivial modulo
`visualMeasure X` or equals the full Borel sigma-algebra. -/
theorem boundary_sigmaAlgebra_dichotomy (hX : 3 ≤ Fintype.card X) (x₀ : X)
    {ℱ : MeasurableSpace (TreeBoundary X)}
    (hℱ_le : ℱ ≤ instMeasurableSpaceTreeBoundary)
    (hℱ_inv : ∀ (g : AltTreeGroup X) (A : Set (TreeBoundary X)),
      MeasurableSet[ℱ] A → MeasurableSet[ℱ] ((fun ξ ↦ g • ξ) ⁻¹' A))
    (hℱ_null : ∀ N : Set (TreeBoundary X),
      MeasurableSet[instMeasurableSpaceTreeBoundary] N →
        visualMeasure X N = 0 → MeasurableSet[ℱ] N) :
    (∀ A : Set (TreeBoundary X), MeasurableSet[ℱ] A →
      visualMeasure X A = 0 ∨ visualMeasure X Aᶜ = 0) ∨
    ℱ = instMeasurableSpaceTreeBoundary := by
  have hX1 : 1 ≤ Fintype.card X := by omega
  have _ := isProbabilityMeasure_visualMeasure hX1
  let μ := visualMeasure X
  by_cases htriv : ∀ A : Set (TreeBoundary X), MeasurableSet[ℱ] A → μ A = 0 ∨ μ Aᶜ = 0
  · exact Or.inl htriv
  · right
    push Not at htriv
    obtain ⟨A, hA_ℱ, hA_pos, hAc_pos⟩ := htriv
    have hA_borel : MeasurableSet[instMeasurableSpaceTreeBoundary] A := hℱ_le A hA_ℱ
    -- Step 1: Find a vertex `u` where `condProb A` is nonconstant on `children u`.
    have hex_nonconst : ∃ u : FreeGroup X, ∃ w ∈ children u, condProb A w ≠ condProb A u := by
      by_contra hall
      push Not at hall
      have hconst : ∀ v : FreeGroup X, condProb A v = (μ A).toReal := by
        intro v
        induction hn : FreeGroup.norm v generalizing v with
        | zero =>
          have hv : v = 1 := FreeGroup.norm_eq_zero.mp hn
          subst hv
          rw [condProb_def]
          simp [cyl_one, μ]
        | succ k ih =>
          have hv1 : v ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hn; omega
          have hnp := norm_parent_add_one hv1
          have hv_ch : v ∈ children (parent v) := mem_children_iff.mpr ⟨by omega, rfl⟩
          rw [hall (parent v) v hv_ch]
          exact ih (parent v) (by omega)
      have hmeas_eq : μ.restrict A = μ A • μ := by
        refine ext_of_generate_finite (Set.range (cyl (X := X))) borel_eq_generateFrom_cyl
          isPiSystem_cyl ?_ ?_
        · rintro _ ⟨v, rfl⟩
          rw [Measure.restrict_apply (measurableSet_cyl v), smul_apply, smul_eq_mul, Set.inter_comm]
          have hcv := hconst v
          rw [condProb_def] at hcv
          have hpos := visualMeasure_cyl_toReal_pos hX1 v
          have hmul : (μ (A ∩ cyl v)).toReal = (μ A).toReal * (μ (cyl v)).toReal := by
            rw [← hcv, div_mul_cancel₀ _ (ne_of_gt hpos)]
          have hne_top1 : μ (A ∩ cyl v) ≠ ∞ := measure_ne_top μ _
          have hne_top2 : μ A * μ (cyl v) ≠ ∞ :=
            ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
          rw [← ENNReal.ofReal_toReal hne_top1, ← ENNReal.ofReal_toReal hne_top2,
            ENNReal.toReal_mul, hmul]
        · simp [smul_apply, smul_eq_mul]
      have hA_sq : μ A = μ A * μ A := by
        have h := congrArg
          (fun ν : @Measure (TreeBoundary X) instMeasurableSpaceTreeBoundary ↦ ν A) hmeas_eq
        simpa [Measure.restrict_apply hA_borel, smul_apply, smul_eq_mul] using h
      have hr : (μ A).toReal = (μ A).toReal * (μ A).toReal := by
        have := congrArg ENNReal.toReal hA_sq
        rwa [ENNReal.toReal_mul] at this
      have h01 : (μ A).toReal = 0 ∨ (μ A).toReal = 1 := by
        have : (μ A).toReal * ((μ A).toReal - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      rcases h01 with h0 | h1
      · exact hA_pos ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ _))
      · have hA1 : μ A = 1 := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), h1, ENNReal.ofReal_one]
        have hcomp : μ A + μ Aᶜ = 1 := by
          rw [measure_add_measure_compl hA_borel, measure_univ]
        rw [hA1] at hcomp
        have h0 : μ Aᶜ = 0 := by
          have := ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (hcomp.trans (add_zero 1).symm)
          exact this
        exact hAc_pos h0
    -- Step 2: Obtain a nonempty proper subset `J ⊂ children u` with `⋃ w ∈ J, cyl w` in `ℱ`.
    obtain ⟨u, w₁, hw₁, hw₁_ne⟩ := hex_nonconst
    have hch_ne : (children u).Nonempty := ⟨w₁, hw₁⟩
    obtain ⟨w_max, hw_max, hmax⟩ := Finset.exists_max_image (children u) (condProb A) hch_ne
    let M := condProb A w_max
    let J := (children u).filter (fun w ↦ condProb A w = M)
    have hM_gt : condProb A u < M := by
      by_contra hle
      push Not at hle
      have hsum_le : ∑ w ∈ children u, condProb A w ≤ ((children u).card : ℝ) * condProb A u := by
        calc ∑ w ∈ children u, condProb A w
            ≤ ∑ _w ∈ children u, condProb A u :=
              Finset.sum_le_sum fun w hw ↦ (hmax w hw).trans hle
          _ = ((children u).card : ℝ) * condProb A u := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have heq_all : ∀ w ∈ children u, condProb A w = condProb A u := by
        intro w hw
        by_contra hne
        have hlt : condProb A w < condProb A u := lt_of_le_of_ne ((hmax w hw).trans hle) hne
        have hstrict : ∑ w' ∈ children u, condProb A w' <
            ∑ _w' ∈ children u, condProb A u :=
          Finset.sum_lt_sum (fun w' hw' ↦ (hmax w' hw').trans hle) ⟨w, hw, hlt⟩
        rw [condProb_avg_children hX hA_borel u, Finset.sum_const, nsmul_eq_mul] at hstrict
        exact lt_irrefl _ hstrict
      exact hw₁_ne (heq_all w₁ hw₁)
    have hJ_ne : J.Nonempty := ⟨w_max, Finset.mem_filter.mpr ⟨hw_max, rfl⟩⟩
    have hJ_ssub : J ⊂ children u := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      have hallM : ∀ w ∈ children u, condProb A w = M := fun w hw ↦ by
        have hwJ : w ∈ J := heq.symm ▸ hw
        exact (Finset.mem_filter.mp hwJ).2
      have havg := condProb_avg_children hX hA_borel u
      rw [Finset.sum_congr rfl hallM, Finset.sum_const, nsmul_eq_mul] at havg
      have hcard_pos : (0 : ℝ) < ((children u).card : ℝ) := by
        exact_mod_cast Finset.Nonempty.card_pos hch_ne
      have : M = condProb A u := mul_left_cancel₀ (ne_of_gt hcard_pos) havg
      linarith
    have hJ_meas : MeasurableSet[ℱ] (⋃ w ∈ J, cyl w) := by
      have hind_ℱ : Measurable[ℱ] (Set.indicator A (1 : TreeBoundary X → ℝ)) :=
        measurable_const.indicator hA_ℱ
      have hdisj_ch : (children u : Set (FreeGroup X)).PairwiseDisjoint cyl :=
        fun a ha b hb hne ↦
          cyl_disjoint_of_norm_eq
            ((mem_children_iff.mp ha).1.trans (mem_children_iff.mp hb).1.symm) hne
      by_cases hu : u = 1
      · let h : TreeBoundary X → ℝ := fun ξ ↦
          Set.indicator A (1 : TreeBoundary X → ℝ) ξ +
            ∑ w ∈ children u, (branchAvg w A ξ - Set.indicator A (1 : TreeBoundary X → ℝ) ξ)
        have hh_ℱ : Measurable[ℱ] h :=
          hind_ℱ.add (Finset.measurable_sum (children u) fun w hw ↦
            (measurable_branchAvg_of_inv hX hℱ_le hℱ_inv hℱ_null
              (ne_one_of_mem_children hw) hA_ℱ).sub hind_ℱ)
        have hpre : h ⁻¹' {M} = ⋃ w ∈ J, cyl w := by
          ext ξ
          have hcov : ξ ∈ ⋃ w ∈ children u, cyl w := by
            rw [← cyl_eq_biUnion_children u, hu, cyl_one]; trivial
          rcases Set.mem_iUnion₂.mp hcov with ⟨w₀, hw₀, hξw₀⟩
          have hh_val : h ξ = condProb A w₀ := by
            have hsum : (∑ w ∈ children u,
                (branchAvg w A ξ - Set.indicator A (1 : TreeBoundary X → ℝ) ξ)) =
                condProb A w₀ - Set.indicator A (1 : TreeBoundary X → ℝ) ξ := by
              rw [Finset.sum_eq_single w₀]
              · rw [branchAvg_of_mem hξw₀]
              · intro w hw hne
                have hnot : ξ ∉ cyl w := Set.disjoint_left.mp (hdisj_ch hw₀ hw hne.symm) hξw₀
                rw [branchAvg_of_notMem hnot, sub_self]
              · intro hnot; exact absurd hw₀ hnot
            simp only [h, hsum, add_sub_cancel]
          simp only [Set.mem_preimage, Set.mem_singleton_iff, hh_val, Set.mem_iUnion, J,
            Finset.mem_filter]
          constructor
          · intro hM; exact ⟨w₀, ⟨hw₀, hM⟩, hξw₀⟩
          · rintro ⟨w, ⟨hw, hwM⟩, hξw⟩
            have heq : w = w₀ := by
              by_contra hne
              exact Set.disjoint_left.mp (hdisj_ch hw hw₀ hne) hξw hξw₀
            exact heq ▸ hwM
        rw [← hpre]
        exact hh_ℱ (MeasurableSet.singleton M)
      · let h : TreeBoundary X → ℝ := fun ξ ↦
          (∑ w ∈ children u, (branchAvg w A ξ - Set.indicator A (1 : TreeBoundary X → ℝ) ξ)) +
            (Set.indicator A (1 : TreeBoundary X → ℝ) ξ - branchAvg u A ξ)
        have hh_ℱ : Measurable[ℱ] h :=
          (Finset.measurable_sum (children u) fun w hw ↦
            (measurable_branchAvg_of_inv hX hℱ_le hℱ_inv hℱ_null
              (ne_one_of_mem_children hw) hA_ℱ).sub hind_ℱ).add
            (hind_ℱ.sub (measurable_branchAvg_of_inv hX hℱ_le hℱ_inv hℱ_null hu hA_ℱ))
        have hpre : h ⁻¹' {M - condProb A u} = ⋃ w ∈ J, cyl w := by
          ext ξ
          by_cases hξu : ξ ∈ cyl u
          · have hcov : ξ ∈ ⋃ w ∈ children u, cyl w := by rwa [← cyl_eq_biUnion_children u]
            rcases Set.mem_iUnion₂.mp hcov with ⟨w₀, hw₀, hξw₀⟩
            have hh_val : h ξ = condProb A w₀ - condProb A u := by
              have hsum : (∑ w ∈ children u,
                  (branchAvg w A ξ - Set.indicator A (1 : TreeBoundary X → ℝ) ξ)) =
                  condProb A w₀ - Set.indicator A (1 : TreeBoundary X → ℝ) ξ := by
                rw [Finset.sum_eq_single w₀]
                · rw [branchAvg_of_mem hξw₀]
                · intro w hw hne
                  have hnot : ξ ∉ cyl w := Set.disjoint_left.mp (hdisj_ch hw₀ hw hne.symm) hξw₀
                  rw [branchAvg_of_notMem hnot, sub_self]
                · intro hnot; exact absurd hw₀ hnot
              simp only [h, hsum, branchAvg_of_mem hξu]
              ring
            simp only [Set.mem_preimage, Set.mem_singleton_iff, hh_val, Set.mem_iUnion, J,
              Finset.mem_filter]
            constructor
            · intro heq
              exact ⟨w₀, ⟨hw₀, by linarith⟩, hξw₀⟩
            · rintro ⟨w, ⟨hw, hwM⟩, hξw⟩
              have heq : w = w₀ := by
                by_contra hne
                exact Set.disjoint_left.mp (hdisj_ch hw hw₀ hne) hξw hξw₀
              rw [← heq, hwM]
          · have hh_zero : h ξ = 0 := by
              have hsum : (∑ w ∈ children u,
                  (branchAvg w A ξ - Set.indicator A (1 : TreeBoundary X → ℝ) ξ)) = 0 := by
                refine Finset.sum_eq_zero fun w hw ↦ ?_
                have hnot : ξ ∉ cyl w := fun hξw ↦
                  hξu (cyl_subset_of_parent_iter (k := 1) (mem_children_iff.mp hw).1.symm
                    (mem_children_iff.mp hw).2 hξw)
                rw [branchAvg_of_notMem hnot, sub_self]
              simp only [h, hsum, branchAvg_of_notMem hξu, sub_self, add_zero]
            simp only [Set.mem_preimage, Set.mem_singleton_iff, hh_zero, Set.mem_iUnion, J,
              Finset.mem_filter]
            constructor
            · intro h0; linarith
            · rintro ⟨w, ⟨hw, _⟩, hξw⟩
              exact absurd (cyl_subset_of_parent_iter (k := 1) (mem_children_iff.mp hw).1.symm
                (mem_children_iff.mp hw).2 hξw) hξu
        rw [← hpre]
        exact hh_ℱ (MeasurableSet.singleton _)
    -- Step 3: Strip `|J|` down to `1` via 3-cycles in `rootShift` / `branchShift`.
    have hex_single : ∃ w : FreeGroup X, w ≠ 1 ∧ MeasurableSet[ℱ] (cyl w) := by
      suffices ∀ k : ℕ, ∀ K : Finset (FreeGroup X),
          K.card = k → 1 ≤ k → K ⊂ children u →
          MeasurableSet[ℱ] (⋃ w ∈ K, cyl w) →
          ∃ w : FreeGroup X, w ≠ 1 ∧ MeasurableSet[ℱ] (cyl w) from
        this J.card J rfl (Finset.Nonempty.card_pos hJ_ne) hJ_ssub hJ_meas
      intro k
      induction k with
      | zero => intro _ _ hk; omega
      | succ n ih =>
        intro K hKcard _ hKssub hKmeas
        by_cases hn : n = 0
        · subst hn
          obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hKcard
          have hw_ch : w ∈ children u := hKssub.1 (Finset.mem_singleton_self w)
          exact ⟨w, ne_one_of_mem_children hw_ch, by simpa using hKmeas⟩
        · have h1lt : 1 < K.card := by omega
          obtain ⟨a, haK, b, hbK, hab⟩ := Finset.one_lt_card.mp h1lt
          obtain ⟨c, hc_ch, hc_notK⟩ := Finset.exists_of_ssubset hKssub
          have ha_ch : a ∈ children u := hKssub.1 haK
          have hb_ch : b ∈ children u := hKssub.1 hbK
          have hadj_ch : ∀ w ∈ children u, (freeCayleyTree X).Adj u w := fun w hw ↦ by
            have := adj_parent (ne_one_of_mem_children hw)
            rw [(mem_children_iff.mp hw).2] at this
            exact this.symm
          let ca := freeCayleyColor X u ⟨a, hadj_ch a ha_ch⟩
          let cb := freeCayleyColor X u ⟨b, hadj_ch b hb_ch⟩
          let cc := freeCayleyColor X u ⟨c, hadj_ch c hc_ch⟩
          have hcab : ca ≠ cb := fun h ↦
            hab (congrArg Subtype.val ((freeCayleyColor X u).injective h))
          have hcbc : cb ≠ cc := fun h ↦ by
            have hbc : b = c := congrArg Subtype.val ((freeCayleyColor X u).injective h)
            exact hc_notK (hbc ▸ hbK)
          have hc_ac : ca ≠ cc := fun h ↦ by
            have hac : a = c := congrArg Subtype.val ((freeCayleyColor X u).injective h)
            exact hc_notK (hac ▸ haK)
          let τ : Equiv.Perm (X × Bool) := Equiv.swap ca cb * Equiv.swap cb cc
          have hτ : τ ∈ alternatingGroup (X × Bool) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul,
              Equiv.Perm.sign_swap hcab, Equiv.Perm.sign_swap hcbc]
            rfl
          have hτ_a : τ ca = cb := by
            simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcab hc_ac]
          have hτ_b : τ cb = cc := by
            simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc_ac.symm hcbc.symm]
          have hτ_other : ∀ x : X × Bool, x ≠ ca → x ≠ cb → x ≠ cc → τ x = x :=
            fun x hxa hxb hxc ↦ by
              simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
                Equiv.swap_apply_of_ne_of_ne hxa hxb]
          have hg_exists : ∃ g : AltTreeGroup X, g ∈ AltTreeGroup.ballStab X 0 ∧
              g a = b ∧ g b = c ∧ (∀ w ∈ children u, w ≠ a → w ≠ b → w ≠ c → g w = w) := by
            by_cases hu : u = 1
            · subst hu
              let g := AltTreeGroup.rootShift τ hτ
              refine ⟨g, AltTreeGroup.mem_ballStab_zero_iff.mpr (AltTreeGroup.rootShift_one τ hτ),
                ?_, ?_, ?_⟩
              · exact AltTreeGroup.apply_eq_of_freeCayleyColor_eq (hadj_ch a ha_ch)
                  (hadj_ch b hb_ch) (AltTreeGroup.rootShift_one τ hτ)
                  (by rw [AltTreeGroup.locPerm_rootShift]; exact hτ_a)
              · exact AltTreeGroup.apply_eq_of_freeCayleyColor_eq (hadj_ch b hb_ch)
                  (hadj_ch c hc_ch) (AltTreeGroup.rootShift_one τ hτ)
                  (by rw [AltTreeGroup.locPerm_rootShift]; exact hτ_b)
              · intro w hw hwa hwb hwc
                have hne_a : freeCayleyColor X 1 ⟨w, hadj_ch w hw⟩ ≠ ca := fun h ↦
                  hwa (congrArg Subtype.val ((freeCayleyColor X 1).injective h))
                have hne_b : freeCayleyColor X 1 ⟨w, hadj_ch w hw⟩ ≠ cb := fun h ↦
                  hwb (congrArg Subtype.val ((freeCayleyColor X 1).injective h))
                have hne_c : freeCayleyColor X 1 ⟨w, hadj_ch w hw⟩ ≠ cc := fun h ↦
                  hwc (congrArg Subtype.val ((freeCayleyColor X 1).injective h))
                exact AltTreeGroup.apply_eq_of_freeCayleyColor_eq (hadj_ch w hw) (hadj_ch w hw)
                  (AltTreeGroup.rootShift_one τ hτ)
                  (by rw [AltTreeGroup.locPerm_rootShift]; exact hτ_other _ hne_a hne_b hne_c)
            · have hp_ne_a : parentColor u hu ≠ ca := fun h ↦ by
                rw [parentColor_def] at h
                exact ((mem_children_iff_adj_ne_parent hu).mp ha_ch).2
                  (congrArg Subtype.val ((freeCayleyColor X u).injective h)).symm
              have hp_ne_b : parentColor u hu ≠ cb := fun h ↦ by
                rw [parentColor_def] at h
                exact ((mem_children_iff_adj_ne_parent hu).mp hb_ch).2
                  (congrArg Subtype.val ((freeCayleyColor X u).injective h)).symm
              have hp_ne_c : parentColor u hu ≠ cc := fun h ↦ by
                rw [parentColor_def] at h
                exact ((mem_children_iff_adj_ne_parent hu).mp hc_ch).2
                  (congrArg Subtype.val ((freeCayleyColor X u).injective h)).symm
              have hfix : τ (parentColor u hu) = parentColor u hu :=
                hτ_other _ hp_ne_a hp_ne_b hp_ne_c
              let g := AltTreeGroup.branchShift u hu τ hτ hfix
              have hgu : g u = u := AltTreeGroup.branchShift_apply_self hu hτ hfix
              have hloc : AltTreeGroup.locPerm g u = τ := by
                rw [AltTreeGroup.locPerm_branchShift]
                simp [inBranch_self (adj_parent hu).symm]
              refine ⟨g, branchShift_mem_ballStab_zero hu hτ hfix, ?_, ?_, ?_⟩
              · exact AltTreeGroup.apply_eq_of_freeCayleyColor_eq (hadj_ch a ha_ch)
                  (hadj_ch b hb_ch) hgu (by rw [hloc]; exact hτ_a)
              · exact AltTreeGroup.apply_eq_of_freeCayleyColor_eq (hadj_ch b hb_ch)
                  (hadj_ch c hc_ch) hgu (by rw [hloc]; exact hτ_b)
              · intro w hw hwa hwb hwc
                have hne_a : freeCayleyColor X u ⟨w, hadj_ch w hw⟩ ≠ ca := fun h ↦
                  hwa (congrArg Subtype.val ((freeCayleyColor X u).injective h))
                have hne_b : freeCayleyColor X u ⟨w, hadj_ch w hw⟩ ≠ cb := fun h ↦
                  hwb (congrArg Subtype.val ((freeCayleyColor X u).injective h))
                have hne_c : freeCayleyColor X u ⟨w, hadj_ch w hw⟩ ≠ cc := fun h ↦
                  hwc (congrArg Subtype.val ((freeCayleyColor X u).injective h))
                exact AltTreeGroup.apply_eq_of_freeCayleyColor_eq (hadj_ch w hw) (hadj_ch w hw)
                  hgu (by rw [hloc]; exact hτ_other _ hne_a hne_b hne_c)
          obtain ⟨g, hgK, hga, hgb, hgw⟩ := hg_exists
          let K' := K.erase b
          have hK'_eq : (⋃ w ∈ K', cyl w) =
              (⋃ w ∈ K, cyl w) ∩ ((fun ξ : TreeBoundary X ↦ g • ξ) ⁻¹' (⋃ w ∈ K, cyl w)) := by
            have hdisj_ch : (children u : Set (FreeGroup X)).PairwiseDisjoint cyl :=
              fun x hx y hy hne ↦
                cyl_disjoint_of_norm_eq
                  ((mem_children_iff.mp hx).1.trans (mem_children_iff.mp hy).1.symm) hne
            ext ξ
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, K', Finset.mem_erase]
            constructor
            · rintro ⟨w, ⟨hwb, hwK⟩, hξw⟩
              refine ⟨⟨w, hwK, hξw⟩, ?_⟩
              have hgwK : g w ∈ K := by
                by_cases hwa : w = a
                · rwa [hwa, hga]
                · have hwc : w ≠ c := fun h ↦ hc_notK (h ▸ hwK)
                  rwa [hgw w (hKssub.1 hwK) hwa hwb hwc]
              refine ⟨g w, hgwK, ?_⟩
              have hmem : g • ξ ∈ (fun η : TreeBoundary X ↦ g • η) '' cyl w := ⟨ξ, hξw, rfl⟩
              rwa [smul_image_cyl_of_ballStab_zero hgK] at hmem
            · rintro ⟨⟨w, hwK, hξw⟩, ⟨w', hw'K, hgw'⟩⟩
              refine ⟨w, ⟨?_, hwK⟩, hξw⟩
              intro hwb
              have hgc : g • ξ ∈ cyl c := by
                have hmem : g • ξ ∈ (fun η : TreeBoundary X ↦ g • η) '' cyl b :=
                  ⟨ξ, hwb ▸ hξw, rfl⟩
                rw [smul_image_cyl_of_ballStab_zero hgK, hgb] at hmem
                exact hmem
              have heq : c = w' := by
                by_contra hne
                exact Set.disjoint_left.mp (hdisj_ch hc_ch (hKssub.1 hw'K) hne) hgc hgw'
              exact hc_notK (heq ▸ hw'K)
          have hK'_meas : MeasurableSet[ℱ] (⋃ w ∈ K', cyl w) := by
            rw [hK'_eq]
            exact hKmeas.inter (hℱ_inv g _ hKmeas)
          have hK'_card : K'.card = n := by
            rw [Finset.card_erase_of_mem hbK, hKcard]; omega
          have hK'_ssub : K' ⊂ children u :=
            lt_of_le_of_lt (Finset.erase_subset b K) hKssub
          exact ih K' hK'_card (by omega) hK'_ssub hK'_meas
    -- Step 4: Propagate from one `cyl w₀` (`w₀ ≠ 1`) to all cylinders `cyl v`.
    obtain ⟨w₀, hw₀_ne, hw₀_meas⟩ := hex_single
    have hball_prop : ∀ r : ℕ, (∃ w ∈ sphere X r, MeasurableSet[ℱ] (cyl w)) →
        ∀ v ∈ sphere X r, MeasurableSet[ℱ] (cyl v) := by
      rintro r ⟨w, hw, hw_meas⟩ v hv
      obtain ⟨k, hk, hkv⟩ := AltTreeGroup.ballStab_zero_transitive_sphere hX r v w
        (mem_sphere_iff.mp hv) (mem_sphere_iff.mp hw)
      have hpre := smul_preimage_cyl_of_ballStab_zero hk v
      rw [hkv] at hpre
      rw [← hpre]
      exact hℱ_inv k _ hw_meas
    let r₀ := FreeGroup.norm w₀
    have hr₀_pos : 1 ≤ r₀ := by
      have h0 : r₀ ≠ 0 := by rwa [ne_eq, FreeGroup.norm_eq_zero]
      omega
    have hstep_up : ∀ n : ℕ, ∀ v ∈ sphere X (r₀ + 2 * n), MeasurableSet[ℱ] (cyl v) := by
      intro n
      induction n with
      | zero =>
        rw [mul_zero, add_zero]
        exact hball_prop r₀ ⟨w₀, mem_sphere_iff.mpr rfl, hw₀_meas⟩
      | succ k ih =>
        have hpow_meas : MeasurableSet[ℱ] (cyl ((FreeGroup.of x₀) ^ (r₀ + 2 * k))) :=
          ih _ (mem_sphere_iff.mpr (AltTreeGroup.norm_of_pow x₀ _))
        have hnext_meas : MeasurableSet[ℱ] (cyl ((FreeGroup.of x₀) ^ (r₀ + 2 * k + 2))) := by
          rw [← hypShift_inv_preimage_cyl_pow x₀ (r := r₀ + 2 * k) (by omega)]
          exact hℱ_inv (AltTreeGroup.hypShift x₀)⁻¹ _ hpow_meas
        rw [show r₀ + 2 * (k + 1) = r₀ + 2 * k + 2 by omega]
        exact hball_prop _ ⟨_, mem_sphere_iff.mpr (AltTreeGroup.norm_of_pow x₀ _), hnext_meas⟩
    refine le_antisymm hℱ_le ?_
    rw [show (instMeasurableSpaceTreeBoundary : MeasurableSpace (TreeBoundary X)) =
      MeasurableSpace.generateFrom (Set.range (cyl (X := X))) from borel_eq_generateFrom_cyl]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨v, rfl⟩
    let R := r₀ + 2 * FreeGroup.norm v
    rw [cyl_eq_biUnion_sphere v (r := R) (by omega)]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun w hw ↦
      hstep_up (FreeGroup.norm v) w (Finset.mem_filter.mp hw).1

end SigmaAlgebraDichotomy

/-! ### 4. Stationary Measure and Hahn-Decomposition Rigidity -/

section StationaryHahnRigidity

/-- Normalized Haar probability measure on the compact open root stabilizer `ballStab X 0`,
viewed as a probability measure on `AltTreeGroup X`. -/
noncomputable def kHaar (X : Type*) [Fintype X] [DecidableEq X] : Measure (AltTreeGroup X) :=
  (AltTreeGroup.altHaar (X := X)).restrict (AltTreeGroup.ballStab X 0 : Set (AltTreeGroup X))

section StationaryProps

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma isProbabilityMeasure_kHaar : IsProbabilityMeasure (kHaar X) := by
  refine ⟨?_⟩
  rw [kHaar, Measure.restrict_apply_univ, AltTreeGroup.altHaar_ballStab_zero]

lemma kHaar_ae_mem : ∀ᵐ k ∂(kHaar X), k ∈ AltTreeGroup.ballStab X 0 :=
  ae_restrict_mem (AltTreeGroup.isOpen_ballStab 0).measurableSet

lemma map_mul_left_kHaar {k : AltTreeGroup X} (hk : k ∈ AltTreeGroup.ballStab X 0) :
    (kHaar X).map (k * ·) = kHaar X := by
  ext s hs
  have hK : MeasurableSet (AltTreeGroup.ballStab X 0 : Set (AltTreeGroup X)) :=
    (AltTreeGroup.isOpen_ballStab 0).measurableSet
  rw [Measure.map_apply (continuous_const_mul k).measurable hs,
    kHaar, Measure.restrict_apply (hs.preimage (continuous_const_mul k).measurable),
    Measure.restrict_apply hs]
  have hpre : (k * ·) ⁻¹' s ∩ (AltTreeGroup.ballStab X 0 : Set (AltTreeGroup X)) =
      (k * ·) ⁻¹' (s ∩ (AltTreeGroup.ballStab X 0 : Set (AltTreeGroup X))) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mul_mem hk h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa using mul_mem (inv_mem hk) h2⟩⟩
  rw [hpre, measure_preimage_mul]

@[simp] lemma kHaar_univ : kHaar X Set.univ = 1 := by
  rw [kHaar, Measure.restrict_apply_univ, AltTreeGroup.altHaar_ballStab_zero]

end StationaryProps

/-- The `ballStab X 0`-bi-invariant compactly supported probability measure
`ν = (1/3) μ_K + (1/3) (μ_K * δ_{a} * μ_K) + (1/3) (μ_K * δ_{a⁻¹} * μ_K)` on `AltTreeGroup X`
where `a = hypShift x₀`. -/
noncomputable def stationaryMeasure (X : Type*) [Fintype X] [DecidableEq X] (x₀ : X) :
    Measure (AltTreeGroup X) :=
  (3 : ℝ≥0∞)⁻¹ • kHaar X +
    (3 : ℝ≥0∞)⁻¹ • ((kHaar X).prod (kHaar X)).map
      (fun p : AltTreeGroup X × AltTreeGroup X ↦ p.1 * AltTreeGroup.hypShift x₀ * p.2) +
    (3 : ℝ≥0∞)⁻¹ • ((kHaar X).prod (kHaar X)).map
      (fun p : AltTreeGroup X × AltTreeGroup X ↦ p.1 * (AltTreeGroup.hypShift x₀)⁻¹ * p.2)

section StationaryProps2

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma isProbabilityMeasure_stationaryMeasure (x₀ : X) :
    IsProbabilityMeasure (stationaryMeasure X x₀) := by
  have _ := isProbabilityMeasure_kHaar (X := X)
  have hcont1 : Continuous (fun p : AltTreeGroup X × AltTreeGroup X ↦
      p.1 * AltTreeGroup.hypShift x₀ * p.2) :=
    (continuous_fst.mul continuous_const).mul continuous_snd
  have hcont2 : Continuous (fun p : AltTreeGroup X × AltTreeGroup X ↦
      p.1 * (AltTreeGroup.hypShift x₀)⁻¹ * p.2) :=
    (continuous_fst.mul continuous_const).mul continuous_snd
  refine ⟨?_⟩
  simp only [stationaryMeasure, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply hcont1.measurable .univ, Measure.map_apply hcont2.measurable .univ,
    Set.preimage_univ, measure_univ, mul_one]
  rw [show (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = 3 * (3 : ℝ≥0∞)⁻¹ by ring,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]

lemma map_mul_left_stationaryMeasure (x₀ : X) {k : AltTreeGroup X}
    (hk : k ∈ AltTreeGroup.ballStab X 0) :
    (stationaryMeasure X x₀).map (k * ·) = stationaryMeasure X x₀ := by
  have _ := isProbabilityMeasure_kHaar (X := X)
  have hkm : Measurable (fun g : AltTreeGroup X ↦ k * g) := (continuous_const_mul k).measurable
  have hmap_term : ∀ b : AltTreeGroup X,
      (((kHaar X).prod (kHaar X)).map
        (fun p : AltTreeGroup X × AltTreeGroup X ↦ p.1 * b * p.2)).map (k * ·) =
      ((kHaar X).prod (kHaar X)).map
        (fun p : AltTreeGroup X × AltTreeGroup X ↦ p.1 * b * p.2) := fun b ↦ by
    have hb : Continuous (fun p : AltTreeGroup X × AltTreeGroup X ↦ p.1 * b * p.2) :=
      (continuous_fst.mul continuous_const).mul continuous_snd
    rw [Measure.map_map hkm hb.measurable]
    have hcomp : (fun g : AltTreeGroup X ↦ k * g) ∘ (fun p : AltTreeGroup X × AltTreeGroup X ↦
        p.1 * b * p.2) =
      (fun p : AltTreeGroup X × AltTreeGroup X ↦ p.1 * b * p.2) ∘
        Prod.map (k * ·) id := by
      funext p; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hb.measurable (hkm.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hkm measurable_id, map_mul_left_kHaar hk, Measure.map_id]
  unfold stationaryMeasure
  rw [Measure.map_add _ _ hkm, Measure.map_add _ _ hkm,
    Measure.map_smul _ hkm.aemeasurable, Measure.map_smul _ hkm.aemeasurable,
    Measure.map_smul _ hkm.aemeasurable,
    map_mul_left_kHaar hk, hmap_term _, hmap_term _]

/-- Uniqueness of the `ballStab X 0`-invariant Borel probability measure on `TreeBoundary X`. -/
theorem eq_visualMeasure_of_ballStab_zero_invariant (hX : 3 ≤ Fintype.card X)
    {η : Measure (TreeBoundary X)} [IsProbabilityMeasure η]
    (hinv : ∀ k ∈ AltTreeGroup.ballStab X 0,
      Measure.map (fun ξ : TreeBoundary X ↦ k • ξ) η = η) :
    η = visualMeasure X := by
  have hX1 : 1 ≤ Fintype.card X := by omega
  have _ := isProbabilityMeasure_visualMeasure hX1
  refine ext_of_generate_finite (Set.range (cyl (X := X))) borel_eq_generateFrom_cyl
    isPiSystem_cyl ?_ (by simp)
  rintro _ ⟨v, rfl⟩
  let r := FreeGroup.norm v
  have hdisj : (sphere X r : Set (FreeGroup X)).PairwiseDisjoint cyl := fun a ha b hb hne ↦
    cyl_disjoint_of_norm_eq ((mem_sphere_iff.mp ha).trans (mem_sphere_iff.mp hb).symm) hne
  have heq_on_sphere : ∀ u ∈ sphere X r, η (cyl u) = η (cyl v) := fun u hu ↦ by
    obtain ⟨k, hk, hku⟩ := AltTreeGroup.ballStab_zero_transitive_sphere hX r u v
      (mem_sphere_iff.mp hu) rfl
    have hmap := congrArg (fun ν : Measure (TreeBoundary X) ↦ ν (cyl v)) (hinv k hk)
    rw [Measure.map_apply (continuous_const_smul k).measurable (measurableSet_cyl v)] at hmap
    have hpre : (fun ξ : TreeBoundary X ↦ k • ξ) ⁻¹' cyl v = cyl u := by
      rw [← hku]; exact smul_preimage_cyl_of_ballStab_zero hk u
    rwa [hpre] at hmap
  have hsum_η : ((sphere X r).card : ℝ≥0∞) * η (cyl v) = 1 := by
    have h1 : η Set.univ = 1 := measure_univ
    rw [← iUnion_cyl_sphere r, measure_biUnion_finset hdisj (fun u _ ↦ measurableSet_cyl u),
      Finset.sum_congr rfl heq_on_sphere, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hsum_vis : ((sphere X r).card : ℝ≥0∞) * visualMeasure X (cyl v) = 1 := by
    have h1 : visualMeasure X Set.univ = 1 := measure_univ
    have heq_vis : ∀ u ∈ sphere X r, visualMeasure X (cyl u) = visualMeasure X (cyl v) :=
      fun u hu ↦ by
        obtain ⟨k, hk, hku⟩ := AltTreeGroup.ballStab_zero_transitive_sphere hX r u v
          (mem_sphere_iff.mp hu) rfl
        have hmap := congrArg (fun ν : Measure (TreeBoundary X) ↦ ν (cyl v))
          (map_smul_visualMeasure_of_ballStab_zero hX1 hk)
        rw [Measure.map_apply (continuous_const_smul k).measurable (measurableSet_cyl v)] at hmap
        have hpre : (fun ξ : TreeBoundary X ↦ k • ξ) ⁻¹' cyl v = cyl u := by
          rw [← hku]; exact smul_preimage_cyl_of_ballStab_zero hk u
        rwa [hpre] at hmap
    rw [← iUnion_cyl_sphere r, measure_biUnion_finset hdisj (fun u _ ↦ measurableSet_cyl u),
      Finset.sum_congr rfl heq_vis, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hcard_ne0 : ((sphere X r).card : ℝ≥0∞) ≠ 0 := by
    have hne : (sphere X r).Nonempty := ⟨v, mem_sphere_iff.mpr rfl⟩
    exact_mod_cast (Finset.Nonempty.card_pos hne).ne'
  have hcard_top : ((sphere X r).card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  exact (ENNReal.mul_right_inj hcard_ne0 hcard_top).mp (hsum_η.trans hsum_vis.symm)

/-- For any probability measure `η` on `TreeBoundary X`, convolving on the left by
`stationaryMeasure X x₀` yields `visualMeasure X`. -/
theorem stationaryMeasure_conv_eq_visualMeasure (hX : 3 ≤ Fintype.card X) (x₀ : X)
    (η : Measure (TreeBoundary X)) [IsProbabilityMeasure η] :
    ((stationaryMeasure X x₀).prod η).map
        (fun p : AltTreeGroup X × TreeBoundary X ↦ p.1 • p.2) =
      visualMeasure X := by
  have _ := isProbabilityMeasure_stationaryMeasure x₀
  have hsmul : Measurable (fun p : AltTreeGroup X × TreeBoundary X ↦ p.1 • p.2) :=
    continuous_smul.measurable
  let η' := ((stationaryMeasure X x₀).prod η).map
    (fun p : AltTreeGroup X × TreeBoundary X ↦ p.1 • p.2)
  have _ : IsProbabilityMeasure η' :=
    ⟨by rw [Measure.map_apply hsmul .univ, Set.preimage_univ, measure_univ]⟩
  refine eq_visualMeasure_of_ballStab_zero_invariant hX fun k hk ↦ ?_
  have hkm : Measurable (fun ξ : TreeBoundary X ↦ k • ξ) := (continuous_const_smul k).measurable
  rw [show η'.map (fun ξ ↦ k • ξ) =
      ((stationaryMeasure X x₀).prod η).map
        (fun p : AltTreeGroup X × TreeBoundary X ↦ (k * p.1) • p.2) by
    rw [Measure.map_map hkm hsmul]
    congr 1; funext p; simp [mul_smul]]
  have hcomp : (fun p : AltTreeGroup X × TreeBoundary X ↦ (k * p.1) • p.2) =
      (fun p : AltTreeGroup X × TreeBoundary X ↦ p.1 • p.2) ∘ Prod.map (k * ·) id := by
    funext p; rfl
  rw [hcomp, ← Measure.map_map hsmul ((continuous_const_mul k).measurable.prodMap measurable_id),
    ← Measure.map_prod_map _ _ (continuous_const_mul k).measurable measurable_id,
    map_mul_left_stationaryMeasure x₀ hk, Measure.map_id]

/-- `visualMeasure X` is `stationaryMeasure X x₀`-stationary. -/
theorem stationaryMeasure_visualMeasure (hX : 3 ≤ Fintype.card X) (x₀ : X) :
    ((stationaryMeasure X x₀).prod (visualMeasure X)).map
        (fun p : AltTreeGroup X × TreeBoundary X ↦ p.1 • p.2) =
      visualMeasure X := by
  have _ := isProbabilityMeasure_visualMeasure (by omega : 1 ≤ Fintype.card X)
  exact stationaryMeasure_conv_eq_visualMeasure hX x₀ (visualMeasure X)

/-- **Hahn-Decomposition Rigidity for Stationary Densities**: on any ergodic
quasi-measure-preserving `AltTreeGroup X`-probability space `(Y, η)` that is
`stationaryMeasure X x₀`-stationary, every bounded `stationaryMeasure X x₀`-stationary probability
density `ρ` with respect to `η` is `1` almost everywhere. -/
theorem hahn_rigidity (hX : 3 ≤ Fintype.card X) (x₀ : X)
    {Y : Type*} [MeasurableSpace Y]
    [MulAction (AltTreeGroup X) Y]
    (hmeas : Measurable (fun p : AltTreeGroup X × Y ↦ p.1 • p.2))
    {η : Measure Y} [IsProbabilityMeasure η]
    (hqmp : ∀ g : AltTreeGroup X, ∀ N : Set Y, MeasurableSet N → η N = 0 →
      η ((fun y : Y ↦ g • y) ⁻¹' N) = 0)
    (hstat : ((stationaryMeasure X x₀).prod η).map (fun p ↦ p.1 • p.2) = η)
    (herg : ∀ A : Set Y, MeasurableSet A →
      (∀ g : AltTreeGroup X, η (symmDiff ((fun y : Y ↦ g • y) ⁻¹' A) A) = 0) →
      η A = 0 ∨ η Aᶜ = 0)
    {ρ : Y → ℝ≥0∞} (hρ_meas : Measurable ρ)
    (hρ_bdd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ y, ρ y ≤ C)
    (hρ_prob : IsProbabilityMeasure (η.withDensity ρ))
    (hρ_stat : ((stationaryMeasure X x₀).prod (η.withDensity ρ)).map
      (fun p ↦ p.1 • p.2) = η.withDensity ρ) :
    ρ =ᵐ[η] fun _ ↦ 1 := by
  have _ := isProbabilityMeasure_kHaar (X := X)
  have _ := isProbabilityMeasure_stationaryMeasure x₀
  let ν := stationaryMeasure X x₀
  let η' := η.withDensity ρ
  obtain ⟨C, hC_top, hρ_le⟩ := hρ_bdd
  have hρ_lt : ∀ y, ρ y < ∞ := fun y ↦ lt_of_le_of_lt (hρ_le y) hC_top.lt_top
  have hmeas_g : ∀ g : AltTreeGroup X, Measurable (fun y : Y ↦ g • y) := fun g ↦
    hmeas.comp (measurable_const.prodMk measurable_id)
  have hstat_eval : ∀ {μ : Measure Y} [IsProbabilityMeasure μ],
      (ν.prod μ).map (fun p : AltTreeGroup X × Y ↦ p.1 • p.2) = μ →
      ∀ {B : Set Y}, MeasurableSet B →
        ∫⁻ g, μ ((fun y : Y ↦ g • y) ⁻¹' B) ∂ν = μ B := by
    intro μ _ hst B hB
    have h := congrArg (fun m : Measure Y ↦ m B) hst
    rw [Measure.map_apply hmeas hB, Measure.prod_apply (hB.preimage hmeas)] at h
    exact h
  have hmeas_pre : ∀ {μ : Measure Y} [IsProbabilityMeasure μ] {B : Set Y},
      MeasurableSet B → Measurable (fun g : AltTreeGroup X ↦ μ ((fun y : Y ↦ g • y) ⁻¹' B)) := by
    intro μ _ B hB
    have h1 := Measurable.lintegral_prod_right' (ν := μ)
      (f := Set.indicator ((fun p : AltTreeGroup X × Y ↦ p.1 • p.2) ⁻¹' B)
        (1 : AltTreeGroup X × Y → ℝ≥0∞))
      (measurable_const.indicator (hB.preimage hmeas))
    have heq : (fun g : AltTreeGroup X ↦ μ ((fun y : Y ↦ g • y) ⁻¹' B)) =
        fun g ↦ ∫⁻ y, Set.indicator ((fun p : AltTreeGroup X × Y ↦ p.1 • p.2) ⁻¹' B)
          (1 : AltTreeGroup X × Y → ℝ≥0∞) (g, y) ∂μ := by
      funext g
      have hset : (fun y : Y ↦ Set.indicator ((fun p : AltTreeGroup X × Y ↦ p.1 • p.2) ⁻¹' B)
          (1 : AltTreeGroup X × Y → ℝ≥0∞) (g, y)) =
          Set.indicator ((fun y : Y ↦ g • y) ⁻¹' B) (1 : Y → ℝ≥0∞) := by
        funext y; by_cases h : g • y ∈ B <;> simp [h]
      rw [hset, lintegral_indicator (hB.preimage (hmeas_g g))]
      simp only [Pi.one_apply, setLIntegral_one]
    rw [heq]
    exact h1
  -- Key step: for every threshold `t : ℝ≥0`, `A_t := {y | t < ρ y}` has `η A_t = 0 ∨ η A_tᶜ = 0`.
  have hdichot : ∀ t : ℝ≥0,
      η {y : Y | (t : ℝ≥0∞) < ρ y} = 0 ∨ η {y : Y | (t : ℝ≥0∞) < ρ y}ᶜ = 0 := by
    intro t
    let A : Set Y := {y : Y | (t : ℝ≥0∞) < ρ y}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hρ_meas
    let f : Y → ℝ := fun y ↦ (ρ y).toReal - (t : ℝ)
    have hf_meas : Measurable f := (ENNReal.measurable_toReal.comp hρ_meas).sub measurable_const
    have hf_int : Integrable f η := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable (C.toReal + (t : ℝ))
        (ae_of_all η fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : 0 ≤ (ρ y).toReal := ENNReal.toReal_nonneg
      have h2 : (ρ y).toReal ≤ C.toReal := ENNReal.toReal_mono hC_top (hρ_le y)
      have h3 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
      rw [abs_le]
      constructor <;> linarith
    have hset_int : ∀ {B : Set Y}, MeasurableSet B →
        ∫ y in B, f y ∂η = (η' B).toReal - (t : ℝ) * (η B).toReal := fun {B} hB ↦ by
      have h1 : Integrable (fun y ↦ (ρ y).toReal) (η.restrict B) := by
        refine Integrable.of_bound (ENNReal.measurable_toReal.comp hρ_meas).aestronglyMeasurable
          C.toReal (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hC_top (hρ_le y)
      have h2 : Integrable (fun _ : Y ↦ (t : ℝ)) (η.restrict B) := integrable_const _
      rw [integral_sub h1 h2, integral_toReal hρ_meas.aemeasurable
        (ae_of_all _ fun y ↦ hρ_lt y), ← withDensity_apply ρ hB]
      simp [η', Measure.real, mul_comm]
    have hdiff_eq : ∀ {B : Set Y}, MeasurableSet B →
        (∫ y in A, f y ∂η) - (∫ y in B, f y ∂η) =
          (∫ y in A \ B, f y ∂η) + (∫ y in B \ A, (-f y) ∂η) := fun {B} hB ↦ by
      have hA_split : ∫ y in A, f y ∂η =
          (∫ y in A ∩ B, f y ∂η) + (∫ y in A \ B, f y ∂η) := by
        rw [← setIntegral_union
          (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
          (hA_meas.diff hB) hf_int.integrableOn hf_int.integrableOn, Set.inter_union_sdiff]
      have hB_split : ∫ y in B, f y ∂η =
          (∫ y in A ∩ B, f y ∂η) + (∫ y in B \ A, f y ∂η) := by
        rw [← setIntegral_union (Disjoint.mono_left Set.inter_subset_left disjoint_sdiff_self_right)
          (hB.diff hA_meas) hf_int.integrableOn hf_int.integrableOn]
        congr 2
        ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      rw [hA_split, hB_split, integral_neg]
      ring
    have hnonneg_A : ∀ y ∈ A, 0 < f y := fun y hy ↦ by
      have hlt : (t : ℝ≥0∞) < ρ y := hy
      have h1 : (t : ℝ) < (ρ y).toReal := by
        simpa [ENNReal.coe_toReal] using ENNReal.toReal_strict_mono (ne_of_lt (hρ_lt y)) hlt
      linarith
    have hnonpos_Ac : ∀ y ∈ Aᶜ, 0 ≤ -f y := fun y hy ↦ by
      have hle : ρ y ≤ (t : ℝ≥0∞) := not_lt.mp hy
      have h1 : (ρ y).toReal ≤ (t : ℝ) := by
        simpa [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hle
      linarith
    have hint_diff_zero :
        ∫ g, ((∫ y in A, f y ∂η) - (∫ y in (fun y : Y ↦ g • y) ⁻¹' A, f y ∂η)) ∂ν = 0 := by
      have hη_real : ∫ g, (η ((fun y : Y ↦ g • y) ⁻¹' A)).toReal ∂ν = (η A).toReal := by
        rw [integral_toReal (hmeas_pre hA_meas).aemeasurable
          (ae_of_all _ fun g ↦ measure_lt_top η _), hstat_eval hstat hA_meas]
      have hη'_real : ∫ g, (η' ((fun y : Y ↦ g • y) ⁻¹' A)).toReal ∂ν = (η' A).toReal := by
        rw [integral_toReal (hmeas_pre (μ := η') hA_meas).aemeasurable
          (ae_of_all _ fun g ↦ measure_lt_top η' _), hstat_eval hρ_stat hA_meas]
      have hi1 : Integrable (fun g : AltTreeGroup X ↦
          (η' ((fun y : Y ↦ g • y) ⁻¹' A)).toReal) ν := by
        refine Integrable.of_bound
          (ENNReal.measurable_toReal.comp (hmeas_pre (μ := η') hA_meas)).aestronglyMeasurable
          1 (ae_of_all _ fun g ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)).trans (by simp)
      have hi2 : Integrable (fun g : AltTreeGroup X ↦
          (t : ℝ) * (η ((fun y : Y ↦ g • y) ⁻¹' A)).toReal) ν := by
        refine (Integrable.of_bound (f := fun g ↦ (η ((fun y : Y ↦ g • y) ⁻¹' A)).toReal)
          (ENNReal.measurable_toReal.comp (hmeas_pre hA_meas)).aestronglyMeasurable
          1 (ae_of_all _ fun g ↦ ?_)).const_mul (t : ℝ)
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)).trans (by simp)
      have hi12 : Integrable (fun g : AltTreeGroup X ↦
          (η' ((fun y : Y ↦ g • y) ⁻¹' A)).toReal -
            (t : ℝ) * (η ((fun y : Y ↦ g • y) ⁻¹' A)).toReal) ν := hi1.sub hi2
      have hrew : (fun g : AltTreeGroup X ↦
            (∫ y in A, f y ∂η) - (∫ y in (fun y : Y ↦ g • y) ⁻¹' A, f y ∂η)) =
          fun g ↦ (∫ y in A, f y ∂η) -
            ((η' ((fun y : Y ↦ g • y) ⁻¹' A)).toReal -
              (t : ℝ) * (η ((fun y : Y ↦ g • y) ⁻¹' A)).toReal) := by
        funext g; rw [hset_int (hA_meas.preimage (hmeas_g g))]
      rw [hrew, integral_sub (integrable_const _) hi12, integral_sub hi1 hi2,
        integral_const_mul, hη'_real, hη_real, hset_int hA_meas]
      simp
    have hnonneg_g : ∀ g : AltTreeGroup X,
        0 ≤ (∫ y in A, f y ∂η) - (∫ y in (fun y : Y ↦ g • y) ⁻¹' A, f y ∂η) := fun g ↦ by
      rw [hdiff_eq (hA_meas.preimage (hmeas_g g))]
      exact add_nonneg
        (setIntegral_nonneg (hA_meas.diff (hA_meas.preimage (hmeas_g g))) fun y hy ↦
          (hnonneg_A y hy.1).le)
        (setIntegral_nonneg ((hA_meas.preimage (hmeas_g g)).diff hA_meas) fun y hy ↦
          hnonpos_Ac y hy.2)
    have hint_g : Integrable (fun g : AltTreeGroup X ↦
        (∫ y in A, f y ∂η) - (∫ y in (fun y : Y ↦ g • y) ⁻¹' A, f y ∂η)) ν := by
      have hrew : (fun g : AltTreeGroup X ↦
            (∫ y in A, f y ∂η) - (∫ y in (fun y : Y ↦ g • y) ⁻¹' A, f y ∂η)) =
          fun g ↦ (∫ y in A, f y ∂η) -
            ((η' ((fun y : Y ↦ g • y) ⁻¹' A)).toReal -
              (t : ℝ) * (η ((fun y : Y ↦ g • y) ⁻¹' A)).toReal) := by
        funext g; rw [hset_int (hA_meas.preimage (hmeas_g g))]
      rw [hrew]
      refine (integrable_const _).sub ?_
      refine (Integrable.of_bound (f := fun g ↦ (η' ((fun y : Y ↦ g • y) ⁻¹' A)).toReal)
        (ENNReal.measurable_toReal.comp (hmeas_pre (μ := η') hA_meas)).aestronglyMeasurable
        1 (ae_of_all _ fun g ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans (by simp))).sub
        ((Integrable.of_bound (f := fun g ↦ (η ((fun y : Y ↦ g • y) ⁻¹' A)).toReal)
          (ENNReal.measurable_toReal.comp (hmeas_pre hA_meas)).aestronglyMeasurable
          1 (ae_of_all _ fun g ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans
              (by simp))).const_mul _)
    have hae_zero : ∀ᵐ g ∂ν,
        (∫ y in A, f y ∂η) - (∫ y in (fun y : Y ↦ g • y) ⁻¹' A, f y ∂η) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnonneg_g) hint_g).mp hint_diff_zero
    have hae_sdiff1 : ∀ᵐ g ∂ν, η (A \ ((fun y : Y ↦ g • y) ⁻¹' A)) = 0 := by
      filter_upwards [hae_zero] with g hg
      have hB := hA_meas.preimage (hmeas_g g)
      rw [hdiff_eq hB] at hg
      have h1_nn : 0 ≤ ∫ y in A \ ((fun y : Y ↦ g • y) ⁻¹' A), f y ∂η :=
        setIntegral_nonneg (hA_meas.diff hB) fun y hy ↦ (hnonneg_A y hy.1).le
      have h2_nn : 0 ≤ ∫ y in ((fun y : Y ↦ g • y) ⁻¹' A) \ A, (-f y) ∂η :=
        setIntegral_nonneg (hB.diff hA_meas) fun y hy ↦ hnonpos_Ac y hy.2
      have h1_zero : ∫ y in A \ ((fun y : Y ↦ g • y) ⁻¹' A), f y ∂η = 0 := by linarith
      have hpos_ae : ∀ᵐ y ∂(η.restrict (A \ ((fun y : Y ↦ g • y) ⁻¹' A))), 0 < f y := by
        rw [ae_restrict_iff' (hA_meas.diff hB)]
        exact ae_of_all _ fun y hy ↦ hnonneg_A y hy.1
      have hzero_ae : (f =ᵐ[η.restrict (A \ ((fun y : Y ↦ g • y) ⁻¹' A))] 0) :=
        (setIntegral_eq_zero_iff_of_nonneg_ae (hpos_ae.mono fun _ hy ↦ hy.le)
          hf_int.integrableOn).mp h1_zero
      have hfalse : ∀ᵐ y ∂(η.restrict (A \ ((fun y : Y ↦ g • y) ⁻¹' A))), False := by
        filter_upwards [hpos_ae, hzero_ae] with y hpos h0
        exact ne_of_gt hpos h0
      have huniv : (η.restrict (A \ ((fun y : Y ↦ g • y) ⁻¹' A))) Set.univ = 0 := by
        simpa [ae_iff] using hfalse
      simpa [Measure.restrict_apply_univ] using huniv
    have hae_le : ∀ᵐ g ∂ν, η A ≤ η ((fun y : Y ↦ g • y) ⁻¹' A) := by
      filter_upwards [hae_sdiff1] with g hg
      have hsub : A ⊆ ((fun y : Y ↦ g • y) ⁻¹' A) ∪ (A \ ((fun y : Y ↦ g • y) ⁻¹' A)) :=
        fun y hy ↦ by
          by_cases h : y ∈ (fun y : Y ↦ g • y) ⁻¹' A
          · exact Or.inl h
          · exact Or.inr ⟨hy, h⟩
      calc η A ≤ η (((fun y : Y ↦ g • y) ⁻¹' A) ∪ (A \ ((fun y : Y ↦ g • y) ⁻¹' A))) :=
            measure_mono hsub
        _ ≤ η ((fun y : Y ↦ g • y) ⁻¹' A) + η (A \ ((fun y : Y ↦ g • y) ⁻¹' A)) :=
            measure_union_le _ _
        _ = η ((fun y : Y ↦ g • y) ⁻¹' A) := by rw [hg, add_zero]
    have hae_eq_meas : ∀ᵐ g ∂ν, η ((fun y : Y ↦ g • y) ⁻¹' A) = η A := by
      have hsub_zero : ∫⁻ g, (η ((fun y : Y ↦ g • y) ⁻¹' A) - η A) ∂ν = 0 := by
        rw [lintegral_sub measurable_const (by simp) hae_le,
          hstat_eval hstat hA_meas, lintegral_const, measure_univ, mul_one, tsub_self]
      have h0 := (lintegral_eq_zero_iff ((hmeas_pre hA_meas).sub measurable_const)).mp hsub_zero
      filter_upwards [hae_le, h0] with g hle htsub
      exact le_antisymm (tsub_eq_zero_iff_le.mp htsub) hle
    -- Subgroup of elements preserving `A` modulo `η`.
    let S_A : Subgroup (AltTreeGroup X) :=
      { carrier := {g | η (symmDiff ((fun y : Y ↦ g • y) ⁻¹' A) A) = 0}
        one_mem' := by
          change η (symmDiff ((fun y : Y ↦ (1 : AltTreeGroup X) • y) ⁻¹' A) A) = 0
          simp
        mul_mem' := fun {g₁ g₂} h1 h2 ↦ by
          change η (symmDiff ((fun y : Y ↦ (g₁ * g₂) • y) ⁻¹' A) A) = 0
          have hsub : symmDiff ((fun y : Y ↦ (g₁ * g₂) • y) ⁻¹' A) A ⊆
              ((fun y : Y ↦ g₂ • y) ⁻¹' (symmDiff ((fun y : Y ↦ g₁ • y) ⁻¹' A) A)) ∪
                symmDiff ((fun y : Y ↦ g₂ • y) ⁻¹' A) A := by
            intro y hy
            simp only [Set.mem_symmDiff, Set.mem_preimage, mul_smul] at hy
            by_cases h : g₂ • y ∈ A
            · rcases hy with ⟨h12, hnot⟩ | ⟨hA, hnot12⟩
              · exact Or.inr (Or.inl ⟨h, hnot⟩)
              · exact Or.inl (Or.inr ⟨h, hnot12⟩)
            · rcases hy with ⟨h12, hnot⟩ | ⟨hA, hnot12⟩
              · exact Or.inl (Or.inl ⟨h12, h⟩)
              · exact Or.inr (Or.inr ⟨hA, h⟩)
          have h1' : η ((fun y : Y ↦ g₂ • y) ⁻¹'
              (symmDiff ((fun y : Y ↦ g₁ • y) ⁻¹' A) A)) = 0 :=
            hqmp g₂ _ ((hA_meas.preimage (hmeas_g g₁)).symmDiff hA_meas) h1
          exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
            (by rw [h1', h2, add_zero]))) zero_le
        inv_mem' := fun {g} hg ↦ by
          change η (symmDiff ((fun y : Y ↦ g⁻¹ • y) ⁻¹' A) A) = 0
          have heq : symmDiff ((fun y : Y ↦ g⁻¹ • y) ⁻¹' A) A =
              (fun y : Y ↦ g⁻¹ • y) ⁻¹' (symmDiff A ((fun y : Y ↦ g • y) ⁻¹' A)) := by
            ext y; simp [Set.mem_symmDiff]
          rw [heq]
          exact hqmp g⁻¹ _ (hA_meas.symmDiff (hA_meas.preimage (hmeas_g g)))
            (by rwa [symmDiff_comm]) }
    have hae_mem : ∀ᵐ g ∂ν, g ∈ S_A := by
      filter_upwards [hae_sdiff1, hae_eq_meas] with g hs1 heq
      change η (symmDiff ((fun y : Y ↦ g • y) ⁻¹' A) A) = 0
      have hB := hA_meas.preimage (hmeas_g g)
      have hs2 : η (((fun y : Y ↦ g • y) ⁻¹' A) \ A) = 0 := by
        have hsplit1 : η (A ∩ ((fun y : Y ↦ g • y) ⁻¹' A)) +
            η (A \ ((fun y : Y ↦ g • y) ⁻¹' A)) = η A := by
          rw [← measure_union (Disjoint.mono_left Set.inter_subset_right
            disjoint_sdiff_self_right) (hA_meas.diff hB), Set.inter_union_sdiff]
        have hsplit2 : η (A ∩ ((fun y : Y ↦ g • y) ⁻¹' A)) +
            η (((fun y : Y ↦ g • y) ⁻¹' A) \ A) = η ((fun y : Y ↦ g • y) ⁻¹' A) := by
          rw [← measure_union (Disjoint.mono_left Set.inter_subset_left
            disjoint_sdiff_self_right) (hB.diff hA_meas)]
          congr 1; ext y; simp [Set.mem_inter_iff, Set.mem_sdiff]; tauto
        rw [hs1, add_zero] at hsplit1
        rw [hsplit1, heq] at hsplit2
        exact (ENNReal.add_right_inj (measure_ne_top η A)).mp
          (hsplit2.trans (add_zero _).symm)
      have hsym : symmDiff ((fun y : Y ↦ g • y) ⁻¹' A) A =
          (((fun y : Y ↦ g • y) ⁻¹' A) \ A) ∪ (A \ ((fun y : Y ↦ g • y) ⁻¹' A)) := rfl
      rw [hsym]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hs1, hs2, add_zero])) zero_le
    have hK_ae : ∀ᵐ k ∂(kHaar X), k ∈ S_A := by
      have h1 : ∀ᵐ g ∂((3 : ℝ≥0∞)⁻¹ • kHaar X), g ∈ S_A :=
        ((ae_add_measure_iff.mp ((ae_add_measure_iff.mp hae_mem).1)).1)
      rw [ae_iff] at h1 ⊢
      simpa [smul_apply, smul_eq_mul, ENNReal.ofNat_ne_top] using h1
    have hK_le : AltTreeGroup.ballStab X 0 ≤ S_A := fun k hk ↦ by
      have hshift : ∀ᵐ x ∂(kHaar X), k⁻¹ * x ∈ S_A := by
        have hmap := map_mul_left_kHaar (inv_mem hk)
        have h1 : ∀ᵐ y ∂((kHaar X).map (k⁻¹ * ·)), y ∈ S_A := by rwa [hmap]
        exact ae_of_ae_map (continuous_const_mul k⁻¹).measurable.aemeasurable h1
      obtain ⟨x, hx1, hx2⟩ := (hK_ae.and hshift).exists
      have : k = x * (k⁻¹ * x)⁻¹ := by group
      rw [this]
      exact mul_mem hx1 (inv_mem hx2)
    have ha_mem : AltTreeGroup.hypShift x₀ ∈ S_A := by
      let f_a : AltTreeGroup X × AltTreeGroup X → AltTreeGroup X :=
        fun p ↦ p.1 * AltTreeGroup.hypShift x₀ * p.2
      have hfa : Continuous f_a := (continuous_fst.mul continuous_const).mul continuous_snd
      have h1 : ∀ᵐ g ∂((3 : ℝ≥0∞)⁻¹ • ((kHaar X).prod (kHaar X)).map f_a), g ∈ S_A :=
        (ae_add_measure_iff.mp ((ae_add_measure_iff.mp hae_mem).1)).2
      have h1' : ∀ᵐ g ∂(((kHaar X).prod (kHaar X)).map f_a), g ∈ S_A := by
        rw [ae_iff] at h1 ⊢
        simpa [smul_apply, smul_eq_mul, ENNReal.ofNat_ne_top] using h1
      have hprod_ae : ∀ᵐ p ∂((kHaar X).prod (kHaar X)), f_a p ∈ S_A :=
        ae_of_ae_map hfa.measurable.aemeasurable h1'
      have hprod_K : ∀ᵐ p ∂((kHaar X).prod (kHaar X)),
          p.1 ∈ AltTreeGroup.ballStab X 0 ∧ p.2 ∈ AltTreeGroup.ballStab X 0 := by
        have h1K : ∀ᵐ p ∂((kHaar X).prod (kHaar X)), p.1 ∈ AltTreeGroup.ballStab X 0 :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst kHaar_ae_mem
        have h2K : ∀ᵐ p ∂((kHaar X).prod (kHaar X)), p.2 ∈ AltTreeGroup.ballStab X 0 :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd kHaar_ae_mem
        exact h1K.and h2K
      obtain ⟨⟨k₁, k₂⟩, hmem_a, hk₁, hk₂⟩ := (hprod_ae.and hprod_K).exists
      have heq : AltTreeGroup.hypShift x₀ = k₁⁻¹ * f_a (k₁, k₂) * k₂⁻¹ := by
        simp [f_a, mul_assoc]
      rw [heq]
      exact mul_mem (mul_mem (inv_mem (hK_le hk₁)) hmem_a) (inv_mem (hK_le hk₂))
    have hSA_top : S_A = ⊤ := by
      rw [eq_top_iff, ← sup_ballStab_zero_zpowers_hypShift hX x₀]
      exact sup_le hK_le (Subgroup.zpowers_le.mpr ha_mem)
    exact herg A hA_meas fun g ↦ by
      have : g ∈ S_A := by rw [hSA_top]; trivial
      exact this
  -- Conclude `ρ =ᵐ[η] 1` from the threshold dichotomy and `∫⁻ ρ dη = 1`.
  have hint_ρ : ∫⁻ y, ρ y ∂η = 1 := by
    have h1 : η' Set.univ = 1 := measure_univ
    rwa [withDensity_apply _ .univ, Measure.restrict_univ] at h1
  have hlt1 : ∀ n : ℕ, η {y : Y | ρ y ≤ ((1 - 1 / (n + 2 : ℝ) : ℝ).toNNReal : ℝ≥0∞)} = 0 := by
    intro n
    let q : ℝ≥0 := (1 - 1 / (n + 2 : ℝ)).toNNReal
    have hq_lt : (q : ℝ≥0∞) < 1 := by
      have h1 : (1 - 1 / (n + 2 : ℝ)) < 1 := by
        have : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
        linarith
      have h0 : (0 : ℝ) ≤ 1 - 1 / (n + 2 : ℝ) := by
        have : 1 / (n + 2 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      rw [show (q : ℝ≥0∞) = ENNReal.ofReal (1 - 1 / (n + 2 : ℝ)) by
        simp [q, ENNReal.ofReal]]
      exact ENNReal.ofReal_lt_one.mpr h1
    rcases hdichot q with h0 | h1
    · exfalso
      have hae_le : ∀ᵐ y ∂η, ρ y ≤ (q : ℝ≥0∞) := by
        rw [ae_iff]
        simpa [not_le] using h0
      have hle : ∫⁻ y, ρ y ∂η ≤ (q : ℝ≥0∞) := by
        calc ∫⁻ y, ρ y ∂η ≤ ∫⁻ _y, (q : ℝ≥0∞) ∂η := lintegral_mono_ae hae_le
          _ = (q : ℝ≥0∞) := by simp
      rw [hint_ρ] at hle
      exact not_lt_of_ge hle hq_lt
    · simpa [Set.compl_def, not_lt, q] using h1
  have hgt1 : ∀ n : ℕ, η {y : Y | ((1 + 1 / (n + 1 : ℝ) : ℝ).toNNReal : ℝ≥0∞) < ρ y} = 0 := by
    intro n
    let q : ℝ≥0 := (1 + 1 / (n + 1 : ℝ)).toNNReal
    have hq_gt : (1 : ℝ≥0∞) < (q : ℝ≥0∞) := by
      have h1 : (1 : ℝ) < 1 + 1 / (n + 1 : ℝ) := by
        have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
      rw [show (q : ℝ≥0∞) = ENNReal.ofReal (1 + 1 / (n + 1 : ℝ)) by
        simp [q, ENNReal.ofReal]]
      exact ENNReal.one_lt_ofReal.mpr h1
    rcases hdichot q with h0 | h1
    · exact h0
    · exfalso
      have hae_gt : ∀ᵐ y ∂η, (q : ℝ≥0∞) ≤ ρ y := by
        rw [ae_iff]
        have hsub : {y : Y | ¬ (q : ℝ≥0∞) ≤ ρ y} ⊆ {y : Y | (q : ℝ≥0∞) < ρ y}ᶜ :=
          fun y hy ↦ by
            simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
            exact le_of_lt (not_le.mp hy)
        exact measure_mono_null hsub h1
      have hge : (q : ℝ≥0∞) ≤ ∫⁻ y, ρ y ∂η := by
        calc (q : ℝ≥0∞) = ∫⁻ _y, (q : ℝ≥0∞) ∂η := by simp
          _ ≤ ∫⁻ y, ρ y ∂η := lintegral_mono_ae hae_gt
      rw [hint_ρ] at hge
      exact not_lt_of_ge hge hq_gt
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {y : Y | ¬ ρ y = 1} ⊆
      (⋃ n : ℕ, {y : Y | ρ y ≤ ((1 - 1 / (n + 2 : ℝ) : ℝ).toNNReal : ℝ≥0∞)}) ∪
      (⋃ n : ℕ, {y : Y | ((1 + 1 / (n + 1 : ℝ) : ℝ).toNNReal : ℝ≥0∞) < ρ y}) := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · left
      have hr : (ρ y).toReal < 1 := by
        simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change ρ y ≤ ENNReal.ofReal (1 - 1 / (n + 2 : ℝ))
      rw [← ENNReal.ofReal_toReal (ne_of_lt (hρ_lt y))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_div : 1 / (n + 2 : ℝ) ≤ 1 / (n + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · right
      have hr : 1 < (ρ y).toReal := by
        simpa using ENNReal.toReal_strict_mono (ne_of_lt (hρ_lt y)) hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change ENNReal.ofReal (1 + 1 / (n + 1 : ℝ)) < ρ y
      rw [← ENNReal.ofReal_toReal (ne_of_lt (hρ_lt y))]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  refine measure_mono_null hsub ?_
  exact measure_union_null (measure_iUnion_null hlt1) (measure_iUnion_null hgt1)

end StationaryProps2

end StationaryHahnRigidity

end Group.BurgerMozes.TreeBoundary

