module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ParabolicDisintegration

import PaperLib.Dynamics.Homogeneous.Mautner
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Global Local Linearity of $\mathrm{SL}_2(\mathbb{R})$ and Geodesic Segment Bootstrap

Under standard Lean axioms, period-atlas rigidity lemmas for any
`Dynamics.IsIntegralPeriodManifold`:

1. **Global local linearity of $\mathrm{SL}_2(\mathbb{R})$ and $\mathbb{R}_{>0}$ in period charts**:
   using Iwasawa path-connectedness of $\mathrm{SL}_2(\mathbb{R})$, Baire category, and Sierpiński's
   closed-partition theorem on compact intervals, every $g \in \mathrm{SL}_2(\mathbb{R})$ and
   $r > 0$ acts locally in any pair of period charts by a locally constant
   $\mathrm{GL}_d(\mathbb{Z})$ matrix composed with the linear $\mathrm{SL}_2(\mathbb{R})$ /
   dilation action.
2. **One-dimensional geodesic stable-segment bootstrap**:
   a connectedness continuation lemma propagating `sl2Geodesic t • ·` across a vertical segment
   inside a period chart whenever the contracted displacement stays within half the target ball.

## Main declarations

- `Dynamics.local_sl2_linear_of_integralPeriodManifold`
- `Dynamics.local_posReal_linear_of_integralPeriodManifold`
- `Dynamics.periodChart_geodesic_segment_bootstrap`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Dynamics ENNReal MatrixGroups NNReal Pointwise

namespace Dynamics

/-! ### 1. Iwasawa paths, Sierpiński closed-partition lemma, and Baire matrix rigidity -/

section PeriodChartLinearity

private lemma exists_path_one_sl2 (g : SL(2, ℝ)) :
    ∃ γ : ℝ → SL(2, ℝ), Continuous γ ∧ γ 0 = 1 ∧ γ 1 = g := by
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let c : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra h0; push Not at h0
    have hdet := g.2
    rw [Matrix.det_fin_two] at hdet
    change a * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * c = 1
      at hdet
    rw [h0.1, h0.2] at hdet; norm_num at hdet
  let z : ℂ := (a : ℂ) + (c : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre : a = 0 := by simpa [z] using congrArg Complex.re h0
    have him : c = 0 := by simpa [z] using congrArg Complex.im h0
    exact hac.elim (fun ha ↦ ha hre) (fun hc ↦ hc him)
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz_ne
  let θ : ℝ := Complex.arg z
  have hcos : r * Real.cos θ = a := by simp [r, θ, z]
  have hsin : r * Real.sin θ = c := by simp [r, θ, z]
  let h : SL(2, ℝ) := sl2Rotation (-θ) * g
  have hh10 : (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
    simp only [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2Rotation_one_zero, sl2Rotation_one_one, Real.sin_neg, Real.cos_neg]
    change -(Real.sin θ) * a + Real.cos θ * c = 0
    rw [← hcos, ← hsin]; ring
  have hh00 : (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = r := by
    simp only [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2Rotation_zero_zero, sl2Rotation_zero_one, Real.cos_neg, Real.sin_neg, neg_neg]
    change Real.cos θ * a + Real.sin θ * c = r
    calc Real.cos θ * a + Real.sin θ * c
        = Real.cos θ * (r * Real.cos θ) + Real.sin θ * (r * Real.sin θ) := by rw [← hcos, ← hsin]
      _ = r * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hh11 : (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = r⁻¹ := by
    have hdet := h.2
    rw [Matrix.det_fin_two, hh00, hh10, mul_zero, sub_zero] at hdet
    exact eq_inv_of_mul_eq_one_right hdet
  let t : ℝ := Real.log r
  let s : ℝ := (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / r
  have hg_fac : sl2Rotation θ * sl2Geodesic t * sl2UpperHorocycle s = g := by
    have hh_eq : sl2Geodesic t * sl2UpperHorocycle s = h := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Geodesic_apply, sl2UpperHorocycle_apply,
          t, s, Real.exp_log hr_pos, Real.exp_neg, hh00, hh10, hh11,
          mul_div_cancel₀ _ hr_pos.ne']
    rw [mul_assoc, hh_eq]; simp [h]
  refine ⟨fun u ↦ sl2Rotation (u * θ) * sl2Geodesic (u * t) * sl2UpperHorocycle (u * s),
    ?_, ?_, ?_⟩
  · exact ((continuous_sl2Rotation.comp (continuous_id.mul continuous_const)).mul
      (continuous_sl2Geodesic.comp (continuous_id.mul continuous_const))).mul
      (continuous_sl2UpperHorocycle.comp (continuous_id.mul continuous_const))
  · simp [sl2Geodesic_zero, sl2UpperHorocycle_zero]
  · simpa using hg_fac

private lemma sierpinski_right_contradiction {a : ℝ} {ι : Type*}
    {C : ι → Set ℝ} (hclosed : ∀ i, IsClosed (C i))
    (hdisj : Pairwise fun i j ↦ Disjoint (C i ∩ Icc 0 a) (C j ∩ Icc 0 a))
    {i j : ι} (hji : j ≠ i) {x y : Icc (0 : ℝ) a} {δ : ℝ}
    (hlt : (y : ℝ) < (x : ℝ)) (hyδ : |(y : ℝ) - (x : ℝ)| < δ)
    (hyUj : y ∈ interior ((Subtype.val : Icc (0 : ℝ) a → ℝ) ⁻¹' C j))
    (hxCi : (x : ℝ) ∈ C i)
    (hK_ball : ∀ z : Icc (0 : ℝ) a, |(z : ℝ) - (x : ℝ)| < δ →
      z ∉ ⋃ k, interior ((Subtype.val : Icc (0 : ℝ) a → ℝ) ⁻¹' C k) → (z : ℝ) ∈ C i) : False := by
  let I : Set ℝ := Icc 0 a
  let U : ι → Set I := fun k ↦ interior ((Subtype.val : I → ℝ) ⁻¹' C k)
  let S : Set ℝ := {t : ℝ | t ∈ Icc (y : ℝ) (x : ℝ) ∧ ∀ s ∈ Icc (y : ℝ) t, s ∈ C j}
  have hy_mem_S : (y : ℝ) ∈ S := ⟨⟨le_rfl, hlt.le⟩, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1]
    exact (interior_subset hyUj : y ∈ (Subtype.val : I → ℝ) ⁻¹' C j)⟩
  have hS_ne : S.Nonempty := ⟨(y : ℝ), hy_mem_S⟩
  have hS_bdd : BddAbove S := ⟨(x : ℝ), fun _ ht ↦ ht.1.2⟩
  let e : ℝ := sSup S
  have hye : (y : ℝ) ≤ e := le_csSup hS_bdd hy_mem_S
  have hex : e ≤ (x : ℝ) := csSup_le hS_ne fun _ ht ↦ ht.1.2
  have heI : e ∈ I := ⟨y.2.1.trans hye, hex.trans x.2.2⟩
  have heδ : |e - (x : ℝ)| < δ := by
    rw [abs_lt] at hyδ ⊢; constructor <;> linarith
  have heCj : e ∈ C j := by
    have hmem_clos : e ∈ closure (C j) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t, htS, hte⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self e hε)
      exact ⟨t, htS.2 t ⟨htS.1.1, le_rfl⟩, by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_csSup hS_bdd htS]⟩
    rwa [(hclosed j).closure_eq] at hmem_clos
  have he_not_int_j : (⟨e, heI⟩ : I) ∉ U j := by
    intro heUj
    have hex_lt : e < (x : ℝ) := lt_of_le_of_ne hex fun h ↦
      (Set.disjoint_left.mp (hdisj hji)) ⟨h ▸ heCj, x.2⟩ ⟨hxCi, x.2⟩
    obtain ⟨W', hW'_open, hW'_eq⟩ :=
      isOpen_induced_iff.mp (isOpen_interior (s := (Subtype.val : I → ℝ) ⁻¹' C j))
    have heW' : e ∈ W' := by
      have : (⟨e, heI⟩ : I) ∈ (Subtype.val : I → ℝ) ⁻¹' W' := by rwa [hW'_eq]
      exact this
    obtain ⟨η, hη_pos, hball'⟩ := Metric.isOpen_iff.mp hW'_open e heW'
    let e' : ℝ := min (x : ℝ) (e + η / 2)
    have hee' : e < e' := lt_min hex_lt (by linarith)
    have he'S : e' ∈ S := by
      refine ⟨⟨hye.trans hee'.le, min_le_left _ _⟩, fun s hs ↦ ?_⟩
      by_cases hse : s < e
      · obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hS_ne hse
        exact htS.2 s ⟨hs.1, hst.le⟩
      · push Not at hse
        have hsI : s ∈ I := ⟨y.2.1.trans hs.1, (hs.2.trans (min_le_left _ _)).trans x.2.2⟩
        have hsW' : s ∈ W' := hball' (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : s ≤ e + η / 2 := hs.2.trans (min_le_right _ _)
          constructor <;> linarith)
        have hsUj : (⟨s, hsI⟩ : I) ∈ U j := by dsimp only [U]; rw [← hW'_eq]; exact hsW'
        exact (interior_subset hsUj : (⟨s, hsI⟩ : I) ∈ (Subtype.val : I → ℝ) ⁻¹' C j)
    linarith [le_csSup hS_bdd he'S]
  have he_not_U : (⟨e, heI⟩ : I) ∉ ⋃ k, U k := by
    simp only [Set.mem_iUnion, not_exists]
    intro k heUk
    by_cases hkj : k = j
    · exact he_not_int_j (hkj ▸ heUk)
    · exact (Set.disjoint_left.mp (hdisj hkj))
        ⟨(interior_subset heUk : (⟨e, heI⟩ : I) ∈ (Subtype.val : I → ℝ) ⁻¹' C k), heI⟩
        ⟨heCj, heI⟩
  have heCi : e ∈ C i := hK_ball ⟨e, heI⟩ heδ he_not_U
  exact (Set.disjoint_left.mp (hdisj hji)) ⟨heCj, heI⟩ ⟨heCi, heI⟩

/-- Sierpiński's theorem on `[0, a]`: a compact interval cannot be partitioned into countably many
pairwise disjoint closed subsets unless one of them equals the whole interval. -/
private lemma eq_univ_of_countable_disjoint_closed_cover_Icc {a : ℝ} (ha : 0 < a)
    {ι : Type*} [Countable ι] {C : ι → Set ℝ}
    (hclosed : ∀ i, IsClosed (C i))
    (hdisj : Pairwise fun i j ↦ Disjoint (C i ∩ Icc 0 a) (C j ∩ Icc 0 a))
    (hcov : Icc 0 a ⊆ ⋃ i, C i) {i₀ : ι} (h0 : (0 : ℝ) ∈ C i₀) :
    Icc 0 a ⊆ C i₀ := by
  by_contra hnot
  let I : Set ℝ := Icc 0 a
  let U : ι → Set I := fun i ↦ interior ((Subtype.val : I → ℝ) ⁻¹' C i)
  have hU_open : ∀ i, IsOpen (U i) := fun _ ↦ isOpen_interior
  have hU_sub : ∀ i, U i ⊆ (Subtype.val : I → ℝ) ⁻¹' C i := fun _ ↦ interior_subset
  have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦
      (Set.disjoint_left.mp (hdisj hij)) ⟨hU_sub i hxi, x.2⟩ ⟨hU_sub j hxj, x.2⟩
  let K : Set I := (⋃ i, U i)ᶜ
  have hK_closed : IsClosed K := (isOpen_iUnion hU_open).isClosed_compl
  have hK_ne : K.Nonempty := by
    by_contra hK_empty
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hK_empty
    have h0_memI : (0 : ℝ) ∈ I := left_mem_Icc.mpr ha.le
    have h0I : (⟨0, h0_memI⟩ : I) ∈ U i₀ := by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hK_empty ▸ Set.mem_univ (⟨0, h0_memI⟩ : I))
      have hji : j = i₀ := by
        by_contra hne
        have h0Cj : (0 : ℝ) ∈ C j := hU_sub j hj
        exact (Set.disjoint_left.mp (hdisj hne)) ⟨h0Cj, h0_memI⟩ ⟨h0, h0_memI⟩
      rwa [← hji]
    have hclopen : IsClopen (U i₀) := by
      refine ⟨?_, hU_open i₀⟩
      rw [← isOpen_compl_iff]
      have hcompl : (U i₀)ᶜ = ⋃ j ∈ ({i₀}ᶜ : Set ι), U j := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun ⟨j, hj, hxj⟩ hxi ↦ (Set.disjoint_left.mp (hU_disj hj)) hxj hxi⟩
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hK_empty ▸ Set.mem_univ x)
        exact ⟨j, fun hji ↦ hx (hji ▸ hxj), hxj⟩
      rw [hcompl]
      exact isOpen_biUnion fun j _ ↦ hU_open j
    have : ConnectedSpace I := isConnected_iff_connectedSpace.mp (isConnected_Icc ha.le)
    have hUi0_univ : U i₀ = Set.univ := hclopen.eq_univ ⟨_, h0I⟩
    apply hnot; intro x hx
    exact hU_sub i₀ (hUi0_univ ▸ Set.mem_univ (⟨x, hx⟩ : I))
  have : CompleteSpace I := isClosed_Icc.completeSpace_coe
  have : CompleteSpace K := hK_closed.completeSpace_coe
  let F : ι → Set K := fun i ↦ (Subtype.val : K → I) ⁻¹' ((Subtype.val : I → ℝ) ⁻¹' C i)
  have hF_closed : ∀ i, IsClosed (F i) := fun i ↦
    ((hclosed i).preimage continuous_subtype_val).preimage continuous_subtype_val
  have hF_cov : ⋃ i, F i = Set.univ := by
    ext ⟨⟨x, hxI⟩, _⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, F]
    exact Set.mem_iUnion.mp (hcov hxI)
  obtain ⟨i, hi_ne⟩ : ∃ i, (interior (F i)).Nonempty := by
    have hd := dense_iUnion_interior_of_closed hF_closed hF_cov
    have : Nonempty K := hK_ne.coe_sort
    obtain ⟨y, hy⟩ := hd.nonempty
    exact Set.mem_iUnion.mp hy |> fun ⟨i, hi⟩ ↦ ⟨i, y, hi⟩
  obtain ⟨⟨x, hxK⟩, hx_int⟩ := hi_ne
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F i))
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hW_open
  have hxV : (x : ℝ) ∈ V := by
    have : (⟨x, hxK⟩ : K) ∈ (Subtype.val : K → I) ⁻¹' W := by rwa [hW_eq]
    change x ∈ W at this; rwa [← hV_eq] at this
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open (x : ℝ) hxV
  have hK_ball_sub : ∀ z : I, |(z : ℝ) - (x : ℝ)| < δ → z ∉ ⋃ k, U k → (z : ℝ) ∈ C i := by
    intro z hzδ hzK
    have hzV : (z : ℝ) ∈ V := hball (by simpa [Real.dist_eq] using hzδ)
    have hzW : z ∈ W := by rwa [← hV_eq]
    have hzint : (⟨z, hzK⟩ : K) ∈ interior (F i) := by rw [← hW_eq]; exact hzW
    exact (interior_subset hzint : (⟨z, hzK⟩ : K) ∈ F i)
  have hxCi : (x : ℝ) ∈ C i := hK_ball_sub x (by simpa using hδ_pos) hxK
  have hnot_all : ∃ y : I, |(y : ℝ) - (x : ℝ)| < δ ∧ (y : ℝ) ∉ C i := by
    by_contra hall; push Not at hall
    have hxU : x ∈ U i := by
      refine mem_interior.mpr ⟨(Subtype.val : I → ℝ) ⁻¹' Metric.ball (x : ℝ) δ, ?_,
        Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hδ_pos⟩
      intro z hz
      exact hall z (by rw [← Real.dist_eq]; exact Metric.mem_ball.mp hz)
    exact hxK (Set.mem_iUnion.mpr ⟨i, hxU⟩)
  obtain ⟨y, hyδ, hy_notCi⟩ := hnot_all
  have hy_U : y ∈ ⋃ j, U j := by
    by_contra hyK; exact hy_notCi (hK_ball_sub y hyδ hyK)
  obtain ⟨j, hyUj⟩ := Set.mem_iUnion.mp hy_U
  have hji : j ≠ i := fun h ↦ hy_notCi (h ▸ hU_sub j hyUj)
  have hxy_ne : (y : ℝ) ≠ (x : ℝ) := fun heq ↦ hy_notCi (heq ▸ hxCi)
  rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
  · exact sierpinski_right_contradiction hclosed hdisj hji hlt hyδ hyUj hxCi hK_ball_sub
  · -- Reflect `[0, a]` via `t ↦ a - t` and apply `sierpinski_right_contradiction`.
    let refl : ℝ ≃ₜ ℝ := Homeomorph.subLeft a
    let C' : ι → Set ℝ := fun k ↦ refl ⁻¹' C k
    have hC'_closed : ∀ k, IsClosed (C' k) := fun k ↦ (hclosed k).preimage refl.continuous
    have hC'_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C' k₁ ∩ Icc 0 a) (C' k₂ ∩ Icc 0 a) := by
      intro k₁ k₂ hk
      refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have hat : a - t ∈ Icc 0 a := ⟨sub_nonneg.mpr ht1.2.2, sub_le_self a ht1.2.1⟩
      exact (Set.disjoint_left.mp (hdisj hk)) ⟨ht1.1, hat⟩ ⟨ht2.1, hat⟩
    let reflI : I ≃ₜ I :=
      { toFun := fun t ↦ ⟨a - t.1, sub_nonneg.mpr t.2.2, sub_le_self a t.2.1⟩
        invFun := fun t ↦ ⟨a - t.1, sub_nonneg.mpr t.2.2, sub_le_self a t.2.1⟩
        left_inv := fun t ↦ Subtype.ext (sub_sub_cancel a t.1)
        right_inv := fun t ↦ Subtype.ext (sub_sub_cancel a t.1)
        continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _ }
    have hpre_eq (k : ι) :
        (Subtype.val : I → ℝ) ⁻¹' C' k = reflI ⁻¹' ((Subtype.val : I → ℝ) ⁻¹' C k) := by
      ext t; rfl
    have hyUj' : reflI y ∈ interior ((Subtype.val : I → ℝ) ⁻¹' C' j) := by
      rw [hpre_eq j, ← reflI.preimage_interior]
      change reflI (reflI y) ∈ interior ((Subtype.val : I → ℝ) ⁻¹' C j)
      have hinv : reflI (reflI y) = y := reflI.left_inv y
      rwa [hinv]
    refine sierpinski_right_contradiction hC'_closed hC'_disj hji
      (show (reflI y : ℝ) < (reflI x : ℝ) by change a - y.1 < a - x.1; linarith)
      (show |(reflI y : ℝ) - (reflI x : ℝ)| < δ by
        change |(a - y.1) - (a - x.1)| < δ
        rwa [show (a - y.1) - (a - x.1) = -((y : ℝ) - (x : ℝ)) by ring, abs_neg])
      hyUj' (show a - (a - x.1) ∈ C i by simpa using hxCi) ?_
    intro z hzδ hz_not
    have hz_not' : reflI z ∉ ⋃ k, U k := by
      intro hmem
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
      apply hz_not
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [hpre_eq k, ← reflI.preimage_interior]
      exact hk
    have hzδ' : |(reflI z : ℝ) - (x : ℝ)| < δ := by
      change |(a - z.1) - x.1| < δ
      have : |(z : ℝ) - (a - x.1)| < δ := hzδ
      rwa [show (a - z.1) - x.1 = -((z : ℝ) - (a - x.1)) by ring, abs_neg]
    exact hK_ball_sub (reflI z) hzδ' hz_not'

private def glIntAct {d : ℕ} (M : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    PeriodSpace d →ₗ[ℝ] PeriodSpace d where
  toFun z := ((M.map (Int.castRingHom ℝ)).1.mulVec z.1, (M.map (Int.castRingHom ℝ)).1.mulVec z.2)
  map_add' z w := by ext <;> simp [Matrix.mulVec_add]
  map_smul' c z := by ext <;> simp [Matrix.mulVec_smul]

private lemma glIntAct_comm_prodMatTwoRealAct {d : ℕ} (M : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (z : PeriodSpace d) :
    glIntAct M (prodMatTwoRealAct (Fin d → ℝ) B z) =
      prodMatTwoRealAct (Fin d → ℝ) B (glIntAct M z) := by
  ext <;> simp [glIntAct, prodMatTwoRealAct_apply, Matrix.mulVec_add, Matrix.mulVec_smul]

private lemma glIntAct_one {d : ℕ} (z : PeriodSpace d) :
    glIntAct (1 : Matrix.GeneralLinearGroup (Fin d) ℤ) z = z := by
  ext <;> simp [glIntAct]

private lemma glIntAct_mul {d : ℕ} (M N : Matrix.GeneralLinearGroup (Fin d) ℤ) (z : PeriodSpace d) :
    glIntAct (M * N) z = glIntAct M (glIntAct N z) := by
  ext <;> simp [glIntAct, Matrix.mulVec_mulVec]

private lemma glIntAct_inj_matrix {d : ℕ} {M₁ M₂ : Matrix.GeneralLinearGroup (Fin d) ℤ}
    (h : glIntAct M₁ = glIntAct M₂) : M₁ = M₂ := by
  ext i j
  have h1 := congrArg (fun f : PeriodSpace d →ₗ[ℝ] PeriodSpace d ↦ (f (Pi.single j 1, 0)).1 i) h
  simp only [glIntAct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h1
  exact Int.cast_injective h1

/-- If a continuous map `H : Metric.ball z₀ r → PeriodSpace d` agrees at every point with some
integral linear map `glIntAct M`, then it agrees with a single constant `M₀` on the entire ball. -/
private lemma eq_single_glIntAct_on_ball {d : ℕ} {z₀ : PeriodSpace d} {r : ℝ} (hr : 0 < r)
    {H : PeriodSpace d → PeriodSpace d} (hH_cont : ContinuousOn H (Metric.ball z₀ r))
    (hH_cov : ∀ z ∈ Metric.ball z₀ r,
      ∃ M : Matrix.GeneralLinearGroup (Fin d) ℤ, H z = glIntAct M z) :
    ∃ M₀ : Matrix.GeneralLinearGroup (Fin d) ℤ, ∀ z ∈ Metric.ball z₀ r, H z = glIntAct M₀ z := by
  let B : Set (PeriodSpace d) := Metric.ball z₀ r
  let B_half : Set (PeriodSpace d) := Metric.closedBall z₀ (r / 2)
  have hB_half_sub : B_half ⊆ B := Metric.closedBall_subset_ball (half_lt_self hr)
  have : CompleteSpace B_half := Metric.isClosed_closedBall.completeSpace_coe
  let F : Matrix.GeneralLinearGroup (Fin d) ℤ → Set B_half :=
    fun M ↦ {z : B_half | H z.1 = glIntAct M z.1}
  have hF_closed : ∀ M, IsClosed (F M) := fun M ↦
    isClosed_eq (hH_cont.comp_continuous continuous_subtype_val fun z ↦ hB_half_sub z.2)
      ((glIntAct M).continuous_of_finiteDimensional.comp continuous_subtype_val)
  have hF_cov : ⋃ M, F M = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, Set.mem_ofPred_eq]
    exact hH_cov z.1 (hB_half_sub z.2)
  have : Countable (Matrix (Fin d) (Fin d) ℤ) :=
    (Equiv.countable_iff (Matrix.of.symm : Matrix (Fin d) (Fin d) ℤ ≃ (Fin d → Fin d → ℤ))).mpr
      inferInstance
  have : Countable (Matrix.GeneralLinearGroup (Fin d) ℤ) :=
    Function.Injective.countable (f := fun M : Matrix.GeneralLinearGroup (Fin d) ℤ ↦ M.1)
      fun _ _ h ↦ Units.ext h
  have hd := dense_iUnion_interior_of_closed hF_closed hF_cov
  have : Nonempty B_half := ⟨⟨z₀, Metric.mem_closedBall_self (half_pos hr).le⟩⟩
  obtain ⟨z₁_sub, hz₁_mem⟩ := hd.nonempty
  obtain ⟨M₀, hz₁_int⟩ := Set.mem_iUnion.mp hz₁_mem
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F M₀))
  have hz₁_W : z₁_sub.1 ∈ W := by
    have : z₁_sub ∈ (Subtype.val : B_half → PeriodSpace d) ⁻¹' W := by rwa [hW_eq]
    exact this
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp hW_open z₁_sub.1 hz₁_W
  have hball_M₀ : ∀ w ∈ Metric.ball z₁_sub.1 (min ρ (r / 4)) ∩ B_half, H w = glIntAct M₀ w := by
    intro w ⟨hw1, hw2⟩
    have hwW : w ∈ W := hρ_ball (Metric.ball_subset_ball (min_le_left _ _) hw1)
    have hwint : (⟨w, hw2⟩ : B_half) ∈ interior (F M₀) := by rw [← hW_eq]; exact hwW
    exact interior_subset hwint
  have hopen_int : (Metric.ball z₁_sub.1 (min ρ (r / 4)) ∩ Metric.ball z₀ (r / 2)).Nonempty := by
    by_cases hlt : dist z₁_sub.1 z₀ < r / 2
    · exact ⟨z₁_sub.1, Metric.mem_ball_self (lt_min hρ_pos (by positivity)), hlt⟩
    · have hne : z₁_sub.1 ≠ z₀ := fun h ↦ hlt (by simp [h, half_pos hr])
      let η : ℝ := min (min ρ (r / 4)) (r / 2) / 2
      have hη_pos : 0 < η := by positivity
      let t : ℝ := η / dist z₁_sub.1 z₀
      have hdist_pos : 0 < dist z₁_sub.1 z₀ := dist_pos.mpr hne
      have ht_pos : 0 < t := div_pos hη_pos hdist_pos
      have ht_lt1 : t < 1 := by
        rw [div_lt_one hdist_pos]
        have hle : r / 2 ≤ dist z₁_sub.1 z₀ := not_lt.mp hlt
        have : η < r / 2 := (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt
          (half_lt_self (half_pos hr))
        linarith
      let w : PeriodSpace d := (1 - t) • z₁_sub.1 + t • z₀
      refine ⟨w, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : w - z₁_sub.1 = t • (z₀ - z₁_sub.1) := by dsimp [w]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, dist_comm,
          show t * dist z₁_sub.1 z₀ = η from div_mul_cancel₀ _ hdist_pos.ne']
        exact (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans_lt
          (half_lt_self (lt_min hρ_pos (by positivity)))
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : w - z₀ = (1 - t) • (z₁_sub.1 - z₀) := by dsimp [w]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
        have hle : dist z₁_sub.1 z₀ ≤ r / 2 := Metric.mem_closedBall.mp z₁_sub.2
        nlinarith
  obtain ⟨w₀, hw₀⟩ := hopen_int
  have hO_open : IsOpen (Metric.ball z₁_sub.1 (min ρ (r / 4)) ∩ Metric.ball z₀ (r / 2)) :=
    Metric.isOpen_ball.inter Metric.isOpen_ball
  have hO_pos : 0 < (volume : Measure (PeriodSpace d))
      (Metric.ball z₁_sub.1 (min ρ (r / 4)) ∩ Metric.ball z₀ (r / 2)) :=
    hO_open.measure_pos volume ⟨w₀, hw₀⟩
  refine ⟨M₀, fun z₂ hz₂ ↦ ?_⟩
  let BadPair : (Matrix.GeneralLinearGroup (Fin d) ℤ × Matrix.GeneralLinearGroup (Fin d) ℤ) →
      Set (PeriodSpace d) := fun p ↦
    if p.1 = p.2 then ∅
    else ((LinearMap.ker (glIntAct p.1 - glIntAct p.2) ⊔ Submodule.span ℝ {z₂} :
      Submodule ℝ (PeriodSpace d)) : Set (PeriodSpace d))
  have hBad_zero : (volume : Measure (PeriodSpace d)) (⋃ p, BadPair p) = 0 := by
    refine measure_iUnion_null fun ⟨M₁, M₂⟩ ↦ ?_
    dsimp only [BadPair]
    split_ifs with heq
    · simp
    · have : (volume : Measure (PeriodSpace d)).IsAddHaarMeasure :=
        Measure.prod.instIsAddHaarMeasure volume volume
      refine Measure.addHaar_submodule volume _ ?_
      intro htop
      have hfin_tot : Module.finrank ℝ (PeriodSpace d) = 2 * d := by
        rw [Module.finrank_prod, Module.finrank_fin_fun]; omega
      let N : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
        ((M₁.map (Int.castRingHom ℝ)).1 - (M₂.map (Int.castRingHom ℝ)).1).mulVecLin
      have hker_eq : LinearMap.ker (glIntAct M₁ - glIntAct M₂) =
          complexifiedSubspace (LinearMap.ker N) := by
        ext ⟨u, v⟩
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
          mem_complexifiedSubspace_iff, N, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          glIntAct, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
      have hN_ne : N ≠ 0 := by
        intro hN0; apply heq; apply glIntAct_inj_matrix
        refine LinearMap.ext fun z ↦ Prod.ext ?_ ?_
        · have := congrArg (fun f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) ↦ f z.1) hN0
          simpa [glIntAct, N, Matrix.sub_mulVec, sub_eq_zero] using this
        · have := congrArg (fun f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) ↦ f z.2) hN0
          simpa [glIntAct, N, Matrix.sub_mulVec, sub_eq_zero] using this
      have hker_lt : Module.finrank ℝ (LinearMap.ker N) < d := by
        have hlt : LinearMap.ker N ≠ ⊤ := fun hker_top ↦ hN_ne <| LinearMap.ext fun v ↦
          LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
        calc Module.finrank ℝ (LinearMap.ker N)
            < Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_lt hlt
          _ = d := Module.finrank_fin_fun ℝ
      have hker_prod :
          Module.finrank ℝ (LinearMap.ker (glIntAct M₁ - glIntAct M₂)) ≤ 2 * d - 2 := by
        rw [hker_eq, finrank_complexifiedSubspace]; omega
      have hspan_le : Module.finrank ℝ (Submodule.span ℝ ({z₂} : Set (PeriodSpace d))) ≤ 1 := by
        simpa using finrank_span_le_card ({z₂} : Set (PeriodSpace d))
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.ker (glIntAct M₁ - glIntAct M₂))
        (Submodule.span ℝ ({z₂} : Set (PeriodSpace d)))
      rw [htop, finrank_top, hfin_tot] at hsup_eq; omega
  have hdiff_ne : ((Metric.ball z₁_sub.1 (min ρ (r / 4)) ∩ Metric.ball z₀ (r / 2)) \
      ⋃ p, BadPair p).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hO_pos.ne' (measure_mono_null hempty hBad_zero)
  obtain ⟨w, ⟨hw_ball, hw_half⟩, hw_good⟩ := hdiff_ne
  have hw_M₀ : H w = glIntAct M₀ w := hball_M₀ w ⟨hw_ball, Metric.ball_subset_closedBall hw_half⟩
  let seg : ℝ → PeriodSpace d := fun s ↦ (1 - s) • w + s • z₂
  have hseg_B : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ B := fun s hs ↦
    (convex_ball z₀ r) (hB_half_sub (Metric.ball_subset_closedBall hw_half)) hz₂
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hseg_M₀_lt : ∀ a : ℝ, 0 < a → a < 1 → H (seg a) = glIntAct M₀ (seg a) := by
    intro a ha0 ha1
    let C : Matrix.GeneralLinearGroup (Fin d) ℤ → Set ℝ :=
      fun M ↦ {s ∈ Icc 0 a | H (seg s) = glIntAct M (seg s)}
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hC_closed : ∀ M, IsClosed (C M) := fun M ↦ by
      have hcont_on : ContinuousOn (H ∘ seg) (Icc 0 a) :=
        hH_cont.comp hseg_cont.continuousOn fun s hs ↦ hseg_B s ⟨hs.1, hs.2.trans ha1.le⟩
      have hcont_sub : Continuous (fun s : Icc (0 : ℝ) a ↦ H (seg s.1)) :=
        hcont_on.comp_continuous continuous_subtype_val fun s ↦ s.2
      have hclosed_sub : IsClosed {s : Icc (0 : ℝ) a | H (seg s.1) = glIntAct M (seg s.1)} :=
        isClosed_eq hcont_sub ((glIntAct M).continuous_of_finiteDimensional.comp
          (hseg_cont.comp continuous_subtype_val))
      have heq : C M = Subtype.val '' {s : Icc (0 : ℝ) a | H (seg s.1) = glIntAct M (seg s.1)} := by
        ext s; simp [C, and_comm]
      rw [heq]
      exact (isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap) _ hclosed_sub
    have hC_disj : Pairwise fun M₁ M₂ ↦ Disjoint (C M₁ ∩ Icc 0 a) (C M₂ ∩ Icc 0 a) := by
      intro M₁ M₂ hne
      refine Set.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
      have heq : glIntAct M₁ (seg s) = glIntAct M₂ (seg s) := hs1.1.2.symm.trans hs2.1.2
      have hker : seg s ∈ LinearMap.ker (glIntAct M₁ - glIntAct M₂) := by
        simp [LinearMap.mem_ker, heq]
      have hs1_ne : 1 - s ≠ 0 := by linarith [hs1.2.2, ha1]
      have hw_bad : w ∈ (LinearMap.ker (glIntAct M₁ - glIntAct M₂) ⊔
          Submodule.span ℝ ({z₂} : Set (PeriodSpace d))) := by
        have hw_eq : w = (1 - s)⁻¹ • (seg s + (-s) • z₂) := by
          dsimp [seg]; rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero,
            inv_smul_smul₀ hs1_ne]
        rw [hw_eq]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.mem_sup_left hker)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
      exact hw_good (Set.mem_iUnion.mpr ⟨(M₁, M₂), by simp [BadPair, hne, hw_bad]⟩)
    have hC_cov : Icc 0 a ⊆ ⋃ M, C M := fun s hs ↦ by
      obtain ⟨M, hM⟩ := hH_cov (seg s) (hseg_B s ⟨hs.1, hs.2.trans ha1.le⟩)
      exact Set.mem_iUnion.mpr ⟨M, hs, hM⟩
    have h0_mem : (0 : ℝ) ∈ C M₀ := ⟨⟨le_rfl, ha0.le⟩, by simpa [seg] using hw_M₀⟩
    exact (eq_univ_of_countable_disjoint_closed_cover_Icc ha0 hC_closed hC_disj hC_cov h0_mem
      ⟨ha0.le, le_rfl⟩).2
  have hseg_cont_glob : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hlim_seq : Tendsto (fun n : ℕ ↦ seg (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 z₂) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h1
    have hseg1 : seg 1 = z₂ := by simp [seg]
    rw [← hseg1]
    exact hseg_cont_glob.continuousAt.tendsto.comp h1
  have hlim_lhs : Tendsto (fun n : ℕ ↦ H (seg (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (H z₂)) :=
    (hH_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz₂)).tendsto.comp hlim_seq
  have hlim_rhs : Tendsto (fun n : ℕ ↦ glIntAct M₀ (seg (1 - 1 / ((n : ℝ) + 2))))
      atTop (𝓝 (glIntAct M₀ z₂)) :=
    (glIntAct M₀).continuous_of_finiteDimensional.continuousAt.tendsto.comp hlim_seq
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ ?_)
  have hn0 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hn1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  exact (hseg_M₀_lt _ hn0 hn1).symm

/-- Shared chart-rigidity engine: given a continuous group action of `G` on an integral period
manifold `X` with linear representation `ρ : G →* (PeriodSpace d ≃ₗ[ℝ] PeriodSpace d)` commuting
with `glIntAct`, if `g` is path-connected to `1` and acts locally by `ρ` near `1`, then `g` acts
locally in any pair of period charts `(e₁, e₂)` by `ρ g ∘ glIntAct M` for a locally constant
`M ∈ GL(d, ℤ)`. -/
private lemma local_group_linear_of_integralPeriodManifold {d : ℕ} {G X : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G]
    [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    [MulAction G X] [ContinuousSMul G X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    (ρ : G →* (PeriodSpace d ≃ₗ[ℝ] PeriodSpace d))
    (hcomm : ∀ (h : G) (M : Matrix.GeneralLinearGroup (Fin d) ℤ) (z : PeriodSpace d),
      glIntAct M (ρ h z) = ρ h (glIntAct M z))
    (hlocal_one : ∀ e ∈ atlas (PeriodSpace d) X, ∀ x ∈ e.source,
      ∀ᶠ h : G in 𝓝 1, h • x ∈ e.source ∧ e (h • x) = ρ h (e x))
    {g : G} (hpath : ∃ γ : ℝ → G, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = g)
    {e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)}
    (he₁ : e₁ ∈ atlas (PeriodSpace d) X) (he₂ : e₂ ∈ atlas (PeriodSpace d) X)
    {x₀ : X} (hx₀₁ : x₀ ∈ e₁.source) (hx₀₂ : g • x₀ ∈ e₂.source) :
    ∃ (W : Set X) (M : Matrix.GeneralLinearGroup (Fin d) ℤ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ e₁.source ∧ (∀ y ∈ W, g • y ∈ e₂.source) ∧
      ∀ y ∈ W, e₂ (g • y) = ρ g (glIntAct M (e₁ y)) := by
  obtain ⟨γ, hγ_cont, hγ0, hγ1⟩ := hpath
  have hpointwise : ∀ y ∈ e₁.source, g • y ∈ e₂.source →
      ∃ M : Matrix.GeneralLinearGroup (Fin d) ℤ, e₂ (g • y) = ρ g (glIntAct M (e₁ y)) := by
    intro y hy₁ hy₂
    let S : Set (Icc (0 : ℝ) 1) :=
      {s | ∃ e ∈ atlas (PeriodSpace d) X, γ s.1 • y ∈ e.source ∧
        ∃ M : Matrix.GeneralLinearGroup (Fin d) ℤ,
          ρ (γ s.1)⁻¹ (e (γ s.1 • y)) = glIntAct M (e₁ y)}
    have hlocal : ∀ t : Icc (0 : ℝ) 1, ∃ I : Set (Icc (0 : ℝ) 1),
        IsOpen I ∧ t ∈ I ∧ (t ∈ S → I ⊆ S) ∧ (I ∩ S |>.Nonempty → t ∈ S) := by
      intro t
      let et := chartAt (PeriodSpace d) (γ t.1 • y)
      have het_atlas : et ∈ atlas (PeriodSpace d) X := chart_mem_atlas _ _
      have het_mem : γ t.1 • y ∈ et.source := mem_chart_source _ _
      have hlin := hlocal_one et het_atlas (γ t.1 • y) het_mem
      have hcont_mul : Continuous (fun s : Icc (0 : ℝ) 1 ↦ γ s.1 * (γ t.1)⁻¹) :=
        (hγ_cont.comp continuous_subtype_val).mul continuous_const
      have hpre : (fun s : Icc (0 : ℝ) 1 ↦ γ s.1 * (γ t.1)⁻¹) ⁻¹'
          {h : G | h • (γ t.1 • y) ∈ et.source ∧ et (h • (γ t.1 • y)) = ρ h (et (γ t.1 • y))}
          ∈ 𝓝 t :=
        hcont_mul.continuousAt.preimage_mem_nhds (by rw [mul_inv_cancel]; exact hlin)
      obtain ⟨I, hI_sub, hI_open, htI⟩ := mem_nhds_iff.mp hpre
      have hphi_eq : ∀ s ∈ I, γ s.1 • y ∈ et.source ∧
          ρ (γ s.1)⁻¹ (et (γ s.1 • y)) = ρ (γ t.1)⁻¹ (et (γ t.1 • y)) := by
        intro s hs
        obtain ⟨hsrc, hval⟩ := hI_sub hs
        have hact : (γ s.1 * (γ t.1)⁻¹) • (γ t.1 • y) = γ s.1 • y := by
          rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
        rw [hact] at hsrc hval
        refine ⟨hsrc, ?_⟩
        rw [hval]
        change (ρ (γ s.1)⁻¹ * ρ (γ s.1 * (γ t.1)⁻¹)) (et (γ t.1 • y)) = _
        rw [← map_mul, show (γ s.1)⁻¹ * (γ s.1 * (γ t.1)⁻¹) = (γ t.1)⁻¹ by group]
      have hchart_equiv : ∀ (s : Icc (0 : ℝ) 1), γ s.1 • y ∈ et.source →
          (s ∈ S ↔ ∃ M : Matrix.GeneralLinearGroup (Fin d) ℤ,
            ρ (γ s.1)⁻¹ (et (γ s.1 • y)) = glIntAct M (e₁ y)) := by
        intro s hs_et
        refine ⟨fun ⟨e, he, hse, M, hM⟩ ↦ ?_, fun ⟨M, hM⟩ ↦ ⟨et, het_atlas, hs_et, M, hM⟩⟩
        obtain ⟨U, N, _, hyU, _, hUN⟩ := hpm.integral_transitions e et he het_atlas _ ⟨hse, hs_et⟩
        refine ⟨N * M, ?_⟩
        rw [hUN _ hyU]
        change ρ (γ s.1)⁻¹ (glIntAct N (e (γ s.1 • y))) = _
        rw [← hcomm, hM, glIntAct_mul]
      refine ⟨I, hI_open, htI, fun htS s hsI ↦ ?_, fun ⟨s, hsI, hsS⟩ ↦ ?_⟩
      · obtain ⟨M, hM⟩ := (hchart_equiv t het_mem).mp htS
        exact (hchart_equiv s (hphi_eq s hsI).1).mpr ⟨M, (hphi_eq s hsI).2.trans hM⟩
      · obtain ⟨M, hM⟩ := (hchart_equiv s (hphi_eq s hsI).1).mp hsS
        exact (hchart_equiv t het_mem).mpr ⟨M, (hphi_eq s hsI).2.symm.trans hM⟩
    have hS_open : IsOpen S := isOpen_iff_forall_mem_open.mpr fun t ht ↦
      let ⟨I, hIo, htI, hsub, _⟩ := hlocal t; ⟨I, hsub ht, hIo, htI⟩
    have hS_closed : IsClosed S := isOpen_compl_iff.mp <| isOpen_iff_forall_mem_open.mpr fun t ht ↦
      let ⟨I, hIo, htI, _, hrev⟩ := hlocal t
      ⟨I, fun s hsI hsS ↦ ht (hrev ⟨s, hsI, hsS⟩), hIo, htI⟩
    have h0S : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S :=
      ⟨e₁, he₁, by simpa [hγ0] using hy₁, 1, by simp [hγ0, glIntAct_one]⟩
    have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
    have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h0S⟩
    obtain ⟨e, he, hge, M, hM⟩ :=
      hS_univ ▸ Set.mem_univ (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1)
    simp only [hγ1] at hge hM
    obtain ⟨U, N, _, hyU, _, hUN⟩ := hpm.integral_transitions e e₂ he he₂ (g • y) ⟨hge, hy₂⟩
    refine ⟨N * M, ?_⟩
    rw [hUN _ hyU]
    change glIntAct N (e (g • y)) = _
    have he_eq : e (g • y) = ρ g (glIntAct M (e₁ y)) := by
      have h1 := congrArg (ρ g) hM
      change (ρ g * ρ g⁻¹) (e (g • y)) = _ at h1
      rwa [← map_mul, mul_inv_cancel, map_one] at h1
    rw [he_eq, hcomm, glIntAct_mul]
  let W₀ : Set X := e₁.source ∩ (g • ·) ⁻¹' e₂.source
  have hW₀_open : IsOpen W₀ :=
    e₁.open_source.inter (e₂.open_source.preimage (continuous_const_smul g))
  have hO_open : IsOpen (e₁ '' W₀) :=
    e₁.isOpen_image_of_subset_source hW₀_open Set.inter_subset_left
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hO_open (e₁ x₀) ⟨x₀, ⟨hx₀₁, hx₀₂⟩, rfl⟩
  let H : PeriodSpace d → PeriodSpace d := fun z ↦ ρ g⁻¹ (e₂ (g • e₁.symm z))
  have hball_sub_src : ∀ z ∈ Metric.ball (e₁ x₀) r, e₁.symm z ∈ W₀ := fun z hz ↦ by
    obtain ⟨y, hyW₀, rfl⟩ := hr_ball hz
    rwa [e₁.left_inv hyW₀.1]
  have hH_cont : ContinuousOn H (Metric.ball (e₁ x₀) r) :=
    (ρ g⁻¹).toLinearMap.continuous_of_finiteDimensional.comp_continuousOn <|
      e₂.continuousOn.comp ((continuous_const_smul g).comp_continuousOn
        (e₁.continuousOn_symm.mono fun z hz ↦ by
          obtain ⟨y, hyW₀, rfl⟩ := hr_ball hz; exact e₁.map_source hyW₀.1))
        fun z hz ↦ (hball_sub_src z hz).2
  have hH_cov : ∀ z ∈ Metric.ball (e₁ x₀) r,
      ∃ M : Matrix.GeneralLinearGroup (Fin d) ℤ, H z = glIntAct M z := by
    intro z hz
    have hyW₀ := hball_sub_src z hz
    obtain ⟨M, hM⟩ := hpointwise (e₁.symm z) hyW₀.1 hyW₀.2
    refine ⟨M, ?_⟩
    dsimp only [H]
    rw [hM]
    change (ρ g⁻¹ * ρ g) (glIntAct M (e₁ (e₁.symm z))) = _
    rw [← map_mul, inv_mul_cancel, map_one, e₁.right_inv (by
      obtain ⟨y, hy, hyz⟩ := hr_ball hz; rw [← hyz]; exact e₁.map_source hy.1)]
    rfl
  obtain ⟨M₀, hM₀⟩ := eq_single_glIntAct_on_ball hr_pos hH_cont hH_cov
  let W : Set X := e₁.source ∩ e₁ ⁻¹' Metric.ball (e₁ x₀) r
  refine ⟨W, M₀, e₁.continuousOn.isOpen_inter_preimage e₁.open_source Metric.isOpen_ball,
    ⟨hx₀₁, Metric.mem_ball_self hr_pos⟩, Set.inter_subset_left, ?_, ?_⟩
  · intro y ⟨hy1, hy2⟩
    have hmem := hball_sub_src (e₁ y) hy2
    rw [e₁.left_inv hy1] at hmem
    exact hmem.2
  · intro y ⟨hy1, hy2⟩
    have hHy := hM₀ (e₁ y) hy2
    dsimp only [H] at hHy
    rw [e₁.left_inv hy1] at hHy
    have hact := congrArg (ρ g) hHy
    change (ρ g * ρ g⁻¹) (e₂ (g • y)) = _ at hact
    rw [← map_mul, mul_inv_cancel, map_one] at hact
    exact hact

/-- **Global local linearity of `SL(2, ℝ)` in period charts**: on any integral period manifold `X`,
for every `g ∈ SL(2, ℝ)`, any pair of charts `e₁, e₂ ∈ atlas (PeriodSpace d) X`, and any
`x₀ ∈ e₁.source` with `g • x₀ ∈ e₂.source`, there exist an open neighborhood `W` of `x₀` and a
single matrix `M ∈ GL(d, ℤ)` such that `e₂ (g • y) = prodMatTwoRealAct _ g.1 (M (e₁ y))` on `W`. -/
theorem local_sl2_linear_of_integralPeriodManifold {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    (g : SL(2, ℝ)) {e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)}
    (he₁ : e₁ ∈ atlas (PeriodSpace d) X) (he₂ : e₂ ∈ atlas (PeriodSpace d) X)
    {x₀ : X} (hx₀₁ : x₀ ∈ e₁.source) (hx₀₂ : g • x₀ ∈ e₂.source) :
    ∃ (W : Set X) (M : Matrix.GeneralLinearGroup (Fin d) ℤ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ e₁.source ∧ (∀ y ∈ W, g • y ∈ e₂.source) ∧
      ∀ y ∈ W, e₂ (g • y) = prodMatTwoRealAct (Fin d → ℝ) g.1
        ((M.map (Int.castRingHom ℝ)).1.mulVec (e₁ y).1,
          (M.map (Int.castRingHom ℝ)).1.mulVec (e₁ y).2) := by
  have : ContinuousSMul SL(2, ℝ) X := hpm.continuousSMul_sl2
  let ρ : SL(2, ℝ) →* (PeriodSpace d ≃ₗ[ℝ] PeriodSpace d) :=
    { toFun := fun h ↦
        { toLinearMap := prodMatTwoRealAct (Fin d → ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ)
          invFun := prodMatTwoRealAct (Fin d → ℝ) ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
          left_inv := fun z ↦ by
            change (prodMatTwoRealAct (Fin d → ℝ)
                ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)).comp
              (prodMatTwoRealAct (Fin d → ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ)) z = z
            rw [← prodMatTwoRealAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one, prodMatTwoRealAct_one, LinearMap.id_apply]
          right_inv := fun z ↦ by
            change (prodMatTwoRealAct (Fin d → ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ)).comp
              (prodMatTwoRealAct (Fin d → ℝ) ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) z = z
            rw [← prodMatTwoRealAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.SpecialLinearGroup.coe_one, prodMatTwoRealAct_one, LinearMap.id_apply] }
      map_one' := by ext z <;> simp
      map_mul' := fun h₁ h₂ ↦ by ext z <;> simp [prodMatTwoRealAct_mul] }
  exact local_group_linear_of_integralPeriodManifold (A := A) ρ
    (fun h M z ↦ glIntAct_comm_prodMatTwoRealAct M (h : Matrix (Fin 2) (Fin 2) ℝ) z)
    hpm.local_sl2_linear (exists_path_one_sl2 g) he₁ he₂ hx₀₁ hx₀₂

/-- **Global local linearity of $\mathbb{R}_{>0}$ in period charts**: on any integral period
manifold `X`, for every `r : {r : ℝ // 0 < r}`, any pair of charts `e₁, e₂`, and any
`x₀ ∈ e₁.source` with `r • x₀ ∈ e₂.source`, there exist an open neighborhood `W` of `x₀` and a
single matrix `M ∈ GL(d, ℤ)` such that `e₂ (r • y) = ((r : ℝ) • M (e₁ y).1, (r : ℝ) • M (e₁ y).2)`
on `W`. -/
theorem local_posReal_linear_of_integralPeriodManifold {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    (r : {r : ℝ // 0 < r}) {e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)}
    (he₁ : e₁ ∈ atlas (PeriodSpace d) X) (he₂ : e₂ ∈ atlas (PeriodSpace d) X)
    {x₀ : X} (hx₀₁ : x₀ ∈ e₁.source) (hx₀₂ : r • x₀ ∈ e₂.source) :
    ∃ (W : Set X) (M : Matrix.GeneralLinearGroup (Fin d) ℤ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ e₁.source ∧ (∀ y ∈ W, r • y ∈ e₂.source) ∧
      ∀ y ∈ W, e₂ (r • y) =
        ((r : ℝ) • (M.map (Int.castRingHom ℝ)).1.mulVec (e₁ y).1,
          (r : ℝ) • (M.map (Int.castRingHom ℝ)).1.mulVec (e₁ y).2) := by
  have : ContinuousSMul {r : ℝ // 0 < r} X := hpm.isQuadraticConeScaling.continuousSMul
  let ρ : {r : ℝ // 0 < r} →* (PeriodSpace d ≃ₗ[ℝ] PeriodSpace d) :=
    { toFun := fun h ↦
        { toFun := fun z ↦ (h : ℝ) • z
          map_add' := smul_add (h : ℝ)
          map_smul' := fun c z ↦ smul_comm (h : ℝ) c z
          invFun := fun z ↦ (h : ℝ)⁻¹ • z
          left_inv := fun z ↦ inv_smul_smul₀ h.2.ne' z
          right_inv := fun z ↦ smul_inv_smul₀ h.2.ne' z }
      map_one' := by ext z <;> simp
      map_mul' := fun h₁ h₂ ↦ by ext z i <;> simp [mul_smul] <;> ring }
  have hpath : ∃ γ : ℝ → {r : ℝ // 0 < r}, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = r :=
    ⟨fun s ↦ ⟨Real.exp (s * Real.log (r : ℝ)), Real.exp_pos _⟩,
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).subtype_mk _,
      Subtype.ext (by simp), Subtype.ext (by simp [Real.exp_log r.2])⟩
  have : ContinuousMul {r : ℝ // 0 < r} :=
    ⟨((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  exact local_group_linear_of_integralPeriodManifold (A := A) ρ
    (fun h M z ↦ LinearMap.map_smul (glIntAct M) (h : ℝ) z)
    hpm.local_posReal_linear hpath he₁ he₂ hx₀₁ hx₀₂

end PeriodChartLinearity

/-! ### 2. One-dimensional geodesic stable-segment bootstrap -/

section GeodesicSegmentBootstrap

/-- **1D Geodesic Segment Bootstrap**: if `sl2Geodesic t • e.symm (u, v₁)` lies in the half-ball
`Metric.ball c (ρ / 2)` inside a target ball `Metric.ball c ρ ⊆ e_r.target` with local integral
transition matrix `M ∈ GL(d, ℤ)` and contracted displacement
`‖Real.exp (-t) • M (v₂ - v₁)‖ < ρ / 2`, then the entire segment
`s ↦ sl2Geodesic t • e.symm (u, (1 - s) • v₁ + s • v₂)` (`s ∈ [0, 1]`) stays in `e_r.source`
with exact affine period coordinates. -/
theorem periodChart_geodesic_segment_bootstrap {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    {e e_r : OpenPartialHomeomorph X (PeriodSpace d)}
    (he : e ∈ atlas (PeriodSpace d) X) (he_r : e_r ∈ atlas (PeriodSpace d) X)
    {u v₁ v₂ : Fin d → ℝ}
    (hseg_tgt : ∀ s ∈ Icc (0 : ℝ) 1, (u, (1 - s) • v₁ + s • v₂) ∈ e.target)
    {t : ℝ} {c : PeriodSpace d} {ρ : ℝ}
    (hball_tgt : Metric.ball c ρ ⊆ e_r.target)
    {M : Matrix.GeneralLinearGroup (Fin d) ℤ}
    (hM_init : ∃ W : Set X, IsOpen W ∧ e.symm (u, v₁) ∈ W ∧ W ⊆ e.source ∧
      (∀ y ∈ W, sl2Geodesic t • y ∈ e_r.source ∧
        e_r (sl2Geodesic t • y) =
          (Real.exp t • (M.map (Int.castRingHom ℝ)).1.mulVec (e y).1,
            Real.exp (-t) • (M.map (Int.castRingHom ℝ)).1.mulVec (e y).2)))
    (hinit_ball : dist (e_r (sl2Geodesic t • e.symm (u, v₁))) c < ρ / 2)
    (hdisp : ‖Real.exp (-t) • (M.map (Int.castRingHom ℝ)).1.mulVec (v₂ - v₁)‖ < ρ / 2) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      sl2Geodesic t • e.symm (u, (1 - s) • v₁ + s • v₂) ∈ e_r.source ∧
      e_r (sl2Geodesic t • e.symm (u, (1 - s) • v₁ + s • v₂)) =
        (Real.exp t • (M.map (Int.castRingHom ℝ)).1.mulVec u,
          Real.exp (-t) • (M.map (Int.castRingHom ℝ)).1.mulVec ((1 - s) • v₁ + s • v₂)) := by
  have : ContinuousSMul SL(2, ℝ) X := hpm.continuousSMul_sl2
  let z : ℝ → X := fun s ↦ e.symm (u, (1 - s) • v₁ + s • v₂)
  let p : ℝ → PeriodSpace d := fun s ↦
    (Real.exp t • (M.map (Int.castRingHom ℝ)).1.mulVec u,
      Real.exp (-t) • (M.map (Int.castRingHom ℝ)).1.mulVec ((1 - s) • v₁ + s • v₂))
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    e.continuousOn_symm.comp (continuousOn_const.prodMk
      (((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
        (continuousOn_id.smul continuousOn_const))) hseg_tgt
  have hp_cont : Continuous p :=
    Continuous.prodMk continuous_const <| Continuous.const_smul
      (((M.map (Int.castRingHom ℝ)).1.mulVecLin.continuous_of_finiteDimensional).comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))) (Real.exp (-t))
  have hp_zero : p 0 = e_r (sl2Geodesic t • e.symm (u, v₁)) := by
    obtain ⟨W, _, hWmem, _, hWval⟩ := hM_init
    have hval := (hWval (e.symm (u, v₁)) hWmem).2
    have hrt : e (e.symm (u, v₁)) = (u, v₁) :=
      e.right_inv (by simpa using hseg_tgt 0 ⟨le_rfl, zero_le_one⟩)
    rw [hrt] at hval; simpa [p] using hval.symm
  have hp_ball : ∀ s ∈ Icc (0 : ℝ) 1, p s ∈ Metric.ball c ρ := fun s hs ↦ by
    rw [Metric.mem_ball]
    have hsub : p s - p 0 = ((0 : Fin d → ℝ),
        s • (Real.exp (-t) • (M.map (Int.castRingHom ℝ)).1.mulVec (v₂ - v₁))) := by
      ext i
      · simp [p]
      · simp only [p, Prod.snd_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have h0v : (1 - (0 : ℝ)) • v₁ + (0 : ℝ) • v₂ = v₁ := by simp
        rw [h0v]
        have hlin : (M.map (Int.castRingHom ℝ)).1.mulVec ((1 - s) • v₁ + s • v₂) -
            (M.map (Int.castRingHom ℝ)).1.mulVec v₁ =
            s • (M.map (Int.castRingHom ℝ)).1.mulVec (v₂ - v₁) := by
          rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
          congr 1; ext j; simp; ring
        have h1 := congrArg (fun w : Fin d → ℝ ↦ Real.exp (-t) * w i) hlin
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
        linarith
    have hdist0 : dist (p s) (p 0) < ρ / 2 := by
      rw [dist_eq_norm, hsub, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
        Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hdisp
    calc dist (p s) c ≤ dist (p s) (p 0) + dist (p 0) c := dist_triangle _ _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add hdist0 (by rwa [hp_zero])
      _ = ρ := add_halves ρ
  let S : Set (Icc (0 : ℝ) 1) :=
    {s | ∃ W : Set X, IsOpen W ∧ z s.1 ∈ W ∧ W ⊆ e.source ∧
      ∀ y ∈ W, sl2Geodesic t • y ∈ e_r.source ∧
        e_r (sl2Geodesic t • y) =
          (Real.exp t • (M.map (Int.castRingHom ℝ)).1.mulVec (e y).1,
            Real.exp (-t) • (M.map (Int.castRingHom ℝ)).1.mulVec (e y).2)}
  have hS_open : IsOpen S := isOpen_iff_forall_mem_open.mpr fun s ⟨W, hWo, hzsW, hWsub, hWval⟩ ↦ by
    have hcont_sub : Continuous (fun r : Icc (0 : ℝ) 1 ↦ z r.1) :=
      hz_cont.comp_continuous continuous_subtype_val fun r ↦ r.2
    exact ⟨(fun r : Icc (0 : ℝ) 1 ↦ z r.1) ⁻¹' W, fun r hr ↦ ⟨W, hWo, hr, hWsub, hWval⟩,
      hWo.preimage hcont_sub, hzsW⟩
  have hS_closed : IsClosed S := isSeqClosed_iff_isClosed.mp fun seq s_lim hseq hlim ↦ by
    have hcont_sub : Continuous (fun r : Icc (0 : ℝ) 1 ↦ z r.1) :=
      hz_cont.comp_continuous continuous_subtype_val fun r ↦ r.2
    have hlim_g : Tendsto (fun n ↦ sl2Geodesic t • z (seq n).1) atTop
        (𝓝 (sl2Geodesic t • z s_lim.1)) :=
      ((continuous_const_smul (sl2Geodesic t)).comp hcont_sub).continuousAt.tendsto.comp hlim
    have hlim_p : Tendsto (fun n ↦ p (seq n).1) atTop (𝓝 (p s_lim.1)) :=
      (hp_cont.comp continuous_subtype_val).continuousAt.tendsto.comp hlim
    have hlim_symm : Tendsto (fun n ↦ e_r.symm (p (seq n).1)) atTop (𝓝 (e_r.symm (p s_lim.1))) :=
      (e_r.continuousOn_symm.continuousAt
        (e_r.open_target.mem_nhds (hball_tgt (hp_ball s_lim.1 s_lim.2)))).tendsto.comp hlim_p
    have heq_seq : ∀ n, sl2Geodesic t • z (seq n).1 = e_r.symm (p (seq n).1) := fun n ↦ by
      obtain ⟨Wn, _, hzn, _, hWval⟩ := hseq n
      obtain ⟨hsrc, hval⟩ := hWval (z (seq n).1) hzn
      have hrt : e (z (seq n).1) = (u, (1 - (seq n).1) • v₁ + (seq n).1 • v₂) :=
        e.right_inv (hseg_tgt (seq n).1 (seq n).2)
      rw [hrt] at hval
      exact (e_r.left_inv hsrc).symm.trans (congrArg e_r.symm hval)
    have hslim_eq : sl2Geodesic t • z s_lim.1 = e_r.symm (p s_lim.1) :=
      tendsto_nhds_unique hlim_g (hlim_symm.congr fun n ↦ (heq_seq n).symm)
    have hslim_er : sl2Geodesic t • z s_lim.1 ∈ e_r.source := by
      rw [hslim_eq]; exact e_r.map_target (hball_tgt (hp_ball s_lim.1 s_lim.2))
    have hslim_e : z s_lim.1 ∈ e.source := e.map_target (hseg_tgt s_lim.1 s_lim.2)
    obtain ⟨Wstar, Mstar, hWstar_o, hzs_Wstar, hWstar_sub, hWstar_er, hWstar_lin⟩ :=
      local_sl2_linear_of_integralPeriodManifold (A := A) (sl2Geodesic t) he he_r
        hslim_e hslim_er
    have hev : ∀ᶠ n in atTop, z (seq n).1 ∈ Wstar :=
      (hcont_sub.continuousAt.tendsto.comp hlim) (hWstar_o.mem_nhds hzs_Wstar)
    obtain ⟨n₀, hn₀⟩ := hev.exists
    obtain ⟨Wn₀, hWn₀_o, hzn₀_W, _, hWn₀_val⟩ := hseq n₀
    have hM_eq : Mstar = M := by
      have hO_open : IsOpen (e '' (Wstar ∩ Wn₀)) :=
        e.isOpen_image_of_subset_source (hWstar_o.inter hWn₀_o)
          (Set.inter_subset_left.trans hWstar_sub)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hO_open (e (z (seq n₀).1))
        ⟨z (seq n₀).1, ⟨hn₀, hzn₀_W⟩, rfl⟩
      have hagree : ∀ w ∈ Metric.ball (e (z (seq n₀).1)) δ,
          (Mstar.map (Int.castRingHom ℝ)).1.mulVec w.1 =
            (M.map (Int.castRingHom ℝ)).1.mulVec w.1 := by
        intro w hw
        obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hδ_ball hw
        have h1 := hWstar_lin y hy1
        have h2 := (hWn₀_val y hy2).2
        have hfst := congrArg Prod.fst (h1.symm.trans h2)
        simp only [prodMatTwoRealAct_apply, sl2Geodesic_apply, Fin.isValue, true_and,
          zero_ne_one, one_ne_zero, and_false, false_and, ↓reduceIte, zero_smul, add_zero] at hfst
        exact smul_right_injective (Fin d → ℝ) (Real.exp_pos t).ne' hfst
      apply Units.ext; ext i j
      let base := e (z (seq n₀).1)
      let step : Fin d → ℝ := Pi.single j (δ / 2)
      have hw1 : base ∈ Metric.ball base δ := Metric.mem_ball_self hδ_pos
      have hw2 : (base.1 + step, base.2) ∈ Metric.ball base δ := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
          add_sub_cancel_left]
        have hnorm : ‖step‖ = δ / 2 := by
          simp [step, Pi.norm_single, hδ_pos.le]
        rw [hnorm]; exact half_lt_self hδ_pos
      have hdiff : (Mstar.map (Int.castRingHom ℝ)).1.mulVec step =
          (M.map (Int.castRingHom ℝ)).1.mulVec step := by
        have := congrArg₂ (· - ·) (hagree (base.1 + step, base.2) hw2) (hagree base hw1)
        simpa [Matrix.mulVec_add] using this
      have hi := congrArg (fun v : Fin d → ℝ ↦ v i) hdiff
      simp only [step, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
      exact Int.cast_injective (mul_right_cancel₀ (half_pos hδ_pos).ne' hi)
    subst hM_eq
    refine ⟨Wstar, hWstar_o, hzs_Wstar, hWstar_sub, fun y hy ↦ ⟨hWstar_er y hy, ?_⟩⟩
    rw [hWstar_lin y hy]
    ext i <;> simp [prodMatTwoRealAct_apply, sl2Geodesic_apply]
  have h0S : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S := by
    simpa [S, z] using hM_init
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h0S⟩
  intro s hs
  obtain ⟨W, _, hzsW, _, hWval⟩ := hS_univ ▸ Set.mem_univ (⟨s, hs⟩ : Icc (0 : ℝ) 1)
  obtain ⟨hsrc, hval⟩ := hWval (z s) hzsW
  have hrt : e (z s) = (u, (1 - s) • v₁ + s • v₂) := e.right_inv (hseg_tgt s hs)
  rw [hrt] at hval
  exact ⟨hsrc, hval⟩

end GeodesicSegmentBootstrap

end Dynamics
