module

public import PaperLib.Analysis.Gabor.Multidim.Basic

import PaperLib.Analysis.Gabor.Multidim.BoxKernel

/-!
# Ramanathan–Steger Uniform Cube Density for Multidimensional Gabor Orthonormal Bases

Proof of the Ramanathan–Steger / Liu–Wang uniform cube density theorem
(`IsGaborOrthonormalBasisLp.exists_uniform_cube_density`): every multidimensional Gabor
orthonormal basis $\{M_s T_t g\}_{(t, s) \in T \times S}$ of $L^2(\mathbb{R}^d, \mathbb{C})$ has
positive uniform cube densities $D(T), D(S) > 0$ satisfying $D(T) \cdot D(S) = 1$.

## Main declarations

- `Gabor.IsGaborOrthonormalBasisLp.exists_uniform_cube_density`
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Pointwise

namespace Gabor

variable {d : ℕ}

private lemma tsum_prod_subtype_swap {α β : Type*} (p : α → Prop) (q : β → Prop)
    (g : α → β → ℝ≥0∞) :
    (∑' b : {b // q b}, ∑' a : {a // p a}, g a.1 b.1) =
      ∑' ab : {ab : α × β // p ab.1 ∧ q ab.2}, g ab.1.1 ab.1.2 := by
  let e : {b // q b} × {a // p a} ≃ {ab : α × β // p ab.1 ∧ q ab.2} :=
    { toFun := fun x ↦ ⟨(x.2.1, x.1.1), x.2.2, x.1.2⟩
      invFun := fun y ↦ (⟨y.1.2, y.2.2⟩, ⟨y.1.1, y.2.1⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  rw [← Equiv.tsum_eq e]
  exact (tsum_prod' (f := fun x : {b // q b} × {a // p a} ↦ g x.2.1 x.1.1)).symm

private lemma lower_bound_main_term
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (hg1 : ‖g‖ = 1)
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hfinT : (T ∩ closedBox x₀ r).Finite) (hfinS : (S ∩ closedBox ξ₀ r).Finite)
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) :
    (∑' ts : {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r},
      ENNReal.ofReal (‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts.1))‖ ^ 2)) ≤
      ENNReal.ofReal (((T ∩ closedBox x₀ r).ncard : ℝ) * ((S ∩ closedBox ξ₀ r).ncard : ℝ)) := by
  classical
  have hfin_idx : Set.Finite (Set.univ : Set {ts : ↥T × ↥S //
      ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r}) := by
    have hinj : Function.Injective (fun ts : {ts : ↥T × ↥S //
        ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} ↦ (ts.1.1.1, ts.1.2.1)) := by
      rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ heq; cases heq; rfl
    exact (hfinT.prod hfinS).preimage hinj.injOn |>.subset fun ts _ ↦
      ⟨⟨ts.1.1.2, ts.2.1⟩, ⟨ts.1.2.2, ts.2.2⟩⟩
  have : Finite {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} :=
    Set.finite_univ_iff.mp hfin_idx
  have : Fintype {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} :=
    Fintype.ofFinite _
  rw [tsum_fintype]
  calc ∑ ts : {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r},
          ENNReal.ofReal (‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts.1))‖ ^ 2)
      ≤ ∑ _ts : {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r},
          (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun ts _ ↦ by
          have hle1 : ‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts.1))‖ ≤ 1 :=
            (norm_projLp_le E hE _).trans ((norm_freqProjLp_le F hF _).trans
              (by rw [gaborSetSystemLp_apply, LinearIsometryEquiv.norm_map, hg1]))
          have hsq1 : ‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts.1))‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg (projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts.1)))]
          exact (ENNReal.ofReal_le_ofReal hsq1).trans_eq ENNReal.ofReal_one
    _ = (Fintype.card {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} :
          ℝ≥0∞) := by simp
    _ ≤ ENNReal.ofReal (((T ∩ closedBox x₀ r).ncard : ℝ) * ((S ∩ closedBox ξ₀ r).ncard : ℝ)) := by
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcard : Fintype.card {ts : ↥T × ↥S //
            ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} ≤
            (T ∩ closedBox x₀ r).ncard * (S ∩ closedBox ξ₀ r).ncard := by
          rw [Set.ncard_eq_toFinset_card _ hfinT, Set.ncard_eq_toFinset_card _ hfinS,
            ← Finset.card_product]
          exact Finset.card_le_card_of_injOn (fun ts ↦ (ts.1.1.1, ts.1.2.1))
            (fun ts _ ↦ Finset.mem_product.mpr ⟨hfinT.mem_toFinset.mpr ⟨ts.1.1.2, ts.2.1⟩,
              hfinS.mem_toFinset.mpr ⟨ts.1.2.2, ts.2.2⟩⟩)
            (fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ _ ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ _ heq ↦ by cases heq; rfl)
        exact_mod_cast hcard

private lemma lower_bound_caseA
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S)
    {KT KS : ℕ}
    (hKT : ∀ x, (T ∩ closedBox x 1).Finite ∧ (T ∩ closedBox x 1).ncard ≤ KT)
    (hKS : ∀ x, (S ∩ closedBox x 1).Finite ∧ (S ∩ closedBox x 1).ncard ≤ KS)
    {ρ r : ℝ} (hρ : 0 ≤ ρ) (hL : 0 < r - 4 * ρ) (hM : 0 < r - 2 * ρ)
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) :
    let W := (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
    let E := icoBox (x₀ + WithLp.toLp 2 fun _ ↦ 2 * ρ) (r - 4 * ρ)
    let F := icoBox (ξ₀ + WithLp.toLp 2 fun _ ↦ ρ) (r - 2 * ρ)
    (∑' s : {s : ↥S // s.1 ∉ closedBox ξ₀ r}, ∑' t : ↥T,
      ENNReal.ofReal (‖projLp E (measurableSet_icoBox _ _)
        (freqProjLp F (measurableSet_icoBox _ _) (gaborSetSystemLp g T S (t, s.1)))‖ ^ 2)) ≤
      ENNReal.ofReal ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) *
        ‖projLp W (measurableSet_icoBox _ _).compl
          (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g)‖ ^ 2) := by
  let U := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  let v2 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 2 * ρ
  let v1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ ρ
  let W : Set (EuclideanSpace ℝ (Fin d)) := (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
  let E := icoBox (x₀ + v2) (r - 4 * ρ)
  let F := icoBox (ξ₀ + v1) (r - 2 * ρ)
  have hW : MeasurableSet W := (measurableSet_icoBox _ _).compl
  have hE := measurableSet_icoBox (x₀ + v2) (r - 4 * ρ)
  have hF := measurableSet_icoBox (ξ₀ + v1) (r - 2 * ρ)
  have hinnerA : ∀ s : {s : ↥S // s.1 ∉ closedBox ξ₀ r},
      (∑' t : ↥T, ENNReal.ofReal (‖projLp E hE (freqProjLp F hF
        (gaborSetSystemLp g T S (t, s.1)))‖ ^ 2)) ≤
        ENNReal.ofReal ((KT : ℝ) * ((r - 4 * ρ) + 1) ^ d *
          ‖projLp ((-s.1.1) +ᵥ F) (hF.const_vadd (-s.1.1)) (U g)‖ ^ 2) := fun s ↦ by
    have hstep : ∀ t : ↥T, ENNReal.ofReal (‖projLp E hE (freqProjLp F hF
          (gaborSetSystemLp g T S (t, s.1)))‖ ^ 2) = ENNReal.ofReal
        (‖projLp ((-t.1) +ᵥ E) (hE.const_vadd (-t.1))
          (freqProjLp ((-s.1.1) +ᵥ F) (hF.const_vadd (-s.1.1)) g)‖ ^ 2) := fun t ↦ by
      rw [gaborSetSystemLp_apply, freqProjLp_euclidTimeFreqShiftLp,
        euclidTimeFreqShiftLp_apply, projLp_euclidModulateLp, projLp_euclidTranslateLp,
        LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    simp_rw [hstep]
    have h1 := tsum_ofReal_norm_projLp_vadd_le h.countable_left Set.Subset.rfl hKT (x₀ + v2) hL
      MeasurableSet.univ (fun _ _ ↦ Set.subset_univ _)
      (freqProjLp ((-s.1.1) +ᵥ F) (hF.const_vadd (-s.1.1)) g)
    have hnorm_u : ‖projLp Set.univ MeasurableSet.univ
        (freqProjLp ((-s.1.1) +ᵥ F) (hF.const_vadd (-s.1.1)) g)‖ =
        ‖projLp ((-s.1.1) +ᵥ F) (hF.const_vadd (-s.1.1)) (U g)‖ := by
      have : projLp Set.univ MeasurableSet.univ
          (freqProjLp ((-s.1.1) +ᵥ F) (hF.const_vadd (-s.1.1)) g) =
          freqProjLp ((-s.1.1) +ᵥ F) (hF.const_vadd (-s.1.1)) g := Lp.ext
        ((coeFn_projLp Set.univ MeasurableSet.univ _).trans (.of_forall fun _ ↦ by simp))
      rw [this, norm_freqProjLp]
    rwa [hnorm_u] at h1
  have hcovS : ∀ s ∈ S \ closedBox ξ₀ r, (-s) +ᵥ F ⊆ W := fun s hs η hη hmemW ↦ by
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hη
    apply hs.2; rw [mem_closedBox_iff]; intro i
    have hi := mem_icoBox_iff.mp hη i; have hw := mem_icoBox_iff.mp hmemW i
    simp only [PiLp.add_apply, v1, Set.mem_Ico, Set.mem_Icc] at hi hw ⊢
    exact ⟨by linarith [hi.1, hw.2], by linarith [hi.2, hw.1]⟩
  have houter := tsum_ofReal_norm_projLp_vadd_le h.countable_right Set.sdiff_subset hKS
    (ξ₀ + v1) hM hW hcovS (U g)
  have hequivS : (∑' s : {s : ↥S // s.1 ∉ closedBox ξ₀ r},
        ENNReal.ofReal (‖projLp ((-s.1.1) +ᵥ F) (hF.const_vadd (-s.1.1)) (U g)‖ ^ 2)) =
      ∑' s : ↥(S \ closedBox ξ₀ r),
        ENNReal.ofReal (‖projLp ((-s.1) +ᵥ F) (hF.const_vadd (-s.1)) (U g)‖ ^ 2) := by
    let e : {s : ↥S // s.1 ∉ closedBox ξ₀ r} ≃ ↥(S \ closedBox ξ₀ r) :=
      { toFun := fun s ↦ ⟨s.1.1, s.1.2, s.2⟩
        invFun := fun s ↦ ⟨⟨s.1, s.2.1⟩, s.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact Equiv.tsum_eq e (fun s : ↥(S \ closedBox ξ₀ r) ↦
      ENNReal.ofReal (‖projLp ((-s.1) +ᵥ F) (hF.const_vadd (-s.1)) (U g)‖ ^ 2))
  calc ∑' s : {s : ↥S // s.1 ∉ closedBox ξ₀ r}, ∑' t : ↥T,
          ENNReal.ofReal (‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S (t, s.1)))‖ ^ 2)
      ≤ ∑' s : {s : ↥S // s.1 ∉ closedBox ξ₀ r},
          ENNReal.ofReal ((KT : ℝ) * ((r - 4 * ρ) + 1) ^ d) *
            ENNReal.ofReal (‖projLp ((-s.1.1) +ᵥ F) (hF.const_vadd (-s.1.1)) (U g)‖ ^ 2) :=
        tsum_le_tsum fun s ↦ (hinnerA s).trans_eq (ENNReal.ofReal_mul (by positivity))
    _ = ENNReal.ofReal ((KT : ℝ) * ((r - 4 * ρ) + 1) ^ d) *
          ∑' s : ↥(S \ closedBox ξ₀ r),
            ENNReal.ofReal (‖projLp ((-s.1) +ᵥ F) (hF.const_vadd (-s.1)) (U g)‖ ^ 2) := by
        rw [ENNReal.tsum_mul_left, hequivS]
    _ ≤ ENNReal.ofReal ((KT : ℝ) * ((r - 4 * ρ) + 1) ^ d) *
          ENNReal.ofReal ((KS : ℝ) * ((r - 2 * ρ) + 1) ^ d * ‖projLp W hW (U g)‖ ^ 2) := by gcongr
    _ ≤ ENNReal.ofReal ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) * ‖projLp W hW (U g)‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos_r4 : 0 ≤ r - 4 * ρ + 1 := by linarith
        have hpos_r2 : 0 ≤ r - 2 * ρ + 1 := by linarith
        have hp1 : ((r - 4 * ρ) + 1) ^ d ≤ (r + 1) ^ d := by
          have : (r - 4 * ρ) + 1 ≤ r + 1 := by linarith
          exact pow_le_pow_left₀ hpos_r4 this d
        have hp2 : ((r - 2 * ρ) + 1) ^ d ≤ (r + 1) ^ d := by
          have : (r - 2 * ρ) + 1 ≤ r + 1 := by linarith
          exact pow_le_pow_left₀ hpos_r2 this d
        have hpow : ((r - 4 * ρ) + 1) ^ d * ((r - 2 * ρ) + 1) ^ d ≤ (r + 1) ^ (2 * d) := by
          have hr1_nn : 0 ≤ r + 1 := by linarith
          rw [show 2 * d = d + d by omega, pow_add]
          exact mul_le_mul hp1 hp2 (pow_nonneg hpos_r2 d) (pow_nonneg hr1_nn d)
        calc (KT : ℝ) * ((r - 4 * ρ) + 1) ^ d *
                ((KS : ℝ) * ((r - 2 * ρ) + 1) ^ d * ‖projLp W hW (U g)‖ ^ 2)
            = (KT : ℝ) * (KS : ℝ) * (((r - 4 * ρ) + 1) ^ d * ((r - 2 * ρ) + 1) ^ d) *
                ‖projLp W hW (U g)‖ ^ 2 := by ring
          _ ≤ (KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) * ‖projLp W hW (U g)‖ ^ 2 := by gcongr

private lemma lower_bound_caseB1
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S)
    {KT KS : ℕ}
    (hKT : ∀ x, (T ∩ closedBox x 1).Finite ∧ (T ∩ closedBox x 1).ncard ≤ KT)
    (hKS : ∀ x, (S ∩ closedBox x 1).Finite ∧ (S ∩ closedBox x 1).ncard ≤ KS)
    {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr_pos : 0 < r) (hM : 0 < r - 2 * ρ)
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) :
    let W := (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
    let E := icoBox (x₀ + WithLp.toLp 2 fun _ ↦ 2 * ρ) (r - 4 * ρ)
    let E' := icoBox (x₀ + WithLp.toLp 2 fun _ ↦ ρ) (r - 2 * ρ)
    let F := icoBox (ξ₀ + WithLp.toLp 2 fun _ ↦ ρ) (r - 2 * ρ)
    (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
      ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, ENNReal.ofReal
        (‖projLp E (measurableSet_icoBox _ _) (freqProjLp F (measurableSet_icoBox _ _)
          (projLp E' (measurableSet_icoBox _ _) (gaborSetSystemLp g T S (t.1, s.1))))‖ ^ 2)) ≤
      ENNReal.ofReal ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) *
        ‖projLp W (measurableSet_icoBox _ _).compl g‖ ^ 2) := by
  classical
  let v1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ ρ
  let v2 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 2 * ρ
  let W : Set (EuclideanSpace ℝ (Fin d)) := (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
  let E := icoBox (x₀ + v2) (r - 4 * ρ)
  let E' := icoBox (x₀ + v1) (r - 2 * ρ)
  let F := icoBox (ξ₀ + v1) (r - 2 * ρ)
  have hW : MeasurableSet W := (measurableSet_icoBox _ _).compl
  have hE := measurableSet_icoBox (x₀ + v2) (r - 4 * ρ)
  have hE' := measurableSet_icoBox (x₀ + v1) (r - 2 * ρ)
  have hF := measurableSet_icoBox (ξ₀ + v1) (r - 2 * ρ)
  have hfinS := (ncard_closedBox_le hKS ξ₀ hr_pos.le).1
  have hcovT : ∀ t ∈ T \ closedBox x₀ r, (-t) +ᵥ E' ⊆ W := fun t ht y hy hmemW ↦ by
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hy
    apply ht.2; rw [mem_closedBox_iff]; intro i
    have hi := mem_icoBox_iff.mp hy i; have hw := mem_icoBox_iff.mp hmemW i
    simp only [PiLp.add_apply, v1, Set.mem_Ico, Set.mem_Icc] at hi hw ⊢
    exact ⟨by linarith [hi.1, hw.2], by linarith [hi.2, hw.1]⟩
  have hinner1 : ∀ s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
      ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, ENNReal.ofReal
        (‖projLp E hE (freqProjLp F hF (projLp E' hE'
          (gaborSetSystemLp g T S (t.1, s.1))))‖ ^ 2) ≤
        ENNReal.ofReal ((KT : ℝ) * ((r - 2 * ρ) + 1) ^ d * ‖projLp W hW g‖ ^ 2) := fun s ↦ by
    have hle_t : ∀ t : {t : ↥T // t.1 ∉ closedBox x₀ r}, ENNReal.ofReal
          (‖projLp E hE (freqProjLp F hF (projLp E' hE'
            (gaborSetSystemLp g T S (t.1, s.1))))‖ ^ 2) ≤
        ENNReal.ofReal (‖projLp ((-t.1.1) +ᵥ E') (hE'.const_vadd (-t.1.1)) g‖ ^ 2) := fun t ↦ by
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      calc ‖projLp E hE (freqProjLp F hF (projLp E' hE' (gaborSetSystemLp g T S (t.1, s.1))))‖
          ≤ ‖projLp E' hE' (gaborSetSystemLp g T S (t.1, s.1))‖ :=
            (norm_projLp_le E hE _).trans (norm_freqProjLp_le F hF _)
        _ = ‖projLp ((-t.1.1) +ᵥ E') (hE'.const_vadd (-t.1.1)) g‖ := by
            rw [gaborSetSystemLp_apply, euclidTimeFreqShiftLp_apply, projLp_euclidModulateLp,
              projLp_euclidTranslateLp, LinearIsometryEquiv.norm_map,
              LinearIsometryEquiv.norm_map]
    let e : {t : ↥T // t.1 ∉ closedBox x₀ r} ≃ ↥(T \ closedBox x₀ r) :=
      { toFun := fun t ↦ ⟨t.1.1, t.1.2, t.2⟩
        invFun := fun t ↦ ⟨⟨t.1, t.2.1⟩, t.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    calc ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, ENNReal.ofReal
          (‖projLp E hE (freqProjLp F hF (projLp E' hE'
            (gaborSetSystemLp g T S (t.1, s.1))))‖ ^ 2)
        ≤ ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r},
            ENNReal.ofReal (‖projLp ((-t.1.1) +ᵥ E') (hE'.const_vadd (-t.1.1)) g‖ ^ 2) :=
          tsum_le_tsum hle_t
      _ = ∑' t : ↥(T \ closedBox x₀ r),
            ENNReal.ofReal (‖projLp ((-t.1) +ᵥ E') (hE'.const_vadd (-t.1)) g‖ ^ 2) :=
          Equiv.tsum_eq e (fun t : ↥(T \ closedBox x₀ r) ↦
            ENNReal.ofReal (‖projLp ((-t.1) +ᵥ E') (hE'.const_vadd (-t.1)) g‖ ^ 2))
      _ ≤ ENNReal.ofReal ((KT : ℝ) * ((r - 2 * ρ) + 1) ^ d * ‖projLp W hW g‖ ^ 2) :=
          tsum_ofReal_norm_projLp_vadd_le h.countable_left Set.sdiff_subset hKT
            (x₀ + v1) hM hW hcovT g
  have hfin_sidx : Set.Finite (Set.univ : Set {s : ↥S // s.1 ∈ closedBox ξ₀ r}) :=
    (hfinS.preimage (Subtype.val_injective.comp Subtype.val_injective).injOn).subset
      fun s _ ↦ ⟨s.1.2, s.2⟩
  have : Finite {s : ↥S // s.1 ∈ closedBox ξ₀ r} := Set.finite_univ_iff.mp hfin_sidx
  have : Fintype {s : ↥S // s.1 ∈ closedBox ξ₀ r} := Fintype.ofFinite _
  have hcardS : Fintype.card {s : ↥S // s.1 ∈ closedBox ξ₀ r} ≤ (S ∩ closedBox ξ₀ r).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfinS]
    exact Finset.card_le_card_of_injOn (fun s ↦ s.1.1)
      (fun s _ ↦ hfinS.mem_toFinset.mpr ⟨s.1.2, s.2⟩)
      (fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ heq ↦ by cases heq; rfl)
  dsimp only [W, E, E', F]
  rw [tsum_fintype]
  calc ∑ s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
          ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, ENNReal.ofReal
            (‖projLp E hE (freqProjLp F hF (projLp E' hE'
              (gaborSetSystemLp g T S (t.1, s.1))))‖ ^ 2)
      ≤ ∑ _s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
          ENNReal.ofReal ((KT : ℝ) * ((r - 2 * ρ) + 1) ^ d * ‖projLp W hW g‖ ^ 2) :=
        Finset.sum_le_sum fun s _ ↦ hinner1 s
    _ = (Fintype.card {s : ↥S // s.1 ∈ closedBox ξ₀ r} : ℝ≥0∞) *
          ENNReal.ofReal ((KT : ℝ) * ((r - 2 * ρ) + 1) ^ d * ‖projLp W hW g‖ ^ 2) := by simp
    _ ≤ ENNReal.ofReal ((KS : ℝ) * (r + 1) ^ d) *
          ENNReal.ofReal ((KT : ℝ) * ((r - 2 * ρ) + 1) ^ d * ‖projLp W hW g‖ ^ 2) := by
        gcongr; rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal
          ((Nat.cast_le.mpr hcardS).trans (ncard_closedBox_le hKS ξ₀ hr_pos.le).2)
    _ ≤ ENNReal.ofReal ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) * ‖projLp W hW g‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hp2 : ((r - 2 * ρ) + 1) ^ d ≤ (r + 1) ^ d :=
          pow_le_pow_left₀ (by linarith) (by linarith) d
        calc (KS : ℝ) * (r + 1) ^ d *
                ((KT : ℝ) * ((r - 2 * ρ) + 1) ^ d * ‖projLp W hW g‖ ^ 2)
            ≤ (KS : ℝ) * (r + 1) ^ d * ((KT : ℝ) * (r + 1) ^ d * ‖projLp W hW g‖ ^ 2) := by
              gcongr
          _ = (KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) * ‖projLp W hW g‖ ^ 2 := by
              rw [show 2 * d = d + d by omega, pow_add]; ring

private lemma lower_bound_caseB2
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S)
    {ρ r : ℝ} (hρ : 0 < ρ) (hL : 0 < r - 4 * ρ) (hM : 0 < r - 2 * ρ)
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) :
    let E := icoBox (x₀ + WithLp.toLp 2 fun _ ↦ 2 * ρ) (r - 4 * ρ)
    let E' := icoBox (x₀ + WithLp.toLp 2 fun _ ↦ ρ) (r - 2 * ρ)
    let F := icoBox (ξ₀ + WithLp.toLp 2 fun _ ↦ ρ) (r - 2 * ρ)
    (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
      ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, ENNReal.ofReal
        (‖projLp E (measurableSet_icoBox _ _) (freqProjLp F (measurableSet_icoBox _ _)
          (projLp E'ᶜ (measurableSet_icoBox _ _).compl
            (gaborSetSystemLp g T S (t.1, s.1))))‖ ^ 2)) ≤
      ENNReal.ofReal ((r - 4 * ρ) ^ d * ((d : ℝ) * (2 / ρ) * (4 * (r - 2 * ρ)) ^ (d - 1))) := by
  let v1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ ρ
  let v2 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 2 * ρ
  let E := icoBox (x₀ + v2) (r - 4 * ρ)
  let E' := icoBox (x₀ + v1) (r - 2 * ρ)
  let F := icoBox (ξ₀ + v1) (r - 2 * ρ)
  let f2 : ↥T × ↥S → ℝ≥0∞ := fun ts ↦ ENNReal.ofReal
    (‖projLp E (measurableSet_icoBox _ _) (freqProjLp F (measurableSet_icoBox _ _)
      (projLp E'ᶜ (measurableSet_icoBox _ _).compl (gaborSetSystemLp g T S ts)))‖ ^ 2)
  have hle_all : (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
        ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f2 (t.1, s.1)) ≤ ∑' ts : ↥T × ↥S, f2 ts := by
    conv_rhs => rw [tsum_prod', tsum_comm]
    have h1 : ∀ s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
        ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f2 (t.1, s.1) ≤ ∑' t : ↥T, f2 (t, s.1) :=
      fun s ↦ tsum_comp_le_tsum_of_injective Subtype.val_injective (fun t ↦ f2 (t, s.1))
    exact (tsum_le_tsum h1).trans
      (tsum_comp_le_tsum_of_injective Subtype.val_injective (fun s ↦ ∑' t : ↥T, f2 (t, s)))
  have hE'_eq : icoBox ((x₀ + v2) - WithLp.toLp 2 fun _ : Fin d ↦ ρ)
      ((r - 4 * ρ) + 2 * ρ) = E' := by
    ext y; dsimp only [E']; simp only [mem_icoBox_iff]; refine forall_congr' fun i ↦ ?_
    simp only [v1, v2, PiLp.add_apply, PiLp.sub_apply, Set.mem_Ico]
    constructor <;> (rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩)
  have hsinc := tsum_ofReal_norm_projLp_freqProjLp_compl_le h.hilbertBasis
    (x₀ + v2) (ξ₀ + v1) hL hM hρ
  simp only [IsGaborOrthonormalBasisLp.hilbertBasis_apply] at hsinc
  have hf2_eq : (∑' ts : ↥T × ↥S, f2 ts) = ∑' ts : ↥T × ↥S, ENNReal.ofReal
      (‖projLp E (measurableSet_icoBox _ _) (freqProjLp F (measurableSet_icoBox _ _) (projLp
        (icoBox ((x₀ + v2) - WithLp.toLp 2 fun _ : Fin d ↦ ρ) ((r - 4 * ρ) + 2 * ρ))ᶜ
        (measurableSet_icoBox _ _).compl (gaborSetSystemLp g T S ts)))‖ ^ 2) := by
    refine tsum_congr fun ts ↦ ?_; dsimp only [f2]
    rw [projLp_congr (E₁ := E'ᶜ) _ (measurableSet_icoBox _ _).compl
      (congrArg compl hE'_eq.symm)]
  rw [hf2_eq] at hle_all
  exact hle_all.trans hsinc

private lemma uniform_product_lower_bound
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S)
    {KT KS : ℕ}
    (hKT : ∀ x, (T ∩ closedBox x 1).Finite ∧ (T ∩ closedBox x 1).ncard ≤ KT)
    (hKS : ∀ x, (S ∩ closedBox x 1).Finite ∧ (S ∩ closedBox x 1).ncard ≤ KS)
    {ρ r : ℝ} (hρ : 1 ≤ ρ) (hr8 : 8 * ρ ≤ r) (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) :
    (r - 4 * ρ) ^ d * (r - 2 * ρ) ^ d ≤
      ((T ∩ closedBox x₀ r).ncard : ℝ) * ((S ∩ closedBox ξ₀ r).ncard : ℝ) +
      (KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) *
        (‖projLp (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
            (measurableSet_icoBox _ _).compl
            (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g)‖ ^ 2 +
          2 * ‖projLp (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
            (measurableSet_icoBox _ _).compl g‖ ^ 2) +
      2 * ((r - 4 * ρ) ^ d * ((d : ℝ) * (2 / ρ) * (4 * (r - 2 * ρ)) ^ (d - 1))) := by
  classical
  let U := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  let W : Set (EuclideanSpace ℝ (Fin d)) := (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
  have hW : MeasurableSet W := (measurableSet_icoBox _ _).compl
  have hr_pos : 0 < r := by linarith
  have hL : 0 < r - 4 * ρ := by linarith
  have hM : 0 < r - 2 * ρ := by linarith
  let v2 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 2 * ρ
  let v1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ ρ
  let E := icoBox (x₀ + v2) (r - 4 * ρ)
  let E' := icoBox (x₀ + v1) (r - 2 * ρ)
  let F := icoBox (ξ₀ + v1) (r - 2 * ρ)
  have hE := measurableSet_icoBox (x₀ + v2) (r - 4 * ρ)
  have hE' := measurableSet_icoBox (x₀ + v1) (r - 2 * ρ)
  have hF := measurableSet_icoBox (ξ₀ + v1) (r - 2 * ρ)
  have htr := tsum_ofReal_norm_projLp_freqProjLp_sq h.hilbertBasis (x₀ + v2) (ξ₀ + v1) hL hM
  simp only [IsGaborOrthonormalBasisLp.hilbertBasis_apply] at htr
  let f : ↥T × ↥S → ℝ≥0∞ := fun ts ↦
    ENNReal.ofReal (‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts))‖ ^ 2)
  have hsplit : ∑' ts : ↥T × ↥S, f ts ≤
      (∑' ts : {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r}, f ts.1) +
      (∑' s : {s : ↥S // s.1 ∉ closedBox ξ₀ r}, ∑' t : ↥T, f (t, s.1)) +
      (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
        ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f (t.1, s.1)) := by
    rw [tsum_prod', tsum_comm, tsum_split_pred (fun s : ↥S ↦ s.1 ∈ closedBox ξ₀ r)]
    have hT_eq : ∀ s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
        ∑' t : ↥T, f (t, s.1) =
        (∑' t : {t : ↥T // t.1 ∈ closedBox x₀ r}, f (t.1, s.1)) +
        (∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f (t.1, s.1)) := fun s ↦
      tsum_split_pred (fun t : ↥T ↦ t.1 ∈ closedBox x₀ r) (fun t ↦ f (t, s.1))
    simp_rw [hT_eq]
    have hS_add : (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
          ((∑' t : {t : ↥T // t.1 ∈ closedBox x₀ r}, f (t.1, s.1)) +
            ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f (t.1, s.1))) =
        (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
          ∑' t : {t : ↥T // t.1 ∈ closedBox x₀ r}, f (t.1, s.1)) +
        (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
          ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f (t.1, s.1)) :=
      Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
    have hswap := tsum_prod_subtype_swap (fun t : ↥T ↦ t.1 ∈ closedBox x₀ r)
      (fun s : ↥S ↦ s.1 ∈ closedBox ξ₀ r) (fun t s ↦ f (t, s))
    rw [hS_add, ← hswap]
    abel_nf; exact le_rfl
  have hmain_le := lower_bound_main_term h.norm_eq_one
    (ncard_closedBox_le hKT x₀ hr_pos.le).1 (ncard_closedBox_le hKS ξ₀ hr_pos.le).1 E hE F hF
  have hcaseA_le := lower_bound_caseA h hKT hKS (by linarith) hL hM x₀ ξ₀
  have hcaseB_le : (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
        ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f (t.1, s.1)) ≤
      ENNReal.ofReal (2 * ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) * ‖projLp W hW g‖ ^ 2)) +
      ENNReal.ofReal
        (2 * ((r - 4 * ρ) ^ d * ((d : ℝ) * (2 / ρ) * (4 * (r - 2 * ρ)) ^ (d - 1)))) := by
    let f1 : ↥T × ↥S → ℝ≥0∞ := fun ts ↦ ENNReal.ofReal
      (‖projLp E hE (freqProjLp F hF (projLp E' hE' (gaborSetSystemLp g T S ts)))‖ ^ 2)
    let f2 : ↥T × ↥S → ℝ≥0∞ := fun ts ↦ ENNReal.ofReal
      (‖projLp E hE (freqProjLp F hF (projLp E'ᶜ hE'.compl (gaborSetSystemLp g T S ts)))‖ ^ 2)
    have hptB : ∀ ts : ↥T × ↥S, f ts ≤ 2 * f1 ts + 2 * f2 ts := fun ts ↦ by
      dsimp only [f, f1, f2]
      let u1 := projLp E hE (freqProjLp F hF (projLp E' hE' (gaborSetSystemLp g T S ts)))
      let u2 := projLp E hE (freqProjLp F hF (projLp E'ᶜ hE'.compl (gaborSetSystemLp g T S ts)))
      have hdecomp : projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts)) = u1 + u2 := by
        dsimp only [u1, u2]; rw [← map_add, ← map_add, projLp_add_compl]
      have hsq : ‖u1 + u2‖ ^ 2 ≤ 2 * ‖u1‖ ^ 2 + 2 * ‖u2‖ ^ 2 := by
        have htri : ‖u1 + u2‖ ^ 2 ≤ (‖u1‖ + ‖u2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u1 u2) 2
        nlinarith [sq_nonneg (‖u1‖ - ‖u2‖)]
      rw [hdecomp]
      calc ENNReal.ofReal (‖u1 + u2‖ ^ 2)
          ≤ ENNReal.ofReal (2 * ‖u1‖ ^ 2 + 2 * ‖u2‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq
        _ = 2 * ENNReal.ofReal (‖u1‖ ^ 2) + 2 * ENNReal.ofReal (‖u2‖ ^ 2) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have hB1 := lower_bound_caseB1 h hKT hKS (by linarith : 0 ≤ ρ) hr_pos hM x₀ ξ₀
    have hB2 := lower_bound_caseB2 h (by linarith : 0 < ρ) hL hM x₀ ξ₀
    calc ∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
            ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f (t.1, s.1)
        ≤ ∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
            ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, (2 * f1 (t.1, s.1) + 2 * f2 (t.1, s.1)) :=
          tsum_le_tsum fun s ↦ tsum_le_tsum fun t ↦ hptB (t.1, s.1)
      _ = 2 * (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
            ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f1 (t.1, s.1)) +
          2 * (∑' s : {s : ↥S // s.1 ∈ closedBox ξ₀ r},
            ∑' t : {t : ↥T // t.1 ∉ closedBox x₀ r}, f2 (t.1, s.1)) := by
          simp_rw [tsum_add, ENNReal.tsum_mul_left]
      _ ≤ 2 * ENNReal.ofReal ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) * ‖projLp W hW g‖ ^ 2) +
          2 * ENNReal.ofReal
            ((r - 4 * ρ) ^ d * ((d : ℝ) * (2 / ρ) * (4 * (r - 2 * ρ)) ^ (d - 1))) := by gcongr
      _ = ENNReal.ofReal (2 * ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) * ‖projLp W hW g‖ ^ 2)) +
          ENNReal.ofReal (2 * ((r - 4 * ρ) ^ d *
            ((d : ℝ) * (2 / ρ) * (4 * (r - 2 * ρ)) ^ (d - 1)))) := by
          simp only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hcomb_enn : ENNReal.ofReal ((r - 4 * ρ) ^ d * (r - 2 * ρ) ^ d) ≤
      ENNReal.ofReal ((((T ∩ closedBox x₀ r).ncard : ℝ) * ((S ∩ closedBox ξ₀ r).ncard : ℝ)) +
        ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) *
          (‖projLp W hW (U g)‖ ^ 2 + 2 * ‖projLp W hW g‖ ^ 2)) +
        2 * ((r - 4 * ρ) ^ d * ((d : ℝ) * (2 / ρ) * (4 * (r - 2 * ρ)) ^ (d - 1)))) := by
    rw [← htr]
    calc ∑' ts : ↥T × ↥S, f ts
        ≤ _ := hsplit
      _ ≤ ENNReal.ofReal (((T ∩ closedBox x₀ r).ncard : ℝ) * ((S ∩ closedBox ξ₀ r).ncard : ℝ)) +
          ENNReal.ofReal ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) * ‖projLp W hW (U g)‖ ^ 2) +
          (ENNReal.ofReal (2 * ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) * ‖projLp W hW g‖ ^ 2)) +
          ENNReal.ofReal (2 * ((r - 4 * ρ) ^ d *
            ((d : ℝ) * (2 / ρ) * (4 * (r - 2 * ρ)) ^ (d - 1))))) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb_enn

private lemma uniform_product_upper_bound
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S)
    {KT KS : ℕ}
    (hKT : ∀ x, (T ∩ closedBox x 1).Finite ∧ (T ∩ closedBox x 1).ncard ≤ KT)
    (hKS : ∀ x, (S ∩ closedBox x 1).Finite ∧ (S ∩ closedBox x 1).ncard ≤ KS)
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (x₀ ξ₀ : EuclideanSpace ℝ (Fin d))
    (hδ : ‖projLp (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ (measurableSet_icoBox _ _).compl g‖ +
        ‖projLp (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ (measurableSet_icoBox _ _).compl
          (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g)‖ < 1) :
    ((T ∩ closedBox x₀ r).ncard : ℝ) / r ^ d * (((S ∩ closedBox ξ₀ r).ncard : ℝ) / r ^ d) ≤
      (1 + 2 * ρ / r) ^ (2 * d) *
        ((1 - (‖projLp (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
            (measurableSet_icoBox _ _).compl g‖ +
          ‖projLp (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ (measurableSet_icoBox _ _).compl
            (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g)‖)) ^ 2)⁻¹ := by
  classical
  let U := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  let W : Set (EuclideanSpace ℝ (Fin d)) := (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
  have hW : MeasurableSet W := (measurableSet_icoBox _ _).compl
  have hg1 := h.norm_eq_one
  have hfinT := (ncard_closedBox_le hKT x₀ hr.le).1
  have hfinS := (ncard_closedBox_le hKS ξ₀ hr.le).1
  have hL : 0 < r + 2 * ρ := by linarith
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ ρ
  let E := icoBox (x₀ - v) (r + 2 * ρ)
  let F := icoBox (ξ₀ - v) (r + 2 * ρ)
  have hE := measurableSet_icoBox (x₀ - v) (r + 2 * ρ)
  have hF := measurableSet_icoBox (ξ₀ - v) (r + 2 * ρ)
  have htr := tsum_ofReal_norm_projLp_freqProjLp_sq h.hilbertBasis (x₀ - v) (ξ₀ - v) hL hL
  simp only [IsGaborOrthonormalBasisLp.hilbertBasis_apply] at htr
  let δ := ‖projLp W hW g‖ + ‖projLp W hW (U g)‖
  have hterm_lo : ∀ ts : {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r},
      (1 - δ) ^ 2 ≤ ‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts.1))‖ ^ 2 := by
    rintro ⟨⟨⟨t, ht⟩, ⟨s, hs⟩⟩, htB, hsB⟩
    have hsubT : ((-t) +ᵥ E)ᶜ ⊆ W := fun y hy hyin ↦ hy (by
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
      dsimp only [E]; rw [mem_icoBox_iff]; intro i
      have hti := mem_closedBox_iff.mp htB i
      have hyi := mem_icoBox_iff.mp hyin i
      simp only [PiLp.add_apply, PiLp.sub_apply, v, Set.mem_Ico, Set.mem_Icc] at hti hyi ⊢
      exact ⟨by linarith [hti.1, hyi.1], by linarith [hti.2, hyi.2]⟩)
    have hsubS : ((-s) +ᵥ F)ᶜ ⊆ W := fun η hη hηin ↦ hη (by
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
      dsimp only [F]; rw [mem_icoBox_iff]; intro i
      have hsi := mem_closedBox_iff.mp hsB i
      have hηi := mem_icoBox_iff.mp hηin i
      simp only [PiLp.add_apply, PiLp.sub_apply, v, Set.mem_Ico, Set.mem_Icc] at hsi hηi ⊢
      exact ⟨by linarith [hsi.1, hηi.1], by linarith [hsi.2, hηi.2]⟩)
    let e := gaborSetSystemLp g T S (⟨t, ht⟩, ⟨s, hs⟩)
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]; rw [gaborSetSystemLp_apply, LinearIsometryEquiv.norm_map, hg1]
    have hdiff : e - projLp E hE (freqProjLp F hF e) =
        projLp Eᶜ hE.compl e + projLp E hE (freqProjLp Fᶜ hF.compl e) := by
      have h1 := projLp_add_compl E hE e
      have h2 := freqProjLp_add_compl F hF e
      have h3 : projLp E hE e = projLp E hE (freqProjLp F hF e) +
          projLp E hE (freqProjLp Fᶜ hF.compl e) := by rw [← map_add, h2]
      have h4 : e = projLp E hE (freqProjLp F hF e) + projLp E hE (freqProjLp Fᶜ hF.compl e) +
          projLp Eᶜ hE.compl e := by rw [← h3, h1]
      rw [sub_eq_iff_eq_add]
      nth_rw 1 [h4]
      abel
    have hEc : ‖projLp Eᶜ hE.compl e‖ ≤ ‖projLp W hW g‖ := by
      have hvadd : (-t) +ᵥ Eᶜ = ((-t) +ᵥ E)ᶜ := Set.vadd_set_compl
      calc ‖projLp Eᶜ hE.compl e‖
          = ‖projLp ((-t) +ᵥ Eᶜ) (hE.compl.const_vadd (-t)) g‖ := by
            dsimp only [e]
            rw [gaborSetSystemLp_apply, euclidTimeFreqShiftLp_apply, projLp_euclidModulateLp,
              projLp_euclidTranslateLp, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        _ ≤ ‖projLp W hW g‖ := norm_projLp_mono _ hW (by rw [hvadd]; exact hsubT) g
    have hFc : ‖projLp E hE (freqProjLp Fᶜ hF.compl e)‖ ≤ ‖projLp W hW (U g)‖ := by
      have hvadd : (-s) +ᵥ Fᶜ = ((-s) +ᵥ F)ᶜ := Set.vadd_set_compl
      calc ‖projLp E hE (freqProjLp Fᶜ hF.compl e)‖
          ≤ ‖freqProjLp Fᶜ hF.compl e‖ := norm_projLp_le E hE _
        _ = ‖projLp ((-s) +ᵥ Fᶜ) (hF.compl.const_vadd (-s)) (U g)‖ := by
            dsimp only [e]
            rw [gaborSetSystemLp_apply, freqProjLp_euclidTimeFreqShiftLp,
              LinearIsometryEquiv.norm_map, norm_freqProjLp]
        _ ≤ ‖projLp W hW (U g)‖ := norm_projLp_mono _ hW (by rw [hvadd]; exact hsubS) (U g)
    have hdist : ‖e - projLp E hE (freqProjLp F hF e)‖ ≤ δ := by
      rw [hdiff]; exact (norm_add_le _ _).trans (add_le_add hEc hFc)
    have hge : 1 - δ ≤ ‖projLp E hE (freqProjLp F hF e)‖ := by
      have htri := norm_le_norm_sub_add e (projLp E hE (freqProjLp F hF e))
      linarith
    exact pow_le_pow_left₀ (by linarith) hge 2
  have hfin_idx : Set.Finite (Set.univ : Set {ts : ↥T × ↥S //
      ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r}) := by
    have hinj : Function.Injective (fun ts : {ts : ↥T × ↥S //
        ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} ↦ (ts.1.1.1, ts.1.2.1)) := by
      rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ heq; cases heq; rfl
    exact (hfinT.prod hfinS).preimage hinj.injOn |>.subset fun ts _ ↦
      ⟨⟨ts.1.1.2, ts.2.1⟩, ⟨ts.1.2.2, ts.2.2⟩⟩
  have : Finite {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} :=
    Set.finite_univ_iff.mp hfin_idx
  have : Fintype {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} :=
    Fintype.ofFinite _
  have hcard_eq : Fintype.card {ts : ↥T × ↥S //
      ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} =
      (T ∩ closedBox x₀ r).ncard * (S ∩ closedBox ξ₀ r).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfinT, Set.ncard_eq_toFinset_card _ hfinS,
      ← Finset.card_product]
    refine Finset.card_bij (fun ts _ ↦ (ts.1.1.1, ts.1.2.1))
      (fun ts _ ↦ Finset.mem_product.mpr ⟨hfinT.mem_toFinset.mpr ⟨ts.1.1.2, ts.2.1⟩,
        hfinS.mem_toFinset.mpr ⟨ts.1.2.2, ts.2.2⟩⟩)
      (fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ _ ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ _ heq ↦ by cases heq; rfl)
      (fun p hp ↦ ?_)
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases hfinT.mem_toFinset.mp h1 with ⟨ht, htb⟩
    rcases hfinS.mem_toFinset.mp h2 with ⟨hs, hsb⟩
    exact ⟨⟨(⟨p.1, ht⟩, ⟨p.2, hs⟩), htb, hsb⟩, Finset.mem_univ _, rfl⟩
  have hsum_le : ENNReal.ofReal
      (((T ∩ closedBox x₀ r).ncard : ℝ) * ((S ∩ closedBox ξ₀ r).ncard : ℝ) * (1 - δ) ^ 2) ≤
      ENNReal.ofReal ((r + 2 * ρ) ^ d * (r + 2 * ρ) ^ d) := by
    rw [← htr]
    calc ENNReal.ofReal (((T ∩ closedBox x₀ r).ncard : ℝ) *
            ((S ∩ closedBox ξ₀ r).ncard : ℝ) * (1 - δ) ^ 2)
        = (Fintype.card {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r} :
            ℝ≥0∞) * ENNReal.ofReal ((1 - δ) ^ 2) := by
          rw [hcard_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            Nat.cast_mul]
      _ = ∑ _ts : {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r},
            ENNReal.ofReal ((1 - δ) ^ 2) := by simp
      _ ≤ ∑ ts : {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r},
            ENNReal.ofReal (‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts.1))‖ ^ 2) :=
          Finset.sum_le_sum fun ts _ ↦ ENNReal.ofReal_le_ofReal (hterm_lo ts)
      _ = ∑' ts : {ts : ↥T × ↥S // ts.1.1 ∈ closedBox x₀ r ∧ ts.2.1 ∈ closedBox ξ₀ r},
            ENNReal.ofReal (‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts.1))‖ ^ 2) :=
          (tsum_fintype _).symm
      _ ≤ ∑' ts : ↥T × ↥S,
            ENNReal.ofReal (‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts))‖ ^ 2) :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun ts ↦ ENNReal.ofReal
              (‖projLp E hE (freqProjLp F hF (gaborSetSystemLp g T S ts))‖ ^ 2))
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_le
  have hpos_den : 0 < r ^ (2 * d) * (1 - δ) ^ 2 :=
    mul_pos (pow_pos hr (2 * d)) (sq_pos_of_pos (by linarith))
  have h1 := div_le_div_of_nonneg_right hreal hpos_den.le
  have hLHS : (((T ∩ closedBox x₀ r).ncard : ℝ) * ((S ∩ closedBox ξ₀ r).ncard : ℝ) *
      (1 - δ) ^ 2) / (r ^ (2 * d) * (1 - δ) ^ 2) =
      ((T ∩ closedBox x₀ r).ncard : ℝ) / r ^ d * (((S ∩ closedBox ξ₀ r).ncard : ℝ) / r ^ d) := by
    rw [mul_div_mul_right _ _ (sq_pos_of_pos (by linarith : 0 < 1 - δ)).ne',
      show 2 * d = d + d by omega, pow_add, mul_div_mul_comm]
  have hRHS : ((r + 2 * ρ) ^ d * (r + 2 * ρ) ^ d) / (r ^ (2 * d) * (1 - δ) ^ 2) =
      (1 + 2 * ρ / r) ^ (2 * d) * ((1 - δ) ^ 2)⁻¹ := by
    rw [← pow_add, show d + d = 2 * d by omega, div_mul_eq_div_div,
      div_eq_mul_inv _ ((1 - δ) ^ 2), ← div_pow, add_div, div_self hr.ne']
  rwa [hLHS, hRHS] at h1

private lemma uniform_product_tendsto_one_lower_sinc {d : ℕ} (hd : 1 ≤ d)
    {ρ₂ r : ℝ} (hρ₂ : 1 ≤ ρ₂) (h8 : 8 * ρ₂ ≤ r) :
    (2 * ((r - 4 * ρ₂) ^ d * ((d : ℝ) * (2 / ρ₂) * (4 * (r - 2 * ρ₂)) ^ (d - 1)))) / r ^ (2 * d) ≤
      2 * ((d : ℝ) * (2 / ρ₂) * (4 : ℝ) ^ (d - 1)) / r := by
  have hr_pos : 0 < r := by linarith
  have hr4 : 0 ≤ r - 4 * ρ₂ := by linarith
  have hr2 : 0 ≤ r - 2 * ρ₂ := by linarith
  have hpow_le : (r - 4 * ρ₂) ^ d * (4 * (r - 2 * ρ₂)) ^ (d - 1) ≤
      4 ^ (d - 1) * r ^ (2 * d - 1) := by
    rw [mul_pow]
    calc (r - 4 * ρ₂) ^ d * (4 ^ (d - 1) * (r - 2 * ρ₂) ^ (d - 1))
        ≤ r ^ d * (4 ^ (d - 1) * r ^ (d - 1)) :=
          mul_le_mul (pow_le_pow_left₀ hr4 (by linarith) d)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr2 (by linarith) (d - 1)) (by positivity))
            (by positivity) (by positivity)
      _ = 4 ^ (d - 1) * r ^ (2 * d - 1) := by
          rw [mul_left_comm, ← pow_add, show d + (d - 1) = 2 * d - 1 by omega]
  have hfrac : r ^ (2 * d - 1) / r ^ (2 * d) = r⁻¹ := by
    nth_rw 2 [show 2 * d = (2 * d - 1) + 1 by omega]
    rw [pow_succ]; field_simp [hr_pos.ne']
  have hnum_le :
      2 * ((r - 4 * ρ₂) ^ d * ((d : ℝ) * (2 / ρ₂) * (4 * (r - 2 * ρ₂)) ^ (d - 1))) ≤
        2 * ((d : ℝ) * (2 / ρ₂) * (4 ^ (d - 1) * r ^ (2 * d - 1))) := by
    have h1 : (r - 4 * ρ₂) ^ d * ((d : ℝ) * (2 / ρ₂) * (4 * (r - 2 * ρ₂)) ^ (d - 1)) =
        (d : ℝ) * (2 / ρ₂) * ((r - 4 * ρ₂) ^ d * (4 * (r - 2 * ρ₂)) ^ (d - 1)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)) zero_le_two
  calc (2 * ((r - 4 * ρ₂) ^ d * ((d : ℝ) * (2 / ρ₂) * (4 * (r - 2 * ρ₂)) ^ (d - 1)))) /
          r ^ (2 * d)
      ≤ (2 * ((d : ℝ) * (2 / ρ₂) * (4 ^ (d - 1) * r ^ (2 * d - 1)))) / r ^ (2 * d) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = 2 * ((d : ℝ) * (2 / ρ₂) * (4 : ℝ) ^ (d - 1)) * (r ^ (2 * d - 1) / r ^ (2 * d)) := by ring
    _ = 2 * ((d : ℝ) * (2 / ρ₂) * (4 : ℝ) ^ (d - 1)) / r := by rw [hfrac, ← div_eq_mul_inv]

private lemma uniform_product_tendsto_one
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S)
    (hd : 1 ≤ d) :
    ∀ ε > 0, ∃ R ≥ (1 : ℝ), ∀ r ≥ R, ∀ x₀ ξ₀ : EuclideanSpace ℝ (Fin d),
      |((T ∩ closedBox x₀ r).ncard : ℝ) / r ^ d *
        (((S ∩ closedBox ξ₀ r).ncard : ℝ) / r ^ d) - 1| < ε := by
  obtain ⟨KT, hKT⟩ := h.exists_unit_cube_card_bound_left
  obtain ⟨KS, hKS⟩ := h.exists_unit_cube_card_bound_right
  have hboxT : ∀ x, (T ∩ closedBox x 1).Finite ∧ (T ∩ closedBox x 1).ncard ≤ KT := by
    simpa only [closedBox_def] using hKT
  have hboxS : ∀ x, (S ∩ closedBox x 1).Finite ∧ (S ∩ closedBox x 1).ncard ≤ KS := by
    simpa only [closedBox_def] using hKS
  let U := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  let W (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
    (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
  have hW_meas : ∀ ρ, MeasurableSet (W ρ) := fun ρ ↦ (measurableSet_icoBox _ _).compl
  have hlim_g := tendsto_norm_projLp_compl_icoBox g
  have hlim_fg := tendsto_norm_projLp_compl_icoBox (U g)
  intro ε hε
  have hlim_sum : Tendsto (fun ρ : ℝ ↦
      ‖projLp (W ρ) (hW_meas ρ) g‖ + ‖projLp (W ρ) (hW_meas ρ) (U g)‖) atTop (𝓝 0) := by
    simpa only [add_zero] using hlim_g.add hlim_fg
  have hlim_inv : Tendsto (fun ρ : ℝ ↦
      ((1 - (‖projLp (W ρ) (hW_meas ρ) g‖ + ‖projLp (W ρ) (hW_meas ρ) (U g)‖)) ^ 2)⁻¹)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun ρ : ℝ ↦
        (1 - (‖projLp (W ρ) (hW_meas ρ) g‖ + ‖projLp (W ρ) (hW_meas ρ) (U g)‖)) ^ 2)
        atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_sum).pow 2
    simpa using h1.inv₀ one_ne_zero
  obtain ⟨ρ₁, hρ₁_ge, hρ₁_lt, hρ₁_inv⟩ : ∃ ρ₁ ≥ (1 : ℝ),
      ‖projLp (W ρ₁) (hW_meas ρ₁) g‖ + ‖projLp (W ρ₁) (hW_meas ρ₁) (U g)‖ < 1 ∧
      ((1 - (‖projLp (W ρ₁) (hW_meas ρ₁) g‖ + ‖projLp (W ρ₁) (hW_meas ρ₁) (U g)‖)) ^ 2)⁻¹ <
        1 + ε / 2 :=
    ((eventually_ge_atTop 1).and ((hlim_sum.eventually (gt_mem_nhds one_pos)).and
      (hlim_inv.eventually (gt_mem_nhds (by linarith))))).exists
  have hlim_tail : Tendsto (fun ρ : ℝ ↦
      (KT : ℝ) * (KS : ℝ) * 2 ^ (2 * d) *
        (‖projLp (W ρ) (hW_meas ρ) (U g)‖ ^ 2 + 2 * ‖projLp (W ρ) (hW_meas ρ) g‖ ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ ↦
        ‖projLp (W ρ) (hW_meas ρ) (U g)‖ ^ 2 + 2 * ‖projLp (W ρ) (hW_meas ρ) g‖ ^ 2)
        atTop (𝓝 0) := by
      simpa using (hlim_fg.pow 2).add ((tendsto_const_nhds (x := (2 : ℝ))).mul (hlim_g.pow 2))
    simpa using (tendsto_const_nhds (x := (KT : ℝ) * (KS : ℝ) * 2 ^ (2 * d))).mul h1
  obtain ⟨ρ₂, hρ₂_ge, hρ₂_lt⟩ : ∃ ρ₂ ≥ (1 : ℝ),
      (KT : ℝ) * (KS : ℝ) * 2 ^ (2 * d) *
        (‖projLp (W ρ₂) (hW_meas ρ₂) (U g)‖ ^ 2 + 2 * ‖projLp (W ρ₂) (hW_meas ρ₂) g‖ ^ 2) <
        ε / 3 :=
    ((eventually_ge_atTop 1).and (hlim_tail.eventually (gt_mem_nhds (by positivity)))).exists
  have hlim_up_geom : Tendsto (fun r : ℝ ↦ (1 + 2 * ρ₁ / r) ^ (2 * d)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun r : ℝ ↦ 2 * ρ₁ / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow (2 * d)
  have hlim_lo_geom : Tendsto (fun r : ℝ ↦
      (1 - 4 * ρ₂ / r) ^ d * (1 - 2 * ρ₂ / r) ^ d) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ ↦ 4 * ρ₂ / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun r : ℝ ↦ 2 * ρ₂ / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow d).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h2).pow d)
  have hlim_sinc : Tendsto (fun r : ℝ ↦
      2 * ((d : ℝ) * (2 / ρ₂) * (4 : ℝ) ^ (d - 1)) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  let c₁ := ((1 - (‖projLp (W ρ₁) (hW_meas ρ₁) g‖ + ‖projLp (W ρ₁) (hW_meas ρ₁) (U g)‖)) ^ 2)⁻¹
  have hlim_up_prod : Tendsto (fun r : ℝ ↦ (1 + 2 * ρ₁ / r) ^ (2 * d) * c₁) atTop (𝓝 c₁) := by
    simpa using hlim_up_geom.mul (tendsto_const_nhds (x := c₁))
  obtain ⟨R, hR_ge, hR_ρ2, hR_up, hR_lo, hR_sinc⟩ :
      ∃ R : ℝ, (1 : ℝ) ≤ R ∧ 8 * ρ₂ ≤ R ∧
        (∀ r ≥ R, (1 + 2 * ρ₁ / r) ^ (2 * d) * c₁ < 1 + ε) ∧
        (∀ r ≥ R, 1 - ε / 3 < (1 - 4 * ρ₂ / r) ^ d * (1 - 2 * ρ₂ / r) ^ d) ∧
        (∀ r ≥ R, 2 * ((d : ℝ) * (2 / ρ₂) * (4 : ℝ) ^ (d - 1)) / r < ε / 3) := by
    obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp
      (hlim_up_prod.eventually (gt_mem_nhds (by linarith : c₁ < 1 + ε)))
    obtain ⟨R2, hR2⟩ := Filter.eventually_atTop.mp
      (hlim_lo_geom.eventually (lt_mem_nhds (by linarith : 1 - ε / 3 < 1)))
    obtain ⟨R3, hR3⟩ := Filter.eventually_atTop.mp
      (hlim_sinc.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))
    refine ⟨max (max 1 (8 * ρ₂)) (max R1 (max R2 R3)),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      fun r hr ↦ hR1 r (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)),
      fun r hr ↦ hR2 r (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hr))),
      fun r hr ↦ hR3 r (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hr)))⟩
  refine ⟨R, hR_ge, fun r hr x₀ ξ₀ ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos (hR_ge.trans hr)
  rw [abs_lt]; constructor
  · have hr8 : 8 * ρ₂ ≤ r := hR_ρ2.trans hr
    have hcomb := uniform_product_lower_bound h hboxT hboxS hρ₂_ge hr8 x₀ ξ₀
    have hdiv := div_le_div_of_nonneg_right hcomb (pow_pos hr_pos (2 * d)).le
    have hLHS : ((r - 4 * ρ₂) ^ d * (r - 2 * ρ₂) ^ d) / r ^ (2 * d) =
        (1 - 4 * ρ₂ / r) ^ d * (1 - 2 * ρ₂ / r) ^ d := by
      rw [show 2 * d = d + d by omega, pow_add, mul_div_mul_comm, ← div_pow, ← div_pow,
        sub_div, sub_div, div_self hr_pos.ne']
    have hmain_div : (((T ∩ closedBox x₀ r).ncard : ℝ) * ((S ∩ closedBox ξ₀ r).ncard : ℝ)) /
        r ^ (2 * d) = ((T ∩ closedBox x₀ r).ncard : ℝ) / r ^ d *
          (((S ∩ closedBox ξ₀ r).ncard : ℝ) / r ^ d) := by
      rw [show 2 * d = d + d by omega, pow_add, mul_div_mul_comm]
    have htail_div : ((KT : ℝ) * (KS : ℝ) * (r + 1) ^ (2 * d) *
        (‖projLp (W ρ₂) (hW_meas ρ₂) (U g)‖ ^ 2 + 2 * ‖projLp (W ρ₂) (hW_meas ρ₂) g‖ ^ 2)) /
        r ^ (2 * d) < ε / 3 := by
      have hrat : (r + 1) ^ (2 * d) / r ^ (2 * d) ≤ 2 ^ (2 * d) := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hr_pos]; linarith) (2 * d)
      calc _ = (KT : ℝ) * (KS : ℝ) * ((r + 1) ^ (2 * d) / r ^ (2 * d)) *
              (‖projLp (W ρ₂) (hW_meas ρ₂) (U g)‖ ^ 2 +
                2 * ‖projLp (W ρ₂) (hW_meas ρ₂) g‖ ^ 2) := by ring
        _ ≤ (KT : ℝ) * (KS : ℝ) * 2 ^ (2 * d) *
              (‖projLp (W ρ₂) (hW_meas ρ₂) (U g)‖ ^ 2 +
                2 * ‖projLp (W ρ₂) (hW_meas ρ₂) g‖ ^ 2) := by gcongr
        _ < ε / 3 := hρ₂_lt
    have hsinc_div := (uniform_product_tendsto_one_lower_sinc hd hρ₂_ge hr8).trans_lt (hR_sinc r hr)
    rw [hLHS, add_div, add_div, hmain_div] at hdiv
    linarith [hR_lo r hr]
  · have hup := uniform_product_upper_bound h hboxT hboxS (by linarith) hr_pos x₀ ξ₀ hρ₁_lt
    linarith [hR_up r hr]

private lemma tiling_bounds_closedBox_lower
    {A : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ} (hd : 1 ≤ d)
    (hK : ∀ x, (A ∩ closedBox x 1).Finite ∧ (A ∩ closedBox x 1).ncard ≤ K)
    {r R' L : ℝ} (hr : 2 ≤ r) (hR' : r ≤ R')
    (hL : ∀ x, L ≤ ((A ∩ closedBox x r).ncard : ℝ) / r ^ d) :
    (1 - r / R') ^ d * (L - (d : ℝ) * (K : ℝ) * 2 ^ (d - 1) / r) ≤
      ((A ∩ closedBox 0 R').ncard : ℝ) / R' ^ d := by
  have hr_pos : 0 < r := by linarith
  have hR'_pos : 0 < R' := by linarith
  let m := ⌊R' / r⌋₊
  have hm_ge : (m : ℝ) * r ≤ R' :=
    (le_div_iff₀ hr_pos).mp (Nat.floor_le (div_nonneg hR'_pos.le hr_pos.le))
  have hm_lt : R' < ((m + 1 : ℕ) : ℝ) * r := by
    have := Nat.lt_floor_add_one (R' / r)
    rw [div_lt_iff₀ hr_pos] at this; push_cast; linarith
  have hm_lo : 1 - r / R' ≤ (m : ℝ) * r / R' := by
    rw [sub_le_iff_le_add, ← add_div, one_le_div hR'_pos]
    push_cast at hm_lt; linarith
  let tile (k : Fin d → Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
    A ∩ closedBox (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) * r) (r - 1)
  have hsub : (⋃ k : Fin d → Fin m, tile k) ⊆ A ∩ closedBox 0 R' := by
    rintro y hy
    obtain ⟨k, hyA, hyB⟩ := Set.mem_iUnion.mp hy
    refine ⟨hyA, mem_closedBox_iff.mpr fun i ↦ ?_⟩
    have hi := mem_closedBox_iff.mp hyB i
    have hki : ((k i : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (k i).isLt
    simp only [PiLp.zero_apply, zero_add, Set.mem_Icc] at hi ⊢
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (k i : ℕ)], by nlinarith [hi.2, hki, hm_ge]⟩
  have hdisj : Pairwise (Function.onFun Disjoint tile) := by
    intro k₁ k₂ hne
    obtain ⟨i, hi⟩ : ∃ i, k₁ i ≠ k₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    change Disjoint (tile k₁) (tile k₂)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have h1 := mem_closedBox_iff.mp hy1.2 i
    have h2 := mem_closedBox_iff.mp hy2.2 i
    simp only [Set.mem_Icc] at h1 h2
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have hstep : ((k₁ i : ℕ) : ℝ) + 1 ≤ ((k₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith [h1.2, h2.1, hstep]
    · have hstep : ((k₂ i : ℕ) : ℝ) + 1 ≤ ((k₁ i : ℕ) : ℝ) := by exact_mod_cast hgt
      nlinarith [h2.2, h1.1, hstep]
  have hfin_tot := (ncard_closedBox_le hK 0 hR'_pos.le).1
  have hcard_ge : ∑ k : Fin d → Fin m, (tile k).ncard ≤ (A ∩ closedBox 0 R').ncard := by
    classical
    have hfin_k : ∀ k, (tile k).Finite := fun k ↦ (ncard_closedBox_le hK _ (by linarith)).1
    rw [Set.ncard_eq_toFinset_card _ hfin_tot]
    have hsub_fin : (Finset.univ.biUnion fun k : Fin d → Fin m ↦ (hfin_k k).toFinset) ⊆
        hfin_tot.toFinset := fun y hy ↦ by
      rcases Finset.mem_biUnion.mp hy with ⟨k, _, hyk⟩
      exact hfin_tot.mem_toFinset.mpr
        (hsub (Set.mem_iUnion.mpr ⟨k, (hfin_k k).mem_toFinset.mp hyk⟩))
    calc ∑ k : Fin d → Fin m, (tile k).ncard
        = ∑ k : Fin d → Fin m, (hfin_k k).toFinset.card :=
          Finset.sum_congr rfl fun k _ ↦ Set.ncard_eq_toFinset_card _ (hfin_k k)
      _ = (Finset.univ.biUnion fun k : Fin d → Fin m ↦ (hfin_k k).toFinset).card := by
          rw [Finset.card_biUnion]
          intro k₁ _ k₂ _ hne
          change Disjoint ((hfin_k k₁).toFinset) ((hfin_k k₂).toFinset)
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact Set.disjoint_left.mp (hdisj hne) ((hfin_k k₁).mem_toFinset.mp hy1)
            ((hfin_k k₂).mem_toFinset.mp hy2)
      _ ≤ hfin_tot.toFinset.card := Finset.card_le_card hsub_fin
  have hterm_ge : ∀ k : Fin d → Fin m,
      L * r ^ d - (d : ℝ) * (K : ℝ) * (2 * r) ^ (d - 1) ≤ ((tile k).ncard : ℝ) := fun k ↦ by
    let xk : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) * r
    have h1 : L * r ^ d ≤ ((A ∩ closedBox xk r).ncard : ℝ) :=
      (le_div_iff₀ (pow_pos hr_pos d)).mp (hL xk)
    have h2 := ncard_closedBox_sub_le hK xk (by linarith : (1 : ℝ) ≤ r)
    have h3 : (r + 1) ^ (d - 1) ≤ (2 * r) ^ (d - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
    have h4 : (d : ℝ) * (K : ℝ) * (r + 1) ^ (d - 1) ≤ (d : ℝ) * (K : ℝ) * (2 * r) ^ (d - 1) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    change _ ≤ ((A ∩ closedBox xk (r - 1)).ncard : ℝ)
    linarith
  have hsumR : (m : ℝ) ^ d * (L * r ^ d - (d : ℝ) * (K : ℝ) * (2 * r) ^ (d - 1)) ≤
      ((A ∩ closedBox 0 R').ncard : ℝ) := by
    calc (m : ℝ) ^ d * (L * r ^ d - (d : ℝ) * (K : ℝ) * (2 * r) ^ (d - 1))
        = ∑ _k : Fin d → Fin m, (L * r ^ d - (d : ℝ) * (K : ℝ) * (2 * r) ^ (d - 1)) := by
          simp; ring
      _ ≤ ∑ k : Fin d → Fin m, ((tile k).ncard : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm_ge k
      _ ≤ ((A ∩ closedBox 0 R').ncard : ℝ) := by exact_mod_cast hcard_ge
  have hdiv := div_le_div_of_nonneg_right hsumR (pow_pos hR'_pos d).le
  have h2r : (2 * r) ^ (d - 1) / r ^ d ≤ 2 ^ (d - 1) / r := by
    cases d with
    | zero => omega
    | succ n =>
      rw [Nat.add_sub_cancel, mul_pow, pow_succ]
      have hpos : (0 : ℝ) < r ^ n := pow_pos hr_pos n
      field_simp [hpos.ne', hr_pos.ne']
      exact le_rfl
  have hfact : ((m : ℝ) ^ d * (L * r ^ d - (d : ℝ) * (K : ℝ) * (2 * r) ^ (d - 1))) / R' ^ d =
      ((m : ℝ) * r / R') ^ d * (L - (d : ℝ) * (K : ℝ) * ((2 * r) ^ (d - 1) / r ^ d)) := by
    rw [mul_div_assoc, div_pow, mul_pow]
    field_simp [(pow_pos hr_pos d).ne', (pow_pos hR'_pos d).ne']; ring
  rw [hfact] at hdiv
  by_cases hsign : 0 ≤ L - (d : ℝ) * (K : ℝ) * 2 ^ (d - 1) / r
  · have hfac1 : (1 - r / R') ^ d ≤ ((m : ℝ) * r / R') ^ d :=
      pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hR'_pos]; exact hR') hm_lo d
    have hfac2 : L - (d : ℝ) * (K : ℝ) * 2 ^ (d - 1) / r ≤
        L - (d : ℝ) * (K : ℝ) * ((2 * r) ^ (d - 1) / r ^ d) := by
      have := mul_le_mul_of_nonneg_left h2r (by positivity : 0 ≤ (d : ℝ) * (K : ℝ))
      linarith [show (d : ℝ) * (K : ℝ) * (2 ^ (d - 1) / r) =
        (d : ℝ) * (K : ℝ) * 2 ^ (d - 1) / r by ring]
    exact (mul_le_mul hfac1 hfac2 hsign (by positivity)).trans hdiv
  · push Not at hsign
    have hnonpos : (1 - r / R') ^ d * (L - (d : ℝ) * (K : ℝ) * 2 ^ (d - 1) / r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (pow_nonneg (by rw [sub_nonneg, div_le_one hR'_pos]; exact hR') d) hsign.le
    exact hnonpos.trans (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hR'_pos.le d))

private lemma tiling_bounds_closedBox_upper {A : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ}
    (hK : ∀ x, (A ∩ closedBox x 1).Finite ∧ (A ∩ closedBox x 1).ncard ≤ K)
    {r R' U : ℝ} (hr : 2 ≤ r) (hR' : r ≤ R')
    (hU : ∀ x, ((A ∩ closedBox x r).ncard : ℝ) / r ^ d ≤ U) :
    ((A ∩ closedBox 0 R').ncard : ℝ) / R' ^ d ≤ U * (1 + r / R') ^ d := by
  have hr_pos : 0 < r := by linarith
  have hR'_pos : 0 < R' := by linarith
  let m := ⌊R' / r⌋₊
  have hm_hi : ((m + 1 : ℕ) : ℝ) * r / R' ≤ 1 + r / R' := by
    have := Nat.floor_le (div_nonneg hR'_pos.le hr_pos.le)
    rw [le_div_iff₀ hr_pos] at this
    rw [div_le_iff₀ hR'_pos, add_mul, one_mul, div_mul_cancel₀ _ hR'_pos.ne']
    push_cast; linarith
  let tile (k : Fin d → Fin (m + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
    A ∩ closedBox (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) * r) r
  have hcov : A ∩ closedBox 0 R' ⊆ ⋃ k : Fin d → Fin (m + 1), tile k := by
    rintro y ⟨hyA, hyB⟩
    have hyB' := mem_closedBox_iff.mp hyB
    refine Set.mem_iUnion.mpr ⟨fun i ↦
      ⟨⌊y i / r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by simpa using (hyB' i).2) hr_pos.le))⟩,
      hyA, mem_closedBox_iff.mpr fun i ↦ ?_⟩
    have hnn : 0 ≤ y i / r := div_nonneg (by simpa using (hyB' i).1) hr_pos.le
    simp only [Set.mem_Icc]
    have h1 := Nat.floor_le hnn; have h2 := Nat.lt_floor_add_one (y i / r)
    rw [le_div_iff₀ hr_pos] at h1; rw [div_lt_iff₀ hr_pos] at h2
    exact ⟨h1, by linarith⟩
  have hfin_k : ∀ k, (tile k).Finite := fun k ↦ (ncard_closedBox_le hK _ hr_pos.le).1
  have hfin_u : (⋃ k : Fin d → Fin (m + 1), tile k).Finite := Set.finite_iUnion hfin_k
  have hcard_le : (A ∩ closedBox 0 R').ncard ≤ ∑ k : Fin d → Fin (m + 1), (tile k).ncard := by
    classical
    have h1 := Set.ncard_le_ncard hcov hfin_u
    rw [Set.ncard_eq_toFinset_card _ hfin_u] at h1
    have heq : hfin_u.toFinset = Finset.univ.biUnion fun k : Fin d → Fin (m + 1) ↦
        (hfin_k k).toFinset := by ext y; simp [tile]
    rw [heq] at h1
    exact h1.trans (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun k _ ↦
      (Set.ncard_eq_toFinset_card _ (hfin_k k)).symm))
  have hU_nn : 0 ≤ U := le_trans (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le d)) (hU 0)
  have hsumR : ((A ∩ closedBox 0 R').ncard : ℝ) ≤ (((m + 1 : ℕ) : ℝ) * r) ^ d * U := by
    calc ((A ∩ closedBox 0 R').ncard : ℝ)
        ≤ ∑ k : Fin d → Fin (m + 1), ((tile k).ncard : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ∑ _k : Fin d → Fin (m + 1), U * r ^ d := Finset.sum_le_sum fun k _ ↦
          (div_le_iff₀ (pow_pos hr_pos d)).mp (hU _)
      _ = (((m + 1 : ℕ) : ℝ) * r) ^ d * U := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            mul_pow]; ring
  calc ((A ∩ closedBox 0 R').ncard : ℝ) / R' ^ d
      ≤ ((((m + 1 : ℕ) : ℝ) * r) ^ d * U) / R' ^ d :=
        div_le_div_of_nonneg_right hsumR (pow_nonneg hR'_pos.le d)
    _ = U * (((m + 1 : ℕ) : ℝ) * r / R') ^ d := by rw [div_pow]; ring
    _ ≤ U * (1 + r / R') ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm_hi d) hU_nn

private lemma tiling_bounds_closedBox {A : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ} (hd : 1 ≤ d)
    (hK : ∀ x, (A ∩ closedBox x 1).Finite ∧ (A ∩ closedBox x 1).ncard ≤ K)
    {r R' L U : ℝ} (hr : 2 ≤ r) (hR' : r ≤ R')
    (hL : ∀ x, L ≤ ((A ∩ closedBox x r).ncard : ℝ) / r ^ d)
    (hU : ∀ x, ((A ∩ closedBox x r).ncard : ℝ) / r ^ d ≤ U) :
    (1 - r / R') ^ d * (L - (d : ℝ) * (K : ℝ) * 2 ^ (d - 1) / r) ≤
      ((A ∩ closedBox 0 R').ncard : ℝ) / R' ^ d ∧
      ((A ∩ closedBox 0 R').ncard : ℝ) / R' ^ d ≤ U * (1 + r / R') ^ d :=
  ⟨tiling_bounds_closedBox_lower hd hK hr hR' hL, tiling_bounds_closedBox_upper hK hr hR' hU⟩

private lemma exists_uniform_cube_density_cauchy
    {T S : Set (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    {KT : ℕ} (hKT : ∀ x, (T ∩ closedBox x 1).Finite ∧ (T ∩ closedBox x 1).ncard ≤ KT)
    (ha_le : ∀ r ≥ (1 : ℝ), ∀ x, ((T ∩ closedBox x r).ncard : ℝ) / r ^ d ≤ (KT : ℝ) * 2 ^ d)
    {R₀ : ℝ} (hR₀_ge : 1 ≤ R₀)
    (hR₀ : ∀ r ≥ R₀, ∀ x₀ ξ₀ : EuclideanSpace ℝ (Fin d),
      |((T ∩ closedBox x₀ r).ncard : ℝ) / r ^ d *
        (((S ∩ closedBox ξ₀ r).ncard : ℝ) / r ^ d) - 1| < 1 / 2)
    (hprod : ∀ ε > 0, ∃ R ≥ (1 : ℝ), ∀ r ≥ R, ∀ x₀ ξ₀ : EuclideanSpace ℝ (Fin d),
      |((T ∩ closedBox x₀ r).ncard : ℝ) / r ^ d *
        (((S ∩ closedBox ξ₀ r).ncard : ℝ) / r ^ d) - 1| < ε) :
    ∀ ε > 0, ∃ R ≥ R₀, ∀ r₁ ≥ R, ∀ r₂ ≥ R,
      |((T ∩ closedBox 0 r₁).ncard : ℝ) / r₁ ^ d -
        ((T ∩ closedBox 0 r₂).ncard : ℝ) / r₂ ^ d| < ε := by
  let a (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ := ((T ∩ closedBox x r).ncard : ℝ) / r ^ d
  let b (ξ : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ := ((S ∩ closedBox ξ r).ncard : ℝ) / r ^ d
  let M_T : ℝ := (KT : ℝ) * 2 ^ d
  have hMT_pos : 0 < M_T := by
    have h0 := (abs_lt.mp (hR₀ R₀ le_rfl 0 0)).1
    have hb_nn : 0 ≤ b 0 R₀ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) d)
    have ha_pos : 0 < a 0 R₀ := by by_contra hle; push Not at hle; nlinarith
    exact lt_of_lt_of_le ha_pos (ha_le R₀ hR₀_ge 0)
  intro ε hε
  let η : ℝ := min (1 / 4) (ε / (16 * M_T))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  obtain ⟨Rη, hRη_ge, hRη⟩ := hprod η hη_pos
  let r₀ : ℝ := max (max 2 (max R₀ Rη)) (16 * (d : ℝ) * (KT : ℝ) * 2 ^ (d - 1) / ε + 1)
  have hr₀_2 : 2 ≤ r₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr₀_R0 : R₀ ≤ r₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hr₀_Rη : Rη ≤ r₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hr₀_slab : (d : ℝ) * (KT : ℝ) * 2 ^ (d - 1) / r₀ < ε / 16 := by
    have hgt : 16 * (d : ℝ) * (KT : ℝ) * 2 ^ (d - 1) / ε < r₀ := by
      have := le_max_right (max 2 (max R₀ Rη)) (16 * (d : ℝ) * (KT : ℝ) * 2 ^ (d - 1) / ε + 1)
      linarith
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < r₀)]
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith
  have hb0_pos : 0 < b 0 r₀ := by
    have h0 := (abs_lt.mp (hR₀ r₀ hr₀_R0 0 0)).1
    have ha_nn : 0 ≤ a 0 r₀ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) d)
    by_contra hle; push Not at hle; nlinarith
  let L0 : ℝ := ((1 - η) / (1 + η)) * a 0 r₀
  let U0 : ℝ := ((1 + η) / (1 - η)) * a 0 r₀
  have hL0_le : ∀ x, L0 ≤ a x r₀ := fun x ↦ by
    have hx := (abs_lt.mp (hRη r₀ hr₀_Rη x 0)).1
    have h0 := (abs_lt.mp (hRη r₀ hr₀_Rη 0 0)).2
    have h1 : 1 - η < a x r₀ * b 0 r₀ := by linarith
    have h2 : a 0 r₀ * b 0 r₀ < 1 + η := by linarith
    dsimp only [L0]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hU0_ge : ∀ x, a x r₀ ≤ U0 := fun x ↦ by
    have hx := (abs_lt.mp (hRη r₀ hr₀_Rη x 0)).2
    have h0 := (abs_lt.mp (hRη r₀ hr₀_Rη 0 0)).1
    have h1 : a x r₀ * b 0 r₀ < 1 + η := by linarith
    have h2 : 1 - η < a 0 r₀ * b 0 r₀ := by linarith
    dsimp only [U0]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hU0_close : U0 - a 0 r₀ < ε / 4 := by
    have ha_bd : a 0 r₀ ≤ M_T := ha_le r₀ (by linarith) 0
    have hη_bd : η ≤ ε / (16 * M_T) := min_le_right _ _
    have heq : U0 - a 0 r₀ = (2 * η / (1 - η)) * a 0 r₀ := by
      dsimp only [U0]; field_simp [(by linarith : 1 - η ≠ 0)]; ring
    rw [heq]
    have hden : (3 / 4 : ℝ) ≤ 1 - η := by linarith
    have h1 : 2 * η / (1 - η) ≤ (8 / 3) * η := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : (8 / 3 : ℝ) * η * M_T ≤ ε / 6 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * M_T)).mp hη_bd; linarith
    have ha_nn : 0 ≤ a 0 r₀ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) d)
    nlinarith
  have hL0_close : a 0 r₀ - L0 < ε / 4 := by
    have ha_bd : a 0 r₀ ≤ M_T := ha_le r₀ (by linarith) 0
    have hη_bd : η ≤ ε / (16 * M_T) := min_le_right _ _
    have heq : a 0 r₀ - L0 = (2 * η / (1 + η)) * a 0 r₀ := by
      dsimp only [L0]; field_simp [(by linarith : 1 + η ≠ 0)]; ring
    rw [heq]
    have h1 : 2 * η / (1 + η) ≤ 2 * η := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 2 * η * M_T ≤ ε / 8 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * M_T)).mp hη_bd; linarith
    have ha_nn : 0 ≤ a 0 r₀ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) d)
    nlinarith
  have hlim_p : Tendsto (fun R' : ℝ ↦ U0 * (1 + r₀ / R') ^ d) atTop (𝓝 U0) := by
    simpa using (tendsto_const_nhds (x := U0)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)).pow d)
  let L1 : ℝ := L0 - (d : ℝ) * (KT : ℝ) * 2 ^ (d - 1) / r₀
  have hlim_m : Tendsto (fun R' : ℝ ↦ (1 - r₀ / R') ^ d * L1) atTop (𝓝 L1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_id)).pow d).mul (tendsto_const_nhds (x := L1))
  obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp
    (hlim_p.eventually (gt_mem_nhds (by linarith : U0 < a 0 r₀ + ε / 4)))
  obtain ⟨R2, hR2⟩ := Filter.eventually_atTop.mp
    (hlim_m.eventually (lt_mem_nhds (by dsimp only [L1]; linarith : a 0 r₀ - ε / 2 < L1)))
  refine ⟨max (max R₀ r₀) (max R1 R2), le_trans (le_max_left _ _) (le_max_left _ _),
    fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  have hclose : ∀ R' ≥ max (max R₀ r₀) (max R1 R2), |a 0 R' - a 0 r₀| < ε / 2 := fun R' hR' ↦ by
    have hr0_le : r₀ ≤ R' := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR')
    have ht := tiling_bounds_closedBox hd hKT hr₀_2 hr0_le hL0_le hU0_ge
    have hup := hR1 R' (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR'))
    have hlo := hR2 R' (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR'))
    have ht1 : (1 - r₀ / R') ^ d * L1 ≤ a 0 R' := ht.1
    have ht2 : a 0 R' ≤ U0 * (1 + r₀ / R') ^ d := ht.2
    rw [abs_lt]; constructor <;> linarith
  have h1 := hclose r₁ hr₁; have h2 := hclose r₂ hr₂
  rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith

private lemma uniform_density_of_point_limit_and_product
    {A B : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ} {D_A D_B : ℝ}
    (hK : ∀ x, (A ∩ closedBox x 1).Finite ∧ (A ∩ closedBox x 1).ncard ≤ K)
    (hprod : ∀ ε > 0, ∃ R ≥ (1 : ℝ), ∀ r ≥ R, ∀ x₀ ξ₀ : EuclideanSpace ℝ (Fin d),
      |((B ∩ closedBox x₀ r).ncard : ℝ) / r ^ d *
        (((A ∩ closedBox ξ₀ r).ncard : ℝ) / r ^ d) - 1| < ε)
    (hDB_pos : 0 < D_B) (hDA_eq : D_A = D_B⁻¹)
    (hB_tend : Tendsto (fun r : ℝ ↦ ((B ∩ closedBox 0 r).ncard : ℝ) / r ^ d) atTop (𝓝 D_B)) :
    ∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ ξ : EuclideanSpace ℝ (Fin d),
      (A ∩ closedBox ξ r).Finite ∧
      |((A ∩ closedBox ξ r).ncard : ℝ) / r ^ d - D_A| < ε := by
  let a (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ := ((B ∩ closedBox x r).ncard : ℝ) / r ^ d
  let b (ξ : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ := ((A ∩ closedBox ξ r).ncard : ℝ) / r ^ d
  intro ε hε
  let η : ℝ := min (1 / 2) (ε * D_B / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨R1, hR1_ge, hR1⟩ := hprod η hη_pos
  rw [Metric.tendsto_atTop] at hB_tend
  obtain ⟨R2, hR2⟩ := hB_tend (min (D_B / 2) (ε * D_B ^ 2 / (4 * (1 + η)))) (by positivity)
  refine ⟨max R1 R2, lt_of_lt_of_le one_pos (hR1_ge.trans (le_max_left _ _)), fun r hr ξ ↦ ?_⟩
  have hr1 : R1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : R2 ≤ r := le_trans (le_max_right _ _) hr
  refine ⟨(ncard_closedBox_le hK ξ (by linarith)).1, ?_⟩
  have hpr := hR1 r hr1 0 ξ
  have hda := hR2 r hr2; rw [Real.dist_eq] at hda
  have ha_gt : D_B / 2 < a 0 r := by
    have h1 : |a 0 r - D_B| < D_B / 2 := lt_of_lt_of_le hda (min_le_left _ _)
    linarith [(abs_lt.mp h1).1]
  have ha_pos : 0 < a 0 r := by linarith
  have h1 : |b ξ r - (a 0 r)⁻¹| < ε / 2 := by
    rw [show b ξ r - (a 0 r)⁻¹ = (a 0 r * b ξ r - 1) / a 0 r by field_simp [ha_pos.ne'],
      abs_div, abs_of_pos ha_pos]
    calc |a 0 r * b ξ r - 1| / a 0 r
        < η / a 0 r := div_lt_div_of_pos_right hpr ha_pos
      _ < η / (D_B / 2) := div_lt_div_of_pos_left hη_pos (by positivity) ha_gt
      _ ≤ (ε * D_B / 4) / (D_B / 2) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp [hDB_pos.ne']; ring
  have h2 : |(a 0 r)⁻¹ - D_A| < ε / 2 := by
    rw [hDA_eq, show (a 0 r)⁻¹ - D_B⁻¹ = (D_B - a 0 r) / (a 0 r * D_B) by
      field_simp [ha_pos.ne', hDB_pos.ne'], abs_div, abs_sub_comm,
      abs_of_pos (mul_pos ha_pos hDB_pos)]
    have hden : D_B ^ 2 / 2 < a 0 r * D_B := by nlinarith
    calc |a 0 r - D_B| / (a 0 r * D_B)
        < (ε * D_B ^ 2 / (4 * (1 + η))) / (a 0 r * D_B) :=
          div_lt_div_of_pos_right (lt_of_lt_of_le hda (min_le_right _ _)) (mul_pos ha_pos hDB_pos)
      _ < (ε * D_B ^ 2 / (4 * (1 + η))) / (D_B ^ 2 / 2) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hden
      _ = ε / (2 * (1 + η)) := by field_simp [hDB_pos.ne']; ring
      _ ≤ ε / 2 := div_le_div_of_nonneg_left hε.le zero_lt_two (by linarith)
  rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith

/-- Ramanathan–Steger / Liu–Wang uniform cube density theorem: for every multidimensional Gabor
orthonormal basis `{M_s T_t g : t ∈ T, s ∈ S}` of `L²(ℝᵈ, ℂ)`, both `T` and `S` have positive
uniform cube densities `D_T, D_S > 0` satisfying `D_T * D_S = 1`. -/
theorem IsGaborOrthonormalBasisLp.exists_uniform_cube_density
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (h : IsGaborOrthonormalBasisLp g T S) :
    ∃ D_T > (0 : ℝ), ∃ D_S > (0 : ℝ), D_T * D_S = 1 ∧
      (∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ x : EuclideanSpace ℝ (Fin d),
        (T ∩ {y | ∀ i, y i ∈ Set.Icc (x i) (x i + r)}).Finite ∧
        |((T ∩ {y | ∀ i, y i ∈ Set.Icc (x i) (x i + r)}).ncard : ℝ) / r ^ d - D_T| < ε) ∧
      (∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ ξ : EuclideanSpace ℝ (Fin d),
        (S ∩ {y | ∀ i, y i ∈ Set.Icc (ξ i) (ξ i + r)}).Finite ∧
        |((S ∩ {y | ∀ i, y i ∈ Set.Icc (ξ i) (ξ i + r)}).ncard : ℝ) / r ^ d - D_S| < ε) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, one_pos, 1, one_pos, mul_one 1, ?_, ?_⟩
    · intro ε hε
      refine ⟨1, one_pos, fun r _ x ↦ ⟨Set.toFinite _, ?_⟩⟩
      obtain ⟨t, ht⟩ := h.nonempty_left
      have heq : T ∩ {y : EuclideanSpace ℝ (Fin 0) | ∀ i, y i ∈ Set.Icc (x i) (x i + r)} = {t} := by
        ext y; exact ⟨fun _ ↦ Subsingleton.elim y t, fun hy ↦ by
          rw [hy]; exact ⟨ht, fun i ↦ Fin.elim0 i⟩⟩
      rw [heq, Set.ncard_singleton]; simpa using hε
    · intro ε hε
      refine ⟨1, one_pos, fun r _ ξ ↦ ⟨Set.toFinite _, ?_⟩⟩
      obtain ⟨s, hs⟩ := h.nonempty_right
      have heq : S ∩ {y : EuclideanSpace ℝ (Fin 0) | ∀ i, y i ∈ Set.Icc (ξ i) (ξ i + r)} = {s} := by
        ext y; exact ⟨fun _ ↦ Subsingleton.elim y s, fun hy ↦ by
          rw [hy]; exact ⟨hs, fun i ↦ Fin.elim0 i⟩⟩
      rw [heq, Set.ncard_singleton]; simpa using hε
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  obtain ⟨KT, hKT_raw⟩ := h.exists_unit_cube_card_bound_left
  obtain ⟨KS, hKS_raw⟩ := h.exists_unit_cube_card_bound_right
  have hKT : ∀ x, (T ∩ closedBox x 1).Finite ∧ (T ∩ closedBox x 1).ncard ≤ KT := by
    simpa only [closedBox_def] using hKT_raw
  have hKS : ∀ x, (S ∩ closedBox x 1).Finite ∧ (S ∩ closedBox x 1).ncard ≤ KS := by
    simpa only [closedBox_def] using hKS_raw
  have hprod := uniform_product_tendsto_one h hd
  let a (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ := ((T ∩ closedBox x r).ncard : ℝ) / r ^ d
  let b (ξ : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ := ((S ∩ closedBox ξ r).ncard : ℝ) / r ^ d
  have ha_le : ∀ r ≥ (1 : ℝ), ∀ x, a x r ≤ (KT : ℝ) * 2 ^ d := fun r hr x ↦ by
    have h1 := (ncard_closedBox_le hKT x (by linarith)).2
    have h2 : (r + 1) ^ d / r ^ d ≤ 2 ^ d := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith) d
    calc a x r ≤ ((KT : ℝ) * (r + 1) ^ d) / r ^ d := div_le_div_of_nonneg_right h1 (by positivity)
      _ = (KT : ℝ) * ((r + 1) ^ d / r ^ d) := by ring
      _ ≤ (KT : ℝ) * 2 ^ d := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg KT)
  have hb_le : ∀ r ≥ (1 : ℝ), ∀ ξ, b ξ r ≤ (KS : ℝ) * 2 ^ d := fun r hr ξ ↦ by
    have h1 := (ncard_closedBox_le hKS ξ (by linarith)).2
    have h2 : (r + 1) ^ d / r ^ d ≤ 2 ^ d := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith) d
    calc b ξ r ≤ ((KS : ℝ) * (r + 1) ^ d) / r ^ d := div_le_div_of_nonneg_right h1 (by positivity)
      _ = (KS : ℝ) * ((r + 1) ^ d / r ^ d) := by ring
      _ ≤ (KS : ℝ) * 2 ^ d := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg KS)
  obtain ⟨R₀, hR₀_ge, hR₀⟩ := hprod (1 / 2) (by norm_num)
  have hKS_pos : (0 : ℝ) < (KS : ℝ) * 2 ^ d := by
    have hpos : 0 < a 0 R₀ * b 0 R₀ := by linarith [(abs_lt.mp (hR₀ R₀ le_rfl 0 0)).1]
    have hb0 : 0 < b 0 R₀ := by
      by_contra hle; push Not at hle
      have hnn : 0 ≤ a 0 R₀ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) d)
      nlinarith
    exact lt_of_lt_of_le hb0 (hb_le R₀ hR₀_ge 0)
  let cT : ℝ := (1 / 2) / ((KS : ℝ) * 2 ^ d)
  have ha_ge : ∀ r ≥ R₀, ∀ x, cT ≤ a x r := fun r hr x ↦ by
    have h0 := (abs_lt.mp (hR₀ r hr x 0)).1
    have hb := hb_le r (hR₀_ge.trans hr) 0
    have ha_nn : 0 ≤ a x r := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) d)
    exact (div_le_iff₀ hKS_pos).mpr (by nlinarith)
  have hcauchy := exists_uniform_cube_density_cauchy hd hKT ha_le hR₀_ge hR₀ hprod
  have hcauchy_nat : CauchySeq (fun n : ℕ ↦ a 0 (n : ℝ)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨R, _, hR⟩ := hcauchy ε hε
    refine ⟨⌈R⌉₊, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact hR m ((Nat.le_ceil R).trans (Nat.cast_le.mpr hm)) n
      ((Nat.le_ceil R).trans (Nat.cast_le.mpr hn))
  obtain ⟨D_T, hDT_nat⟩ := cauchySeq_tendsto_of_complete hcauchy_nat
  have hDT_tendsto : Tendsto (a 0) atTop (𝓝 D_T) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R, _, hR⟩ := hcauchy (ε / 2) (by positivity)
    rw [Metric.tendsto_atTop] at hDT_nat
    obtain ⟨N, hN⟩ := hDT_nat (ε / 2) (by positivity)
    refine ⟨R, fun r hr ↦ ?_⟩
    let n := max N ⌈R⌉₊
    have h1 := hR r hr (n : ℝ) ((Nat.le_ceil R).trans (Nat.cast_le.mpr (le_max_right N _)))
    have h2 := hN n (le_max_left N _)
    rw [Real.dist_eq] at h2 ⊢; rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
  have hDT_pos : 0 < D_T := lt_of_lt_of_le (div_pos (by norm_num) hKS_pos)
    (ge_of_tendsto hDT_tendsto (eventually_atTop.mpr ⟨R₀, fun r hr ↦ ha_ge r hr 0⟩))
  let D_S : ℝ := D_T⁻¹
  have hDS_pos : 0 < D_S := inv_pos.mpr hDT_pos
  have hb_unif := uniform_density_of_point_limit_and_product hKS hprod hDT_pos rfl hDT_tendsto
  have hS_tend : Tendsto (b 0) atTop (𝓝 D_S) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R, _, hR⟩ := hb_unif ε hε
    exact ⟨R, fun r hr ↦ by rw [Real.dist_eq]; exact (hR r hr 0).2⟩
  have hprod_swap : ∀ ε > 0, ∃ R ≥ (1 : ℝ), ∀ r ≥ R, ∀ x₀ ξ₀ : EuclideanSpace ℝ (Fin d),
      |b x₀ r * a ξ₀ r - 1| < ε := fun ε hε ↦ by
    obtain ⟨R, hR1, hR⟩ := hprod ε hε
    exact ⟨R, hR1, fun r hr x₀ ξ₀ ↦ by rw [mul_comm]; exact hR r hr ξ₀ x₀⟩
  have ha_unif := uniform_density_of_point_limit_and_product hKT hprod_swap hDS_pos
    (inv_inv D_T).symm hS_tend
  refine ⟨D_T, hDT_pos, D_S, hDS_pos, mul_inv_cancel₀ hDT_pos.ne', ?_, ?_⟩
  · simpa only [a, closedBox_def] using ha_unif
  · simpa only [b, closedBox_def] using hb_unif

end Gabor
