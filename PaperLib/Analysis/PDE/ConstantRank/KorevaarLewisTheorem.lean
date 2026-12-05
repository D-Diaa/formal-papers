/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.ConstantRank.KorevaarLewis
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Korevaar–Lewis Constant-Rank Theorem

Pure-formalization under standard Lean axioms of the Korevaar–Lewis (1987) constant-rank theorem
for convex `C⁴` solutions of the semilinear elliptic equation `Δ v = F(v, ∇v)` with positive
right-hand side `F > 0` satisfying the Korevaar–Lewis convexity condition
`∂²_t (1 / F)(t, p) ≥ 0`, together with the equivalent algebraic formulation
`F · F_{tt} ≤ 2 (F_t)²` and propagation of strict positive definiteness across connected domains.

## Main declarations

* `EllipticPDE.KorevaarLewisCondition`: the pointwise differential condition
  `F(t, p) · ∂²_t F(t, p) ≤ 2 (∂_t F(t, p))²`.
* `EllipticPDE.korevaarLewisCondition_iff_inv_secondDeriv_nonneg`: equivalence with
  `∂²_t (1 / F(·, p))(t) ≥ 0` when `F(t, p) > 0` and `F(·, p)` is `C²` at `t`.
* `EllipticPDE.korevaarLewisCondition_iff_convexOn_inv`: equivalence with convexity of
  `s ↦ (F(s, p))⁻¹` on an open convex interval `I ⊆ ℝ`.
* `EllipticPDE.korevaarLewis_constant_rank`: the **Korevaar–Lewis (1987) constant-rank theorem**
  showing that `TauCeti.PDE.hessianRank v` is constant on any open preconnected `Ω ⊆ ℝⁿ`.
* `EllipticPDE.korevaarLewis_posDef_of_exists`: propagation of positive definiteness from a single
  point to `TauCeti.PDE.IsLocallyStronglyConvexOn v Ω`.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter Function InnerProductSpace Laplacian Metric PaperLib.Analysis.PDE
  RealInnerProductSpace Set Topology
open TauCeti.PDE

/-! ### 1. The Korevaar–Lewis condition and inverse convexity -/

/-- The pointwise Korevaar–Lewis differential condition
`F(t, p) * ∂²_t F(t, p) ≤ 2 * (∂_t F(t, p))²` on the nonlinearity `F(t, p)` of `Δ v = F(v, ∇v)`. -/
def KorevaarLewisCondition {n : ℕ} (F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  F (t, p) * deriv (deriv fun s ↦ F (s, p)) t ≤ 2 * (deriv (fun s ↦ F (s, p)) t) ^ 2

theorem korevaarLewisCondition_def {n : ℕ} (F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    KorevaarLewisCondition F t p ↔
      F (t, p) * deriv (deriv fun s ↦ F (s, p)) t ≤ 2 * (deriv (fun s ↦ F (s, p)) t) ^ 2 :=
  Iff.rfl

@[simp]
theorem korevaarLewisCondition_iff {n : ℕ} (F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    KorevaarLewisCondition F t p ↔
      F (t, p) * deriv (deriv fun s ↦ F (s, p)) t ≤ 2 * (deriv (fun s ↦ F (s, p)) t) ^ 2 :=
  Iff.rfl

/-- For a positive `C²` function `s ↦ F(s, p)` at `t`, the Korevaar–Lewis condition holds if and
only if the second derivative of `s ↦ (F(s, p))⁻¹` is nonnegative at `t`. -/
theorem korevaarLewisCondition_iff_inv_secondDeriv_nonneg {n : ℕ}
    {F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 (fun s ↦ F (s, p)) t) (hF_pos : 0 < F (t, p)) :
    KorevaarLewisCondition F t p ↔ 0 ≤ deriv (deriv fun s ↦ (F (s, p))⁻¹) t :=
  (TauCeti.PDE.deriv_deriv_inv_nonneg_iff hF hF_pos).symm

/-- On an open convex interval `I ⊆ ℝ`, a positive `C²` slice `s ↦ F(s, p)` satisfies the
Korevaar–Lewis condition everywhere on `I` if and only if `s ↦ (F(s, p))⁻¹` is convex on `I`. -/
theorem korevaarLewisCondition_iff_convexOn_inv {n : ℕ}
    {F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {I : Set ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hF : ContDiffOn ℝ 2 (fun s ↦ F (s, p)) I) (hF_pos : ∀ t ∈ I, 0 < F (t, p)) :
    (∀ t ∈ I, KorevaarLewisCondition F t p) ↔ ConvexOn ℝ I (fun s ↦ (F (s, p))⁻¹) := by
  let g : ℝ → ℝ := fun s ↦ (F (s, p))⁻¹
  have hg_cd : ContDiffOn ℝ 2 g I := hF.inv fun t ht ↦ (hF_pos t ht).ne'
  refine ⟨fun hKL ↦ convexOn_of_deriv2_nonneg hI_conv hg_cd.continuousOn ?_ ?_ ?_,
    fun hconv t ht ↦ ?_⟩
  · rw [hI_open.interior_eq]
    exact fun t ht ↦ ((hg_cd.contDiffAt (hI_open.mem_nhds ht)).differentiableAt
      (by simp)).differentiableWithinAt
  · rw [hI_open.interior_eq]
    exact fun t ht ↦ (((hg_cd.contDiffAt (hI_open.mem_nhds ht)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by simp)).differentiableWithinAt
  · intro t ht; rw [hI_open.interior_eq] at ht
    exact (korevaarLewisCondition_iff_inv_secondDeriv_nonneg
      (hF.contDiffAt (hI_open.mem_nhds ht)) (hF_pos t ht)).mp (hKL t ht)
  · rw [korevaarLewisCondition_iff_inv_secondDeriv_nonneg
      (hF.contDiffAt (hI_open.mem_nhds ht)) (hF_pos t ht)]
    have hg'_mono : MonotoneOn (deriv g) I := hconv.monotoneOn_deriv fun s hs ↦
      (hg_cd.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)
    have hg'_d : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
      (((hg_cd.contDiffAt (hI_open.mem_nhds ht)).derivWithin (m := 1)
        (by norm_num)).differentiableAt (by simp)).hasDerivAt
    refine ge_of_tendsto hg'_d.tendsto_slope_zero_right ?_
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), t + s ∈ I :=
      (continuousAt_const.add continuousAt_id).eventually (by simpa using hI_open.mem_nhds ht)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hs_pos
    have hs0 : 0 < s := mem_Ioi.mp hs_pos
    simpa [smul_eq_mul] using mul_nonneg (inv_nonneg.mpr hs0.le)
      (sub_nonneg.mpr (hg'_mono ht hs (by linarith)))

/-! ### 2. Private calculus, Finset, and symmetry helpers -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev eVec {n : ℕ} (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)

private abbrev goodSet (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < k

private abbrev badSet (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ i.val

private theorem norm_eVec {n : ℕ} (i : Fin n) : ‖eVec i‖ = 1 := by simp [eVec]

private theorem tendsto_smul_eVec {n : ℕ} (m : Fin n) :
    Tendsto (fun t : ℝ ↦ t • eVec m) (𝓝 (0 : ℝ)) (𝓝 (0 : Euc n)) := by
  have h : ContinuousAt (fun t : ℝ ↦ t • eVec m) 0 := continuousAt_id.smul continuousAt_const
  simpa [zero_smul] using h.tendsto

private theorem good_bad_disj (n k : ℕ) : Disjoint (goodSet n k) (badSet n k) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [goodSet, badSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

private theorem good_bad_union (n k : ℕ) : goodSet n k ∪ badSet n k = Finset.univ := by
  ext i; simp only [goodSet, badSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]; omega

private theorem card_good_add_bad (n k : ℕ) :
    ((goodSet n k).card : ℝ) + ((badSet n k).card : ℝ) = (n : ℝ) := by
  exact_mod_cast (by rw [← Finset.card_union_of_disjoint (good_bad_disj n k), good_bad_union,
    Finset.card_fin] : (goodSet n k).card + (badSet n k).card = n)

private theorem card_good {n k : ℕ} (hkn : k ≤ n) : (goodSet n k).card = k := by
  rw [← Finset.card_image_of_injective (goodSet n k) Fin.val_injective,
    show (goodSet n k).image Fin.val = Finset.range k from by
      ext m; simp only [goodSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨_, hj, hjm⟩ ↦ hjm ▸ hj, fun hm ↦ ⟨⟨m, hm.trans_le hkn⟩, hm, rfl⟩⟩,
    Finset.card_range]

private theorem sum_le_n_mul {n : ℕ} {s : Finset (Fin n)} {f : Fin n → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, f i ≤ C) : ∑ i ∈ s, f i ≤ (n : ℝ) * C :=
  (Finset.sum_le_sum hf).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)) hC)

private theorem prod_good_le {n k : ℕ} (hkn : k ≤ n) {d : Fin n → ℝ} {B : ℝ}
    (hd_nn : ∀ i, 0 ≤ d i) (hd_B : ∀ i, d i ≤ B) : ∏ j ∈ goodSet n k, d j ≤ B ^ k :=
  (Finset.prod_le_prod₀ (fun j _ ↦ hd_nn j) fun j _ ↦ hd_B j).trans_eq
    (by rw [Finset.prod_const, card_good hkn])

private theorem partialDeriv_eq_deriv_smul {n : ℕ} {f : Euc n → ℝ}
    (hf : DifferentiableAt ℝ f 0) (m : Fin n) :
    partialDeriv m f 0 = deriv (fun t : ℝ ↦ f (t • eVec m)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • eVec m) (eVec m) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (eVec m)
  have hf' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • eVec m) := by
    simpa [zero_smul] using hf.hasFDerivAt
  change partialDeriv m f 0 = deriv (f ∘ fun t : ℝ ↦ t • eVec m) 0
  rw [partialDeriv_apply, (hf'.comp_hasDerivAt (0 : ℝ) h1).deriv]

private theorem partialDeriv_partialDeriv_eq_deriv_deriv_smul {n : ℕ} {f : Euc n → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (m : Fin n) :
    partialDeriv m (partialDeriv m f) 0 = deriv (deriv fun t : ℝ ↦ f (t • eVec m)) 0 := by
  have h1 : deriv (fun t : ℝ ↦ f (t • eVec m)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ partialDeriv m f (t • eVec m) := by
    filter_upwards [(tendsto_smul_eVec m).eventually
      ((hf.of_le one_le_two).eventually (by simp))] with t ht
    have hγ : HasDerivAt (fun s : ℝ ↦ s • eVec m) (eVec m) t := by
      simpa using (hasDerivAt_id t).smul_const (eVec m)
    change deriv (f ∘ fun s : ℝ ↦ s • eVec m) t = _
    rw [partialDeriv_apply,
      ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ).deriv]
  rw [h1.deriv_eq]
  exact partialDeriv_eq_deriv_smul
    ((ContDiffAt.partialDeriv hf (m := 1) (by norm_num) m).differentiableAt (by simp)) m

private theorem partialDeriv_partialDeriv_eq_hessianMatrix {n : ℕ} {w : Euc n → ℝ} {y : Euc n}
    (hw : ContDiffAt ℝ 2 w y) (i j : Fin n) :
    partialDeriv i (partialDeriv j w) y = hessianMatrix w y i j := by
  rw [show partialDeriv j w = fun z ↦ (ContinuousLinearMap.apply ℝ ℝ (eVec j)) (fderiv ℝ w z) from
      funext fun z ↦ partialDeriv_apply j w z,
    partialDeriv_comp_clm (ContinuousLinearMap.apply ℝ ℝ (eVec j)) i
      ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))]
  simp only [ContinuousLinearMap.apply_apply, partialDeriv_apply, hessianMatrix_apply]

private theorem partialDeriv3_comm_last {n : ℕ} {w : Euc n → ℝ} {y : Euc n}
    (hw : ContDiffAt ℝ 3 w y) (a b c : Fin n) :
    partialDeriv a (partialDeriv b (partialDeriv c w)) y =
      partialDeriv a (partialDeriv c (partialDeriv b w)) y :=
  partialDeriv_congr_nhds a <|
    ((hw.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp)).mono fun _ hz ↦
      partialDeriv_comm hz b c

private theorem partialDeriv3_cycle {n : ℕ} {w : Euc n → ℝ} {y : Euc n}
    (hw : ContDiffAt ℝ 3 w y) (a b : Fin n) :
    partialDeriv b (partialDeriv b (partialDeriv a w)) y =
      partialDeriv a (partialDeriv b (partialDeriv b w)) y := by
  rw [partialDeriv3_comm_last hw b b a,
    partialDeriv_comm (ContDiffAt.partialDeriv hw (m := 2) (by norm_num) b) b a]

private theorem hessianMatrix_smul_eq_nhds {n : ℕ} {w : Euc n → ℝ}
    (hw : ContDiffAt ℝ 2 w 0) (m a b : Fin n) :
    (fun t : ℝ ↦ hessianMatrix w (t • eVec m) a b) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ partialDeriv a (partialDeriv b w) (t • eVec m) :=
  ((tendsto_smul_eVec m).eventually (hw.eventually (by simp))).mono fun _ ht ↦
    (partialDeriv_partialDeriv_eq_hessianMatrix ht a b).symm

private theorem deriv_hessianMatrix_smul {n : ℕ} {w : Euc n → ℝ}
    (hw : ContDiffAt ℝ 3 w 0) (m a b : Fin n) :
    deriv (fun t : ℝ ↦ hessianMatrix w (t • eVec m) a b) 0 =
      partialDeriv m (partialDeriv a (partialDeriv b w)) 0 := by
  rw [(hessianMatrix_smul_eq_nhds (hw.of_le (by norm_num)) m a b).deriv_eq]
  exact (partialDeriv_eq_deriv_smul
    ((ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hw (m := 2) (by norm_num) b)
      (m := 1) (by norm_num) a).differentiableAt (by simp)) m).symm

private theorem deriv_deriv_hessianMatrix_smul {n : ℕ} {w : Euc n → ℝ}
    (hw : ContDiffAt ℝ 4 w 0) (m a b : Fin n) :
    deriv (deriv fun t : ℝ ↦ hessianMatrix w (t • eVec m) a b) 0 =
      partialDeriv m (partialDeriv m (partialDeriv a (partialDeriv b w))) 0 := by
  rw [(hessianMatrix_smul_eq_nhds (hw.of_le (by norm_num)) m a b).deriv.deriv_eq]
  exact (partialDeriv_partialDeriv_eq_deriv_deriv_smul
    (ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hw (m := 3) (by norm_num) b)
      (m := 2) (by norm_num) a) m).symm

private theorem sum_deriv_deriv_hessianMatrix_diag {n : ℕ} {w : Euc n → ℝ}
    (hw : ContDiffAt ℝ 4 w 0) (a : Fin n) :
    ∑ m : Fin n, deriv (deriv fun t : ℝ ↦ hessianMatrix w (t • eVec m) a a) 0 =
      partialDeriv a (partialDeriv a (Δ w)) 0 := by
  simp_rw [deriv_deriv_hessianMatrix_smul hw _ a a]
  rw [← laplacian_eq_sum_partialDeriv_of_contDiffAt
    (ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hw (m := 3) (by norm_num) a)
      (m := 2) (by norm_num) a),
    ← partialDeriv_laplacian_eq_laplacian_partialDeriv
      (ContDiffAt.partialDeriv hw (m := 3) (by norm_num) a) a]
  exact (partialDeriv_congr_nhds a <|
    ((hw.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).eventually (by simp)).mono fun _ hy ↦
      partialDeriv_laplacian_eq_laplacian_partialDeriv hy a).symm

private theorem contDiffAt_hessianMatrix_entry {n : ℕ} {w : Euc n → ℝ} {x : Euc n}
    {m : WithTop ℕ∞} (hw : ContDiffAt ℝ (m + 2) w x) (i j : Fin n) :
    ContDiffAt ℝ m (fun y ↦ hessianMatrix w y i j) x := by
  have h4 := (ContinuousLinearMap.apply ℝ ℝ (eVec j)).contDiff.contDiffAt.comp x
    ((ContinuousLinearMap.apply ℝ (Euc n →L[ℝ] ℝ) (eVec i)).contDiff.contDiffAt.comp x
      ((hw.fderiv_right (m := m + 1) (by rw [add_assoc]; rfl)).fderiv_right (m := m) le_rfl))
  rwa [show (fun y ↦ hessianMatrix w y i j) =
    ⇑(ContinuousLinearMap.apply ℝ ℝ (eVec j)) ∘ fun y ↦ fderiv ℝ (fderiv ℝ w) y (eVec i) from
      funext fun y ↦ hessianMatrix_apply w y i j]

private theorem fderiv_comp_add_isometry {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Euc n → F} (x : Euc n) (l : Euc n ≃ₗᵢ[ℝ] Euc n) {y : Euc n}
    (hg : DifferentiableAt ℝ g (x + l y)) :
    fderiv ℝ (fun z ↦ g (x + l z)) y = (fderiv ℝ g (x + l y)).comp l.toContinuousLinearMap :=
  (hg.hasFDerivAt.comp y (l.toContinuousLinearMap.hasFDerivAt.const_add x)).fderiv

private theorem fderiv2_comp_add_isometry_apply {n : ℕ} {g : Euc n → ℝ}
    (x : Euc n) (l : Euc n ≃ₗᵢ[ℝ] Euc n) {y : Euc n} (hg : ContDiffAt ℝ 2 g (x + l y))
    (u v : Euc n) :
    fderiv ℝ (fderiv ℝ fun z ↦ g (x + l z)) y u v =
      fderiv ℝ (fderiv ℝ g) (x + l y) (l u) (l v) := by
  set L := (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) ℝ).flip l.toContinuousLinearMap
  have hev : fderiv ℝ (fun z ↦ g (x + l z)) =ᶠ[𝓝 y] fun z ↦ L (fderiv ℝ g (x + l z)) :=
    ((continuousAt_const.add l.continuous.continuousAt).eventually
      ((hg.of_le one_le_two).eventually (by simp))).mono fun _ hz ↦
        fderiv_comp_add_isometry x l (hz.differentiableAt (by simp))
  rw [hev.fderiv_eq]
  have hcomp := (L.hasFDerivAt.comp (x + l y)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).comp y
    (l.toContinuousLinearMap.hasFDerivAt.const_add x)
  change (fderiv ℝ ((L ∘ fderiv ℝ g) ∘ fun z ↦ x + l.toContinuousLinearMap z) y) u v = _
  rw [hcomp.fderiv]; rfl

private theorem fderiv3_comp_add_isometry_apply {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 3 g (x + l y))
    (u v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ fun z ↦ g (x + l z))) y u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (x + l y) (l u) (l v) (l w) := by
  set L₁ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n)) ℝ).flip l.toContinuousLinearMap
  set L₂ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).flip l.toContinuousLinearMap
  set L₃ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) L₁
  have hev : fderiv ℝ (fderiv ℝ fun z ↦ g (x + l z)) =ᶠ[𝓝 y]
      fun z ↦ (L₂.comp L₃) (fderiv ℝ (fderiv ℝ g) (x + l z)) :=
    ((continuousAt_const.add l.continuous.continuousAt).eventually
      ((hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp))).mono fun _ hz ↦ by
        ext a b; simpa [L₁, L₂, L₃] using fderiv2_comp_add_isometry_apply x l hz a b
  rw [hev.fderiv_eq]
  have hcomp := ((L₂.comp L₃).hasFDerivAt.comp (x + l y)
    (((hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by simp)).hasFDerivAt).comp y
    (l.toContinuousLinearMap.hasFDerivAt.const_add x)
  change (fderiv ℝ (((L₂.comp L₃) ∘ fderiv ℝ (fderiv ℝ g)) ∘
    fun z ↦ x + l.toContinuousLinearMap z) y) u v w = _
  rw [hcomp.fderiv]; rfl

private theorem partialDeriv_comp_add_isometry_le {n : ℕ} {g : Euc n → ℝ}
    (x : Euc n) (l : Euc n ≃ₗᵢ[ℝ] Euc n) (hg : DifferentiableAt ℝ g x) (a : Fin n) :
    |partialDeriv a (fun z ↦ g (x + l z)) 0| ≤ ‖fderiv ℝ g x‖ := by
  rw [partialDeriv_apply, fderiv_comp_add_isometry x l (by simpa using hg)]
  simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply]
  simpa [l.norm_map, norm_eVec] using (fderiv ℝ g x).le_opNorm (l (eVec a))

private theorem partialDeriv2_comp_add_isometry_le {n : ℕ} {g : Euc n → ℝ}
    (x : Euc n) (l : Euc n ≃ₗᵢ[ℝ] Euc n) (hg : ContDiffAt ℝ 2 g x) (a b : Fin n) :
    |partialDeriv a (partialDeriv b fun z ↦ g (x + l z)) 0| ≤ ‖fderiv ℝ (fderiv ℝ g) x‖ := by
  have hw : ContDiffAt ℝ 2 (fun z ↦ g (x + l z)) 0 :=
    (by simpa using hg : ContDiffAt ℝ 2 g (x + l 0)).comp 0
      (contDiffAt_const.add l.toContinuousLinearEquiv.contDiff.contDiffAt)
  rw [partialDeriv_partialDeriv_eq_hessianMatrix hw a b, hessianMatrix_apply,
    fderiv2_comp_add_isometry_apply x l (by simpa using hg)]
  simp only [map_zero, add_zero]
  simpa [l.norm_map, norm_eVec] using
    (fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ (l (eVec a)) (l (eVec b))

private theorem partialDeriv3_comp_add_isometry_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hg : ContDiffAt ℝ 3 g x) (a b c : Fin n) :
    |partialDeriv a (partialDeriv b (partialDeriv c fun z ↦ g (x + l z))) 0| ≤
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ := by
  have hw : ContDiffAt ℝ 3 (fun z ↦ g (x + l z)) 0 :=
    (by simpa using hg : ContDiffAt ℝ 3 g (x + l 0)).comp 0
      (contDiffAt_const.add l.toContinuousLinearEquiv.contDiff.contDiffAt)
  set L := (ContinuousLinearMap.apply ℝ ℝ (eVec c)).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (eVec b))
  have hbc : partialDeriv b (partialDeriv c fun z ↦ g (x + l z)) =ᶠ[𝓝 0]
      fun z ↦ L (fderiv ℝ (fderiv ℝ fun u ↦ g (x + l u)) z) :=
    ((hw.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp)).mono fun _ hz ↦ by
      rw [partialDeriv_partialDeriv_eq_hessianMatrix hz b c, hessianMatrix_apply]; rfl
  rw [partialDeriv_congr_nhds a hbc, partialDeriv_comp_clm L a
    (((hw.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by simp))]
  change |fderiv ℝ (fderiv ℝ (fderiv ℝ fun z ↦ g (x + l z))) 0 (eVec a) (eVec b) (eVec c)| ≤ _
  rw [fderiv3_comp_add_isometry_apply x l (by simpa using hg)]; simp only [map_zero, add_zero]
  have h1 := ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) (l (eVec a))).le_opNorm₂
    (l (eVec b)) (l (eVec c))
  have h2 := (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x).le_opNorm (l (eVec a))
  simp only [l.norm_map, norm_eVec, mul_one, Real.norm_eq_abs] at h1 h2; exact h1.trans h2

private theorem hessianMatrix_comp_add_eigenIsometry {n : ℕ} {v : Euc n → ℝ} {x : Euc n}
    (hv : ContDiffAt ℝ 2 v x) :
    let hM := isHermitian_hessianMatrix hv
    let l : Euc n ≃ₗᵢ[ℝ] Euc n :=
      (EuclideanSpace.basisFun (Fin n) ℝ).equiv hM.sortedEigenvectorBasis (Equiv.refl (Fin n))
    hessianMatrix (fun y ↦ v (x + l y)) 0 = Matrix.diagonal hM.sortedEigenvalues := by
  intro hM l
  have hl : ∀ i : Fin n, l (eVec i) = hM.sortedEigenvectorBasis i := fun i ↦ by
    simp [l, eVec, ← EuclideanSpace.basisFun_apply]
  ext i j
  rw [hessianMatrix_apply, fderiv2_comp_add_isometry_apply x l (by simpa using hv), hl i, hl j]
  simp only [map_zero, add_zero]
  have hbilin : ∀ u w : Euc n, fderiv ℝ (fderiv ℝ v) x u w =
      dotProduct (u : Fin n → ℝ) ((hessianMatrix v x).mulVec (w : Fin n → ℝ)) := fun u w ↦ by
    have hrepr : ∀ z : Euc n, z = ∑ a : Fin n, z a • eVec a := fun z ↦ by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, eVec] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z).symm
    conv_lhs => rw [hrepr u, hrepr w]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, hessianMatrix_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hbilin, hM.mulVec_sortedEigenvectorBasis j, dotProduct_smul, smul_eq_mul,
    show dotProduct (hM.sortedEigenvectorBasis i : Fin n → ℝ)
      (hM.sortedEigenvectorBasis j : Fin n → ℝ) =
      ⟪hM.sortedEigenvectorBasis i, hM.sortedEigenvectorBasis j⟫_ℝ from by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [star_trivial],
    orthonormal_iff_ite.mp hM.sortedEigenvectorBasis.orthonormal i j]
  by_cases hij : i = j <;> simp [hij]

/-! ### 3. Elementary symmetric polynomial decompositions -/

private theorem esymmCompl_decomp {n : ℕ} {d : Fin n → ℝ} {k : ℕ} {B ε : ℝ}
    (hd_nn : ∀ i, 0 ≤ d i) (hB1 : 1 ≤ B) (hd_B : ∀ i, d i ≤ B) (hε : 0 ≤ ε)
    (hBad : ∀ i : Fin n, k ≤ i.val → d i ≤ ε) (S : Finset (Fin n)) (r : ℕ) :
    let main := ∑ J ∈ (goodSet n k \ S).powersetCard r, ∏ i ∈ J, d i
    0 ≤ Matrix.esymmCompl d S r - main ∧
      Matrix.esymmCompl d S r - main ≤ (2 ^ n : ℝ) * B ^ r * ε := by
  intro main
  have hsub : (goodSet n k \ S).powersetCard r ⊆ (Finset.univ \ S).powersetCard r :=
    Finset.powersetCard_mono (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl)
  have hdiff : Matrix.esymmCompl d S r - main =
      ∑ J ∈ ((Finset.univ \ S).powersetCard r) \ ((goodSet n k \ S).powersetCard r),
        ∏ i ∈ J, d i := by
    rw [Matrix.esymmCompl_def]
    linarith [Finset.sum_sdiff hsub (f := fun J ↦ ∏ i ∈ J, d i)]
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun J _ ↦ Finset.prod_nonneg fun i _ ↦ hd_nn i, ?_⟩
  have hterm : ∀ J ∈ ((Finset.univ \ S).powersetCard r) \ ((goodSet n k \ S).powersetCard r),
      ∏ i ∈ J, d i ≤ B ^ r * ε := by
    intro J hJ
    rw [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard] at hJ
    have hnot : ¬ J ⊆ goodSet n k := fun hJG ↦ hJ.2 ⟨Finset.subset_sdiff.mpr
      ⟨hJG, (Finset.subset_sdiff.mp hJ.1.1).2⟩, hJ.1.2⟩
    obtain ⟨i₀, hi₀J, hi₀G⟩ := Finset.not_subset.mp hnot
    have hi₀_bad : k ≤ i₀.val := by
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi₀G; exact hi₀G
    rw [← Finset.mul_prod_erase J _ hi₀J, mul_comm]
    refine mul_le_mul ?_ (hBad i₀ hi₀_bad) (hd_nn i₀) (by positivity)
    calc ∏ i ∈ J.erase i₀, d i
        ≤ ∏ _i ∈ J.erase i₀, B := Finset.prod_le_prod₀ (fun i _ ↦ hd_nn i) fun i _ ↦ hd_B i
      _ = B ^ (r - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem hi₀J, hJ.1.2]
      _ ≤ B ^ r := pow_le_pow_right₀ hB1 (Nat.sub_le r 1)
  calc _ ≤ ∑ _J ∈ ((Finset.univ \ S).powersetCard r) \ ((goodSet n k \ S).powersetCard r),
            B ^ r * ε := Finset.sum_le_sum hterm
    _ = (((Finset.univ \ S).powersetCard r \ (goodSet n k \ S).powersetCard r).card : ℝ) *
          (B ^ r * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ n : ℝ) * (B ^ r * ε) := mul_le_mul_of_nonneg_right (by
          have hle : ((Finset.univ \ S).powersetCard r \ (goodSet n k \ S).powersetCard r).card ≤
              (Finset.univ (α := Fin n)).powerset.card :=
            Finset.card_le_card fun J _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
          simpa [Finset.card_powerset, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle)
          (by positivity)
    _ = (2 ^ n : ℝ) * B ^ r * ε := by ring

private theorem sum_esymmCompl_single_rem_le {n : ℕ} {d f : Fin n → ℝ} {k : ℕ} (hkn : k ≤ n)
    {B ε M : ℝ} (hd_nn : ∀ i, 0 ≤ d i) (hB1 : 1 ≤ B) (hd_B : ∀ i, d i ≤ B) (hε : 0 ≤ ε)
    (hBad : ∀ i : Fin n, k ≤ i.val → d i ≤ ε) (hf : ∀ a, |f a| ≤ M) :
    |∑ a ∈ goodSet n k, Matrix.esymmCompl d {a} k * f a| +
      |∑ a ∈ badSet n k, (Matrix.esymmCompl d {a} k - ∏ j ∈ goodSet n k, d j) * f a| ≤
      (n : ℝ) * ((2 ^ n : ℝ) * B ^ k * ε * M) := by
  have hb : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ),
      (∀ a ∈ s, 0 ≤ g a ∧ g a ≤ (2 ^ n : ℝ) * B ^ k * ε) →
      |∑ a ∈ s, g a * f a| ≤ (s.card : ℝ) * ((2 ^ n : ℝ) * B ^ k * ε * M) := fun s g hg ↦ by
    calc _ ≤ ∑ a ∈ s, |g a * f a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ s, (2 ^ n : ℝ) * B ^ k * ε * M := Finset.sum_le_sum fun a ha ↦ by
            rw [abs_mul, abs_of_nonneg (hg a ha).1]
            exact mul_le_mul (hg a ha).2 (hf a) (abs_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := hb (goodSet n k) (fun a ↦ Matrix.esymmCompl d {a} k) fun a ha ↦ by
    have hempty : (goodSet n k \ {a}).powersetCard k = ∅ := by
      have ha' : a.val < k := (Finset.mem_filter.mp ha).2
      rw [Finset.powersetCard_eq_empty, Finset.sdiff_singleton_eq_erase,
        Finset.card_erase_of_mem ha, card_good hkn]; omega
    simpa [hempty] using esymmCompl_decomp hd_nn hB1 hd_B hε hBad {a} k
  have h2 := hb (badSet n k) (fun a ↦ Matrix.esymmCompl d {a} k - ∏ j ∈ goodSet n k, d j)
    fun a ha ↦ by
      have haG : a ∉ goodSet n k := Finset.disjoint_right.mp (good_bad_disj n k) ha
      have hpc : (goodSet n k \ {a}).powersetCard k = {goodSet n k} := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem haG]
        conv_lhs => arg 1; rw [← card_good hkn]
        exact Finset.powersetCard_self _
      simpa [hpc] using esymmCompl_decomp hd_nn hB1 hd_B hε hBad {a} k
  linarith [show ((goodSet n k).card : ℝ) * ((2 ^ n : ℝ) * B ^ k * ε * M) +
      ((badSet n k).card : ℝ) * ((2 ^ n : ℝ) * B ^ k * ε * M) =
      (n : ℝ) * ((2 ^ n : ℝ) * B ^ k * ε * M) by rw [← add_mul, card_good_add_bad]]

private theorem esymmCompl_pair_good_good {n : ℕ} {d : Fin n → ℝ} {k : ℕ} (hkn : k ≤ n)
    {B ε : ℝ} (hd_nn : ∀ i, 0 ≤ d i) (hB1 : 1 ≤ B) (hd_B : ∀ i, d i ≤ B) (hε : 0 ≤ ε)
    (hBad : ∀ i : Fin n, k ≤ i.val → d i ≤ ε) {a b : Fin n}
    (ha : a.val < k) (hb : b.val < k) (hab : a ≠ b) :
    0 ≤ Matrix.esymmCompl d {a, b} (k - 1) ∧
      Matrix.esymmCompl d {a, b} (k - 1) ≤ (2 ^ n : ℝ) * B ^ (k - 1) * ε := by
  have hsub : ({a, b} : Finset (Fin n)) ⊆ goodSet n k := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [goodSet, ha]
    · rw [Finset.mem_singleton.mp hx]; simp [goodSet, hb]
  have hcard_lt : (goodSet n k \ {a, b}).card < k - 1 := by
    have h2 : 2 ≤ (goodSet n k).card := by
      rw [← Finset.card_pair hab]; exact Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hab, card_good hkn]
    rw [card_good hkn] at h2; omega
  simpa [Finset.powersetCard_eq_empty.mpr hcard_lt] using
    esymmCompl_decomp hd_nn hB1 hd_B hε hBad {a, b} (k - 1)

private theorem esymmCompl_pair_bad_bad {n : ℕ} {d : Fin n → ℝ} {k : ℕ}
    {B ε : ℝ} (hd_nn : ∀ i, 0 ≤ d i) (hB1 : 1 ≤ B) (hd_B : ∀ i, d i ≤ B) (hε : 0 ≤ ε)
    (hBad : ∀ i : Fin n, k ≤ i.val → d i ≤ ε) {a b : Fin n} (ha : k ≤ a.val) (hb : k ≤ b.val) :
    let QG := ∑ J ∈ (goodSet n k).powersetCard (k - 1), ∏ i ∈ J, d i
    0 ≤ Matrix.esymmCompl d {a, b} (k - 1) - QG ∧
      Matrix.esymmCompl d {a, b} (k - 1) - QG ≤ (2 ^ n : ℝ) * B ^ (k - 1) * ε := by
  have hsdiff : goodSet n k \ {a, b} = goodSet n k := by
    ext x; simp only [goodSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp, not_or]
    intro hx; constructor <;> (intro hxe; subst hxe; omega)
  simpa [hsdiff] using esymmCompl_decomp hd_nn hB1 hd_B hε hBad {a, b} (k - 1)

private theorem esymmCompl_pair_bad_good {n : ℕ} {d : Fin n → ℝ} {k : ℕ} (hkn : k ≤ n)
    {B ε : ℝ} (hd_nn : ∀ i, 0 ≤ d i) (hB1 : 1 ≤ B) (hd_B : ∀ i, d i ≤ B) (hε : 0 ≤ ε)
    (hBad : ∀ i : Fin n, k ≤ i.val → d i ≤ ε) {a j : Fin n}
    (ha : k ≤ a.val) (hj : j.val < k) (hdj : d j ≠ 0) :
    0 ≤ Matrix.esymmCompl d {a, j} (k - 1) - (∏ i ∈ goodSet n k, d i) / d j ∧
      Matrix.esymmCompl d {a, j} (k - 1) - (∏ i ∈ goodSet n k, d i) / d j ≤
        (2 ^ n : ℝ) * B ^ (k - 1) * ε := by
  have hjG : j ∈ goodSet n k := by simp [goodSet, hj]
  have hsdiff : goodSet n k \ {a, j} = (goodSet n k).erase j := by
    ext x; simp only [goodSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
    exact ⟨fun ⟨hx, _, hxj⟩ ↦ ⟨hxj, hx⟩, fun ⟨hxj, hx⟩ ↦ ⟨hx, fun hxa ↦ by subst hxa; omega, hxj⟩⟩
  have hpc : (goodSet n k \ {a, j}).powersetCard (k - 1) = {(goodSet n k).erase j} := by
    rw [hsdiff, ← show ((goodSet n k).erase j).card = k - 1 from by
      rw [Finset.card_erase_of_mem hjG, card_good hkn], Finset.powersetCard_self]
  have hprod : ∏ i ∈ (goodSet n k).erase j, d i = (∏ i ∈ goodSet n k, d i) / d j := by
    rw [eq_div_iff hdj, mul_comm, Finset.mul_prod_erase (goodSet n k) d hjG]
  simpa [hpc, hprod] using esymmCompl_decomp hd_nn hB1 hd_B hε hBad {a, j} (k - 1)

/-! ### 4. Differentiating `Δ w = F̃(w, ∇w)` along coordinate directions -/

private theorem deriv_gradient_smul {n : ℕ} {w : Euc n → ℝ} {d : Fin n → ℝ}
    (hw : ContDiffAt ℝ 2 w 0) (hdiag : hessianMatrix w 0 = Matrix.diagonal d) (a : Fin n) :
    HasDerivAt (fun t : ℝ ↦ gradient w (t • eVec a)) (d a • eVec a) 0 := by
  have hgrad_cd : ContDiffAt ℝ 1 (gradient w) 0 :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      0 (hw.fderiv_right (by norm_num))
  have hd0 : DifferentiableAt ℝ (gradient w) ((0 : ℝ) • eVec a) := by
    simpa [zero_smul] using hgrad_cd.differentiableAt (by simp)
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ gradient w (t • eVec a)) 0 := by
    change DifferentiableAt ℝ (gradient w ∘ fun t : ℝ ↦ t • eVec a) 0
    exact hd0.comp (0 : ℝ) (differentiableAt_id.smul_const (eVec a))
  refine hdiff.hasDerivAt.congr_deriv ?_; ext r
  have hproj : deriv (fun t : ℝ ↦ gradient w (t • eVec a) r) 0 =
      (deriv (fun t : ℝ ↦ gradient w (t • eVec a)) 0) r := by
    change deriv ((EuclideanSpace.proj r) ∘ fun t : ℝ ↦ gradient w (t • eVec a)) 0 = _
    exact ((EuclideanSpace.proj r).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdiff.hasDerivAt).deriv
  have hcoord : (fun t : ℝ ↦ gradient w (t • eVec a) r) =
      fun t : ℝ ↦ partialDeriv r w (t • eVec a) :=
    funext fun t ↦ by rw [← spatialGrad_eq_gradient, spatialGrad_apply]
  rw [← hproj, hcoord, ← partialDeriv_eq_deriv_smul
    ((ContDiffAt.partialDeriv hw (m := 1) (by norm_num) r).differentiableAt (by simp)) a,
    partialDeriv_partialDeriv_eq_hessianMatrix hw a r, hdiag]
  by_cases har : a = r
  · subst har; simp [eVec]
  · simp [Matrix.diagonal_apply_ne _ har, eVec, Ne.symm har]

private theorem deriv2_gradient_smul {n : ℕ} {w : Euc n → ℝ}
    (hw : ContDiffAt ℝ 3 w 0) (a : Fin n) :
    iteratedDeriv 2 (fun t : ℝ ↦ gradient w (t • eVec a)) 0 =
      ∑ r : Fin n, partialDeriv r (partialDeriv a (partialDeriv a w)) 0 • eVec r := by
  have hγ_cd : ContDiffAt ℝ 2 (gradient w ∘ fun t : ℝ ↦ t • eVec a) 0 :=
    (show ContDiffAt ℝ 2 (gradient w) ((0 : ℝ) • eVec a) by
      rw [zero_smul]
      exact (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt
        |>.comp 0 (hw.fderiv_right (by norm_num))).comp
      (0 : ℝ) (contDiffAt_id.smul contDiffAt_const)
  ext r
  have hproj_d1 : (deriv fun s : ℝ ↦ gradient w (s • eVec a) r) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ (deriv (fun s : ℝ ↦ gradient w (s • eVec a)) t) r :=
    ((hγ_cd.of_le one_le_two).eventually (by simp)).mono fun t ht ↦ by
      change deriv ((EuclideanSpace.proj r) ∘ fun s : ℝ ↦ gradient w (s • eVec a)) t = _
      exact ((EuclideanSpace.proj r).hasFDerivAt.comp_hasDerivAt t
        (ht.differentiableAt (by simp)).hasDerivAt).deriv
  have hproj_d2 : deriv (deriv fun s : ℝ ↦ gradient w (s • eVec a) r) 0 =
      (deriv (deriv fun s : ℝ ↦ gradient w (s • eVec a)) 0) r := by
    rw [hproj_d1.deriv_eq]
    change deriv ((EuclideanSpace.proj r) ∘ deriv fun s : ℝ ↦ gradient w (s • eVec a)) 0 = _
    exact ((EuclideanSpace.proj r).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hγ_cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, ← hproj_d2,
    show (fun t : ℝ ↦ gradient w (t • eVec a) r) = fun t : ℝ ↦ partialDeriv r w (t • eVec a) from
      funext fun t ↦ by rw [← spatialGrad_eq_gradient, spatialGrad_apply],
    ← partialDeriv_partialDeriv_eq_deriv_deriv_smul
      (ContDiffAt.partialDeriv hw (m := 2) (by norm_num) r) a,
    partialDeriv3_cycle hw r a]
  simp [eVec, Pi.single_apply]

private theorem contDiffAt_laplacian_of_four {n : ℕ} {w : Euc n → ℝ}
    (hw : ContDiffAt ℝ 4 w 0) : ContDiffAt ℝ 2 (Δ w) 0 :=
  (ContDiffAt.sum fun m _ ↦
    ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hw (m := 3) (by norm_num) m) (m := 2)
      (by norm_num) m).congr_of_eventuallyEq
    (((hw.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).eventually (by simp)).mono fun _ hy ↦
      laplacian_eq_sum_partialDeriv_of_contDiffAt hy)

private theorem pde_deriv1_eq {n : ℕ} {w : Euc n → ℝ} {d : Fin n → ℝ}
    {Ftilde : ℝ × Euc n → ℝ}
    (hw : ContDiffAt ℝ 4 w 0) (hdiag : hessianMatrix w 0 = Matrix.diagonal d)
    (hF : ContDiffAt ℝ 2 Ftilde (w 0, gradient w 0))
    (hpde : ∀ᶠ y in 𝓝 (0 : Euc n), Δ w y = Ftilde (w y, gradient w y)) (a : Fin n) :
    partialDeriv a (Δ w) 0 =
      deriv (fun s ↦ Ftilde (s, gradient w 0)) (w 0) * partialDeriv a w 0 +
        d a * fderiv ℝ Ftilde (w 0, gradient w 0) (0, eVec a) := by
  have hpde_t : (fun t : ℝ ↦ Δ w (t • eVec a)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ Ftilde (w (t • eVec a), gradient w (t • eVec a)) :=
    (show Δ w =ᶠ[𝓝 (0 : Euc n)] fun y ↦ Ftilde (w y, gradient w y) from hpde).comp_tendsto
      (tendsto_smul_eVec a)
  rw [partialDeriv_eq_deriv_smul ((contDiffAt_laplacian_of_four hw).differentiableAt (by simp)) a,
    hpde_t.deriv_eq]
  have hw1 : HasDerivAt (fun t : ℝ ↦ w (t • eVec a)) (partialDeriv a w 0) 0 := by
    rw [partialDeriv_eq_deriv_smul (hw.differentiableAt (by simp)) a]
    exact ((by simpa [zero_smul] using hw.differentiableAt (by simp) :
      DifferentiableAt ℝ w ((0 : ℝ) • eVec a)).comp (0 : ℝ)
        (differentiableAt_id.smul_const (eVec a))).hasDerivAt
  have hF' : HasFDerivAt Ftilde (fderiv ℝ Ftilde (w 0, gradient w 0))
      (w ((0 : ℝ) • eVec a), gradient w ((0 : ℝ) • eVec a)) := by
    simpa [zero_smul] using (hF.differentiableAt (by simp)).hasFDerivAt
  change deriv (Ftilde ∘ fun t : ℝ ↦ (w (t • eVec a), gradient w (t • eVec a))) 0 = _
  rw [(hF'.comp_hasDerivAt (0 : ℝ)
    (HasDerivAt.prodMk hw1 (deriv_gradient_smul (hw.of_le (by norm_num)) hdiag a))).deriv,
    show (partialDeriv a w 0, d a • eVec a) =
      partialDeriv a w 0 • ((1 : ℝ), (0 : Euc n)) + d a • ((0 : ℝ), eVec a) from by ext <;> simp,
    map_add, map_smul, map_smul,
    ((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (w 0)
      (HasDerivAt.prodMk (hasDerivAt_id (w 0)) (hasDerivAt_const (w 0) (gradient w 0)))).deriv.symm,
    smul_eq_mul, smul_eq_mul, mul_comm]; rfl

private theorem pde_deriv2_eq {n : ℕ} {w : Euc n → ℝ} {d : Fin n → ℝ}
    {Ftilde : ℝ × Euc n → ℝ}
    (hw : ContDiffAt ℝ 4 w 0) (hdiag : hessianMatrix w 0 = Matrix.diagonal d)
    (hF : ContDiffAt ℝ 2 Ftilde (w 0, gradient w 0))
    (hpde : ∀ᶠ y in 𝓝 (0 : Euc n), Δ w y = Ftilde (w y, gradient w y)) (a : Fin n) :
    partialDeriv a (partialDeriv a (Δ w)) 0 =
      deriv (deriv fun s ↦ Ftilde (s, gradient w 0)) (w 0) * (partialDeriv a w 0) ^ 2 +
        d a * (partialDeriv a w 0 *
            fderiv ℝ (fderiv ℝ Ftilde) (w 0, gradient w 0) (1, 0) (0, eVec a) +
          partialDeriv a w 0 *
            fderiv ℝ (fderiv ℝ Ftilde) (w 0, gradient w 0) (0, eVec a) (1, 0) +
          d a * fderiv ℝ (fderiv ℝ Ftilde) (w 0, gradient w 0) (0, eVec a) (0, eVec a) +
          fderiv ℝ Ftilde (w 0, gradient w 0) (1, 0)) +
        ∑ r : Fin n, partialDeriv r (partialDeriv a (partialDeriv a w)) 0 *
          fderiv ℝ Ftilde (w 0, gradient w 0) (0, eVec r) := by
  have hpde_t : (fun t : ℝ ↦ Δ w (t • eVec a)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ Ftilde (w (t • eVec a), gradient w (t • eVec a)) :=
    (show Δ w =ᶠ[𝓝 (0 : Euc n)] fun y ↦ Ftilde (w y, gradient w y) from hpde).comp_tendsto
      (tendsto_smul_eVec a)
  rw [partialDeriv_partialDeriv_eq_deriv_deriv_smul (contDiffAt_laplacian_of_four hw) a,
    hpde_t.deriv.deriv_eq]
  let γ : ℝ → ℝ × Euc n := fun t ↦ (w (t • eVec a), gradient w (t • eVec a))
  have h1 : ContDiffAt ℝ 2 (w ∘ fun t : ℝ ↦ t • eVec a) 0 :=
    (show ContDiffAt ℝ 2 w ((0 : ℝ) • eVec a) by rw [zero_smul]; exact hw.of_le (by norm_num)).comp
      (0 : ℝ) (contDiffAt_id.smul contDiffAt_const)
  have h2' : ContDiffAt ℝ 2 (gradient w ∘ fun t : ℝ ↦ t • eVec a) 0 :=
    (show ContDiffAt ℝ 2 (gradient w) ((0 : ℝ) • eVec a) by
      rw [zero_smul]
      exact (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt
        |>.comp 0 ((hw.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).fderiv_right (by norm_num))).comp
      (0 : ℝ) (contDiffAt_id.smul contDiffAt_const)
  have h2 := TauCeti.iteratedDeriv_two_comp (f := Ftilde) (γ := γ) (t := 0)
    (by simpa [γ] using hF) (h1.prodMk h2')
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  change deriv (deriv (Ftilde ∘ γ)) 0 = _; rw [h2]
  have hγ1 : deriv γ 0 = (partialDeriv a w 0, d a • eVec a) :=
    (HasDerivAt.prodMk
      (by rw [partialDeriv_eq_deriv_smul (hw.differentiableAt (by simp)) a]
          exact (h1.differentiableAt (by simp)).hasDerivAt)
      (deriv_gradient_smul (hw.of_le (by norm_num)) hdiag a)).deriv
  have hγ2 : iteratedDeriv 2 γ 0 =
      (d a, ∑ r : Fin n, partialDeriv r (partialDeriv a (partialDeriv a w)) 0 • eVec r) := by
    have hd1 : deriv γ =ᶠ[𝓝 (0 : ℝ)] fun t ↦
        (deriv (fun s : ℝ ↦ w (s • eVec a)) t, deriv (fun s : ℝ ↦ gradient w (s • eVec a)) t) := by
      filter_upwards [(h1.of_le one_le_two).eventually (by simp),
        (h2'.of_le one_le_two).eventually (by simp)] with t ht1 ht2
      exact (HasDerivAt.prodMk (ht1.differentiableAt (by simp)).hasDerivAt
        (ht2.differentiableAt (by simp)).hasDerivAt).deriv
    have hfst : HasDerivAt (deriv fun s : ℝ ↦ w (s • eVec a))
        (deriv (deriv fun s : ℝ ↦ w (s • eVec a)) 0) 0 :=
      ((h1.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
    have hsnd : HasDerivAt (deriv fun s : ℝ ↦ gradient w (s • eVec a))
        (deriv (deriv fun s : ℝ ↦ gradient w (s • eVec a)) 0) 0 :=
      ((h2'.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq, (HasDerivAt.prodMk hfst hsnd).deriv]
    ext
    · rw [← partialDeriv_partialDeriv_eq_deriv_deriv_smul (hw.of_le (by norm_num)) a,
        partialDeriv_partialDeriv_eq_hessianMatrix (hw.of_le (by norm_num)) a a, hdiag]; simp
    · have hgd2 := deriv2_gradient_smul (hw.of_le (by norm_num)) a
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hgd2; rw [hgd2]
  have hFtt : fderiv ℝ (fderiv ℝ Ftilde) (w 0, gradient w 0) (1, 0) (1, 0) =
      deriv (deriv fun s ↦ Ftilde (s, gradient w 0)) (w 0) := by
    let σ : ℝ → ℝ × Euc n := fun s ↦ (s, gradient w 0)
    have hσ2 := TauCeti.iteratedDeriv_two_comp (f := Ftilde) (γ := σ) (t := w 0)
      hF (contDiffAt_id.prodMk contDiffAt_const)
    have hσ1 : deriv σ = fun _ ↦ ((1 : ℝ), (0 : Euc n)) := funext fun s ↦
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s (gradient w 0))).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hσ1,
      deriv_const, map_zero, add_zero] at hσ2
    exact hσ2.symm
  rw [show γ 0 = (w 0, gradient w 0) by simp [γ], hγ1, hγ2,
    show (partialDeriv a w 0, d a • eVec a) =
      partialDeriv a w 0 • ((1 : ℝ), (0 : Euc n)) + d a • ((0 : ℝ), eVec a) from by ext <;> simp,
    show (d a, ∑ r : Fin n, partialDeriv r (partialDeriv a (partialDeriv a w)) 0 • eVec r) =
      d a • ((1 : ℝ), (0 : Euc n)) +
        ∑ r : Fin n, partialDeriv r (partialDeriv a (partialDeriv a w)) 0 • ((0 : ℝ), eVec r) from
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])]
  simp only [map_add, map_smul, map_sum, add_apply, smul_apply, smul_eq_mul, hFtt]; ring

/-! ### 5. Algebraic Term I and Term II bounds -/

private def klC₁ (n k : ℕ) (s₀ f₀ B M MF : ℝ) : ℝ :=
  let c₀ : ℝ := s₀ / ((Nat.choose n k : ℝ) * B ^ (k - 1))
  let A₁ : ℝ := 1 / c₀ ^ k
  B ^ k * (n : ℝ) * MF * A₁ + (n : ℝ) ^ 2 * (2 ^ n : ℝ) * B ^ (k - 1) * M * A₁ +
    2 * B ^ k * (n : ℝ) ^ 2 * (1 / c₀) * M * A₁ + 4 * (n : ℝ) * B ^ k / f₀ * MF * M * A₁

private def klC₂ (n k : ℕ) (s₀ f₀ B M MF : ℝ) : ℝ :=
  let c₀ : ℝ := s₀ / ((Nat.choose n k : ℝ) * B ^ (k - 1))
  let A₂ : ℝ := (n : ℝ) * (2 ^ n : ℝ) * B ^ k * M / c₀ ^ (2 * k)
  (n : ℝ) * (2 ^ n : ℝ) * B ^ k * M / c₀ ^ k + B ^ k * (n : ℝ) * MF * (2 * M + B + 1) / c₀ ^ k +
    B ^ k * (n : ℝ) * MF * A₂ + 8 * (n : ℝ) ^ 3 * (2 ^ n : ℝ) * B ^ (k - 1) * M ^ 2 / c₀ ^ k +
    (n : ℝ) ^ 2 * (2 ^ n : ℝ) * B ^ (k - 1) * M * A₂ +
    2 * B ^ k * (n : ℝ) ^ 2 * (1 / c₀) * M * A₂ +
    4 * (n : ℝ) * B ^ k / f₀ * MF * M * (MF / c₀ ^ k + A₂)

private theorem termI_bound_core {n k : ℕ} (hkn : k < n) {d w₁ Δwaa Fp : Fin n → ℝ}
    {w₃ : Fin n → Fin n → Fin n → ℝ} {B M MF c₀ ε gnorm ψ0 A₁ A₂ Ftt : ℝ}
    (hB1 : 1 ≤ B) (hM1 : 1 ≤ M) (hMF1 : 1 ≤ MF) (hc₀ : 0 < c₀) (hψ0 : 0 ≤ ψ0)
    (hgnorm : 0 ≤ gnorm) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hε_def : ε = ψ0 / c₀ ^ k)
    (hd_nn : ∀ i, 0 ≤ d i) (hd_B : ∀ i, d i ≤ B) (hd_bad : ∀ i : Fin n, k ≤ i.val → d i ≤ ε)
    (hΔw_le : ∀ a, |Δwaa a| ≤ M) (hFp_le : ∀ r, |Fp r| ≤ MF)
    (hS_bound : ∀ r, |∑ a ∈ badSet n k, w₃ r a a| ≤ A₁ * gnorm + A₂ * ψ0)
    (hpde_bad : ∀ a : Fin n, k ≤ a.val → Δwaa a ≤
      Ftt * (w₁ a) ^ 2 + ε * MF * (2 * M + B + 1) + ∑ r : Fin n, w₃ r a a * Fp r) :
    ∑ a : Fin n, Matrix.esymmCompl d {a} k * Δwaa a ≤
      (∏ j ∈ goodSet n k, d j) * Ftt * (∑ a ∈ badSet n k, (w₁ a) ^ 2) +
        (B ^ k * (n : ℝ) * MF * A₁) * gnorm +
        ((n : ℝ) * (2 ^ n : ℝ) * B ^ k * M / c₀ ^ k +
          B ^ k * (n : ℝ) * MF * (2 * M + B + 1) / c₀ ^ k + B ^ k * (n : ℝ) * MF * A₂) * ψ0 := by
  let PG := ∏ j ∈ goodSet n k, d j; have hε_nn : 0 ≤ ε := by rw [hε_def]; positivity
  have hPG_nn : 0 ≤ PG := Finset.prod_nonneg fun j _ ↦ hd_nn j
  have hPG_ub : PG ≤ B ^ k := prod_good_le hkn.le hd_nn hd_B
  have hsplit : ∑ a : Fin n, Matrix.esymmCompl d {a} k * Δwaa a =
      (∑ a ∈ goodSet n k, Matrix.esymmCompl d {a} k * Δwaa a) +
      (∑ a ∈ badSet n k, (Matrix.esymmCompl d {a} k - PG) * Δwaa a) +
      PG * ∑ a ∈ badSet n k, Δwaa a := by
    rw [← good_bad_union n k, Finset.sum_union (good_bad_disj n k)]
    simp only [Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]; ring
  have hrem_le : (∑ a ∈ goodSet n k, Matrix.esymmCompl d {a} k * Δwaa a) +
      (∑ a ∈ badSet n k, (Matrix.esymmCompl d {a} k - PG) * Δwaa a) ≤
      (n : ℝ) * ((2 ^ n : ℝ) * B ^ k * ε * M) :=
    (add_le_add (le_abs_self _) (le_abs_self _)).trans
      (sum_esymmCompl_single_rem_le hkn.le hd_nn hB1 hd_B hε_nn hd_bad hΔw_le)
  have hbad_sum : ∑ a ∈ badSet n k, Δwaa a ≤ Ftt * (∑ a ∈ badSet n k, (w₁ a) ^ 2) +
      (n : ℝ) * (ε * MF * (2 * M + B + 1)) + (n : ℝ) * MF * (A₁ * gnorm + A₂ * ψ0) := by
    have h1 := Finset.sum_le_sum fun a (ha : a ∈ badSet n k) ↦
      hpde_bad a (Finset.mem_filter.mp ha).2
    have h2 : ∑ a ∈ badSet n k, (Ftt * (w₁ a) ^ 2 + ε * MF * (2 * M + B + 1) +
          ∑ r : Fin n, w₃ r a a * Fp r) =
        Ftt * (∑ a ∈ badSet n k, (w₁ a) ^ 2) +
          ((badSet n k).card : ℝ) * (ε * MF * (2 * M + B + 1)) +
        ∑ r : Fin n, (∑ a ∈ badSet n k, w₃ r a a) * Fp r := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
    have h3 : ((badSet n k).card : ℝ) * (ε * MF * (2 * M + B + 1)) ≤
        (n : ℝ) * (ε * MF * (2 * M + B + 1)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_univ (badSet n k)).trans_eq (Fintype.card_fin n))
      (by positivity)
    have h4 : ∑ r : Fin n, (∑ a ∈ badSet n k, w₃ r a a) * Fp r ≤
        (n : ℝ) * ((A₁ * gnorm + A₂ * ψ0) * MF) :=
      sum_le_n_mul (by positivity) fun r _ ↦ (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul (hS_bound r) (hFp_le r) (abs_nonneg _) (by positivity))
    linarith
  have hPG_mul := mul_le_mul_of_nonneg_left hbad_sum hPG_nn
  have hPG_err := mul_le_mul_of_nonneg_right hPG_ub
    (by positivity : 0 ≤ (n : ℝ) * (ε * MF * (2 * M + B + 1)) +
      (n : ℝ) * MF * (A₁ * gnorm + A₂ * ψ0))
  linarith [show PG * (Ftt * (∑ a ∈ badSet n k, (w₁ a) ^ 2) +
      (n : ℝ) * (ε * MF * (2 * M + B + 1)) + (n : ℝ) * MF * (A₁ * gnorm + A₂ * ψ0)) =
      PG * Ftt * (∑ a ∈ badSet n k, (w₁ a) ^ 2) +
      PG * ((n : ℝ) * (ε * MF * (2 * M + B + 1)) + (n : ℝ) * MF * (A₁ * gnorm + A₂ * ψ0)) by ring,
    show (n : ℝ) * ((2 ^ n : ℝ) * B ^ k * ε * M) +
      B ^ k * ((n : ℝ) * (ε * MF * (2 * M + B + 1)) + (n : ℝ) * MF * (A₁ * gnorm + A₂ * ψ0)) =
      (B ^ k * (n : ℝ) * MF * A₁) * gnorm +
      ((n : ℝ) * (2 ^ n : ℝ) * B ^ k * M / c₀ ^ k +
        B ^ k * (n : ℝ) * MF * (2 * M + B + 1) / c₀ ^ k + B ^ k * (n : ℝ) * MF * A₂) * ψ0 by
      rw [hε_def]; ring]

private theorem termII_bound_core {n k : ℕ} (hkn : k < n) {d w₁ Fp : Fin n → ℝ}
    {w₃ : Fin n → Fin n → Fin n → ℝ} {u : Fin n → Fin n → ℝ}
    {f₀ F₀ B M MF c₀ ε gnorm ψ0 A₁ A₂ Ft : ℝ}
    (hf₀ : 0 < f₀) (hf_lb : f₀ ≤ F₀) (hB1 : 1 ≤ B) (hM1 : 1 ≤ M) (hMF1 : 1 ≤ MF)
    (hc₀ : 0 < c₀) (hψ0 : 0 ≤ ψ0) (hgnorm : 0 ≤ gnorm) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hε_def : ε = ψ0 / c₀ ^ k) (hd_nn : ∀ i, 0 ≤ d i) (hd_B : ∀ i, d i ≤ B)
    (hd_good : ∀ j : Fin n, j.val < k → c₀ ≤ d j)
    (hd_bad : ∀ i : Fin n, k ≤ i.val → d i ≤ ε) (htr_F₀ : ∑ i : Fin n, d i = F₀)
    (hw1_le : ∀ a, |w₁ a| ≤ M) (hw3_le : ∀ m a b, |w₃ m a b| ≤ M)
    (hw3_symm : ∀ m a b, w₃ m a b = w₃ m b a) (hFt_le : |Ft| ≤ MF) (hFp_le : ∀ a, |Fp a| ≤ MF)
    (hS_bound : ∀ m, |∑ a ∈ badSet n k, w₃ m a a| ≤ A₁ * gnorm + A₂ * ψ0)
    (hu_eq : ∀ a j, u a j = w₃ j a j)
    (hu_sum : ∀ a : Fin n, k ≤ a.val → ∑ j ∈ goodSet n k, u a j =
      Ft * w₁ a + (d a * Fp a - ∑ b ∈ badSet n k, w₃ a b b)) :
    ∑ m : Fin n, ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        Matrix.esymmCompl d {a, b} (k - 1) * (w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2) ≤
      -(2 * (∏ j ∈ goodSet n k, d j) / F₀) * Ft ^ 2 * (∑ a ∈ badSet n k, (w₁ a) ^ 2) +
        8 * (n : ℝ) ^ 3 * (2 ^ n : ℝ) * B ^ (k - 1) * M ^ 2 * ε +
        ((n : ℝ) ^ 2 * (2 ^ n : ℝ) * B ^ (k - 1) * M +
          2 * B ^ k * (n : ℝ) ^ 2 * (1 / c₀) * M) * (A₁ * gnorm + A₂ * ψ0) +
        4 * (n : ℝ) * B ^ k / f₀ * MF * M * (ε * MF + (A₁ * gnorm + A₂ * ψ0)) := by
  let G := goodSet n k; let Bad := badSet n k; let PG := ∏ j ∈ G, d j
  let QG := ∑ J ∈ G.powersetCard (k - 1), ∏ i ∈ J, d i
  let S : Fin n → ℝ := fun m ↦ ∑ a ∈ Bad, w₃ m a a
  let gT : Fin n → Fin n → Fin n → ℝ := fun m a b ↦
    Matrix.esymmCompl d {a, b} (k - 1) * (w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2)
  have hε_nn : 0 ≤ ε := by rw [hε_def]; positivity
  have hF₀_pos : 0 < F₀ := lt_of_lt_of_le hf₀ hf_lb
  have hPG_nn : 0 ≤ PG := Finset.prod_nonneg fun j _ ↦ hd_nn j
  have hPG_ub : PG ≤ B ^ k := prod_good_le hkn.le hd_nn hd_B
  have hQG_nn : 0 ≤ QG := Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hd_nn i
  have hQG_ub : QG ≤ (2 ^ n : ℝ) * B ^ (k - 1) := by
    calc QG ≤ ∑ _J ∈ G.powersetCard (k - 1), B ^ (k - 1) := Finset.sum_le_sum fun J hJ ↦ by
          calc ∏ i ∈ J, d i ≤ ∏ _i ∈ J, B :=
                Finset.prod_le_prod₀ (fun i _ ↦ hd_nn i) fun i _ ↦ hd_B i
            _ = B ^ (k - 1) := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
      _ = ((G.powersetCard (k - 1)).card : ℝ) * B ^ (k - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ n : ℝ) * B ^ (k - 1) := mul_le_mul_of_nonneg_right (by
          have hle : (G.powersetCard (k - 1)).card ≤ (Finset.univ (α := Fin n)).powerset.card :=
            Finset.card_le_card fun J _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
          simpa [Finset.card_powerset, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle)
          (by positivity)
  have hS_triv : ∀ m, |S m| ≤ (n : ℝ) * M := fun m ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_n_mul (by linarith) fun a _ ↦ hw3_le m a a)
  have hquad_le : ∀ m a b, |w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2| ≤ 2 * M ^ 2 := fun m a b ↦ by
    refine (abs_sub _ _).trans (by
      have h1 : |w₃ m a a * w₃ m b b| ≤ M ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (hw3_le m a a) (hw3_le m b b) (abs_nonneg _) (by linarith)
      have h2 : |(w₃ m a b) ^ 2| ≤ M ^ 2 := by
        rw [abs_pow, sq, sq]
        exact mul_le_mul (hw3_le m a b) (hw3_le m a b) (abs_nonneg _) (by linarith)
      linarith)
  have hsplit : ∑ m : Fin n, ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, gT m a b =
      (∑ m : Fin n, ∑ a ∈ G, ∑ b ∈ G.erase a, gT m a b) +
      (∑ m : Fin n, ∑ a ∈ Bad, ∑ b ∈ Bad.erase a, gT m a b) +
      2 * (∑ m : Fin n, ∑ a ∈ Bad, ∑ j ∈ G, gT m a j) := by
    have hinner : ∀ m, ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, gT m a b =
        (∑ a ∈ G, ∑ b ∈ G.erase a, gT m a b) + (∑ a ∈ Bad, ∑ b ∈ Bad.erase a, gT m a b) +
        2 * (∑ a ∈ Bad, ∑ j ∈ G, gT m a j) := fun m ↦ by
      rw [← good_bad_union n k, Finset.sum_union (good_bad_disj n k)]
      have hGp : ∑ a ∈ G, ∑ b ∈ (G ∪ Bad).erase a, gT m a b =
          (∑ a ∈ G, ∑ b ∈ G.erase a, gT m a b) + ∑ a ∈ G, ∑ b ∈ Bad, gT m a b := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem (Finset.disjoint_left.mp (good_bad_disj n k) ha),
          Finset.sum_union ((good_bad_disj n k).mono_left (Finset.erase_subset a G))]
      have hBp : ∑ a ∈ Bad, ∑ b ∈ (G ∪ Bad).erase a, gT m a b =
          (∑ a ∈ Bad, ∑ j ∈ G, gT m a j) + ∑ a ∈ Bad, ∑ b ∈ Bad.erase a, gT m a b := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem (Finset.disjoint_right.mp (good_bad_disj n k) ha),
          Finset.sum_union ((good_bad_disj n k).mono_right (Finset.erase_subset a Bad))]
      have hsym : ∑ a ∈ G, ∑ b ∈ Bad, gT m a b = ∑ a ∈ Bad, ∑ j ∈ G, gT m a j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [gT, Finset.pair_comm j a, hw3_symm m j a]; ring
      rw [hGp, hBp, hsym]; ring
    simp only [hinner, Finset.sum_add_distrib, Finset.mul_sum]
  let E : ℝ := (2 ^ n : ℝ) * B ^ (k - 1) * ε * (2 * M ^ 2)
  have htriple : ∀ (P : Fin n → Finset (Fin n)) (Q : Fin n → Fin n → Finset (Fin n))
      (f : Fin n → Fin n → Fin n → ℝ), (∀ m, ∀ a ∈ P m, ∀ b ∈ Q m a, f m a b ≤ E) →
      ∑ m : Fin n, ∑ a ∈ P m, ∑ b ∈ Q m a, f m a b ≤
        2 * (n : ℝ) ^ 3 * (2 ^ n : ℝ) * B ^ (k - 1) * M ^ 2 * ε := fun P Q f hf ↦ by
    have h := sum_le_n_mul (s := Finset.univ) (C := (n : ℝ) * ((n : ℝ) * E)) (by positivity)
      fun m _ ↦ sum_le_n_mul (by positivity) fun a ha ↦
        sum_le_n_mul (by positivity) fun b hb ↦ hf m a ha b hb
    linarith [show (n : ℝ) * ((n : ℝ) * ((n : ℝ) * E)) =
      2 * (n : ℝ) ^ 3 * (2 ^ n : ℝ) * B ^ (k - 1) * M ^ 2 * ε by simp only [E]; ring]
  have hII1 := htriple (fun _ ↦ G) (fun _ a ↦ G.erase a) gT fun m a ha b hb ↦
    (le_abs_self _).trans (by
      have he := esymmCompl_pair_good_good hkn.le hd_nn hB1 hd_B hε_nn hd_bad
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
        (Finset.mem_erase.mp hb).1.symm
      simp only [gT, abs_mul, abs_of_nonneg he.1]
      exact mul_le_mul he.2 (hquad_le m a b) (abs_nonneg _) (by positivity))
  have hII2 : ∑ m : Fin n, ∑ a ∈ Bad, ∑ b ∈ Bad.erase a, gT m a b ≤
      2 * (n : ℝ) ^ 3 * (2 ^ n : ℝ) * B ^ (k - 1) * M ^ 2 * ε +
      (n : ℝ) ^ 2 * (2 ^ n : ℝ) * B ^ (k - 1) * M * (A₁ * gnorm + A₂ * ψ0) := by
    have hsp : ∀ m, ∑ a ∈ Bad, ∑ b ∈ Bad.erase a, gT m a b =
        (∑ a ∈ Bad, ∑ b ∈ Bad.erase a,
          (Matrix.esymmCompl d {a, b} (k - 1) - QG) * (w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2)) +
        QG * ∑ a ∈ Bad, ∑ b ∈ Bad.erase a, (w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2) := fun m ↦ by
      simp only [gT, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hsp, Finset.sum_add_distrib]
    have hrem := htriple (fun _ ↦ Bad) (fun _ a ↦ Bad.erase a)
      (fun m a b ↦ (Matrix.esymmCompl d {a, b} (k - 1) - QG) *
        (w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2)) fun m a ha b hb ↦ (le_abs_self _).trans (by
          have he := esymmCompl_pair_bad_bad hd_nn hB1 hd_B hε_nn hd_bad
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
          rw [abs_mul, abs_of_nonneg he.1]
          exact mul_le_mul he.2 (hquad_le m a b) (abs_nonneg _) (by positivity))
    have hmain : ∑ m : Fin n, QG * ∑ a ∈ Bad, ∑ b ∈ Bad.erase a,
        (w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2) ≤
        (n : ℝ) * (((2 ^ n : ℝ) * B ^ (k - 1)) * ((n : ℝ) * M * (A₁ * gnorm + A₂ * ψ0))) :=
      sum_le_n_mul (by positivity) fun m _ ↦ by
        have hdiag_sq : (S m) ^ 2 = (∑ a ∈ Bad, (w₃ m a a) ^ 2) +
            ∑ a ∈ Bad, ∑ b ∈ Bad.erase a, w₃ m a a * w₃ m b b := by
          simp only [S, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [← Finset.add_sum_erase Bad (fun b ↦ w₃ m b b * w₃ m a a) ha]
          congr 1; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
        have h1 : ∑ a ∈ Bad, ∑ b ∈ Bad.erase a, (w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2) ≤
            (S m) ^ 2 :=
          (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            sub_le_self _ (sq_nonneg _)).trans (by
              have : 0 ≤ ∑ a ∈ Bad, (w₃ m a a) ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
              linarith)
        exact (mul_le_mul_of_nonneg_left h1 hQG_nn).trans (mul_le_mul hQG_ub
          (by rw [← sq_abs, sq]
              exact mul_le_mul (hS_triv m) (hS_bound m) (abs_nonneg _) (by positivity))
          (sq_nonneg _) (by positivity))
    linarith
  have hII34 : 2 * (∑ m : Fin n, ∑ a ∈ Bad, ∑ j ∈ G, gT m a j) ≤
      -(2 * PG / F₀) * Ft ^ 2 * (∑ a ∈ Bad, (w₁ a) ^ 2) +
      4 * (n : ℝ) ^ 3 * (2 ^ n : ℝ) * B ^ (k - 1) * M ^ 2 * ε +
      2 * B ^ k * (n : ℝ) ^ 2 * (1 / c₀) * M * (A₁ * gnorm + A₂ * ψ0) +
      4 * (n : ℝ) * B ^ k / f₀ * MF * M * (ε * MF + (A₁ * gnorm + A₂ * ψ0)) := by
    have hsp34 : ∑ m : Fin n, ∑ a ∈ Bad, ∑ j ∈ G, gT m a j =
        (∑ m : Fin n, ∑ a ∈ Bad, ∑ j ∈ G,
          (Matrix.esymmCompl d {a, j} (k - 1) - PG / d j) *
            (w₃ m a a * w₃ m j j - (w₃ m a j) ^ 2)) +
        (PG * ∑ m : Fin n, ∑ j ∈ G, (1 / d j) * w₃ m j j * S m) -
        (PG * ∑ a ∈ Bad, ∑ j ∈ G, (1 / d j) * ∑ m : Fin n, (w₃ m a j) ^ 2) := by
      have h1 : ∀ m, ∑ a ∈ Bad, ∑ j ∈ G, gT m a j =
          (∑ a ∈ Bad, ∑ j ∈ G, (Matrix.esymmCompl d {a, j} (k - 1) - PG / d j) *
            (w₃ m a a * w₃ m j j - (w₃ m a j) ^ 2)) +
          ((PG * ∑ j ∈ G, (1 / d j) * w₃ m j j * S m) -
            (PG * ∑ a ∈ Bad, ∑ j ∈ G, (1 / d j) * (w₃ m a j) ^ 2)) := fun m ↦ by
        have hsub : ∑ a ∈ Bad, ∑ j ∈ G, (PG / d j) * (w₃ m a a * w₃ m j j - (w₃ m a j) ^ 2) =
            (PG * ∑ j ∈ G, (1 / d j) * w₃ m j j * S m) -
            (PG * ∑ a ∈ Bad, ∑ j ∈ G, (1 / d j) * (w₃ m a j) ^ 2) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [← hsub]; simp only [gT, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [add_sub_assoc]; congr 3; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    have hrem := htriple (fun _ ↦ Bad) (fun _ _ ↦ G)
      (fun m a j ↦ (Matrix.esymmCompl d {a, j} (k - 1) - PG / d j) *
        (w₃ m a a * w₃ m j j - (w₃ m a j) ^ 2)) fun m a ha j hj ↦ (le_abs_self _).trans (by
          have hdj_pos : 0 < d j := lt_of_lt_of_le hc₀ (hd_good j (Finset.mem_filter.mp hj).2)
          have he := esymmCompl_pair_bad_good hkn.le hd_nn hB1 hd_B hε_nn hd_bad
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hj).2 hdj_pos.ne'
          rw [abs_mul, abs_of_nonneg he.1]
          exact mul_le_mul he.2 (hquad_le m a j) (abs_nonneg _) (by positivity))
    have hpos_part : PG * ∑ m : Fin n, ∑ j ∈ G, (1 / d j) * w₃ m j j * S m ≤
        B ^ k * (n : ℝ) ^ 2 * (1 / c₀) * M * (A₁ * gnorm + A₂ * ψ0) := by
      have hsum : ∑ m : Fin n, ∑ j ∈ G, (1 / d j) * w₃ m j j * S m ≤
          (n : ℝ) * ((n : ℝ) * ((1 / c₀) * M * (A₁ * gnorm + A₂ * ψ0))) :=
        sum_le_n_mul (by positivity) fun m _ ↦ sum_le_n_mul (by positivity) fun j hj ↦
          (le_abs_self _).trans (by
            have hdj_lb : c₀ ≤ d j := hd_good j (Finset.mem_filter.mp hj).2
            rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (lt_of_lt_of_le hc₀ hdj_lb))]
            exact mul_le_mul (mul_le_mul (one_div_le_one_div_of_le hc₀ hdj_lb) (hw3_le m j j)
              (abs_nonneg _) (by positivity)) (hS_bound m) (abs_nonneg _) (by positivity))
      have hsum' : ∑ m : Fin n, ∑ j ∈ G, (1 / d j) * w₃ m j j * S m ≤
          (n : ℝ) ^ 2 * (1 / c₀) * M * (A₁ * gnorm + A₂ * ψ0) := by linarith
      exact ((mul_le_mul_of_nonneg_left hsum' hPG_nn).trans
        (mul_le_mul_of_nonneg_right hPG_ub (by positivity))).trans (by ring_nf; rfl)
    have hCS_a : ∀ a ∈ Bad,
        (Ft * w₁ a) ^ 2 - 2 * (MF * M) * (ε * MF + (A₁ * gnorm + A₂ * ψ0)) ≤
          F₀ * ∑ j ∈ G, (1 / d j) * ∑ m : Fin n, (w₃ m a j) ^ 2 := fun a ha ↦ by
      have hdrop : ∑ j ∈ G, (u a j) ^ 2 / d j ≤
          ∑ j ∈ G, (1 / d j) * ∑ m : Fin n, (w₃ m a j) ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ by
          have hdj_pos : 0 < d j := lt_of_lt_of_le hc₀ (hd_good j (Finset.mem_filter.mp hj).2)
          rw [hu_eq a j, div_eq_inv_mul, one_div]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun m ↦ (w₃ m a j) ^ 2)
            (fun m _ ↦ sq_nonneg _) (Finset.mem_univ j)) (inv_nonneg.mpr hdj_pos.le)
      have hCS : (∑ j ∈ G, u a j) ^ 2 ≤ (∑ j ∈ G, d j) * ∑ j ∈ G, (u a j) ^ 2 / d j := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq G
          (fun j ↦ Real.sqrt (d j)) (fun j ↦ u a j / Real.sqrt (d j))
        have hlhs : ∑ j ∈ G, Real.sqrt (d j) * (u a j / Real.sqrt (d j)) = ∑ j ∈ G, u a j :=
          Finset.sum_congr rfl fun j hj ↦ mul_div_cancel₀ _
            (Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀ (hd_good j (Finset.mem_filter.mp hj).2))).ne'
        have hrhs1 : ∑ j ∈ G, Real.sqrt (d j) ^ 2 = ∑ j ∈ G, d j :=
          Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hd_nn j)
        have hrhs2 : ∑ j ∈ G, (u a j / Real.sqrt (d j)) ^ 2 = ∑ j ∈ G, (u a j) ^ 2 / d j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, Real.sq_sqrt (hd_nn j)]
        rwa [hlhs, hrhs1, hrhs2] at hcs
      let δ : ℝ := d a * Fp a - S a
      have hδ_le : |δ| ≤ ε * MF + (A₁ * gnorm + A₂ * ψ0) :=
        (abs_sub _ _).trans (add_le_add (by
          rw [abs_mul, abs_of_nonneg (hd_nn a)]
          exact mul_le_mul (hd_bad a (Finset.mem_filter.mp ha).2) (hFp_le a) (abs_nonneg _) hε_nn)
          (hS_bound a))
      have hsq_lb : (Ft * w₁ a) ^ 2 - 2 * (MF * M) * (ε * MF + (A₁ * gnorm + A₂ * ψ0)) ≤
          (∑ j ∈ G, u a j) ^ 2 := by
        rw [hu_sum a (Finset.mem_filter.mp ha).2]
        have hFt1 : |Ft * w₁ a| ≤ MF * M := by
          rw [abs_mul]; exact mul_le_mul hFt_le (hw1_le a) (abs_nonneg _) (by linarith)
        have hprod : |Ft * w₁ a| * |δ| ≤ (MF * M) * (ε * MF + (A₁ * gnorm + A₂ * ψ0)) :=
          mul_le_mul hFt1 hδ_le (abs_nonneg _) (by positivity)
        have hcross : -(Ft * w₁ a * δ) ≤ |Ft * w₁ a| * |δ| := by rw [← abs_mul]; exact neg_le_abs _
        nlinarith [sq_nonneg δ]
      have hu2_nn : 0 ≤ ∑ j ∈ G, (u a j) ^ 2 / d j := Finset.sum_nonneg fun j hj ↦
        div_nonneg (sq_nonneg _) (lt_of_lt_of_le hc₀ (hd_good j (Finset.mem_filter.mp hj).2)).le
      exact hsq_lb.trans (hCS.trans
        ((mul_le_mul_of_nonneg_right (htr_F₀ ▸ Finset.sum_le_univ_sum_of_nonneg hd_nn) hu2_nn).trans
          (mul_le_mul_of_nonneg_left hdrop hF₀_pos.le)))
    have hsum_CS : Ft ^ 2 * (∑ a ∈ Bad, (w₁ a) ^ 2) -
        (Bad.card : ℝ) * (2 * (MF * M) * (ε * MF + (A₁ * gnorm + A₂ * ψ0))) ≤
        F₀ * ∑ a ∈ Bad, ∑ j ∈ G, (1 / d j) * ∑ m : Fin n, (w₃ m a j) ^ 2 := by
      have h := Finset.sum_le_sum hCS_a
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        mul_pow] at h; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_CS
      (div_nonneg (by positivity : 0 ≤ 2 * PG) hF₀_pos.le)
    have hcancel : 2 * PG / F₀ * (F₀ * ∑ a ∈ Bad, ∑ j ∈ G, (1 / d j) *
        ∑ m : Fin n, (w₃ m a j) ^ 2) =
        2 * PG * ∑ a ∈ Bad, ∑ j ∈ G, (1 / d j) * ∑ m : Fin n, (w₃ m a j) ^ 2 := by
      field_simp [hF₀_pos.ne']
    have herr : 2 * PG / F₀ * ((Bad.card : ℝ) *
        (2 * (MF * M) * (ε * MF + (A₁ * gnorm + A₂ * ψ0)))) ≤
        4 * (n : ℝ) * B ^ k / f₀ * MF * M * (ε * MF + (A₁ * gnorm + A₂ * ψ0)) := by
      have hfrac : 2 * PG / F₀ ≤ 2 * B ^ k / f₀ :=
        (div_le_div_iff₀ hF₀_pos hf₀).mpr (mul_le_mul (by linarith) hf_lb hf₀.le (by positivity))
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul hfrac
          (by exact_mod_cast (Finset.card_le_univ Bad).trans_eq (Fintype.card_fin n) :
            (Bad.card : ℝ) ≤ (n : ℝ)) (Nat.cast_nonneg _) (by positivity))
        (by positivity : 0 ≤ 2 * (MF * M) * (ε * MF + (A₁ * gnorm + A₂ * ψ0)))
      linarith [show 2 * PG / F₀ * ((Bad.card : ℝ) *
          (2 * (MF * M) * (ε * MF + (A₁ * gnorm + A₂ * ψ0)))) =
          2 * PG / F₀ * (Bad.card : ℝ) * (2 * (MF * M) * (ε * MF + (A₁ * gnorm + A₂ * ψ0))) by ring,
        show 2 * B ^ k / f₀ * (n : ℝ) * (2 * (MF * M) * (ε * MF + (A₁ * gnorm + A₂ * ψ0))) =
          4 * (n : ℝ) * B ^ k / f₀ * MF * M * (ε * MF + (A₁ * gnorm + A₂ * ψ0)) by ring]
    rw [hcancel] at hmul; rw [hsp34]; linarith
  rw [hsplit]; linarith

/-! ### 6. Pointwise differential inequality on a compact ball -/

private theorem pointwise_laplacian_ineq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ 4 v Ω)
    (hconv : ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ v) x z z)
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hmap : ∀ x ∈ Ω, (v x, gradient v x) ∈ D)
    {F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F D)
    (hpde : ∀ x ∈ Ω, Δ v x = F (v x, gradient v x))
    (hKL : ∀ x ∈ Ω, KorevaarLewisCondition F (v x) (gradient v x))
    {s₀ f₀ B M MF : ℝ} (hs₀ : 0 < s₀) (hf₀ : 0 < f₀) (hB1 : 1 ≤ B) (hM1 : 1 ≤ M) (hMF1 : 1 ≤ MF)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hs_lb : s₀ ≤ (hessianMatrix v x).sumPrincipalMinors k)
    (hf_lb : f₀ ≤ F (v x, gradient v x)) (htr_ub : (hessianMatrix v x).trace ≤ B)
    (hM1_ub : ‖fderiv ℝ v x‖ ≤ M) (hM3_ub : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M)
    (hM4_ub : ‖fderiv ℝ (fderiv ℝ (Δ v)) x‖ ≤ M)
    (hMF1_ub : ‖fderiv ℝ F (v x, gradient v x)‖ ≤ MF)
    (hMF2_ub : ‖fderiv ℝ (fderiv ℝ F) (v x, gradient v x)‖ ≤ MF) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (hessianMatrix v y).sumPrincipalMinors (k + 1)
    Δ φ x ≤ klC₁ n k s₀ f₀ B M MF * ‖gradient φ x‖ + klC₂ n k s₀ f₀ B M MF * φ x := by
  intro φ
  have hvx4 : ContDiffAt ℝ 4 v x := hv.contDiffAt (hΩ.mem_nhds hx)
  have hvx2 : ContDiffAt ℝ 2 v x := hvx4.of_le (by norm_num)
  have hM_herm := isHermitian_hessianMatrix hvx2
  have hM_psd : (hessianMatrix v x).PosSemidef :=
    (posSemidef_hessianMatrix_iff hvx2).mpr (hconv x hx)
  let d : Fin n → ℝ := hM_herm.sortedEigenvalues
  let l : Euc n ≃ₗᵢ[ℝ] Euc n :=
    (EuclideanSpace.basisFun (Fin n) ℝ).equiv hM_herm.sortedEigenvectorBasis (Equiv.refl (Fin n))
  let w : Euc n → ℝ := fun y ↦ v (x + l y); let ψ : Euc n → ℝ := fun y ↦ φ (x + l y)
  let L : ℝ × Euc n →L[ℝ] ℝ × Euc n :=
    ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ) l.toContinuousLinearMap
  let Ftilde : ℝ × Euc n → ℝ := F ∘ L
  have hdiag : hessianMatrix w 0 = Matrix.diagonal d := hessianMatrix_comp_add_eigenIsometry hvx2
  have hΩ_nhds : ∀ᶠ y in 𝓝 (0 : Euc n), x + l y ∈ Ω :=
    (continuousAt_const.add l.continuous.continuousAt).eventually (by simpa using hΩ.mem_nhds hx)
  have hw4 : ContDiffAt ℝ 4 w 0 :=
    (by simpa using hvx4 : ContDiffAt ℝ 4 v (x + l 0)).comp 0
      (contDiffAt_const.add l.toContinuousLinearEquiv.contDiff.contDiffAt)
  have hψ_eq : ψ =ᶠ[𝓝 (0 : Euc n)] fun y ↦ (hessianMatrix w y).sumPrincipalMinors (k + 1) :=
    hΩ_nhds.mono fun _ hy ↦ (sumPrincipalMinors_hessianMatrix_comp_add_isometry x l
      ((hv.contDiffAt (hΩ.mem_nhds hy)).of_le (by norm_num)) (k + 1)).symm
  have hψ0 : ψ 0 = φ x := by simp [ψ]
  have hψ0_nn : 0 ≤ ψ 0 := hψ0 ▸ hM_psd.sumPrincipalMinors_nonneg (k + 1)
  have hgradψ : ‖gradient ψ 0‖ = ‖gradient φ x‖ := by
    have h1 := gradient_comp_add_isometry (φ := φ) x l 0; simp only [map_zero, add_zero] at h1
    change ‖gradient (fun z ↦ φ (x + l z)) 0‖ = _; rw [h1, l.symm.norm_map]
  have hlapψ : Δ ψ 0 = Δ φ x := by simpa [ψ] using laplacian_comp_add_isometry φ x l 0
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 :=
    (ContDiffAt.sumPrincipalMinors (fun i j ↦ contDiffAt_hessianMatrix_entry (m := 2) hw4 i j)
      (k + 1)).congr_of_eventuallyEq hψ_eq
  rw [← hlapψ, ← hgradψ, ← hψ0]
  let c₀ : ℝ := s₀ / ((Nat.choose n k : ℝ) * B ^ (k - 1)); let A₁ : ℝ := 1 / c₀ ^ k
  let A₂ : ℝ := (n : ℝ) * (2 ^ n : ℝ) * B ^ k * M / c₀ ^ (2 * k); let ε : ℝ := ψ 0 / c₀ ^ k
  have hch_pos : (0 : ℝ) < Nat.choose n k := by exact_mod_cast Nat.choose_pos hkn.le
  have hc₀_pos : 0 < c₀ := div_pos hs₀ (mul_pos hch_pos (pow_pos (by linarith) _))
  have hc₀k_pos : 0 < c₀ ^ k := pow_pos hc₀_pos k
  have hε_nn : 0 ≤ ε := div_nonneg hψ0_nn hc₀k_pos.le
  have hd_nn : ∀ i : Fin n, 0 ≤ d i := hM_psd.sortedEigenvalues_nonneg
  have htr_d : ∑ i : Fin n, d i = (hessianMatrix v x).trace := by
    rw [← Matrix.sumPrincipalMinors_one, hM_herm.sumPrincipalMinors_eq_sortedEigenvalues]
    simp [d, Finset.powersetCard_one]
  have hd_B : ∀ i : Fin n, d i ≤ B := fun i ↦
    (Finset.single_le_sum (fun r _ ↦ hd_nn r) (Finset.mem_univ i)).trans (htr_d ▸ htr_ub)
  have hd_good : ∀ j : Fin n, j.val < k → c₀ ≤ d j := fun j hj ↦
    hM_psd.eigenvalue_lower_bound hk1 hkn.le hs_lb hB1 htr_ub hj
  have hd_bad : ∀ i : Fin n, k ≤ i.val → d i ≤ ε := fun i hi ↦ by
    simpa [ε, hψ0, φ] using hM_psd.eigenvalue_upper_bound hkn hc₀_pos hd_good hi
  let PG : ℝ := ∏ j ∈ goodSet n k, d j
  have hPG_lb : c₀ ^ k ≤ PG := by
    calc c₀ ^ k = ∏ _j ∈ goodSet n k, c₀ := by rw [Finset.prod_const, card_good hkn.le]
      _ ≤ ∏ j ∈ goodSet n k, d j := Finset.prod_le_prod₀ (fun _ _ ↦ hc₀_pos.le) fun j hj ↦
          hd_good j (Finset.mem_filter.mp hj).2
  have hPG_pos : 0 < PG := lt_of_lt_of_le hc₀k_pos hPG_lb
  let w₁ : Fin n → ℝ := fun a ↦ partialDeriv a w 0
  let w₃ : Fin n → Fin n → Fin n → ℝ :=
    fun m a b ↦ partialDeriv m (partialDeriv a (partialDeriv b w)) 0
  have hw1_le : ∀ a, |w₁ a| ≤ M := fun a ↦
    (partialDeriv_comp_add_isometry_le x l (hvx2.differentiableAt (by simp)) a).trans hM1_ub
  have hw3_le : ∀ m a b, |w₃ m a b| ≤ M := fun m a b ↦
    (partialDeriv3_comp_add_isometry_le x l (hvx4.of_le (by norm_num)) m a b).trans hM3_ub
  have hw3_symm : ∀ m a b, w₃ m a b = w₃ m b a := fun m a b ↦
    partialDeriv3_comm_last (hw4.of_le (by norm_num)) m a b
  have hΔv_cd2 : ContDiffAt ℝ 2 (Δ v) x :=
    ((hF.contDiffAt (hD.mem_nhds (hmap x hx))).comp x (hvx2.prodMk
      ((InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
        x ((hvx4.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).fderiv_right
          (by norm_num))))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ hpde y hy)
  have hΔw_le : ∀ a, |partialDeriv a (partialDeriv a (Δ w)) 0| ≤ M := fun a ↦ by
    rw [show Δ w = fun y ↦ Δ v (x + l y) from funext fun y ↦ laplacian_comp_add_isometry v x l y]
    exact (partialDeriv2_comp_add_isometry_le x l hΔv_cd2 a a).trans hM4_ub
  have hw0 : w 0 = v x := by simp [w]
  have hgradw0 : l (gradient w 0) = gradient v x := by
    have h1 := gradient_comp_add_isometry (φ := v) x l 0; simp only [map_zero, add_zero] at h1
    change l (gradient (fun z ↦ v (x + l z)) 0) = _; rw [h1, l.apply_symm_apply]
  have hpt : L (w 0, gradient w 0) = (v x, gradient v x) := by simp [L, hw0, hgradw0]
  have hF_at : ContDiffAt ℝ 2 F (L (w 0, gradient w 0)) :=
    hpt ▸ hF.contDiffAt (hD.mem_nhds (hmap x hx))
  have hFtilde_cd : ContDiffAt ℝ 2 Ftilde (w 0, gradient w 0) :=
    hF_at.comp (w 0, gradient w 0) L.contDiff.contDiffAt
  have hnormL : ∀ z : ℝ × Euc n, ‖L z‖ = ‖z‖ := fun z ↦ by simp [L, Prod.norm_def, l.norm_map]
  have hFtilde_d1 : ∀ z : ℝ × Euc n,
      |fderiv ℝ Ftilde (w 0, gradient w 0) z| ≤ MF * ‖z‖ := fun z ↦ by
    rw [((hF_at.differentiableAt (by simp)).hasFDerivAt.comp (w 0, gradient w 0)
      L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hpt]
    exact ((fderiv ℝ F (v x, gradient v x)).le_opNorm (L z)).trans
      (by rw [hnormL]; exact mul_le_mul_of_nonneg_right hMF1_ub (norm_nonneg z))
  have hFtilde_d2 : ∀ z₁ z₂ : ℝ × Euc n,
      |fderiv ℝ (fderiv ℝ Ftilde) (w 0, gradient w 0) z₁ z₂| ≤ MF * ‖z₁‖ * ‖z₂‖ := fun z₁ z₂ ↦ by
    set compL := (ContinuousLinearMap.compL ℝ (ℝ × Euc n) (ℝ × Euc n) ℝ).flip L
    have hev : fderiv ℝ Ftilde =ᶠ[𝓝 (w 0, gradient w 0)] fun p ↦ compL (fderiv ℝ F (L p)) :=
      (L.continuous.continuousAt.eventually ((hF_at.of_le one_le_two).eventually (by simp))).mono
        fun p hp ↦ ((hp.differentiableAt (by simp)).hasFDerivAt.comp p L.hasFDerivAt).fderiv
    rw [hev.fderiv_eq]
    have hcomp := (compL.hasFDerivAt.comp (L (w 0, gradient w 0))
      ((hF_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).comp
      (w 0, gradient w 0) L.hasFDerivAt
    change |(fderiv ℝ ((compL ∘ fderiv ℝ F) ∘ L) (w 0, gradient w 0)) z₁ z₂| ≤ _
    rw [hcomp.fderiv]
    change |fderiv ℝ (fderiv ℝ F) (L (w 0, gradient w 0)) (L z₁) (L z₂)| ≤ _
    rw [hpt]
    exact ((fderiv ℝ (fderiv ℝ F) (v x, gradient v x)).le_opNorm₂ (L z₁) (L z₂)).trans (by
      rw [hnormL, hnormL]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMF2_ub (norm_nonneg z₁)) (norm_nonneg z₂))
  have hnorm_10 : ‖((1 : ℝ), (0 : Euc n))‖ = 1 := by simp [Prod.norm_def]
  have hnorm_0e : ∀ r : Fin n, ‖((0 : ℝ), eVec r)‖ = 1 := fun r ↦ by simp [Prod.norm_def]
  have hpde_w : ∀ᶠ y in 𝓝 (0 : Euc n), Δ w y = Ftilde (w y, gradient w y) :=
    hΩ_nhds.mono fun y hy ↦ by
      have hg : l (gradient w y) = gradient v (x + l y) := by
        change l (gradient (fun z ↦ v (x + l z)) y) = _
        rw [gradient_comp_add_isometry (φ := v) x l y, l.apply_symm_apply]
      change Δ w y = F (w y, l (gradient w y))
      rw [laplacian_comp_add_isometry v x l y, hpde (x + l y) hy, ← hg]
  have hslice_eq : ∀ m : Fin n, (fun t : ℝ ↦ ψ (t • eVec m)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (hessianMatrix w (t • eVec m)).sumPrincipalMinors (k + 1) := fun m ↦
    hψ_eq.comp_tendsto (tendsto_smul_eVec m)
  have hS_bound : ∀ m : Fin n,
      |∑ a ∈ badSet n k, w₃ m a a| ≤ A₁ * ‖gradient ψ 0‖ + A₂ * ψ 0 := fun m ↦ by
    have hM_cd1 : ∀ i j : Fin n,
        ContDiffAt ℝ 1 (fun t : ℝ ↦ hessianMatrix w (t • eVec m) i j) 0 := fun i j ↦
      (show ContDiffAt ℝ 1 (fun y ↦ hessianMatrix w y i j) ((0 : ℝ) • eVec m) by
        rw [zero_smul]
        exact contDiffAt_hessianMatrix_entry (m := 1) (hw4.of_le (by norm_num)) i j).comp
        (0 : ℝ) (contDiffAt_id.smul contDiffAt_const)
    have hψ_d1 : partialDeriv m ψ 0 = ∑ a : Fin n, Matrix.esymmCompl d {a} k * w₃ m a a := by
      rw [partialDeriv_eq_deriv_smul (hψ_cd.differentiableAt (by simp)) m, (hslice_eq m).deriv_eq,
        Matrix.deriv_sumPrincipalMinors_of_diagonal hM_cd1 (by simpa [zero_smul] using hdiag) k]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [deriv_hessianMatrix_smul (hw4.of_le (by norm_num))]
    have hgrad_m : |partialDeriv m ψ 0| ≤ ‖gradient ψ 0‖ := by
      rw [partialDeriv_apply, ← inner_gradient_left]
      simpa [norm_eVec] using abs_real_inner_le_norm (gradient ψ 0) (eVec m)
    have hsplit : PG * ∑ a ∈ badSet n k, w₃ m a a = partialDeriv m ψ 0 -
        (∑ a ∈ goodSet n k, Matrix.esymmCompl d {a} k * w₃ m a a) -
        (∑ a ∈ badSet n k, (Matrix.esymmCompl d {a} k - PG) * w₃ m a a) := by
      rw [hψ_d1, ← good_bad_union n k, Finset.sum_union (good_bad_disj n k)]
      simp only [Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]; ring
    have hrem := sum_esymmCompl_single_rem_le hkn.le hd_nn hB1 hd_B hε_nn hd_bad
      (fun a ↦ hw3_le m a a)
    have hPG_S : PG * |∑ a ∈ badSet n k, w₃ m a a| ≤
        ‖gradient ψ 0‖ + (n : ℝ) * ((2 ^ n : ℝ) * B ^ k * ε * M) := by
      rw [← abs_of_pos hPG_pos, ← abs_mul, hsplit]
      exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (by linarith))
    rw [show A₁ * ‖gradient ψ 0‖ + A₂ * ψ 0 =
        (‖gradient ψ 0‖ + (n : ℝ) * ((2 ^ n : ℝ) * B ^ k * ε * M)) / c₀ ^ k from by
      simp only [A₁, A₂, ε, pow_mul, sq]; field_simp [hc₀k_pos.ne']; ring,
      le_div_iff₀' hc₀k_pos]
    exact (mul_le_mul_of_nonneg_right hPG_lb (abs_nonneg _)).trans hPG_S
  have hΔψ_eq : Δ ψ 0 =
      (∑ a : Fin n, Matrix.esymmCompl d {a} k * partialDeriv a (partialDeriv a (Δ w)) 0) +
      ∑ m : Fin n, ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        Matrix.esymmCompl d {a, b} (k - 1) * (w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2) := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hψ_cd]
    have hm_eq : ∀ m : Fin n, partialDeriv m (partialDeriv m ψ) 0 =
        (∑ a : Fin n, Matrix.esymmCompl d {a} k *
          deriv (deriv fun t : ℝ ↦ hessianMatrix w (t • eVec m) a a) 0) +
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
          Matrix.esymmCompl d {a, b} (k - 1) * (w₃ m a a * w₃ m b b - (w₃ m a b) ^ 2) := fun m ↦ by
      rw [partialDeriv_partialDeriv_eq_deriv_deriv_smul hψ_cd m]
      have hM_cd2 : ∀ i j : Fin n,
          ContDiffAt ℝ 2 (fun t : ℝ ↦ hessianMatrix w (t • eVec m) i j) 0 := fun i j ↦
        (show ContDiffAt ℝ 2 (fun y ↦ hessianMatrix w y i j) ((0 : ℝ) • eVec m) by
          rw [zero_smul]; exact contDiffAt_hessianMatrix_entry (m := 2) hw4 i j).comp
          (0 : ℝ) (contDiffAt_id.smul contDiffAt_const)
      rw [(hslice_eq m).deriv.deriv_eq, Matrix.deriv_deriv_sumPrincipalMinors_of_diagonal hM_cd2
        (by simpa [zero_smul] using hdiag) k]
      simp only [show k ≠ 0 by omega, ↓reduceIte]; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [deriv_hessianMatrix_smul (hw4.of_le (by norm_num)) m]
      change Matrix.esymmCompl d {a, b} (k - 1) * (w₃ m a a * w₃ m b b - w₃ m a b * w₃ m b a) = _
      rw [hw3_symm m b a, sq]
    simp_rw [hm_eq, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.mul_sum, sum_deriv_deriv_hessianMatrix_diag hw4]
  let Ftt : ℝ := deriv (deriv fun s ↦ Ftilde (s, gradient w 0)) (w 0)
  let Ft : ℝ := deriv (fun s ↦ Ftilde (s, gradient w 0)) (w 0); let F₀ : ℝ := F (v x, gradient v x)
  let Fp : Fin n → ℝ := fun r ↦ fderiv ℝ Ftilde (w 0, gradient w 0) (0, eVec r)
  have hF₀_pos : 0 < F₀ := lt_of_lt_of_le hf₀ hf_lb
  have hFp_le : ∀ r, |Fp r| ≤ MF := fun r ↦ by simpa [Fp, hnorm_0e] using hFtilde_d1 (0, eVec r)
  have hFt_le : |Ft| ≤ MF := by
    rw [show Ft = fderiv ℝ Ftilde (w 0, gradient w 0) (1, 0) from
      ((hFtilde_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (w 0)
        (HasDerivAt.prodMk (hasDerivAt_id (w 0)) (hasDerivAt_const (w 0) (gradient w 0)))).deriv]
    simpa [hnorm_10] using hFtilde_d1 (1, 0)
  have hTermI := termI_bound_core hkn (w₁ := w₁) (w₃ := w₃)
    (Δwaa := fun a ↦ partialDeriv a (partialDeriv a (Δ w)) 0) (Fp := Fp) (Ftt := Ftt)
    hB1 hM1 hMF1 hc₀_pos hψ0_nn (norm_nonneg _) (by positivity) (by positivity) rfl
    hd_nn hd_B hd_bad hΔw_le hFp_le hS_bound fun a ha ↦ by
      rw [pde_deriv2_eq hw4 hdiag hFtilde_cd hpde_w a]
      have hmul_le : ∀ {p q P Q : ℝ}, |p| ≤ P → |q| ≤ Q → 0 ≤ P → p * q ≤ P * Q :=
        fun hp hq hP ↦ (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) hP)
      have ht1 := hmul_le (hw1_le a)
        (by simpa [hnorm_10, hnorm_0e] using hFtilde_d2 (1, 0) (0, eVec a)) (by linarith)
      have ht2 := hmul_le (hw1_le a)
        (by simpa [hnorm_10, hnorm_0e] using hFtilde_d2 (0, eVec a) (1, 0)) (by linarith)
      have ht3 := hmul_le (show |d a| ≤ B by rw [abs_of_nonneg (hd_nn a)]; exact hd_B a)
        (by simpa [hnorm_0e] using hFtilde_d2 (0, eVec a) (0, eVec a)) (by linarith)
      have ht4 : fderiv ℝ Ftilde (w 0, gradient w 0) (1, 0) ≤ MF :=
        (le_abs_self _).trans (by simpa [hnorm_10] using hFtilde_d1 (1, 0))
      have hmid : d a * (w₁ a * fderiv ℝ (fderiv ℝ Ftilde) (w 0, gradient w 0) (1, 0) (0, eVec a) +
          w₁ a * fderiv ℝ (fderiv ℝ Ftilde) (w 0, gradient w 0) (0, eVec a) (1, 0) +
          d a * fderiv ℝ (fderiv ℝ Ftilde) (w 0, gradient w 0) (0, eVec a) (0, eVec a) +
          fderiv ℝ Ftilde (w 0, gradient w 0) (1, 0)) ≤ ε * MF * (2 * M + B + 1) :=
        ((mul_le_mul_of_nonneg_left (by linarith : _ ≤ MF * (2 * M + B + 1)) (hd_nn a)).trans
          (mul_le_mul_of_nonneg_right (hd_bad a ha) (by positivity))).trans_eq (by ring)
      linarith
  have hTermII := termII_bound_core hkn (w₁ := w₁) (Fp := Fp) (w₃ := w₃)
    (u := fun a j ↦ partialDeriv j (partialDeriv j (partialDeriv a w)) 0)
    hf₀ hf_lb hB1 hM1 hMF1 hc₀_pos hψ0_nn (norm_nonneg _) (by positivity) (by positivity) rfl
    hd_nn hd_B hd_good hd_bad (by rw [htr_d, trace_hessianMatrix, hpde x hx])
    hw1_le hw3_le hw3_symm hFt_le hFp_le hS_bound
    (fun a j ↦ (partialDeriv3_comm_last (hw4.of_le (by norm_num)) j a j).symm) fun a _ ↦ by
      have hlap_d : partialDeriv a (Δ w) 0 =
          ∑ m : Fin n, partialDeriv m (partialDeriv m (partialDeriv a w)) 0 := by
        rw [partialDeriv_laplacian_eq_laplacian_partialDeriv (hw4.of_le (by norm_num)) a,
          laplacian_eq_sum_partialDeriv_of_contDiffAt
            ((ContDiffAt.partialDeriv hw4 (m := 3) (by norm_num) a).of_le (by norm_num))]
      have hsplit_u : ∑ m : Fin n, partialDeriv m (partialDeriv m (partialDeriv a w)) 0 =
          (∑ j ∈ goodSet n k, partialDeriv j (partialDeriv j (partialDeriv a w)) 0) +
          ∑ b ∈ badSet n k, w₃ a b b := by
        rw [← good_bad_union n k, Finset.sum_union (good_bad_disj n k)]
        congr 1; exact Finset.sum_congr rfl fun b _ ↦
          partialDeriv3_cycle (hw4.of_le (by norm_num)) a b
      linarith [pde_deriv1_eq hw4 hdiag hFtilde_cd hpde_w a]
  have hKL_cancel : PG * Ftt * (∑ a ∈ badSet n k, (w₁ a) ^ 2) -
      (2 * PG / F₀) * Ft ^ 2 * (∑ a ∈ badSet n k, (w₁ a) ^ 2) ≤ 0 := by
    have hkl : F₀ * Ftt ≤ 2 * Ft ^ 2 := by
      simpa [F₀, Ftt, Ft, show (fun s : ℝ ↦ Ftilde (s, gradient w 0)) =
        fun s : ℝ ↦ F (s, gradient v x) from funext fun s ↦ by simp [Ftilde, L, hgradw0], hw0] using
        (korevaarLewisCondition_iff F (v x) (gradient v x)).mp (hKL x hx)
    rw [show PG * Ftt * (∑ a ∈ badSet n k, (w₁ a) ^ 2) -
        (2 * PG / F₀) * Ft ^ 2 * (∑ a ∈ badSet n k, (w₁ a) ^ 2) =
        (PG / F₀) * (F₀ * Ftt - 2 * Ft ^ 2) * (∑ a ∈ badSet n k, (w₁ a) ^ 2) from by
      field_simp [hF₀_pos.ne']]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hPG_pos.le hF₀_pos.le) (by linarith))
      (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
  linarith [hΔψ_eq, hTermI, hTermII, hKL_cancel,
    show (B ^ k * (n : ℝ) * MF * A₁) * ‖gradient ψ 0‖ +
        ((n : ℝ) * (2 ^ n : ℝ) * B ^ k * M / c₀ ^ k +
          B ^ k * (n : ℝ) * MF * (2 * M + B + 1) / c₀ ^ k + B ^ k * (n : ℝ) * MF * A₂) * ψ 0 +
      (8 * (n : ℝ) ^ 3 * (2 ^ n : ℝ) * B ^ (k - 1) * M ^ 2 * ε +
        ((n : ℝ) ^ 2 * (2 ^ n : ℝ) * B ^ (k - 1) * M +
          2 * B ^ k * (n : ℝ) ^ 2 * (1 / c₀) * M) * (A₁ * ‖gradient ψ 0‖ + A₂ * ψ 0) +
        4 * (n : ℝ) * B ^ k / f₀ * MF * M * (ε * MF + (A₁ * ‖gradient ψ 0‖ + A₂ * ψ 0))) =
      klC₁ n k s₀ f₀ B M MF * ‖gradient ψ 0‖ + klC₂ n k s₀ f₀ B M MF * ψ 0 by
    simp only [klC₁, klC₂, c₀, A₁, A₂, ε]; ring]

/-! ### 7. Compact-ball uniform bounds and the Korevaar–Lewis constant-rank theorem -/

private theorem exists_compact_pos_min {n : ℕ} {K : Set (Euc n)} (hK : IsCompact K)
    (hK_ne : K.Nonempty) {g : Euc n → ℝ} (hg_cont : ContinuousOn g K)
    (hg_pos : ∀ x ∈ K, 0 < g x) : ∃ c > 0, ∀ x ∈ K, c ≤ g x :=
  let ⟨x, hx, hmin⟩ := hK.exists_isMinOn hK_ne hg_cont
  ⟨g x, hg_pos x hx, fun _ hy ↦ hmin hy⟩

private theorem exists_compact_upper_bound {n : ℕ} {K : Set (Euc n)} (hK : IsCompact K)
    {g : Euc n → ℝ} (hg_cont : ContinuousOn g K) : ∃ B : ℝ, ∀ x ∈ K, g x ≤ B :=
  let ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg_cont
  ⟨C, fun x hx ↦ (le_abs_self (g x)).trans (by simpa [Real.norm_eq_abs] using hC x hx)⟩

private theorem rank_pos_of_trace_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (htr : 0 < M.trace) : 1 ≤ M.rank := by
  by_contra h; have h0 : M.rank = 0 := by omega
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
  have hM0 : M = 0 := by
    ext i j
    have hv : M.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [h0, Submodule.mem_bot] at hv
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun hv i
  rw [hM0, Matrix.trace_zero] at htr; exact lt_irrefl 0 htr

/-- **Korevaar–Lewis (1987) Constant-Rank Theorem.** Let `Ω ⊆ ℝⁿ` be open and preconnected, and let
`v ∈ C⁴(Ω)` be convex (`D²v ≥ 0` on `Ω`) solving `Δ v = F(v, ∇v)` on `Ω`, where `F ∈ C²(D)` on an
open set `D ⊆ ℝ × ℝⁿ` containing `{(v(x), ∇v(x)) | x ∈ Ω}` satisfies `F(v(x), ∇v(x)) > 0` and the
Korevaar–Lewis condition `F · F_{tt} ≤ 2 (F_t)²` along `(v(x), ∇v(x))` for every `x ∈ Ω`. Then the
Hessian rank `TauCeti.PDE.hessianRank v` is constant on `Ω`. -/
theorem korevaarLewis_constant_rank {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ 4 v Ω)
    (hconv : ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ v) x z z)
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hmap : ∀ x ∈ Ω, (v x, gradient v x) ∈ D)
    {F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F D)
    (hpde : ∀ x ∈ Ω, Δ v x = F (v x, gradient v x))
    (hpos : ∀ x ∈ Ω, 0 < F (v x, gradient v x))
    (hKL : ∀ x ∈ Ω, KorevaarLewisCondition F (v x) (gradient v x)) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, TauCeti.PDE.hessianRank v x = TauCeti.PDE.hessianRank v y := by
  by_cases hΩ_empty : Ω = ∅; · exact fun x hx ↦ (hΩ_empty ▸ hx).elim
  have hΩ_ne : Ω.Nonempty := Set.nonempty_iff_ne_empty.mpr hΩ_empty
  by_cases hn0 : n = 0
  · subst hn0; intro x _ y _; have := hessianRank_le v x; have := hessianRank_le v y; omega
  let ranks : Set ℕ := {r : ℕ | ∃ x ∈ Ω, hessianRank v x = r}
  have hranks_ne : ranks.Nonempty := by obtain ⟨x, hx⟩ := hΩ_ne; exact ⟨hessianRank v x, x, hx, rfl⟩
  let k : ℕ := sInf ranks; obtain ⟨x_min, hx_min, hxmin_rank⟩ := Nat.sInf_mem hranks_ne
  change hessianRank v x_min = k at hxmin_rank
  have hk_le : ∀ x ∈ Ω, k ≤ hessianRank v x := fun x hx ↦ Nat.sInf_le ⟨x, hx, rfl⟩
  have hk1 : 1 ≤ k := by
    rw [← hxmin_rank, hessianRank_def]
    exact rank_pos_of_trace_pos
      (by rw [trace_hessianMatrix, hpde x_min hx_min]; exact hpos _ hx_min)
  have hkn_le : k ≤ n := hxmin_rank ▸ hessianRank_le v x_min
  by_cases hkn_eq : k = n
  · intro x hx y hy; have := hk_le x hx; have := hessianRank_le v x
    have := hk_le y hy; have := hessianRank_le v y; omega
  have hkn : k < n := lt_of_le_of_ne hkn_le hkn_eq
  let φ : Euc n → ℝ := fun x ↦ (hessianMatrix v x).sumPrincipalMinors (k + 1)
  have hφ_cd : ContDiffOn ℝ 2 φ Ω := fun x hx ↦
    (ContDiffAt.sumPrincipalMinors
      (fun i j ↦ contDiffAt_hessianMatrix_entry (m := 2) (hv.contDiffAt (hΩ.mem_nhds hx)) i j)
      (k + 1)).contDiffWithinAt
  have hφ_nn : ∀ x ∈ Ω, 0 ≤ φ x := fun x hx ↦
    ((posSemidef_hessianMatrix_iff ((hv.contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_num))).mpr
      (hconv x hx)).sumPrincipalMinors_nonneg (k + 1)
  have hφ_zero_iff : ∀ x ∈ Ω, φ x = 0 ↔ hessianRank v x = k := fun x hx ↦ by
    have hpsd := (posSemidef_hessianMatrix_iff
      ((hv.contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_num))).mpr (hconv x hx)
    rw [show φ x = (hessianMatrix v x).sumPrincipalMinors (k + 1) from rfl,
      hpsd.sumPrincipalMinors_succ_eq_zero_iff_rank_le k, ← hessianRank_def]
    exact ⟨fun hle ↦ le_antisymm hle (hk_le x hx), fun heq ↦ heq.le⟩
  let Z : Set (Euc n) := {x ∈ Ω | φ x = 0}
  have hZ_open : IsOpen Z := by
    rw [Metric.isOpen_iff]; intro x₀ hx₀
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀.1
    let r : ℝ := r₀ / 2; have hr_pos : 0 < r := half_pos hr₀_pos
    let K := Metric.closedBall x₀ r; have hK_c : IsCompact K := isCompact_closedBall x₀ r
    have hK_sub : K ⊆ Ω := fun y hy ↦ hr₀_sub (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; dsimp only [r] at hy; linarith)
    have hK_ne : K.Nonempty := ⟨x₀, Metric.mem_closedBall_self hr_pos.le⟩
    have hgrad_cd : ContDiffOn ℝ 3 (gradient v) Ω := fun x hx ↦
      ((InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
        x ((hv.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by norm_num))).contDiffWithinAt
    have hmap_c : ContinuousOn (fun x ↦ (v x, gradient v x)) Ω :=
      hv.continuousOn.prodMk hgrad_cd.continuousOn
    obtain ⟨s₀, hs₀, hs_lb⟩ := exists_compact_pos_min hK_c hK_ne
      (g := fun x ↦ (hessianMatrix v x).sumPrincipalMinors k)
      (fun x hx ↦ (ContDiffAt.sumPrincipalMinors (fun i j ↦ contDiffAt_hessianMatrix_entry (m := 2)
        (hv.contDiffAt (hΩ.mem_nhds (hK_sub hx))) i j) k).continuousAt.continuousWithinAt)
      fun x hx ↦ ((posSemidef_hessianMatrix_iff
        ((hv.contDiffAt (hΩ.mem_nhds (hK_sub hx))).of_le (by norm_num))).mpr
        (hconv x (hK_sub hx))).sumPrincipalMinors_pos_of_rank_ge
          (by rw [← hessianRank_def]; exact hk_le x (hK_sub hx))
    have hF_c : ContinuousOn (fun x ↦ F (v x, gradient v x)) K :=
      (hF.continuousOn.comp hmap_c hmap).mono hK_sub
    obtain ⟨f₀, hf₀, hf_lb⟩ := exists_compact_pos_min hK_c hK_ne hF_c fun x hx ↦ hpos x (hK_sub hx)
    obtain ⟨B₀, hB₀⟩ := exists_compact_upper_bound hK_c (g := fun x ↦ (hessianMatrix v x).trace)
      (hF_c.congr fun x hx ↦ by rw [trace_hessianMatrix, hpde x (hK_sub hx)])
    let B : ℝ := max 1 B₀; have hB1 : 1 ≤ B := le_max_left 1 B₀
    have hΔv_cd : ContDiffOn ℝ 2 (Δ v) Ω :=
      (hF.comp ((hv.of_le (by norm_num)).prodMk (hgrad_cd.of_le (by norm_num))) hmap).congr
        fun x hx ↦ hpde x hx
    obtain ⟨M₁, hM₁⟩ := exists_compact_upper_bound hK_c (g := fun x ↦ ‖fderiv ℝ v x‖)
      fun x hx ↦ ((hv.contDiffAt (hΩ.mem_nhds (hK_sub hx))).fderiv_right (m := 3)
        (by norm_num)).continuousAt.norm.continuousWithinAt
    obtain ⟨M₃, hM₃⟩ := exists_compact_upper_bound hK_c
      (g := fun x ↦ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖) fun x hx ↦
        ((((hv.contDiffAt (hΩ.mem_nhds (hK_sub hx))).fderiv_right (m := 3)
          (by norm_num)).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).continuousAt.norm.continuousWithinAt
    obtain ⟨M₄, hM₄⟩ := exists_compact_upper_bound hK_c
      (g := fun x ↦ ‖fderiv ℝ (fderiv ℝ (Δ v)) x‖) fun x hx ↦
        (((hΔv_cd.contDiffAt (hΩ.mem_nhds (hK_sub hx))).fderiv_right (m := 1)
          (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.norm.continuousWithinAt
    let M : ℝ := max 1 (max M₁ (max M₃ M₄)); have hM1 : 1 ≤ M := le_max_left _ _
    obtain ⟨MF₁, hMF₁⟩ := exists_compact_upper_bound hK_c
      (g := fun x ↦ ‖fderiv ℝ F (v x, gradient v x)‖)
      ((ContinuousOn.comp (g := fun p ↦ ‖fderiv ℝ F p‖)
        (fun p hp ↦ ((hF.contDiffAt (hD.mem_nhds hp)).fderiv_right (m := 1)
          (by norm_num)).continuousAt.norm.continuousWithinAt) hmap_c hmap).mono hK_sub)
    obtain ⟨MF₂, hMF₂⟩ := exists_compact_upper_bound hK_c
      (g := fun x ↦ ‖fderiv ℝ (fderiv ℝ F) (v x, gradient v x)‖)
      ((ContinuousOn.comp (g := fun p ↦ ‖fderiv ℝ (fderiv ℝ F) p‖)
        (fun p hp ↦ (((hF.contDiffAt (hD.mem_nhds hp)).fderiv_right (m := 1)
          (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.norm.continuousWithinAt)
        hmap_c hmap).mono hK_sub)
    let MF : ℝ := max 1 (max MF₁ MF₂); have hMF1 : 1 ≤ MF := le_max_left _ _
    have hball_K : Metric.ball x₀ r ⊆ K := Metric.ball_subset_closedBall
    have hball_Ω : Metric.ball x₀ r ⊆ Ω := hball_K.trans hK_sub
    have hch_pos : (0 : ℝ) < Nat.choose n k := by exact_mod_cast Nat.choose_pos hkn.le
    exact ⟨r, hr_pos, fun y hy ↦ ⟨hball_Ω hy,
      eqOn_zero_of_laplacian_le_norm_gradient_add_mul Metric.isOpen_ball
        (convex_ball x₀ r).isPreconnected (Metric.mem_ball_self hr_pos)
        (hφ_cd.mono hball_Ω) (fun x hx ↦ hφ_nn x (hball_Ω hx)) hx₀.2
        (by simp only [klC₁]; positivity) (by simp only [klC₂]; positivity) (fun x hx ↦
          pointwise_laplacian_ineq hk1 hkn hΩ hv hconv hD hmap hF hpde hKL
            hs₀ hf₀ hB1 hM1 hMF1 (hball_Ω hx) (hs_lb x (hball_K hx)) (hf_lb x (hball_K hx))
            ((hB₀ x (hball_K hx)).trans (le_max_right _ _))
            ((hM₁ x (hball_K hx)).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
            ((hM₃ x (hball_K hx)).trans (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))))
            ((hM₄ x (hball_K hx)).trans (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))))
            ((hMF₁ x (hball_K hx)).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
            ((hMF₂ x (hball_K hx)).trans (le_trans (le_max_right _ _) (le_max_right _ _)))) hy⟩⟩
  have hCompl_open : IsOpen (Ω \ Z) := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [hΩ.mem_nhds hx.1, (hφ_cd.contDiffAt (hΩ.mem_nhds hx.1)).continuousAt.eventually
      (isOpen_ne.mem_nhds fun h0 ↦ hx.2 ⟨hx.1, h0⟩)] with y hyΩ hyne
    exact ⟨hyΩ, fun hZ ↦ hyne hZ.2⟩
  have hΩ_sub_Z : Ω ⊆ Z :=
    hΩ_conn.subset_left_of_subset_union hZ_open hCompl_open
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1)
      (fun x hx ↦ by classical exact if h : x ∈ Z then Or.inl h else Or.inr ⟨hx, h⟩)
      ⟨x_min, hx_min, hx_min, (hφ_zero_iff x_min hx_min).mpr hxmin_rank⟩
  intro x hx y hy
  rw [(hφ_zero_iff x hx).mp (hΩ_sub_Z hx).2, (hφ_zero_iff y hy).mp (hΩ_sub_Z hy).2]

/-- If a convex `C⁴` solution of `Δ v = F(v, ∇v)` satisfying the Korevaar–Lewis hypotheses has
strictly positive definite Hessian at some point `x₀ ∈ Ω`, then `v` is locally strongly convex
throughout the open preconnected domain `Ω`. -/
theorem korevaarLewis_posDef_of_exists {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ 4 v Ω)
    (hconv : ∀ x ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ v) x z z)
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hmap : ∀ x ∈ Ω, (v x, gradient v x) ∈ D)
    {F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F D)
    (hpde : ∀ x ∈ Ω, Δ v x = F (v x, gradient v x))
    (hpos : ∀ x ∈ Ω, 0 < F (v x, gradient v x))
    (hKL : ∀ x ∈ Ω, KorevaarLewisCondition F (v x) (gradient v x))
    (hex : ∃ x₀ ∈ Ω, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ v) x₀ z z) :
    TauCeti.PDE.IsLocallyStronglyConvexOn v Ω := by
  rw [isLocallyStronglyConvexOn_def]; refine ⟨hv.of_le (by norm_num), fun x hx ↦ ?_⟩
  obtain ⟨x₀, hx₀, hpd₀⟩ := hex
  exact (hessianRank_eq_n_iff_posDef ((hv.contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_num))
    (hconv x hx)).mp
    ((korevaarLewis_constant_rank hΩ hΩ_conn hv hconv hD hmap hF hpde hpos hKL x hx x₀ hx₀).trans
      ((hessianRank_eq_n_iff_posDef ((hv.contDiffAt (hΩ.mem_nhds hx₀)).of_le (by norm_num))
        (hconv x₀ hx₀)).mpr hpd₀))

end EllipticPDE
end
