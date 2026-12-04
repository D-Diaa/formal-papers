module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpSemigroupEnergy

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic-Cube Fatou Lower Semicontinuity for Jump Dirichlet Forms

Dyadic-cube tent mollification and Fatou lower semicontinuity for pure-jump Hunt heat kernels:

* For any continuous nonnegative weight $F : \mathbb{R}^d \times \mathbb{R}^d \to [0, \infty)$ on
  $D \times D$, the jump integral $\int_{D \times D} F(x, y) J(x, y)\,dx\,dy$ is bounded above by
  the $\liminf_{t \downarrow 0}$ of
  $t^{-1} \int_{D \times D} F(x, y) p_D(D, t, x, y)\,dx\,dy$.
* In particular, any continuous $L^2(D)$ function with uniformly bounded approximating Dirichlet
  forms $\mathcal{E}^D_h(f, f) \le M_E$ belongs to the nonlocal Dirichlet domain $\mathcal{F}(D)$
  with $\frac{1}{2} \mathcal{E}_D(f, f) \le M_E$.

## Main declarations

* `ProbabilityTheory.lintegral_mul_jumpKernel_le_of_frequently_heatKernel_le`: general dyadic-cube
  Fatou lower bound for continuous nonnegative weights $F$ on $D \times D$.
* `ProbabilityTheory.eventually_ge_integral_mul_jumpKernel_sub`: eventual lower bound
  $\int_{D \times D} F J - \varepsilon \le t^{-1} \int_{D \times D} F p_D(t)$.
* `ProbabilityTheory.mem_dirichletDomain_and_form_le_of_approxDirichletForm_le`: dyadic-cube
  Fatou lower bound for continuous $L^2(D)$ functions.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 3. Dyadic-Cube Fatou Lower Semicontinuity of the Jump Dirichlet Form -/

section DyadicCubeFatou

private lemma measurable_pD_slice {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D p volume) (t : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p t q.1 q.2) :=
  hp.measurable.comp ((measurable_const (a := t)).prodMk measurable_id)

/-- Dyadic grid mesh width $h_n = 2^{-n}$. -/
private noncomputable def dyadicStep (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

/-- Open dyadic $\ell^\infty$-cube $Q_{n, k} = \prod_i (k_i 2^{-n}, (k_i + 1) 2^{-n})$. -/
private def dyadicCube {d : ℕ} (n : ℕ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (k i : ℝ) * dyadicStep n < x i ∧ x i < ((k i : ℝ) + 1) * dyadicStep n}

/-- Explicit $\delta^{-1}$-Lipschitz compactly supported tent supported strictly inside
$Q_{n, k}$. -/
private noncomputable def dyadicCubeTent {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin d → ℤ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let h := dyadicStep n
  let margin := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i : Fin d ↦
    min (x i - ((k i : ℝ) * h + δ)) (((k i : ℝ) + 1) * h - δ - x i)
  min 1 (max 0 (δ⁻¹ * margin))

private lemma dyadicStep_pos (n : ℕ) : 0 < dyadicStep n := by
  dsimp only [dyadicStep]; positivity

private lemma isOpen_dyadicCube {d : ℕ} (n : ℕ) (k : Fin d → ℤ) :
    IsOpen (dyadicCube (d := d) n k) := by
  have hEq : dyadicCube (d := d) n k =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Ioo ((k i : ℝ) * dyadicStep n) (((k i : ℝ) + 1) * dyadicStep n) := by
    ext x; simp [dyadicCube, Set.mem_Ioo]
  rw [hEq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

private lemma disjoint_dyadicCube {d : ℕ} (n : ℕ) {k k' : Fin d → ℤ} (hne : k ≠ k') :
    Disjoint (dyadicCube (d := d) n k) (dyadicCube (d := d) n k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
    by_contra h; push Not at h; exact hne (funext h)
  have hstep := dyadicStep_pos n
  have h1 := hx i
  have h2 := hx' i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (k i : ℝ) + 1 ≤ (k' i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have hle : (k' i : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

private lemma abs_inf'_sub_inf'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {C : ℝ} (h : ∀ i ∈ s, |f i - g i| ≤ C) :
    |s.inf' hs f - s.inf' hs g| ≤ C := by
  rw [abs_sub_le_iff]
  constructor
  · have hle : s.inf' hs f - C ≤ s.inf' hs g :=
      Finset.le_inf' hs g fun i hi ↦ by
        have hfg := (abs_sub_le_iff.mp (h i hi)).1
        linarith [Finset.inf'_le f hi]
    linarith
  · have hle : s.inf' hs g - C ≤ s.inf' hs f :=
      Finset.le_inf' hs f fun i hi ↦ by
        have hgf := (abs_sub_le_iff.mp (h i hi)).2
        linarith [Finset.inf'_le g hi]
    linarith

private lemma dyadicCubeTent_nonneg {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin d → ℤ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ dyadicCubeTent hd n k δ x :=
  le_min zero_le_one (le_max_left _ _)

private lemma dyadicCubeTent_le_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin d → ℤ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : dyadicCubeTent hd n k δ x ≤ 1 :=
  min_le_left _ _

private lemma dyadicCubeTent_eq_zero_of_notMem {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin d → ℤ)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ dyadicCube n k) :
    dyadicCubeTent hd n k δ x = 0 := by
  simp only [dyadicCube, Set.mem_ofPred_eq, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  push Not at hi
  dsimp only [dyadicCubeTent]
  let m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun j : Fin d ↦
    min (x j - ((k j : ℝ) * dyadicStep n + δ))
      (((k j : ℝ) + 1) * dyadicStep n - δ - x j)
  have hle : m ≤ 0 := by
    refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
    by_cases h1 : (k i : ℝ) * dyadicStep n < x i
    · exact (min_le_right _ _).trans (by linarith [hi h1])
    · exact (min_le_left _ _).trans (by linarith)
  have hmul : δ⁻¹ * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.le) hle
  change min 1 (max 0 (δ⁻¹ * m)) = 0
  rw [max_eq_left hmul, min_eq_right zero_le_one]

private lemma tsupport_dyadicCubeTent_subset {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin d → ℤ)
    {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (dyadicCubeTent hd n k δ) ∧
      tsupport (dyadicCubeTent hd n k δ) ⊆ dyadicCube n k := by
  let C : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, (k i : ℝ) * dyadicStep n + δ ≤ x i ∧
      x i ≤ ((k i : ℝ) + 1) * dyadicStep n - δ}
  have hC_closed : IsClosed C := by
    have hEq : C = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Icc ((k i : ℝ) * dyadicStep n + δ) (((k i : ℝ) + 1) * dyadicStep n - δ) := by
      ext x; simp [C, Set.mem_Icc]
    rw [hEq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hC_bdd : Bornology.IsBounded C := by
    let M : ℝ := (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i : Fin d ↦
      (|(k i : ℝ)| + 1) * dyadicStep n + δ) + 1
    refine Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) |>.mpr
      ⟨Real.sqrt (d : ℝ) * M, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin d, ‖x i‖ ^ 2 ≤ M ^ 2 := fun i ↦ by
      have hi := hx i
      have hM_i : (|(k i : ℝ)| + 1) * dyadicStep n + δ ≤ M :=
        (Finset.le_sup' (fun j : Fin d ↦ (|(k j : ℝ)| + 1) * dyadicStep n + δ)
          (Finset.mem_univ i)).trans (by linarith)
      have habs : |x i| ≤ M := by
        have hstep := dyadicStep_pos n
        rw [abs_le]
        constructor
        · have := neg_abs_le (k i : ℝ); nlinarith
        · have := le_abs_self (k i : ℝ); nlinarith
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * M ^ 2 := by
      calc ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (d : ℝ) * M ^ 2 := by simp
    have hM_nn : 0 ≤ M := by
      have h0 := Finset.le_sup' (fun j : Fin d ↦ (|(k j : ℝ)| + 1) * dyadicStep n + δ)
        (Finset.mem_univ ⟨0, hd⟩)
      have hstep := dyadicStep_pos n
      have hpos : 0 ≤ (|(k ⟨0, hd⟩ : ℝ)| + 1) * dyadicStep n + δ := by positivity
      linarith
    calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (d : ℝ) * M := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM_nn]
  have hC_comp : IsCompact C := Metric.isCompact_of_isClosed_isBounded hC_closed hC_bdd
  have hsupp_sub : Function.support (dyadicCubeTent hd n k δ) ⊆ C := fun x hx i ↦ by
    by_contra hnot
    refine hx ?_
    dsimp only [dyadicCubeTent]
    let m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun j : Fin d ↦
      min (x j - ((k j : ℝ) * dyadicStep n + δ))
        (((k j : ℝ) + 1) * dyadicStep n - δ - x j)
    have hle : m ≤ 0 := by
      refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
      by_cases h1 : (k i : ℝ) * dyadicStep n + δ ≤ x i
      · push Not at hnot; exact (min_le_right _ _).trans (by linarith [hnot h1])
      · exact (min_le_left _ _).trans (by linarith)
    have hmul : δ⁻¹ * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.le) hle
    change min 1 (max 0 (δ⁻¹ * m)) = 0
    rw [max_eq_left hmul, min_eq_right zero_le_one]
  have htsupp_C : tsupport (dyadicCubeTent hd n k δ) ⊆ C :=
    closure_minimal hsupp_sub hC_closed
  have hC_Q : C ⊆ dyadicCube n k := fun x hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  exact ⟨HasCompactSupport.of_support_subset_isCompact hC_comp hsupp_sub, htsupp_C.trans hC_Q⟩

private lemma lipschitzWith_dyadicCubeTent {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin d → ℤ)
    {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ (dyadicCubeTent hd n k δ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  dsimp only [dyadicCubeTent, NNReal.coe_mk]
  rw [Real.dist_eq]
  let mx := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i : Fin d ↦
    min (x i - ((k i : ℝ) * dyadicStep n + δ))
      (((k i : ℝ) + 1) * dyadicStep n - δ - x i)
  let my := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i : Fin d ↦
    min (y i - ((k i : ℝ) * dyadicStep n + δ))
      (((k i : ℝ) + 1) * dyadicStep n - δ - y i)
  have h1 : |min (1 : ℝ) (max 0 (δ⁻¹ * mx)) - min (1 : ℝ) (max 0 (δ⁻¹ * my))| ≤
      |max (0 : ℝ) (δ⁻¹ * mx) - max (0 : ℝ) (δ⁻¹ * my)| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have h2 : |max (0 : ℝ) (δ⁻¹ * mx) - max (0 : ℝ) (δ⁻¹ * my)| ≤
      |δ⁻¹ * mx - δ⁻¹ * my| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
  have h3 : |mx - my| ≤ dist x y := by
    refine abs_inf'_sub_inf'_le _ fun i _ ↦ ?_
    have hcoord : |x i - y i| ≤ dist x y := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simpa only [sub_sub_sub_cancel_right] using hcoord
    · rw [show (((k i : ℝ) + 1) * dyadicStep n - δ - x i) -
        (((k i : ℝ) + 1) * dyadicStep n - δ - y i) = -(x i - y i) by ring, abs_neg]
      exact hcoord
  change |min (1 : ℝ) (max 0 (δ⁻¹ * mx)) - min (1 : ℝ) (max 0 (δ⁻¹ * my))| ≤ δ⁻¹ * dist x y
  refine (h1.trans h2).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
  exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)

private lemma tendsto_dyadicCubeTent {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m : ℕ ↦ dyadicCubeTent hd n k (dyadicStep n / ((m : ℝ) + 4)) x)
      atTop (nhds ((dyadicCube n k).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hx : x ∈ dyadicCube n k
  · rw [Set.indicator_of_mem hx]
    let η := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i : Fin d ↦
      min (x i - (k i : ℝ) * dyadicStep n) (((k i : ℝ) + 1) * dyadicStep n - x i)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun i _ ↦
      lt_min (sub_pos.mpr (hx i).1) (sub_pos.mpr (hx i).2)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * dyadicStep n / η)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
    let δ := dyadicStep n / ((m : ℝ) + 4)
    have hδ_pos : 0 < δ := div_pos (dyadicStep_pos n) (by positivity)
    have h2δ_le : 2 * δ ≤ η := by
      have hm_gt : 2 * dyadicStep n / η < (m : ℝ) + 4 := by
        have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      dsimp only [δ]
      rw [div_lt_iff₀ hη_pos] at hm_gt
      rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < (m : ℝ) + 4)]
      linarith
    dsimp only [dyadicCubeTent]
    let margin := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i : Fin d ↦
      min (x i - ((k i : ℝ) * dyadicStep n + δ))
        (((k i : ℝ) + 1) * dyadicStep n - δ - x i)
    have hge : δ ≤ margin := by
      refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hi : η ≤ min (x i - (k i : ℝ) * dyadicStep n)
          (((k i : ℝ) + 1) * dyadicStep n - x i) := Finset.inf'_le _ (Finset.mem_univ i)
      exact le_min (by linarith [le_trans hi (min_le_left _ _)])
        (by linarith [le_trans hi (min_le_right _ _)])
    have hmul : 1 ≤ δ⁻¹ * margin := by
      rw [← inv_mul_cancel₀ hδ_pos.ne']
      exact mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hδ_pos.le)
    change min 1 (max 0 (δ⁻¹ * margin)) = 1
    rw [max_eq_right (zero_le_one.trans hmul), min_eq_left hmul]
  · rw [Set.indicator_of_notMem hx]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ ↦
      dyadicCubeTent_eq_zero_of_notMem hd n k (div_pos (dyadicStep_pos n) (by positivity)) hx

private lemma volume_coord_eq_zero {d : ℕ} (i : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = c} = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (EuclideanSpace.proj i).toLinearMap
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ H := htop ▸ Submodule.mem_top
    have h0 : (EuclideanSpace.single i (1 : ℝ)) i = 0 := hmem
    simp at h0
  have hEq : {x : EuclideanSpace ℝ (Fin d) | x i = c} =
      (fun x ↦ (-EuclideanSpace.single i c) + x) ⁻¹' (H : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, H, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    have hval : (EuclideanSpace.proj i) (-EuclideanSpace.single i c + x) = -c + x i := by
      simp [EuclideanSpace.proj, EuclideanSpace.single]
    rw [hval]
    constructor <;> intro h <;> linarith
  rw [hEq, measure_preimage_add]
  exact Measure.addHaar_submodule volume H hH_ne

private lemma volume_dyadicGridBad_eq_zero (d : ℕ) :
    volume (⋃ (i : Fin d) (n : ℕ) (k : ℤ),
      {x : EuclideanSpace ℝ (Fin d) | x i = (k : ℝ) * dyadicStep n}) = 0 :=
  measure_iUnion_null fun i ↦ measure_iUnion_null fun n ↦ measure_iUnion_null fun k ↦
    volume_coord_eq_zero i ((k : ℝ) * dyadicStep n)

private lemma pair_limit_of_disjoint_dyadicTents {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (n : ℕ) {k k' : Fin d → ℤ} (hne : k ≠ k')
    (hkD : dyadicCube n k ⊆ D) (hk'D : dyadicCube n k' ⊆ D) {δ : ℝ} (hδ : 0 < δ) :
    let u := dyadicCubeTent hsys.killedFamily.one_le_dim n k δ
    let v := dyadicCubeTent hsys.killedFamily.one_le_dim n k' δ
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ q in D ×ˢ D, u q.1 * v q.2 * pD D t q.1 q.2 ∂(volume.prod volume))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ q in D ×ˢ D, u q.1 * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume))) := by
  intro u v
  have hd := hsys.killedFamily.one_le_dim
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hu_info := tsupport_dyadicCubeTent_subset hd n k hδ
  have hv_info := tsupport_dyadicCubeTent_subset hd n k' hδ
  have hu_lip := lipschitzWith_dyadicCubeTent hd n k hδ
  have hv_lip := lipschitzWith_dyadicCubeTent hd n k' hδ
  have hdisj := disjoint_dyadicCube n hne
  have huv_zero : ∀ x, u x * v x = 0 := fun x ↦ by
    dsimp only [u, v]
    by_cases hx : x ∈ dyadicCube n k
    · have hnot : x ∉ dyadicCube n k' := Set.disjoint_left.mp hdisj hx
      rw [dyadicCubeTent_eq_zero_of_notMem hd n k' hδ hnot, mul_zero]
    · rw [dyadicCubeTent_eq_zero_of_notMem hd n k hδ hx, zero_mul]
  have hlim := (hsys.tendsto_dirichletForm hD hu_info.1 hv_info.1 hu_lip hv_lip
    (hu_info.2.trans hkD) (hv_info.2.trans hk'D)).neg
  have hu_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible
    Set.univ hu_info.1 hu_lip
  have hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible
    Set.univ hv_info.1 hv_lip
  have hJ_int_sub := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
    hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff hu_dom hv_dom
  have hJ_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.1 * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    ((hu_lip.continuous.measurable.comp measurable_fst).mul
      (hv_lip.continuous.measurable.comp measurable_snd)).mul
      (measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
        hsys.admissible.hasEllipticHolderJumpCoeff)
  have hJ_int_univ : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.1 * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    rw [Set.univ_prod_univ, integrableOn_univ] at hJ_int_sub
    refine hJ_int_sub.mono hJ_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hJnn := stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff q.1 q.2
    have hunn := dyadicCubeTent_nonneg hd n k δ
    have hvnn := dyadicCubeTent_nonneg hd n k' δ
    have hmul : (u q.1 - u q.2) * (v q.1 - v q.2) = -(u q.1 * v q.2 + u q.2 * v q.1) := by
      have h1 := huv_zero q.1; have h2 := huv_zero q.2; linarith
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hunn q.1) (hvnn q.2)) hJnn),
      hmul, Real.norm_eq_abs, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (add_nonneg (mul_nonneg (hunn q.1) (hvnn q.2))
        (mul_nonneg (hunn q.2) (hvnn q.1))) hJnn), add_mul]
    linarith [mul_nonneg (mul_nonneg (hunn q.2) (hvnn q.1)) hJnn]
  have hJ_int_swap : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.2 * v q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    have hsw := ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hJ_int_univ
    refine hsw.congr (ae_of_all _ fun q ↦ ?_)
    change u q.2 * v q.1 * stableLikeJumpKernel β α ψ κ q.2 q.1 =
      u q.2 * v q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2
    rw [stableLikeJumpKernel_symm hsys.admissible.hasEllipticHolderJumpCoeff.symm]
  have hlim_rhs : -((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v) =
      ∫ q in D ×ˢ D, u q.1 * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff hu_dom hv_dom]
    have hswap : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u q.2 * v q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u q.1 * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
      rw [integral_prod _ hJ_int_swap, integral_prod_symm _ hJ_int_univ]
      exact integral_congr_ae (ae_of_all _ fun x ↦
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only
          rw [stableLikeJumpKernel_symm hsys.admissible.hasEllipticHolderJumpCoeff.symm]))
    have hEq_univ : ∫ q in Set.univ ×ˢ Set.univ,
        (u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) =
        -2 * ∫ q, u q.1 * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
      rw [Set.univ_prod_univ, setIntegral_univ]
      have hcongr : ∫ q, (u q.1 - u q.2) * (v q.1 - v q.2) *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
          ∫ q, -(u q.1 * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
            u q.2 * v q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) ∂(volume.prod volume) := by
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only
        have hmul : (u q.1 - u q.2) * (v q.1 - v q.2) = -(u q.1 * v q.2 + u q.2 * v q.1) := by
          linarith [huv_zero q.1, huv_zero q.2]
        rw [hmul]; ring
      rw [hcongr, integral_neg, integral_add hJ_int_univ hJ_int_swap, hswap]; ring
    rw [hEq_univ]
    have hrestrict : ∫ q in D ×ˢ D, u q.1 * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) =
        ∫ q, u q.1 * v q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
      rw [← integral_indicator (hD.measurableSet.prod hD.measurableSet)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      by_cases hq : q ∈ D ×ˢ D
      · simp [hq]
      · rw [Set.indicator_of_notMem hq]
        have hzero : u q.1 * v q.2 = 0 := by
          dsimp only [u, v]
          by_cases h1 : q.1 ∈ D
          · have h2 : q.2 ∉ D := fun h2 ↦ hq ⟨h1, h2⟩
            rw [dyadicCubeTent_eq_zero_of_notMem hd n k' hδ (fun h ↦ h2 (hk'D h)), mul_zero]
          · rw [dyadicCubeTent_eq_zero_of_notMem hd n k hδ (fun h ↦ h1 (hkD h)), zero_mul]
        dsimp only
        rw [hzero, zero_mul]
    rw [hrestrict]; ring
  rw [hlim_rhs] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hu2 : IntegrableOn (fun x ↦ u x ^ 2) D volume :=
    ((hu_lip.continuous.pow 2).integrable_of_hasCompactSupport
      (hu_info.1.comp_left (zero_pow two_ne_zero))).integrableOn
  have hv2 : IntegrableOn (fun x ↦ v x ^ 2) D volume :=
    ((hv_lip.continuous.pow 2).integrable_of_hasCompactSupport
      (hv_info.1.comp_left (zero_pow two_ne_zero))).integrableOn
  have hprod := integrableOn_prod_mul_pD hp ht hu_lip.continuous.measurable
    hv_lip.continuous.measurable hu2 hv2
  rw [IntegrableOn, ← Measure.prod_restrict] at hprod
  have hEq : ∫ x in D, u x * (v x - ∫ y in D, pD D t x y * v y) =
      -(∫ q in D ×ˢ D, u q.1 * v q.2 * pD D t q.1 q.2 ∂(volume.prod volume)) := by
    rw [← Measure.prod_restrict, integral_prod _ hprod, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_sub, huv_zero x, zero_sub, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [u, v]; ring)
  rw [hEq, mul_neg, neg_neg]

/-- **General dyadic-cube Fatou lower bound**: for any continuous nonnegative weight
$F : \mathbb{R}^d \times \mathbb{R}^d \to [0, \infty)$ on $D \times D$ that is integrable against
$p_D(D, t, \cdot, \cdot)$ for all $t > 0$, if
$t^{-1} \int_{D \times D} F(x, y) p_D(D, t, x, y)\,dx\,dy \le M$ holds frequently as
$t \downarrow 0$, then
$\int_{D \times D} F(x, y) J(x, y)\,dx\,dy \le M$ (as an extended-nonnegative Lebesgue integral). -/
theorem lintegral_mul_jumpKernel_le_of_frequently_heatKernel_le {d : ℕ} {β : ℝ≥0∞} {α : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : ContinuousOn F (D ×ˢ D))
    (hF_nn : ∀ q ∈ D ×ˢ D, 0 ≤ F q)
    (hF_int : ∀ t > 0, IntegrableOn (fun q ↦ F q * pD D t q.1 q.2) (D ×ˢ D) (volume.prod volume))
    {M : ℝ}
    (hfreq : ∃ᶠ t in nhdsWithin 0 (Ioi 0),
      t⁻¹ * ∫ q in D ×ˢ D, F q * pD D t q.1 q.2 ∂(volume.prod volume) ≤ M) :
    ∫⁻ q in D ×ˢ D, ENNReal.ofReal (F q * stableLikeJumpKernel β α ψ κ q.1 q.2)
      ∂(volume.prod volume) ≤ ENNReal.ofReal M := by
  classical
  have hd := hsys.killedFamily.one_le_dim
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff
  let box : ℕ → Finset (Fin d → ℤ) := fun n ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((n : ℤ) * 2 ^ n)) ((n : ℤ) * 2 ^ n)
  let S : ℕ → Finset (Fin d → ℤ) := fun n ↦ (box n).filter fun k ↦ dyadicCube n k ⊆ D
  let c : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun n k k' ↦
    sInf (F '' (dyadicCube n k ×ˢ dyadicCube n k'))
  have hc_nn : ∀ n, ∀ k ∈ S n, ∀ k' ∈ S n, 0 ≤ c n k k' := fun n k hk k' hk' ↦
    Real.sInf_nonneg fun _ ⟨q, hq, heq⟩ ↦
      heq ▸ hF_nn q ⟨(Finset.mem_filter.mp hk).2 hq.1, (Finset.mem_filter.mp hk').2 hq.2⟩
  have hc_le : ∀ n, ∀ k ∈ S n, ∀ k' ∈ S n, ∀ x ∈ dyadicCube n k, ∀ y ∈ dyadicCube n k',
      c n k k' ≤ F (x, y) := fun n k hk k' hk' x hx y hy ↦
    csInf_le ⟨0, fun _ ⟨q, hq, heq⟩ ↦
      heq ▸ hF_nn q ⟨(Finset.mem_filter.mp hk).2 hq.1, (Finset.mem_filter.mp hk').2 hq.2⟩⟩
      ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  let g_n : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n q ↦
    ∑ k ∈ S n, ∑ k' ∈ S n,
      if k ≠ k' then ENNReal.ofReal (c n k k' *
        (dyadicCube n k).indicator (fun _ ↦ (1 : ℝ)) q.1 *
        (dyadicCube n k').indicator (fun _ ↦ (1 : ℝ)) q.2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2)
      else 0
  have hstep_n : ∀ n : ℕ, ∫⁻ q in D ×ˢ D, g_n n q ∂(volume.prod volume) ≤
      ENNReal.ofReal M := fun n ↦ by
    let g_nm : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun m q ↦
      ∑ k ∈ S n, ∑ k' ∈ S n,
        if k ≠ k' then ENNReal.ofReal (c n k k' *
          dyadicCubeTent hd n k (dyadicStep n / ((m : ℝ) + 4)) q.1 *
          dyadicCubeTent hd n k' (dyadicStep n / ((m : ℝ) + 4)) q.2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2)
        else 0
    have hgm_meas : ∀ m, Measurable (g_nm m) := fun m ↦
      Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun k' _ ↦ by
        split_ifs
        · exact ENNReal.measurable_ofReal.comp
            ((((measurable_const.mul ((lipschitzWith_dyadicCubeTent hd n k
              (div_pos (dyadicStep_pos n) (by positivity))).continuous.measurable.comp
                measurable_fst)).mul ((lipschitzWith_dyadicCubeTent hd n k'
              (div_pos (dyadicStep_pos n) (by positivity))).continuous.measurable.comp
                measurable_snd)).mul hJ_meas))
        · exact measurable_const
    have hgm_le : ∀ m : ℕ, ∫⁻ q in D ×ˢ D, g_nm m q ∂(volume.prod volume) ≤
        ENNReal.ofReal M := fun m ↦ by
      let δ := dyadicStep n / ((m : ℝ) + 4)
      have hδ : 0 < δ := div_pos (dyadicStep_pos n) (by positivity)
      let I_J : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k k' ↦
        if k ≠ k' then c n k k' * ∫ q in D ×ˢ D,
          dyadicCubeTent hd n k δ q.1 * dyadicCubeTent hd n k' δ q.2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)
        else 0
      let I_p : ℝ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun t k k' ↦
        if k ≠ k' then c n k k' * (t⁻¹ * ∫ q in D ×ˢ D,
          dyadicCubeTent hd n k δ q.1 * dyadicCubeTent hd n k' δ q.2 *
            pD D t q.1 q.2 ∂(volume.prod volume))
        else 0
      have htend_sum : Tendsto (fun t ↦ ∑ k ∈ S n, ∑ k' ∈ S n, I_p t k k')
          (nhdsWithin 0 (Ioi 0)) (nhds (∑ k ∈ S n, ∑ k' ∈ S n, I_J k k')) := by
        refine tendsto_finsetSum _ fun k hk ↦ tendsto_finsetSum _ fun k' hk' ↦ ?_
        dsimp only [I_p, I_J]
        split_ifs with hne
        · exact (pair_limit_of_disjoint_dyadicTents hsys hD n hne
            (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hk').2 hδ).const_mul _
        · exact tendsto_const_nhds
      have hle_t : ∀ t > 0, ∑ k ∈ S n, ∑ k' ∈ S n, I_p t k k' ≤
          t⁻¹ * ∫ q in D ×ˢ D, F q * pD D t q.1 q.2 ∂(volume.prod volume) := fun t ht ↦ by
        have hterm_int : ∀ k ∈ S n, ∀ k' ∈ S n, IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d) ↦ if k ≠ k' then c n k k' *
              dyadicCubeTent hd n k δ q.1 * dyadicCubeTent hd n k' δ q.2 * pD D t q.1 q.2 else 0)
            (D ×ˢ D) (volume.prod volume) := fun k _ k' _ ↦ by
          split_ifs
          · have hu_info := tsupport_dyadicCubeTent_subset hd n k hδ
            have hv_info := tsupport_dyadicCubeTent_subset hd n k' hδ
            have hu_lip := lipschitzWith_dyadicCubeTent hd n k hδ
            have hv_lip := lipschitzWith_dyadicCubeTent hd n k' hδ
            have hu2 : IntegrableOn (fun x ↦ dyadicCubeTent hd n k δ x ^ 2) D volume :=
              ((hu_lip.continuous.pow 2).integrable_of_hasCompactSupport
                (hu_info.1.comp_left (zero_pow two_ne_zero))).integrableOn
            have hv2 : IntegrableOn (fun x ↦ dyadicCubeTent hd n k' δ x ^ 2) D volume :=
              ((hv_lip.continuous.pow 2).integrable_of_hasCompactSupport
                (hv_info.1.comp_left (zero_pow two_ne_zero))).integrableOn
            have hpr := (integrableOn_prod_mul_pD hp ht hu_lip.continuous.measurable
              hv_lip.continuous.measurable hu2 hv2).const_mul (c n k k')
            exact hpr.congr (ae_of_all _ fun q ↦ by dsimp only; ring)
          · exact integrableOn_zero
        have hsum_eq : ∑ k ∈ S n, ∑ k' ∈ S n, I_p t k k' =
            t⁻¹ * ∫ q in D ×ˢ D, (∑ k ∈ S n, ∑ k' ∈ S n,
              if k ≠ k' then c n k k' * dyadicCubeTent hd n k δ q.1 *
                dyadicCubeTent hd n k' δ q.2 * pD D t q.1 q.2 else 0)
              ∂(volume.prod volume) := by
          rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun k' hk' ↦
            hterm_int k hk k' hk', Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [integral_finsetSum _ fun k' hk' ↦ hterm_int k hk k' hk', Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          dsimp only [I_p]
          split_ifs
          · rw [show (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                c n k k' * dyadicCubeTent hd n k δ q.1 * dyadicCubeTent hd n k' δ q.2 *
                  pD D t q.1 q.2) = fun q ↦ c n k k' * (dyadicCubeTent hd n k δ q.1 *
                dyadicCubeTent hd n k' δ q.2 * pD D t q.1 q.2) by ext q; ring,
              integral_const_mul]
            ring
          · simp
        have hpt_le : ∀ q ∈ D ×ˢ D, (∑ k ∈ S n, ∑ k' ∈ S n,
            if k ≠ k' then c n k k' * dyadicCubeTent hd n k δ q.1 *
              dyadicCubeTent hd n k' δ q.2 * pD D t q.1 q.2 else 0) ≤
            F q * pD D t q.1 q.2 := fun q hq ↦ by
          by_cases h1 : ∃ k₀ ∈ S n, q.1 ∈ dyadicCube n k₀
          · obtain ⟨k₀, hk₀S, hq1⟩ := h1
            by_cases h2 : ∃ k₁ ∈ S n, q.2 ∈ dyadicCube n k₁
            · obtain ⟨k₁, hk₁S, hq2⟩ := h2
              have hsum1 : ∀ k ∈ S n, k ≠ k₀ →
                  (∑ k' ∈ S n, if k ≠ k' then c n k k' * dyadicCubeTent hd n k δ q.1 *
                    dyadicCubeTent hd n k' δ q.2 * pD D t q.1 q.2 else 0) = 0 := fun k _ hne ↦ by
                have hnot : q.1 ∉ dyadicCube n k :=
                  Set.disjoint_left.mp (disjoint_dyadicCube n hne.symm) hq1
                simp [dyadicCubeTent_eq_zero_of_notMem hd n k hδ hnot]
              rw [Finset.sum_eq_single_of_mem k₀ hk₀S hsum1]
              have hsum2 : ∀ k' ∈ S n, k' ≠ k₁ →
                  (if k₀ ≠ k' then c n k₀ k' * dyadicCubeTent hd n k₀ δ q.1 *
                    dyadicCubeTent hd n k' δ q.2 * pD D t q.1 q.2 else 0) = 0 := fun k' _ hne ↦ by
                have hnot : q.2 ∉ dyadicCube n k' :=
                  Set.disjoint_left.mp (disjoint_dyadicCube n hne.symm) hq2
                simp [dyadicCubeTent_eq_zero_of_notMem hd n k' hδ hnot]
              rw [Finset.sum_eq_single_of_mem k₁ hk₁S hsum2]
              split_ifs
              · have hc := hc_le n k₀ hk₀S k₁ hk₁S q.1 hq1 q.2 hq2
                have hprod_le1 :
                    dyadicCubeTent hd n k₀ δ q.1 * dyadicCubeTent hd n k₁ δ q.2 ≤ 1 :=
                  (mul_le_of_le_one_left (dyadicCubeTent_nonneg hd n k₁ δ q.2)
                    (dyadicCubeTent_le_one hd n k₀ δ q.1)).trans
                    (dyadicCubeTent_le_one hd n k₁ δ q.2)
                have hc_mul : c n k₀ k₁ * dyadicCubeTent hd n k₀ δ q.1 *
                    dyadicCubeTent hd n k₁ δ q.2 ≤ F q := by
                  rw [mul_assoc]
                  exact (mul_le_of_le_one_right (hc_nn n k₀ hk₀S k₁ hk₁S) hprod_le1).trans hc
                exact mul_le_mul_of_nonneg_right hc_mul (hp.nonneg ht q.1 q.2)
              · exact mul_nonneg (hF_nn q hq) (hp.nonneg ht q.1 q.2)
            · push Not at h2
              have hzero : ∀ k ∈ S n, ∀ k' ∈ S n,
                  (if k ≠ k' then c n k k' * dyadicCubeTent hd n k δ q.1 *
                    dyadicCubeTent hd n k' δ q.2 * pD D t q.1 q.2 else 0) = 0 := fun k _ k' hk' ↦ by
                simp [dyadicCubeTent_eq_zero_of_notMem hd n k' hδ (h2 k' hk')]
              rw [Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun k' hk' ↦ hzero k hk k' hk']
              exact mul_nonneg (hF_nn q hq) (hp.nonneg ht q.1 q.2)
          · push Not at h1
            have hzero : ∀ k ∈ S n, ∀ k' ∈ S n,
                (if k ≠ k' then c n k k' * dyadicCubeTent hd n k δ q.1 *
                  dyadicCubeTent hd n k' δ q.2 * pD D t q.1 q.2 else 0) = 0 := fun k hk k' _ ↦ by
              simp [dyadicCubeTent_eq_zero_of_notMem hd n k hδ (h1 k hk)]
            rw [Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun k' hk' ↦ hzero k hk k' hk']
            exact mul_nonneg (hF_nn q hq) (hp.nonneg ht q.1 q.2)
        rw [hsum_eq]
        have hint_le := setIntegral_mono_on
          (integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun k' hk' ↦
            hterm_int k hk k' hk')
          (hF_int t ht) (hD.measurableSet.prod hD.measurableSet) hpt_le
        exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ht.le)
      have hIJ_le : ∑ k ∈ S n, ∑ k' ∈ S n, I_J k k' ≤ M :=
        le_of_tendsto_of_frequently htend_sum
          ((hfreq.and_eventually self_mem_nhdsWithin).mono fun t ⟨h1, h2⟩ ↦ (hle_t t h2).trans h1)
      have hterm_J_int : ∀ k ∈ S n, ∀ k' ∈ S n, k ≠ k' →
          IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            c n k k' * dyadicCubeTent hd n k δ q.1 * dyadicCubeTent hd n k' δ q.2 *
              stableLikeJumpKernel β α ψ κ q.1 q.2) (D ×ˢ D) (volume.prod volume) := by
        intro k _ k' _ hne
        have hu_info := tsupport_dyadicCubeTent_subset hd n k hδ
        have hv_info := tsupport_dyadicCubeTent_subset hd n k' hδ
        have hu_lip := lipschitzWith_dyadicCubeTent hd n k hδ
        have hv_lip := lipschitzWith_dyadicCubeTent hd n k' hδ
        have hu_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible
          Set.univ hu_info.1 hu_lip
        have hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible
          Set.univ hv_info.1 hv_lip
        have hsub := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
          hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff
          hu_dom hv_dom
        have hdisj := disjoint_dyadicCube n hne
        have hprod_J : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            dyadicCubeTent hd n k δ q.1 * dyadicCubeTent hd n k' δ q.2 *
              stableLikeJumpKernel β α ψ κ q.1 q.2) (D ×ˢ D) (volume.prod volume) := by
          refine Integrable.mono (hsub.mono_set (Set.prod_mono (subset_univ _) (subset_univ _)))
            (((hu_lip.continuous.measurable.comp measurable_fst).mul
              (hv_lip.continuous.measurable.comp measurable_snd)).mul hJ_meas).aestronglyMeasurable
            (ae_of_all _ fun q ↦ ?_)
          have huv0 : ∀ x, dyadicCubeTent hd n k δ x * dyadicCubeTent hd n k' δ x = 0 := fun x ↦ by
            by_cases hx : x ∈ dyadicCube n k
            · rw [dyadicCubeTent_eq_zero_of_notMem hd n k' hδ
                (Set.disjoint_left.mp hdisj hx), mul_zero]
            · rw [dyadicCubeTent_eq_zero_of_notMem hd n k hδ hx, zero_mul]
          have hmul : (dyadicCubeTent hd n k δ q.1 - dyadicCubeTent hd n k δ q.2) *
              (dyadicCubeTent hd n k' δ q.1 - dyadicCubeTent hd n k' δ q.2) =
              -(dyadicCubeTent hd n k δ q.1 * dyadicCubeTent hd n k' δ q.2 +
                dyadicCubeTent hd n k δ q.2 * dyadicCubeTent hd n k' δ q.1) := by
            have h1 := huv0 q.1; have h2 := huv0 q.2; linarith
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (dyadicCubeTent_nonneg hd n k δ q.1)
              (dyadicCubeTent_nonneg hd n k' δ q.2)) (hJ_nn q.1 q.2)),
            hmul, Real.norm_eq_abs, neg_mul, abs_neg,
            abs_of_nonneg (mul_nonneg (add_nonneg
              (mul_nonneg (dyadicCubeTent_nonneg hd n k δ q.1)
                (dyadicCubeTent_nonneg hd n k' δ q.2))
              (mul_nonneg (dyadicCubeTent_nonneg hd n k δ q.2)
                (dyadicCubeTent_nonneg hd n k' δ q.1)))
              (hJ_nn q.1 q.2)), add_mul]
          linarith [mul_nonneg (mul_nonneg (dyadicCubeTent_nonneg hd n k δ q.2)
            (dyadicCubeTent_nonneg hd n k' δ q.1)) (hJ_nn q.1 q.2)]
        exact (hprod_J.const_mul (c n k k')).congr (ae_of_all _ fun q ↦ by dsimp only; ring)
      have hlint_eq : ∫⁻ q in D ×ˢ D, g_nm m q ∂(volume.prod volume) =
          ENNReal.ofReal (∑ k ∈ S n, ∑ k' ∈ S n, I_J k k') := by
        dsimp only [g_nm]
        rw [lintegral_finsetSum _ fun k _ ↦ Finset.measurable_sum _ fun k' _ ↦ by
          split_ifs
          · exact ENNReal.measurable_ofReal.comp
              ((((measurable_const.mul ((lipschitzWith_dyadicCubeTent hd n k hδ
                ).continuous.measurable.comp measurable_fst)).mul
                ((lipschitzWith_dyadicCubeTent hd n k' hδ).continuous.measurable.comp
                  measurable_snd)).mul hJ_meas))
          · exact measurable_const,
          ENNReal.ofReal_sum_of_nonneg fun k hk ↦ Finset.sum_nonneg fun k' hk' ↦ by
            dsimp only [I_J]; split_ifs
            · exact mul_nonneg (hc_nn n k hk k' hk') (integral_nonneg fun q ↦
                mul_nonneg (mul_nonneg (dyadicCubeTent_nonneg hd n k δ q.1)
                  (dyadicCubeTent_nonneg hd n k' δ q.2)) (hJ_nn q.1 q.2))
            · exact le_rfl]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [lintegral_finsetSum _ fun k' _ ↦ by
          split_ifs
          · exact ENNReal.measurable_ofReal.comp
              ((((measurable_const.mul ((lipschitzWith_dyadicCubeTent hd n k hδ
                ).continuous.measurable.comp measurable_fst)).mul
                ((lipschitzWith_dyadicCubeTent hd n k' hδ).continuous.measurable.comp
                  measurable_snd)).mul hJ_meas))
          · exact measurable_const,
          ENNReal.ofReal_sum_of_nonneg fun k' hk' ↦ by
            dsimp only [I_J]; split_ifs
            · exact mul_nonneg (hc_nn n k hk k' hk') (integral_nonneg fun q ↦
                mul_nonneg (mul_nonneg (dyadicCubeTent_nonneg hd n k δ q.1)
                  (dyadicCubeTent_nonneg hd n k' δ q.2)) (hJ_nn q.1 q.2))
            · exact le_rfl]
        refine Finset.sum_congr rfl fun k' hk' ↦ ?_
        dsimp only [I_J]
        split_ifs with hne
        · rw [← ofReal_integral_eq_lintegral_ofReal (hterm_J_int k hk k' hk' hne)
            (ae_of_all _ fun q ↦ mul_nonneg (mul_nonneg (mul_nonneg (hc_nn n k hk k' hk')
              (dyadicCubeTent_nonneg hd n k δ q.1))
              (dyadicCubeTent_nonneg hd n k' δ q.2)) (hJ_nn q.1 q.2))]
          congr 1
          rw [show (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                c n k k' * dyadicCubeTent hd n k δ q.1 * dyadicCubeTent hd n k' δ q.2 *
                  stableLikeJumpKernel β α ψ κ q.1 q.2) = fun q ↦ c n k k' *
                (dyadicCubeTent hd n k δ q.1 * dyadicCubeTent hd n k' δ q.2 *
                  stableLikeJumpKernel β α ψ κ q.1 q.2) by ext q; ring,
            integral_const_mul]
        · simp
      rw [hlint_eq]
      exact ENNReal.ofReal_le_ofReal hIJ_le
    have hpt_lim : ∀ q, Tendsto (fun m ↦ g_nm m q) atTop (nhds (g_n n q)) := fun q ↦ by
      refine tendsto_finsetSum _ fun k _ ↦ tendsto_finsetSum _ fun k' _ ↦ ?_
      split_ifs
      · exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((((tendsto_const_nhds.mul (tendsto_dyadicCubeTent hd n k q.1)).mul
            (tendsto_dyadicCubeTent hd n k' q.2)).mul tendsto_const_nhds))
      · exact tendsto_const_nhds
    calc ∫⁻ q in D ×ˢ D, g_n n q ∂(volume.prod volume)
        = ∫⁻ q in D ×ˢ D, liminf (fun m ↦ g_nm m q) atTop ∂(volume.prod volume) :=
          lintegral_congr fun q ↦ ((hpt_lim q).liminf_eq).symm
      _ ≤ liminf (fun m ↦ ∫⁻ q in D ×ˢ D, g_nm m q ∂(volume.prod volume)) atTop :=
          lintegral_liminf_le hgm_meas
      _ ≤ ENNReal.ofReal M :=
          liminf_le_of_frequently_le' (Eventually.of_forall hgm_le).frequently
  have hgn_meas : ∀ n, Measurable (g_n n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun k' _ ↦ by
      split_ifs
      · exact ENNReal.measurable_ofReal.comp
          ((((measurable_const.mul ((measurable_const.indicator
            (isOpen_dyadicCube n k).measurableSet).comp measurable_fst)).mul
            ((measurable_const.indicator
              (isOpen_dyadicCube n k').measurableSet).comp measurable_snd)).mul hJ_meas))
      · exact measurable_const
  let B := ⋃ (i : Fin d) (n : ℕ) (k : ℤ),
    {x : EuclideanSpace ℝ (Fin d) | x i = (k : ℝ) * dyadicStep n}
  have hB_zero : volume B = 0 := volume_dyadicGridBad_eq_zero d
  have hae_good : ∀ᵐ q ∂((volume.prod volume).restrict (D ×ˢ D)),
      q.1 ∈ D ∧ q.2 ∈ D ∧ q.1 ≠ q.2 ∧ q.1 ∉ B ∧ q.2 ∉ B := by
    have hD_ae : ∀ᵐ q ∂((volume.prod volume).restrict (D ×ˢ D)), q.1 ∈ D ∧ q.2 ∈ D :=
      ae_restrict_mem (hD.measurableSet.prod hD.measurableSet)
    have hdiag_zero : (volume.prod volume) {q : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) | q.1 = q.2} = 0 := by
      have hmeas_diag : MeasurableSet {q : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) | q.1 = q.2} :=
        isClosed_diagonal.measurableSet
      rw [Measure.prod_apply hmeas_diag]
      have hslice : ∀ x : EuclideanSpace ℝ (Fin d),
          volume (Prod.mk x ⁻¹' {q | q.1 = q.2}) = 0 := fun x ↦ by
        have hsub : Prod.mk x ⁻¹' {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            q.1 = q.2} ⊆ {y : EuclideanSpace ℝ (Fin d) | y ⟨0, hd⟩ = x ⟨0, hd⟩} := fun y hy ↦ by
          have heq : x = y := hy
          rw [heq]; rfl
        exact measure_mono_null hsub (volume_coord_eq_zero ⟨0, hd⟩ (x ⟨0, hd⟩))
      simp_rw [hslice]
      exact lintegral_zero
    have hB1_zero : (volume.prod volume)
        (B ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
      rw [Measure.prod_prod, hB_zero, zero_mul]
    have hB2_zero : (volume.prod volume)
        ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ B) = 0 := by
      rw [Measure.prod_prod, hB_zero, mul_zero]
    have hne_ae : ∀ᵐ q ∂((volume.prod volume).restrict (D ×ˢ D)), q.1 ≠ q.2 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hdiag_zero)
    have hB1_ae : ∀ᵐ q ∂((volume.prod volume).restrict (D ×ˢ D)), q.1 ∉ B := by
      have h1 : ∀ᵐ q ∂(volume.prod volume),
          q ∉ B ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
        compl_mem_ae_iff.mpr hB1_zero
      exact ae_restrict_of_ae (h1.mono fun q hq ↦ by simpa [Set.mem_prod] using hq)
    have hB2_ae : ∀ᵐ q ∂((volume.prod volume).restrict (D ×ˢ D)), q.2 ∉ B := by
      have h2 : ∀ᵐ q ∂(volume.prod volume),
          q ∉ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ B :=
        compl_mem_ae_iff.mpr hB2_zero
      exact ae_restrict_of_ae (h2.mono fun q hq ↦ by simpa [Set.mem_prod] using hq)
    filter_upwards [hD_ae, hne_ae, hB1_ae, hB2_ae] with q hq hne h1 h2
    exact ⟨hq.1, hq.2, hne, h1, h2⟩
  have hae_lim : ∀ᵐ q ∂((volume.prod volume).restrict (D ×ˢ D)),
      ENNReal.ofReal (F q * stableLikeJumpKernel β α ψ κ q.1 q.2) ≤
        liminf (fun n ↦ g_n n q) atTop := by
    filter_upwards [hae_good] with q hq
    rcases hq with ⟨hq1D, hq2D, hqne, hq1B, hq2B⟩
    have hlim_q : Tendsto (fun n ↦ g_n n q) atTop
        (nhds (ENNReal.ofReal (F q * stableLikeJumpKernel β α ψ κ q.1 q.2))) := by
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hD q.1 hq1D
      obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hD q.2 hq2D
      let k_of : ℕ → EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) :=
        fun n x i ↦ Int.floor (x i * (2 : ℝ) ^ n)
      have hmem_k : ∀ n x, x ∉ B → x ∈ dyadicCube n (k_of n x) := fun n x hxB i ↦ by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hle := Int.floor_le (x i * (2 : ℝ) ^ n)
        have hlt := Int.lt_floor_add_one (x i * (2 : ℝ) ^ n)
        have hne_eq : x i ≠ (k_of n x i : ℝ) * dyadicStep n := fun heq ↦
          hxB (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k_of n x i, heq⟩⟩⟩)
        constructor
        · have hle' : (k_of n x i : ℝ) * dyadicStep n ≤ x i := by
            dsimp only [dyadicStep]; rwa [mul_inv_le_iff₀ h2pos]
          exact lt_of_le_of_ne hle' hne_eq.symm
        · dsimp only [dyadicStep]; rwa [lt_mul_inv_iff₀ h2pos]
      have hdiam : ∀ n (k : Fin d → ℤ), ∀ x ∈ dyadicCube n k, ∀ y ∈ dyadicCube n k,
          dist x y ≤ Real.sqrt (d : ℝ) * dyadicStep n := fun n k x hx y hy ↦ by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin d, ‖x i - y i‖ ^ 2 ≤ (d : ℝ) * dyadicStep n ^ 2 := by
          calc ∑ i : Fin d, ‖x i - y i‖ ^ 2
              ≤ ∑ _i : Fin d, dyadicStep n ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs]
                have h1 := hx i; have h2 := hy i
                have habs : |x i - y i| ≤ dyadicStep n := abs_le.mpr ⟨by linarith, by linarith⟩
                exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = (d : ℝ) * dyadicStep n ^ 2 := by simp
        calc Real.sqrt (∑ i : Fin d, ‖(x - y) i‖ ^ 2)
            = Real.sqrt (∑ i : Fin d, ‖x i - y i‖ ^ 2) := by simp
          _ ≤ Real.sqrt ((d : ℝ) * dyadicStep n ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt (d : ℝ) * dyadicStep n := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (dyadicStep_pos n).le]
      have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
      have hstep_tend : Tendsto dyadicStep atTop (nhds 0) := by
        change Tendsto (fun n ↦ ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0)
        simpa only [one_div, inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hrad_tend : Tendsto (fun n ↦ Real.sqrt (d : ℝ) * dyadicStep n) atTop (nhds 0) := by
        simpa only [mul_zero] using hstep_tend.const_mul (Real.sqrt (d : ℝ))
      have hdist_pos : 0 < dist q.1 q.2 := dist_pos.mpr hqne
      have hev_small : ∀ᶠ n in atTop,
          Real.sqrt (d : ℝ) * dyadicStep n < min (min r₁ r₂) (dist q.1 q.2) :=
        (Metric.tendsto_nhds.mp hrad_tend) (min (min r₁ r₂) (dist q.1 q.2))
          (lt_min (lt_min hr₁_pos hr₂_pos) hdist_pos) |>.mono fun n hn ↦ by
            rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hd_pos (dyadicStep_pos n))] at hn
            exact hn
      have hev_box : ∀ᶠ n in atTop, k_of n q.1 ∈ box n ∧ k_of n q.2 ∈ box n := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ‖q.1‖ ‖q.2‖ + 2)
        filter_upwards [eventually_ge_atTop N₀] with n hn
        have hn_ge : max ‖q.1‖ ‖q.2‖ + 2 < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h1ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        constructor <;> refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
        · have hi : |q.1 i| ≤ ‖q.1‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le q.1 i
          have hlow : -((n : ℝ) * (2 : ℝ) ^ n) ≤ (k_of n q.1 i : ℝ) := by
            have := Int.lt_floor_add_one (q.1 i * (2 : ℝ) ^ n)
            have := (abs_le.mp hi).1
            nlinarith [le_max_left ‖q.1‖ ‖q.2‖]
          have hhi : (k_of n q.1 i : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
            have := Int.floor_le (q.1 i * (2 : ℝ) ^ n)
            have := (abs_le.mp hi).2
            nlinarith [le_max_left ‖q.1‖ ‖q.2‖]
          exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhi⟩
        · have hi : |q.2 i| ≤ ‖q.2‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le q.2 i
          have hlow : -((n : ℝ) * (2 : ℝ) ^ n) ≤ (k_of n q.2 i : ℝ) := by
            have := Int.lt_floor_add_one (q.2 i * (2 : ℝ) ^ n)
            have := (abs_le.mp hi).1
            nlinarith [le_max_right ‖q.1‖ ‖q.2‖]
          have hhi : (k_of n q.2 i : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
            have := Int.floor_le (q.2 i * (2 : ℝ) ^ n)
            have := (abs_le.mp hi).2
            nlinarith [le_max_right ‖q.1‖ ‖q.2‖]
          exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhi⟩
      have hev_gn : ∀ᶠ n in atTop, g_n n q =
          ENNReal.ofReal (c n (k_of n q.1) (k_of n q.2) *
            stableLikeJumpKernel β α ψ κ q.1 q.2) := by
        filter_upwards [hev_small, hev_box] with n hsm hbx
        have hq1_mem := hmem_k n q.1 hq1B
        have hq2_mem := hmem_k n q.2 hq2B
        have hk1_D : dyadicCube n (k_of n q.1) ⊆ D := fun x hx ↦
          hr₁_sub (Metric.mem_ball.mpr ((hdiam n _ x hx q.1 hq1_mem).trans_lt
            (hsm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))))
        have hk2_D : dyadicCube n (k_of n q.2) ⊆ D := fun y hy ↦
          hr₂_sub (Metric.mem_ball.mpr ((hdiam n _ y hy q.2 hq2_mem).trans_lt
            (hsm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))))
        have hk1_S : k_of n q.1 ∈ S n := Finset.mem_filter.mpr ⟨hbx.1, hk1_D⟩
        have hk2_S : k_of n q.2 ∈ S n := Finset.mem_filter.mpr ⟨hbx.2, hk2_D⟩
        have hkne : k_of n q.1 ≠ k_of n q.2 := fun heq ↦ by
          have hle := hdiam n (k_of n q.1) q.1 hq1_mem q.2 (heq ▸ hq2_mem)
          linarith [hsm.trans_le (min_le_right _ _)]
        dsimp only [g_n]
        rw [Finset.sum_eq_single_of_mem (k_of n q.1) hk1_S fun k _ hne ↦ by
          refine Finset.sum_eq_zero fun k' _ ↦ ?_
          split_ifs
          · rw [Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_dyadicCube n hne.symm)
              hq1_mem)]; simp
          · rfl]
        rw [Finset.sum_eq_single_of_mem (k_of n q.2) hk2_S fun k' _ hne ↦ by
          split_ifs
          · rw [Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_dyadicCube n hne.symm)
              hq2_mem)]; simp
          · rfl]
        simp [hkne, hq1_mem, hq2_mem]
      have hc_tend : Tendsto (fun n ↦ c n (k_of n q.1) (k_of n q.2)) atTop (nhds (F q)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hcont_q : ContinuousAt F q :=
          hF_cont.continuousAt ((hD.prod hD).mem_nhds ⟨hq1D, hq2D⟩)
        obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont_q (ε / 2) (half_pos hε)
        have hev_ρ : ∀ᶠ n in atTop, Real.sqrt (d : ℝ) * dyadicStep n < ρ :=
          (Metric.tendsto_nhds.mp hrad_tend) ρ hρ_pos |>.mono fun n hn ↦ by
            rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hd_pos (dyadicStep_pos n))] at hn
            exact hn
        filter_upwards [hev_small, hev_box, hev_ρ] with n hsm hbx hnρ
        have hq1_mem := hmem_k n q.1 hq1B
        have hq2_mem := hmem_k n q.2 hq2B
        have hk1_D : dyadicCube n (k_of n q.1) ⊆ D := fun x hx ↦
          hr₁_sub (Metric.mem_ball.mpr ((hdiam n _ x hx q.1 hq1_mem).trans_lt
            (hsm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))))
        have hk2_D : dyadicCube n (k_of n q.2) ⊆ D := fun y hy ↦
          hr₂_sub (Metric.mem_ball.mpr ((hdiam n _ y hy q.2 hq2_mem).trans_lt
            (hsm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))))
        have hk1_S : k_of n q.1 ∈ S n := Finset.mem_filter.mpr ⟨hbx.1, hk1_D⟩
        have hk2_S : k_of n q.2 ∈ S n := Finset.mem_filter.mpr ⟨hbx.2, hk2_D⟩
        have hle_top : c n (k_of n q.1) (k_of n q.2) ≤ F q :=
          hc_le n _ hk1_S _ hk2_S q.1 hq1_mem q.2 hq2_mem
        have hge_bot : F q - ε / 2 ≤ c n (k_of n q.1) (k_of n q.2) :=
          le_csInf ⟨F q, ⟨q, ⟨hq1_mem, hq2_mem⟩, rfl⟩⟩ fun r hr ↦ by
            obtain ⟨p', hp', rfl⟩ := hr
            have hdp : dist p' q < ρ := by
              rw [Prod.dist_eq]
              exact max_lt ((hdiam n _ p'.1 hp'.1 q.1 hq1_mem).trans_lt hnρ)
                ((hdiam n _ p'.2 hp'.2 q.2 hq2_mem).trans_lt hnρ)
            linarith [(abs_sub_lt_iff.mp (Real.dist_eq _ _ ▸ hρ hdp)).2]
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_top), neg_sub]
        linarith
      have hlim_c_mul : Tendsto (fun n ↦ ENNReal.ofReal
          (c n (k_of n q.1) (k_of n q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2))
          atTop (nhds (ENNReal.ofReal (F q * stableLikeJumpKernel β α ψ κ q.1 q.2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hc_tend.mul_const _)
      exact hlim_c_mul.congr' (hev_gn.mono fun _ h ↦ h.symm)
    exact hlim_q.liminf_eq.symm.le
  calc ∫⁻ q in D ×ˢ D, ENNReal.ofReal (F q * stableLikeJumpKernel β α ψ κ q.1 q.2)
        ∂(volume.prod volume)
      ≤ ∫⁻ q in D ×ˢ D, liminf (fun n ↦ g_n n q) atTop ∂(volume.prod volume) :=
        lintegral_mono_ae hae_lim
    _ ≤ liminf (fun n ↦ ∫⁻ q in D ×ˢ D, g_n n q ∂(volume.prod volume)) atTop :=
        lintegral_liminf_le hgn_meas
    _ ≤ ENNReal.ofReal M :=
        liminf_le_of_frequently_le' (Eventually.of_forall hstep_n).frequently

/-- Eventual lower bound corresponding to `lintegral_mul_jumpKernel_le_of_frequently_heatKernel_le`:
for any continuous nonnegative $F$ on $D \times D$ integrable against both $J$ and $p_D(D, t)$,
and any $\varepsilon > 0$, eventually as $t \downarrow 0$,
$\int_{D \times D} F J - \varepsilon \le t^{-1} \int_{D \times D} F p_D(t)$. -/
theorem eventually_ge_integral_mul_jumpKernel_sub {d : ℕ} {β : ℝ≥0∞} {α : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : ContinuousOn F (D ×ˢ D))
    (hF_nn : ∀ q ∈ D ×ˢ D, 0 ≤ F q)
    (hF_int : ∀ t > 0, IntegrableOn (fun q ↦ F q * pD D t q.1 q.2) (D ×ˢ D) (volume.prod volume))
    (hF_J_int : IntegrableOn (fun q ↦ F q * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (D ×ˢ D) (volume.prod volume))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      (∫ q in D ×ˢ D, F q * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) - ε ≤
        t⁻¹ * ∫ q in D ×ˢ D, F q * pD D t q.1 q.2 ∂(volume.prod volume) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hJ_nn := stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff
  let I := ∫ q in D ×ˢ D, F q * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)
  by_cases hneg : I - ε ≤ 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hnn : 0 ≤ t⁻¹ * ∫ q in D ×ˢ D, F q * pD D t q.1 q.2 ∂(volume.prod volume) :=
      mul_nonneg (inv_nonneg.mpr ht.le)
        (setIntegral_nonneg (hD.measurableSet.prod hD.measurableSet) fun q hq ↦
          mul_nonneg (hF_nn q hq) (hp.nonneg ht q.1 q.2))
    linarith
  · push Not at hneg
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ t in nhdsWithin 0 (Ioi 0),
        t⁻¹ * ∫ q in D ×ˢ D, F q * pD D t q.1 q.2 ∂(volume.prod volume) ≤ I - ε :=
      hnot.mono fun _ ht ↦ le_of_not_ge ht
    have hle := lintegral_mul_jumpKernel_le_of_frequently_heatKernel_le hsys hD hF_cont hF_nn
      hF_int hfreq
    have hof : ENNReal.ofReal I ≤ ENNReal.ofReal (I - ε) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_J_int
        (ae_restrict_of_forall_mem (hD.measurableSet.prod hD.measurableSet) fun q hq ↦
          mul_nonneg (hF_nn q hq) (hJ_nn q.1 q.2))]
      exact hle
    have hI_le := (ENNReal.ofReal_le_ofReal_iff hneg.le).mp hof
    linarith

/-- **Dyadic-cube Fatou lower semicontinuity**: if $f \in L^2(D)$ is continuous on an open set
$D \subseteq \mathbb{R}^d$ and satisfies $\mathcal{E}^D_h(f, f) \le M_E$ for all $h > 0$, then
$f \in \mathcal{F}(D)$ and $\frac{1}{2}\mathcal{E}_D(f, f) \le M_E$. -/
theorem mem_dirichletDomain_and_form_le_of_approxDirichletForm_le {d : ℕ} {β : ℝ≥0∞} {α : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f D)
    (hf_meas : Measurable f) (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    {M_E : ℝ} (hME_nn : 0 ≤ M_E)
    (hbd : ∀ h > 0, approxDirichletForm pD D h f f ≤ M_E) :
    f ∈ nonlocalEuclideanDirichletDomain β α ψ κ D ∧
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ D f f ≤ M_E := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ (f q.1 - f q.2) ^ 2
  have hF_cont : ContinuousOn F (D ×ˢ D) :=
    ((hf_cont.comp continuousOn_fst fun _ (hq : _ ∈ D ×ˢ D) ↦ hq.1).sub
      (hf_cont.comp continuousOn_snd fun _ (hq : _ ∈ D ×ˢ D) ↦ hq.2)).pow 2
  have hF_nn : ∀ q ∈ D ×ˢ D, 0 ≤ F q := fun _ _ ↦ sq_nonneg _
  have hF_int : ∀ t > 0, IntegrableOn (fun q ↦ F q * pD D t q.1 q.2) (D ×ˢ D)
      (volume.prod volume) := fun t ht ↦ by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (f q.1 - f q.2) ^ 2 * pD D t q.1 q.2) :=
      (((hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd)).pow_const 2).mul
        (measurable_pD_slice hp t)
    have h1 : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (f q.1 ^ 2 + f q.2 ^ 2) * pD D t q.1 q.2) (D ×ˢ D) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      refine ⟨((((hf_meas.comp measurable_fst).pow_const 2).add
        ((hf_meas.comp measurable_snd).pow_const 2)).mul
          (measurable_pD_slice hp t)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hEq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(f q.1 ^ 2 + f q.2 ^ 2) * pD D t q.1 q.2‖ₑ) = fun q ↦
          ENNReal.ofReal (f q.1 ^ 2 * pD D t q.1 q.2) +
            ENNReal.ofReal (f q.2 ^ 2 * pD D t q.1 q.2) := by
        ext q
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (hp.nonneg ht _ _)), add_mul,
          ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (hp.nonneg ht _ _))
            (mul_nonneg (sq_nonneg _) (hp.nonneg ht _ _))]
      have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (f q.1 ^ 2 * pD D t q.1 q.2)) :=
        ENNReal.measurable_ofReal.comp
          (((hf_meas.comp measurable_fst).pow_const 2).mul (measurable_pD_slice hp t))
      have hm2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (f q.2 ^ 2 * pD D t q.1 q.2)) :=
        ENNReal.measurable_ofReal.comp
          (((hf_meas.comp measurable_snd).pow_const 2).mul (measurable_pD_slice hp t))
      rw [hEq, lintegral_add_left hm1]
      have hfin1 : ∫⁻ q, ENNReal.ofReal (f q.1 ^ 2 * pD D t q.1 q.2)
          ∂((volume.restrict D).prod (volume.restrict D)) < ⊤ := by
        rw [lintegral_prod _ hm1.aemeasurable]
        have hle : ∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal (f x ^ 2 * pD D t x y) ≤
            ∫⁻ x in D, ENNReal.ofReal (f x ^ 2) := by
          refine lintegral_mono fun x ↦ ?_
          simp_rw [ENNReal.ofReal_mul (sq_nonneg (f x))]
          have hmx : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (pD D t x y)) :=
            ENNReal.measurable_ofReal.comp
              ((measurable_pD_slice hp t).comp (measurable_const.prodMk measurable_id))
          rw [lintegral_const_mul _ hmx,
            ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht x)
              (ae_of_all _ fun y ↦ hp.nonneg ht x y)]
          calc ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (∫ y in D, pD D t x y)
              ≤ ENNReal.ofReal (f x ^ 2) * 1 := by
                gcongr; exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one ht x)
            _ = ENNReal.ofReal (f x ^ 2) := mul_one _
        exact hle.trans_lt (by
          rw [← ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_lt_top)
      have hfin2 : ∫⁻ q, ENNReal.ofReal (f q.2 ^ 2 * pD D t q.1 q.2)
          ∂((volume.restrict D).prod (volume.restrict D)) < ⊤ := by
        rw [lintegral_prod_symm _ hm2.aemeasurable]
        have hle : ∫⁻ y in D, ∫⁻ x in D, ENNReal.ofReal (f y ^ 2 * pD D t x y) ≤
            ∫⁻ y in D, ENNReal.ofReal (f y ^ 2) := by
          refine lintegral_mono fun y ↦ ?_
          simp_rw [hp.symm ht _ y, ENNReal.ofReal_mul (sq_nonneg (f y))]
          have hmy : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (pD D t y x)) :=
            ENNReal.measurable_ofReal.comp
              ((measurable_pD_slice hp t).comp (measurable_const.prodMk measurable_id))
          rw [lintegral_const_mul _ hmy,
            ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht y)
              (ae_of_all _ fun x ↦ hp.nonneg ht y x)]
          calc ENNReal.ofReal (f y ^ 2) * ENNReal.ofReal (∫ x in D, pD D t y x)
              ≤ ENNReal.ofReal (f y ^ 2) * 1 := by
                gcongr; exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one ht y)
            _ = ENNReal.ofReal (f y ^ 2) := mul_one _
        exact hle.trans_lt (by
          rw [← ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_lt_top)
      exact ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩
    refine (h1.const_mul 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp.nonneg ht _ _))]
    have : (f q.1 - f q.2) ^ 2 ≤ 2 * (f q.1 ^ 2 + f q.2 ^ 2) := by
      nlinarith [sq_nonneg (f q.1 + f q.2)]
    have h := mul_le_mul_of_nonneg_right this (hp.nonneg ht q.1 q.2)
    linarith
  have hfreq : ∃ᶠ t in nhdsWithin 0 (Ioi 0),
      t⁻¹ * ∫ q in D ×ˢ D, F q * pD D t q.1 q.2 ∂(volume.prod volume) ≤ 2 * M_E := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hhalf := (half_jump_integral_le_approxDirichletForm hp ht hf_meas hf2).trans (hbd t ht)
    rw [mul_inv] at hhalf
    linarith
  have hlint_le : ∫⁻ q in D ×ˢ D,
      ENNReal.ofReal ((f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        ∂(volume.prod volume) ≤ ENNReal.ofReal (2 * M_E) :=
    lintegral_mul_jumpKernel_le_of_frequently_heatKernel_le hsys hD hF_cont hF_nn hF_int hfreq
  have hf_prod_int : IntegrableOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (D ×ˢ D) (volume.prod volume) := by
    refine ⟨((((hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd)).pow_const 2).mul
      hJ_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖(f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2‖ₑ) =
        fun q ↦ ENNReal.ofReal ((f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by
      ext q
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))]
    rw [hEq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hf_dom : f ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := ⟨hf_meas, hf_prod_int⟩
  refine ⟨hf_dom, ?_⟩
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff hf_dom hf_dom]
  have h1 : ENNReal.ofReal (∫ q in D ×ˢ D, (f q.1 - f q.2) ^ 2 *
      stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) ≤ ENNReal.ofReal (2 * M_E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_prod_int
      (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))]
    exact hlint_le
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * M_E)).mp h1
  have hsq : ∫ q in D ×ˢ D, (f q.1 - f q.2) * (f q.1 - f q.2) *
      stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
      ∫ q in D ×ˢ D, (f q.1 - f q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    simp_rw [sq]
  rw [hsq]; linarith

end DyadicCubeFatou

end ProbabilityTheory
