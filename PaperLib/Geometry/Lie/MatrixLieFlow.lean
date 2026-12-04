module

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Time-Varying Left-Invariant Matrix Flows, $\mathrm{SO}(3)$ Adjoint Action, and Quaternion Angles

This module develops time-varying left-invariant matrix ordinary differential equations on
$\mathrm{Matrix}\,n\,n\,\mathbb{R}$, the adjoint representation and Lie Euler integrator on
$\mathrm{SO}(3)$, and the unit-quaternion inverse-multiplication geodesic angle bridge:

1. **Time-varying left-invariant matrix flows** (`Matrix.leftInvariantFlow`):
   - Existence (`Matrix.exists_leftInvariantFlow`), global uniqueness on compact intervals
     (`Matrix.eq_leftInvariantFlow_of_hasDerivWithinAt`), initial-value multiplicativity
     (`Matrix.leftInvariantFlow_left_mul`, `Matrix.leftInvariantFlow_eq_mul_one`), continuity and
     Borel measurability in the initial condition (`Matrix.continuous_leftInvariantFlow_init`,
     `Matrix.measurable_leftInvariantFlow_init`), Grönwall stability with respect to initial value
     and generator (`Matrix.norm_leftInvariantFlow_sub_le`), joint continuity and Borel
     measurability on
     $\mathrm{Matrix}\,n\,n\,\mathbb{R} \times C([a, b], \mathrm{Matrix}\,n\,n\,\mathbb{R})$
     (`Matrix.continuous_leftInvariantFlow_of_continuousMap`,
     `Matrix.measurable_leftInvariantFlow_of_continuousMap`), and preservation of $\mathrm{SO}(n)$
     when $g_0 \in \mathrm{SO}(n)$ and $A(t) \in \mathfrak{so}(n)$
     (`Matrix.leftInvariantFlow_mem_specialOrthogonalGroup`).
2. **$\mathrm{SO}(3)$ adjoint action, hat/vee identities, and Lie Euler integrator**:
   - The adjoint action `Matrix.soThreeAdjoint` on $\mathbb{R}^3$, intertwining
     `TauCeti.soThreeEquiv` with conjugation $R \widehat{u} R^\top$ for $R \in \mathrm{SO}(3)$
     (`Matrix.soThreeEquiv_soThreeAdjoint`), and the Frobenius inner-product trace identity
     $\mathrm{tr}(\widehat{u}^\top \widehat{v}) = 2 (u \cdot v)$
     (`Matrix.trace_transpose_soThreeEquiv_mul`).
   - The Lie Euler step `Matrix.lieEulerStep` ($g \mapsto g \exp(\Delta t\,A)$), identity
     step at $\Delta t = 0$ (`Matrix.lieEulerStep_zero`), and $\mathrm{SO}(n)$ invariance
     (`Matrix.lieEulerStep_mem_specialOrthogonalGroup`).
3. **Unit-quaternion inverse-multiplication angle bridge and time-varying
   $\mathrm{SO}(3)$ witness**:
   - Scalar part of $q_1^{-1} q_2$ as the $\mathbb{R}^4$ dot product
     (`Quaternion.re_inv_mul_eq_dotProduct`), geodesic angle formula
     `Quaternion.attitudeAngle_eq_two_arccos_abs_re_inv_mul`, Frobenius distance identity
     `Quaternion.frobenius_sq_rotMatrix_sub_eq`, exponential–axis-angle bridge
     `Quaternion.exp_smul_crossProductMatrix_eq_rotMatrix_axisAngle`, and explicit
     time-varying $\mathrm{SO}(3)$ witnesses (`Matrix.leftInvariantFlow_cos_smul_e3`,
     `Matrix.exists_soThree_timeVarying_leftInvariantFlow_witness`).

## Main declarations

* `Matrix.exists_leftInvariantFlow`, `Matrix.leftInvariantFlow`, `Matrix.leftInvariantFlow_def`,
  `Matrix.leftInvariantFlow_init`, `Matrix.hasDerivWithinAt_leftInvariantFlow`,
  `Matrix.continuousOn_leftInvariantFlow`, `Matrix.eq_leftInvariantFlow_of_hasDerivWithinAt`
* `Matrix.leftInvariantFlow_left_mul`, `Matrix.leftInvariantFlow_eq_mul_one`,
  `Matrix.continuous_leftInvariantFlow_init`, `Matrix.measurable_leftInvariantFlow_init`
* `Matrix.norm_leftInvariantFlow_le`, `Matrix.norm_leftInvariantFlow_sub_le`,
  `Matrix.continuous_leftInvariantFlow_of_continuousMap`,
  `Matrix.measurable_leftInvariantFlow_of_continuousMap`
* `Matrix.leftInvariantFlow_mem_specialOrthogonalGroup`
* `Matrix.soThreeAdjoint`, `Matrix.soThreeAdjoint_def`, `Matrix.soThreeAdjoint_apply`,
  `Matrix.soThreeEquiv_soThreeAdjoint`, `Matrix.trace_transpose_soThreeEquiv_mul`
* `Matrix.lieEulerStep`, `Matrix.lieEulerStep_def`, `Matrix.lieEulerStep_apply`,
  `Matrix.lieEulerStep_zero`, `Matrix.lieEulerStep_mem_specialOrthogonalGroup`
* `Quaternion.re_inv_mul_eq_dotProduct`, `Quaternion.attitudeAngle_eq_two_arccos_abs_re_inv_mul`,
  `Quaternion.frobenius_sq_rotMatrix_sub_eq`,
  `Quaternion.exp_smul_crossProductMatrix_eq_rotMatrix_axisAngle`
* `Matrix.leftInvariantFlow_cos_smul_e3`,
  `Matrix.exists_soThree_timeVarying_leftInvariantFlow_witness`
-/

@[expose] public section

open scoped Matrix NNReal

namespace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Time-varying left-invariant matrix ODE $\dot{g}(t) = g(t) A(t)$ -/

section LeftInvariantFlow

private lemma hasDerivWithinAt_linftyOp_iff {n : Type*} [Fintype n]
    (f : ℝ → Matrix n n ℝ) (f' : Matrix n n ℝ) (s : Set ℝ) (t : ℝ) :
    (open scoped Matrix.Norms.Operator in
      @HasDerivWithinAt ℝ _ (Matrix n n ℝ) Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule (Matrix.linftyOpTopologicalSpace n n ℝ) _
        f f' s t) ↔
      HasDerivWithinAt f f' s t :=
  Iff.rfl

private lemma hasDerivAt_linftyOp_iff {n : Type*} [Fintype n]
    (f : ℝ → Matrix n n ℝ) (f' : Matrix n n ℝ) (t : ℝ) :
    (open scoped Matrix.Norms.Operator in
      @HasDerivAt ℝ _ (Matrix n n ℝ) Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule (Matrix.linftyOpTopologicalSpace n n ℝ) _
        f f' t) ↔
      HasDerivAt f f' t :=
  Iff.rfl

private lemma hasDerivWithinAt_linftyOpRing_iff {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Matrix n n ℝ) (f' : Matrix n n ℝ) (s : Set ℝ) (t : ℝ) :
    (open scoped Matrix.Norms.Operator in
      @HasDerivWithinAt ℝ _ (Matrix n n ℝ) Matrix.linftyOpNormedRing.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule (Matrix.linftyOpTopologicalSpace n n ℝ) _
        f f' s t) ↔
      HasDerivWithinAt f f' s t :=
  Iff.rfl

private lemma hasDerivAt_linftyOpRing_iff {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Matrix n n ℝ) (f' : Matrix n n ℝ) (t : ℝ) :
    (open scoped Matrix.Norms.Operator in
      @HasDerivAt ℝ _ (Matrix n n ℝ) Matrix.linftyOpNormedRing.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule (Matrix.linftyOpTopologicalSpace n n ℝ) _
        f f' t) ↔
      HasDerivAt f f' t :=
  Iff.rfl

private lemma hasDerivWithinAt_const_matrix_mul {n : Type*} [Fintype n]
    {g : ℝ → Matrix n n ℝ} {g' : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (h₀ : Matrix n n ℝ) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ h₀ * g u) (h₀ * g') s t := by
  let G : ℝ → n → n → ℝ := g
  let G' : n → n → ℝ := g'
  have hG : HasDerivWithinAt G G' s t := hg
  have hij : ∀ i j, HasDerivWithinAt (fun u ↦ g u i j) (g' i j) s t :=
    fun i ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hG i)
  let F : ℝ → n → n → ℝ := fun u ↦ h₀ * g u
  let F' : n → n → ℝ := h₀ * g'
  have hF : HasDerivWithinAt F F' s t := by
    rw [hasDerivWithinAt_pi]
    intro i
    rw [hasDerivWithinAt_pi]
    intro j
    simp only [F, F', Matrix.mul_apply]
    exact HasDerivWithinAt.fun_sum fun k _ ↦ (hij k j).const_mul (h₀ i k)
  exact hF

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Set.Ico a b)
    (hf : HasDerivWithinAt f f' (Set.Icc a b) t) :
    HasDerivWithinAt f f' (Set.Ici t) t := by
  have hmem : Set.Icc a b ∈ nhdsWithin t (Set.Ici t) := by
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht.2)) ?_
    intro s hs
    exact ⟨ht.1.trans hs.1, hs.2.le⟩
  exact hf.mono_of_mem_nhdsWithin hmem

private lemma hasDerivWithinAt_Iic_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Set.Ioc a b)
    (hf : HasDerivWithinAt f f' (Set.Icc a b) t) :
    HasDerivWithinAt f f' (Set.Iic t) t := by
  have hmem : Set.Icc a b ∈ nhdsWithin t (Set.Iic t) := by
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Iic t) (Ioi_mem_nhds ht.1)) ?_
    intro s hs
    exact ⟨hs.2.le, hs.1.trans ht.2⟩
  exact hf.mono_of_mem_nhdsWithin hmem

private lemma norm_le_gronwallBound_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δ Δ' : ℝ → E) {a b t₀ δ M η : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hΔ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Δ (Δ' t) (Set.Icc a b) t)
    (hδ : ‖Δ t₀‖ ≤ δ) (hbound : ∀ t ∈ Set.Icc a b, ‖Δ' t‖ ≤ M * ‖Δ t‖ + η)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖Δ t‖ ≤ gronwallBound δ M η |t - t₀| := by
  have hcont : ContinuousOn Δ (Set.Icc a b) := HasDerivWithinAt.continuousOn hΔ
  rcases le_total t₀ t with hle | hle
  · have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (hcont.mono (Set.Icc_subset_Icc_left ht₀.1))
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs
        ((hΔ s ⟨ht₀.1.trans hs.1, hs.2.le⟩).mono (Set.Icc_subset_Icc_left ht₀.1)))
      hδ (fun s hs ↦ hbound s ⟨ht₀.1.trans hs.1, hs.2.le⟩) t ⟨hle, ht.2⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
  · let Δr : ℝ → E := fun s ↦ Δ (-s)
    have hmaps : Set.MapsTo Neg.neg (Set.Icc (-t₀) (-a)) (Set.Icc a b) :=
      fun s hs ↦ ⟨le_neg.mpr hs.2, (neg_le.mpr hs.1).trans ht₀.2⟩
    have hΔr_deriv : ∀ s ∈ Set.Icc (-t₀) (-a),
        HasDerivWithinAt Δr (-Δ' (-s)) (Set.Icc (-t₀) (-a)) s := by
      intro s hs
      have hcomp := (hΔ (-s) (hmaps hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmaps
      simpa [Δr, Function.comp_def] using hcomp
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivWithinAt.continuousOn hΔr_deriv)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs
        ((hΔr_deriv s ⟨hs.1, hs.2.le⟩).mono (Set.Icc_subset_Icc_left le_rfl)))
      (by simpa [Δr] using hδ)
      (fun s hs ↦ by simpa [Δr, norm_neg] using hbound (-s) (hmaps ⟨hs.1, hs.2.le⟩))
      (-t) ⟨neg_le_neg hle, neg_le_neg ht.1⟩
    have habs : |t - t₀| = -t - -t₀ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    simpa [Δr, habs] using hgr

section PicardSubintervals

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma continuousOn_uncurry_mul_right {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b : ℝ} (hA : ContinuousOn A (Set.Icc a b)) :
    ContinuousOn (Function.uncurry (fun (u : ℝ) (X : Matrix n n ℝ) ↦ X * A u))
      (Set.Icc a b ×ˢ (Set.univ : Set (Matrix n n ℝ))) := by
  have h1 : ContinuousOn (fun p : ℝ × Matrix n n ℝ ↦ p.2)
      (Set.Icc a b ×ˢ (Set.univ : Set (Matrix n n ℝ))) :=
    continuous_snd.continuousOn
  have h2 : ContinuousOn (fun p : ℝ × Matrix n n ℝ ↦ A p.1)
      (Set.Icc a b ×ˢ (Set.univ : Set (Matrix n n ℝ))) :=
    hA.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  exact h1.mul h2

private lemma exists_local_leftInvariantFlow {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ t₁ : ℝ} (ha : a ≤ t₀) (ht : t₀ ≤ t₁) (hb : t₁ ≤ b)
    (hA : ContinuousOn A (Set.Icc a b)) {M : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ s ∈ Set.Icc a b, ‖A s‖ ≤ M) (x₀ : Matrix n n ℝ) (hx₀ : ‖x₀‖ ≤ R)
    (hstep : (2 * R + 1) * (M : ℝ) * (t₁ - t₀) ≤ R + 1) :
    ∃ h : ℝ → Matrix n n ℝ,
      h t₀ = x₀ ∧ ContinuousOn h (Set.Icc t₀ t₁) ∧
      ∀ s ∈ Set.Icc t₀ t₁, h s = ODE.picard (fun u X ↦ X * A u) t₀ x₀ h s := by
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ≥0, (a' : ℝ) = R + 1 := ⟨⟨R + 1, by linarith⟩, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ≥0, (L' : ℝ) = (2 * R + 1) * (M : ℝ) :=
    ⟨⟨(2 * R + 1) * (M : ℝ), mul_nonneg (by linarith) M.2⟩, rfl⟩
  let f : ℝ → Matrix n n ℝ → Matrix n n ℝ := fun u X ↦ X * A u
  have hpl : IsPicardLindelof f ⟨t₀, Set.left_mem_Icc.mpr ht⟩ x₀ a' 0 L' M := {
    lipschitzOnWith := fun s hs ↦ LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ by
      have hs_ab : s ∈ Set.Icc a b := ⟨ha.trans hs.1, hs.2.trans hb⟩
      rw [dist_eq_norm, dist_eq_norm, ← sub_mul, mul_comm (M : ℝ)]
      exact (norm_mul_le (X - Y) (A s)).trans
        (mul_le_mul_of_nonneg_left (hM s hs_ab) (norm_nonneg _))
    continuousOn := fun X _ ↦ continuousOn_const.mul
      (hA.mono (Set.Icc_subset_Icc ha hb))
    norm_le := fun s hs X hX ↦ by
      have hs_ab : s ∈ Set.Icc a b := ⟨ha.trans hs.1, hs.2.trans hb⟩
      have hX_norm : ‖X‖ ≤ 2 * R + 1 := by
        have h1 : ‖X - x₀‖ ≤ R + 1 := by
          simpa [ha', Metric.mem_closedBall, dist_eq_norm] using hX
        calc ‖X‖ = ‖(X - x₀) + x₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖X - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ (R + 1) + R := add_le_add h1 hx₀
          _ = 2 * R + 1 := by ring
      rw [hL']
      exact (norm_mul_le X (A s)).trans
        (mul_le_mul hX_norm (hM s hs_ab) (norm_nonneg _) (by linarith))
    mul_max_le := by
      have hmax : max (t₁ - t₀) (t₀ - t₀) = t₁ - t₀ := by
        rw [sub_self]
        exact max_eq_left (sub_nonneg.mpr ht)
      rw [hmax, hL', ha', NNReal.coe_zero, sub_zero]
      exact hstep }
  obtain ⟨h, hh_init, hh_deriv⟩ :=
    IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt hpl
      (Metric.mem_closedBall_self le_rfl)
  refine ⟨h, hh_init, HasDerivWithinAt.continuousOn hh_deriv, fun s hs ↦ ?_⟩
  have hu : Set.uIcc t₀ s = Set.Icc t₀ s := Set.uIcc_of_le hs.1
  have hsub : Set.Icc t₀ s ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc_right hs.2
  have hprod : Set.uIcc t₀ s ×ˢ (Set.univ : Set (Matrix n n ℝ)) ⊆
      Set.Icc a b ×ˢ (Set.univ : Set (Matrix n n ℝ)) :=
    Set.prod_mono_left (hu ▸ hsub.trans (Set.Icc_subset_Icc ha hb))
  have hpic := ODE.picard_eq_of_hasDerivAt (f := f) (t₀ := t₀) (t := s)
    (u := (Set.univ : Set (Matrix n n ℝ)))
    ((continuousOn_uncurry_mul_right hA).mono hprod)
    (fun s' hs' ↦ (hh_deriv s' (hsub (hu ▸ hs'))).mono (hu ▸ hsub))
    (Set.mapsTo_univ _ _)
  rw [hh_init] at hpic
  exact hpic.symm

private lemma glue_picard_leftInvariantFlow {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a t₀ t₁ : ℝ} (hat₀ : a ≤ t₀) (ht₀₁ : t₀ ≤ t₁)
    (hA : ContinuousOn A (Set.Icc a t₁)) {g₀ : Matrix n n ℝ}
    {g₁ g₂ : ℝ → Matrix n n ℝ}
    (hg₁_init : g₁ a = g₀) (hg₁_cont : ContinuousOn g₁ (Set.Icc a t₀))
    (hg₁_eq : ∀ s ∈ Set.Icc a t₀, g₁ s = ODE.picard (fun u X ↦ X * A u) a g₀ g₁ s)
    (hg₂_init : g₂ t₀ = g₁ t₀) (hg₂_cont : ContinuousOn g₂ (Set.Icc t₀ t₁))
    (hg₂_eq : ∀ s ∈ Set.Icc t₀ t₁, g₂ s = ODE.picard (fun u X ↦ X * A u) t₀ (g₁ t₀) g₂ s) :
    ∃ g : ℝ → Matrix n n ℝ,
      g a = g₀ ∧ ContinuousOn g (Set.Icc a t₁) ∧
      ∀ s ∈ Set.Icc a t₁, g s = ODE.picard (fun u X ↦ X * A u) a g₀ g s := by
  let g : ℝ → Matrix n n ℝ := fun s ↦ if s ≤ t₀ then g₁ s else g₂ s
  have hg_left : Set.EqOn g g₁ (Set.Icc a t₀) :=
    fun s hs ↦ by simp [g, hs.2]
  have hg_right : Set.EqOn g g₂ (Set.Icc t₀ t₁) := by
    intro s hs
    dsimp [g]
    split_ifs with h
    · rw [le_antisymm h hs.1, hg₂_init]
    · rfl
  have hg_cont : ContinuousOn g (Set.Icc a t₁) := by
    rw [← Set.Icc_union_Icc_eq_Icc hat₀ ht₀₁]
    exact ContinuousOn.union_of_isClosed (hg₁_cont.congr hg_left) (hg₂_cont.congr hg_right)
      isClosed_Icc isClosed_Icc
  have hint : ∀ u v : ℝ, u ∈ Set.Icc a t₁ → v ∈ Set.Icc a t₁ →
      IntervalIntegrable (fun τ ↦ g τ * A τ) MeasureTheory.volume u v := by
    intro u v hu hv
    exact ((hg_cont.mul hA).mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  refine ⟨g, (hg_left ⟨le_rfl, hat₀⟩).trans hg₁_init, hg_cont, fun s hs ↦ ?_⟩
  rcases le_or_gt s t₀ with hle | hgt
  · have hgs : g s = g₁ s := by simp [g, hle]
    rw [hgs, hg₁_eq s ⟨hs.1, hle⟩, ODE.picard_apply, ODE.picard_apply]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hτ
    rw [hg_left ⟨hτ.1, hτ.2.trans hle⟩]
  · have hgs : g s = g₂ s := by
      dsimp [g]
      split_ifs with h
      · exact absurd h (not_le.mpr hgt)
      · rfl
    rw [hgs, hg₂_eq s ⟨hgt.le, hs.2⟩, ODE.picard_apply,
      hg₁_eq t₀ ⟨hat₀, le_rfl⟩, ODE.picard_apply, ODE.picard_apply, add_assoc]
    congr 1
    have hi1 : ∫ τ in a..t₀, g₁ τ * A τ = ∫ τ in a..t₀, g τ * A τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hat₀] at hτ
      rw [hg_left hτ]
    have hi2 : ∫ τ in t₀..s, g₂ τ * A τ = ∫ τ in t₀..s, g τ * A τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hgt.le] at hτ
      rw [hg_right ⟨hτ.1, hτ.2.trans hs.2⟩]
    rw [hi1, hi2]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint a t₀ ⟨le_rfl, hat₀.trans ht₀₁⟩ ⟨hat₀, ht₀₁⟩)
      (hint t₀ s ⟨hat₀, ht₀₁⟩ hs)

private lemma exists_leftInvariantFlow_right {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Set.Icc a b))
    (g₀ : Matrix n n ℝ) :
    ∃ g : ℝ → Matrix n n ℝ,
      g a = g₀ ∧ ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g t * A t) (Set.Icc a b) t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let M : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hM : ∀ t ∈ Set.Icc a b, ‖A t‖ ≤ (M : ℝ) := fun t ht ↦ (hC t ht).trans (le_max_left C 0)
  let R : ℝ := (‖g₀‖ + 1) * Real.exp ((M : ℝ) * (b - a))
  have hR_nn : 0 ≤ R := by positivity
  have hg₀_le_R : ‖g₀‖ ≤ R := by
    have hexp : 1 ≤ Real.exp ((M : ℝ) * (b - a)) :=
      Real.one_le_exp (mul_nonneg M.2 (sub_nonneg.mpr hab))
    calc ‖g₀‖ ≤ ‖g₀‖ + 1 := le_add_of_nonneg_right zero_le_one
      _ = (‖g₀‖ + 1) * 1 := (mul_one _).symm
      _ ≤ R := mul_le_mul_of_nonneg_left hexp (by positivity)
  let δ : ℝ := (R + 1) / ((2 * R + 1) * (M : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hLδ : (2 * R + 1) * (M : ℝ) * δ ≤ R + 1 := by
    have hden : (0 : ℝ) < (2 * R + 1) * (M : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith [show 0 ≤ R + 1 by positivity]
  let tSeq : ℕ → ℝ := fun k ↦ min b (a + k * δ)
  have ht_ge : ∀ k, a ≤ tSeq k := fun k ↦ le_min hab (by nlinarith)
  have ht_le : ∀ k, tSeq k ≤ b := fun k ↦ min_le_left _ _
  have ht_mono : ∀ k, tSeq k ≤ tSeq (k + 1) := fun k ↦
    min_le_min_left b (by push_cast; linarith)
  have ht_step : ∀ k, tSeq (k + 1) - tSeq k ≤ δ := by
    intro k
    dsimp only [tSeq]
    rcases min_cases b (a + k * δ) with ⟨hk, hle⟩ | ⟨hk, _⟩
    · have hle1 : b ≤ a + ((k + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
      rw [hk, min_eq_left hle1, sub_self]
      exact hδ_pos.le
    · rw [hk]
      have hle : min b (a + ((k + 1 : ℕ) : ℝ) * δ) ≤ a + (k + 1 : ℕ) * δ := min_le_right _ _
      push_cast at hle ⊢
      linarith
  let f : ℝ → Matrix n n ℝ → Matrix n n ℝ := fun t X ↦ X * A t
  have hind : ∀ k : ℕ, ∃ g : ℝ → Matrix n n ℝ,
      g a = g₀ ∧ ContinuousOn g (Set.Icc a (tSeq k)) ∧
      (∀ t ∈ Set.Icc a (tSeq k), g t = ODE.picard f a g₀ g t) ∧ ‖g (tSeq k)‖ ≤ R := by
    intro k
    induction k with
    | zero =>
      have ht0 : tSeq 0 = a := by simp [tSeq, hab]
      refine ⟨fun _ ↦ g₀, rfl, continuousOn_const, fun t ht ↦ ?_, by simpa [ht0] using hg₀_le_R⟩
      have hta : t = a := le_antisymm (ht0 ▸ ht.2) ht.1
      rw [hta, ODE.picard_apply₀]
    | succ k ih =>
      obtain ⟨gk, hgk_init, hgk_cont, hgk_eq, hgk_bound⟩ := ih
      have hstep_k : (2 * R + 1) * (M : ℝ) * (tSeq (k + 1) - tSeq k) ≤ R + 1 :=
        (mul_le_mul_of_nonneg_left (ht_step k) (by positivity)).trans hLδ
      obtain ⟨h, hh_init, hh_cont, hh_eq⟩ := exists_local_leftInvariantFlow
        (ht_ge k) (ht_mono k) (ht_le (k + 1)) hA hR_nn hM (gk (tSeq k)) hgk_bound hstep_k
      obtain ⟨g, hg_init, hg_cont, hg_eq⟩ := glue_picard_leftInvariantFlow
        (ht_ge k) (ht_mono k) (hA.mono (Set.Icc_subset_Icc_right (ht_le (k + 1))))
        hgk_init hgk_cont hgk_eq hh_init hh_cont hh_eq
      have hg_deriv : ∀ t ∈ Set.Icc a (tSeq (k + 1)),
          HasDerivWithinAt g (g t * A t) (Set.Icc a (tSeq (k + 1))) t := by
        intro t ht
        have hpic := ODE.hasDerivWithinAt_picard_Icc (f := f)
          (Set.left_mem_Icc.mpr ((ht_ge k).trans (ht_mono k)))
          ((continuousOn_uncurry_mul_right hA).mono
            (Set.prod_mono_left (Set.Icc_subset_Icc_right (ht_le (k + 1)))))
          hg_cont (fun _ _ ↦ Set.mem_univ _) g₀ ht
        exact hpic.congr hg_eq (hg_eq t ht)
      have hg_bound : ‖g (tSeq (k + 1))‖ ≤ R := by
        have hgr := norm_le_gronwallBound_Icc g (fun s ↦ g s * A s)
          ⟨le_rfl, (ht_ge k).trans (ht_mono k)⟩ hg_deriv
          (by rw [hg_init])
          (fun s hs ↦ by
            rw [add_zero, mul_comm (M : ℝ)]
            exact (norm_mul_le (g s) (A s)).trans (mul_le_mul_of_nonneg_left
              (hM s ⟨hs.1, hs.2.trans (ht_le (k + 1))⟩) (norm_nonneg _)))
          ⟨(ht_ge k).trans (ht_mono k), le_rfl⟩
        rw [gronwallBound_ε0, abs_of_nonneg (sub_nonneg.mpr ((ht_ge k).trans (ht_mono k)))] at hgr
        have hexp : Real.exp ((M : ℝ) * (tSeq (k + 1) - a)) ≤ Real.exp ((M : ℝ) * (b - a)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (ht_le (k + 1)) a) M.2)
        calc ‖g (tSeq (k + 1))‖ ≤ ‖g₀‖ * Real.exp ((M : ℝ) * (tSeq (k + 1) - a)) := hgr
          _ ≤ (‖g₀‖ + 1) * Real.exp ((M : ℝ) * (b - a)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hexp (Real.exp_pos _).le (by positivity)
      exact ⟨g, hg_init, hg_cont, hg_eq, hg_bound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have htN : tSeq N = b := by
    refine le_antisymm (ht_le N) (le_min le_rfl ?_)
    have hlt : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  obtain ⟨g, hga, hg_cont, hg_eq, _⟩ := hind N
  rw [htN] at hg_cont hg_eq
  refine ⟨g, hga, fun t ht ↦ ?_⟩
  have hpic := ODE.hasDerivWithinAt_picard_Icc (f := f) (Set.left_mem_Icc.mpr hab)
    (continuousOn_uncurry_mul_right hA)
    hg_cont (fun _ _ ↦ Set.mem_univ _) g₀ ht
  exact hpic.congr hg_eq (hg_eq t ht)

private lemma exists_leftInvariantFlow_left {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a t₀ : ℝ} (hat₀ : a ≤ t₀) (hA : ContinuousOn A (Set.Icc a t₀))
    (g₀ : Matrix n n ℝ) :
    ∃ g : ℝ → Matrix n n ℝ,
      g t₀ = g₀ ∧ ∀ t ∈ Set.Icc a t₀, HasDerivWithinAt g (g t * A t) (Set.Icc a t₀) t := by
  let B : ℝ → Matrix n n ℝ := fun s ↦ -A (-s)
  have hmaps₁ : Set.MapsTo Neg.neg (Set.Icc (-t₀) (-a)) (Set.Icc a t₀) :=
    fun s hs ↦ ⟨le_neg.mpr hs.2, neg_le.mpr hs.1⟩
  have hB : ContinuousOn B (Set.Icc (-t₀) (-a)) := (hA.comp continuousOn_neg hmaps₁).neg
  obtain ⟨h, hh₀, hh_deriv⟩ := exists_leftInvariantFlow_right (neg_le_neg hat₀) hB g₀
  refine ⟨fun t ↦ h (-t), by simpa using hh₀, fun t ht ↦ ?_⟩
  have hmaps₂ : Set.MapsTo Neg.neg (Set.Icc a t₀) (Set.Icc (-t₀) (-a)) :=
    fun s hs ↦ ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  have hcomp := (hh_deriv (-t) (hmaps₂ ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps₂
  simpa [B, Function.comp_def] using hcomp

private lemma hasDerivWithinAt_piecewise_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f' : ℝ → E} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hfc : f₁ c = f₂ c)
    (h₁ : ∀ t ∈ Set.Icc a c, HasDerivWithinAt f₁ (f' t) (Set.Icc a c) t)
    (h₂ : ∀ t ∈ Set.Icc c b, HasDerivWithinAt f₂ (f' t) (Set.Icc c b) t) :
    ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun s ↦ if s ≤ c then f₁ s else f₂ s) (f' t)
      (Set.Icc a b) t := by
  let f : ℝ → E := fun s ↦ if s ≤ c then f₁ s else f₂ s
  have hf_left : ∀ s ∈ Set.Icc a c, f s = f₁ s :=
    fun s hs ↦ by simp [f, hs.2]
  have hf_right : ∀ s ∈ Set.Icc c b, f s = f₂ s := by
    intro s hs
    dsimp [f]
    split_ifs with h
    · rw [le_antisymm h hs.1, hfc]
    · rfl
  have hfc_left : HasDerivWithinAt f (f' c) (Set.Icc a c) c :=
    (h₁ c ⟨hac, le_rfl⟩).congr hf_left (hf_left c ⟨hac, le_rfl⟩)
  have hfc_right : HasDerivWithinAt f (f' c) (Set.Icc c b) c :=
    (h₂ c ⟨le_rfl, hcb⟩).congr hf_right (hf_right c ⟨le_rfl, hcb⟩)
  intro t ht
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · have hmem : Set.Icc a c ∈ nhdsWithin t (Set.Icc a b) := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Icc a b) (Iio_mem_nhds hlt)) ?_
      intro s hs
      exact ⟨hs.1.1, hs.2.le⟩
    exact ((h₁ t ⟨ht.1, hlt.le⟩).congr hf_left
      (hf_left t ⟨ht.1, hlt.le⟩)).mono_of_mem_nhdsWithin hmem
  · rw [← Set.Icc_union_Icc_eq_Icc hac hcb]
    exact hfc_left.union hfc_right
  · have hmem : Set.Icc c b ∈ nhdsWithin t (Set.Icc a b) := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Icc a b) (Ioi_mem_nhds hgt)) ?_
      intro s hs
      exact ⟨hs.2.le, hs.1.2⟩
    exact ((h₂ t ⟨hgt.le, ht.2⟩).congr hf_right
      (hf_right t ⟨hgt.le, ht.2⟩)).mono_of_mem_nhdsWithin hmem

private lemma exists_leftInvariantFlow_aux {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) (g₀ : Matrix n n ℝ) :
    ∃ g : ℝ → Matrix n n ℝ,
      g t₀ = g₀ ∧ ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g t * A t) (Set.Icc a b) t := by
  obtain ⟨g₁, hg₁_init, hg₁_deriv⟩ :=
    exists_leftInvariantFlow_left ht₀.1 (hA.mono (Set.Icc_subset_Icc_right ht₀.2)) g₀
  obtain ⟨g₂, hg₂_init, hg₂_deriv⟩ :=
    exists_leftInvariantFlow_right ht₀.2 (hA.mono (Set.Icc_subset_Icc_left ht₀.1)) g₀
  let g : ℝ → Matrix n n ℝ := fun t ↦ if t ≤ t₀ then g₁ t else g₂ t
  refine ⟨g, by simp [g, hg₁_init], ?_⟩
  have hg₁' : ∀ t ∈ Set.Icc a t₀, HasDerivWithinAt g₁ (g t * A t) (Set.Icc a t₀) t :=
    fun t ht ↦ (hg₁_deriv t ht).congr_deriv (by simp [g, ht.2])
  have hg₂' : ∀ t ∈ Set.Icc t₀ b, HasDerivWithinAt g₂ (g t * A t) (Set.Icc t₀ b) t := by
    intro t ht
    refine (hg₂_deriv t ht).congr_deriv ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [g, hg₁_init, hg₂_init]
    · simp [g, not_le.mpr hlt]
  exact hasDerivWithinAt_piecewise_Icc ht₀.1 ht₀.2 (hg₁_init.trans hg₂_init.symm) hg₁' hg₂'

end PicardSubintervals

/-- **Existence of solutions to time-varying left-invariant matrix ODEs**:
for any compact interval `[a, b]`, base time `t₀ ∈ [a, b]`, continuous generator
`A : ℝ → Matrix n n ℝ`, and initial matrix `g₀`, there exists a curve `g` on `[a, b]`
satisfying `g t₀ = g₀` and `g'(t) = g(t) * A(t)` within `[a, b]`. -/
theorem exists_leftInvariantFlow {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) (g₀ : Matrix n n ℝ) :
    ∃ g : ℝ → Matrix n n ℝ,
      g t₀ = g₀ ∧ ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g t * A t) (Set.Icc a b) t := by
  obtain ⟨g, hg₀, hg_deriv⟩ := exists_leftInvariantFlow_aux ht₀ hA g₀
  exact ⟨g, hg₀, fun t ht ↦ (hasDerivWithinAt_linftyOp_iff _ _ _ _).mp (hg_deriv t ht)⟩

/-- Time-varying left-invariant flow `leftInvariantFlow A a b t₀ g₀ t` solving
$\dot{g}(t) = g(t) A(t)$ on `[a, b]` with initial condition $g(t_0) = g_0$. -/
noncomputable def leftInvariantFlow {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℝ) (a b t₀ : ℝ) (g₀ : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  @dite _ (∃ g : ℝ → Matrix n n ℝ,
      g t₀ = g₀ ∧ ∀ s ∈ Set.Icc a b, HasDerivWithinAt g (g s * A s) (Set.Icc a b) s)
    (Classical.dec _) (fun h ↦ Classical.choose h t) (fun _ ↦ g₀)

/-- Defining formula for `Matrix.leftInvariantFlow`. -/
theorem leftInvariantFlow_def {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℝ) (a b t₀ : ℝ) (g₀ : Matrix n n ℝ) (t : ℝ) :
    leftInvariantFlow A a b t₀ g₀ t =
      @dite _ (∃ g : ℝ → Matrix n n ℝ,
          g t₀ = g₀ ∧ ∀ s ∈ Set.Icc a b, HasDerivWithinAt g (g s * A s) (Set.Icc a b) s)
        (Classical.dec _) (fun h ↦ Classical.choose h t) (fun _ ↦ g₀) := (rfl)

/-- At the base time `t₀`, `leftInvariantFlow A a b t₀ g₀` evaluates to `g₀`. -/
@[simp, grind =]
theorem leftInvariantFlow_init {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℝ) (a b t₀ : ℝ) (g₀ : Matrix n n ℝ) :
    leftInvariantFlow A a b t₀ g₀ t₀ = g₀ := by
  rw [leftInvariantFlow_def]
  by_cases h : ∃ g : ℝ → Matrix n n ℝ,
      g t₀ = g₀ ∧ ∀ s ∈ Set.Icc a b, HasDerivWithinAt g (g s * A s) (Set.Icc a b) s
  · rw [dite_eq_left h]
    exact (Classical.choose_spec h).1
  · rw [dite_eq_right h]

/-- The flow `leftInvariantFlow A a b t₀ g₀` solves $\dot{g}(t) = g(t) A(t)$ within `[a, b]`. -/
theorem hasDerivWithinAt_leftInvariantFlow {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) (g₀ : Matrix n n ℝ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (leftInvariantFlow A a b t₀ g₀)
      (leftInvariantFlow A a b t₀ g₀ t * A t) (Set.Icc a b) t := by
  have hex := exists_leftInvariantFlow ht₀ hA g₀
  have hfun : leftInvariantFlow A a b t₀ g₀ = Classical.choose hex := by
    ext s i j
    rw [leftInvariantFlow_def, dite_eq_left hex]
  rw [hfun]
  exact (Classical.choose_spec hex).2 t ht

/-- The flow `leftInvariantFlow A a b t₀ g₀` is continuous on `[a, b]`. -/
theorem continuousOn_leftInvariantFlow {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) (g₀ : Matrix n n ℝ) :
    ContinuousOn (leftInvariantFlow A a b t₀ g₀) (Set.Icc a b) :=
  open scoped Matrix.Norms.Operator in
  HasDerivWithinAt.continuousOn fun _ ht ↦
    (hasDerivWithinAt_linftyOp_iff _ _ _ _).mpr (hasDerivWithinAt_leftInvariantFlow ht₀ hA g₀ ht)

section BilinUnique

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma eqOn_of_hasDerivWithinAt_bilin {n : Type*} [Fintype n]
    (B₁ B₂ : ℝ → Matrix n n ℝ) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hB₁ : ContinuousOn B₁ (Set.Icc a b)) (hB₂ : ContinuousOn B₂ (Set.Icc a b))
    {Z₁ Z₂ : ℝ → Matrix n n ℝ}
    (hZ₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Z₁ (B₁ t * Z₁ t + Z₁ t * B₂ t) (Set.Icc a b) t)
    (hZ₂ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Z₂ (B₁ t * Z₂ t + Z₂ t * B₂ t) (Set.Icc a b) t)
    (heq : Z₁ t₀ = Z₂ t₀) :
    Set.EqOn Z₁ Z₂ (Set.Icc a b) := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hB₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hB₂
  let K : ℝ≥0 := ⟨max (C₁ + C₂) 0, le_max_right _ _⟩
  let v : ℝ → Matrix n n ℝ → Matrix n n ℝ := fun t Z ↦ B₁ t * Z + Z * B₂ t
  have hv : ∀ t ∈ Set.Icc a b, LipschitzOnWith K (v t) Set.univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : v t X - v t Y = B₁ t * (X - Y) + (X - Y) * B₂ t := by
      simp only [v, mul_sub, sub_mul]
      abel
    rw [hsub]
    calc ‖B₁ t * (X - Y) + (X - Y) * B₂ t‖
        ≤ ‖B₁ t * (X - Y)‖ + ‖(X - Y) * B₂ t‖ := norm_add_le _ _
      _ ≤ ‖B₁ t‖ * ‖X - Y‖ + ‖X - Y‖ * ‖B₂ t‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (‖B₁ t‖ + ‖B₂ t‖) * ‖X - Y‖ := by ring
      _ ≤ (C₁ + C₂) * ‖X - Y‖ :=
        mul_le_mul_of_nonneg_right (add_le_add (hC₁ t ht) (hC₂ t ht)) (norm_nonneg _)
      _ ≤ (K : ℝ) * ‖X - Y‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hc₁ := HasDerivWithinAt.continuousOn hZ₁
  have hc₂ := HasDerivWithinAt.continuousOn hZ₂
  rw [← Set.Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  refine Set.EqOn.union ?_ ?_
  · exact ODE_solution_unique_of_mem_Icc_left
      (fun t ht ↦ hv t ⟨ht.1.le, ht.2.trans ht₀.2⟩)
      (hc₁.mono (Set.Icc_subset_Icc_right ht₀.2))
      (fun t ht ↦ hasDerivWithinAt_Iic_of_Icc ⟨ht.1, ht.2.trans ht₀.2⟩
        (hZ₁ t ⟨ht.1.le, ht.2.trans ht₀.2⟩))
      (fun _ _ ↦ Set.mem_univ _)
      (hc₂.mono (Set.Icc_subset_Icc_right ht₀.2))
      (fun t ht ↦ hasDerivWithinAt_Iic_of_Icc ⟨ht.1, ht.2.trans ht₀.2⟩
        (hZ₂ t ⟨ht.1.le, ht.2.trans ht₀.2⟩))
      (fun _ _ ↦ Set.mem_univ _)
      heq
  · exact ODE_solution_unique_of_mem_Icc_right
      (fun t ht ↦ hv t ⟨ht₀.1.trans ht.1, ht.2.le⟩)
      (hc₁.mono (Set.Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ⟨ht₀.1.trans ht.1, ht.2⟩
        (hZ₁ t ⟨ht₀.1.trans ht.1, ht.2.le⟩))
      (fun _ _ ↦ Set.mem_univ _)
      (hc₂.mono (Set.Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ⟨ht₀.1.trans ht.1, ht.2⟩
        (hZ₂ t ⟨ht₀.1.trans ht.1, ht.2.le⟩))
      (fun _ _ ↦ Set.mem_univ _)
      heq

end BilinUnique

/-- **Global uniqueness on compact intervals**: any curve `g` satisfying `g t₀ = g₀` and
`g'(t) = g(t) * A(t)` on `[a, b]` agrees with `leftInvariantFlow A a b t₀ g₀` on `[a, b]`. -/
theorem eq_leftInvariantFlow_of_hasDerivWithinAt {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) {g : ℝ → Matrix n n ℝ} {g₀ : Matrix n n ℝ}
    (hg₀ : g t₀ = g₀)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g t * A t) (Set.Icc a b) t) :
    Set.EqOn g (leftInvariantFlow A a b t₀ g₀) (Set.Icc a b) := by
  refine eqOn_of_hasDerivWithinAt_bilin 0 A ht₀ continuous_zero.continuousOn hA ?_ ?_
    (hg₀.trans (leftInvariantFlow_init A a b t₀ g₀).symm)
  · intro t ht
    refine (hasDerivWithinAt_linftyOp_iff _ _ _ _).mpr ?_
    simpa only [Pi.zero_apply, zero_mul, zero_add] using hg t ht
  · intro t ht
    refine (hasDerivWithinAt_linftyOp_iff _ _ _ _).mpr ?_
    simpa only [Pi.zero_apply, zero_mul, zero_add] using
      hasDerivWithinAt_leftInvariantFlow ht₀ hA g₀ ht

/-- Left-initial-value multiplicativity of `leftInvariantFlow`:
`leftInvariantFlow A a b t₀ (h₀ * g₀) t = h₀ * leftInvariantFlow A a b t₀ g₀ t` on `[a, b]`. -/
theorem leftInvariantFlow_left_mul {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) (h₀ g₀ : Matrix n n ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    leftInvariantFlow A a b t₀ (h₀ * g₀) t = h₀ * leftInvariantFlow A a b t₀ g₀ t := by
  have hderiv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ h₀ * leftInvariantFlow A a b t₀ g₀ u)
        ((h₀ * leftInvariantFlow A a b t₀ g₀ s) * A s) (Set.Icc a b) s := by
    intro s hs
    simpa only [mul_assoc] using
      hasDerivWithinAt_const_matrix_mul h₀ (hasDerivWithinAt_leftInvariantFlow ht₀ hA g₀ hs)
  have heq := eq_leftInvariantFlow_of_hasDerivWithinAt ht₀ hA
    (by rw [leftInvariantFlow_init]) hderiv ht
  exact heq.symm

/-- Linear dependence of `leftInvariantFlow` on its initial value:
`leftInvariantFlow A a b t₀ g₀ t = g₀ * leftInvariantFlow A a b t₀ 1 t` on `[a, b]`. -/
theorem leftInvariantFlow_eq_mul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) (g₀ : Matrix n n ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    leftInvariantFlow A a b t₀ g₀ t = g₀ * leftInvariantFlow A a b t₀ 1 t := by
  simpa using leftInvariantFlow_left_mul ht₀ hA g₀ 1 ht

/-- Continuity of `leftInvariantFlow A a b t₀ g₀ t` in the initial condition `g₀`. -/
theorem continuous_leftInvariantFlow_init {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Continuous (fun g₀ : Matrix n n ℝ ↦ leftInvariantFlow A a b t₀ g₀ t) := by
  classical
  have hfun : (fun g₀ : Matrix n n ℝ ↦ leftInvariantFlow A a b t₀ g₀ t) =
      fun g₀ ↦ g₀ * leftInvariantFlow A a b t₀ 1 t :=
    funext fun g₀ ↦ leftInvariantFlow_eq_mul_one ht₀ hA g₀ ht
  rw [hfun]
  exact continuous_id.mul continuous_const

/-- Borel measurability of `leftInvariantFlow A a b t₀ g₀ t` in the initial condition `g₀`. -/
theorem measurable_leftInvariantFlow_init {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Measurable (fun g₀ : Matrix n n ℝ ↦ leftInvariantFlow A a b t₀ g₀ t) := by
  classical
  have hfun : (fun g₀ : Matrix n n ℝ ↦ leftInvariantFlow A a b t₀ g₀ t) =
      fun g₀ ↦ g₀ * leftInvariantFlow A a b t₀ 1 t :=
    funext fun g₀ ↦ leftInvariantFlow_eq_mul_one ht₀ hA g₀ ht
  rw [hfun, Matrix.measurable_iff]
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (Matrix.measurable_apply (i := i) (j := k)).mul_const _

section NormBounds

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Exponential norm growth bound along `leftInvariantFlow`:
if `‖A(s)‖ ≤ M` on `[a, b]`, then
`‖leftInvariantFlow A a b t₀ g₀ t‖ ≤ ‖g₀‖ * exp (M * |t - t₀|)`. -/
theorem norm_leftInvariantFlow_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b)) (g₀ : Matrix n n ℝ) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc a b, ‖A s‖ ≤ M) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖leftInvariantFlow A a b t₀ g₀ t‖ ≤ ‖g₀‖ * Real.exp (M * |t - t₀|) := by
  have hgr := norm_le_gronwallBound_Icc (leftInvariantFlow A a b t₀ g₀)
    (fun s ↦ leftInvariantFlow A a b t₀ g₀ s * A s) ht₀
    (fun s hs ↦ (hasDerivWithinAt_linftyOp_iff _ _ _ _).mpr
      (hasDerivWithinAt_leftInvariantFlow ht₀ hA g₀ hs))
    (by rw [leftInvariantFlow_init])
    (fun s hs ↦ by
      rw [add_zero, mul_comm M]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg _)))
    ht
  rwa [gronwallBound_ε0] at hgr

/-- **Uniform Grönwall stability of `leftInvariantFlow`**:
if `‖g₀₁ - g₀₂‖ ≤ δ`, `‖A₁(s)‖ ≤ M`, `‖g₂(s)‖ ≤ R₂`, and `‖A₁(s) - A₂(s)‖ ≤ ε` on `[a, b]`,
then `‖g₁(t) - g₂(t)‖ ≤ gronwallBound δ M (R₂ * ε) |t - t₀|` for all `t ∈ [a, b]`. -/
theorem norm_leftInvariantFlow_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA₁ : ContinuousOn A₁ (Set.Icc a b)) (hA₂ : ContinuousOn A₂ (Set.Icc a b))
    (g₀₁ g₀₂ : Matrix n n ℝ) {δ M R₂ ε : ℝ}
    (hδ : ‖g₀₁ - g₀₂‖ ≤ δ)
    (hM : ∀ s ∈ Set.Icc a b, ‖A₁ s‖ ≤ M)
    (hR₂ : ∀ s ∈ Set.Icc a b, ‖leftInvariantFlow A₂ a b t₀ g₀₂ s‖ ≤ R₂)
    (hε : ∀ s ∈ Set.Icc a b, ‖A₁ s - A₂ s‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖leftInvariantFlow A₁ a b t₀ g₀₁ t - leftInvariantFlow A₂ a b t₀ g₀₂ t‖ ≤
      gronwallBound δ M (R₂ * ε) |t - t₀| := by
  let g₁ := leftInvariantFlow A₁ a b t₀ g₀₁
  let g₂ := leftInvariantFlow A₂ a b t₀ g₀₂
  refine norm_le_gronwallBound_Icc (fun s ↦ g₁ s - g₂ s)
    (fun s ↦ g₁ s * A₁ s - g₂ s * A₂ s) ht₀
    (fun s hs ↦ ((hasDerivWithinAt_linftyOp_iff _ _ _ _).mpr
      (hasDerivWithinAt_leftInvariantFlow ht₀ hA₁ g₀₁ hs)).sub
      ((hasDerivWithinAt_linftyOp_iff _ _ _ _).mpr
        (hasDerivWithinAt_leftInvariantFlow ht₀ hA₂ g₀₂ hs)))
    (by simpa [g₁, g₂] using hδ)
    (fun s hs ↦ ?_) ht
  have hsplit : g₁ s * A₁ s - g₂ s * A₂ s =
      (g₁ s - g₂ s) * A₁ s + g₂ s * (A₁ s - A₂ s) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [hsplit]
  have h1 : ‖(g₁ s - g₂ s) * A₁ s‖ ≤ M * ‖g₁ s - g₂ s‖ := by
    rw [mul_comm M]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg _))
  have h2 : ‖g₂ s * (A₁ s - A₂ s)‖ ≤ R₂ * ε := by
    have hR2_nn : 0 ≤ R₂ := (norm_nonneg (g₂ s)).trans (hR₂ s hs)
    exact (norm_mul_le _ _).trans (mul_le_mul (hR₂ s hs) (hε s hs) (norm_nonneg _) hR2_nn)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma continuous_leftInvariantFlow_of_continuousMap_aux {n : Type*} [Fintype n]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Continuous (fun p : Matrix n n ℝ × C(Set.Icc a b, Matrix n n ℝ) ↦
      leftInvariantFlow (fun s ↦ p.2 (Set.projIcc a b (le_trans ht₀.1 ht₀.2) s))
        a b t₀ p.1 t) := by
  classical
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let extA : C(Set.Icc a b, Matrix n n ℝ) → ℝ → Matrix n n ℝ :=
    fun A s ↦ A (Set.projIcc a b (le_trans ht₀.1 ht₀.2) s)
  have hextA : ∀ A, ContinuousOn (extA A) (Set.Icc a b) :=
    fun A ↦ (A.continuous.comp continuous_projIcc).continuousOn
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀₀, A₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let M : ℝ := ‖A₀‖ + 1
  let R : ℝ := (‖g₀₀‖ + 1) * Real.exp (M * (b - a))
  have hM₀ : ∀ s ∈ Set.Icc a b, ‖extA A₀ s‖ ≤ ‖A₀‖ := by
    intro s hs
    simp only [extA, Set.projIcc_of_mem (le_trans ht₀.1 ht₀.2) hs]
    exact ContinuousMap.norm_coe_le_norm A₀ ⟨s, hs⟩
  have h_ev : ∀ᶠ p : Matrix n n ℝ × C(Set.Icc a b, Matrix n n ℝ) in nhds (g₀₀, A₀),
      ‖leftInvariantFlow (extA p.2) a b t₀ p.1 t -
        leftInvariantFlow (extA A₀) a b t₀ g₀₀ t‖ ≤
      gronwallBound (dist g₀₀ p.1) ‖A₀‖ (R * dist A₀ p.2) (b - a) := by
    have hball : Metric.closedBall g₀₀ 1 ×ˢ Metric.closedBall A₀ 1 ∈ nhds (g₀₀, A₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds g₀₀ zero_lt_one)
        (Metric.closedBall_mem_nhds A₀ zero_lt_one)
    refine Filter.eventually_of_mem hball ?_
    rintro ⟨g₀, A⟩ ⟨hg₀, hA⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hg₀ hA
    have hg₀_norm : ‖g₀‖ ≤ ‖g₀₀‖ + 1 := by
      linarith [norm_sub_norm_le g₀ g₀₀]
    have hMA : ∀ s ∈ Set.Icc a b, ‖extA A s‖ ≤ M := by
      intro s hs
      simp only [extA, Set.projIcc_of_mem (le_trans ht₀.1 ht₀.2) hs]
      have h1 : ‖A ⟨s, hs⟩ - A₀ ⟨s, hs⟩‖ ≤ 1 :=
        (ContinuousMap.norm_coe_le_norm (A - A₀) ⟨s, hs⟩).trans hA
      have h2 : ‖A₀ ⟨s, hs⟩‖ ≤ ‖A₀‖ := ContinuousMap.norm_coe_le_norm A₀ ⟨s, hs⟩
      linarith [norm_sub_norm_le (A ⟨s, hs⟩) (A₀ ⟨s, hs⟩)]
    have hR : ∀ s ∈ Set.Icc a b, ‖leftInvariantFlow (extA A) a b t₀ g₀ s‖ ≤ R := by
      intro s hs
      have hle := norm_leftInvariantFlow_le ht₀ (hextA A) g₀ hMA hs
      have habs : |s - t₀| ≤ b - a :=
        abs_sub_le_iff.mpr ⟨by linarith [hs.2, ht₀.1], by linarith [ht₀.2, hs.1]⟩
      have hexp : Real.exp (M * |s - t₀|) ≤ Real.exp (M * (b - a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs (by positivity))
      exact hle.trans (mul_le_mul hg₀_norm hexp (Real.exp_pos _).le (by positivity))
    have hdiff : ∀ s ∈ Set.Icc a b, ‖extA A₀ s - extA A s‖ ≤ dist A₀ A := by
      intro s hs
      simp only [extA, Set.projIcc_of_mem (le_trans ht₀.1 ht₀.2) hs]
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := A₀) (g := A) ⟨s, hs⟩
    rw [norm_sub_rev]
    have hsub := norm_leftInvariantFlow_sub_le ht₀ (hextA A₀) (hextA A) g₀₀ g₀
      le_rfl hM₀ hR hdiff ht
    have habs_t : |t - t₀| ≤ b - a :=
      abs_sub_le_iff.mpr ⟨by linarith [ht.2, ht₀.1], by linarith [ht₀.2, ht.1]⟩
    have hmono := gronwallBound_mono (δ := dist g₀₀ g₀) (K := ‖A₀‖) (ε := R * dist A₀ A)
      dist_nonneg (mul_nonneg (by positivity) dist_nonneg) (norm_nonneg A₀) habs_t
    rw [dist_eq_norm] at hmono
    exact hsub.trans hmono
  have htend : Filter.Tendsto
      (fun p : Matrix n n ℝ × C(Set.Icc a b, Matrix n n ℝ) ↦
        gronwallBound (dist g₀₀ p.1) ‖A₀‖ (R * dist A₀ p.2) (b - a))
      (nhds (g₀₀, A₀)) (nhds 0) := by
    have hcont_gr : Continuous fun q : ℝ × ℝ ↦ gronwallBound q.1 ‖A₀‖ (R * q.2) (b - a) := by
      by_cases hK : (‖A₀‖ : ℝ) = 0
      · simp only [gronwallBound_K0, hK]
        fun_prop
      · simp only [gronwallBound_of_K_ne_0 hK]
        fun_prop
    have hp₁ : Filter.Tendsto
        (fun p : Matrix n n ℝ × C(Set.Icc a b, Matrix n n ℝ) ↦ dist g₀₀ p.1)
        (nhds (g₀₀, A₀)) (nhds 0) := by
      simpa only [dist_self] using
        (tendsto_const_nhds (x := g₀₀)).dist (continuous_fst.tendsto (g₀₀, A₀))
    have hp₂ : Filter.Tendsto
        (fun p : Matrix n n ℝ × C(Set.Icc a b, Matrix n n ℝ) ↦ dist A₀ p.2)
        (nhds (g₀₀, A₀)) (nhds 0) := by
      simpa only [dist_self] using
        (tendsto_const_nhds (x := A₀)).dist (continuous_snd.tendsto (g₀₀, A₀))
    have hp_tend := hp₁.prodMk_nhds hp₂
    have h0 : gronwallBound 0 ‖A₀‖ (R * 0) (b - a) = 0 := by
      rw [mul_zero, gronwallBound_ε0_δ0]
    simpa only [Function.comp_def, h0] using (hcont_gr.tendsto (0, 0)).comp hp_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _)) h_ev

end NormBounds

/-- Joint continuity of `leftInvariantFlow` in
`(g₀, A) ∈ Matrix n n ℝ × C([a, b], Matrix n n ℝ)`. -/
theorem continuous_leftInvariantFlow_of_continuousMap {n : Type*} [Fintype n]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Continuous (fun p : Matrix n n ℝ × C(Set.Icc a b, Matrix n n ℝ) ↦
      leftInvariantFlow (fun s ↦ p.2 (Set.projIcc a b (le_trans ht₀.1 ht₀.2) s))
        a b t₀ p.1 t) :=
  continuous_leftInvariantFlow_of_continuousMap_aux ht₀ ht

/-- Joint Borel measurability of `leftInvariantFlow` in
`(g₀, A) ∈ Matrix n n ℝ × C([a, b], Matrix n n ℝ)`. -/
theorem measurable_leftInvariantFlow_of_continuousMap {n : Type*} [Fintype n]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Measurable (fun p : Matrix n n ℝ × C(Set.Icc a b, Matrix n n ℝ) ↦
      leftInvariantFlow (fun s ↦ p.2 (Set.projIcc a b (le_trans ht₀.1 ht₀.2) s))
        a b t₀ p.1 t) := by
  have : Countable n := Finite.to_countable
  have : SecondCountableTopology (Matrix n n ℝ) :=
    inferInstanceAs (SecondCountableTopology (n → n → ℝ))
  exact (continuous_leftInvariantFlow_of_continuousMap ht₀ ht).measurable

private lemma hasDerivWithinAt_transpose_mul_self {n : Type*} [Fintype n]
    {g : ℝ → Matrix n n ℝ} {g' : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ (g u)ᵀ * g u) (g'ᵀ * g t + (g t)ᵀ * g') s t := by
  let G : ℝ → n → n → ℝ := g
  let G' : n → n → ℝ := g'
  have hG : HasDerivWithinAt G G' s t := hg
  have hij : ∀ i j, HasDerivWithinAt (fun u ↦ g u i j) (g' i j) s t :=
    fun i ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hG i)
  let F : ℝ → n → n → ℝ := fun u ↦ (g u)ᵀ * g u
  let F' : n → n → ℝ := g'ᵀ * g t + (g t)ᵀ * g'
  have hF : HasDerivWithinAt F F' s t := by
    rw [hasDerivWithinAt_pi]
    intro i
    rw [hasDerivWithinAt_pi]
    intro j
    simp only [F, F', Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.sum_add_distrib]
    exact HasDerivWithinAt.fun_sum fun k _ ↦ (hij k i).mul (hij k j)
  exact hF

section SOInvariance

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma leftInvariantFlow_mem_specialOrthogonalGroup_aux {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b))
    {g₀ : Matrix n n ℝ} (hg₀ : g₀ ∈ Matrix.specialOrthogonalGroup n ℝ)
    (hA_so : ∀ s ∈ Set.Icc a b, A s ∈ LieAlgebra.Orthogonal.so n ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    leftInvariantFlow A a b t₀ g₀ t ∈ Matrix.specialOrthogonalGroup n ℝ := by
  let g := leftInvariantFlow A a b t₀ g₀
  let Y : ℝ → Matrix n n ℝ := fun s ↦ (g s)ᵀ * g s
  have hAt : ContinuousOn (fun s ↦ (A s)ᵀ) (Set.Icc a b) :=
    (Continuous.matrix_transpose continuous_id).comp_continuousOn hA
  have hY_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt Y ((A s)ᵀ * Y s + Y s * A s) (Set.Icc a b) s := by
    intro s hs
    have hmul := (hasDerivWithinAt_linftyOp_iff _ _ _ _).mpr
      (hasDerivWithinAt_transpose_mul_self (hasDerivWithinAt_leftInvariantFlow ht₀ hA g₀ hs))
    exact hmul.congr_deriv (by simp only [g, Y, Matrix.transpose_mul, Matrix.mul_assoc])
  have h1_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (fun _ : ℝ ↦ (1 : Matrix n n ℝ))
        ((A s)ᵀ * (1 : Matrix n n ℝ) + (1 : Matrix n n ℝ) * A s) (Set.Icc a b) s := by
    intro s hs
    have hskew : (A s)ᵀ = -A s := (LieAlgebra.Orthogonal.mem_so n ℝ (A s)).mp (hA_so s hs)
    have hzero : (A s)ᵀ * (1 : Matrix n n ℝ) + (1 : Matrix n n ℝ) * A s = 0 := by
      rw [hskew, mul_one, one_mul, neg_add_cancel]
    exact (hasDerivWithinAt_const s (Set.Icc a b) (1 : Matrix n n ℝ)).congr_deriv hzero.symm
  have hY₀ : Y t₀ = 1 := by
    simp only [Y, g, leftInvariantFlow_init]
    exact (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hg₀.1
  have hY_eq : Set.EqOn Y (fun _ ↦ (1 : Matrix n n ℝ)) (Set.Icc a b) :=
    eqOn_of_hasDerivWithinAt_bilin (fun s ↦ (A s)ᵀ) A ht₀ hAt hA hY_deriv h1_deriv hY₀
  have horth : g t ∈ Matrix.orthogonalGroup n ℝ :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mpr (hY_eq ht)
  have hdet_sq : Set.EqOn ((fun s : ℝ ↦ (g s).det) ^ 2) ((fun _ : ℝ ↦ (1 : ℝ)) ^ 2)
      (Set.Icc a b) := by
    intro s hs
    simp only [Pi.pow_apply, one_pow]
    have hs_orth : (g s)ᵀ * g s = 1 := hY_eq hs
    have hdet := congrArg Matrix.det hs_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
    exact hdet
  have hdet_eq : (g t).det = 1 := by
    have hcont_det : ContinuousOn (fun s ↦ (g s).det) (Set.Icc a b) :=
      (Continuous.matrix_det continuous_id).comp_continuousOn
        (continuousOn_leftInvariantFlow ht₀ hA g₀)
    have h1 := isPreconnected_Icc.eq_of_sq_eq hcont_det continuousOn_const hdet_sq
      (fun _ ↦ one_ne_zero) ht₀ (by simp only [g, leftInvariantFlow_init]; exact hg₀.2) ht
    simpa using h1
  exact Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨horth, hdet_eq⟩

end SOInvariance

/-- **$\mathrm{SO}(n)$-invariance of `leftInvariantFlow`**:
if $g_0 \in \mathrm{SO}(n)$ and $A(s) \in \mathfrak{so}(n)$ ($A(s)^\top = -A(s)$) for all
$s \in [a, b]$, then `leftInvariantFlow A a b t₀ g₀ t ∈ Matrix.specialOrthogonalGroup n ℝ`
for all $t \in [a, b]$. -/
theorem leftInvariantFlow_mem_specialOrthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hA : ContinuousOn A (Set.Icc a b))
    {g₀ : Matrix n n ℝ} (hg₀ : g₀ ∈ Matrix.specialOrthogonalGroup n ℝ)
    (hA_so : ∀ s ∈ Set.Icc a b, A s ∈ LieAlgebra.Orthogonal.so n ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    leftInvariantFlow A a b t₀ g₀ t ∈ Matrix.specialOrthogonalGroup n ℝ :=
  leftInvariantFlow_mem_specialOrthogonalGroup_aux ht₀ hA hg₀ hA_so ht

end LeftInvariantFlow

/-! ### 2. $\mathrm{SO}(3)$ adjoint action, hat/vee identities, and Lie Euler integrator -/

section AdjointAndEuler

private lemma hasDerivAt_exp_comp {n : Type*} [Fintype n] [DecidableEq n]
    {φ : ℝ → ℝ} {φ' : ℝ} (C : Matrix n n ℝ) (t : ℝ)
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun u ↦ NormedSpace.exp (φ u • C))
      (NormedSpace.exp (φ t • C) * (φ' • C)) t := by
  have h1 : open scoped Matrix.Norms.Operator in
      HasDerivAt ((fun r : ℝ ↦ NormedSpace.exp (r • C)) ∘ φ)
        (φ' • (NormedSpace.exp (φ t • C) * C)) t :=
    open scoped Matrix.Norms.Operator in
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) C (φ t)).scomp t hφ
  have h2 := open scoped Matrix.Norms.Operator in
    h1.congr_deriv (by rw [← Algebra.mul_smul_comm])
  exact (hasDerivAt_linftyOpRing_iff _ _ _).mp h2

private lemma hasDerivAt_const_matrix_mul {n : Type*} [Fintype n]
    {g : ℝ → Matrix n n ℝ} {g' : Matrix n n ℝ} {t : ℝ}
    (h₀ : Matrix n n ℝ) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ h₀ * g u) (h₀ * g') t := by
  let G : ℝ → n → n → ℝ := g
  let G' : n → n → ℝ := g'
  have hG : HasDerivAt G G' t := hg
  have hij : ∀ i j, HasDerivAt (fun u ↦ g u i j) (g' i j) t :=
    fun i ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hG i)
  let F : ℝ → n → n → ℝ := fun u ↦ h₀ * g u
  let F' : n → n → ℝ := h₀ * g'
  have hF : HasDerivAt F F' t := by
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    intro j
    simp only [F, F', Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ ↦ (hij k j).const_mul (h₀ i k)
  exact hF

private lemma hasDerivWithinAt_exp_comp {n : Type*} [Fintype n] [DecidableEq n]
    {φ : ℝ → ℝ} {φ' : ℝ} (C : Matrix n n ℝ) (s : Set ℝ) (t : ℝ)
    (hφ : HasDerivAt φ φ' t) :
    HasDerivWithinAt (fun u ↦ NormedSpace.exp (φ u • C))
      (NormedSpace.exp (φ t • C) * (φ' • C)) s t := by
  have h := (hasDerivAt_linftyOp_iff _ _ _).mpr (hasDerivAt_exp_comp C t hφ)
  exact (hasDerivWithinAt_linftyOp_iff _ _ _ _).mp
    (open scoped Matrix.Norms.Operator in h.hasDerivWithinAt)

/-- Adjoint action of `R ∈ Matrix (Fin 3) (Fin 3) ℝ` on `ℝ³` under the hat isomorphism
`TauCeti.soThreeEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] so (Fin 3) ℝ`. -/
def soThreeAdjoint (R : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.mulVecLin R

/-- Defining formula for `Matrix.soThreeAdjoint`. -/
theorem soThreeAdjoint_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    soThreeAdjoint R = Matrix.mulVecLin R := (rfl)

/-- Application of `Matrix.soThreeAdjoint` to a vector `u : Fin 3 → ℝ`. -/
@[simp, grind =]
theorem soThreeAdjoint_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    soThreeAdjoint R u = R *ᵥ u := (rfl)

/-- The identity matrix acts trivially via `soThreeAdjoint`. -/
@[simp, grind =]
theorem soThreeAdjoint_one : soThreeAdjoint (1 : Matrix (Fin 3) (Fin 3) ℝ) = LinearMap.id := by
  ext u i
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- `soThreeAdjoint` is multiplicative in `R : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem soThreeAdjoint_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    soThreeAdjoint (R₁ * R₂) = (soThreeAdjoint R₁).comp (soThreeAdjoint R₂) := by
  apply LinearMap.ext
  intro x
  simp [Matrix.mulVec_mulVec]

/-- For `R ∈ SO(3)`, the hat map `TauCeti.soThreeEquiv ℝ` intertwines `soThreeAdjoint R`
with matrix conjugation `R * û * Rᵀ`. -/
theorem soThreeEquiv_soThreeAdjoint {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    (TauCeti.soThreeEquiv ℝ (soThreeAdjoint R u) : Matrix (Fin 3) (Fin 3) ℝ) =
      R * (TauCeti.soThreeEquiv ℝ u : Matrix (Fin 3) (Fin 3) ℝ) * Rᵀ := by
  rw [soThreeAdjoint_apply, TauCeti.coe_soThreeEquiv, TauCeti.coe_soThreeEquiv]
  exact (Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup hR u).symm

/-- Frobenius inner product on $\mathfrak{so}(3)$:
$\mathrm{tr}(\widehat{u}^\top \widehat{v}) = 2 (u \cdot v)$. -/
theorem trace_transpose_soThreeEquiv_mul (u v : Fin 3 → ℝ) :
    Matrix.trace ((TauCeti.soThreeEquiv ℝ u : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      (TauCeti.soThreeEquiv ℝ v : Matrix (Fin 3) (Fin 3) ℝ)) = 2 * dotProduct u v := by
  rw [TauCeti.coe_soThreeEquiv, TauCeti.coe_soThreeEquiv, Matrix.trace_fin_three,
    dotProduct, Fin.sum_univ_three]
  simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply]
  ring

/-- Lie Euler integrator step `lieEulerStep g Δt A = g * exp (Δt • A)` on `Matrix n n ℝ`. -/
noncomputable def lieEulerStep {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix n n ℝ) (Δt : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  g * NormedSpace.exp (Δt • A)

/-- Defining formula for `Matrix.lieEulerStep`. -/
theorem lieEulerStep_def {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix n n ℝ) (Δt : ℝ) (A : Matrix n n ℝ) :
    lieEulerStep g Δt A = g * NormedSpace.exp (Δt • A) := (rfl)

/-- Unfolding lemma for `Matrix.lieEulerStep`. -/
@[simp, grind =]
theorem lieEulerStep_apply {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix n n ℝ) (Δt : ℝ) (A : Matrix n n ℝ) :
    lieEulerStep g Δt A = g * NormedSpace.exp (Δt • A) := (rfl)

/-- Zero-step identity for `Matrix.lieEulerStep`. -/
@[grind =]
theorem lieEulerStep_zero {n : Type*} [Fintype n] [DecidableEq n] (g A : Matrix n n ℝ) :
    lieEulerStep g 0 A = g := by
  simp

/-- **$\mathrm{SO}(n)$-preservation of the Lie Euler step**:
if $g \in \mathrm{SO}(n)$ and $A \in \mathfrak{so}(n)$, then `lieEulerStep g Δt A ∈ SO(n)`. -/
theorem lieEulerStep_mem_specialOrthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {g : Matrix n n ℝ} (hg : g ∈ Matrix.specialOrthogonalGroup n ℝ)
    (Δt : ℝ) {A : Matrix n n ℝ} (hA : A ∈ LieAlgebra.Orthogonal.so n ℝ) :
    lieEulerStep g Δt A ∈ Matrix.specialOrthogonalGroup n ℝ := by
  rw [lieEulerStep_def]
  exact Submonoid.mul_mem _ hg
    (Matrix.exp_mem_specialOrthogonalGroup_of_mem_so (Δt • A)
      ((LieAlgebra.Orthogonal.so n ℝ).smul_mem Δt hA))

/-- Time derivative of the Lie Euler curve `t ↦ lieEulerStep g t A`. -/
theorem hasDerivAt_lieEulerStep {n : Type*} [Fintype n] [DecidableEq n]
    (g A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ lieEulerStep g s A) (lieEulerStep g t A * A) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (NormedSpace.exp (t • A) * A) t := by
    simpa only [id_eq, one_smul] using hasDerivAt_exp_comp A t (hasDerivAt_id t)
  simpa only [lieEulerStep_def, mul_assoc] using hasDerivAt_const_matrix_mul g hexp

end AdjointAndEuler

end Matrix

namespace Quaternion

/-! ### 3. Unit quaternion inverse-multiplication angle bridge -/

open scoped Matrix

/-- For a unit quaternion `q₁` (`normSq q₁ = 1`), the scalar part `(q₁⁻¹ * q₂).re` equals
the Euclidean inner product of `q₁` and `q₂` in `ℝ⁴`. -/
theorem re_inv_mul_eq_dotProduct {q₁ q₂ : ℍ[ℝ]} (h₁ : Quaternion.normSq q₁ = 1) :
    (q₁⁻¹ * q₂).re = dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂) := by
  rw [Quaternion.inv_def, h₁, inv_one, one_smul]
  simp [dotProduct, Fin.sum_univ_four]

/-- For a unit quaternion `q₁` (`normSq q₁ = 1`), the geodesic attitude angle equals
`2 * Real.arccos |(q₁⁻¹ * q₂).re|`. -/
theorem attitudeAngle_eq_two_arccos_abs_re_inv_mul {q₁ q₂ : ℍ[ℝ]}
    (h₁ : Quaternion.normSq q₁ = 1) :
    Quaternion.attitudeAngle q₁ q₂ = 2 * Real.arccos |((q₁⁻¹ * q₂).re)| := by
  rw [Quaternion.attitudeAngle_def, Quaternion.re_inv_mul_eq_dotProduct h₁]

/-- Squared Frobenius distance on $\mathrm{SO}(3)$ in terms of the geodesic attitude angle:
for unit quaternions `q₁, q₂`,
$\mathrm{tr}\bigl((R(q_1)^\top R(q_2) - I)^\top (R(q_1)^\top R(q_2) - I)\bigr) =
4 - 4 \cos \Theta(q_1, q_2)$. -/
theorem frobenius_sq_rotMatrix_sub_eq {q₁ q₂ : ℍ[ℝ]}
    (h₁ : Quaternion.normSq q₁ = 1) (h₂ : Quaternion.normSq q₂ = 1) :
    Matrix.trace (((rotMatrix q₁)ᵀ * rotMatrix q₂ - 1)ᵀ *
        ((rotMatrix q₁)ᵀ * rotMatrix q₂ - 1)) =
      4 - 4 * Real.cos (Quaternion.attitudeAngle q₁ q₂) := by
  set R : Matrix (Fin 3) (Fin 3) ℝ := (rotMatrix q₁)ᵀ * rotMatrix q₂
  have hR_orth : Rᵀ * R = 1 := by
    calc Rᵀ * R
        = (rotMatrix q₂)ᵀ * (rotMatrix q₁ * (rotMatrix q₁)ᵀ) * rotMatrix q₂ := by
          simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (rotMatrix q₂)ᵀ * 1 * rotMatrix q₂ := by
          rw [rotMatrix_mul_transpose_self, h₁, one_pow, one_smul]
      _ = 1 := by
          rw [Matrix.mul_one, rotMatrix_transpose_mul_self, h₂, one_pow, one_smul]
  have hexp : (R - 1)ᵀ * (R - 1) = 1 - Rᵀ - R + 1 := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub, hR_orth,
      one_mul, mul_one]
    abel
  have htr : Matrix.trace ((R - 1)ᵀ * (R - 1)) = 6 - 2 * Matrix.trace R := by
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Matrix.trace_transpose, Fintype.card_fin, Nat.cast_ofNat]
    ring
  rw [htr, ← one_add_two_mul_cos_attitudeAngle h₁ h₂]
  ring

/-- Exponential–axis-angle bridge: for any unit axis `u : Fin 3 → ℝ` (`u ⬝ᵥ u = 1`) and
angle `θ : ℝ`,
`NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ u) = rotMatrix (axisAngle θ u)`. -/
theorem exp_smul_crossProductMatrix_eq_rotMatrix_axisAngle {u : Fin 3 → ℝ}
    (hu : dotProduct u u = 1) (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ u) = rotMatrix (axisAngle θ u) := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  let q : ℝ → Fin 4 → ℝ := fun s ↦ finFourLinearEquiv.symm (axisAngle s u)
  have hq_equiv : ∀ s : ℝ, finFourLinearEquiv (q s) = axisAngle s u :=
    fun s ↦ LinearEquiv.apply_symm_apply finFourLinearEquiv (axisAngle s u)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q
      ((1 / 2 : ℝ) • (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ u)) t := by
    intro t
    have hmul : finFourLinearEquiv (kinematicMatrix (axisAngle t u) *ᵥ u) =
        axisAngle t u * pureOfVec u :=
      finFourLinearEquiv_kinematicMatrix_mulVec (axisAngle t u) u
    have hvec : kinematicMatrix (axisAngle t u) *ᵥ u =
        finFourLinearEquiv.symm (axisAngle t u * pureOfVec u) := by
      rw [← hmul, LinearEquiv.symm_apply_apply]
    rw [hq_equiv, hvec, hasDerivAt_pi]
    intro i
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 : ℝ)⁻¹
    fin_cases i <;> dsimp
    · have h0 : (fun x : ℝ ↦ q x 0) = fun x : ℝ ↦ Real.cos (x / 2) := by
        ext x
        simp [q, finFourLinearEquiv_symm_apply]
      rw [h0]
      have hcos := (Real.hasDerivAt_cos (t / 2)).comp t hhalf
      refine hcos.congr_deriv ?_
      simp [finFourLinearEquiv_symm_apply]
      linear_combination Real.sin (t / 2) * (1 / 2 : ℝ) * hu'
    · have h1 : (fun x : ℝ ↦ q x 1) = fun x : ℝ ↦ u 0 * Real.sin (x / 2) := by
        ext x
        simp [q, finFourLinearEquiv_symm_apply]
      rw [h1]
      have hsin := ((Real.hasDerivAt_sin (t / 2)).comp t hhalf).const_mul (u 0)
      refine hsin.congr_deriv ?_
      simp [finFourLinearEquiv_symm_apply]
      ring
    · have h2 : (fun x : ℝ ↦ q x 2) = fun x : ℝ ↦ u 1 * Real.sin (x / 2) := by
        ext x
        simp [q, finFourLinearEquiv_symm_apply]
      rw [h2]
      have hsin := ((Real.hasDerivAt_sin (t / 2)).comp t hhalf).const_mul (u 1)
      refine hsin.congr_deriv ?_
      simp [finFourLinearEquiv_symm_apply]
      ring
    · have h3 : (fun x : ℝ ↦ q x 3) = fun x : ℝ ↦ u 2 * Real.sin (x / 2) := by
        ext x
        simp [q, finFourLinearEquiv_symm_apply]
      rw [h3]
      have hsin := ((Real.hasDerivAt_sin (t / 2)).comp t hhalf).const_mul (u 2)
      refine hsin.congr_deriv ?_
      simp [finFourLinearEquiv_symm_apply]
      ring
  have hrot_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ rotMatrix (axisAngle s u))
      (rotMatrix (axisAngle t u) * TauCeti.crossProductMatrix ℝ u) t := by
    intro t
    have h := hasDerivAt_rotMatrix_of_kinematics (hq_deriv t)
    simpa [hq_equiv] using h
  let a : ℝ := min 0 θ
  let b : ℝ := max 0 θ
  have h0 : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left 0 θ, le_max_left 0 θ⟩
  have hθ : θ ∈ Set.Icc a b := ⟨min_le_right 0 θ, le_max_right 0 θ⟩
  have hexp_eq := Matrix.eq_leftInvariantFlow_of_hasDerivWithinAt
    (A := fun _ ↦ TauCeti.crossProductMatrix ℝ u) h0 continuousOn_const
    (g := fun s ↦ NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ u)) (g₀ := 1) (by simp)
    (fun t _ ↦ by
      simpa only [id_eq, one_smul] using
        Matrix.hasDerivWithinAt_exp_comp (TauCeti.crossProductMatrix ℝ u)
          (Set.Icc a b) t (hasDerivAt_id t))
    hθ
  have hrot_eq := Matrix.eq_leftInvariantFlow_of_hasDerivWithinAt
    (A := fun _ ↦ TauCeti.crossProductMatrix ℝ u) h0 continuousOn_const
    (g := fun s ↦ rotMatrix (axisAngle s u)) (g₀ := 1) (by simp)
    (fun t _ ↦ (Matrix.hasDerivWithinAt_linftyOp_iff _ _ _ _).mp
      (open scoped Matrix.Norms.Operator in
        ((Matrix.hasDerivAt_linftyOp_iff _ _ _).mpr (hrot_deriv t)).hasDerivWithinAt))
    hθ
  exact hexp_eq.trans hrot_eq.symm

end Quaternion

namespace Matrix

/-! ### 4. Nontrivial time-varying $\mathrm{SO}(3)$ flow witnesses -/

section Witness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Explicit trigonometric time-varying $\mathrm{SO}(3)$ flow:
for $A(t) = \cos t \cdot \widehat{e}_3$, `leftInvariantFlow A a b 0 1 t = exp (sin t • ê₃)`
for all $t \in [a, b]$ with $0 \in [a, b]$. -/
theorem leftInvariantFlow_cos_smul_e3 {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    leftInvariantFlow (fun s ↦ Real.cos s • TauCeti.crossProductMatrix ℝ ![0, 0, 1])
      a b 0 1 t =
      NormedSpace.exp (Real.sin t • TauCeti.crossProductMatrix ℝ ![0, 0, 1]) := by
  let e₃ : Fin 3 → ℝ := ![0, 0, 1]
  let C : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ e₃
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Real.cos s • C
  have hA_cont : ContinuousOn A (Set.Icc a b) :=
    (Real.continuous_cos.smul continuous_const).continuousOn
  exact (eq_leftInvariantFlow_of_hasDerivWithinAt h0 hA_cont (g₀ := 1) (by simp)
    (fun s _ ↦ hasDerivWithinAt_exp_comp C (Set.Icc a b) s (Real.hasDerivAt_sin s)) ht).symm

/-- **Nontrivial time-varying $\mathrm{SO}(3)$ witness**:
the time-varying generator $A(t) = (\frac{\pi}{2}\cos t) \cdot \widehat{e}_3 \in \mathfrak{so}(3)$
integrates to $g(t) = \exp((\frac{\pi}{2}\sin t) \cdot \widehat{e}_3) \in \mathrm{SO}(3)$
(`Matrix.leftInvariantFlow`), with $A(0) \neq A(\pi / 2)$, $g(0) = 1$,
$g(\pi / 2) = \mathrm{rotMatrix}(\mathrm{axisAngle}(\pi / 2, e_3)) \neq 1$, and
$g(t) \in \mathrm{SO}(3)$ everywhere. -/
theorem exists_soThree_timeVarying_leftInvariantFlow_witness :
    ∃ (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      Continuous A ∧
      A 0 ≠ A (Real.pi / 2) ∧
      (∀ t, A t ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
      g 0 = 1 ∧
      (∀ t, HasDerivAt g (g t * A t) t) ∧
      (∀ a b t₀ : ℝ, t₀ ∈ Set.Icc a b → ∀ t ∈ Set.Icc a b,
        leftInvariantFlow A a b t₀ (g t₀) t = g t) ∧
      (∀ t, g t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      g (Real.pi / 2) =
        Quaternion.rotMatrix (Quaternion.axisAngle (Real.pi / 2) ![0, 0, 1]) ∧
      g (Real.pi / 2) ≠ 1 := by
  let e₃ : Fin 3 → ℝ := ![0, 0, 1]
  let C : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ e₃
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ (Real.pi / 2 * Real.cos t) • C
  let g : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ NormedSpace.exp ((Real.pi / 2 * Real.sin t) • C)
  have hC_so : C ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
    TauCeti.crossProductMatrix_mem_so e₃
  have hA_cont : Continuous A :=
    (continuous_const.mul Real.continuous_cos).smul continuous_const
  have hA_ne : A 0 ≠ A (Real.pi / 2) := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [A, C, e₃, TauCeti.crossProductMatrix_apply, Real.cos_pi_div_two] at h01
  have hA_so : ∀ t, A t ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
    fun t ↦ (LieAlgebra.Orthogonal.so (Fin 3) ℝ).smul_mem _ hC_so
  have hg₀ : g 0 = 1 := by simp [g]
  have hg_deriv : ∀ t, HasDerivAt g (g t * A t) t := by
    intro t
    exact hasDerivAt_exp_comp C t ((Real.hasDerivAt_sin t).const_mul (Real.pi / 2))
  have hg_flow : ∀ a b t₀ : ℝ, t₀ ∈ Set.Icc a b → ∀ t ∈ Set.Icc a b,
      leftInvariantFlow A a b t₀ (g t₀) t = g t :=
    fun a b t₀ ht₀ t ht ↦
      (eq_leftInvariantFlow_of_hasDerivWithinAt ht₀ hA_cont.continuousOn rfl
        (fun s _ ↦ hasDerivWithinAt_exp_comp C (Set.Icc a b) s
          ((Real.hasDerivAt_sin s).const_mul (Real.pi / 2)))
        ht).symm
  have hg_so : ∀ t, g t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun t ↦ Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _
      ((LieAlgebra.Orthogonal.so (Fin 3) ℝ).smul_mem _ hC_so)
  have he₃_unit : dotProduct e₃ e₃ = 1 := by
    simp [e₃, dotProduct, Fin.sum_univ_three]
  have hg_pi2 : g (Real.pi / 2) =
      Quaternion.rotMatrix (Quaternion.axisAngle (Real.pi / 2) ![0, 0, 1]) := by
    simp only [g, Real.sin_pi_div_two, mul_one]
    exact Quaternion.exp_smul_crossProductMatrix_eq_rotMatrix_axisAngle he₃_unit (Real.pi / 2)
  have hg_ne : g (Real.pi / 2) ≠ 1 := by
    rw [hg_pi2]
    intro heq
    have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ ![1, 0, 0]) heq
    rw [Quaternion.rotMatrix_axisAngle_pi_div_two_e3_e1, Matrix.one_mulVec] at hmul
    have h0 := congrFun hmul 0
    norm_num at h0
  exact ⟨A, g, hA_cont, hA_ne, hA_so, hg₀, hg_deriv, hg_flow, hg_so, hg_pi2, hg_ne⟩

end Witness

end Matrix
