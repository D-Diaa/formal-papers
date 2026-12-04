module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Local Center-Stable Measure-Zero Theorem for Symmetric Unstable Fixed Points

This module proves that if a $C^1$ self-map $f \colon E \to E$ on a finite-dimensional real inner
product space has a fixed point $p$ whose Fr\'echet derivative $Df(p)$ is self-adjoint and admits
an eigenvalue $\lambda$ with $|\lambda| > 1$, then $p$ has an open neighborhood $B$ whose locally
trapped set $\{x \in B \mid \forall n \in \mathbb{N},\; f^{[n]}(x) \in B\}$ has additive Haar
measure zero. Notably, no invertibility of $Df(p)$ is required.

The proof uses the spectral decomposition of $Df(p)$ into its center-stable ($|\lambda_i| \le 1$)
and strictly unstable ($|\lambda_i| > 1$) orthogonal eigenspaces, establishes forward invariance
and exponential expansion in an unstable cone for differences of trapped orbits, deduces that
every center-stable fiber of the locally trapped set is at most a singleton, and concludes by
Fubini's theorem and Haar measure uniqueness. Covering a compact set of unstable fixed points by
finitely many such neighborhoods yields a measure-zero exclusion theorem for orbits converging to
that compact set under maps whose preimages preserve null sets. Specializing via symmetry of the
second Fr\'echet derivative gives the corresponding exclusion theorems for gradient-descent
iterations of $C^2$ objectives, all verified under standard Lean axioms.

## Main declarations

- `Dynamics.exists_open_localTrappedSet_measure_eq_zero_of_isSymmetric_unstable`: local
  center-stable measure-zero theorem at a fixed point with symmetric derivative and an unstable
  eigenvalue $|\lambda| > 1$, without assuming invertibility of $Df(p)$.
- `Dynamics.addHaar_convergentTo_compact_unstable_eq_zero`: compact-covering exclusion theorem for
  orbits converging to a compact set of symmetric unstable fixed points under a $C^1$ map whose
  preimages preserve additive Haar null sets.
- `Dynamics.isSymmetric_fderiv_gradient`, `Dynamics.isSymmetric_fderiv_gradStep`: symmetry of the
  Fr\'echet derivatives of the gradient and gradient-descent step of a $C^2$ real-valued function.
- `Dynamics.addHaar_convergentTo_compact_unstable_gradStep_eq_zero`,
  `Dynamics.addHaar_convergentTo_compact_strictSaddle_gradStep_eq_zero`: gradient-descent
  measure-zero exclusion corollaries for compact sets of unstable critical points and strict
  saddles.
- `Dynamics.exists_open_localTrappedSet_measure_eq_zero_saddleMap`,
  `Dynamics.exists_open_localTrappedSet_measure_eq_zero_rankOneUnstable`,
  `Dynamics.pos_localTrappedSet_measure_contractionMap`: concrete witnesses for a hyperbolic
  saddle, a non-invertible rank-one unstable linear map, and a sharpness contraction showing that
  $|\lambda| > 1$ cannot be relaxed.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace Dynamics

section LocalCenterStableNull

private lemma measurableSet_localTrappedSet_of_continuousOn
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} {B : Set X} (hB : IsOpen B) (hf : ContinuousOn f B) :
    MeasurableSet {x ∈ B | ∀ n : ℕ, f^[n] x ∈ B} := by
  let U : ℕ → Set X := Nat.rec B (fun _ s ↦ B ∩ f ⁻¹' s)
  have hU_open : ∀ n, IsOpen (U n) := by
    intro n
    induction n with
    | zero => exact hB
    | succ n ih =>
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hcont : ContinuousAt f x := hf.continuousAt (hB.mem_nhds hx.1)
      exact Filter.inter_mem (hB.mem_nhds hx.1) (hcont.preimage_mem_nhds (ih.mem_nhds hx.2))
  have hU_mem : ∀ n x, x ∈ U n ↔ ∀ k ≤ n, f^[k] x ∈ B := by
    intro n
    induction n with
    | zero =>
      intro x
      simp [U]
    | succ n ih =>
      intro x
      change x ∈ B ∧ f x ∈ U n ↔ ∀ k ≤ n + 1, f^[k] x ∈ B
      rw [ih (f x)]
      constructor
      · rintro ⟨hxB, hfx⟩ k hk
        cases k with
        | zero => exact hxB
        | succ k =>
          rw [Function.iterate_succ_apply]
          exact hfx k (Nat.le_of_succ_le_succ hk)
      · intro h
        refine ⟨h 0 (Nat.zero_le _), fun k hk ↦ ?_⟩
        rw [← Function.iterate_succ_apply]
        exact h (k + 1) (Nat.succ_le_succ hk)
  have hEq : {x ∈ B | ∀ n : ℕ, f^[n] x ∈ B} = ⋂ n : ℕ, U n := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, hU_mem]
    exact ⟨fun h _ k _ ↦ h.2 k, fun h ↦ ⟨h 0 0 le_rfl, fun n ↦ h n n le_rfl⟩⟩
  rw [hEq]
  exact MeasurableSet.iInter (fun n ↦ (hU_open n).measurableSet)

private lemma addHaar_eq_zero_of_subsingleton_fibers
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂] [Nonempty ι₂]
    (e : E ≃ₗ[ℝ] (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂))
    {S : Set E} (hS : MeasurableSet S)
    (hfib : ∀ z₁ ∈ S, ∀ z₂ ∈ S, (e z₁).1 = (e z₂).1 → z₁ = z₂) :
    μ S = 0 := by
  have : Fintype ι₁ := Fintype.ofFinite ι₁
  have : Fintype ι₂ := Fintype.ofFinite ι₂
  let ec : E ≃L[ℝ] (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) := e.toContinuousLinearEquiv
  let S' : Set (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) := e '' S
  have hS'_meas : MeasurableSet S' :=
    ec.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
  have hNontriv : Nontrivial (EuclideanSpace ℝ ι₂) := by
    obtain ⟨j₀⟩ := ‹Nonempty ι₂›
    refine ⟨0, WithLp.toLp 2 (fun _ : ι₂ ↦ (1 : ℝ)), ?_⟩
    intro h
    have h0 := congr_arg (fun u : EuclideanSpace ℝ ι₂ ↦ u j₀) h
    simp at h0
  have hNull : NullSingletonClass (volume : Measure (EuclideanSpace ℝ ι₂)) :=
    inferInstance
  have hvol_S' :
      ((volume : Measure (EuclideanSpace ℝ ι₁)).prod
        (volume : Measure (EuclideanSpace ℝ ι₂))) S' = 0 := by
    rw [Measure.prod_apply hS'_meas]
    have hslice : ∀ x : EuclideanSpace ℝ ι₁,
        (volume : Measure (EuclideanSpace ℝ ι₂)) (Prod.mk x ⁻¹' S') = 0 := by
      intro x
      apply Set.Subsingleton.measure_zero
      intro y₁ hy₁ y₂ hy₂
      rcases hy₁ with ⟨z₁, hz₁, hez₁⟩
      rcases hy₂ with ⟨z₂, hz₂, hez₂⟩
      have h1 : (e z₁).1 = (e z₂).1 := by
        have h1₁ := congr_arg Prod.fst hez₁
        have h1₂ := congr_arg Prod.fst hez₂
        exact h1₁.trans h1₂.symm
      have hz : z₁ = z₂ := hfib z₁ hz₁ z₂ hz₂ h1
      subst hz
      have h2₁ := congr_arg Prod.snd hez₁
      have h2₂ := congr_arg Prod.snd hez₂
      exact h2₁.symm.trans h2₂
    simp [hslice]
  have hHaar : Measure.IsAddHaarMeasure (μ.map e) :=
    Measure.MapLinearEquiv.isAddHaarMeasure μ e
  have hsmul : μ.map e =
      Measure.addHaarScalarFactor (μ.map e)
        ((volume : Measure (EuclideanSpace ℝ ι₁)).prod
          (volume : Measure (EuclideanSpace ℝ ι₂))) •
        ((volume : Measure (EuclideanSpace ℝ ι₁)).prod
          (volume : Measure (EuclideanSpace ℝ ι₂))) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hmap_zero : (μ.map e) S' = 0 := by
    rw [hsmul, smul_apply, hvol_S', smul_zero]
  have hpre : e ⁻¹' S' = S := Set.preimage_image_eq S e.injective
  have hmeas_e : Measurable (⇑e) := ec.continuous.measurable
  have hmap_eq : (μ.map e) S' = μ S := by
    rw [Measure.map_apply hmeas_e hS'_meas, hpre]
  exact hmap_eq.symm.trans hmap_zero

/-- **Local Center-Stable Measure-Zero Theorem for Symmetric Unstable Fixed Points**:
If `f : E → E` is $C^1$ at a fixed point `p` in a finite-dimensional real inner product space,
its Fr\'echet derivative `fderiv ℝ f p` is symmetric, and `fderiv ℝ f p` admits an eigenvalue
`lam` with `1 < |lam|`, then `p` has an open neighborhood `B` whose locally trapped set
`{x ∈ B | ∀ n : ℕ, f^[n] x ∈ B}` has additive Haar measure zero. Invertibility of
`fderiv ℝ f p` is not assumed. -/
theorem exists_open_localTrappedSet_measure_eq_zero_of_isSymmetric_unstable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {p : E} (hf : ContDiffAt ℝ 1 f p) (hfp : f p = p)
    (hsym : (fderiv ℝ f p).toLinearMap.IsSymmetric)
    {lam : ℝ} {v : E} (hv : v ≠ 0) (hlam : 1 < |lam|)
    (heig : fderiv ℝ f p v = lam • v) :
    ∃ B : Set E, IsOpen B ∧ p ∈ B ∧ μ {x ∈ B | ∀ n : ℕ, f^[n] x ∈ B} = 0 := by
  classical
  set A : E →L[ℝ] E := fderiv ℝ f p
  set d : ℕ := Module.finrank ℝ E
  have hd : Module.finrank ℝ E = d := rfl
  let b : OrthonormalBasis (Fin d) ℝ E := hsym.eigenvectorBasis hd
  let ev : Fin d → ℝ := hsym.eigenvalues hd
  have hev_apply : ∀ (w : E) (i : Fin d), b.repr (A w) i = ev i * b.repr w i :=
    fun w i ↦ hsym.eigenvectorBasis_apply_self_apply hd w i
  let Ics := {i : Fin d // |ev i| ≤ 1}
  let Iu := {i : Fin d // 1 < |ev i|}
  have hIu_nonempty : Nonempty Iu := by
    have heigv : Module.End.HasEigenvector A.toLinearMap lam v :=
      ⟨Module.End.mem_eigenspace_iff.mpr heig, hv⟩
    obtain ⟨i₀, hi₀⟩ :=
      hsym.exists_eigenvalues_eq hd (Module.End.hasEigenvalue_of_hasEigenvector heigv)
    refine ⟨⟨i₀, ?_⟩⟩
    change 1 < |hsym.eigenvalues hd i₀|
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hi₀
    rw [hi₀]
    exact hlam
  let lamU : ℝ := (Finset.univ : Finset Iu).inf' Finset.univ_nonempty (fun j : Iu ↦ |ev j.1|)
  have hlamU_gt : 1 < lamU :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _ ↦ j.2)
  have hlamU_le : ∀ j : Iu, lamU ≤ |ev j.1| :=
    fun j ↦ Finset.inf'_le (f := fun j : Iu ↦ |ev j.1|) (Finset.mem_univ j)
  let PcsL : E →ₗ[ℝ] EuclideanSpace ℝ Ics :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun i : Ics ↦ b.repr w i.1)
      map_add' := fun w₁ w₂ ↦ by ext i; simp
      map_smul' := fun c w ↦ by ext i; simp }
  let PuL : E →ₗ[ℝ] EuclideanSpace ℝ Iu :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun j : Iu ↦ b.repr w j.1)
      map_add' := fun w₁ w₂ ↦ by ext j; simp
      map_smul' := fun c w ↦ by ext j; simp }
  let Pcs : E →L[ℝ] EuclideanSpace ℝ Ics := PcsL.toContinuousLinearMap
  let Pu : E →L[ℝ] EuclideanSpace ℝ Iu := PuL.toContinuousLinearMap
  let e : E ≃ₗ[ℝ] (EuclideanSpace ℝ Ics × EuclideanSpace ℝ Iu) :=
    { toFun := fun w ↦ (Pcs w, Pu w)
      map_add' := fun w₁ w₂ ↦ by simp [Prod.mk_add_mk]
      map_smul' := fun c w ↦ by simp [Prod.smul_mk]
      invFun := fun xy ↦ b.repr.symm <| WithLp.toLp 2 fun i : Fin d ↦
        if h : |ev i| ≤ 1 then xy.1 ⟨i, h⟩ else xy.2 ⟨i, not_le.mp h⟩
      left_inv := fun w ↦ by
        apply b.repr.injective
        ext i
        by_cases h : |ev i| ≤ 1
        · simp [Pcs, PcsL, h]
        · simp [Pu, PuL, h]
      right_inv := fun ⟨x, y⟩ ↦ by
        ext i
        · simp [Pcs, PcsL, i.2]
        · simp [Pu, PuL, not_le.mpr i.2] }
  have hnorm_sq : ∀ w : E, ‖w‖ ^ 2 = ‖Pcs w‖ ^ 2 + ‖Pu w‖ ^ 2 := by
    intro w
    have h1 : ‖w‖ ^ 2 = ∑ i : Fin d, ‖b.repr w i‖ ^ 2 := by
      rw [← b.repr.norm_map w, PiLp.norm_sq_eq_of_L2]
    have h2 : ‖Pcs w‖ ^ 2 = ∑ i : Fin d with |ev i| ≤ 1, ‖b.repr w i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin d ↦ |ev i| ≤ 1))
        (p := fun i : Fin d ↦ |ev i| ≤ 1) (by simp) (fun i ↦ ‖b.repr w i‖ ^ 2)).symm
    have h3 : ‖Pu w‖ ^ 2 = ∑ i : Fin d with ¬(|ev i| ≤ 1), ‖b.repr w i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsub : (Finset.univ.filter (fun i : Fin d ↦ ¬(|ev i| ≤ 1))) =
          (Finset.univ.filter (fun i : Fin d ↦ 1 < |ev i|)) := by
        ext i; simp [not_le]
      rw [hsub]
      exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin d ↦ 1 < |ev i|))
        (p := fun i : Fin d ↦ 1 < |ev i|) (by simp) (fun i ↦ ‖b.repr w i‖ ^ 2)).symm
    rw [h1, h2, h3, Finset.sum_filter_add_sum_filter_not]
  have hPcs_le : ∀ w : E, ‖Pcs w‖ ≤ ‖w‖ := by
    intro w
    have hsq : ‖Pcs w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hnorm_sq w]
      linarith [sq_nonneg ‖Pu w‖]
    nlinarith [norm_nonneg (Pcs w), norm_nonneg w]
  have hPu_le : ∀ w : E, ‖Pu w‖ ≤ ‖w‖ := by
    intro w
    have hsq : ‖Pu w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hnorm_sq w]
      linarith [sq_nonneg ‖Pcs w‖]
    nlinarith [norm_nonneg (Pu w), norm_nonneg w]
  have hnorm_le_add : ∀ w : E, ‖w‖ ≤ ‖Pcs w‖ + ‖Pu w‖ := by
    intro w
    have hsq : ‖w‖ ^ 2 ≤ (‖Pcs w‖ + ‖Pu w‖) ^ 2 := by
      rw [hnorm_sq w]
      nlinarith [norm_nonneg (Pcs w), norm_nonneg (Pu w)]
    nlinarith [norm_nonneg w, norm_nonneg (Pcs w), norm_nonneg (Pu w)]
  have hA_cs : ∀ w : E, ‖Pcs (A w)‖ ≤ ‖Pcs w‖ := by
    intro w
    have hsq : ‖Pcs (A w)‖ ^ 2 ≤ ‖Pcs w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_le_sum
      intro i _
      change ‖b.repr (A w) i.1‖ ^ 2 ≤ ‖b.repr w i.1‖ ^ 2
      rw [hev_apply w i.1, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
      have hi : |ev i.1| ^ 2 ≤ 1 := by nlinarith [i.2, abs_nonneg (ev i.1)]
      nlinarith [sq_nonneg |b.repr w i.1|]
    nlinarith [norm_nonneg (Pcs (A w)), norm_nonneg (Pcs w)]
  have hA_u : ∀ w : E, lamU * ‖Pu w‖ ≤ ‖Pu (A w)‖ := by
    intro w
    have hsq : (lamU * ‖Pu w‖) ^ 2 ≤ ‖Pu (A w)‖ ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      change lamU ^ 2 * ‖b.repr w j.1‖ ^ 2 ≤ ‖b.repr (A w) j.1‖ ^ 2
      rw [hev_apply w j.1, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
      have hj : lamU ^ 2 ≤ |ev j.1| ^ 2 := by nlinarith [hlamU_le j, hlamU_gt]
      nlinarith [sq_nonneg |b.repr w j.1|]
    nlinarith [norm_nonneg (Pu (A w)), norm_nonneg (Pu w), hlamU_gt]
  set ε : ℝ := (lamU - 1) / 8
  set γ : ℝ := (3 * lamU + 1) / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hγ_gt : 1 < γ := by dsimp [γ]; linarith
  have hγ_eq : lamU - 2 * ε = γ := by dsimp [ε, γ]; ring
  have hcone_step : 1 + 2 * ε ≤ γ := by dsimp [ε, γ]; linarith
  let g : E → E := fun w ↦ f (p + w) - f p - A w
  have hg_cd : ContDiffAt ℝ 1 g 0 := by
    have h1 : ContDiffAt ℝ 1 (fun w : E ↦ f (p + w)) 0 := by
      have hadd : ContDiffAt ℝ 1 (fun w : E ↦ p + w) 0 := contDiffAt_const.add contDiffAt_id
      have hfp0 : ContDiffAt ℝ 1 f (p + 0) := by simpa using hf
      exact hfp0.comp 0 hadd
    exact (h1.sub contDiffAt_const).sub A.contDiff.contDiffAt
  have hg_fderiv0 : fderiv ℝ g 0 = 0 := by
    have hadd : HasFDerivAt (fun w : E ↦ p + w) (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (0 : E)).const_add p
    have hf0 : HasFDerivAt f A (p + 0) := by
      simpa [A] using (hf.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (fun w : E ↦ f (p + w)) A 0 := by
      simpa [Function.comp_def] using hf0.comp 0 hadd
    have hg0 : HasFDerivAt g (A - A) 0 := (hcomp.sub_const (f p)).sub A.hasFDerivAt
    simpa using hg0.fderiv
  have hnhds_diff : ∀ᶠ w in 𝓝 (0 : E), ContDiffAt ℝ 1 g w :=
    hg_cd.eventually (by simp)
  have hnhds_f : ∀ᶠ w in 𝓝 (0 : E), ContinuousAt f (p + w) := by
    have h1 : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 1 f z := hf.eventually (by simp)
    have hcont_add : ContinuousAt (fun w : E ↦ p + w) 0 :=
      continuousAt_const.add continuousAt_id
    have h2 : ∀ᶠ w in 𝓝 (0 : E), ContDiffAt ℝ 1 f (p + w) := by
      have : Tendsto (fun w : E ↦ p + w) (𝓝 (0 : E)) (𝓝 p) := by
        simpa using hcont_add.tendsto
      exact this.eventually h1
    exact h2.mono (fun _ hw ↦ hw.continuousAt)
  have hnhds_norm : ∀ᶠ w in 𝓝 (0 : E), ‖fderiv ℝ g w‖ < ε := by
    have hcont_df : ContinuousAt (fderiv ℝ g) 0 := hg_cd.continuousAt_fderiv one_ne_zero
    have hmem : {L : E →L[ℝ] E | ‖L‖ < ε} ∈ 𝓝 (fderiv ℝ g 0) := by
      rw [hg_fderiv0]
      exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hε_pos)
    exact hcont_df.preimage_mem_nhds hmem
  have hnhds_all : ∀ᶠ w in 𝓝 (0 : E),
      ContDiffAt ℝ 1 g w ∧ ContinuousAt f (p + w) ∧ ‖fderiv ℝ g w‖ < ε :=
    hnhds_diff.and (hnhds_f.and hnhds_norm)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds_all
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let B₀ : Set E := {w : E | ‖Pcs w‖ < r ∧ ‖Pu w‖ < r}
  have hB₀_sub : B₀ ⊆ Metric.ball (0 : E) δ := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖w‖ ≤ ‖Pcs w‖ + ‖Pu w‖ := hnorm_le_add w
      _ < r + r := add_lt_add hw.1 hw.2
      _ = δ := by dsimp [r]; ring
  have hB₀_open : IsOpen B₀ :=
    (isOpen_lt (continuous_norm.comp Pcs.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp Pu.continuous) continuous_const)
  have hB₀_conv : Convex ℝ B₀ := by
    have h1 : Convex ℝ {w : E | ‖Pcs w‖ < r} := by
      have hset : {w : E | ‖Pcs w‖ < r} = Pcs.toLinearMap ⁻¹' Metric.ball 0 r := by
        ext w; simp [Metric.mem_ball, dist_zero_right]
      rw [hset]
      exact (convex_ball (0 : EuclideanSpace ℝ Ics) r).linear_preimage Pcs.toLinearMap
    have h2 : Convex ℝ {w : E | ‖Pu w‖ < r} := by
      have hset : {w : E | ‖Pu w‖ < r} = Pu.toLinearMap ⁻¹' Metric.ball 0 r := by
        ext w; simp [Metric.mem_ball, dist_zero_right]
      rw [hset]
      exact (convex_ball (0 : EuclideanSpace ℝ Iu) r).linear_preimage Pu.toLinearMap
    exact h1.inter h2
  have hg_lip : ∀ w₁ ∈ B₀, ∀ w₂ ∈ B₀, ‖g w₁ - g w₂‖ ≤ ε * (‖Pcs (w₁ - w₂)‖ + ‖Pu (w₁ - w₂)‖) := by
    intro w₁ hw₁ w₂ hw₂
    have hbound : ‖g w₁ - g w₂‖ ≤ ε * ‖w₁ - w₂‖ := by
      have hdiff : ∀ w ∈ B₀, DifferentiableAt ℝ g w := fun w hw ↦
        (hδ (by simpa [Metric.mem_ball] using hB₀_sub hw)).1.differentiableAt one_ne_zero
      have hnorm : ∀ w ∈ B₀, ‖fderiv ℝ g w‖ ≤ ε := fun w hw ↦
        (hδ (by simpa [Metric.mem_ball] using hB₀_sub hw)).2.2.le
      exact hB₀_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm hw₂ hw₁
    exact hbound.trans (mul_le_mul_of_nonneg_left (hnorm_le_add (w₁ - w₂)) hε_pos.le)
  let B : Set E := (fun z : E ↦ z - p) ⁻¹' B₀
  have hB_open : IsOpen B := hB₀_open.preimage (continuous_id.sub continuous_const)
  have hp_mem : p ∈ B := by
    change ‖Pcs (p - p)‖ < r ∧ ‖Pu (p - p)‖ < r
    simp [hr_pos]
  have hf_cont : ContinuousOn f B := by
    intro z hz
    have h1 : ContinuousAt f (p + (z - p)) :=
      (hδ (by simpa [Metric.mem_ball] using hB₀_sub hz)).2.1
    rw [add_sub_cancel] at h1
    exact h1.continuousWithinAt
  let S : Set E := {x ∈ B | ∀ n : ℕ, f^[n] x ∈ B}
  have hS_meas : MeasurableSet S := measurableSet_localTrappedSet_of_continuousOn hB_open hf_cont
  have hfib : ∀ z₁ ∈ S, ∀ z₂ ∈ S, (e z₁).1 = (e z₂).1 → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hproj
    let w₁ : ℕ → E := fun n ↦ f^[n] z₁ - p
    let w₂ : ℕ → E := fun n ↦ f^[n] z₂ - p
    let dx : ℕ → EuclideanSpace ℝ Ics := fun n ↦ Pcs (w₁ n - w₂ n)
    let dy : ℕ → EuclideanSpace ℝ Iu := fun n ↦ Pu (w₁ n - w₂ n)
    have hw_step : ∀ n, w₁ (n + 1) - w₂ (n + 1) = A (w₁ n - w₂ n) + (g (w₁ n) - g (w₂ n)) := by
      intro n
      have h1 : w₁ (n + 1) = A (w₁ n) + g (w₁ n) := by
        simp only [w₁, g, Function.iterate_succ_apply', hfp, add_sub_cancel]
      have h2 : w₂ (n + 1) = A (w₂ n) + g (w₂ n) := by
        simp only [w₂, g, Function.iterate_succ_apply', hfp, add_sub_cancel]
      rw [h1, h2, map_sub A (w₁ n) (w₂ n)]
      abel
    have hdx0 : dx 0 = 0 := by
      have hpcs : Pcs z₁ = Pcs z₂ := hproj
      simp [dx, w₁, w₂, sub_sub_sub_cancel_right, hpcs]
    have hcone : ∀ n : ℕ, ‖dx n‖ ≤ ‖dy n‖ ∧ γ ^ n * ‖dy 0‖ ≤ ‖dy n‖ := by
      intro n
      induction n with
      | zero =>
        simp [hdx0]
      | succ n ih =>
        have hw₁n : w₁ n ∈ B₀ := hz₁.2 n
        have hw₂n : w₂ n ∈ B₀ := hz₂.2 n
        have hdg : ‖g (w₁ n) - g (w₂ n)‖ ≤ 2 * ε * ‖dy n‖ := by
          have h1 := hg_lip (w₁ n) hw₁n (w₂ n) hw₂n
          have h2 : ‖dx n‖ + ‖dy n‖ ≤ 2 * ‖dy n‖ := by linarith [ih.1]
          calc ‖g (w₁ n) - g (w₂ n)‖
              ≤ ε * (‖dx n‖ + ‖dy n‖) := h1
            _ ≤ ε * (2 * ‖dy n‖) := mul_le_mul_of_nonneg_left h2 hε_pos.le
            _ = 2 * ε * ‖dy n‖ := by ring
        have hdx_succ : ‖dx (n + 1)‖ ≤ (1 + 2 * ε) * ‖dy n‖ := by
          have h1 : dx (n + 1) = Pcs (A (w₁ n - w₂ n)) + Pcs (g (w₁ n) - g (w₂ n)) := by
            dsimp only [dx]
            rw [hw_step n, map_add]
          rw [h1]
          calc ‖Pcs (A (w₁ n - w₂ n)) + Pcs (g (w₁ n) - g (w₂ n))‖
              ≤ ‖Pcs (A (w₁ n - w₂ n))‖ + ‖Pcs (g (w₁ n) - g (w₂ n))‖ := norm_add_le _ _
            _ ≤ ‖dx n‖ + ‖g (w₁ n) - g (w₂ n)‖ :=
                add_le_add (hA_cs (w₁ n - w₂ n)) (hPcs_le _)
            _ ≤ ‖dy n‖ + 2 * ε * ‖dy n‖ := add_le_add ih.1 hdg
            _ = (1 + 2 * ε) * ‖dy n‖ := by ring
        have hdy_succ : γ * ‖dy n‖ ≤ ‖dy (n + 1)‖ := by
          have h1 : Pu (A (w₁ n - w₂ n)) = dy (n + 1) - Pu (g (w₁ n) - g (w₂ n)) := by
            dsimp only [dy]
            rw [hw_step n, map_add, add_sub_cancel_right]
          have h2 : ‖Pu (A (w₁ n - w₂ n))‖ ≤ ‖dy (n + 1)‖ + ‖Pu (g (w₁ n) - g (w₂ n))‖ := by
            rw [h1]
            exact norm_sub_le _ _
          have hmul : γ * ‖dy n‖ = lamU * ‖dy n‖ - 2 * ε * ‖dy n‖ := by rw [← hγ_eq]; ring
          linarith [hA_u (w₁ n - w₂ n), h2, hPu_le (g (w₁ n) - g (w₂ n)), hdg, hmul]
        refine ⟨?_, ?_⟩
        · exact hdx_succ.trans
            ((mul_le_mul_of_nonneg_right hcone_step (norm_nonneg _)).trans hdy_succ)
        · calc γ ^ (n + 1) * ‖dy 0‖
              = γ * (γ ^ n * ‖dy 0‖) := by rw [pow_succ']; ring
            _ ≤ γ * ‖dy n‖ := mul_le_mul_of_nonneg_left ih.2 (by linarith)
            _ ≤ ‖dy (n + 1)‖ := hdy_succ
    have hdy_bdd : ∀ n : ℕ, ‖dy n‖ ≤ 2 * r := by
      intro n
      have h1 : ‖Pu (w₁ n)‖ < r := (hz₁.2 n).2
      have h2 : ‖Pu (w₂ n)‖ < r := (hz₂.2 n).2
      have h3 : ‖dy n‖ ≤ ‖Pu (w₁ n)‖ + ‖Pu (w₂ n)‖ := by
        simpa [dy, map_sub] using norm_sub_le (Pu (w₁ n)) (Pu (w₂ n))
      linarith
    have hdy0_zero : ‖dy 0‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖dy 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have htend : Tendsto (fun n : ℕ ↦ γ ^ n * ‖dy 0‖) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hγ_gt).atTop_mul_const hpos
      obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp htend (2 * r + 1)).exists
      have hle : γ ^ n * ‖dy 0‖ ≤ 2 * r := (hcone n).2.trans (hdy_bdd n)
      linarith
    have hdy0 : dy 0 = 0 := norm_eq_zero.mp hdy0_zero
    have hpu : Pu z₁ = Pu z₂ := by
      have : Pu (z₁ - z₂) = 0 := by simpa [dy, w₁, w₂, sub_sub_sub_cancel_right] using hdy0
      exact sub_eq_zero.mp (by simpa [map_sub] using this)
    exact e.injective (Prod.ext hproj hpu)
  exact ⟨B, hB_open, hp_mem, addHaar_eq_zero_of_subsingleton_fibers μ e hS_meas hfib⟩

end LocalCenterStableNull

section CompactCovering

private lemma measure_preimage_iterate_eq_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hpre : ∀ s : Set α, μ s = 0 → μ (f ⁻¹' s) = 0) :
    ∀ (m : ℕ) {s : Set α}, μ s = 0 → μ (f^[m] ⁻¹' s) = 0 := by
  intro m
  induction m with
  | zero =>
    intro s hs
    simpa using hs
  | succ m ih =>
    intro s hs
    have hEq : f^[m + 1] ⁻¹' s = f ⁻¹' (f^[m] ⁻¹' s) := by
      ext x
      simp
    rw [hEq]
    exact hpre _ (ih hs)

/-- **Compact-Covering Exclusion Theorem for Symmetric Unstable Fixed Points**:
Let `f : E → E` be a $C^1$ map on a finite-dimensional real inner product space whose preimages
preserve additive Haar null sets. If `K` is a compact set of fixed points of `f` at each of which
`fderiv ℝ f p` is symmetric and has an eigenvalue `lam` with `1 < |lam|`, then the set of initial
points whose forward iterates converge to some point of `K` has additive Haar measure zero. -/
theorem addHaar_convergentTo_compact_unstable_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} (hf : ContDiff ℝ 1 f)
    (hpre : ∀ s : Set E, μ s = 0 → μ (f ⁻¹' s) = 0)
    {K : Set E} (hK : IsCompact K)
    (hfix : ∀ p ∈ K, f p = p)
    (hsym : ∀ p ∈ K, (fderiv ℝ f p).toLinearMap.IsSymmetric)
    (hunstable : ∀ p ∈ K, ∃ (lam : ℝ) (v : E), v ≠ 0 ∧ 1 < |lam| ∧ fderiv ℝ f p v = lam • v) :
    μ {x : E | ∃ p ∈ K, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p)} = 0 := by
  let 𝒰 : Set (Set E) := {B : Set E | IsOpen B ∧ μ {x ∈ B | ∀ n : ℕ, f^[n] x ∈ B} = 0}
  have hcover : K ⊆ ⋃ B ∈ 𝒰, B := by
    intro p hp
    obtain ⟨lam, v, hv, hlam, heig⟩ := hunstable p hp
    obtain ⟨B, hB_open, hpB, hB_null⟩ :=
      exists_open_localTrappedSet_measure_eq_zero_of_isSymmetric_unstable μ hf.contDiffAt
        (hfix p hp) (hsym p hp) hv hlam heig
    exact Set.mem_biUnion (⟨hB_open, hB_null⟩ : B ∈ 𝒰) hpB
  obtain ⟨t, ht_sub, ht_fin, ht_cover⟩ :=
    hK.elim_finite_subcover_image (c := id) (fun B (hB : B ∈ 𝒰) ↦ hB.1) hcover
  have hsub :
      {x : E | ∃ p ∈ K, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p)} ⊆
        ⋃ B ∈ t, ⋃ m : ℕ, f^[m] ⁻¹' {y ∈ B | ∀ n : ℕ, f^[n] y ∈ B} := by
    intro x ⟨p, hpK, htend⟩
    obtain ⟨B, hBt, hpB⟩ := Set.mem_iUnion₂.mp (ht_cover hpK)
    have hB_open : IsOpen B := (ht_sub hBt).1
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (htend.eventually (hB_open.mem_nhds hpB))
    refine Set.mem_biUnion hBt (Set.mem_iUnion.mpr ⟨m, ?_⟩)
    refine ⟨hm m le_rfl, fun n ↦ ?_⟩
    rw [← Function.iterate_add_apply]
    exact hm (n + m) (Nat.le_add_left m n)
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff ht_fin.countable]
  intro B hBt
  rw [measure_iUnion_null_iff]
  intro m
  exact measure_preimage_iterate_eq_zero hpre m (ht_sub hBt).2

end CompactCovering

section GradientDescent

/-- The Fr\'echet derivative of the gradient of a $C^2$ real-valued function on a real Hilbert
space is symmetric. -/
theorem isSymmetric_fderiv_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {R : E → ℝ} {p : E} (hR : ContDiffAt ℝ 2 R p) :
    (fderiv ℝ (gradient R) p).toLinearMap.IsSymmetric := by
  let φ : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hd1 : DifferentiableAt ℝ (fderiv ℝ R) p :=
    (hR.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgrad_eq : gradient R = fun x ↦ φ (fderiv ℝ R x) := rfl
  have hgrad_deriv :
      HasFDerivAt (gradient R) (φ.comp (fderiv ℝ (fderiv ℝ R) p)) p := by
    rw [hgrad_eq]
    exact φ.hasFDerivAt.comp p hd1.hasFDerivAt
  have hfderiv_eq : fderiv ℝ (gradient R) p = φ.comp (fderiv ℝ (fderiv ℝ R) p) :=
    hgrad_deriv.fderiv
  have hsymm2 : IsSymmSndFDerivAt ℝ R p := hR.isSymmSndFDerivAt (by simp)
  intro u v
  change ⟪fderiv ℝ (gradient R) p u, v⟫ = ⟪u, fderiv ℝ (gradient R) p v⟫
  rw [hfderiv_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hinner : ∀ a b : E,
      ⟪φ (fderiv ℝ (fderiv ℝ R) p a), b⟫ = fderiv ℝ (fderiv ℝ R) p a b := fun a b ↦
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)
  rw [hinner u v, real_inner_comm, hinner v u, hsymm2.eq u v]

/-- For a $C^2$ objective `R : E → ℝ` and step size `η : ℝ`, the Fr\'echet derivative of the
gradient-descent map `x ↦ x - η • gradient R x` at `p` is symmetric. -/
theorem isSymmetric_fderiv_gradStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {R : E → ℝ} {p : E} (hR : ContDiffAt ℝ 2 R p) (η : ℝ) :
    (fderiv ℝ (fun x ↦ x - η • gradient R x) p).toLinearMap.IsSymmetric := by
  let φ : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hd1 : DifferentiableAt ℝ (fderiv ℝ R) p :=
    (hR.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_grad : DifferentiableAt ℝ (gradient R) p :=
    (φ.hasFDerivAt.comp p hd1.hasFDerivAt).differentiableAt
  have hstep :
      HasFDerivAt (fun x ↦ x - η • gradient R x)
        (ContinuousLinearMap.id ℝ E - η • fderiv ℝ (gradient R) p) p :=
    (hasFDerivAt_id p).sub (hd_grad.hasFDerivAt.const_smul η)
  have hfderiv_eq :
      fderiv ℝ (fun x ↦ x - η • gradient R x) p =
        ContinuousLinearMap.id ℝ E - η • fderiv ℝ (gradient R) p :=
    hstep.fderiv
  have hsym_grad := isSymmetric_fderiv_gradient hR
  intro u v
  change ⟪fderiv ℝ (fun x ↦ x - η • gradient R x) p u, v⟫ =
    ⟪u, fderiv ℝ (fun x ↦ x - η • gradient R x) p v⟫
  rw [hfderiv_eq, sub_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    smul_apply, smul_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  have hgrad_uv : ⟪fderiv ℝ (gradient R) p u, v⟫ = ⟪u, fderiv ℝ (gradient R) p v⟫ :=
    hsym_grad u v
  simp [hgrad_uv]

/-- **Gradient-Descent Measure-Zero Exclusion for Unstable Critical Points**:
For a $C^2$ objective `R : E → ℝ` on a finite-dimensional real inner product space and step size
`η : ℝ`, suppose preimages under the gradient-descent map `g(x) = x - η • gradient R x` preserve
additive Haar null sets. If `K` is a compact set of critical points of `R` at each of which
`fderiv ℝ g p` has an eigenvalue `lam` with `1 < |lam|`, then the set of initial points whose
gradient-descent iterates converge to some point of `K` has additive Haar measure zero. -/
theorem addHaar_convergentTo_compact_unstable_gradStep_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : E → ℝ} (hR : ContDiff ℝ 2 R) (η : ℝ)
    (hpre : ∀ s : Set E, μ s = 0 → μ ((fun x ↦ x - η • gradient R x) ⁻¹' s) = 0)
    {K : Set E} (hK : IsCompact K)
    (hcrit : ∀ p ∈ K, gradient R p = 0)
    (hunstable : ∀ p ∈ K, ∃ (lam : ℝ) (v : E), v ≠ 0 ∧ 1 < |lam| ∧
      fderiv ℝ (fun x ↦ x - η • gradient R x) p v = lam • v) :
    μ {x : E |
      ∃ p ∈ K, Tendsto (fun n ↦ (fun y ↦ y - η • gradient R y)^[n] x) atTop (𝓝 p)} = 0 := by
  let φ : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_cd : ContDiff ℝ 1 (gradient R) :=
    φ.contDiff.comp (hR.fderiv_right (m := 1) le_rfl)
  have hg_cd : ContDiff ℝ 1 (fun x ↦ x - η • gradient R x) :=
    contDiff_id.sub (contDiff_const.smul hgrad_cd)
  exact addHaar_convergentTo_compact_unstable_eq_zero μ hg_cd hpre hK
    (fun p hp ↦ by simp [hcrit p hp])
    (fun p _ ↦ isSymmetric_fderiv_gradStep hR.contDiffAt η)
    hunstable

/-- **Gradient-Descent Measure-Zero Exclusion for Strict Saddles**:
For a $C^2$ objective `R : E → ℝ`, positive step size `0 < η`, and compact set `K` of strict
saddle points (`gradient R p = 0` and `fderiv ℝ (gradient R) p` has a negative eigenvalue), if
preimages under the gradient-descent step preserve additive Haar null sets, then the set of
initial points whose gradient-descent iterates converge to `K` has additive Haar measure zero. -/
theorem addHaar_convergentTo_compact_strictSaddle_gradStep_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : E → ℝ} (hR : ContDiff ℝ 2 R) {η : ℝ} (hη : 0 < η)
    (hpre : ∀ s : Set E, μ s = 0 → μ ((fun x ↦ x - η • gradient R x) ⁻¹' s) = 0)
    {K : Set E} (hK : IsCompact K)
    (hcrit : ∀ p ∈ K, gradient R p = 0)
    (hsaddle : ∀ p ∈ K, ∃ (μ₀ : ℝ) (v : E), v ≠ 0 ∧ μ₀ < 0 ∧
      fderiv ℝ (gradient R) p v = μ₀ • v) :
    μ {x : E |
      ∃ p ∈ K, Tendsto (fun n ↦ (fun y ↦ y - η • gradient R y)^[n] x) atTop (𝓝 p)} = 0 := by
  let φ : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_cd : ContDiff ℝ 1 (gradient R) :=
    φ.contDiff.comp (hR.fderiv_right (m := 1) le_rfl)
  refine addHaar_convergentTo_compact_unstable_gradStep_eq_zero μ hR η hpre hK hcrit ?_
  intro p hp
  obtain ⟨μ₀, v, hv, hμ₀, heig⟩ := hsaddle p hp
  have hd_grad : DifferentiableAt ℝ (gradient R) p :=
    hgrad_cd.contDiffAt.differentiableAt one_ne_zero
  have hstep :
      HasFDerivAt (fun x ↦ x - η • gradient R x)
        (ContinuousLinearMap.id ℝ E - η • fderiv ℝ (gradient R) p) p :=
    (hasFDerivAt_id p).sub (hd_grad.hasFDerivAt.const_smul η)
  refine ⟨1 - η * μ₀, v, hv, ?_, ?_⟩
  · have hgt : 1 < 1 - η * μ₀ := by nlinarith
    exact hgt.trans_le (le_abs_self _)
  · rw [hstep.fderiv, sub_apply, ContinuousLinearMap.id_apply, smul_apply, heig,
      smul_smul, sub_smul, one_smul]

end GradientDescent

section ConcreteWitnesses

private lemma exists_open_localTrappedSet_measure_eq_zero_diagTwo (a b : ℝ) (hb : 1 < |b|) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)), IsOpen B ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ B ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {x ∈ B | ∀ n : ℕ,
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a * y 0 else b * y 1))^[n] x ∈ B} = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a * y 0 else b * y 1)
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := L.toContinuousLinearMap
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hsym : (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → _) 0).toLinearMap.IsSymmetric := by
    rw [f.fderiv]
    intro u v
    simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, Fin.sum_univ_two, f, L,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, h10,
      RCLike.inner_apply, conj_trivial]
    ring
  have heig : fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0
      (EuclideanSpace.single 1 1) = b • EuclideanSpace.single 1 1 := by
    rw [f.fderiv]
    ext i
    fin_cases i <;> simp [f, L, EuclideanSpace.single]
  have hv : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h
    have h1 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    simp [EuclideanSpace.single] at h1
  exact exists_open_localTrappedSet_measure_eq_zero_of_isSymmetric_unstable
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) f.contDiff.contDiffAt (map_zero f) hsym
    hv hb heig

/-- Concrete hyperbolic saddle witness on `EuclideanSpace ℝ (Fin 2)`: the linear map
`(x₀, x₁) ↦ (x₀ / 2, 2 * x₁)` has an open neighborhood of `0` whose locally trapped set has
Lebesgue measure zero. -/
theorem exists_open_localTrappedSet_measure_eq_zero_saddleMap :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)), IsOpen B ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ B ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {x ∈ B | ∀ n : ℕ,
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y 0 / 2 else 2 * y 1))^[n] x ∈ B} = 0 := by
  simpa [div_eq_inv_mul] using
    exists_open_localTrappedSet_measure_eq_zero_diagTwo (1 / 2) 2 (by norm_num)

/-- Concrete non-invertible witness on `EuclideanSpace ℝ (Fin 2)`: the rank-one linear map
`(x₀, x₁) ↦ (0, 2 * x₁)` has singular derivative at `0`, yet admits an open neighborhood of `0`
whose locally trapped set has Lebesgue measure zero. -/
theorem exists_open_localTrappedSet_measure_eq_zero_rankOneUnstable :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)), IsOpen B ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ B ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {x ∈ B | ∀ n : ℕ,
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 2 * y 1))^[n] x ∈ B} = 0 := by
  simpa using exists_open_localTrappedSet_measure_eq_zero_diagTwo 0 2 (by norm_num)

/-- Sharpness witness showing the strict instability condition `1 < |lam|` cannot be dropped:
for the symmetric contraction `x ↦ (1 / 2) • x` on `EuclideanSpace ℝ (Fin 2)`, every open
neighborhood `B` of `0` has a locally trapped set of strictly positive Lebesgue measure. -/
theorem pos_localTrappedSet_measure_contractionMap
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : IsOpen B) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x ∈ B | ∀ n : ℕ, (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • y)^[n] x ∈ B} := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB 0 h0
  have hiter : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • y)^[n] x = ((1 / 2 : ℝ) ^ n) • x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, smul_smul, pow_succ']
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      {x ∈ B | ∀ n : ℕ, (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • y)^[n] x ∈ B} := by
    intro x hx
    refine ⟨hball hx, fun n ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [hiter n x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (1 / 2 : ℝ) ^ n * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg x)
      _ < r := by linarith
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) hr)
    (measure_mono hsub)

end ConcreteWitnesses

end Dynamics
