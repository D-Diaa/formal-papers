module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P3.WeakAlgBidual
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P3.WeakStrongDiff
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P3.GateauxDiff
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P3.RemovableSingularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Vector-Valued Differentiable Functions in Locally Convex Spaces (Part 3)

This module unifies the calculus of vector-valued functions `f : Ω → E` from open subsets `Ω` of
finite-dimensional Euclidean spaces over `k ∈ {ℝ, ℂ}` into a Hausdorff locally convex topological
vector space `E` over `𝕜 ∈ {ℝ, ℂ}` (with `[NormedAlgebra k 𝕜]`, covering `(ℝ, ℝ)`, `(ℝ, ℂ)`, and
`(ℂ, ℂ)` uniformly).

## Submodules

- `WeakAlgBidual`: the algebraic bidual `((E')*, σ((E')*, E'))`, the canonical evaluation map
  `evalAlgBidual`, and `QuasiCompleteSpace` (with concrete Fréchet and incomplete-normed witnesses).
- `WeakStrongDiff`: strong Fréchet and directional derivatives in locally convex spaces, weak
  directional and weak Fréchet differentials in `((E')*, σ((E')*, E'))`, weak differentiability
  implies strong continuity, and the strong `C¹` characterization via an `E`-valued continuous weak
  differential.
- `GateauxDiff`: continuous weak partial derivatives imply weak `C¹` with the coordinate
  expansion `Df(ξ₁, ξ₂) = ∑ i, ξ₂ i • D_i f(ξ₁)`, Gâteaux differentiability upgrades to weak and
  strong `C¹`, and the five-way `List.TFAE` equivalence characterizing strong continuous
  differentiability.
- `RemovableSingularity`: removable singularities in dimension `d = 1` for Hausdorff quasi-complete
  locally convex spaces and one-dimensional Grothendieck–Schwartz theorems (weakly `C²` implies
  strongly `C¹`; weakly holomorphic implies strongly complex `C¹`).

## Additional main results in this umbrella module

- `LocallyConvex.lcsContDiffOn_of_weaklyContDiffTwo`: multivariable Grothendieck–Schwartz theorem:
  if `E` is Hausdorff, locally convex, and quasi-complete and `φ ∘ f` is `C²` on an open set
  `Ω ⊆ EuclideanSpace k (Fin d)` for every `φ : StrongDual 𝕜 E`, then `f` is strongly continuously
  differentiable over `Ω`.
- `LocallyConvex.lcsContDiffOn_natFunComplex_example`,
  `LocallyConvex.removableSingularity_natFunComplex_example`: genuine intended-domain non-vacuity
  witnesses on the infinite-dimensional non-normable nuclear Fréchet space `ℕ → ℂ` (equipped with
  the product topology), together with the sharpness witness
  `not_quasiCompleteSpace_finitelySupportedLp2` from `WeakAlgBidual`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators

namespace LocallyConvex

/-! ### Multivariable Grothendieck–Schwartz theorem -/

section MultivariableGrothendieckSchwartz

variable {k 𝕜 E : Type*} [RCLike k] [RCLike 𝕜] [NormedAlgebra k 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [Module k E] [IsScalarTower k 𝕜 E] [IsScalarTower ℝ k E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [QuasiCompleteSpace 𝕜 E]

/-- **Multivariable Grothendieck–Schwartz theorem:** if `f : EuclideanSpace k (Fin d) → E` maps an
open set `Ω` into a quasi-complete locally convex space `E` and `φ ∘ f` is twice continuously
differentiable over `Ω` for every `φ : StrongDual 𝕜 E`, then `f` is strongly continuously
differentiable over `Ω`. -/
theorem lcsContDiffOn_of_weaklyContDiffTwo {d : ℕ}
    {f : EuclideanSpace k (Fin d) → E} {Ω : Set (EuclideanSpace k (Fin d))} (hΩ : IsOpen Ω)
    (hC2 : ∀ φ : StrongDual 𝕜 E, ContDiffOn k 2 (fun ξ ↦ φ (f ξ)) Ω) :
    LcsContDiffOn k f Ω := by
  have : ContinuousSMul k E := IsScalarTower.continuousSMul 𝕜
  have hcoord : ∀ i : Fin d,
      WeaklyDiffInDirOn k 𝕜 f Ω (EuclideanSpace.single i (1 : k)) ∧
        ∃ g : EuclideanSpace k (Fin d) → E,
          (∀ ξ ∈ Ω, evalAlgBidual 𝕜 E (g ξ) = weakPartialDeriv k 𝕜 f i ξ) ∧
          ContinuousOn g Ω := by
    intro i
    let e : EuclideanSpace k (Fin d) := EuclideanSpace.single i (1 : k)
    have hline_C2 : ∀ ξ ∈ Ω, ∀ φ : StrongDual 𝕜 E,
        ContDiffOn k 2 (fun t : k ↦ φ (f (ξ + t • e))) {t : k | ξ + t • e ∈ Ω} := by
      intro ξ _ φ
      have haff : ContDiff k 2 (fun t : k ↦ ξ + t • e) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      exact (hC2 φ).comp haff.contDiffOn fun _ ht ↦ ht
    have hdiff_i : WeaklyDiffInDirOn k 𝕜 f Ω e := by
      intro ξ hξ
      rw [weaklyDiffInDirAt_iff_forall_differentiableAt]
      intro φ
      have hU_open : IsOpen {t : k | ξ + t • e ∈ Ω} :=
        hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have h0_mem : (0 : k) ∈ {t : k | ξ + t • e ∈ Ω} := by simpa using hξ
      exact ((hline_C2 ξ hξ φ).differentiableOn (by decide)).differentiableAt
        (hU_open.mem_nhds h0_mem)
    have hex_val : ∀ ξ ∈ Ω, ∃ y : E,
        evalAlgBidual 𝕜 E y = weakPartialDeriv k 𝕜 f i ξ := by
      intro ξ hξ
      let U : Set k := {t : k | ξ + t • e ∈ Ω}
      have hU_open : IsOpen U :=
        hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have h0_mem : (0 : k) ∈ U := by
        change ξ + (0 : k) • e ∈ Ω
        simpa using hξ
      have hline_C1 : LcsContDiffOn k (fun t : k ↦ f (ξ + t • e)) U :=
        lcsContDiffOn_of_weaklyContDiffTwo_one (k := k) (𝕜 := 𝕜) hU_open (hline_C2 ξ hξ)
      obtain ⟨L, hL, _⟩ := hline_C1
      refine ⟨L 0 1, ?_⟩
      ext φ
      change φ (L 0 1) = weakPartialDeriv k 𝕜 f i ξ φ
      rw [weakPartialDeriv_def, (hdiff_i ξ hξ).weakLineDeriv_apply]
      have hcomp : HasFDerivAt (fun t : k ↦ φ (f (ξ + t • e)))
          ((φ.restrictScalars k).comp (L 0)) 0 :=
        hasLcsFDerivAt_iff_hasFDerivAt.mp ((hL 0 h0_mem).comp_continuousLinearMap
          (φ.restrictScalars k))
      have hderiv : deriv (fun t : k ↦ φ (f (ξ + t • e))) 0 =
          ((φ.restrictScalars k).comp (L 0)) (1 : k) := by
        rw [← fderiv_apply_one_eq_deriv, hcomp.fderiv]
      exact hderiv.symm
    classical
    let g : EuclideanSpace k (Fin d) → E :=
      fun ξ ↦ if hξ : ξ ∈ Ω then (hex_val ξ hξ).choose else 0
    have hg_eq : ∀ ξ ∈ Ω, evalAlgBidual 𝕜 E (g ξ) = weakPartialDeriv k 𝕜 f i ξ := by
      intro ξ hξ
      simp only [g, dite_eq_left hξ]
      exact (hex_val ξ hξ).choose_spec
    have hg_wdiff : WeaklyDiffOn k 𝕜 g Ω := by
      intro ξ hξ φ
      have hC1_fderiv : ContDiffOn k 1 (fderiv k (fun x ↦ φ (f x))) Ω :=
        ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hΩ).mp (hC2 φ)).2.2
      have hC1_eval : ContDiffOn k 1 (fun x ↦ fderiv k (fun y ↦ φ (f y)) x e) Ω :=
        (contDiffOn_clm_apply (n := 1)).mp hC1_fderiv e
      have hdiff_eval : DifferentiableAt k (fun x ↦ fderiv k (fun y ↦ φ (f y)) x e) ξ :=
        (hC1_eval.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hξ)
      have heq_on : Set.EqOn (fun x ↦ φ (g x)) (fun x ↦ fderiv k (fun y ↦ φ (f y)) x e) Ω := by
        intro x hx
        have hfx : DifferentiableAt k (fun y ↦ φ (f y)) x :=
          ((hC2 φ).differentiableOn (by decide)).differentiableAt (hΩ.mem_nhds hx)
        have hgx : φ (g x) = deriv (fun t : k ↦ φ (f (x + t • e))) 0 := by
          have h1 := congrArg (fun Λ : WeakAlgBidual 𝕜 E ↦ Λ φ) (hg_eq x hx)
          change φ (g x) = weakPartialDeriv k 𝕜 f i x φ at h1
          rw [h1, weakPartialDeriv_def, (hdiff_i x hx).weakLineDeriv_apply]
        have hline : HasDerivAt (fun t : k ↦ x + t • e) e 0 := by
          have h1 := (hasDerivAt_const (0 : k) x).fun_add ((hasDerivAt_id (0 : k)).smul_const e)
          simpa using h1
        have hcomp : HasDerivAt (fun t : k ↦ φ (f (x + t • e)))
            (fderiv k (fun y ↦ φ (f y)) x e) 0 := by
          have h0 : x + (0 : k) • e = x := by simp
          have hf0 : HasFDerivAt (fun y ↦ φ (f y)) (fderiv k (fun y ↦ φ (f y)) x)
              (x + (0 : k) • e) := by
            simpa [h0] using hfx.hasFDerivAt
          exact hf0.comp_hasDerivAt (0 : k) hline
        dsimp only
        rw [hgx, hcomp.deriv]
      exact hdiff_eval.congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hξ, heq_on⟩)
    exact ⟨hdiff_i, g, hg_eq, hg_wdiff.continuousOn⟩
  exact ((lcsContDiffOn_tfae (𝕜 := 𝕜) hΩ).out 3 1).mp hcoord

end MultivariableGrothendieckSchwartz

/-! ### Non-vacuity witnesses on the nuclear Fréchet space `ℕ → ℂ` -/

section NonVacuityWitnesses

/-- A concrete holomorphic map `z ↦ (fun n ↦ (n + 1 : ℂ) * z ^ 2)` into the infinite-dimensional
non-normable nuclear Fréchet space `ℕ → ℂ` is strongly continuously complex differentiable on all
of `ℂ`, witnessing `lcsContDiffOn_of_weaklyHolomorphic` and `lcsContDiffOn_tfae` on a genuine
infinite-dimensional quasi-complete locally convex space. -/
theorem lcsContDiffOn_natFunComplex_example :
    LcsContDiffOn ℂ (fun (z : ℂ) (n : ℕ) ↦ ((n + 1 : ℕ) : ℂ) * z ^ 2) Set.univ := by
  let f : ℂ → (ℕ → ℂ) := fun z n ↦ ((n + 1 : ℕ) : ℂ) * z ^ 2
  let D : ℂ → (ℂ →L[ℂ] (ℕ → ℂ)) := fun z ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      (fun n : ℕ ↦ (2 * ((n + 1 : ℕ) : ℂ) * z))
  have hstrong : ∀ z : ℂ, HasLcsFDerivAt ℂ f (D z) z := by
    intro z
    rw [hasLcsFDerivAt_iff]
    have hcoord : ∀ n : ℕ,
        Tendsto (fun h : ℂ ↦ ‖h‖⁻¹ • (f (z + h) n - f z n - D z h n)) (𝓝[≠] 0) (𝓝 0) := by
      intro n
      have hconst : Tendsto (fun h : ℂ ↦ ‖h‖⁻¹ • (((n + 1 : ℕ) : ℂ) * h ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let c : ℝ := ((n + 1 : ℕ) : ℝ)
        have hc : 0 < c := Nat.cast_pos.mpr (Nat.succ_pos n)
        refine Filter.eventually_iff_exists_mem.mpr
          ⟨Metric.ball (0 : ℂ) (ε / c) \ {0},
            Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (div_pos hε hc)))
              self_mem_nhdsWithin, ?_⟩
        intro h hh
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, norm_mul,
          Complex.norm_natCast, norm_pow]
        have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh.2
        have hh_lt : ‖h‖ < ε / c := by simpa [Metric.mem_ball, dist_zero_right] using hh.1
        calc ‖h‖⁻¹ * (c * ‖h‖ ^ 2) = c * ‖h‖ := by field_simp [hh_pos.ne']
          _ < c * (ε / c) := mul_lt_mul_of_pos_left hh_lt hc
          _ = ε := mul_div_cancel₀ ε hc.ne'
      refine hconst.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      simp only [f, D, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        Pi.smul_apply, smul_eq_mul]
      ring_nf
    exact tendsto_pi_nhds.mpr hcoord
  have hD_cont : ContinuousOn (fun p : ℂ × ℂ ↦ D p.1 p.2) (Set.univ ×ˢ Set.univ) := by
    refine Continuous.continuousOn ?_
    refine continuous_pi fun n ↦ ?_
    change Continuous (fun p : ℂ × ℂ ↦ p.2 * (2 * ((n + 1 : ℕ) : ℂ) * p.1))
    exact continuous_snd.mul (continuous_const.mul continuous_fst)
  exact ⟨D, fun z _ ↦ hstrong z, hD_cont⟩

/-- A concrete application of the one-dimensional removable-singularity theorem
`existsUnique_continuousOn_extend_of_weaklyContDiffOn_compl_singleton` on the infinite-dimensional
quasi-complete nuclear Fréchet space `ℕ → ℂ`: the punctured map
`z ↦ if z = 0 then 1 else (fun n ↦ ((n + 1 : ℕ) : ℂ) * z)` uniquely extends across `0` to a
continuous, weakly `C¹` map on `ℂ` taking value `0` at `0`. -/
theorem removableSingularity_natFunComplex_example :
    ∃! F : ℂ → (ℕ → ℂ),
      ContinuousOn F Set.univ ∧
      Set.EqOn F (fun z ↦ if z = 0 then fun _ ↦ (1 : ℂ) else fun n ↦ ((n + 1 : ℕ) : ℂ) * z)
        (Set.univ \ {0}) ∧
      WeaklyContDiffOn ℂ ℂ F Set.univ := by
  let f : ℂ → (ℕ → ℂ) :=
    fun z ↦ if z = 0 then fun _ ↦ (1 : ℂ) else fun n ↦ ((n + 1 : ℕ) : ℂ) * z
  let g : ℂ → (ℕ → ℂ) := fun z n ↦ ((n + 1 : ℕ) : ℂ) * z
  let hg_lin : ℂ →L[ℂ] (ℕ → ℂ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
  have hg_eq_lin : ∀ z : ℂ, g z = hg_lin z := fun z ↦ by
    ext n
    simp [g, hg_lin, mul_comm]
  have hweak : ∀ φ : StrongDual ℂ (ℕ → ℂ),
      ∃ gφ : ℂ → ℂ, ContDiffOn ℂ 1 gφ Set.univ ∧
        Set.EqOn (fun ξ ↦ φ (f ξ)) gφ (Set.univ \ {0}) := by
    intro φ
    refine ⟨fun z ↦ (φ.comp hg_lin) z, (φ.comp hg_lin).contDiff.contDiffOn, ?_⟩
    intro z hz
    have hne : z ≠ 0 := hz.2
    simp [f, hne, ← hg_eq_lin z, g]
  obtain ⟨F, hF_eq, hF_cont, hF_wC1, hF_uniq⟩ :=
    existsUnique_continuousOn_extend_of_weaklyContDiffOn_compl_singleton
      (k := ℂ) (𝕜 := ℂ) (E := ℕ → ℂ) isOpen_univ (mem_univ (0 : ℂ)) hweak
  refine ⟨F, ⟨hF_cont, hF_eq, hF_wC1⟩, fun G ⟨hG_cont, hG_eq, _⟩ ↦ ?_⟩
  exact funext fun z ↦ hF_uniq G hG_eq hG_cont (mem_univ z)

end NonVacuityWitnesses

end LocallyConvex
