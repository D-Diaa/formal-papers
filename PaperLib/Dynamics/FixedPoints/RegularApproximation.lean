module

public import PaperLib.Analysis.BrouwerDegree.Basic
public import PaperLib.Dynamics.FixedPoints.Defs
public import PaperLib.Dynamics.FixedPoints.EuclideanDegree
public import PaperLib.Dynamics.FixedPoints.Linearization
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp

import PaperLib.Dynamics.FixedPoints.ProductDegree
import PaperLib.Dynamics.FixedPoints.ProductDomain
import PaperLib.Dynamics.FixedPoints.RegularValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Smooth Regular Approximation and Equivalence of Brouwer Degree Theories

This module establishes uniform smooth ($C^\omega / C^\infty$) approximation of continuous maps on
compact subsets of finite-dimensional real inner-product spaces via Stone--Weierstrass, Sard
regular-value selection for small perturbations, smooth regular approximation preserving boundary
omission, and the identification of `TauCeti.brouwerDegree` with `Dynamics.brouwerDegree` on all
finite-dimensional real normed vector spaces. As consequences, we prove `Dynamics.IsBrouwerDegree`
for `TauCeti.brouwerDegree`, disjoint-domain additivity, and product multiplicativity on both
Cartesian products `E₁ × E₂` and Hilbert-sum products `WithLp 2 (E₁ × E₂)`.

## Main declarations

- `Dynamics.exists_contDiff_norm_sub_lt_of_isCompact`: uniform $C^\omega$ approximation on compact
  sets in finite-dimensional real inner-product spaces.
- `Dynamics.exists_regular_value_sub_lt`: existence of arbitrarily small regular values via
  measure-zero critical images.
- `Dynamics.exists_contDiff_regular_near`: smooth approximation of a map on `closure U` omitting
  `p` on `frontier U` with invertible Fréchet derivative at every `p`-preimage in `U`.
- `Dynamics.tauCeti_brouwerDegree_eq_dynamics_brouwerDegree`: identification of
  `TauCeti.brouwerDegree` with `Dynamics.brouwerDegree` across any continuous linear equivalence
  to `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`.
- `Dynamics.isBrouwerDegree_tauCeti`: verification of the five Browder axioms
  `Dynamics.IsBrouwerDegree` for `TauCeti.brouwerDegree`.
- `Dynamics.tauCeti_brouwerDegree_add_of_disjoint`, `Dynamics.tauCeti_brouwerDegree_prodMap`,
  `Dynamics.tauCeti_brouwerDegree_withLp_prodMap`,
  `Dynamics.tauCeti_brouwerDegree_withLp_prodMap_ball`: disjoint-domain additivity and product
  multiplicativity for `TauCeti.brouwerDegree`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Dynamics

section SmoothRegularApproximation

/-- Uniform smooth approximation on a compact subset `K` of a finite-dimensional real inner-product
space `E`. -/
theorem exists_contDiff_norm_sub_lt_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {f : E → E} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : E → E, ContDiff ℝ ⊤ P ∧ ∀ x ∈ K, ‖P x - f x‖ < ε := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    refine ⟨fun _ ↦ 0, contDiff_const, fun x _ ↦ ?_⟩
    rw [Subsingleton.elim (0 : E) (f x), sub_self, norm_zero]
    exact hε
  · have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    let d := Module.finrank ℝ E
    let b := stdOrthonormalBasis ℝ E
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let A : Subalgebra ℝ C(↥K, ℝ) :=
      { carrier := {φ : C(↥K, ℝ) | ∃ ψ : E → ℝ, ContDiff ℝ ⊤ ψ ∧ ∀ x : K, φ x = ψ x.1}
        mul_mem' := by
          rintro φ₁ φ₂ ⟨ψ₁, hψ₁, h₁⟩ ⟨ψ₂, hψ₂, h₂⟩
          exact ⟨ψ₁ * ψ₂, hψ₁.mul hψ₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
        one_mem' := ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ rfl⟩
        add_mem' := by
          rintro φ₁ φ₂ ⟨ψ₁, hψ₁, h₁⟩ ⟨ψ₂, hψ₂, h₂⟩
          exact ⟨ψ₁ + ψ₂, hψ₁.add hψ₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
        zero_mem' := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
        algebraMap_mem' := fun r ↦ ⟨fun _ ↦ r, contDiff_const, fun _ ↦ rfl⟩ }
    have hA_sep : A.SeparatesPoints := by
      intro x y hxy
      have hne : (x : E) ≠ (y : E) := Subtype.coe_ne_coe.mpr hxy
      have hcoord : ∃ i : Fin d, inner ℝ (b i) (x : E) ≠ inner ℝ (b i) (y : E) := by
        by_contra! hall
        apply hne
        rw [← b.sum_repr' (x : E), ← b.sum_repr' (y : E)]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • b i) (hall i)
      obtain ⟨i, hi⟩ := hcoord
      let φ : C(↥K, ℝ) :=
        ⟨fun z : K ↦ innerSL ℝ (b i) z.1, (innerSL ℝ (b i)).continuous.comp continuous_subtype_val⟩
      refine ⟨⇑φ, ⟨φ, ⟨innerSL ℝ (b i), (innerSL ℝ (b i)).contDiff, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
      simpa [φ, innerSL_apply_apply] using hi
    let δ : ℝ := ε / (2 * (d : ℝ))
    have hδ : 0 < δ := by positivity
    have happrox : ∀ i : Fin d, ∃ ψ : E → ℝ,
        ContDiff ℝ ⊤ ψ ∧ ∀ z : K, |ψ z.1 - inner ℝ (b i) (f z.1)| < δ := by
      intro i
      let fi : C(↥K, ℝ) :=
        ⟨fun z : K ↦ innerSL ℝ (b i) (f z.1),
          (innerSL ℝ (b i)).continuous.comp hf.domRestrict⟩
      obtain ⟨gi, hgi⟩ :=
        ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA_sep fi δ hδ
      obtain ⟨ψ, hψ_cd, hψ_eq⟩ := gi.2
      refine ⟨ψ, hψ_cd, fun z ↦ ?_⟩
      have hz := (ContinuousMap.norm_lt_iff _ hδ).1 hgi z
      have hsub : (gi : C(↥K, ℝ)) z - fi z = ψ z.1 - inner ℝ (b i) (f z.1) := by
        rw [hψ_eq z]
        rfl
      rwa [ContinuousMap.sub_apply, hsub, Real.norm_eq_abs] at hz
    choose ψ hψ_cd hψ_close using happrox
    let P : E → E := fun x ↦ ∑ i : Fin d, ψ i x • b i
    refine ⟨P, ContDiff.sum fun i _ ↦ (hψ_cd i).smul contDiff_const, fun x hx ↦ ?_⟩
    have hdiff : P x - f x = ∑ i : Fin d, (ψ i x - inner ℝ (b i) (f x)) • b i := by
      calc P x - f x
          = (∑ i : Fin d, ψ i x • b i) - ∑ i : Fin d, inner ℝ (b i) (f x) • b i := by
              rw [b.sum_repr' (f x)]
        _ = ∑ i : Fin d, (ψ i x • b i - inner ℝ (b i) (f x) • b i) := by
              rw [Finset.sum_sub_distrib]
        _ = ∑ i : Fin d, (ψ i x - inner ℝ (b i) (f x)) • b i :=
              Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    calc ‖P x - f x‖
        = ‖∑ i : Fin d, (ψ i x - inner ℝ (b i) (f x)) • b i‖ := by rw [hdiff]
      _ ≤ ∑ i : Fin d, ‖(ψ i x - inner ℝ (b i) (f x)) • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |ψ i x - inner ℝ (b i) (f x)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, b.orthonormal.norm_eq_one i, mul_one]
      _ < ∑ _i : Fin d, δ := by
          have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hψ_close i ⟨x, hx⟩
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          field_simp
      _ < ε := half_lt_self hε

/-- Existence of arbitrarily small regular values for a Fréchet differentiable map on an open
subset of a finite-dimensional real inner-product space. -/
theorem exists_regular_value_sub_lt
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set F} (hU : IsOpen U) {h : F → F} {h' : F → F →L[ℝ] F}
    (hh : ∀ x ∈ U, HasFDerivAt h (h' x) x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : F, ‖y‖ < δ ∧ ∀ x ∈ U, h x = y → (h' x).det ≠ 0 := by
  let S : Set F := {x ∈ U | (h' x).det = 0}
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let μ : MeasureTheory.Measure F := MeasureTheory.Measure.addHaar
  have hhU : ∀ x ∈ U, HasFDerivWithinAt h (h' x) U x := fun x hx ↦
    (hh x hx).hasFDerivWithinAt.mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (hU.mem_nhds hx))
  have hS_meas : μ (h '' S) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := h')
      (fun x hx ↦ (hhU x hx.1).mono fun _ hz ↦ hz.1) fun _ hx ↦ hx.2
  have hball_pos : (0 : ℝ≥0∞) < μ (Metric.ball 0 δ) :=
    Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self hδ⟩
  have hdiff_ne : (Metric.ball (0 : F) δ \ h '' S).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    exact hball_pos.ne' (le_antisymm ((MeasureTheory.measure_mono hne).trans_eq hS_meas) zero_le)
  obtain ⟨y, hy_ball, hyS⟩ := hdiff_ne
  exact ⟨y, mem_ball_zero_iff.mp hy_ball, fun x hxU hxy hdet ↦ hyS ⟨x, ⟨hxU, hdet⟩, hxy⟩⟩

private lemma exists_pos_le_norm_sub_frontier {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {U : Set E} (hU_bdd : Bornology.IsBounded U) {f : E → E} (hf : ContinuousOn f (closure U))
    {p : E} (hp : p ∉ f '' frontier U) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ x ∈ frontier U, m ≤ ‖f x - p‖ := by
  by_cases hne : (frontier U).Nonempty
  · have hfr_cpt : IsCompact (frontier U) :=
      isCompact_of_isClosed_isBounded isClosed_frontier
        (hU_bdd.closure.subset frontier_subset_closure)
    have hcont : ContinuousOn (fun x ↦ ‖f x - p‖) (frontier U) :=
      ((hf.mono frontier_subset_closure).sub continuousOn_const).norm
    obtain ⟨x₀, hx₀, hmin⟩ := hfr_cpt.exists_isMinOn hne hcont
    have hm_pos : 0 < ‖f x₀ - p‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun hfx ↦ hp ⟨x₀, hx₀, hfx⟩)
    exact ⟨‖f x₀ - p‖, hm_pos, fun x hx ↦ hmin hx⟩
  · refine ⟨ε, hε, fun x hx ↦ ?_⟩
    exact absurd ⟨x, hx⟩ hne

/-- Smooth regular approximation near `f` on `closure U` preserving omission of `p` on `frontier U`
and having invertible Fréchet derivative at every solution of `h x = p` in `U`. -/
theorem exists_contDiff_regular_near
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f : E → E} (hf : ContinuousOn f (closure U)) {p : E} (hp : p ∉ f '' frontier U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → E, ContDiff ℝ ⊤ h ∧ (∀ x ∈ closure U, ‖h x - f x‖ < ε) ∧
      p ∉ h '' frontier U ∧ (∀ x ∈ U, h x = p → (fderiv ℝ h x).det ≠ 0) := by
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_le_norm_sub_frontier hU_bdd hf hp hε
  let η : ℝ := min ε m / 2
  have hη : 0 < η := by positivity
  obtain ⟨P, hP_cd, hP_close⟩ :=
    exists_contDiff_norm_sub_lt_of_isCompact hU_bdd.isCompact_closure hf hη
  have hP_deriv : ∀ x ∈ U, HasFDerivAt (fun z ↦ P z - p) (fderiv ℝ P x) x := fun x _ ↦
    (hP_cd.differentiable (by simp) x).hasFDerivAt.sub_const p
  obtain ⟨y, hy_norm, hy_reg⟩ := exists_regular_value_sub_lt hU_open hP_deriv hη
  let h : E → E := fun x ↦ P x - y
  have hh_cd : ContDiff ℝ ⊤ h := hP_cd.sub contDiff_const
  have hh_close : ∀ x ∈ closure U, ‖h x - f x‖ < min ε m := by
    intro x hx
    have hsub : h x - f x = (P x - f x) - y := by simp only [h]; abel
    rw [hsub]
    calc ‖(P x - f x) - y‖
        ≤ ‖P x - f x‖ + ‖y‖ := norm_sub_le _ _
      _ < η + η := add_lt_add (hP_close x hx) hy_norm
      _ = min ε m := by simp [η]
  refine ⟨h, hh_cd, fun x hx ↦ (hh_close x hx).trans_le (min_le_left ε m), ?_, ?_⟩
  · rintro ⟨x, hx, hxp⟩
    have hlt : ‖h x - f x‖ < ‖f x - p‖ :=
      (hh_close x (frontier_subset_closure hx)).trans_le ((min_le_right ε m).trans (hm_le x hx))
    rw [hxp, norm_sub_rev] at hlt
    exact hlt.false
  · intro x hxU hxp
    have hfderiv : fderiv ℝ h x = fderiv ℝ P x :=
      ((hP_cd.differentiable (by simp) x).hasFDerivAt.sub_const y).fderiv
    rw [hfderiv]
    exact hy_reg x hxU (by simp only [h] at hxp; rw [← hxp]; abel)

end SmoothRegularApproximation

section DegreeEquivalenceAndProperties

private lemma tauCeti_brouwerDegree_eq_dynamics_brouwerDegree_euclidean {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hp : p ∉ f '' frontier U) :
    TauCeti.brouwerDegree f U p = Dynamics.brouwerDegree f U p := by
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_le_norm_sub_frontier hU_bdd hf hp zero_lt_one
  obtain ⟨h, hh_cd, hh_close, hp_h, hh_reg⟩ :=
    exists_contDiff_regular_near hU_open hU_bdd hf hp hm_pos
  have hlt_fr : ∀ x ∈ frontier U, ‖h x - f x‖ < ‖f x - p‖ := fun x hx ↦
    (hh_close x (frontier_subset_closure hx)).trans_le (hm_le x hx)
  have htc_eq : TauCeti.brouwerDegree f U p = TauCeti.brouwerDegree h U p :=
    TauCeti.brouwerDegree_eq_of_norm_sub_lt hU_open hU_bdd hf hh_cd.continuous.continuousOn hlt_fr
  have hdyn_eq : Dynamics.brouwerDegree f U p = Dynamics.brouwerDegree h U p :=
    (brouwerDegree_eq_of_norm_sub_lt_on_frontier
      hU_open hU_bdd hf hh_cd.continuous.continuousOn hlt_fr).symm
  have hh_deriv : ∀ x ∈ U, h x = p → HasFDerivAt h (fderiv ℝ h x) x := fun x _ _ ↦
    (hh_cd.differentiable (by simp) x).hasFDerivAt
  have hh_deriv' : ∀ x ∈ h ⁻¹' {p} ∩ U, HasFDerivAt h (fderiv ℝ h x) x := fun x hx ↦
    hh_deriv x hx.2 hx.1
  have hh_reg' : ∀ x ∈ h ⁻¹' {p} ∩ U, LinearMap.det
      ((fderiv ℝ h x : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    fun x hx ↦ hh_reg x hx.2 hx.1
  obtain ⟨hS, hdyn_sum⟩ := brouwerDegree_eq_sum_sign_det_of_regular
    hU_open hU_bdd hh_cd.continuous.continuousOn hp_h hh_deriv' hh_reg'
  have htc_sum := TauCeti.brouwerDegree_eq_sum_sign_det
    hU_open hU_bdd hh_cd.continuous.continuousOn hp_h hh_deriv hh_reg
  rw [htc_eq, hdyn_eq, htc_sum, hdyn_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, and_comm]

/-- Identification of `TauCeti.brouwerDegree` with `Dynamics.brouwerDegree` on any
finite-dimensional real normed vector space `E` via any continuous linear equivalence
`L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
theorem tauCeti_brouwerDegree_eq_dynamics_brouwerDegree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    {f : E → E} {U : Set E} {p : E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hp : p ∉ f '' frontier U) :
    TauCeti.brouwerDegree f U p =
      @brouwerDegree E _ _ (PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv L.symm)
        f U p := by
  have hadm : IsAdmissibleTriple (L ∘ f ∘ L.symm) (L.symm ⁻¹' U) (L p) :=
    PaperLib.Dynamics.IsAdmissibleTriple.preimage_continuousLinearEquiv
      ((isAdmissibleTriple_iff f U p).mpr ⟨hU_open, hU_bdd, hf, hp⟩) L.symm
  have himg : L '' U = L.symm ⁻¹' U := L.toEquiv.image_eq_preimage_symm U
  have h1 := tauCeti_brouwerDegree_eq_dynamics_brouwerDegree_euclidean
    hadm.isOpen hadm.isBounded hadm.continuousOn hadm.notMem_image_frontier
  rw [brouwerDegree_def] at h1
  rw [← TauCeti.brouwerDegree_conj_continuousLinearEquiv L f U p, himg, h1]
  rfl

/-- Domain additivity of `TauCeti.brouwerDegree` over disjoint open subsets `U₁, U₂ ⊆ U`. -/
theorem tauCeti_brouwerDegree_add_of_disjoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {U U₁ U₂ : Set E} {p : E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (hdisj : Disjoint U₁ U₂) (hU₁U : U₁ ⊆ U) (hU₂U : U₂ ⊆ U)
    (hp : p ∉ f '' (closure U \ (U₁ ∪ U₂))) :
    TauCeti.brouwerDegree f U p =
      TauCeti.brouwerDegree f U₁ p + TauCeti.brouwerDegree f U₂ p := by
  have hpU : p ∉ f '' frontier U := by
    rintro ⟨x, hx, rfl⟩
    rw [hU_open.frontier_eq] at hx
    exact hp ⟨x, ⟨hx.1, fun hxu ↦ hx.2 (Set.union_subset hU₁U hU₂U hxu)⟩, rfl⟩
  have hp₁ : p ∉ f '' frontier U₁ := by
    rintro ⟨x, hx, rfl⟩
    rw [hU₁_open.frontier_eq] at hx
    refine hp ⟨x, ⟨closure_mono hU₁U hx.1, ?_⟩, rfl⟩
    rintro (hx₁ | hx₂)
    · exact hx.2 hx₁
    · exact Set.disjoint_left.mp (hdisj.closure_left hU₂_open) hx.1 hx₂
  have hp₂ : p ∉ f '' frontier U₂ := by
    rintro ⟨x, hx, rfl⟩
    rw [hU₂_open.frontier_eq] at hx
    refine hp ⟨x, ⟨closure_mono hU₂U hx.1, ?_⟩, rfl⟩
    rintro (hx₁ | hx₂)
    · exact Set.disjoint_left.mp (hdisj.symm.closure_left hU₁_open) hx.1 hx₁
    · exact hx.2 hx₂
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let inst : BrouwerDegreeTheory E :=
    PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv L.symm
  rw [tauCeti_brouwerDegree_eq_dynamics_brouwerDegree L hU_open hU_bdd hf hpU,
    tauCeti_brouwerDegree_eq_dynamics_brouwerDegree L hU₁_open (hU_bdd.subset hU₁U)
      (hf.mono (closure_mono hU₁U)) hp₁,
    tauCeti_brouwerDegree_eq_dynamics_brouwerDegree L hU₂_open (hU_bdd.subset hU₂U)
      (hf.mono (closure_mono hU₂U)) hp₂]
  exact @brouwerDegree_add_of_disjoint _ _ _ inst _ _ _ _ _ hU_open hU_bdd hf hU₁_open hU₂_open
    hdisj hU₁U hU₂U hp

/-- Verification of the five Browder axioms `Dynamics.IsBrouwerDegree` for
`TauCeti.brouwerDegree` on any finite-dimensional real normed space `E`. -/
theorem isBrouwerDegree_tauCeti
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsBrouwerDegree (TauCeti.brouwerDegree (E := E)) := by
  rw [isBrouwerDegree_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f g U p hfg
    exact TauCeti.brouwerDegree_congr_on (hfg.mono subset_closure)
  · intro f U p _ _ _ _ hdeg
    exact TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg
  · intro U p hU_open _ hp
    exact TauCeti.brouwerDegree_id_of_mem hU_open hp
  · intro f U U₁ U₂ p hU_open hU_bdd hf hU₁_open hU₂_open hdisj hU₁U hU₂U hp
    exact tauCeti_brouwerDegree_add_of_disjoint hU_open hU_bdd hf hU₁_open hU₂_open
      hdisj hU₁U hU₂U hp
  · intro H U y hU_open hU_bdd hH hy h_fr t ht
    rw [← TauCeti.brouwerDegree_sub_const (H t) U (y t),
      ← TauCeti.brouwerDegree_sub_const (H 0) U (y 0)]
    let G : ℝ × E → E := fun q ↦ H (q.1 * t) q.2 - y (q.1 * t)
    have hmap : Set.MapsTo (fun q : ℝ × E ↦ (q.1 * t, q.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ closure U) (Set.Icc (0 : ℝ) 1 ×ˢ closure U) := by
      rintro ⟨s, x⟩ ⟨⟨hs0, hs1⟩, hx⟩
      exact ⟨⟨mul_nonneg hs0 ht.1, (mul_le_of_le_one_left ht.1 hs1).trans ht.2⟩, hx⟩
    have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1 ×ˢ closure U) := by
      have h1 : ContinuousOn (fun q : ℝ × E ↦ H (q.1 * t) q.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ closure U) :=
        hH.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd).continuousOn hmap
      have h2 : ContinuousOn (fun q : ℝ × E ↦ y (q.1 * t))
          (Set.Icc (0 : ℝ) 1 ×ˢ closure U) :=
        hy.comp (continuous_fst.mul continuous_const).continuousOn
          (fun q hq ↦ (hmap hq).1)
      exact h1.sub h2
    have hG_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier U, G (s, x) ≠ 0 := by
      intro s hs x hx hEq
      have hst : s * t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
      exact h_fr (s * t) hst ⟨x, hx, sub_eq_zero.mp hEq⟩
    have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn hU_open hU_bdd hG_cont hG_ne
    have h0 : (fun x ↦ G (0, x)) = fun x ↦ H 0 x - y 0 := by ext x; simp [G]
    have h1 : (fun x ↦ G (1, x)) = fun x ↦ H t x - y t := by ext x; simp [G]
    rw [h0, h1] at hhom
    exact hhom.symm

/-- Product multiplicativity of `TauCeti.brouwerDegree` for `Prod.map f₁ f₂` on `U₁ ×ˢ U₂`. -/
theorem tauCeti_brouwerDegree_prodMap
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {f₁ : E₁ → E₁} {U₁ : Set E₁} {p₁ : E₁}
    {f₂ : E₂ → E₂} {U₂ : Set E₂} {p₂ : E₂}
    (hU₁_open : IsOpen U₁) (hU₁_bdd : Bornology.IsBounded U₁)
    (hf₁ : ContinuousOn f₁ (closure U₁)) (hp₁ : p₁ ∉ f₁ '' frontier U₁)
    (hU₂_open : IsOpen U₂) (hU₂_bdd : Bornology.IsBounded U₂)
    (hf₂ : ContinuousOn f₂ (closure U₂)) (hp₂ : p₂ ∉ f₂ '' frontier U₂) :
    TauCeti.brouwerDegree (Prod.map f₁ f₂) (U₁ ×ˢ U₂) (p₁, p₂) =
      TauCeti.brouwerDegree f₁ U₁ p₁ * TauCeti.brouwerDegree f₂ U₂ p₂ := by
  let d₁ := Module.finrank ℝ E₁
  let d₂ := Module.finrank ℝ E₂
  let L₁ : E₁ ≃L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let L₂ : E₂ ≃L[ℝ] EuclideanSpace ℝ (Fin d₂) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let Φ : (E₁ × E₂) ≃L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    (L₁.prodCongr L₂).trans (euclideanProdEquiv d₁ d₂).symm
  let g₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁) := L₁ ∘ f₁ ∘ L₁.symm
  let g₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂) := L₂ ∘ f₂ ∘ L₂.symm
  let V₁ : Set (EuclideanSpace ℝ (Fin d₁)) := L₁.symm ⁻¹' U₁
  let V₂ : Set (EuclideanSpace ℝ (Fin d₂)) := L₂.symm ⁻¹' U₂
  have hadm₁ : IsAdmissibleTriple g₁ V₁ (L₁ p₁) :=
    PaperLib.Dynamics.IsAdmissibleTriple.preimage_continuousLinearEquiv
      ((isAdmissibleTriple_iff f₁ U₁ p₁).mpr ⟨hU₁_open, hU₁_bdd, hf₁, hp₁⟩) L₁.symm
  have hadm₂ : IsAdmissibleTriple g₂ V₂ (L₂ p₂) :=
    PaperLib.Dynamics.IsAdmissibleTriple.preimage_continuousLinearEquiv
      ((isAdmissibleTriple_iff f₂ U₂ p₂).mpr ⟨hU₂_open, hU₂_bdd, hf₂, hp₂⟩) L₂.symm
  have hadm₁₂ : IsAdmissibleTriple (euclideanProdMap g₁ g₂) (euclideanProdSet V₁ V₂)
      (euclideanProdVec (L₁ p₁) (L₂ p₂)) :=
    hadm₁.euclideanProdMap hadm₂
  have himg₁ : L₁ '' U₁ = V₁ := L₁.toEquiv.image_eq_preimage_symm U₁
  have himg₂ : L₂ '' U₂ = V₂ := L₂.toEquiv.image_eq_preimage_symm U₂
  have himg₁₂ : Φ '' (U₁ ×ˢ U₂) = euclideanProdSet V₁ V₂ := by
    ext z
    simp only [Φ, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
      Set.mem_image, Set.mem_prod, Prod.exists, mem_euclideanProdSet_iff, V₁, V₂,
      Set.mem_preimage]
    constructor
    · rintro ⟨x₁, x₂, ⟨hx₁, hx₂⟩, rfl⟩
      simp [hx₁, hx₂]
    · rintro ⟨h1, h2⟩
      refine ⟨L₁.symm (euclideanProdEquiv d₁ d₂ z).1,
        L₂.symm (euclideanProdEquiv d₁ d₂ z).2, ⟨h1, h2⟩, ?_⟩
      simp
  have hmap : Φ ∘ Prod.map f₁ f₂ ∘ Φ.symm = euclideanProdMap g₁ g₂ := by
    ext z
    rfl
  have hp₁₂ : Φ (p₁, p₂) = euclideanProdVec (L₁ p₁) (L₂ p₂) := rfl
  rw [← TauCeti.brouwerDegree_conj_continuousLinearEquiv Φ (Prod.map f₁ f₂) (U₁ ×ˢ U₂) (p₁, p₂),
    himg₁₂, hmap, hp₁₂,
    tauCeti_brouwerDegree_eq_dynamics_brouwerDegree_euclidean
      hadm₁₂.isOpen hadm₁₂.isBounded hadm₁₂.continuousOn hadm₁₂.notMem_image_frontier,
    PaperLib.Dynamics.brouwerDegree_euclideanProdMap hadm₁ hadm₂,
    ← tauCeti_brouwerDegree_eq_dynamics_brouwerDegree_euclidean
      hadm₁.isOpen hadm₁.isBounded hadm₁.continuousOn hadm₁.notMem_image_frontier,
    ← tauCeti_brouwerDegree_eq_dynamics_brouwerDegree_euclidean
      hadm₂.isOpen hadm₂.isBounded hadm₂.continuousOn hadm₂.notMem_image_frontier,
    ← himg₁, ← himg₂,
    TauCeti.brouwerDegree_conj_continuousLinearEquiv L₁ f₁ U₁ p₁,
    TauCeti.brouwerDegree_conj_continuousLinearEquiv L₂ f₂ U₂ p₂]

/-- Product multiplicativity of `TauCeti.brouwerDegree` on `WithLp 2 (E₁ × E₂)` over a product
domain `(WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂) ⁻¹' (U₁ ×ˢ U₂)`. -/
theorem tauCeti_brouwerDegree_withLp_prodMap
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {f₁ : E₁ → E₁} {U₁ : Set E₁} {p₁ : E₁}
    {f₂ : E₂ → E₂} {U₂ : Set E₂} {p₂ : E₂}
    (hU₁_open : IsOpen U₁) (hU₁_bdd : Bornology.IsBounded U₁)
    (hf₁ : ContinuousOn f₁ (closure U₁)) (hp₁ : p₁ ∉ f₁ '' frontier U₁)
    (hU₂_open : IsOpen U₂) (hU₂_bdd : Bornology.IsBounded U₂)
    (hf₂ : ContinuousOn f₂ (closure U₂)) (hp₂ : p₂ ∉ f₂ '' frontier U₂) :
    TauCeti.brouwerDegree (WithLp.map 2 (Prod.map f₁ f₂))
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ ⁻¹' (U₁ ×ˢ U₂)) (WithLp.toLp 2 (p₁, p₂)) =
      TauCeti.brouwerDegree f₁ U₁ p₁ * TauCeti.brouwerDegree f₂ U₂ p₂ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hconj := TauCeti.brouwerDegree_conj_continuousLinearEquiv e.symm
    (Prod.map f₁ f₂) (U₁ ×ˢ U₂) (p₁, p₂)
  have himg : e.symm '' (U₁ ×ˢ U₂) = e ⁻¹' (U₁ ×ˢ U₂) :=
    e.symm.toEquiv.image_eq_preimage_symm (U₁ ×ˢ U₂)
  have hmap : (e.symm ∘ Prod.map f₁ f₂ ∘ e.symm.symm) = WithLp.map 2 (Prod.map f₁ f₂) := by
    ext x; rfl
  have hp : e.symm (p₁, p₂) = WithLp.toLp 2 (p₁, p₂) := rfl
  rw [himg, hmap, hp] at hconj
  rw [hconj]
  exact tauCeti_brouwerDegree_prodMap hU₁_open hU₁_bdd hf₁ hp₁ hU₂_open hU₂_bdd hf₂ hp₂

/-- Product multiplicativity of `TauCeti.brouwerDegree` on open balls `Metric.ball 0 r` in the
Hilbert-sum product `WithLp 2 (E₁ × E₂)` when `0` is the sole zero of `f₁` and `f₂` in
`Metric.closedBall 0 r`. -/
theorem tauCeti_brouwerDegree_withLp_prodMap_ball
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {r : ℝ} (hr : 0 < r)
    {f₁ : E₁ → E₁} (hf₁ : ContinuousOn f₁ (Metric.closedBall 0 r))
    (hf₁_zero : ∀ x₁ ∈ Metric.closedBall 0 r \ {0}, f₁ x₁ ≠ 0)
    {f₂ : E₂ → E₂} (hf₂ : ContinuousOn f₂ (Metric.closedBall 0 r))
    (hf₂_zero : ∀ x₂ ∈ Metric.closedBall 0 r \ {0}, f₂ x₂ ≠ 0) :
    TauCeti.brouwerDegree (WithLp.map 2 (Prod.map f₁ f₂))
      (Metric.ball (0 : WithLp 2 (E₁ × E₂)) r) 0 =
      TauCeti.brouwerDegree f₁ (Metric.ball 0 r) 0 *
        TauCeti.brouwerDegree f₂ (Metric.ball 0 r) 0 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  let F : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) := WithLp.map 2 (Prod.map f₁ f₂)
  let W : Set (WithLp 2 (E₁ × E₂)) := Metric.ball 0 (r / 2)
  let B₂ : Set (WithLp 2 (E₁ × E₂)) := Metric.ball 0 r
  let P₂ : Set (WithLp 2 (E₁ × E₂)) := e ⁻¹' (Metric.ball 0 r ×ˢ Metric.ball 0 r)
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hWB₂ : W ⊆ B₂ := Metric.ball_subset_ball (half_le_self hr.le)
  have hWP₂ : W ⊆ P₂ := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      exact (WithLp.norm_fst_le E₁ x).trans_lt (hx.trans (half_lt_self hr))
    · rw [mem_ball_zero_iff]
      exact (WithLp.norm_snd_le E₁ x).trans_lt (hx.trans (half_lt_self hr))
  have hF_zero : ∀ x : WithLp 2 (E₁ × E₂), ‖x.fst‖ ≤ r → ‖x.snd‖ ≤ r → F x = 0 → x ∈ W := by
    intro x hx₁ hx₂ hFx
    have hfx₁ : f₁ x.fst = 0 := congrArg WithLp.fst hFx
    have hfx₂ : f₂ x.snd = 0 := congrArg WithLp.snd hFx
    have hx₁_zero : x.fst = 0 := by
      by_contra hne
      exact hf₁_zero x.fst ⟨mem_closedBall_zero_iff.mpr hx₁, hne⟩ hfx₁
    have hx₂_zero : x.snd = 0 := by
      by_contra hne
      exact hf₂_zero x.snd ⟨mem_closedBall_zero_iff.mpr hx₂, hne⟩ hfx₂
    have hx_zero : x = 0 :=
      e.injective (Prod.ext (by simpa [e] using hx₁_zero) (by simpa [e] using hx₂_zero))
    rw [hx_zero]
    exact Metric.mem_ball_self (half_pos hr)
  have hclP₂ : closure P₂ =
      e ⁻¹' (closure (Metric.ball (0 : E₁) r) ×ˢ closure (Metric.ball (0 : E₂) r)) := by
    refine Set.Subset.antisymm (closure_minimal
      (Set.preimage_mono (Set.prod_mono subset_closure subset_closure))
      ((isClosed_closure.prod isClosed_closure).preimage e.continuous)) ?_
    intro x hx
    change e x ∈ closure (Metric.ball (0 : E₁) r) ×ˢ closure (Metric.ball (0 : E₂) r) at hx
    rw [← closure_prod_eq] at hx
    have hx' := image_closure_subset_closure_image e.symm.continuous ⟨e x, hx, rfl⟩
    simp only [e.symm_apply_apply] at hx'
    refine closure_mono ?_ hx'
    rintro _ ⟨z, hz, rfl⟩
    simpa [P₂] using hz
  have hF_cont_P₂ : ContinuousOn F (closure P₂) := by
    rw [hclP₂]
    have hcomp : ContinuousOn (Prod.map f₁ f₂ ∘ e)
        (e ⁻¹' (closure (Metric.ball (0 : E₁) r) ×ˢ closure (Metric.ball (0 : E₂) r))) :=
      ((hf₁.mono closure_ball_subset_closedBall).prodMap
        (hf₂.mono closure_ball_subset_closedBall)).comp e.continuous.continuousOn fun _ hx ↦ hx
    exact e.symm.continuous.comp_continuousOn hcomp
  have hF_cont_B₂ : ContinuousOn F (closure B₂) := by
    refine hF_cont_P₂.mono (closure_mono fun x hx ↦ ?_)
    rw [mem_ball_zero_iff] at hx
    exact ⟨mem_ball_zero_iff.mpr ((WithLp.norm_fst_le E₁ x).trans_lt hx),
      mem_ball_zero_iff.mpr ((WithLp.norm_snd_le E₁ x).trans_lt hx)⟩
  have hzeros_B₂ : ∀ x ∈ closure B₂, F x = 0 → x ∈ W := by
    intro x hx hFx
    have hx_norm : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx)
    exact hF_zero x ((WithLp.norm_fst_le E₁ x).trans hx_norm)
      ((WithLp.norm_snd_le E₁ x).trans hx_norm) hFx
  have hzeros_P₂ : ∀ x ∈ closure P₂, F x = 0 → x ∈ W := by
    intro x hx hFx
    rw [hclP₂] at hx
    have hx₁ : ‖(e x).1‖ ≤ r :=
      mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx.1)
    have hx₂ : ‖(e x).2‖ ≤ r :=
      mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx.2)
    exact hF_zero x hx₁ hx₂ hFx
  have hP₂_open : IsOpen P₂ := (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage e.continuous
  have hP₂_bdd : Bornology.IsBounded P₂ :=
    e.antilipschitzWith.isBounded_preimage (Metric.isBounded_ball.prod Metric.isBounded_ball)
  have hp₁ : (0 : E₁) ∉ f₁ '' frontier (Metric.ball 0 r) := by
    rintro ⟨x₁, hx₁, hfx₁⟩
    have hxs : x₁ ∈ Metric.sphere (0 : E₁) r := frontier_ball_subset_sphere hx₁
    refine hf₁_zero x₁ ⟨Metric.sphere_subset_closedBall hxs, fun h0 ↦ hr.ne' ?_⟩ hfx₁
    have h := mem_sphere_zero_iff_norm.mp hxs
    rw [h0, norm_zero] at h
    exact h.symm
  have hp₂ : (0 : E₂) ∉ f₂ '' frontier (Metric.ball 0 r) := by
    rintro ⟨x₂, hx₂, hfx₂⟩
    have hxs : x₂ ∈ Metric.sphere (0 : E₂) r := frontier_ball_subset_sphere hx₂
    refine hf₂_zero x₂ ⟨Metric.sphere_subset_closedBall hxs, fun h0 ↦ hr.ne' ?_⟩ hfx₂
    have h := mem_sphere_zero_iff_norm.mp hxs
    rw [h0, norm_zero] at h
    exact h.symm
  have hzero_lp : WithLp.toLp 2 ((0 : E₁), (0 : E₂)) = (0 : WithLp 2 (E₁ × E₂)) := rfl
  rw [← TauCeti.brouwerDegree_subset_of_zeros_subset
      hW_open Metric.isOpen_ball hWB₂ Metric.isBounded_ball hF_cont_B₂ hzeros_B₂,
    TauCeti.brouwerDegree_subset_of_zeros_subset
      hW_open hP₂_open hWP₂ hP₂_bdd hF_cont_P₂ hzeros_P₂]
  simpa only [F, P₂, e, hzero_lp] using tauCeti_brouwerDegree_withLp_prodMap
    Metric.isOpen_ball Metric.isBounded_ball (hf₁.mono closure_ball_subset_closedBall) hp₁
    Metric.isOpen_ball Metric.isBounded_ball (hf₂.mono closure_ball_subset_closedBall) hp₂

end DegreeEquivalenceAndProperties

end Dynamics
