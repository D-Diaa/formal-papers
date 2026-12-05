module

public import PaperLib.Optimization.Control.NonlinearObservability.Defs

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Analytic.Inverse

/-!
# Hermann–Krener Observability Rank Theorems and Anguelova Truncation

Pointwise and generic real-analytic observability rank criteria for continuous-time control-affine
systems $\dot{x} = h_0(x) + \sum_{i=1}^k u_i h_i(x)$, $y = g(x)$ on open subsets of $\mathbb{R}^n$,
following Hermann and Krener (1977) and Anguelova (2004).

## Main declarations (in `namespace PaperLib.Dynamics`)

- **Hermann–Krener pointwise & generic observability criteria**:
  - `ControlAffineODE.isLocallyWeaklyObservableAt_of_finrank_obsCodist_eq`
  - `ControlAffineODE.not_isLocallyWeaklyObservableAt_on_open_of_genericObsRank_lt`
  - `ControlAffineODE.genericObsRank_eq_of_dense_isLocallyWeaklyObservableAt`
  - `ControlAffineODE.isGenericallyLocallyWeaklyObservable_iff_genericObsRank_eq`,
    `ControlAffineODE.isGenericallyLocallyWeaklyObservable_iff_exists_finrank_obsCodist_eq`
- **Anguelova rank stabilization & autonomous NOM truncation**:
  - `PaperLib.Dynamics.genericNOMRank`, `PaperLib.Dynamics.genericNOMRank_mono`,
    `PaperLib.Dynamics.genericNOMRank_le_genericObsRank`, `PaperLib.Dynamics.genericNOMRank_le_n`
  - `PaperLib.Dynamics.genericObsRank_autonomous_eq_of_genericNOMRank_succ_eq`
  - `PaperLib.Dynamics.genericNOMRank_pred_eq_genericObsRank`,
    `PaperLib.Dynamics.genericNOMRank_self_eq_genericObsRank`
  - `PaperLib.Dynamics.isLocallyWeaklyObservableAt_autonomous_of_rank_iterLieObsMatrix_eq`
  - `PaperLib.Dynamics.isGenericallyLocallyWeaklyObservable_autonomous_iff_genericNOMRank_eq`
  - `PaperLib.Dynamics.isGenericallyLocallyWeaklyObservable_autonomous_iff_exists_rank_eq`
- **Kalman linear equivalence & sharpness witnesses**:
  - `PaperLib.Dynamics.isGenericallyLocallyWeaklyObservable_mulVec_iff_rank_eq`
  - `PaperLib.Dynamics.exists_disconnected_genericObsRank_eq_not_genericallyLocallyWeaklyObservable`
  - `PaperLib.Dynamics.bilinearWitnessDrift`, `PaperLib.Dynamics.bilinearWitnessOutput`,
    `PaperLib.Dynamics.rank_iterLieObsMatrix_bilinearWitness_one_zero`,
    `PaperLib.Dynamics.isGenericallyLocallyWeaklyObservable_bilinearWitness`,
    `PaperLib.Dynamics.rank_iterLieObsMatrix_bilinearWitness_zero`,
    `PaperLib.Dynamics.not_isLocallyWeaklyObservableAt_bilinearWitness_zero`
-/

public section

open scoped ContDiff Matrix Topology

namespace PaperLib.Dynamics

/-! ### Private linear-algebra, determinant, and constant-rank straightening infrastructure -/

private lemma finrank_clm_fin_eq (n : ℕ) : Module.finrank ℝ ((Fin n → ℝ) →L[ℝ] ℝ) = n := by
  rw [(clmToVecLinearEquiv n).finrank_eq, Module.finrank_fin_fun]

private lemma exists_mem_linearIndependent_fderiv_of_finrank_eq {n d : ℕ}
    {S : Set ((Fin n → ℝ) → ℝ)} {x : Fin n → ℝ}
    (hd : Module.finrank ℝ (Submodule.span ℝ ((fun φ ↦ fderiv ℝ φ x) '' S)) = d) :
    ∃ φ : Fin d → (Fin n → ℝ) → ℝ, (∀ a, φ a ∈ S) ∧
      LinearIndependent ℝ (fun a ↦ fderiv ℝ (φ a) x) ∧
      Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ (φ a) x) =
        Submodule.span ℝ ((fun ψ ↦ fderiv ℝ ψ x) '' S) := by
  have : FiniteDimensional ℝ ((Fin n → ℝ) →L[ℝ] ℝ) :=
    LinearEquiv.finiteDimensional (clmToVecLinearEquiv n).symm
  set T : Set ((Fin n → ℝ) →L[ℝ] ℝ) := (fun ψ ↦ fderiv ℝ ψ x) '' S
  obtain ⟨L, hL_mem, hL_span, hL_li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ T
  let e : Fin d ≃ Fin (Module.finrank ℝ (Submodule.span ℝ T)) := finCongr hd.symm
  choose φ hφ_mem hφ_eq using fun a : Fin d ↦ hL_mem (e a)
  have hfun : (fun a ↦ fderiv ℝ (φ a) x) = L ∘ e := funext hφ_eq
  exact ⟨φ, hφ_mem, hfun ▸ hL_li.comp e e.injective,
    by rw [hfun, e.surjective.range_comp]; exact hL_span⟩

private lemma analyticOnNhd_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)} (hF : ∀ i ∈ s, AnalyticOnNhd ℝ (F i) M) :
    AnalyticOnNhd ℝ (fun x ↦ ∏ i ∈ s, F i x) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const (v := (1 : ℝ))
  | @insert a s ha ih =>
    simpa [Finset.prod_insert ha] using (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_det {n p : ℕ} {J : (Fin n → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    {M : Set (Fin n → ℝ)} (hJ : ∀ a b : Fin p, AnalyticOnNhd ℝ (fun x ↦ J x a b) M) :
    AnalyticOnNhd ℝ (fun x ↦ (J x).det) M := by
  have hfn : (fun x ↦ (J x).det) = fun x ↦
      ∑ σ ∈ Finset.univ, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a ∈ Finset.univ, J x (σ a) a := by
    ext x; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  exact Finset.analyticOnNhd_fun_sum Finset.univ fun σ _ ↦
    analyticOnNhd_const.mul (analyticOnNhd_finset_prod Finset.univ fun a _ ↦ hJ (σ a) a)

private lemma linearIndependent_fderiv_iff_det_ne_zero {n : ℕ}
    (φ : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    LinearIndependent ℝ (fun a : Fin n ↦ fderiv ℝ (φ a) x) ↔
      (Matrix.of fun a j : Fin n ↦ fderiv ℝ (φ a) x (Pi.single j 1)).det ≠ 0 := by
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a j ↦ fderiv ℝ (φ a) x (Pi.single j 1)
  have hrow : J.row = (clmToVecLinearEquiv n) ∘ (fun a : Fin n ↦ fderiv ℝ (φ a) x) := rfl
  rw [← J.nonsingular_iff_det_ne_zero, ← J.linearIndependent_row_iff, hrow]
  exact ((clmToVecLinearEquiv n).linearIndependent_iff_of_injOn
    (clmToVecLinearEquiv n).injective.injOn).symm

private lemma exists_cols_minor_det_ne_zero {n q : ℕ} {ψ : Fin q → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hli : LinearIndependent ℝ (fun a : Fin q ↦ fderiv ℝ (ψ a) x)) :
    ∃ cols : Fin q → Fin n,
      (Matrix.of fun a b : Fin q ↦ fderiv ℝ (ψ a) x (Pi.single (cols b) 1)).det ≠ 0 := by
  set B : Matrix (Fin q) (Fin n) ℝ := Matrix.of fun a j ↦ fderiv ℝ (ψ a) x (Pi.single j 1)
  have hBrow : B.row = (clmToVecLinearEquiv n) ∘ (fun a : Fin q ↦ fderiv ℝ (ψ a) x) := rfl
  have hli_row : LinearIndependent ℝ B.row := hBrow ▸
    ((clmToVecLinearEquiv n).linearIndependent_iff_of_injOn
      (clmToVecLinearEquiv n).injective.injOn).mpr hli
  have hcol_rank : Module.finrank ℝ (Submodule.span ℝ (Set.range B.col)) = q := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
      finrank_span_eq_card hli_row, Fintype.card_fin]
  obtain ⟨v, hv_mem, -, hv_li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range B.col)
  let e : Fin q ≃ Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range B.col))) :=
    finCongr hcol_rank.symm
  choose cols hcols using fun b : Fin q ↦ hv_mem (e b)
  refine ⟨cols, ?_⟩
  set M₀ : Matrix (Fin q) (Fin q) ℝ :=
    Matrix.of fun a b ↦ fderiv ℝ (ψ a) x (Pi.single (cols b) 1)
  have hM₀_col : M₀.col = v ∘ e := by ext b a; exact congr_fun (hcols b) a
  rw [← M₀.nonsingular_iff_det_ne_zero, ← M₀.linearIndependent_col_iff, hM₀_col]
  exact hv_li.comp e e.injective

private structure StraightenedChart {n d : ℕ} (φ : Fin d → (Fin n → ℝ) → ℝ)
    (M : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) where
  Θ : OpenPartialHomeomorph (Fin n → ℝ) ((Fin d → ℝ) × (Fin (n - d) → ℝ))
  projCompl : (Fin n → ℝ) →L[ℝ] (Fin (n - d) → ℝ)
  radius : ℝ
  radius_pos : 0 < radius
  coe_eq : ⇑Θ = fun x ↦ ((fun a ↦ φ a x) - (fun a ↦ φ a x₀), projCompl x - projCompl x₀)
  mem_source : x₀ ∈ Θ.source
  source_subset : Θ.source ⊆ M
  ball_prod_subset_target :
    Metric.ball (0 : Fin d → ℝ) radius ×ˢ Metric.ball (0 : Fin (n - d) → ℝ) radius ⊆ Θ.target
  analyticOnNhd_symm : AnalyticOnNhd ℝ Θ.symm Θ.target

namespace StraightenedChart

private abbrev ballY {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀) : Set (Fin d → ℝ) := Metric.ball 0 C.radius

private abbrev ballZ {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀) : Set (Fin (n - d) → ℝ) :=
  Metric.ball 0 C.radius

private def domain {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀) : Set (Fin n → ℝ) :=
  C.Θ.symm '' (C.ballY ×ˢ C.ballZ)

private lemma isOpen_domain {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀) : IsOpen C.domain :=
  C.Θ.isOpen_image_symm_of_subset_target (Metric.isOpen_ball.prod Metric.isOpen_ball)
    C.ball_prod_subset_target

private lemma domain_subset {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀) : C.domain ⊆ M := by
  rintro _ ⟨p, hp, rfl⟩; exact C.source_subset (C.Θ.map_target (C.ball_prod_subset_target hp))

private lemma self_mem_domain {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀) : x₀ ∈ C.domain := by
  refine ⟨(0, 0), Set.mk_mem_prod (Metric.mem_ball_self C.radius_pos)
    (Metric.mem_ball_self C.radius_pos), ?_⟩
  have h0 : C.Θ x₀ = (0, 0) := by simp [C.coe_eq]
  rw [← h0, C.Θ.left_inv C.mem_source]

private lemma analyticOnNhd_comp_symm_zero {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : (Fin n → ℝ) → F}
    (hh : AnalyticOnNhd ℝ h M) :
    AnalyticOnNhd ℝ (fun y : Fin d → ℝ ↦ h (C.Θ.symm (y, 0))) C.ballY := by
  intro y hy
  have hmem_prod := Set.mk_mem_prod hy
    (Metric.mem_ball_self (x := (0 : Fin (n - d) → ℝ)) C.radius_pos)
  have hsymm : AnalyticAt ℝ (C.Θ.symm ∘ ContinuousLinearMap.inl ℝ _ _) y :=
    AnalyticAt.comp (C.analyticOnNhd_symm (y, 0) (C.ball_prod_subset_target hmem_prod))
      ((ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin (n - d) → ℝ)).analyticAt y)
  exact AnalyticAt.comp (hh (C.Θ.symm (y, 0)) (C.domain_subset ⟨(y, 0), hmem_prod, rfl⟩)) hsymm

private lemma phi_symm_apply {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀) {y : Fin d → ℝ} {z : Fin (n - d) → ℝ}
    (hy : y ∈ C.ballY) (hz : z ∈ C.ballZ) (a : Fin d) :
    φ a (C.Θ.symm (y, z)) = y a + φ a x₀ := by
  have hrt := C.Θ.right_inv (C.ball_prod_subset_target (Set.mk_mem_prod hy hz))
  rw [C.coe_eq] at hrt
  have ha := congr_fun (congr_arg Prod.fst hrt) a
  simp only [Pi.sub_apply] at ha
  linarith

private lemma coords_mem_of_mem_domain {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀) {x : Fin n → ℝ}
    (hx : x ∈ C.domain) :
    ((fun a ↦ φ a x) - (fun a ↦ φ a x₀)) ∈ C.ballY ∧
      (C.projCompl x - C.projCompl x₀) ∈ C.ballZ ∧
      C.Θ.symm ((fun a ↦ φ a x) - (fun a ↦ φ a x₀), C.projCompl x - C.projCompl x₀) = x := by
  obtain ⟨⟨y, z⟩, hmem, rfl⟩ := hx
  rcases Set.mem_prod.mp hmem with ⟨hy, hz⟩
  have hrt := C.Θ.right_inv (C.ball_prod_subset_target hmem)
  rw [C.coe_eq] at hrt; dsimp only at hrt
  have h1 : (fun a ↦ φ a (C.Θ.symm (y, z))) - (fun a ↦ φ a x₀) = y := congr_arg Prod.fst hrt
  have h2 : C.projCompl (C.Θ.symm (y, z)) - C.projCompl x₀ = z := congr_arg Prod.snd hrt
  rw [h1, h2]
  exact ⟨hy, hz, rfl⟩

private lemma linearIndependent_fderiv_on_domain {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀)
    (hφ : ∀ a, AnalyticOnNhd ℝ (φ a) M) {x : Fin n → ℝ} (hx : x ∈ C.domain) :
    LinearIndependent ℝ (fun a : Fin d ↦ fderiv ℝ (φ a) x) := by
  obtain ⟨⟨y, z⟩, hmem, rfl⟩ := hx
  rcases Set.mem_prod.mp hmem with ⟨hy, hz⟩
  have hpt : (y, z) ∈ C.Θ.target := C.ball_prod_subset_target hmem
  have hxM : C.Θ.symm (y, z) ∈ M := C.source_subset (C.Θ.map_target hpt)
  have hcomp_symm : HasFDerivAt (fun y' : Fin d → ℝ ↦ C.Θ.symm (y', z))
      ((fderiv ℝ C.Θ.symm (y, z)).comp (ContinuousLinearMap.inl ℝ _ _)) y :=
    (C.analyticOnNhd_symm (y, z) hpt).differentiableAt.hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y z)
  have hright : ∀ a b : Fin d,
      fderiv ℝ (φ a) (C.Θ.symm (y, z))
        (fderiv ℝ C.Θ.symm (y, z) (Pi.single b 1, 0)) =
        Pi.single (M := fun _ : Fin d ↦ ℝ) b 1 a := fun a b ↦ by
    have hd1 : HasFDerivAt (fun y' : Fin d → ℝ ↦ φ a (C.Θ.symm (y', z)))
        ((fderiv ℝ (φ a) (C.Θ.symm (y, z))).comp
          ((fderiv ℝ C.Θ.symm (y, z)).comp (ContinuousLinearMap.inl ℝ _ _))) y :=
      (hφ a _ hxM).differentiableAt.hasFDerivAt.comp y hcomp_symm
    have hev : (fun y' : Fin d → ℝ ↦ φ a (C.Θ.symm (y', z))) =ᶠ[𝓝 y] fun y' ↦ y' a + φ a x₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y' hy'
      exact C.phi_symm_apply hy' hz a
    have hd2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a).hasFDerivAt
      (x := y)).add_const (φ a x₀)
    have hfd_eq := hd1.unique (hd2.congr_of_eventuallyEq hev)
    simpa using DFunLike.congr_fun hfd_eq (Pi.single b 1)
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have eval_b := DFunLike.congr_fun hc (fderiv ℝ C.Θ.symm (y, z) (Pi.single b 1, 0))
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, zero_apply, hright] at eval_b
  simpa [Pi.single_apply] using eval_b

private lemma eq_symm_zero_of_fderiv_mem_span {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (C : StraightenedChart φ M x₀)
    (hφ : ∀ a, AnalyticOnNhd ℝ (φ a) M) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : DifferentiableOn ℝ ψ C.domain)
    (hspan : ∀ x ∈ C.domain,
      fderiv ℝ ψ x ∈ Submodule.span ℝ (Set.range fun a : Fin d ↦ fderiv ℝ (φ a) x)) :
    (∀ y ∈ C.ballY, ∀ z ∈ C.ballZ, ψ (C.Θ.symm (y, z)) = ψ (C.Θ.symm (y, 0))) ∧
      ∀ x ∈ C.domain, ψ x = ψ (C.Θ.symm ((fun a ↦ φ a x) - (fun a ↦ φ a x₀), 0)) := by
  have hmain : ∀ y ∈ C.ballY, ∀ z ∈ C.ballZ, ψ (C.Θ.symm (y, z)) = ψ (C.Θ.symm (y, 0)) := by
    intro y hy z hz
    set g : (Fin (n - d) → ℝ) → ℝ := fun z' ↦ ψ (C.Θ.symm (y, z'))
    have hg_diff : ∀ z' ∈ C.ballZ,
        HasFDerivAt g ((fderiv ℝ ψ (C.Θ.symm (y, z'))).comp
          ((fderiv ℝ C.Θ.symm (y, z')).comp (ContinuousLinearMap.inr ℝ _ _))) z' := by
      intro z' hz'
      have hpt : (y, z') ∈ C.Θ.target := C.ball_prod_subset_target (Set.mk_mem_prod hy hz')
      have hx_dom : C.Θ.symm (y, z') ∈ C.domain := ⟨(y, z'), Set.mk_mem_prod hy hz', rfl⟩
      exact ((hψ _ hx_dom).differentiableAt (C.isOpen_domain.mem_nhds hx_dom)).hasFDerivAt.comp z'
        ((C.analyticOnNhd_symm (y, z') hpt).differentiableAt.hasFDerivAt.comp z'
          (hasFDerivAt_prodMk_right y z'))
    have hφ_zero : ∀ z' ∈ C.ballZ, ∀ a : Fin d, ∀ w : Fin (n - d) → ℝ,
        fderiv ℝ (φ a) (C.Θ.symm (y, z')) (fderiv ℝ C.Θ.symm (y, z') (0, w)) = 0 := by
      intro z' hz' a w
      have hpt : (y, z') ∈ C.Θ.target := C.ball_prod_subset_target (Set.mk_mem_prod hy hz')
      have hxM : C.Θ.symm (y, z') ∈ M := C.source_subset (C.Θ.map_target hpt)
      have hd1 : HasFDerivAt (fun z'' : Fin (n - d) → ℝ ↦ φ a (C.Θ.symm (y, z'')))
          ((fderiv ℝ (φ a) (C.Θ.symm (y, z'))).comp
            ((fderiv ℝ C.Θ.symm (y, z')).comp (ContinuousLinearMap.inr ℝ _ _))) z' :=
        (hφ a _ hxM).differentiableAt.hasFDerivAt.comp z'
          ((C.analyticOnNhd_symm (y, z') hpt).differentiableAt.hasFDerivAt.comp z'
            (hasFDerivAt_prodMk_right y z'))
      have hev : (fun z'' : Fin (n - d) → ℝ ↦ φ a (C.Θ.symm (y, z''))) =ᶠ[𝓝 z']
          fun _ ↦ y a + φ a x₀ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with z'' hz''
        exact C.phi_symm_apply hy hz'' a
      have hfd_eq := hd1.unique ((hasFDerivAt_const (y a + φ a x₀) z').congr_of_eventuallyEq hev)
      simpa using DFunLike.congr_fun hfd_eq w
    have hgfderiv : C.ballZ.EqOn (fderiv ℝ g) 0 := by
      intro z' hz'
      rw [(hg_diff z' hz').fderiv]
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      set v : Fin n → ℝ := fderiv ℝ C.Θ.symm (y, z') (0, w)
      have hmem := hspan (C.Θ.symm (y, z')) ⟨(y, z'), Set.mk_mem_prod hy hz', rfl⟩
      exact Submodule.span_induction (R := ℝ) (p := fun L _ ↦ L v = 0)
        (by rintro L ⟨a, rfl⟩; exact hφ_zero z' hz' a w) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ hL ↦ by simp [hL]) hmem
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball 0 C.radius).isPreconnected
      (fun z' hz' ↦ (hg_diff z' hz').differentiableAt.differentiableWithinAt)
      hgfderiv hz (Metric.mem_ball_self C.radius_pos)
  refine ⟨hmain, fun x hx ↦ ?_⟩
  obtain ⟨hy, hz, hsymm⟩ := C.coords_mem_of_mem_domain hx
  exact (congr_arg ψ hsymm.symm).trans (hmain _ hy _ hz)

end StraightenedChart

private lemma exists_straightenedChart {n d : ℕ} {φ : Fin d → (Fin n → ℝ) → ℝ}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hM : IsOpen M) (hx₀ : x₀ ∈ M)
    (hφ : ∀ a, AnalyticOnNhd ℝ (φ a) M)
    (hli : LinearIndependent ℝ (fun a : Fin d ↦ fderiv ℝ (φ a) x₀)) :
    Nonempty (StraightenedChart φ M x₀) := by
  have : FiniteDimensional ℝ ((Fin n → ℝ) →L[ℝ] ℝ) :=
    LinearEquiv.finiteDimensional (clmToVecLinearEquiv n).symm
  have hd_le : d ≤ n := by
    have hc := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_clm_fin_eq] at hc
  set S₁ : Submodule ℝ ((Fin n → ℝ) →L[ℝ] ℝ) :=
    Submodule.span ℝ (Set.range fun a : Fin d ↦ fderiv ℝ (φ a) x₀)
  have hfin_S₁ : Module.finrank ℝ S₁ = d := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨S₂, hcompl⟩ := S₁.exists_isCompl
  have hfin_S₂ : Module.finrank ℝ S₂ = n - d := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hfin_S₁, finrank_clm_fin_eq] at hsum; omega
  let b₂ := Module.finBasisOfFinrankEq ℝ S₂ hfin_S₂
  let projCompl : (Fin n → ℝ) →L[ℝ] (Fin (n - d) → ℝ) :=
    ContinuousLinearMap.pi fun b : Fin (n - d) ↦ (b₂ b : (Fin n → ℝ) →L[ℝ] ℝ)
  set Φ : (Fin n → ℝ) → (Fin d → ℝ) := fun x a ↦ φ a x
  set G : (Fin n → ℝ) → (Fin d → ℝ) × (Fin (n - d) → ℝ) :=
    fun x ↦ (Φ x - Φ x₀, projCompl x - projCompl x₀)
  have hG_an : AnalyticOnNhd ℝ G M := fun x hx ↦
    (((analyticOnNhd_pi_iff.mpr hφ) x hx).sub analyticAt_const).prod
      ((projCompl.analyticAt x).sub analyticAt_const)
  set L₀ : (Fin n → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin (n - d) → ℝ) :=
    (ContinuousLinearMap.pi fun a : Fin d ↦ fderiv ℝ (φ a) x₀).prod projCompl
  have hG_fderiv : HasFDerivAt G L₀ x₀ :=
    ((hasFDerivAt_pi.mpr fun a ↦ (hφ a x₀ hx₀).differentiableAt.hasFDerivAt).sub_const
      (Φ x₀)).prodMk ((projCompl.hasFDerivAt (x := x₀)).sub_const (projCompl x₀))
  have hL₀_inj : Function.Injective L₀.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv1 : ∀ a : Fin d, fderiv ℝ (φ a) x₀ v = 0 := fun a ↦
      congr_fun (congr_arg Prod.fst hv) a
    have hv2 : ∀ b : Fin (n - d), (b₂ b : (Fin n → ℝ) →L[ℝ] ℝ) v = 0 := fun b ↦
      congr_fun (congr_arg Prod.snd hv) b
    have hS₁_zero : ∀ μ ∈ S₁, μ v = 0 := fun μ hμ ↦
      Submodule.span_induction (R := ℝ) (p := fun μ _ ↦ μ v = 0)
        (by rintro _ ⟨a, rfl⟩; exact hv1 a) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hμ
    have hS₂_zero : ∀ μ ∈ S₂, μ v = 0 := fun μ hμ ↦ by
      have hcoe := congr_arg S₂.subtype (b₂.sum_repr ⟨μ, hμ⟩)
      rw [map_sum] at hcoe
      simp only [map_smul, Submodule.subtype_apply] at hcoe
      rw [← hcoe]; simp [hv2]
    ext j
    have htop : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j ∈ S₁ ⊔ S₂ := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hsum⟩ := Submodule.mem_sup.mp htop
    calc v j = ContinuousLinearMap.proj (R := ℝ) j v := rfl
      _ = (μ₁ + μ₂) v := by rw [← hsum]
      _ = 0 := by simp [hS₁_zero μ₁ hμ₁, hS₂_zero μ₂ hμ₂]
  have hfin_cod : Module.finrank ℝ ((Fin d → ℝ) × (Fin (n - d) → ℝ)) =
      Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun]; omega
  let L_equiv : (Fin n → ℝ) ≃L[ℝ] (Fin d → ℝ) × (Fin (n - d) → ℝ) :=
    (LinearEquiv.ofBijective L₀.toLinearMap
      ⟨hL₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_cod.symm).mp
        hL₀_inj⟩).toContinuousLinearEquiv
  have hfderiv_eq : fderiv ℝ G x₀ = (L_equiv : (Fin n → ℝ) →L[ℝ] _) := by
    rw [hG_fderiv.fderiv]; ext v <;> rfl
  obtain ⟨Θ, hΘ_coe, hx₀_src, hsrc_sub, -, hsymm_an⟩ :=
    (hG_an x₀ hx₀).exists_openPartialHomeomorph hfderiv_eq (hM.mem_nhds hx₀)
  have h0_tgt : ((0 : Fin d → ℝ), (0 : Fin (n - d) → ℝ)) ∈ Θ.target := by
    have h0 : Θ x₀ = (0, 0) := by simp [hΘ_coe, G]
    rw [← h0]; exact Θ.map_source hx₀_src
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Θ.open_target (0, 0) h0_tgt
  exact ⟨⟨Θ, projCompl, r, hr, hΘ_coe, hx₀_src, hsrc_sub,
    (ball_prod_same (0 : Fin d → ℝ) (0 : Fin (n - d) → ℝ) r).trans_subset hball, hsymm_an⟩⟩

/-! ### Carathéodory Lipschitz chain rule for observation pullbacks -/

private lemma exists_bound_and_intervalIntegrable_rhs {n k m : ℕ} {sys : ControlAffineODE n k m}
    {u : ℝ → Fin k → ℝ} {γ : ℝ → Fin n → ℝ} {U : Set (Fin n → ℝ)} {T : ℝ}
    (hd : ContinuousOn sys.drift U) (hc : ∀ i : Fin k, ContinuousOn (sys.control i) U)
    (hu : IsBoundedMeasurableInputOn u T) (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hγU : ∀ t ∈ Set.Icc 0 T, γ t ∈ U) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc 0 T, ‖sys.rhs (γ s) (u s)‖ ≤ C) ∧
      ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T,
        IntervalIntegrable (fun s ↦ sys.rhs (γ s) (u s)) MeasureTheory.volume a b := by
  rw [isBoundedMeasurableInputOn_def] at hu
  obtain ⟨hmu, B, hB⟩ := hu
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.comp hγ hγU)
  choose Cᵢ hCᵢ using fun i : Fin k ↦
    isCompact_Icc.exists_bound_of_continuousOn ((hc i).comp hγ hγU)
  set C : ℝ := max C₀ 0 + max B 0 * ∑ i : Fin k, max (Cᵢ i) 0
  have hC_bd : ∀ s ∈ Set.Icc 0 T, ‖sys.rhs (γ s) (u s)‖ ≤ C := fun s hs ↦ by
    rw [ControlAffineODE.rhs_apply]
    calc ‖sys.drift (γ s) + ∑ i : Fin k, u s i • sys.control i (γ s)‖
        ≤ ‖sys.drift (γ s)‖ + ∑ i : Fin k, ‖u s i • sys.control i (γ s)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ max C₀ 0 + ∑ i : Fin k, max B 0 * max (Cᵢ i) 0 := by
          refine add_le_add ((hC₀ s hs).trans (le_max_left _ _)) (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul]
          exact mul_le_mul (((norm_le_pi_norm (u s) i).trans (hB s hs)).trans (le_max_left _ _))
            ((hCᵢ i s hs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      _ = C := by simp only [C, ← Finset.mul_sum]
  refine ⟨⟨C, by positivity, hC_bd⟩, fun a ha b hb ↦ ?_⟩
  have hsub : Set.uIcc a b ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb
  have hdrift_m : MeasureTheory.AEStronglyMeasurable (fun s ↦ sys.drift (γ s))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    ((hd.comp hγ hγU).mono (Set.uIoc_subset_uIcc.trans hsub)).aestronglyMeasurable
      measurableSet_uIoc
  have hsum_m : MeasureTheory.AEStronglyMeasurable
      (fun s ↦ ∑ i : Fin k, u s i • sys.control i (γ s))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (((continuous_apply i).measurable.comp hmu).aestronglyMeasurable).smul
        (((hc i).comp hγ hγU).mono (Set.uIoc_subset_uIcc.trans hsub) |>.aestronglyMeasurable
          measurableSet_uIoc)
  have hrhs_m : MeasureTheory.AEStronglyMeasurable (fun s ↦ sys.rhs (γ s) (u s))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (hdrift_m.add hsum_m).congr (.of_forall fun s ↦ (sys.rhs_apply (γ s) (u s)).symm)
  rw [intervalIntegrable_iff]
  refine (intervalIntegrable_iff.mp
    (intervalIntegrable_const (μ := MeasureTheory.volume) (a := a) (b := b) (c := C))).mono'
    hrhs_m ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
  exact hC_bd s (hsub (Set.uIoc_subset_uIcc hs))

private lemma integral_fderiv_rhs_eq_sub {n k m : ℕ} {sys : ControlAffineODE n k m}
    {M V : Set (Fin n → ℝ)} {u : ℝ → Fin k → ℝ} {γ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {T : ℝ} {φ : (Fin n → ℝ) → ℝ} (hM : IsOpen M) (hsys : sys.IsAnalyticOn M) (hVM : V ⊆ M)
    (hφ : AnalyticOnNhd ℝ φ M) (hu : IsBoundedMeasurableInputOn u T)
    (hγ : sys.IsTrajectoryOn u γ x₀ V T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ s in (0 : ℝ)..t, fderiv ℝ φ (γ s) (sys.rhs (γ s) (u s)) = φ (γ t) - φ x₀ := by
  rw [ControlAffineODE.isTrajectoryOn_def] at hγ
  obtain ⟨hT, hγ_cont, hγ0, hγV, hγ_int⟩ := hγ
  obtain ⟨⟨C, hC0, hC_bd⟩, hint_rhs⟩ := exists_bound_and_intervalIntegrable_rhs
    (hsys.continuousOn_drift.mono hVM) (fun i ↦ (hsys.continuousOn_control i).mono hVM)
    hu hγ_cont hγV
  have hlip_γ : LipschitzOnWith (Real.toNNReal C) γ (Set.Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    have hnorm_sub : ∀ p' ∈ Set.Icc 0 T, ∀ q' ∈ Set.Icc 0 T, p' ≤ q' →
        dist (γ p') (γ q') ≤ C * dist p' q' := fun p' hp' q' hq' hpq' ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_rhs 0 ⟨le_rfl, hT⟩ p' hp') (hint_rhs p' hp' q' hq')
      have hdiff : γ q' - γ p' = ∫ s in p'..q', sys.rhs (γ s) (u s) := by
        rw [hγ_int q' hq', hγ_int p' hp', ← hadj]; abel
      rw [dist_comm (γ p'), dist_eq_norm, hdiff, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hpq')]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s hs ↦ by
        rw [Set.uIoc_of_le hpq'] at hs; exact hC_bd s ⟨hp'.1.trans hs.1.le, hs.2.trans hq'.2⟩
      rwa [abs_of_nonneg (sub_nonneg.mpr hpq')] at hle
    rcases le_total p q with hpq | hqp
    · simpa [Real.coe_toNNReal C hC0] using hnorm_sub p hp q hq hpq
    · rw [dist_comm (γ p), dist_comm p]
      simpa [Real.coe_toNNReal C hC0] using hnorm_sub q hq p hp hqp
  set K : Set (Fin n → ℝ) := γ '' Set.Icc 0 T
  have hloc : LocallyLipschitzOn K φ := fun x ⟨s, hs, hx⟩ ↦ by
    obtain ⟨L, w, hw, hL⟩ := ((hφ.contDiffOn_of_completeSpace (n := 1)).contDiffAt
      (hM.mem_nhds (hx ▸ hVM (hγV s hs)))).exists_lipschitzOnWith
    exact ⟨L, w, nhdsWithin_le_nhds hw, hL⟩
  obtain ⟨Lφ, hlip_φ⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hγ_cont)
  have hsub_t : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  have hac_φγ : AbsolutelyContinuousOnInterval (φ ∘ γ) 0 t :=
    hlip_φ.comp_absolutelyContinuousOnInterval (fun s hs ↦ ⟨s, hsub_t hs, rfl⟩)
      ((hlip_γ.mono hsub_t).absolutelyContinuousOnInterval)
  have hftc := hac_φγ.integral_deriv_eq_sub
  rw [Function.comp_apply, Function.comp_apply, hγ0] at hftc
  rw [← hftc]
  have hint_t := hint_rhs 0 ⟨le_rfl, hT⟩ t ht
  have hne_t : ∀ᵐ s : ℝ, s ≠ t := by simp [MeasureTheory.ae_iff]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hint_t.ae_hasDerivAt_integral, hne_t] with s hs_int hst hs_uIoc
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp at hs_uIoc
  · rw [Set.uIoc_of_le ht_pos.le] at hs_uIoc
    have hs_Ioo : s ∈ Set.Ioo 0 t := ⟨hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hst⟩
    have hs_uIcc : s ∈ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le ht_pos.le]; exact ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
    have hd_int : HasDerivAt (fun τ ↦ x₀ + ∫ ξ in (0 : ℝ)..τ, sys.rhs (γ ξ) (u ξ))
        (sys.rhs (γ s) (u s)) s := by simpa using (hs_int hs_uIcc 0 (by simp)).const_add x₀
    have hev_γ : γ =ᶠ[𝓝 s] fun τ ↦ x₀ + ∫ ξ in (0 : ℝ)..τ, sys.rhs (γ ξ) (u ξ) := by
      filter_upwards [Icc_mem_nhds hs_Ioo.1 (hs_Ioo.2.trans_le ht.2)] with τ hτ
      exact hγ_int τ hτ
    exact ((hφ (γ s) (hVM (hγV s ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans ht.2⟩))).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt s (hd_int.congr_of_eventuallyEq hev_γ)).deriv.symm

/-! ### Pointwise & Generic Hermann–Krener Rank Criteria -/

namespace ControlAffineODE

section HermannKrener
variable {n k m : ℕ}

/-- **Hermann–Krener Pointwise Observability Rank Criterion**: if `sys` is real-analytic on an open
domain `M ⊆ ℝⁿ`, `x₀ ∈ M`, and `Module.finrank ℝ (sys.obsCodist x₀) = n`, then `sys` is locally
weakly observable at `x₀` on `M`. -/
theorem isLocallyWeaklyObservableAt_of_finrank_obsCodist_eq {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hM : IsOpen M) (hsys : sys.IsAnalyticOn M)
    (hx₀ : x₀ ∈ M) (hrank : Module.finrank ℝ (sys.obsCodist x₀) = n) :
    sys.IsLocallyWeaklyObservableAt M x₀ := by
  rw [obsCodist_def] at hrank
  obtain ⟨φ, hφ_mem, hφ_li, -⟩ := exists_mem_linearIndependent_fderiv_of_finrank_eq hrank
  have hφ_an : ∀ a : Fin n, AnalyticOnNhd ℝ (φ a) M :=
    fun a ↦ sys.analyticOnNhd_of_mem_obsSpace hsys (hφ_mem a)
  obtain ⟨C⟩ := exists_straightenedChart hM hx₀ hφ_an hφ_li
  rw [isLocallyWeaklyObservableAt_iff]
  refine ⟨hx₀, C.Θ.source, C.Θ.open_source, C.source_subset, C.mem_source,
    fun V hV hVU hx₀V ↦ Set.Subset.antisymm ?_ ?_⟩
  · intro x₁ hx₁
    have hφ_eq : (fun a ↦ φ a x₁) = fun a ↦ φ a x₀ := by
      ext a
      exact (sys.eq_on_indistinguishableSet_of_mem_obsSpace hM hsys hV
        (hVU.trans C.source_subset) hx₀V hx₁ (hφ_mem a)).symm
    have hΘ_eq : C.Θ x₁ = C.Θ x₀ := by
      rw [C.coe_eq]; dsimp only
      refine Prod.ext (by rw [hφ_eq]) ?_
      ext b; exact (Nat.sub_self n ▸ b).elim0
    rw [Set.mem_singleton_iff]
    exact C.Θ.injOn (hVU (mem_indistinguishableSet_iff.mp hx₁).1) (hVU hx₀V) hΘ_eq
  · rw [Set.singleton_subset_iff]
    exact sys.self_mem_indistinguishableSet hM hsys (hVU.trans C.source_subset) hx₀V

/-- **Hermann–Krener Local Unobservability Lemma**: if `sys` is real-analytic on a nonempty open
domain `M ⊆ ℝⁿ` and `sys.genericObsRank M < n`, then there exists a nonempty open subset
`U₁ ⊆ M` at every point of which `sys` fails to be locally weakly observable on `M`. -/
theorem not_isLocallyWeaklyObservableAt_on_open_of_genericObsRank_lt
    {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)} (hM : IsOpen M) (hne : M.Nonempty)
    (hsys : sys.IsAnalyticOn M) (hlt : sys.genericObsRank M < n) :
    ∃ U₁ : Set (Fin n → ℝ), IsOpen U₁ ∧ U₁.Nonempty ∧ U₁ ⊆ M ∧
      ∀ x₀ ∈ U₁, ¬ sys.IsLocallyWeaklyObservableAt M x₀ := by
  set d := sys.genericObsRank M
  obtain ⟨x_star, hx_star, hd_eq⟩ := sys.exists_mem_finrank_obsCodist_eq_genericObsRank hne
  rw [obsCodist_def] at hd_eq
  obtain ⟨φ, hφ_mem, hφ_li, -⟩ := exists_mem_linearIndependent_fderiv_of_finrank_eq hd_eq
  have hφ_an : ∀ a : Fin d, AnalyticOnNhd ℝ (φ a) M :=
    fun a ↦ sys.analyticOnNhd_of_mem_obsSpace hsys (hφ_mem a)
  obtain ⟨C⟩ := exists_straightenedChart hM hx_star hφ_an hφ_li
  have hobs_indep : ∀ ψ ∈ sys.obsSpace, ∀ x ∈ C.domain,
      ψ x = ψ (C.Θ.symm ((fun a ↦ φ a x) - (fun a ↦ φ a x_star), 0)) := by
    intro ψ hψ
    have hψ_an : AnalyticOnNhd ℝ ψ M := sys.analyticOnNhd_of_mem_obsSpace hsys hψ
    refine (C.eq_symm_zero_of_fderiv_mem_span hφ_an
      (hψ_an.mono C.domain_subset).differentiableOn fun x hx ↦ ?_).2
    have hli_x := C.linearIndependent_fderiv_on_domain hφ_an hx
    set S_x := Submodule.span ℝ (Set.range fun a : Fin d ↦ fderiv ℝ (φ a) x)
    have hS_le : S_x ≤ sys.obsCodist x :=
      Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact sys.fderiv_mem_obsCodist (hφ_mem a) x)
    have hfin_le : Module.finrank ℝ (sys.obsCodist x) ≤ Module.finrank ℝ S_x := by
      rw [finrank_span_eq_card hli_x, Fintype.card_fin]
      exact sys.finrank_obsCodist_le_genericObsRank (C.domain_subset hx)
    rw [Submodule.eq_of_le_of_finrank_eq hS_le (le_antisymm (Submodule.finrank_mono hS_le) hfin_le)]
    exact sys.fderiv_mem_obsCodist hψ x
  let redSys : ControlAffineODE d k d :=
    { drift := fun y a ↦ lieDerivVec sys.drift (φ a) (C.Θ.symm (y, 0))
      control := fun i y a ↦ lieDerivVec (sys.control i) (φ a) (C.Θ.symm (y, 0))
      output := id }
  have hred_an : redSys.IsAnalyticOn C.ballY := by
    rw [isAnalyticOn_iff]
    refine ⟨analyticOnNhd_pi_iff.mpr fun a ↦ C.analyticOnNhd_comp_symm_zero
        (sys.analyticOnNhd_of_mem_obsSpace hsys
          (by simpa using sys.lieDerivVec_vecField_mem_obsSpace (hφ_mem a) 0)),
      fun i ↦ analyticOnNhd_pi_iff.mpr fun a ↦ C.analyticOnNhd_comp_symm_zero
        (sys.analyticOnNhd_of_mem_obsSpace hsys
          (by simpa using sys.lieDerivVec_vecField_mem_obsSpace (hφ_mem a) i.succ)),
      fun _ _ ↦ analyticAt_id⟩
  have hred_rhs_eq : ∀ x ∈ C.domain, ∀ u₀ : Fin k → ℝ, ∀ a : Fin d,
      redSys.rhs ((fun b ↦ φ b x) - (fun b ↦ φ b x_star)) u₀ a =
        fderiv ℝ (φ a) x (sys.rhs x u₀) := by
    intro x hx u₀ a
    have hd_eq_x := hobs_indep _ (by simpa using sys.lieDerivVec_vecField_mem_obsSpace (hφ_mem a) 0)
      x hx
    have hc_eq_x : ∀ i : Fin k,
        lieDerivVec (sys.control i) (φ a)
          (C.Θ.symm ((fun b ↦ φ b x) - (fun b ↦ φ b x_star), 0)) =
          lieDerivVec (sys.control i) (φ a) x := fun i ↦
      (hobs_indep _ (by simpa using sys.lieDerivVec_vecField_mem_obsSpace (hφ_mem a) i.succ) x
        hx).symm
    rw [rhs_apply, rhs_apply]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, redSys,
      map_add, map_sum, map_smul]
    rw [← hd_eq_x]; simp_rw [hc_eq_x, lieDerivVec_apply]
  have hred_traj : ∀ {V : Set (Fin n → ℝ)} {T : ℝ} {u : ℝ → Fin k → ℝ}
      {γ : ℝ → Fin n → ℝ} {x_init : Fin n → ℝ},
      V ⊆ C.domain → IsBoundedMeasurableInputOn u T → sys.IsTrajectoryOn u γ x_init V T →
      redSys.IsTrajectoryOn u (fun t ↦ (fun a ↦ φ a (γ t)) - (fun a ↦ φ a x_star))
        ((fun a ↦ φ a x_init) - (fun a ↦ φ a x_star)) C.ballY T := by
    intro V T u γ x_init hVC hu hγ
    set η : ℝ → Fin d → ℝ := fun t ↦ (fun a ↦ φ a (γ t)) - (fun a ↦ φ a x_star)
    have hγ_def := hγ; rw [isTrajectoryOn_def] at hγ_def
    obtain ⟨hT, hγ_cont, hγ0, hγV, -⟩ := hγ_def
    have hη_cont : ContinuousOn η (Set.Icc 0 T) :=
      (continuousOn_pi.mpr fun a ↦ (hφ_an a).continuousOn.comp hγ_cont
        fun t ht ↦ C.domain_subset (hVC (hγV t ht))).sub continuousOn_const
    have hη_ball : ∀ t ∈ Set.Icc 0 T, η t ∈ C.ballY :=
      fun t ht ↦ (C.coords_mem_of_mem_domain (hVC (hγV t ht))).1
    rw [isTrajectoryOn_def]
    refine ⟨hT, hη_cont, by simp [η, hγ0], hη_ball, fun t ht ↦ ?_⟩
    obtain ⟨-, hint_red⟩ := exists_bound_and_intervalIntegrable_rhs
      hred_an.continuousOn_drift hred_an.continuousOn_control hu hη_cont hη_ball
    ext a
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a)
      |>.intervalIntegral_comp_comm (hint_red 0 ⟨le_rfl, hT⟩ t ht)
    simp only [Pi.add_apply, ContinuousLinearMap.proj_apply] at hproj ⊢
    rw [← hproj]
    have hcongr : (∫ s in (0 : ℝ)..t, redSys.rhs (η s) (u s) a) =
        ∫ s in (0 : ℝ)..t, fderiv ℝ (φ a) (γ s) (sys.rhs (γ s) (u s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.1] at hs
        exact hred_rhs_eq (γ s) (hVC (hγV s ⟨hs.1, hs.2.trans ht.2⟩)) (u s) a
    rw [hcongr, integral_fderiv_rhs_eq_sub hM hsys (hVC.trans C.domain_subset) (hφ_an a) hu hγ ht]
    simp [η]
  refine ⟨C.domain, C.isOpen_domain, ⟨x_star, C.self_mem_domain⟩, C.domain_subset, ?_⟩
  intro x₀ hx₀ hobs
  rw [isLocallyWeaklyObservableAt_iff] at hobs
  obtain ⟨-, U, hU_open, -, hx₀U, hU_spec⟩ := hobs
  obtain ⟨hy₀, hz₀, hsymm_x₀⟩ := C.coords_mem_of_mem_domain hx₀
  set y₀' : Fin d → ℝ := (fun a ↦ φ a x₀) - (fun a ↦ φ a x_star)
  set z₀' : Fin (n - d) → ℝ := C.projCompl x₀ - C.projCompl x_star
  have hW_open : IsOpen ((C.ballY ×ˢ C.ballZ) ∩ C.Θ.symm ⁻¹' (U ∩ C.domain)) :=
    (C.analyticOnNhd_symm.mono C.ball_prod_subset_target).continuousOn.isOpen_inter_preimage
      (Metric.isOpen_ball.prod Metric.isOpen_ball) (hU_open.inter C.isOpen_domain)
  obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.isOpen_iff.mp hW_open (y₀', z₀')
    ⟨Set.mk_mem_prod hy₀ hz₀, by rw [Set.mem_preimage, hsymm_x₀]; exact ⟨hx₀U, hx₀⟩⟩
  set B' : Set ((Fin d → ℝ) × (Fin (n - d) → ℝ)) := Metric.ball y₀' ρ ×ˢ Metric.ball z₀' ρ
  have hB'_sub_W : B' ⊆ (C.ballY ×ˢ C.ballZ) ∩ C.Θ.symm ⁻¹' (U ∩ C.domain) :=
    (ball_prod_same y₀' z₀' ρ).trans_subset hball_ρ
  set V : Set (Fin n → ℝ) := C.Θ.symm '' B'
  have hV_open : IsOpen V :=
    C.Θ.isOpen_image_symm_of_subset_target (Metric.isOpen_ball.prod Metric.isOpen_ball)
      ((hB'_sub_W.trans Set.inter_subset_left).trans C.ball_prod_subset_target)
  have hV_sub_U : V ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact ((hB'_sub_W hp).2).1
  have hV_sub_dom : V ⊆ C.domain := by rintro _ ⟨p, hp, rfl⟩; exact ((hB'_sub_W hp).2).2
  have hx₀V : x₀ ∈ V :=
    ⟨(y₀', z₀'), Set.mk_mem_prod (Metric.mem_ball_self hρ) (Metric.mem_ball_self hρ), hsymm_x₀⟩
  let idx₀ : Fin (n - d) := ⟨0, Nat.sub_pos_of_lt hlt⟩
  set z₁' : Fin (n - d) → ℝ := z₀' + Pi.single idx₀ (ρ / 2)
  have hz₁'_ball : z₁' ∈ Metric.ball z₀' ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single,
      Real.norm_eq_abs, abs_of_pos (half_pos hρ)]; linarith
  have hp₁_B' : (y₀', z₁') ∈ B' := Set.mk_mem_prod (Metric.mem_ball_self hρ) hz₁'_ball
  set x₁ : Fin n → ℝ := C.Θ.symm (y₀', z₁')
  have hx₁_ne : x₁ ≠ x₀ := by
    intro heq
    have hp_eq : (y₀', z₁') = (y₀', z₀') :=
      C.Θ.symm.injOn (C.ball_prod_subset_target (hB'_sub_W hp₁_B').1)
        (C.ball_prod_subset_target (Set.mk_mem_prod hy₀ hz₀)) (heq.trans hsymm_x₀.symm)
    have hz_eq := congr_fun (congr_arg Prod.snd hp_eq) idx₀
    simp only [z₁', Pi.add_apply, Pi.single_eq_same] at hz_eq; linarith
  have hx₁_ind : x₁ ∈ sys.indistinguishableSet x₀ V := by
    rw [mem_indistinguishableSet_iff]
    refine ⟨⟨(y₀', z₁'), hp₁_B', rfl⟩, ?_⟩
    rw [distinguishableOn_def]
    rintro ⟨T, u, γ₀, γ₁, hu, hγ₀, hγ₁, t, ht, hne_out⟩
    have hy₁_eq : (fun a ↦ φ a x₁) - (fun a ↦ φ a x_star) = y₀' := by
      ext a
      have ha := C.phi_symm_apply hy₀ (Set.mem_prod.mp (hB'_sub_W hp₁_B').1).2 a
      simp [x₁, ha]
    have htr₀ := hred_traj hV_sub_dom hu hγ₀
    have htr₁ : redSys.IsTrajectoryOn u
        (fun τ ↦ (fun a ↦ φ a (γ₁ τ)) - (fun a ↦ φ a x_star)) y₀' C.ballY T := by
      rw [← hy₁_eq]; exact hred_traj hV_sub_dom hu hγ₁
    have hy_eq := htr₀.eqOn_of_isAnalyticOn Metric.isOpen_ball hred_an Set.Subset.rfl hu htr₁ ht
    dsimp only at hy_eq
    apply hne_out; ext ℓ
    have hout_mem := sys.output_coord_mem_obsSpace ℓ
    have hγ₀_dom : γ₀ t ∈ C.domain := by
      rw [isTrajectoryOn_def] at hγ₀; exact hV_sub_dom (hγ₀.2.2.2.1 t ht)
    have hγ₁_dom : γ₁ t ∈ C.domain := by
      rw [isTrajectoryOn_def] at hγ₁; exact hV_sub_dom (hγ₁.2.2.2.1 t ht)
    rw [hobs_indep _ hout_mem (γ₀ t) hγ₀_dom, hobs_indep _ hout_mem (γ₁ t) hγ₁_dom, hy_eq]
  rw [hU_spec V hV_open hV_sub_U hx₀V, Set.mem_singleton_iff] at hx₁_ind
  exact hx₁_ne hx₁_ind

/-- **Hermann–Krener Necessity**: if `sys` is real-analytic on a nonempty open domain `M ⊆ ℝⁿ` and
the set of points at which `sys` is locally weakly observable is dense in `M`, then
`sys.genericObsRank M = n`. -/
theorem genericObsRank_eq_of_dense_isLocallyWeaklyObservableAt
    {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)} (hM : IsOpen M) (hne : M.Nonempty)
    (hsys : sys.IsAnalyticOn M)
    (hdense : M ⊆ closure {x ∈ M | sys.IsLocallyWeaklyObservableAt M x}) :
    sys.genericObsRank M = n := by
  by_contra hne_n
  obtain ⟨U₁, hU₁_open, ⟨x₀, hx₀U₁⟩, hU₁_sub, hU₁_not⟩ :=
    sys.not_isLocallyWeaklyObservableAt_on_open_of_genericObsRank_lt hM hne hsys
      (lt_of_le_of_ne (sys.genericObsRank_le M) hne_n)
  obtain ⟨y, hyU₁, -, hy_obs⟩ :=
    mem_closure_iff.mp (hdense (hU₁_sub hx₀U₁)) U₁ hU₁_open hx₀U₁
  exact hU₁_not y hyU₁ hy_obs

/-- **Hermann–Krener Generic Observability Theorem (Pointwise-Rank Form)**: on a nonempty, open,
connected state domain `M ⊆ ℝⁿ`, a real-analytic control-affine system `sys` is generically locally
weakly observable on `M` if and only if `Module.finrank ℝ (sys.obsCodist x) = n` at some `x ∈ M`. -/
theorem isGenericallyLocallyWeaklyObservable_iff_exists_finrank_obsCodist_eq
    {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)} (hM : IsOpen M)
    (hconn : IsConnected M) (hsys : sys.IsAnalyticOn M) :
    sys.IsGenericallyLocallyWeaklyObservable M ↔
      ∃ x ∈ M, Module.finrank ℝ (sys.obsCodist x) = n := by
  refine ⟨fun hgen ↦ ?_, fun ⟨x_star, hx_star, hrank⟩ ↦ ?_⟩
  · rw [isGenericallyLocallyWeaklyObservable_iff] at hgen
    obtain ⟨W, -, hWM, hM_cl, hW_obs⟩ := hgen
    have hgen_eq := sys.genericObsRank_eq_of_dense_isLocallyWeaklyObservableAt hM
      hconn.nonempty hsys (hM_cl.trans (closure_mono fun x hx ↦ ⟨hWM hx, hW_obs x hx⟩))
    obtain ⟨x, hx, hx_eq⟩ := sys.exists_mem_finrank_obsCodist_eq_genericObsRank hconn.nonempty
    exact ⟨x, hx, hx_eq.trans hgen_eq⟩
  · rw [obsCodist_def] at hrank
    obtain ⟨φ, hφ_mem, hφ_li, -⟩ := exists_mem_linearIndependent_fderiv_of_finrank_eq hrank
    have hφ_an : ∀ a : Fin n, AnalyticOnNhd ℝ (φ a) M :=
      fun a ↦ sys.analyticOnNhd_of_mem_obsSpace hsys (hφ_mem a)
    set D : (Fin n → ℝ) → ℝ := fun x ↦
      (Matrix.of fun a j : Fin n ↦ lieDerivVec (fun _ ↦ Pi.single j 1) (φ a) x).det
    have hD_an : AnalyticOnNhd ℝ D M :=
      analyticOnNhd_det fun a _ ↦ analyticOnNhd_lieDerivVec analyticOnNhd_const (hφ_an a)
    have hDx_star : D x_star ≠ 0 :=
      (linearIndependent_fderiv_iff_det_ne_zero φ x_star).mp hφ_li
    set W : Set (Fin n → ℝ) := {x ∈ M | D x ≠ 0}
    have hM_cl : M ⊆ closure W := by
      intro x hxM; rw [mem_closure_iff]; intro O hO hxO
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : O ∩ M ⊆ {y ∈ M | D y = 0} := fun y ⟨hyO, hyM⟩ ↦
        ⟨hyM, by by_contra hne; exact Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hyO, hyM, hne⟩⟩
      have hint := interior_maximal hsub (hO.inter hM)
      rw [hD_an.interior_setOf_eq_zero_eq_empty hconn.isPreconnected ⟨x_star, hx_star, hDx_star⟩,
        Set.subset_empty_iff] at hint
      exact Set.eq_empty_iff_forall_notMem.mp hint x ⟨hxO, hxM⟩
    rw [isGenericallyLocallyWeaklyObservable_iff]
    refine ⟨W, hD_an.continuousOn.isOpen_inter_preimage hM isOpen_ne,
      fun _ hx ↦ hx.1, hM_cl, fun x hx ↦ ?_⟩
    have hli_x : LinearIndependent ℝ (fun a : Fin n ↦ fderiv ℝ (φ a) x) :=
      (linearIndependent_fderiv_iff_det_ne_zero φ x).mpr hx.2
    have hcard : Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun a : Fin n ↦ fderiv ℝ (φ a) x)) = n := by
      rw [finrank_span_eq_card hli_x, Fintype.card_fin]
    have hle1 : n ≤ Module.finrank ℝ (sys.obsCodist x) :=
      le_trans (le_of_eq hcard.symm) (Submodule.finrank_mono (Submodule.span_le.mpr
        (by rintro _ ⟨a, rfl⟩; exact sys.fderiv_mem_obsCodist (hφ_mem a) x)))
    exact sys.isLocallyWeaklyObservableAt_of_finrank_obsCodist_eq hM hsys hx.1
      (le_antisymm (sys.finrank_obsCodist_le x) hle1)

/-- **Hermann–Krener Generic Observability Theorem**: on a nonempty, open, connected state domain
`M ⊆ ℝⁿ`, a real-analytic control-affine system `sys` is generically locally weakly observable on
`M` if and only if `sys.genericObsRank M = n`. -/
theorem isGenericallyLocallyWeaklyObservable_iff_genericObsRank_eq
    {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)} (hM : IsOpen M)
    (hconn : IsConnected M) (hsys : sys.IsAnalyticOn M) :
    sys.IsGenericallyLocallyWeaklyObservable M ↔ sys.genericObsRank M = n := by
  rw [sys.isGenericallyLocallyWeaklyObservable_iff_exists_finrank_obsCodist_eq hM hconn hsys]
  refine ⟨fun ⟨x, hx, hrank⟩ ↦ le_antisymm (sys.genericObsRank_le M)
    (le_trans (le_of_eq hrank.symm) (sys.finrank_obsCodist_le_genericObsRank hx)), fun hgen ↦ ?_⟩
  obtain ⟨x, hx, hx_eq⟩ := sys.exists_mem_finrank_obsCodist_eq_genericObsRank hconn.nonempty
  exact ⟨x, hx, hx_eq.trans hgen⟩

end HermannKrener

end ControlAffineODE

/-! ### Autonomous NOM Generic Rank, Anguelova Stabilization & Finite-Horizon Truncation -/

section AnguelovaTruncation
variable {n m : ℕ}

/-- Generic (maximal) rank $\sup_{x \in M} \mathrm{rank}\,\mathcal{O}_r(x)$ of the autonomous
order-`r` nonlinear observability matrix on `M`. -/
@[expose]
noncomputable def genericNOMRank (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (r : ℕ) (M : Set (Fin n → ℝ)) : ℕ :=
  sSup ((fun x ↦ (iterLieObsMatrix f g r x).rank) '' M)

theorem genericNOMRank_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (r : ℕ) (M : Set (Fin n → ℝ)) :
    genericNOMRank f g r M = sSup ((fun x ↦ (iterLieObsMatrix f g r x).rank) '' M) := rfl

private lemma rank_iterLieObsMatrix_le_n (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (r : ℕ) (x : Fin n → ℝ) :
    (iterLieObsMatrix f g r x).rank ≤ n := by
  rw [rank_iterLieObsMatrix_eq_finrank_span]
  exact (Submodule.finrank_le _).trans_eq (finrank_clm_fin_eq n)

/-- The generic rank `PaperLib.Dynamics.genericNOMRank f g r M` is bounded above by `n`. -/
theorem genericNOMRank_le_n (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (r : ℕ) (M : Set (Fin n → ℝ)) : genericNOMRank f g r M ≤ n := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp [genericNOMRank]
  · exact csSup_le (hne.image _)
      (by rintro _ ⟨y, -, rfl⟩; exact rank_iterLieObsMatrix_le_n f g r y)

/-- At every `x ∈ M`, `(iterLieObsMatrix f g r x).rank` is at most `genericNOMRank f g r M`. -/
theorem rank_iterLieObsMatrix_le_genericNOMRank (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (r : ℕ) {M : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ M) :
    (iterLieObsMatrix f g r x).rank ≤ genericNOMRank f g r M :=
  le_csSup ⟨n, by rintro _ ⟨y, -, rfl⟩; exact rank_iterLieObsMatrix_le_n f g r y⟩ ⟨x, hx, rfl⟩

/-- On any nonempty domain `M`, `genericNOMRank f g r M` is attained at some `x ∈ M`. -/
theorem exists_mem_rank_iterLieObsMatrix_eq_genericNOMRank (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (r : ℕ) {M : Set (Fin n → ℝ)} (hM : M.Nonempty) :
    ∃ x ∈ M, (iterLieObsMatrix f g r x).rank = genericNOMRank f g r M :=
  Nat.sSup_mem (hM.image fun x ↦ (iterLieObsMatrix f g r x).rank)
    ⟨n, by rintro _ ⟨y, -, rfl⟩; exact rank_iterLieObsMatrix_le_n f g r y⟩

/-- Monotonicity of `PaperLib.Dynamics.genericNOMRank` in the truncation order `r₁ ≤ r₂`. -/
theorem genericNOMRank_mono (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (M : Set (Fin n → ℝ)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    genericNOMRank f g r₁ M ≤ genericNOMRank f g r₂ M := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp [genericNOMRank]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    refine le_trans ?_ (rank_iterLieObsMatrix_le_genericNOMRank f g r₂ hx)
    rw [rank_iterLieObsMatrix_eq_finrank_span, rank_iterLieObsMatrix_eq_finrank_span]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨q, ℓ, rfl⟩
    exact Submodule.subset_span ⟨Fin.castLE (Nat.add_le_add_right hr 1) q, ℓ, rfl⟩

/-- For an autonomous real-analytic system `(f, g)` on open `M`, `genericNOMRank f g r M` is bounded
above by `(ControlAffineODE.autonomous f g).genericObsRank M`. -/
theorem genericNOMRank_le_genericObsRank {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)} (hM : IsOpen M)
    (hf : AnalyticOnNhd ℝ f M) (hg : AnalyticOnNhd ℝ g M) (r : ℕ) :
    genericNOMRank f g r M ≤ (ControlAffineODE.autonomous f g).genericObsRank M := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · rw [ControlAffineODE.genericObsRank_def]; simp [genericNOMRank]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (rank_iterLieObsMatrix_le_finrank_obsCodist hM hf hg r hx).trans
      ((ControlAffineODE.autonomous f g).finrank_obsCodist_le_genericObsRank hx)

/-- **Anguelova Rank Stabilization Theorem**: for a real-analytic autonomous system `(f, g)` on a
nonempty, open, connected domain `M ⊆ ℝⁿ`, if
`genericNOMRank f g (q + 1) M = genericNOMRank f g q M` at some order `q : ℕ`, then
`(ControlAffineODE.autonomous f g).genericObsRank M = genericNOMRank f g q M`. -/
theorem genericObsRank_autonomous_eq_of_genericNOMRank_succ_eq
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)}
    {q : ℕ} (hM : IsOpen M) (hconn : IsConnected M) (hf : AnalyticOnNhd ℝ f M)
    (hg : AnalyticOnNhd ℝ g M) (hstab : genericNOMRank f g (q + 1) M = genericNOMRank f g q M) :
    (ControlAffineODE.autonomous f g).genericObsRank M = genericNOMRank f g q M := by
  set d := genericNOMRank f g q M
  have hle_obs : d ≤ (ControlAffineODE.autonomous f g).genericObsRank M :=
    genericNOMRank_le_genericObsRank hM hf hg q
  rcases (genericNOMRank_le_n f g q M).eq_or_lt with hd_eq | hd_lt
  · exact le_antisymm
      (((ControlAffineODE.autonomous f g).genericObsRank_le M).trans_eq hd_eq.symm) hle_obs
  obtain ⟨x_star, hx_star, hrank_star⟩ :=
    exists_mem_rank_iterLieObsMatrix_eq_genericNOMRank f g q hconn.nonempty
  set S_q : Set ((Fin n → ℝ) → ℝ) :=
    {φ | ∃ (j : Fin (q + 1)) (ℓ : Fin m), φ = fun y ↦ iterLieDerivMap f j.1 g y ℓ}
  have hspan_q : ∀ x : Fin n → ℝ, (fun φ ↦ fderiv ℝ φ x) '' S_q =
      {L : (Fin n → ℝ) →L[ℝ] ℝ | ∃ (j : Fin (q + 1)) (ℓ : Fin m),
        L = fderiv ℝ (fun y ↦ iterLieDerivMap f j.1 g y ℓ) x} := fun x ↦ by
    ext L; exact ⟨by rintro ⟨_, ⟨j, ℓ, rfl⟩, rfl⟩; exact ⟨j, ℓ, rfl⟩,
      by rintro ⟨j, ℓ, rfl⟩; exact ⟨_, ⟨j, ℓ, rfl⟩, rfl⟩⟩
  have hfin_star :
      Module.finrank ℝ (Submodule.span ℝ ((fun φ ↦ fderiv ℝ φ x_star) '' S_q)) = d := by
    rw [hspan_q, ← rank_iterLieObsMatrix_eq_finrank_span, hrank_star]
  obtain ⟨φ, hφ_mem, hφ_li, -⟩ := exists_mem_linearIndependent_fderiv_of_finrank_eq hfin_star
  choose j_idx ℓ_idx hφ_def using hφ_mem
  have hφ_an : ∀ a : Fin d, AnalyticOnNhd ℝ (φ a) M := fun a ↦
    hφ_def a ▸ (analyticOnNhd_pi_iff.mp (analyticOnNhd_iterLieDerivMap hf hg (j_idx a).1))
      (ℓ_idx a)
  obtain ⟨C⟩ := exists_straightenedChart hM hx_star hφ_an hφ_li
  have hspan_q1_eq : ∀ x ∈ C.domain,
      Submodule.span ℝ {L : (Fin n → ℝ) →L[ℝ] ℝ | ∃ (j : Fin ((q + 1) + 1)) (ℓ : Fin m),
        L = fderiv ℝ (fun y ↦ iterLieDerivMap f j.1 g y ℓ) x} =
        Submodule.span ℝ (Set.range fun a : Fin d ↦ fderiv ℝ (φ a) x) := by
    intro x hx
    have hli_x := C.linearIndependent_fderiv_on_domain hφ_an hx
    set W_x := Submodule.span ℝ {L : (Fin n → ℝ) →L[ℝ] ℝ | ∃ (j : Fin ((q + 1) + 1)) (ℓ : Fin m),
      L = fderiv ℝ (fun y ↦ iterLieDerivMap f j.1 g y ℓ) x}
    set V_x := Submodule.span ℝ (Set.range fun a : Fin d ↦ fderiv ℝ (φ a) x)
    have hV_le : V_x ≤ W_x := Submodule.span_le.mpr (by
      rintro _ ⟨a, rfl⟩; dsimp only; rw [hφ_def a]
      exact Submodule.subset_span ⟨(j_idx a).castSucc, ℓ_idx a, rfl⟩)
    have hW_fin : Module.finrank ℝ W_x ≤ Module.finrank ℝ V_x := by
      rw [← rank_iterLieObsMatrix_eq_finrank_span, finrank_span_eq_card hli_x, Fintype.card_fin]
      exact (rank_iterLieObsMatrix_le_genericNOMRank f g (q + 1) (C.domain_subset hx)).trans_eq
        hstab
    exact (Submodule.eq_of_le_of_finrank_eq hV_le
      (le_antisymm (Submodule.finrank_mono hV_le) hW_fin)).symm
  have hg_indep : ∀ ℓ : Fin m, ∀ x ∈ C.domain,
      g x ℓ = g (C.Θ.symm ((fun a ↦ φ a x) - (fun a ↦ φ a x_star), 0)) ℓ := fun ℓ ↦
    (C.eq_symm_zero_of_fderiv_mem_span hφ_an
      (((analyticOnNhd_pi_iff.mp hg) ℓ).mono C.domain_subset).differentiableOn fun x hx ↦ by
        rw [← hspan_q1_eq x hx]; exact Submodule.subset_span ⟨0, ℓ, rfl⟩).2
  have hLφ_indep : ∀ a : Fin d, ∀ x ∈ C.domain,
      lieDerivVec f (φ a) x =
        lieDerivVec f (φ a) (C.Θ.symm ((fun b ↦ φ b x) - (fun b ↦ φ b x_star), 0)) := fun a ↦
    (C.eq_symm_zero_of_fderiv_mem_span hφ_an
      ((analyticOnNhd_lieDerivVec hf (hφ_an a)).mono C.domain_subset).differentiableOn
        fun x hx ↦ by
        rw [← hspan_q1_eq x hx]
        have hev : lieDerivVec f (φ a) =ᶠ[𝓝 x]
            fun y ↦ iterLieDerivMap f ((j_idx a).1 + 1) g y (ℓ_idx a) := by
          filter_upwards [hM.mem_nhds (C.domain_subset hx)] with y hy
          rw [hφ_def a, ← lieDerivMap_apply_eq_lieDerivVec f
            ((analyticOnNhd_iterLieDerivMap hf hg (j_idx a).1 y hy).differentiableAt) (ℓ_idx a),
            iterLieDerivMap_succ]
        rw [hev.fderiv_eq]; exact Submodule.subset_span ⟨(j_idx a).succ, ℓ_idx a, rfl⟩).2
  set F_y : (Fin d → ℝ) → (Fin d → ℝ) := fun y a ↦ lieDerivVec f (φ a) (C.Θ.symm (y, 0))
  have hFy_an : AnalyticOnNhd ℝ F_y C.ballY :=
    analyticOnNhd_pi_iff.mpr fun a ↦
      C.analyticOnNhd_comp_symm_zero (analyticOnNhd_lieDerivVec hf (hφ_an a))
  set Φ_sub : (Fin n → ℝ) → (Fin d → ℝ) := fun x ↦ (fun a ↦ φ a x) - (fun a ↦ φ a x_star)
  have hΦ_sub_fd : ∀ x ∈ M,
      HasFDerivAt Φ_sub (ContinuousLinearMap.pi fun a : Fin d ↦ fderiv ℝ (φ a) x) x :=
    fun x hx ↦ (hasFDerivAt_pi.mpr fun a ↦ (hφ_an a x hx).differentiableAt.hasFDerivAt).sub_const _
  have hiter_factor : ∀ (p : ℕ) (ℓ : Fin m), ∃ α : (Fin d → ℝ) → ℝ,
      AnalyticOnNhd ℝ α C.ballY ∧
      ∀ x ∈ C.domain, iterLieDerivVec f p (fun w ↦ g w ℓ) x = α (Φ_sub x) := by
    intro p ℓ
    induction p with
    | zero => exact ⟨fun y ↦ g (C.Θ.symm (y, 0)) ℓ,
        C.analyticOnNhd_comp_symm_zero ((analyticOnNhd_pi_iff.mp hg) ℓ), hg_indep ℓ⟩
    | succ p ih =>
      obtain ⟨α, hα_an, hα_eq⟩ := ih
      refine ⟨lieDerivVec F_y α, analyticOnNhd_lieDerivVec hFy_an hα_an, fun x hx ↦ ?_⟩
      have hev : iterLieDerivVec f p (fun w ↦ g w ℓ) =ᶠ[𝓝 x] (α ∘ Φ_sub) :=
        Filter.eventually_of_mem (C.isOpen_domain.mem_nhds hx) hα_eq
      have hfd_comp : HasFDerivAt (α ∘ Φ_sub)
          ((fderiv ℝ α (Φ_sub x)).comp
            (ContinuousLinearMap.pi fun a : Fin d ↦ fderiv ℝ (φ a) x)) x :=
        (hα_an (Φ_sub x) (C.coords_mem_of_mem_domain hx).1).differentiableAt.hasFDerivAt.comp x
          (hΦ_sub_fd x (C.domain_subset hx))
      have hfderiv_Φf : (ContinuousLinearMap.pi fun a : Fin d ↦ fderiv ℝ (φ a) x) (f x) =
          F_y (Φ_sub x) := funext fun a ↦ hLφ_indep a x hx
      rw [iterLieDerivVec_succ, lieDerivVec_apply, hev.fderiv_eq, hfd_comp.fderiv,
        ContinuousLinearMap.comp_apply, hfderiv_Φf, ← lieDerivVec_apply]
  have hcodist_dom : ∀ x ∈ C.domain,
      Module.finrank ℝ ((ControlAffineODE.autonomous f g).obsCodist x) ≤ d := by
    intro x hx
    have hli_x := C.linearIndependent_fderiv_on_domain hφ_an hx
    have hcard : Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun a : Fin d ↦ fderiv ℝ (φ a) x)) = d := by
      rw [finrank_span_eq_card hli_x, Fintype.card_fin]
    rw [← hcard, ControlAffineODE.obsCodist_def]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨ψ, hψ, rfl⟩; dsimp only
    rw [ControlAffineODE.mem_obsSpace_autonomous_iff] at hψ
    obtain ⟨p, ℓ, rfl⟩ := hψ
    obtain ⟨α, hα_an, hα_eq⟩ := hiter_factor p ℓ
    have hev : iterLieDerivVec f p (fun w ↦ g w ℓ) =ᶠ[𝓝 x] (α ∘ Φ_sub) :=
      Filter.eventually_of_mem (C.isOpen_domain.mem_nhds hx) hα_eq
    have hfd_comp : HasFDerivAt (α ∘ Φ_sub)
        ((fderiv ℝ α (Φ_sub x)).comp
          (ContinuousLinearMap.pi fun a : Fin d ↦ fderiv ℝ (φ a) x)) x :=
      (hα_an (Φ_sub x) (C.coords_mem_of_mem_domain hx).1).differentiableAt.hasFDerivAt.comp x
        (hΦ_sub_fd x (C.domain_subset hx))
    rw [hev.fderiv_eq, hfd_comp.fderiv]
    have hexpand : (fderiv ℝ α (Φ_sub x)).comp
        (ContinuousLinearMap.pi fun a : Fin d ↦ fderiv ℝ (φ a) x) =
        ∑ a : Fin d, (fderiv ℝ α (Φ_sub x) (Pi.single a 1)) • fderiv ℝ (φ a) x := by
      ext v
      have hv : (ContinuousLinearMap.pi fun a : Fin d ↦ fderiv ℝ (φ a) x) v =
          ∑ a : Fin d, (fderiv ℝ (φ a) x v) • Pi.single (M := fun _ : Fin d ↦ ℝ) a (1 : ℝ) := by
        ext b; simp [Pi.single_apply]
      calc fderiv ℝ α (Φ_sub x) ((ContinuousLinearMap.pi fun a ↦ fderiv ℝ (φ a) x) v)
          = fderiv ℝ α (Φ_sub x) (∑ a : Fin d, (fderiv ℝ (φ a) x v) • Pi.single a 1) := by rw [hv]
        _ = (∑ a : Fin d, (fderiv ℝ α (Φ_sub x) (Pi.single a 1)) • fderiv ℝ (φ a) x) v := by
            simp [map_sum, map_smul, mul_comm]
    rw [hexpand]
    exact sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hcodist_all : ∀ x ∈ M,
      Module.finrank ℝ ((ControlAffineODE.autonomous f g).obsCodist x) ≤ d := by
    intro x₀ hx₀
    by_contra hgt; push Not at hgt
    set k₀ := Module.finrank ℝ ((ControlAffineODE.autonomous f g).obsCodist x₀)
    have hk₀_def : Module.finrank ℝ (Submodule.span ℝ ((fun ψ ↦ fderiv ℝ ψ x₀) ''
        (ControlAffineODE.autonomous f g).obsSpace)) = k₀ := by
      rw [← ControlAffineODE.obsCodist_def]
    obtain ⟨θ, hθ_mem, hθ_li, -⟩ := exists_mem_linearIndependent_fderiv_of_finrank_eq hk₀_def
    set ψ : Fin (d + 1) → (Fin n → ℝ) → ℝ := fun a ↦ θ (Fin.castLE hgt a)
    have hψ_mem : ∀ a : Fin (d + 1), ψ a ∈ (ControlAffineODE.autonomous f g).obsSpace :=
      fun a ↦ hθ_mem (Fin.castLE hgt a)
    have hψ_an : ∀ a : Fin (d + 1), AnalyticOnNhd ℝ (ψ a) M := fun a ↦
      (ControlAffineODE.autonomous f g).analyticOnNhd_of_mem_obsSpace
        (ControlAffineODE.isAnalyticOn_autonomous_iff.mpr ⟨hf, hg⟩) (hψ_mem a)
    obtain ⟨cols, hdet_ne⟩ :=
      exists_cols_minor_det_ne_zero (hθ_li.comp (Fin.castLE hgt) (Fin.castLE_injective hgt))
    set Δ : (Fin n → ℝ) → ℝ := fun x ↦
      (Matrix.of fun a b : Fin (d + 1) ↦
        lieDerivVec (fun _ ↦ Pi.single (cols b) 1) (ψ a) x).det
    have hΔ_an : AnalyticOnNhd ℝ Δ M :=
      analyticOnNhd_det fun a _ ↦ analyticOnNhd_lieDerivVec analyticOnNhd_const (hψ_an a)
    have hΔ_dom : ∀ y ∈ C.domain, Δ y = 0 := fun y hy ↦
      Matrix.det_eq_zero_of_not_linearIndependent_rows fun hli_row ↦ by
        have hli_fd : LinearIndependent ℝ (fun a : Fin (d + 1) ↦ fderiv ℝ (ψ a) y) := by
          rw [Fintype.linearIndependent_iff] at hli_row ⊢
          intro c hc; refine hli_row c ?_; ext b
          simpa [Matrix.of_apply] using DFunLike.congr_fun hc (Pi.single (cols b) 1)
        have hcard : Module.finrank ℝ
            (Submodule.span ℝ (Set.range fun a : Fin (d + 1) ↦ fderiv ℝ (ψ a) y)) = d + 1 := by
          rw [finrank_span_eq_card hli_fd, Fintype.card_fin]
        have hle_y : d + 1 ≤ Module.finrank ℝ ((ControlAffineODE.autonomous f g).obsCodist y) :=
          le_trans (le_of_eq hcard.symm) (Submodule.finrank_mono (Submodule.span_le.mpr (by
            rintro _ ⟨a, rfl⟩; dsimp only
            exact (ControlAffineODE.autonomous f g).fderiv_mem_obsCodist (hψ_mem a) y)))
        exact absurd (hle_y.trans (hcodist_dom y hy)) (by omega)
    exact hdet_ne (hΔ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected
      hx_star (Filter.eventually_of_mem (C.isOpen_domain.mem_nhds C.self_mem_domain) hΔ_dom) hx₀)
  refine le_antisymm ?_ hle_obs
  rw [ControlAffineODE.genericObsRank_def]
  exact csSup_le (hconn.nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hcodist_all x hx)

/-- **Anguelova Truncation at `n - 1`**: when `1 ≤ n` and `(f, g)` is real-analytic on a nonempty,
open, connected domain `M ⊆ ℝⁿ`, the generic rank of `iterLieObsMatrix` stabilizes by order
`n - 1` and equals `(ControlAffineODE.autonomous f g).genericObsRank M`. -/
theorem genericNOMRank_pred_eq_genericObsRank {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)} (hM : IsOpen M)
    (hconn : IsConnected M) (hf : AnalyticOnNhd ℝ f M) (hg : AnalyticOnNhd ℝ g M) (hn : 1 ≤ n) :
    genericNOMRank f g (n - 1) M = (ControlAffineODE.autonomous f g).genericObsRank M := by
  set d : ℕ → ℕ := fun q ↦ genericNOMRank f g q M
  rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd0_pos
  · have hfd_g : ∀ x ∈ M, ∀ ℓ : Fin m, fderiv ℝ (fun y ↦ g y ℓ) x = 0 := by
      intro x hx ℓ
      have hr0 : (iterLieObsMatrix f g 0 x).rank = 0 :=
        Nat.eq_zero_of_le_zero ((rank_iterLieObsMatrix_le_genericNOMRank f g 0 hx).trans_eq hd0)
      rw [rank_iterLieObsMatrix_eq_finrank_span] at hr0
      have : FiniteDimensional ℝ ((Fin n → ℝ) →L[ℝ] ℝ) :=
        LinearEquiv.finiteDimensional (clmToVecLinearEquiv n).symm
      have hbot := Submodule.finrank_eq_zero.mp hr0
      exact (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span ⟨0, ℓ, rfl⟩)
    have hL1_zero : ∀ x ∈ M, iterLieDerivMap f 1 g x = 0 := fun x hx ↦ funext fun ℓ ↦ by
      rw [iterLieDerivMap_succ, iterLieDerivMap_zero,
        lieDerivMap_apply_eq_lieDerivVec f (hg x hx).differentiableAt ℓ, lieDerivVec_apply,
        hfd_g x hx ℓ, zero_apply, Pi.zero_apply]
    have hd1 : d 1 = 0 := by
      refine Nat.eq_zero_of_le_zero (csSup_le (hconn.nonempty.image _) ?_)
      rintro _ ⟨x, hx, rfl⟩; dsimp only
      rw [rank_iterLieObsMatrix_eq_finrank_span]
      refine nonpos_iff_eq_zero.mpr (Submodule.finrank_eq_zero.mpr ?_)
      rw [Submodule.eq_bot_iff]
      intro L hL
      refine Submodule.span_induction (R := ℝ) (p := fun L _ ↦ L = 0) ?_ rfl
        (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hL
      rintro _ ⟨q, ℓ, rfl⟩; fin_cases q
      · exact hfd_g x hx ℓ
      · dsimp only
        have hev : (fun y ↦ iterLieDerivMap f 1 g y ℓ) =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem (hM.mem_nhds hx) fun y hy ↦ congr_fun (hL1_zero y hy) ℓ
        rw [hev.fderiv_eq]; exact fderiv_const_apply 0
    have hobs0 := genericObsRank_autonomous_eq_of_genericNOMRank_succ_eq hM hconn hf hg
      (hd1.trans hd0.symm)
    exact (le_antisymm ((genericNOMRank_le_genericObsRank hM hf hg (n - 1)).trans_eq
      (hobs0.trans hd0)) (Nat.zero_le _)).trans (hobs0.trans hd0).symm
  · by_cases hex : ∃ q < n - 1, d (q + 1) = d q
    · obtain ⟨q, hq_lt, hq_eq⟩ := hex
      have hobs_q := genericObsRank_autonomous_eq_of_genericNOMRank_succ_eq hM hconn hf hg hq_eq
      exact le_antisymm (genericNOMRank_le_genericObsRank hM hf hg (n - 1))
        (hobs_q ▸ genericNOMRank_mono f g M (Nat.le_of_lt hq_lt))
    · push Not at hex
      have hgrow : ∀ j ≤ n - 1, j + 1 ≤ d j := by
        intro j hj; induction j with
        | zero => exact hd0_pos
        | succ j ih =>
          have hj_lt : j < n - 1 := Nat.lt_of_succ_le hj
          exact Nat.succ_le_of_lt ((ih hj_lt.le).trans_lt
            (lt_of_le_of_ne (genericNOMRank_mono f g M (Nat.le_succ j)) (hex j hj_lt).symm))
      have hn_le : n ≤ d (n - 1) := by have h := hgrow (n - 1) le_rfl; omega
      have hd_eq_n : d (n - 1) = n := le_antisymm (genericNOMRank_le_n f g (n - 1) M) hn_le
      have hobs_eq_n : (ControlAffineODE.autonomous f g).genericObsRank M = n :=
        le_antisymm ((ControlAffineODE.autonomous f g).genericObsRank_le M)
          (le_trans (le_of_eq hd_eq_n.symm) (genericNOMRank_le_genericObsRank hM hf hg (n - 1)))
      exact hd_eq_n.trans hobs_eq_n.symm

/-- **Anguelova Truncation at `n`**: for every dimension `n : ℕ` and any real-analytic autonomous
system `(f, g)` on a nonempty, open, connected domain `M ⊆ ℝⁿ`,
`genericNOMRank f g n M = (ControlAffineODE.autonomous f g).genericObsRank M`. -/
theorem genericNOMRank_self_eq_genericObsRank {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)} (hM : IsOpen M)
    (hconn : IsConnected M) (hf : AnalyticOnNhd ℝ f M) (hg : AnalyticOnNhd ℝ g M) :
    genericNOMRank f g n M = (ControlAffineODE.autonomous f g).genericObsRank M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact (Nat.eq_zero_of_le_zero (genericNOMRank_le_n f g 0 M)).trans
      (Nat.eq_zero_of_le_zero ((ControlAffineODE.autonomous f g).genericObsRank_le M)).symm
  · refine le_antisymm (genericNOMRank_le_genericObsRank hM hf hg n) ?_
    rw [← genericNOMRank_pred_eq_genericObsRank hM hconn hf hg hn_pos]
    exact genericNOMRank_mono f g M (Nat.sub_le n 1)

/-- **Pointwise Autonomous NOM Sufficiency**: if `(f, g)` is real-analytic on open `M ⊆ ℝⁿ`,
`x₀ ∈ M`, and `(iterLieObsMatrix f g r x₀).rank = n` for some `r : ℕ`, then
`ControlAffineODE.autonomous f g` is locally weakly observable at `x₀` on `M`. -/
theorem isLocallyWeaklyObservableAt_autonomous_of_rank_iterLieObsMatrix_eq
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {r : ℕ} (hM : IsOpen M) (hf : AnalyticOnNhd ℝ f M)
    (hg : AnalyticOnNhd ℝ g M) (hx₀ : x₀ ∈ M) (hrank : (iterLieObsMatrix f g r x₀).rank = n) :
    (ControlAffineODE.autonomous f g).IsLocallyWeaklyObservableAt M x₀ :=
  (ControlAffineODE.autonomous f g).isLocallyWeaklyObservableAt_of_finrank_obsCodist_eq
    hM (ControlAffineODE.isAnalyticOn_autonomous_iff.mpr ⟨hf, hg⟩) hx₀
    (le_antisymm ((ControlAffineODE.autonomous f g).finrank_obsCodist_le x₀)
      (le_trans (le_of_eq hrank.symm)
        (rank_iterLieObsMatrix_le_finrank_obsCodist hM hf hg r hx₀)))

/-- **Autonomous Generic Observability via `genericNOMRank`**: on a nonempty, open, connected
domain `M ⊆ ℝⁿ`, a real-analytic autonomous system `(f, g)` is generically locally weakly
observable on `M` if and only if `genericNOMRank f g n M = n`. -/
theorem isGenericallyLocallyWeaklyObservable_autonomous_iff_genericNOMRank_eq
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)}
    (hM : IsOpen M) (hconn : IsConnected M) (hf : AnalyticOnNhd ℝ f M)
    (hg : AnalyticOnNhd ℝ g M) :
    (ControlAffineODE.autonomous f g).IsGenericallyLocallyWeaklyObservable M ↔
      genericNOMRank f g n M = n := by
  set sys := ControlAffineODE.autonomous f g
  have hsys : sys.IsAnalyticOn M := ControlAffineODE.isAnalyticOn_autonomous_iff.mpr ⟨hf, hg⟩
  rw [sys.isGenericallyLocallyWeaklyObservable_iff_genericObsRank_eq hM hconn hsys,
    genericNOMRank_self_eq_genericObsRank hM hconn hf hg]

/-- **Autonomous Generic Observability via Order-`n` NOM Witness**: on a nonempty, open, connected
domain `M ⊆ ℝⁿ`, a real-analytic autonomous system `(f, g)` is generically locally weakly
observable on `M` if and only if `(iterLieObsMatrix f g n x).rank = n` at some `x ∈ M`. -/
theorem isGenericallyLocallyWeaklyObservable_autonomous_iff_exists_rank_eq
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)}
    (hM : IsOpen M) (hconn : IsConnected M) (hf : AnalyticOnNhd ℝ f M)
    (hg : AnalyticOnNhd ℝ g M) :
    (ControlAffineODE.autonomous f g).IsGenericallyLocallyWeaklyObservable M ↔
      ∃ x ∈ M, (iterLieObsMatrix f g n x).rank = n := by
  rw [isGenericallyLocallyWeaklyObservable_autonomous_iff_genericNOMRank_eq hM hconn hf hg]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hrank⟩ ↦ le_antisymm (genericNOMRank_le_n f g n M)
    (le_trans (le_of_eq hrank.symm) (rank_iterLieObsMatrix_le_genericNOMRank f g n hx))⟩
  obtain ⟨x, hx, hx_eq⟩ := exists_mem_rank_iterLieObsMatrix_eq_genericNOMRank f g n hconn.nonempty
  exact ⟨x, hx, hx_eq.trans h⟩

end AnguelovaTruncation

/-! ### Linear Kalman Equivalence & Sharpness Witnesses -/

/-- **Kalman Linear Observability Equivalence**: for any linear autonomous system
$\dot{x} = A x$, $y = C x$ on `ℝⁿ`, generic local weak observability on `Set.univ` is equivalent to
`(iterLieObsMatrix (fun x ↦ A *ᵥ x) (fun x ↦ C *ᵥ x) n 0).rank = n`. -/
theorem isGenericallyLocallyWeaklyObservable_mulVec_iff_rank_eq {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    (ControlAffineODE.autonomous (fun x ↦ A *ᵥ x)
      (fun x ↦ C *ᵥ x)).IsGenericallyLocallyWeaklyObservable Set.univ ↔
      (iterLieObsMatrix (fun x ↦ A *ᵥ x) (fun x ↦ C *ᵥ x) n 0).rank = n := by
  have hf : AnalyticOnNhd ℝ (fun x ↦ A *ᵥ x) Set.univ :=
    (Matrix.mulVecLin A).toContinuousLinearMap.analyticOnNhd Set.univ
  have hg : AnalyticOnNhd ℝ (fun x ↦ C *ᵥ x) Set.univ :=
    (Matrix.mulVecLin C).toContinuousLinearMap.analyticOnNhd Set.univ
  have hmat_const : ∀ x : Fin n → ℝ,
      iterLieObsMatrix (fun y ↦ A *ᵥ y) (fun y ↦ C *ᵥ y) n x =
        iterLieObsMatrix (fun y ↦ A *ᵥ y) (fun y ↦ C *ᵥ y) n 0 := fun x ↦ by
    ext row j; obtain ⟨⟨q, ℓ⟩, rfl⟩ := finProdFinEquiv.surjective row
    rw [iterLieObsMatrix_mulVec_apply, iterLieObsMatrix_mulVec_apply]
  rw [isGenericallyLocallyWeaklyObservable_autonomous_iff_exists_rank_eq
    isOpen_univ isConnected_univ hf hg]
  simp [hmat_const]

/-- **Connectedness Sharpness Counterexample**: on the disconnected open set
`M = (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' (Set.Ioo 0 1 ∪ Set.Ioo 2 3)`, the piecewise-analytic system
`f = 0`, `g x = if x 0 < 3 / 2 then x else 0` satisfies `IsOpen M`, `IsAnalyticOn M`, and
`genericObsRank M = 1`, yet fails to be generically locally weakly observable on `M`. -/
theorem exists_disconnected_genericObsRank_eq_not_genericallyLocallyWeaklyObservable :
    let M : Set (Fin 1 → ℝ) := (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' (Set.Ioo 0 1 ∪ Set.Ioo 2 3)
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := 0
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ if x 0 < (3 : ℝ) / 2 then x else 0
    IsOpen M ∧ (ControlAffineODE.autonomous f g).IsAnalyticOn M ∧
      (ControlAffineODE.autonomous f g).genericObsRank M = 1 ∧
      ¬ (ControlAffineODE.autonomous f g).IsGenericallyLocallyWeaklyObservable M := by
  intro M f g
  have hM_open : IsOpen M := (isOpen_Ioo.union isOpen_Ioo).preimage (continuous_apply 0)
  have hO₁ : IsOpen {y : Fin 1 → ℝ | y 0 < (3 : ℝ) / 2} :=
    isOpen_lt (continuous_apply 0) continuous_const
  have hO₂ : IsOpen {y : Fin 1 → ℝ | (3 : ℝ) / 2 < y 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hg_an : AnalyticOnNhd ℝ g M := fun x hx ↦ by
    rcases hx with hx1 | hx2
    · refine analyticAt_id.congr ?_
      filter_upwards [hO₁.mem_nhds (show x 0 < 3 / 2 by linarith [hx1.2])] with y hy
      have hy_lt : y 0 < (3 : ℝ) / 2 := hy
      simp only [id_eq, g, hy_lt, ↓reduceIte]
    · refine (analyticAt_const (v := (0 : Fin 1 → ℝ))).congr ?_
      filter_upwards [hO₂.mem_nhds (show (3 : ℝ) / 2 < x 0 by linarith [hx2.1])] with y hy
      have hy_nlt : ¬ y 0 < (3 : ℝ) / 2 := not_lt.mpr (le_of_lt hy)
      simp only [g, hy_nlt, ↓reduceIte]
  have hsys_an : (ControlAffineODE.autonomous f g).IsAnalyticOn M :=
    ControlAffineODE.isAnalyticOn_autonomous_iff.mpr ⟨analyticOnNhd_const, hg_an⟩
  have hrank : (ControlAffineODE.autonomous f g).genericObsRank M = 1 := by
    refine le_antisymm ((ControlAffineODE.autonomous f g).genericObsRank_le M) ?_
    have hx₁_mem : ![(1 : ℝ) / 2] ∈ M := Or.inl ⟨by norm_num, by norm_num⟩
    refine le_trans ?_
      ((ControlAffineODE.autonomous f g).finrank_obsCodist_le_genericObsRank hx₁_mem)
    have hev : (fun y : Fin 1 → ℝ ↦ g y 0) =ᶠ[𝓝 ![(1 : ℝ) / 2]]
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 := by
      filter_upwards [hO₁.mem_nhds (by simp; norm_num)] with y hy
      have hy_lt : y 0 < (3 : ℝ) / 2 := hy
      simp only [g, hy_lt, ↓reduceIte, ContinuousLinearMap.proj_apply]
    have hmem : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 ∈
        (ControlAffineODE.autonomous f g).obsCodist ![(1 : ℝ) / 2] := by
      have h := (ControlAffineODE.autonomous f g).fderiv_mem_obsCodist
        ((ControlAffineODE.autonomous f g).output_coord_mem_obsSpace 0) ![(1 : ℝ) / 2]
      rwa [ControlAffineODE.output_autonomous, hev.fderiv_eq,
        ContinuousLinearMap.fderiv] at h
    have hne0 : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 ≠ 0 := fun h0 ↦ by
      have h1 := DFunLike.congr_fun h0 ![1]; simp at h1
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hmem⟩, Subtype.coe_ne_coe.mp hne0⟩
  have hnot_gen :
      ¬ (ControlAffineODE.autonomous f g).IsGenericallyLocallyWeaklyObservable M := by
    rw [ControlAffineODE.isGenericallyLocallyWeaklyObservable_iff]
    rintro ⟨W, -, -, hM_cl, hW_obs⟩
    have hI₂_open : IsOpen ((fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Ioo 2 3) :=
      isOpen_Ioo.preimage (continuous_apply 0)
    obtain ⟨z, hzI₂, hzW⟩ := mem_closure_iff.mp
      (hM_cl (Or.inr ⟨by norm_num, by norm_num⟩ : ![(5 : ℝ) / 2] ∈ M)) _ hI₂_open
      (by simp; norm_num)
    have hobs_z := hW_obs z hzW
    rw [ControlAffineODE.isLocallyWeaklyObservableAt_iff] at hobs_z
    obtain ⟨-, U, hU_open, -, hzU, hU_spec⟩ := hobs_z
    set V : Set (Fin 1 → ℝ) := U ∩ (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Ioo 2 3
    have hV_open : IsOpen V := hU_open.inter hI₂_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open z ⟨hzU, hzI₂⟩
    set z' : Fin 1 → ℝ := z + ![ε / 2]
    have hz'V : z' ∈ V := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hn : ‖![ε / 2]‖ ≤ ε / 2 :=
        (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i ↦ by
          fin_cases i; simp [abs_of_pos hε]
      linarith)
    have hz'_ne : z' ≠ z := fun heq ↦ by
      have h0 := congr_fun heq 0
      simp only [z', Pi.add_apply, Matrix.cons_val_zero] at h0; linarith
    have hz'_ind : z' ∈ (ControlAffineODE.autonomous f g).indistinguishableSet z V := by
      rw [ControlAffineODE.mem_indistinguishableSet_iff]
      refine ⟨hz'V, ?_⟩
      rw [ControlAffineODE.distinguishableOn_def]
      rintro ⟨T, u, γ₀, γ₁, -, hγ₀, hγ₁, t, ht, hne_out⟩
      rw [ControlAffineODE.isTrajectoryOn_def] at hγ₀ hγ₁
      have hγ₀_eq : γ₀ t = z := by simpa [f] using hγ₀.2.2.2.2 t ht
      have hγ₁_eq : γ₁ t = z' := by simpa [f] using hγ₁.2.2.2.2 t ht
      apply hne_out
      rw [ControlAffineODE.output_autonomous, hγ₀_eq, hγ₁_eq]
      have hz_gt : ¬ z 0 < (3 : ℝ) / 2 := not_lt.mpr (by linarith [hzI₂.1])
      have hz'_gt : ¬ z' 0 < (3 : ℝ) / 2 := not_lt.mpr (by linarith [hz'V.2.1])
      simp [g, hz_gt, hz'_gt]
    rw [hU_spec V hV_open Set.inter_subset_left ⟨hzU, hzI₂⟩, Set.mem_singleton_iff] at hz'_ind
    exact hz'_ne hz'_ind
  exact ⟨hM_open, hsys_an, hrank, hnot_gen⟩

/-- Bilinear polynomial drift vector field `x ↦ ![x 0 * x 1, 0]` on `ℝ²` separating generic local
weak observability on `ℝ²` from pointwise local weak observability at the origin `0`. -/
@[expose] def bilinearWitnessDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0 * x 1, 0]

theorem bilinearWitnessDrift_def :
    bilinearWitnessDrift = fun x : Fin 2 → ℝ ↦ ![x 0 * x 1, 0] := rfl

@[simp, grind =] theorem bilinearWitnessDrift_apply (x : Fin 2 → ℝ) :
    bilinearWitnessDrift x = ![x 0 * x 1, 0] := rfl

/-- Linear scalar readout `x ↦ ![x 0]` paired with `PaperLib.Dynamics.bilinearWitnessDrift`
on `ℝ²`. -/
@[expose] def bilinearWitnessOutput (x : Fin 2 → ℝ) : Fin 1 → ℝ := ![x 0]

theorem bilinearWitnessOutput_def :
    bilinearWitnessOutput = fun x : Fin 2 → ℝ ↦ ![x 0] := rfl

@[simp, grind =] theorem bilinearWitnessOutput_apply (x : Fin 2 → ℝ) :
    bilinearWitnessOutput x = ![x 0] := rfl

private lemma analyticOnNhd_bilinearWitnessDrift :
    AnalyticOnNhd ℝ bilinearWitnessDrift Set.univ := by
  refine analyticOnNhd_pi_iff.mpr fun i ↦ ?_
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  fin_cases i
  · exact (p0.analyticOnNhd Set.univ).mul (p1.analyticOnNhd Set.univ)
  · exact analyticOnNhd_const (v := (0 : ℝ))

private lemma analyticOnNhd_bilinearWitnessOutput :
    AnalyticOnNhd ℝ bilinearWitnessOutput Set.univ := by
  refine analyticOnNhd_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticOnNhd Set.univ

private lemma hasFDerivAt_bilinear_one (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 * y 1)
      (x 0 • ContinuousLinearMap.proj (R := ℝ) 1 +
        x 1 • ContinuousLinearMap.proj (R := ℝ) 0) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := x)).mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := x))

private lemma iterLieDerivMap_bilinearWitness_one :
    iterLieDerivMap bilinearWitnessDrift 1 bilinearWitnessOutput =
      fun x : Fin 2 → ℝ ↦ ![x 0 * x 1] := by
  ext x ℓ; obtain rfl : ℓ = 0 := Subsingleton.elim ℓ 0
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have hg_diff : DifferentiableAt ℝ bilinearWitnessOutput x :=
    differentiableAt_pi.mpr fun i ↦ by fin_cases i; exact p0.differentiableAt
  rw [iterLieDerivMap_succ, iterLieDerivMap_zero, lieDerivMap_apply_eq_lieDerivVec _ hg_diff 0,
    lieDerivVec_apply]
  change fderiv ℝ ⇑p0 x (bilinearWitnessDrift x) = x 0 * x 1
  rw [p0.fderiv]; simp [p0]

private lemma iterLieDerivMap_bilinearWitness_two :
    iterLieDerivMap bilinearWitnessDrift 2 bilinearWitnessOutput =
      fun x : Fin 2 → ℝ ↦ ![x 0 * x 1 * x 1] := by
  ext x ℓ; obtain rfl : ℓ = 0 := Subsingleton.elim ℓ 0
  have hg_diff : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ ![y 0 * y 1]) x :=
    differentiableAt_pi.mpr fun i ↦ by
      fin_cases i; exact (hasFDerivAt_bilinear_one x).differentiableAt
  rw [iterLieDerivMap_succ, iterLieDerivMap_bilinearWitness_one,
    lieDerivMap_apply_eq_lieDerivVec _ hg_diff 0, lieDerivVec_apply]
  change fderiv ℝ (fun y : Fin 2 → ℝ ↦ y 0 * y 1) x (bilinearWitnessDrift x) = x 0 * x 1 * x 1
  rw [(hasFDerivAt_bilinear_one x).fderiv]; simp [mul_comm]

/-- At `![1, 0]`, the order-`2` nonlinear observability matrix of
`(bilinearWitnessDrift, bilinearWitnessOutput)` has full rank `2`. -/
theorem rank_iterLieObsMatrix_bilinearWitness_one_zero :
    (iterLieObsMatrix bilinearWitnessDrift bilinearWitnessOutput 2 ![1, 0]).rank = 2 := by
  refine le_antisymm (rank_iterLieObsMatrix_le_n _ _ 2 ![1, 0]) ?_
  rw [rank_iterLieObsMatrix_eq_finrank_span]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hp0_mem : p0 ∈ Submodule.span ℝ {L : (Fin 2 → ℝ) →L[ℝ] ℝ | ∃ (q : Fin 3) (ℓ : Fin 1),
      L = fderiv ℝ (fun y ↦ iterLieDerivMap bilinearWitnessDrift q.1
        bilinearWitnessOutput y ℓ) ![1, 0]} := by
    refine Submodule.subset_span ⟨0, 0, ?_⟩
    exact (p0.fderiv (x := ![1, 0])).symm
  have hp1_mem : p1 ∈ Submodule.span ℝ {L : (Fin 2 → ℝ) →L[ℝ] ℝ | ∃ (q : Fin 3) (ℓ : Fin 1),
      L = fderiv ℝ (fun y ↦ iterLieDerivMap bilinearWitnessDrift q.1
        bilinearWitnessOutput y ℓ) ![1, 0]} := by
    refine Submodule.subset_span ⟨1, 0, ?_⟩
    change p1 = fderiv ℝ (fun y ↦ iterLieDerivMap bilinearWitnessDrift 1
      bilinearWitnessOutput y 0) ![1, 0]
    rw [iterLieDerivMap_bilinearWitness_one]
    change p1 = fderiv ℝ (fun y : Fin 2 → ℝ ↦ y 0 * y 1) ![1, 0]
    rw [(hasFDerivAt_bilinear_one ![1, 0]).fderiv]; simp [p1]
  have hli : LinearIndependent ℝ ![p0, p1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := DFunLike.congr_fun hc (Pi.single i 1)
    fin_cases i <;> simpa [Fin.sum_univ_two, p0, p1] using hi
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![p0, p1])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine le_trans (le_of_eq hcard.symm) (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩; fin_cases i
  · exact hp0_mem
  · exact hp1_mem

/-- The bilinear polynomial system `(bilinearWitnessDrift, bilinearWitnessOutput)` is generically
locally weakly observable on all of `ℝ²`. -/
theorem isGenericallyLocallyWeaklyObservable_bilinearWitness :
    (ControlAffineODE.autonomous bilinearWitnessDrift
      bilinearWitnessOutput).IsGenericallyLocallyWeaklyObservable Set.univ := by
  rw [isGenericallyLocallyWeaklyObservable_autonomous_iff_exists_rank_eq isOpen_univ
    isConnected_univ analyticOnNhd_bilinearWitnessDrift analyticOnNhd_bilinearWitnessOutput]
  exact ⟨![1, 0], Set.mem_univ _, rank_iterLieObsMatrix_bilinearWitness_one_zero⟩

/-- At the equilibrium `0`, the order-`2` nonlinear observability matrix of
`(bilinearWitnessDrift, bilinearWitnessOutput)` drops to rank `1`. -/
theorem rank_iterLieObsMatrix_bilinearWitness_zero :
    (iterLieObsMatrix bilinearWitnessDrift bilinearWitnessOutput 2 0).rank = 1 := by
  rw [rank_iterLieObsMatrix_eq_finrank_span]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hspan_eq : Submodule.span ℝ {L : (Fin 2 → ℝ) →L[ℝ] ℝ | ∃ (q : Fin 3) (ℓ : Fin 1),
      L = fderiv ℝ (fun y ↦ iterLieDerivMap bilinearWitnessDrift q.1
        bilinearWitnessOutput y ℓ) 0} = ℝ ∙ p0 := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rintro _ ⟨q, ℓ, rfl⟩; fin_cases ℓ; fin_cases q
      · dsimp only
        change fderiv ℝ ⇑p0 0 ∈ ℝ ∙ p0
        rw [p0.fderiv]; exact Submodule.mem_span_singleton_self p0
      · dsimp only; rw [iterLieDerivMap_bilinearWitness_one]
        change fderiv ℝ (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 0 ∈ ℝ ∙ p0
        rw [(hasFDerivAt_bilinear_one 0).fderiv]; simp
      · dsimp only; rw [iterLieDerivMap_bilinearWitness_two]
        change fderiv ℝ (fun y : Fin 2 → ℝ ↦ (y 0 * y 1) * y 1) 0 ∈ ℝ ∙ p0
        have hfd2 := (hasFDerivAt_bilinear_one 0).mul (p1.hasFDerivAt (x := 0))
        change HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 0 * y 1) * y 1) _ 0 at hfd2
        rw [hfd2.fderiv]; simp
    · exact Submodule.subset_span ⟨0, 0, (p0.fderiv (x := 0)).symm⟩
  have hp0_ne : p0 ≠ 0 := fun h0 ↦ by have h1 := DFunLike.congr_fun h0 ![1, 0]; simp [p0] at h1
  rw [hspan_eq, finrank_span_singleton hp0_ne]

/-- Despite being generically locally weakly observable on `ℝ²`, the polynomial system
`(bilinearWitnessDrift, bilinearWitnessOutput)` is not locally weakly observable at `0`. -/
theorem not_isLocallyWeaklyObservableAt_bilinearWitness_zero :
    ¬ (ControlAffineODE.autonomous bilinearWitnessDrift
      bilinearWitnessOutput).IsLocallyWeaklyObservableAt Set.univ 0 := by
  set sys := ControlAffineODE.autonomous bilinearWitnessDrift bilinearWitnessOutput
  have hsys_an : sys.IsAnalyticOn Set.univ :=
    ControlAffineODE.isAnalyticOn_autonomous_iff.mpr
      ⟨analyticOnNhd_bilinearWitnessDrift, analyticOnNhd_bilinearWitnessOutput⟩
  rw [ControlAffineODE.isLocallyWeaklyObservableAt_iff]
  rintro ⟨-, U, hU_open, -, h0U, hU_spec⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  set x₁ : Fin 2 → ℝ := ![0, ε / 2]
  have hx₁U : x₁ ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right]
    have hn : ‖x₁‖ ≤ ε / 2 := (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i ↦ by
      fin_cases i
      · simp [x₁, (half_pos hε).le]
      · simp [x₁, abs_of_pos hε]
    linarith)
  have hx₁_ne : x₁ ≠ 0 := fun heq ↦ by
    have h1 := congr_fun heq 1
    simp only [x₁, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1; linarith
  have hconst_traj : ∀ (z : Fin 2 → ℝ), z 0 = 0 → z ∈ U → ∀ (T : ℝ) (u : ℝ → Fin 0 → ℝ),
      0 ≤ T → sys.IsTrajectoryOn u (fun _ ↦ z) z U T := fun z hz0 hzU T u hT ↦ by
    rw [ControlAffineODE.isTrajectoryOn_def]
    refine ⟨hT, continuousOn_const, rfl, fun _ _ ↦ hzU, fun t _ ↦ ?_⟩
    have hrhs0 : ∀ s : ℝ, sys.rhs z (u s) = 0 := fun s ↦ by simp [sys, hz0]
    simp_rw [hrhs0]; simp
  have hx₁_ind : x₁ ∈ sys.indistinguishableSet 0 U := by
    rw [ControlAffineODE.mem_indistinguishableSet_iff]
    refine ⟨hx₁U, ?_⟩
    rw [ControlAffineODE.distinguishableOn_def]
    rintro ⟨T, u, γ₀, γ₁, hu, hγ₀, hγ₁, t, ht, hne_out⟩
    have hT : 0 ≤ T := by rw [ControlAffineODE.isTrajectoryOn_def] at hγ₀; exact hγ₀.1
    have hγ₀_eq := hγ₀.eqOn_of_isAnalyticOn isOpen_univ hsys_an (Set.subset_univ U) hu
      (hconst_traj 0 rfl h0U T u hT) ht
    have hγ₁_eq := hγ₁.eqOn_of_isAnalyticOn isOpen_univ hsys_an (Set.subset_univ U) hu
      (hconst_traj x₁ rfl hx₁U T u hT) ht
    apply hne_out; rw [hγ₀_eq, hγ₁_eq]; simp [sys, x₁]
  rw [hU_spec U hU_open Set.Subset.rfl h0U, Set.mem_singleton_iff] at hx₁_ind
  exact hx₁_ne hx₁_ind

end PaperLib.Dynamics
