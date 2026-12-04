/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinNeumann

/-!
# Exact Heat Kernel Construction and Kernel Regularity on Chiral Spinors

Defines the Levi/Volterra spin heat kernel approximants
`spinHeatKernelApprox C N := spinParametrix C N +`
`spinKernelConv (spinParametrix C N) (spinNeumannKernel C N)`
and the canonical spin heat kernel `spinHeatKernel C := spinHeatKernelApprox C (2 * (k + 1) + 3)`
together with the associated integral operators `spinHeatOpApprox` and `spinHeatOp`.

## Main results

- `TauCeti.hasDerivAt_spinHeatKernelApprox`: pointwise exact heat PDE
  `(∂_t + D_x²) (spinHeatKernelApprox C N t x y v_y) = 0` for `2 * (k + 1) + 3 ≤ N` and
  `t > 0`.
- `TauCeti.exists_bound_hsNorm_spinHeatKernelApprox_sub_parametrix`: uniform `O(t³)`
  Hilbert–Schmidt error bound between `spinHeatKernelApprox C N` and `spinParametrix C N` on
  `(0, T]`.
- `TauCeti.exists_bound_iteratedFDeriv_spinHeatKernelApprox_on_Icc`: uniform `C^m` spatial
  derivative bound on `[t₁, t₂] × Kx × Ky`.
- `TauCeti.exists_approx_id_spinHeatOpApprox`: uniform approximate identity
  `spinHeatOpApprox C N t σ → σ` as `t → 0⁺` for every `C^0` spinor section `σ`.
- `TauCeti.contDiffOn_integral_spinKernelInFrame_spinHeatKernelApprox` and
  `TauCeti.exists_bound_iteratedFDeriv_integral_spinKernelInFrame_spinHeatKernelApprox`:
  `C^m` spatial smoothness and exact `iteratedFDeriv` commutation for Bochner integrals of
  `spinHeatKernelApprox` against arbitrary `L¹` patch-supported `SpinCoordSpace`-valued functions.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti
open PaperLib (aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
  continuousOn_iteratedFDeriv_snd_of_contDiffOn)

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (spinFrameKernelCoord_comp_apply spinToFrame_eq_toLp
  frameToSpin_spinToFrame continuousOn_spinToFrame_of_isSmoothSpinor
  continuous_spinParametrixTerm_apply SpinSpace spinSpaceMetric spinLaplacianFun)

section SpinHeatKernelDefs

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- Order-`N` exact spin heat kernel
`H_N(t, x, y) = P_N(t, x, y) + (P_N ⋆ Q_N)(t, x, y)` built from the order-`N` spin parametrix
and its Neumann resolvent kernel. -/
def spinHeatKernelApprox {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) (x y : M) : SpinKernelFiber P x y :=
  spinParametrix C N t x y +
    spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t x y

/-- Canonical spin heat kernel `H(t, x, y) := spinHeatKernelApprox C (2 * (k + 1) + 3) t x y`
(minimal order satisfying `2 + 4 ≤ 2 * (N - 2 * (k + 1))`). Shown independent of `N` in
`SpinHeatProps`. -/
def spinHeatKernel {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (t : ℝ) (x y : M) : SpinKernelFiber P x y :=
  spinHeatKernelApprox C (2 * (k + 1) + 3) t x y

/-- Integral spin heat operator associated to `spinHeatKernelApprox C N`. -/
def spinHeatOpApprox {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ)
    (σ : Π x : M, SpinSpace P x) : Π x : M, SpinSpace P x :=
  fun x ↦ ∫ y, spinHeatKernelApprox C N t x y (σ y) ∂riemannianVolume 𝓘(ℝ, E) M

/-- Canonical integral spin heat operator associated to `spinHeatKernel C`. -/
def spinHeatOp {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (t : ℝ)
    (σ : Π x : M, SpinSpace P x) : Π x : M, SpinSpace P x :=
  spinHeatOpApprox C (2 * (k + 1) + 3) t σ

theorem spinHeatKernelApprox_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) (x y : M) :
    spinHeatKernelApprox C N t x y =
      spinParametrix C N t x y +
        spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t x y := rfl

theorem spinHeatKernel_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (t : ℝ) (x y : M) :
    spinHeatKernel C t x y = spinHeatKernelApprox C (2 * (k + 1) + 3) t x y := rfl

theorem spinHeatOpApprox_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ)
    (σ : Π x : M, SpinSpace P x) (x : M) :
    spinHeatOpApprox C N t σ x =
      ∫ y, spinHeatKernelApprox C N t x y (σ y) ∂riemannianVolume 𝓘(ℝ, E) M := rfl

theorem spinHeatOp_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (t : ℝ)
    (σ : Π x : M, SpinSpace P x) (x : M) :
    spinHeatOp C t σ x = spinHeatOpApprox C (2 * (k + 1) + 3) t σ x := rfl

@[simp]
theorem spinHeatKernelApprox_sub_parametrix {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (N : ℕ) (t : ℝ) (x y : M) :
    spinHeatKernelApprox C N t x y - spinParametrix C N t x y =
      spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t x y := by
  rw [spinHeatKernelApprox_def, add_sub_cancel_left]

@[simp]
theorem spinHeatOpApprox_zero {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) :
    spinHeatOpApprox C N t 0 = 0 := by
  funext x
  change ∫ y, spinHeatKernelApprox C N t x y 0 ∂riemannianVolume 𝓘(ℝ, E) M = 0
  simp

@[simp]
theorem spinHeatOpApprox_smul {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) (c : ℝ)
    (σ : Π x : M, SpinSpace P x) :
    spinHeatOpApprox C N t (c • σ) = c • spinHeatOpApprox C N t σ := by
  funext x
  change ∫ y, spinHeatKernelApprox C N t x y (c • σ y) ∂riemannianVolume 𝓘(ℝ, E) M =
    c • ∫ y, spinHeatKernelApprox C N t x y (σ y) ∂riemannianVolume 𝓘(ℝ, E) M
  simp_rw [ContinuousLinearMap.map_smul_of_tower, integral_smul]

/-! ### 2. Frame regularity and uniform compact bounds -/

theorem spinKernelInFrame_spinHeatKernelApprox {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (N : ℕ) (t : ℝ) (Qx Py : SpinFramePatch hdim o P S)
    (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) (y : M) :
    spinKernelInFrame Qx Py (spinHeatKernelApprox C N t) u y =
      spinKernelInFrame Qx Py (spinParametrix C N t) u y +
        spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t) u y := by
  by_cases h : u ∈ Qx.norm.frameCoord ∧ y ∈ Py.norm.frameSet
  · rw [spinKernelInFrame_of_mem Qx Py _ h.1 h.2,
      spinKernelInFrame_of_mem Qx Py _ h.1 h.2,
      spinKernelInFrame_of_mem Qx Py _ h.1 h.2,
      spinHeatKernelApprox_def, spinFrameKernelCoord_add]
  · rw [not_and_or] at h
    rcases h with hu | hy
    · simp [spinKernelInFrame_of_not_mem, hu]
    · simp [spinKernelInFrame_of_not_mem, hy]

/-- `spinKernelInFrame` of `spinHeatKernelApprox C N t` is `C^m` in `u` on
`Qx.norm.frameCoord`. -/
theorem contDiffOn_spinKernelInFrame_spinHeatKernelApprox_x {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {t : ℝ} (ht : 0 < t)
    (Qx Py : SpinFramePatch hdim o P S) {y : M} (hy : y ∈ Py.norm.frameSet) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ spinKernelInFrame Qx Py (spinHeatKernelApprox C N t) u y)
      Qx.norm.frameCoord := by
  have hT : 0 < t + 1 := by linarith
  have hQ := isRegularSpinKernelFamily_spinNeumannKernel C hN hm hT
  have hPQ := isRegularSpinKernelFamily_spinKernelConv_spinParametrix C N hT hQ
  have hpar_joint := contDiffOn_spinKernelInFrame_spinParametrix_joint C N Qx Py
  have hpar_x : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u y) Qx.norm.frameCoord := by
    have hcomp : ContDiffOn ℝ ∞
        (fun u ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u
          (Py.norm.chartFromV (Py.norm.chartToV y))) Qx.norm.frameCoord := by
      refine hpar_joint.comp
        (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const)) ?_
      intro u hu
      exact ⟨ht, hu, Py.norm.chartToV_mem_frameCoord hy⟩
    have hcongr : (fun u ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u
        (Py.norm.chartFromV (Py.norm.chartToV y))) =
        fun u ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u y := by
      rw [Py.norm.chartFromV_chartToV hy]
    rw [hcongr] at hcomp
    exact hcomp.of_le (by simp)
  have hconv_x := hPQ.contDiffOn_x t ⟨ht, by linarith⟩ Qx Py y hy
  have hEq : (fun u ↦ spinKernelInFrame Qx Py (spinHeatKernelApprox C N t) u y) =
      fun u ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u y +
        spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t) u y :=
    funext fun u ↦ spinKernelInFrame_spinHeatKernelApprox C N t Qx Py u y
  rw [hEq]
  exact hpar_x.add hconv_x

/-- Joint continuity of `spinHeatKernelApprox C N` in `(t, u, w)` on `(0, T] × Qx × Py`. -/
theorem continuousOn_spinKernelInFrame_spinHeatKernelApprox_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T)
    (Qx Py : SpinFramePatch hdim o P S) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinHeatKernelApprox C N p.1) p.2.1
          (Py.norm.chartFromV p.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) := by
  have hQ := isRegularSpinKernelFamily_spinNeumannKernel C hN (m := 0) (by omega) hT
  have hPQ := isRegularSpinKernelFamily_spinKernelConv_spinParametrix C N hT hQ
  have hpar := (contDiffOn_spinKernelInFrame_spinParametrix_joint C N Qx Py).continuousOn.mono
    (show Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord ⊆
      Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord
      from fun p hp ↦ ⟨hp.1.1, hp.2⟩)
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinHeatKernelApprox C N p.1) p.2.1
          (Py.norm.chartFromV p.2.2)) =
      fun p ↦ spinKernelInFrame Qx Py (spinParametrix C N p.1) p.2.1
          (Py.norm.chartFromV p.2.2) +
        spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) p.1) p.2.1
          (Py.norm.chartFromV p.2.2) :=
    funext fun p ↦ spinKernelInFrame_spinHeatKernelApprox C N p.1 Qx Py p.2.1 _
  rw [hEq]
  exact hpar.add (hPQ.continuousOn_joint Qx Py)

/-- Uniform `C^m` spatial derivative bound for `spinHeatKernelApprox C N` on
`[t₁, t₂] × Kx × Ky`. -/
theorem exists_bound_iteratedFDeriv_spinHeatKernelApprox_on_Icc
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1)))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (Qx Py : SpinFramePatch hdim o P S)
    {Kx Ky : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))}
    (hKx : IsCompact Kx) (hKx_sub : Kx ⊆ Qx.norm.frameCoord)
    (hKy : IsCompact Ky) (hKy_sub : Ky ⊆ Py.norm.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ Kx, ∀ w ∈ Ky, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py (spinHeatKernelApprox C N t) u'
          (Py.norm.chartFromV w)) u‖ ≤ B := by
  have ht₂_pos : 0 < t₂ := ht₁.trans_le ht₁₂
  have hQ := isRegularSpinKernelFamily_spinNeumannKernel C hN hm ht₂_pos
  have hPQ := isRegularSpinKernelFamily_spinKernelConv_spinParametrix C N ht₂_pos hQ
  obtain ⟨Bq, hBq_nn, hBq⟩ := hPQ.exists_bound Qx Py hKx hKx_sub
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let Fswap : (ℝ × V) × V → SpinEndCoord Fpos Fneg :=
    fun q ↦ spinKernelInFrame Qx Py (spinParametrix C N q.1.1) q.2 (Py.norm.chartFromV q.1.2)
  let Oswap : Set ((ℝ × V) × V) :=
    (Set.Ioi (0 : ℝ) ×ˢ Py.norm.frameCoord) ×ˢ Qx.norm.frameCoord
  have hOswap : IsOpen Oswap :=
    (isOpen_Ioi.prod Py.norm.isOpen_frameCoord).prod Qx.norm.isOpen_frameCoord
  have hFswap_cd : ContDiffOn ℝ ∞ Fswap Oswap := by
    let swap : (ℝ × V) × V → ℝ × V × V := fun q ↦ (q.1.1, q.2, q.1.2)
    have hswap_cd : ContDiff ℝ ∞ swap :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (contDiffOn_spinKernelInFrame_spinParametrix_joint C N Qx Py).comp hswap_cd.contDiffOn
      fun q hq ↦ ⟨hq.1.1, hq.2, hq.1.2⟩
  let Kswap : Set ((ℝ × V) × V) := (Set.Icc t₁ t₂ ×ˢ Ky) ×ˢ Kx
  have hKswap_cmp : IsCompact Kswap := (isCompact_Icc.prod hKy).prod hKx
  have hKswap_sub : Kswap ⊆ Oswap := fun q hq ↦
    ⟨⟨ht₁.trans_le hq.1.1.1, hKy_sub hq.1.2⟩, hKx_sub hq.2⟩
  have hpar_j : ∀ j : ℕ, ∃ Bp : ℝ, 0 ≤ Bp ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ Kx, ∀ w ∈ Ky,
        ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u'
          (Py.norm.chartFromV w)) u‖ ≤ Bp := fun j ↦ by
    have hcont := continuousOn_iteratedFDeriv_snd_of_contDiffOn hOswap hFswap_cd j
    obtain ⟨M_j, hM_j⟩ := hKswap_cmp.exists_bound_of_continuousOn (hcont.mono hKswap_sub)
    refine ⟨max M_j 0, le_max_right _ _, fun t ht u hu w hw ↦ ?_⟩
    exact (hM_j ((t, w), u) ⟨⟨ht, hw⟩, hu⟩).trans (le_max_left _ _)
  choose Bp hBp_nn hBp using hpar_j
  let Bsum : ℝ := ∑ j ∈ Finset.range (m + 1), Bp j
  refine ⟨Bsum + Bq * t₂ ^ 2,
    add_nonneg (Finset.sum_nonneg fun j _ ↦ hBp_nn j) (by positivity),
    fun t ht u hu w hw j hj ↦ ?_⟩
  have ht_pos : 0 < t := ht₁.trans_le ht.1
  have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) t₂ := ⟨ht_pos, ht.2⟩
  have hy : Py.norm.chartFromV w ∈ Py.norm.frameSet :=
    Py.norm.chartFromV_mem_frameSet (hKy_sub hw)
  have hu_fr : u ∈ Qx.norm.frameCoord := hKx_sub hu
  have hpar_cd : ContDiffAt ℝ (j : WithTop ℕ∞)
      (fun u' ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u' (Py.norm.chartFromV w)) u := by
    have h1 : ContDiffOn ℝ ∞
        (fun u' ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u' (Py.norm.chartFromV w))
        Qx.norm.frameCoord := by
      refine (contDiffOn_spinKernelInFrame_spinParametrix_joint C N Qx Py).comp
        (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const)) ?_
      intro u' hu'
      exact ⟨ht_pos, hu', hKy_sub hw⟩
    exact (h1.contDiffAt (Qx.norm.isOpen_frameCoord.mem_nhds hu_fr)).of_le (by simp)
  have hconv_cd : ContDiffAt ℝ (j : WithTop ℕ∞)
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t) u'
        (Py.norm.chartFromV w)) u :=
    ((hPQ.contDiffOn_x t ht_Ioc Qx Py _ hy).contDiffAt
      (Qx.norm.isOpen_frameCoord.mem_nhds hu_fr)).of_le (by exact_mod_cast hj)
  have hfun : (fun u' ↦ spinKernelInFrame Qx Py (spinHeatKernelApprox C N t) u'
        (Py.norm.chartFromV w)) =
      (fun u' ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u' (Py.norm.chartFromV w)) +
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t) u'
        (Py.norm.chartFromV w)) :=
    funext fun u' ↦ spinKernelInFrame_spinHeatKernelApprox C N t Qx Py u' _
  rw [hfun, iteratedFDeriv_add_apply hpar_cd hconv_cd]
  calc ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u'
          (Py.norm.chartFromV w)) u +
        iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t) u'
          (Py.norm.chartFromV w)) u‖
      ≤ ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py (spinParametrix C N t) u'
            (Py.norm.chartFromV w)) u‖ +
        ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t) u'
          (Py.norm.chartFromV w)) u‖ :=
        norm_add_le _ _
    _ ≤ Bp j + Bq * t ^ 2 :=
        add_le_add (hBp j t ht u hu w hw) (hBq t ht_Ioc _ hy u hu j hj)
    _ ≤ Bsum + Bq * t₂ ^ 2 := by
        refine add_le_add
          (Finset.single_le_sum (fun r _ ↦ hBp_nn r) (Finset.mem_range.mpr (by omega)))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht.2 2) hBq_nn)

/-- Uniform `O(t³)` Hilbert–Schmidt error bound between `spinHeatKernelApprox C N` and
`spinParametrix C N` on `(0, T]`. -/
theorem exists_bound_hsNorm_spinHeatKernelApprox_sub_parametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      spinKernelHSNorm P (spinHeatKernelApprox C N t x y - spinParametrix C N t x y) ≤
        B * t ^ 3 := by
  have hQ := isRegularSpinKernelFamily_spinNeumannKernel C hN (m := 0) (by omega) hT
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_spinKernelConv_spinParametrix C N hT hQ
  refine ⟨B, hB_nn, fun t ht x y ↦ ?_⟩
  rw [spinHeatKernelApprox_sub_parametrix]
  exact hB t ht x y

/-- Helper: image of `tsupport (C.pou r)` in patch `r` is compact and inside `frameCoord`. -/
theorem isCompact_tsupport_chartToV_spin {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (r : Fin C.numPatches) :
    IsCompact ((C.patch r).norm.chartToV '' tsupport (C.pou r)) :=
  (C.normCover.isCompact_tsupport r).image_of_continuousOn
    ((C.patch r).norm.contMDiffOn_chartToV.continuousOn.mono
      ((C.normCover.tsupport_subset_baseSet r).trans (C.patch r).norm.baseSet_subset_frameSet))

theorem tsupport_chartToV_subset_frameCoord_spin {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (r : Fin C.numPatches) :
    (C.patch r).norm.chartToV '' tsupport (C.pou r) ⊆ (C.patch r).norm.frameCoord := by
  rintro _ ⟨y, hy, rfl⟩
  exact (C.patch r).norm.chartToV_mem_frameCoord
    ((C.patch r).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy))

/-- Global uniform Hilbert–Schmidt norm bound for `spinHeatKernelApprox C N` on
`[t₁, t₂] × M × M`. -/
theorem exists_bound_hsNorm_spinHeatKernelApprox_on_Icc
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1)))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc t₁ t₂, ∀ x y : M,
      spinKernelHSNorm P (spinHeatKernelApprox C N t x y) ≤ B := by
  classical
  have hpair : ∀ i j : Fin C.numPatches, ∃ B_ij : ℝ, 0 ≤ B_ij ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ x ∈ tsupport (C.pou i), ∀ y ∈ tsupport (C.pou j),
        ‖spinKernelInFrame (C.patch i) (C.patch j) (spinHeatKernelApprox C N t)
          ((C.patch i).norm.chartToV x) y‖ ≤ B_ij := fun i j ↦ by
    obtain ⟨B_ij, hB_ij_nn, hB_ij⟩ := exists_bound_iteratedFDeriv_spinHeatKernelApprox_on_Icc C
      (m := 0) hN (by omega) ht₁ ht₁₂ (C.patch i) (C.patch j)
      (isCompact_tsupport_chartToV_spin C i) (tsupport_chartToV_subset_frameCoord_spin C i)
      (isCompact_tsupport_chartToV_spin C j) (tsupport_chartToV_subset_frameCoord_spin C j)
    refine ⟨B_ij, hB_ij_nn, fun t ht x hx y hy ↦ ?_⟩
    have hy_fr : y ∈ (C.patch j).norm.frameSet :=
      (C.patch j).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet j hy)
    have h0 := hB_ij t ht ((C.patch i).norm.chartToV x) (Set.mem_image_of_mem _ hx)
      ((C.patch j).norm.chartToV y) (Set.mem_image_of_mem _ hy) 0 le_rfl
    rw [norm_iteratedFDeriv_zero, (C.patch j).norm.chartFromV_chartToV hy_fr] at h0
    exact h0
  choose B_ij hB_ij_nn hB_ij using hpair
  let cdim : ℝ := Real.sqrt (Module.finrank ℝ (Fpos × Fneg))
  let Bmax : ℝ := ∑ i : Fin C.numPatches, ∑ j : Fin C.numPatches, B_ij i j
  refine ⟨cdim * Bmax, mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB_ij_nn i j),
    fun t ht x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := C.normCover.exists_mem_support x
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support y
  have hx_fr : x ∈ (C.patch i).norm.frameSet :=
    (C.patch i).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet i hi)
  have hy_fr : y ∈ (C.patch j).norm.frameSet :=
    (C.patch j).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  have h1 := spinKernelHSNorm_le_of_spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
    (spinHeatKernelApprox C N t x y)
  have hcoord : spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
      (spinHeatKernelApprox C N t x y) =
      spinKernelInFrame (C.patch i) (C.patch j) (spinHeatKernelApprox C N t)
        ((C.patch i).norm.chartToV x) y := by
    rw [spinKernelInFrame_of_mem (C.patch i) (C.patch j) _
      ((C.patch i).norm.chartToV_mem_frameCoord hx_fr) hy_fr]
    have hcongr : ∀ {x' : M} (hx' : x' ∈ (C.patch i).norm.frameSet), x' = x →
        spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
          (spinHeatKernelApprox C N t x y) =
        spinFrameKernelCoord (C.patch i) (C.patch j) hx' hy_fr
          (spinHeatKernelApprox C N t x' y) := by
      rintro _ _ rfl; rfl
    exact hcongr _ ((C.patch i).norm.chartFromV_chartToV hx_fr)
  have h2 : ‖spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
      (spinHeatKernelApprox C N t x y)‖ ≤ Bmax := by
    rw [hcoord]
    refine (hB_ij i j t ht x (subset_tsupport _ hi) y (subset_tsupport _ hj)).trans ?_
    exact (Finset.single_le_sum (f := fun j' ↦ B_ij i j') (fun j' _ ↦ hB_ij_nn i j')
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i' ↦ ∑ j' : Fin C.numPatches, B_ij i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hB_ij_nn i' j') (Finset.mem_univ i))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-- At fixed `t > 0`, `y : M`, `v_y`, `x ↦ spinHeatKernelApprox C N t x y v_y` is `C^m`. -/
theorem isSmoothSpinor_spinHeatKernelApprox_x {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {t : ℝ} (ht : 0 < t)
    (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P (m : WithTop ℕ∞) (fun x ↦ spinHeatKernelApprox C N t x y v_y) := by
  have hT : 0 < t + 1 := by linarith
  have hQ := isRegularSpinKernelFamily_spinNeumannKernel C hN hm hT
  have hPQ := isRegularSpinKernelFamily_spinKernelConv_spinParametrix C N hT hQ
  have h1 : IsSmoothSpinor P (m : WithTop ℕ∞) (fun x ↦ spinParametrix C N t x y v_y) :=
    (isSmoothSpinor_spinParametrix C N ht y v_y).of_le (by simp)
  have h2 : IsSmoothSpinor P (m : WithTop ℕ∞)
      (fun x ↦ spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t x y v_y) :=
    hPQ.isSmoothSpinor_x C ⟨ht, by linarith⟩ y v_y
  intro x
  have hsum := (h1 x).add_section (h2 x)
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp only [spinHeatKernelApprox_def, Pi.add_apply, add_apply])

/-! ### 3. Exact pointwise heat equation for `spinHeatKernelApprox` -/

private theorem spinLaplacianFun_add_of_two {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {σ₁ σ₂ : Π z : M, SpinSpace P z}
    (h₁ : IsSmoothSpinor P 2 σ₁) (h₂ : IsSmoothSpinor P 2 σ₂) (x : M) :
    spinLaplacianFun P S (fun z ↦ σ₁ z + σ₂ z) x =
      spinLaplacianFun P S σ₁ x + spinLaplacianFun P S σ₂ x := by
  obtain ⟨i, hi⟩ := C.normCover.exists_mem_support x
  let Q := C.patch i
  have hx : x ∈ Q.norm.frameSet :=
    Q.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet i hi)
  let u := Q.norm.chartToV x
  have hu : u ∈ Q.norm.frameCoord := Q.norm.chartToV_mem_frameCoord hx
  have hux : Q.norm.chartFromV u = x := Q.norm.chartFromV_chartToV hx
  let coord : (Π z : M, SpinSpace P z) →
      EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
    fun σ w ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV w),
      σ (Q.norm.chartFromV w)⟫_ℝ)
  have hcd_frame : ∀ (σ : Π z : M, SpinSpace P z), IsSmoothSpinor P 2 σ →
      ContDiffOn ℝ 2 (coord σ) Q.norm.frameCoord := fun σ hσ ↦ by
    refine (EuclideanSpace.equiv
      (Fin (Module.finrank ℝ (Fpos × Fneg))) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun b ↦ ?_)
    have hmet_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
        (fun z ↦ ⟪Q.spinFrame b z, σ z⟫_ℝ) Q.norm.frameSet := fun z hz ↦ by
      have hc := ((((spinSpaceMetric P).contMDiff z).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ∞)).clm_bundle_apply
        (((Q.isLocalFrame_spin.contMDiffOn b).contMDiffAt
          (Q.norm.isOpen_frameSet.mem_nhds hz)).of_le
            (by simp : (2 : WithTop ℕ∞) ≤ ∞))).clm_bundle_apply
        (hσ z)
      have hc2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
          (fun m ↦ (((spinSpaceMetric P).inner m) (Q.spinFrame b m)) (σ m)) z := by
        simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
          Bundle.Trivial.trivialization_apply] using hc
      exact hc2.contMDiffWithinAt
    exact contMDiffOn_iff_contDiffOn.mp
      (hmet_M.comp (Q.norm.contMDiffOn_chartFromV_frameCoord.of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ∞)) fun _ hw ↦ Q.norm.chartFromV_mem_frameSet hw)
  have hev_frame : ∀ (σ : Π z : M, SpinSpace P z),
      ∀ᶠ z in 𝓝 (Q.norm.chartFromV u),
        σ z = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
          (coord σ (Q.norm.chartToV z) a) • Q.spinFrame a z := fun σ ↦ by
    filter_upwards [Q.norm.isOpen_frameSet.mem_nhds (Q.norm.chartFromV_mem_frameSet hu)]
      with z hz
    have hsum := ((Q.spinBasisAt hz).sum_repr' (σ z)).symm
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Q.spinBasisAt_apply hz a]
    congr 1
    change ⟪Q.spinFrame a z, σ z⟫_ℝ =
      ⟪Q.spinFrame a (Q.norm.chartFromV (Q.norm.chartToV z)),
        σ (Q.norm.chartFromV (Q.norm.chartToV z))⟫_ℝ
    rw [Q.norm.chartFromV_chartToV hz]
  have hcd₁ := hcd_frame σ₁ h₁
  have hcd₂ := hcd_frame σ₂ h₂
  have hg₁ : ContDiffAt ℝ 2 (coord σ₁) u :=
    hcd₁.contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hu)
  have hg₂ : ContDiffAt ℝ 2 (coord σ₂) u :=
    hcd₂.contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hu)
  have hsum_coord : coord (fun z ↦ σ₁ z + σ₂ z) = coord σ₁ + coord σ₂ := by
    funext w; ext b; exact inner_add_right _ _ _
  have hg₁₂ : ContDiffAt ℝ 2 (coord (fun z ↦ σ₁ z + σ₂ z)) u := by
    rw [hsum_coord]; exact hg₁.add hg₂
  have hjet₁ := spinLaplacianFun_eq_clm_jet Q hu hg₁ (hev_frame σ₁)
  have hjet₂ := spinLaplacianFun_eq_clm_jet Q hu hg₂ (hev_frame σ₂)
  have hjet₁₂ := spinLaplacianFun_eq_clm_jet Q hu hg₁₂ (hev_frame (fun z ↦ σ₁ z + σ₂ z))
  have hd1 : ∀ w ∈ Q.norm.frameCoord, DifferentiableAt ℝ (coord σ₁) w := fun w hw ↦
    (hcd₁.differentiableOn (by norm_num) w hw).differentiableAt
      (Q.norm.isOpen_frameCoord.mem_nhds hw)
  have hd2 : ∀ w ∈ Q.norm.frameCoord, DifferentiableAt ℝ (coord σ₂) w := fun w hw ↦
    (hcd₂.differentiableOn (by norm_num) w hw).differentiableAt
      (Q.norm.isOpen_frameCoord.mem_nhds hw)
  have hev_fd : fderiv ℝ (coord (fun z ↦ σ₁ z + σ₂ z)) =ᶠ[𝓝 u]
      (fderiv ℝ (coord σ₁) + fderiv ℝ (coord σ₂)) := by
    filter_upwards [Q.norm.isOpen_frameCoord.mem_nhds hu] with w hw
    rw [hsum_coord, fderiv_add (hd1 w hw) (hd2 w hw)]; rfl
  have hfd1_u : fderiv ℝ (coord (fun z ↦ σ₁ z + σ₂ z)) u =
      fderiv ℝ (coord σ₁) u + fderiv ℝ (coord σ₂) u := by
    rw [hsum_coord, fderiv_add (hd1 u hu) (hd2 u hu)]
  have hfd2_u : fderiv ℝ (fderiv ℝ (coord (fun z ↦ σ₁ z + σ₂ z))) u =
      fderiv ℝ (fderiv ℝ (coord σ₁)) u + fderiv ℝ (fderiv ℝ (coord σ₂)) u := by
    rw [hev_fd.fderiv_eq]
    exact fderiv_add
      ((hg₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((hg₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hfr_eq : spinToFrame Q (Q.norm.chartFromV_mem_frameSet hu)
        (spinLaplacianFun P S (fun z ↦ σ₁ z + σ₂ z) (Q.norm.chartFromV u)) =
      spinToFrame Q (Q.norm.chartFromV_mem_frameSet hu)
        (spinLaplacianFun P S σ₁ (Q.norm.chartFromV u) +
          spinLaplacianFun P S σ₂ (Q.norm.chartFromV u)) := by
    rw [map_add, hjet₁₂, hjet₁, hjet₂, hfd1_u, hfd2_u, hsum_coord, Pi.add_apply,
      map_add, map_add, map_add]
    abel
  have hres := congrArg (frameToSpin Q (Q.norm.chartFromV_mem_frameSet hu)) hfr_eq
  rw [frameToSpin_spinToFrame, frameToSpin_spinToFrame] at hres
  rw [hux] at hres
  exact hres

/-- **Pointwise exact heat equation for `spinHeatKernelApprox C N`**:
for `2 * (k + 1) + 3 ≤ N` and `t₀ > 0`,
`(∂_t + D_x²) (spinHeatKernelApprox C N t x y v_y) = 0`. -/
theorem hasDerivAt_spinHeatKernelApprox {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) + 3 ≤ N) {t₀ : ℝ} (ht₀ : 0 < t₀) (x y : M)
    (v_y : SpinSpace P y) :
    HasDerivAt (fun t ↦ spinHeatKernelApprox C N t x y v_y)
      (-spinLaplacianFun P S (fun z ↦ spinHeatKernelApprox C N t₀ z y v_y) x) t₀ := by
  have hN0 : 2 * (k + 1) ≤ N := by omega
  have hm2 : 2 + 4 ≤ 2 * (N - 2 * (k + 1)) := by omega
  have hN4 : 4 ≤ 2 * (N - 2 * (k + 1)) := by omega
  have hT : 0 < t₀ + 1 := by linarith
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hQ := isRegularSpinKernelFamily_spinNeumannKernel C hN0 hm2 hT
  have hPQ := isRegularSpinKernelFamily_spinKernelConv_spinParametrix C N hT hQ
  obtain ⟨dt_p, hdt_p, hpde_p⟩ :=
    hasDerivAt_spinParametrix_add_spinLaplacianFun C N ht₀ x y v_y
  have hdt_c := hasDerivAt_spinKernelConv_spinParametrix_add_spinLaplacianFun C
    (m := 2) le_rfl hN0 hN4 hT hQ ht₀_Ioo x y v_y
  have hsum := hdt_p.add hdt_c
  have hsm_p : IsSmoothSpinor P 2 (fun z ↦ spinParametrix C N t₀ z y v_y) :=
    (isSmoothSpinor_spinParametrix C N ht₀ y v_y).of_le (by simp)
  have hsm_c : IsSmoothSpinor P 2
      (fun z ↦ spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t₀ z y v_y) := by
    exact_mod_cast hPQ.isSmoothSpinor_x C ⟨ht₀, by linarith⟩ y v_y
  have hlap_add : spinLaplacianFun P S (fun z ↦ spinHeatKernelApprox C N t₀ z y v_y) x =
      spinLaplacianFun P S (fun z ↦ spinParametrix C N t₀ z y v_y) x +
        spinLaplacianFun P S (fun z ↦
          spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t₀ z y v_y) x := by
    have hfun : (fun z ↦ spinHeatKernelApprox C N t₀ z y v_y) =
        fun z ↦ spinParametrix C N t₀ z y v_y +
          spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t₀ z y v_y :=
      funext fun z ↦ by rw [spinHeatKernelApprox_def, add_apply]
    rw [hfun, spinLaplacianFun_add_of_two C hsm_p hsm_c x]
  have hres := spinNeumannKernel_add_spinKernelConv C hN0 hm2 hT ⟨ht₀, by linarith⟩ x y
  have hres_v : spinNeumannKernel C N t₀ x y v_y +
      spinKernelConv (spinParametrixRemainder C N) (spinNeumannKernel C N) t₀ x y v_y =
      -spinParametrixRemainder C N t₀ x y v_y := by
    have h1 := congr_arg (fun T : SpinKernelFiber P x y ↦ T v_y) hres
    simpa [add_apply, neg_apply] using h1
  have hdt_eq : dt_p +
      (spinNeumannKernel C N t₀ x y v_y +
        spinKernelConv (spinParametrixRemainder C N) (spinNeumannKernel C N) t₀ x y v_y -
        spinLaplacianFun P S
          (fun z ↦ spinKernelConv (spinParametrix C N) (spinNeumannKernel C N) t₀ z y v_y) x) =
      -spinLaplacianFun P S (fun z ↦ spinHeatKernelApprox C N t₀ z y v_y) x := by
    have hdt_p_val : dt_p = spinParametrixRemainder C N t₀ x y v_y -
        spinLaplacianFun P S (fun z ↦ spinParametrix C N t₀ z y v_y) x :=
      eq_sub_of_add_eq hpde_p
    rw [hdt_p_val, hres_v, hlap_add]
    abel
  rw [← hdt_eq]
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [Pi.add_apply, spinHeatKernelApprox_def, add_apply])

/-! ### 4. Continuity, integrability, and approximate identity for `spinHeatOpApprox` -/

/-- For a `C^0` spinor section `σ`, `y ↦ spinHeatKernelApprox C N t x y (σ y)` is
continuous on `M`. -/
theorem continuous_spinHeatKernelApprox_apply {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1))) {t : ℝ} (ht : 0 < t)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) (x : M) :
    Continuous (fun y ↦ spinHeatKernelApprox C N t x y (σ y)) := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  have hT : 0 < t + 1 := by linarith
  have hjoint := fun (Py : SpinFramePatch hdim o P S) ↦
    continuousOn_spinKernelInFrame_spinHeatKernelApprox_joint C hN hN4 hT Qx Py
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y₀
  let Py := C.patch iy
  have hy₀ : y₀ ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  have hK_cont : ContinuousOn (fun y ↦ spinKernelInFrame Qx Py (spinHeatKernelApprox C N t)
      (Qx.norm.chartToV x) y) Py.norm.frameSet := by
    have hcomp : ContinuousOn
        (fun y ↦ spinKernelInFrame Qx Py (spinHeatKernelApprox C N t) (Qx.norm.chartToV x)
          (Py.norm.chartFromV (Py.norm.chartToV y))) Py.norm.frameSet := by
      refine (hjoint Py).comp
        (continuousOn_const.prodMk
          (continuousOn_const.prodMk Py.norm.contMDiffOn_chartToV.continuousOn)) ?_
      intro y hy
      exact ⟨⟨ht, by linarith⟩, Qx.norm.chartToV_mem_frameCoord hx,
        Py.norm.chartToV_mem_frameCoord hy⟩
    exact hcomp.congr fun y hy ↦ by dsimp only; rw [Py.norm.chartFromV_chartToV hy]
  have hσ_cont : ContinuousOn
      (fun y ↦ WithLp.toLp 2 (fun a ↦ ⟪Py.spinFrame a y, σ y⟫_ℝ)) Py.norm.frameSet :=
    continuousOn_spinToFrame_of_isSmoothSpinor Py hσ
  have heval_cont : ContinuousAt
      (fun y ↦ spinKernelInFrame Qx Py (spinHeatKernelApprox C N t) (Qx.norm.chartToV x) y
        (WithLp.toLp 2 (fun a ↦ ⟪Py.spinFrame a y, σ y⟫_ℝ))) y₀ :=
    (isBoundedBilinearMap_apply.continuous.comp_continuousOn (hK_cont.prodMk hσ_cont)).continuousAt
      (Py.norm.isOpen_frameSet.mem_nhds hy₀)
  let back := frameToSpin Qx hx
  refine (back.continuous.continuousAt.comp heval_cont).congr ?_
  filter_upwards [Py.norm.isOpen_frameSet.mem_nhds hy₀] with y hy
  simp only [Function.comp_apply]
  rw [← spinToFrame_eq_toLp Py hy (σ y),
    spinKernelInFrame_of_mem Qx Py _ (Qx.norm.chartToV_mem_frameCoord hx) hy]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinFrameKernelCoord Qx Py hx' hy (spinHeatKernelApprox C N t x' y) =
        spinFrameKernelCoord Qx Py hx hy (spinHeatKernelApprox C N t x y) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Qx.norm.chartFromV_chartToV hx),
    ← spinFrameKernelCoord_comp_apply Qx Py hx hy (spinHeatKernelApprox C N t x y) (σ y)]
  exact frameToSpin_spinToFrame Qx hx _

/-- Integrability of `y ↦ spinHeatKernelApprox C N t x y (σ y)` for `C^0` `σ`. -/
theorem integrable_spinHeatKernelApprox_apply {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1))) {t : ℝ} (ht : 0 < t)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) (x : M) :
    Integrable (fun y ↦ spinHeatKernelApprox C N t x y (σ y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  exact (continuous_spinHeatKernelApprox_apply C hN hN4 ht hσ x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Integrability of `y ↦ spinParametrix C N t x y (σ y)` for `C^0` `σ`. -/
private theorem integrable_spinParametrix_apply {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (N : ℕ)
    {t : ℝ} (ht : 0 < t) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) (x : M) :
    Integrable (fun y ↦ spinParametrix C N t x y (σ y)) (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hsum : (fun y ↦ spinParametrix C N t x y (σ y)) =
      fun y ↦ ∑ i : Fin C.numPatches, spinParametrixTerm C i N t x y (σ y) :=
    funext fun y ↦ by rw [spinParametrix_def, FunLike.coe_sum, Finset.sum_apply]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (continuous_spinParametrixTerm_apply C i N ht x hσ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem spinHeatOpApprox_add {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1))) {t : ℝ} (ht : 0 < t)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 0 σ₁) (h₂ : IsSmoothSpinor P 0 σ₂) :
    spinHeatOpApprox C N t (σ₁ + σ₂) =
      spinHeatOpApprox C N t σ₁ + spinHeatOpApprox C N t σ₂ := by
  funext x
  rw [Pi.add_apply, spinHeatOpApprox_def, spinHeatOpApprox_def, spinHeatOpApprox_def,
    ← integral_add (integrable_spinHeatKernelApprox_apply C hN hN4 ht h₁ x)
      (integrable_spinHeatKernelApprox_apply C hN hN4 ht h₂ x)]
  congr 1; funext y
  rw [Pi.add_apply, map_add]

theorem spinHeatOpApprox_sub {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1))) {t : ℝ} (ht : 0 < t)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 0 σ₁) (h₂ : IsSmoothSpinor P 0 σ₂) :
    spinHeatOpApprox C N t (σ₁ - σ₂) =
      spinHeatOpApprox C N t σ₁ - spinHeatOpApprox C N t σ₂ := by
  funext x
  rw [Pi.sub_apply, spinHeatOpApprox_def, spinHeatOpApprox_def, spinHeatOpApprox_def,
    ← integral_sub (integrable_spinHeatKernelApprox_apply C hN hN4 ht h₁ x)
      (integrable_spinHeatKernelApprox_apply C hN hN4 ht h₂ x)]
  congr 1; funext y
  rw [Pi.sub_apply, map_sub]

/-- **Uniform approximate identity for `spinHeatOpApprox C N`**:
for every `C^0` spinor section `σ`, `spinHeatOpApprox C N t σ x → σ x` uniformly in `x : M` in
the pointwise spinor norm `spinNorm P` as `t → 0⁺`. -/
theorem exists_approx_id_spinHeatOpApprox {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1)))
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      spinNorm P x (spinHeatOpApprox C N t σ x - σ x) < ε := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_spinParametrix C N hσ (half_pos hε)
  obtain ⟨B, hB_nn, hB⟩ :=
    exists_bound_hsNorm_spinHeatKernelApprox_sub_parametrix C hN hN4 one_pos
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_spinNorm P hσ).continuousOn
  let Mσ : ℝ := max M₀ 0
  have hMσ_nn : 0 ≤ Mσ := le_max_right _ _
  have hσ_le : ∀ y : M, spinNorm P y (σ y) ≤ Mσ := fun y ↦ by
    have h1 := hM₀ y (Set.mem_univ y)
    rw [Real.norm_of_nonneg (spinNorm_nonneg P y _)] at h1
    exact h1.trans (le_max_left _ _)
  let V : ℝ := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let c : ℝ := V * B * Mσ + 1
  have hc_pos : 0 < c := by positivity
  let δ₂ : ℝ := min 1 ((ε / 2) / c)
  have hδ₂_pos : 0 < δ₂ := lt_min one_pos (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht x ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_lt1 : t < δ₁ := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_lt2 : t < δ₂ := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have ht_le_one : t ≤ 1 := ht_lt2.le.trans (min_le_left _ _)
  have ht_lt_ratio : t < (ε / 2) / c := ht_lt2.trans_le (min_le_right _ _)
  have hint_h := integrable_spinHeatKernelApprox_apply C hN hN4 ht_pos hσ x
  have hint_p := integrable_spinParametrix_apply C N ht_pos hσ x
  have hsub_fun : (fun y ↦ (spinHeatKernelApprox C N t x y - spinParametrix C N t x y) (σ y)) =
      fun y ↦ spinHeatKernelApprox C N t x y (σ y) - spinParametrix C N t x y (σ y) :=
    funext fun y ↦ sub_apply _ _ _
  have hint_diff : Integrable
      (fun y ↦ (spinHeatKernelApprox C N t x y - spinParametrix C N t x y) (σ y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
    rw [hsub_fun]; exact hint_h.sub hint_p
  have hsplit : spinHeatOpApprox C N t σ x - σ x =
      (∫ y, spinParametrix C N t x y (σ y) ∂riemannianVolume 𝓘(ℝ, E) M - σ x) +
        ∫ y, (spinHeatKernelApprox C N t x y - spinParametrix C N t x y) (σ y)
          ∂riemannianVolume 𝓘(ℝ, E) M := by
    have hsub_eq : (∫ y, (spinHeatKernelApprox C N t x y - spinParametrix C N t x y) (σ y)
          ∂riemannianVolume 𝓘(ℝ, E) M) =
        spinHeatOpApprox C N t σ x -
          ∫ y, spinParametrix C N t x y (σ y) ∂riemannianVolume 𝓘(ℝ, E) M := by
      rw [spinHeatOpApprox_def, ← integral_sub hint_h hint_p, hsub_fun]
    rw [hsub_eq]; abel
  have h1 : spinNorm P x
      (∫ y, spinParametrix C N t x y (σ y) ∂riemannianVolume 𝓘(ℝ, E) M - σ x) < ε / 2 :=
    hδ₁ t ⟨ht_pos, ht_lt1⟩ x
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  let fS := spinToFrame Qx hx
  have hfS_norm : ∀ s : SpinSpace P x, ‖fS s‖ = spinNorm P x s := fun s ↦ by
    change ‖(Qx.spinBasisAt hx).repr s‖ = _
    rw [LinearIsometryEquiv.norm_map, ← spinNorm_eq_norm P x]
  have h2 : spinNorm P x
      (∫ y, (spinHeatKernelApprox C N t x y - spinParametrix C N t x y) (σ y)
        ∂riemannianVolume 𝓘(ℝ, E) M) < ε / 2 := by
    let _ : FiniteDimensional ℂ (SpinSpace P x) :=
      VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
    let _ : FiniteDimensional ℝ (SpinSpace P x) := Module.Finite.trans ℂ _
    let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ _
    rw [← hfS_norm, ← fS.integral_comp_comm hint_diff]
    have hpt : ∀ y : M,
        ‖fS ((spinHeatKernelApprox C N t x y - spinParametrix C N t x y) (σ y))‖ ≤
          (B * t ^ 3) * Mσ := fun y ↦ by
      rw [hfS_norm]
      exact (spinNorm_apply_le P _ _).trans (mul_le_mul (hB t ⟨ht_pos, ht_le_one⟩ x y)
        (hσ_le y) (spinNorm_nonneg P y _) (by positivity))
    have hpow : t ^ 3 ≤ t := by
      have hsq : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    calc ‖∫ y, fS ((spinHeatKernelApprox C N t x y - spinParametrix C N t x y) (σ y))
            ∂riemannianVolume 𝓘(ℝ, E) M‖
        ≤ ∫ y, ‖fS ((spinHeatKernelApprox C N t x y - spinParametrix C N t x y) (σ y))‖
            ∂riemannianVolume 𝓘(ℝ, E) M := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : M, (B * t ^ 3) * Mσ ∂riemannianVolume 𝓘(ℝ, E) M :=
          integral_mono (fS.integrable_comp hint_diff).norm (integrable_const _) hpt
      _ = V * ((B * t ^ 3) * Mσ) := by rw [integral_const, smul_eq_mul]
      _ = (V * B * Mσ) * t ^ 3 := by ring
      _ ≤ (V * B * Mσ) * t := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ c * t := mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith) ht_pos.le
      _ < c * ((ε / 2) / c) := mul_lt_mul_of_pos_left ht_lt_ratio hc_pos
      _ = ε / 2 := mul_div_cancel₀ _ hc_pos.ne'
  rw [hsplit]
  exact (spinNorm_add_le P x _ _).trans_lt (by linarith)

/-! ### 5. Parametric differentiation of weighted `L¹` kernel integrals -/

private theorem norm_iteratedFDeriv_zero_fun_spin {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (j : ℕ) (u : V) :
    ‖iteratedFDeriv ℝ j (fun _ : V ↦ (0 : W)) u‖ = 0 := by
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
  | succ j' => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j')]

/-- `AEStronglyMeasurable` of
`y ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y (g y)`
for any measurable `g` vanishing outside `tsupport (C.pou r)`. -/
theorem aestronglyMeasurable_spinKernelInFrame_spinHeatKernelApprox_apply
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1)))
    (Qx : SpinFramePatch hdim o P S) (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {g : M → SpinCoordSpace Fpos Fneg}
    (hg_meas : AEStronglyMeasurable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    AEStronglyMeasurable
      (fun y ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y (g y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let Pr := C.patch r
  let Supp := tsupport (C.pou r)
  have hS_meas : MeasurableSet Supp := (_root_.isClosed_tsupport _).measurableSet
  have hT : 0 < t + 1 := by linarith
  have hK_cont : ContinuousOn
      (fun y ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u y) Supp := by
    have hjoint := continuousOn_spinKernelInFrame_spinHeatKernelApprox_joint C hN hN4 hT Qx Pr
    have hcomp : ContinuousOn
        (fun y ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u
          (Pr.norm.chartFromV (Pr.norm.chartToV y))) Supp := by
      refine hjoint.comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk
          (Pr.norm.contMDiffOn_chartToV.continuousOn.mono
            ((C.normCover.tsupport_subset_baseSet r).trans
              Pr.norm.baseSet_subset_frameSet)))) ?_
      intro y hy
      exact ⟨⟨ht, by linarith⟩, hu, Pr.norm.chartToV_mem_frameCoord
        (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy))⟩
    exact hcomp.congr fun y hy ↦ by
      dsimp only
      rw [Pr.norm.chartFromV_chartToV
        (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy))]
  have hK_meas : AEStronglyMeasurable
      (Supp.indicator (fun y ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (aestronglyMeasurable_indicator_iff hS_meas).mpr (hK_cont.aestronglyMeasurable hS_meas)
  have hEq : (fun y ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u y (g y)) =
      fun y ↦ (Supp.indicator
        (fun y' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u y') y) (g y) :=
    funext fun y ↦ by
      by_cases hy : y ∈ Supp
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy, hg_supp y hy]
  rw [hEq]
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hK_meas.prodMk hg_meas)

/-- Pointwise bound on
`‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame ... u' y (g y)) u‖`. -/
theorem norm_iteratedFDeriv_spinKernelInFrame_spinHeatKernelApprox_apply_le
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1)))
    (Qx : SpinFramePatch hdim o P S) (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {j : ℕ} (hj : j ≤ m) {B : ℝ} (hB_nn : 0 ≤ B)
    (hK : ∀ y ∈ tsupport (C.pou r),
      ‖iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u' y) u‖ ≤ B)
    {g : M → SpinCoordSpace Fpos Fneg}
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) (y : M) :
    ‖iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u' y (g y)) u‖ ≤
      B * ‖g y‖ := by
  let Pr := C.patch r
  by_cases hy : y ∈ tsupport (C.pou r)
  · have hy_fr : y ∈ Pr.norm.frameSet :=
      Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy)
    let ev := ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) (g y)
    have hcd_at : ContDiffAt ℝ (j : WithTop ℕ∞)
        (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y) u :=
      ((contDiffOn_spinKernelInFrame_spinHeatKernelApprox_x C hN hm ht Qx Pr hy_fr).contDiffAt
        (Qx.norm.isOpen_frameCoord.mem_nhds hu)).of_le (by exact_mod_cast hj)
    have hcomp := ev.iteratedFDeriv_comp_left
      (f := fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y) hcd_at le_rfl
    change ‖iteratedFDeriv ℝ j
      (ev ∘ fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y) u‖ ≤ _
    rw [hcomp]
    have hev_le : ‖ev‖ ≤ ‖g y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦ ?_
      exact (ContinuousLinearMap.le_opNorm L (g y)).trans_eq (mul_comm _ _)
    calc ‖ev.compContinuousMultilinearMap _‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y) u‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ ‖g y‖ * B := mul_le_mul hev_le (hK y hy) (norm_nonneg _) (norm_nonneg _)
      _ = B * ‖g y‖ := mul_comm _ _
  · have hzero : (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y (g y)) =
        fun _ ↦ 0 := funext fun u' ↦ by simp [hg_supp y hy]
    rw [hzero, norm_iteratedFDeriv_zero_fun_spin]
    exact mul_nonneg hB_nn (norm_nonneg _)

/-- `C^m` smoothness and exact `iteratedFDeriv` commutation for
`u ↦ ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y (g y) ∂dV`
whenever `g : M → SpinCoordSpace Fpos Fneg` is integrable and vanishes outside
`tsupport (C.pou r)`. -/
theorem contDiffOn_integral_spinKernelInFrame_spinHeatKernelApprox
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1)))
    (Qx : SpinFramePatch hdim o P S) (r : Fin C.numPatches)
    {t : ℝ} (ht : 0 < t)
    {g : M → SpinCoordSpace Fpos Fneg}
    (hg_int : Integrable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y (g y)
        ∂riemannianVolume 𝓘(ℝ, E) M) Qx.norm.frameCoord ∧
    ∀ u ∈ Qx.norm.frameCoord, ∀ j ≤ m,
      iteratedFDeriv ℝ j
        (fun u' ↦ ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u' y (g y)
          ∂riemannianVolume 𝓘(ℝ, E) M) u =
      ∫ y, iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u' y (g y)) u
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  let Pr := C.patch r
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let F : EuclideanSpace ℝ (Fin (4 * (k + 1))) → M → SpinCoordSpace Fpos Fneg :=
    fun u y ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u y (g y)
  have hloc : ∀ u₀ ∈ Qx.norm.frameCoord, ∃ r₀ > 0,
      Metric.closedBall u₀ r₀ ⊆ Qx.norm.frameCoord ∧
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ ∫ y, F u y ∂μ) (Metric.ball u₀ r₀) ∧
      ∀ u ∈ Metric.ball u₀ r₀, ∀ j ≤ m,
        iteratedFDeriv ℝ j (fun u' ↦ ∫ y, F u' y ∂μ) u =
          ∫ y, iteratedFDeriv ℝ j (F · y) u ∂μ := fun u₀ hu₀ ↦ by
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord u₀ hu₀
    let r₀ : ℝ := ρ / 2
    have hr₀_pos : 0 < r₀ := by positivity
    have hcb_sub : Metric.closedBall u₀ r₀ ⊆ Qx.norm.frameCoord :=
      (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith)).trans hρ_sub
    let U := Metric.ball u₀ r₀
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hU_sub : U ⊆ Qx.norm.frameCoord := Metric.ball_subset_closedBall.trans hcb_sub
    obtain ⟨B, hB_nn, hB⟩ := exists_bound_iteratedFDeriv_spinHeatKernelApprox_on_Icc C hN hm
      ht le_rfl Qx Pr (isCompact_closedBall u₀ r₀) hcb_sub
      (isCompact_tsupport_chartToV_spin C r) (tsupport_chartToV_subset_frameCoord_spin C r)
    have hF_diff : ∀ y : M, ContDiffOn ℝ (m : WithTop ℕ∞) (F · y) U := fun y ↦ by
      by_cases hy : y ∈ tsupport (C.pou r)
      · have hy_fr : y ∈ Pr.norm.frameSet :=
          Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy)
        have hcd := (contDiffOn_spinKernelInFrame_spinHeatKernelApprox_x
          C hN hm ht Qx Pr hy_fr).mono hU_sub
        exact (ContinuousLinearMap.apply ℝ
          (SpinCoordSpace Fpos Fneg) (g y)).contDiff.comp_contDiffOn hcd
      · have hzero : (fun u ↦ F u y) = fun _ ↦ 0 := funext fun u ↦ by simp [F, hg_supp y hy]
        rw [hzero]
        exact contDiffOn_const
    have hF_meas_j := aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable hU_open
      (fun u hu ↦ aestronglyMeasurable_spinKernelInFrame_spinHeatKernelApprox_apply C hN
        (by omega) Qx r ht (hU_sub hu) hg_int.aestronglyMeasurable hg_supp)
      (ae_of_all _ hF_diff)
    have hbd : ∀ y : M, ∀ u ∈ U,
        ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) →
        ‖iteratedFDeriv ℝ i (F · y) u‖ ≤ B * ‖g y‖ := fun y u hu i hi ↦ by
      have him : i ≤ m := by exact_mod_cast hi
      refine norm_iteratedFDeriv_spinKernelInFrame_spinHeatKernelApprox_apply_le C hN hm Qx r ht
        (hU_sub hu) him hB_nn (fun z hz ↦ ?_) hg_supp y
      have hz_fr : z ∈ Pr.norm.frameSet :=
        Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz)
      have h1 := hB t ⟨le_rfl, le_rfl⟩ u (Metric.ball_subset_closedBall hu)
        (Pr.norm.chartToV z) (Set.mem_image_of_mem _ hz) i him
      rwa [Pr.norm.chartFromV_chartToV hz_fr] at h1
    have hres := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m : ℕ∞)) hU_open
      (ae_of_all _ hF_diff)
      (fun u hu i hi ↦ hF_meas_j i (by exact_mod_cast hi) u hu)
      (ae_of_all _ hbd)
      (fun _ _ ↦ hg_int.norm.const_mul B)
    exact ⟨r₀, hr₀_pos, hcb_sub, hres.1,
      fun u hu j hj ↦ hres.2 u hu j (by exact_mod_cast hj)⟩
  refine ⟨?_, ?_⟩
  · intro u₀ hu₀
    obtain ⟨r₀, hr₀_pos, _, hcd, _⟩ := hloc u₀ hu₀
    exact (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr₀_pos))).contDiffWithinAt
  · intro u₀ hu₀ j hj
    obtain ⟨r₀, hr₀_pos, _, _, heq⟩ := hloc u₀ hu₀
    exact heq u₀ (Metric.mem_ball_self hr₀_pos) j hj

/-- Integrability of
`y ↦ iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame ... u' y (g y)) u`. -/
theorem integrable_iteratedFDeriv_spinKernelInFrame_spinHeatKernelApprox_apply
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1)))
    (Qx : SpinFramePatch hdim o P S) (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {j : ℕ} (hj : j ≤ m)
    {g : M → SpinCoordSpace Fpos Fneg}
    (hg_int : Integrable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    Integrable
      (fun y ↦ iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u' y (g y)) u)
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let Pr := C.patch r
  obtain ⟨B, hB_nn, hB⟩ :=
    exists_bound_iteratedFDeriv_spinHeatKernelApprox_on_Icc C hN hm ht le_rfl
      Qx Pr isCompact_singleton (Set.singleton_subset_iff.mpr hu)
      (isCompact_tsupport_chartToV_spin C r) (tsupport_chartToV_subset_frameCoord_spin C r)
  have hcd_all : ∀ y : M, ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y (g y))
      Qx.norm.frameCoord := fun y ↦ by
    by_cases hy : y ∈ tsupport (C.pou r)
    · exact (ContinuousLinearMap.apply ℝ _ (g y)).contDiff.comp_contDiffOn
        (contDiffOn_spinKernelInFrame_spinHeatKernelApprox_x C hN hm ht Qx Pr
          (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy)))
    · have h0 : (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y (g y)) =
          fun _ ↦ 0 := funext fun _ ↦ by simp [hg_supp y hy]
      rw [h0]; exact contDiffOn_const
  have hmeas := aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
    Qx.norm.isOpen_frameCoord
    (fun u' hu' ↦ aestronglyMeasurable_spinKernelInFrame_spinHeatKernelApprox_apply
      C hN (by omega) Qx r ht hu' hg_int.aestronglyMeasurable hg_supp)
    (ae_of_all _ hcd_all) j hj u hu
  refine (hg_int.norm.const_mul B).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  refine norm_iteratedFDeriv_spinKernelInFrame_spinHeatKernelApprox_apply_le C hN hm Qx r ht hu hj
    hB_nn (fun z hz ↦ ?_) hg_supp y
  have hz_fr : z ∈ Pr.norm.frameSet :=
    Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz)
  have h1 := hB t ⟨le_rfl, le_rfl⟩ u rfl (Pr.norm.chartToV z) (Set.mem_image_of_mem _ hz) j hj
  rwa [Pr.norm.chartFromV_chartToV hz_fr] at h1

/-- Uniform `C^m` bound on `[t₁, t₂] × Kx` for weighted `L¹` spin kernel integrals. -/
theorem exists_bound_iteratedFDeriv_integral_spinKernelInFrame_spinHeatKernelApprox
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1)))
    (Qx : SpinFramePatch hdim o P S) (r : Fin C.numPatches)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ Kx, ∀ j ≤ m,
        ∀ (g : M → SpinCoordSpace Fpos Fneg),
          Integrable g (riemannianVolume 𝓘(ℝ, E) M) →
          (∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) →
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ ∫ y,
              spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u' y (g y)
              ∂riemannianVolume 𝓘(ℝ, E) M) u‖ ≤
            B * ∫ y, ‖g y‖ ∂riemannianVolume 𝓘(ℝ, E) M := by
  let Pr := C.patch r
  obtain ⟨B, hB_nn, hB⟩ :=
    exists_bound_iteratedFDeriv_spinHeatKernelApprox_on_Icc C hN hm ht₁ ht₁₂
      Qx Pr hKx hKx_sub (isCompact_tsupport_chartToV_spin C r)
      (tsupport_chartToV_subset_frameCoord_spin C r)
  refine ⟨B, hB_nn, fun t ht u hu j hj g hg_int hg_supp ↦ ?_⟩
  have ht_pos : 0 < t := ht₁.trans_le ht.1
  have hu_fr : u ∈ Qx.norm.frameCoord := hKx_sub hu
  have hcomm := (contDiffOn_integral_spinKernelInFrame_spinHeatKernelApprox C hN hm Qx r ht_pos
    hg_int hg_supp).2 u hu_fr j hj
  rw [hcomm]
  have hint := integrable_iteratedFDeriv_spinKernelInFrame_spinHeatKernelApprox_apply C hN hm Qx r
    ht_pos hu_fr hj hg_int hg_supp
  have hpt : ∀ y : M, ‖iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y (g y)) u‖ ≤
      B * ‖g y‖ :=
    fun y ↦ norm_iteratedFDeriv_spinKernelInFrame_spinHeatKernelApprox_apply_le
      C hN hm Qx r ht_pos
      hu_fr hj hB_nn (fun z hz ↦ by
        have hz_fr : z ∈ Pr.norm.frameSet :=
          Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz)
        have h1 := hB t ht u hu (Pr.norm.chartToV z) (Set.mem_image_of_mem _ hz) j hj
        rwa [Pr.norm.chartFromV_chartToV hz_fr] at h1) hg_supp y
  calc ‖∫ y, iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y (g y)) u
          ∂riemannianVolume 𝓘(ℝ, E) M‖
      ≤ ∫ y, ‖iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y (g y)) u‖
          ∂riemannianVolume 𝓘(ℝ, E) M := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * ‖g y‖ ∂riemannianVolume 𝓘(ℝ, E) M :=
        integral_mono hint.norm (hg_int.norm.const_mul B) hpt
    _ = B * ∫ y, ‖g y‖ ∂riemannianVolume 𝓘(ℝ, E) M := integral_const_mul B _

end SpinHeatKernelDefs

end IndexTheory

end
