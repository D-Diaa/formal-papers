module

public import PaperLib.Optimization.ConservativeJacobian.DefinableClarke
public import PaperLib.Optimization.ConservativeJacobian.DefinableSetValued

import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bolte–Pauwels Definable Clarke Path-Differentiability Theorem

Completes the scalar core of Bolte–Pauwels's definability and path-differentiability theorem
(Bolte and Pauwels 2021, Proposition 2 / Corollary 2): every locally Lipschitz scalar function
definable in an o-minimal structure `D : Real.OMinimalStructure` on `(ℝ, +, ·)` admits its Clarke
generalized Jacobian as a conservative Jacobian. Euclidean conservative-gradient and vector-valued
matrix extensions live in `DefinableClarkeMatrix.lean`.

## Main declarations

- `Optimization.isConservativeJacobian_clarke_of_definable`: every locally Lipschitz `D`-definable
  scalar function `f : (Fin n → ℝ) → ℝ` admits `VariationalAnalysis.clarkeJacobian f` as a
  conservative Jacobian.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Optimization

/-! ### 1. Smooth Coordinate Line Helpers and Tangent-Compatible `C¹` Partition -/

section TangentPartition

private lemma hasDerivAt_update_single {d : ℕ} (u : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Function.update u i r) (Pi.single i (1 : ℝ)) t := by
  classical
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases h : j = i
  · subst h; simpa using hasDerivAt_id' t
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]; exact hasDerivAt_const t (u j)

private lemma hasDerivAt_snoc_update_single {d : ℕ} (u : Fin d → ℝ) (i : Fin d) (s t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Fin.snoc (Function.update u i r) s)
      (Pi.single (M := fun _ : Fin (d + 1) ↦ ℝ) (Fin.castSucc i) (1 : ℝ)) t := by
  classical
  refine hasDerivAt_pi.mpr fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j
  · simp only [Fin.snoc_last, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
    exact hasDerivAt_const t s
  · by_cases hli : l = i
    · subst hli; simp only [Fin.snoc_castSucc, Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id' t
    · simp only [Fin.snoc_castSucc, Function.update_of_ne hli,
        Pi.single_eq_of_ne (Fin.castSucc_inj.ne.2 hli)]
      exact hasDerivAt_const t (u l)

private lemma partialDeriv_eq_fderiv_single {d : ℕ} {V : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ}
    (hVo : IsOpen V) (hφ : ContDiffOn ℝ 1 φ V) {u : Fin d → ℝ} (hu : u ∈ V) (i : Fin d) :
    fderiv ℝ φ u (Pi.single i (1 : ℝ)) = Real.OMinimalStructure.partialDeriv i φ u := by
  have hd := ((hφ.contDiffAt (hVo.mem_nhds hu)).differentiableAt one_ne_zero).hasFDerivAt
  have hfd : HasFDerivAt φ (fderiv ℝ φ u) (Function.update u i (u i)) := by
    rw [Function.update_eq_self]; exact hd
  exact (hfd.comp_hasDerivAt (u i) (hasDerivAt_update_single u i (u i))).deriv.symm

private lemma hasDerivAt_update_line {d : ℕ} {V : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ}
    (hVo : IsOpen V) (hφ : ContDiffOn ℝ 1 φ V) {u : Fin d → ℝ} {i : Fin d} {t : ℝ}
    (ht : Function.update u i t ∈ V) :
    HasDerivAt (fun r : ℝ ↦ φ (Function.update u i r))
      (Real.OMinimalStructure.partialDeriv i φ (Function.update u i t)) t := by
  have hd := ((hφ.contDiffAt (hVo.mem_nhds ht)).differentiableAt one_ne_zero).hasFDerivAt
  rw [← partialDeriv_eq_fderiv_single hVo hφ ht i]
  exact hd.comp_hasDerivAt t (hasDerivAt_update_single u i t)

private lemma differentiableAt_update_line {d : ℕ} {V : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ}
    (hVo : IsOpen V) (hφ : ContDiffOn ℝ 1 φ V) {u : Fin d → ℝ} (hu : u ∈ V) (i : Fin d) :
    DifferentiableAt ℝ (fun r : ℝ ↦ φ (Function.update u i r)) (u i) :=
  (hasDerivAt_update_line hVo hφ (by rwa [Function.update_eq_self])).differentiableAt

private lemma hasDerivAt_snoc_update_line {d : ℕ} {V : Set (Fin (d + 1) → ℝ)}
    {φ : (Fin (d + 1) → ℝ) → ℝ} (hVo : IsOpen V) (hφ : ContDiffOn ℝ 1 φ V)
    {u : Fin d → ℝ} {i : Fin d} {s t : ℝ} (ht : Fin.snoc (Function.update u i t) s ∈ V) :
    HasDerivAt (fun r : ℝ ↦ φ (Fin.snoc (Function.update u i r) s))
      (Real.OMinimalStructure.partialDeriv (Fin.castSucc i) φ
        (Fin.snoc (Function.update u i t) s)) t := by
  have hd := ((hφ.contDiffAt (hVo.mem_nhds ht)).differentiableAt one_ne_zero).hasFDerivAt
  have hpd := partialDeriv_eq_fderiv_single hVo hφ ht (Fin.castSucc i)
  rw [← hpd]
  exact hd.comp_hasDerivAt t (hasDerivAt_snoc_update_single u i s t)

private lemma continuous_partialDeriv_of_contDiffOn {d : ℕ} {V : Set (Fin d → ℝ)}
    {φ : (Fin d → ℝ) → ℝ} (hVo : IsOpen V) (hφ : ContDiffOn ℝ 1 φ V) (i : Fin d) :
    ContinuousOn (Real.OMinimalStructure.partialDeriv i φ) V := by
  have hfcont : ContinuousOn (fderiv ℝ φ) V :=
    (hφ.continuousOn_fderivWithin hVo.uniqueDiffOn le_rfl).congr fun u hu ↦
      (fderivWithin_of_isOpen hVo hu).symm
  exact (hfcont.clm_apply continuousOn_const).congr fun u hu ↦
    (partialDeriv_eq_fderiv_single hVo hφ hu i).symm

private lemma isDefinable_bad_graph_on_subset {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {W : Set (Fin n → ℝ)}
    (hW_def : D.IsDefinable W) (hf : D.IsDefinableFun Set.univ f)
    {τ : Real.OMinimalStructure.CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell 1 τ C) (hfC : D.IsCellFunOn 1 τ C f)
    {U : Set (Fin τ.dim → ℝ)} (hU_def : D.IsDefinable U) (hUV : U ⊆ τ.openProj '' C)
    (i : Fin τ.dim) :
    let Ψ := hC.exists_param.2.choose
    D.IsDefinable {z : Fin (τ.dim + n) → ℝ |
      Real.OMinimalStructure.splitLeft z ∈ U ∧
      Real.OMinimalStructure.splitRight z ∈
        bouligandGradAvoid f W (Ψ (Real.OMinimalStructure.splitLeft z)) ∧
      (∑ k : Fin n, Real.OMinimalStructure.splitRight z k *
        Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k)
          (Real.OMinimalStructure.splitLeft z)) ≠
        Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w))
          (Real.OMinimalStructure.splitLeft z)} := by
  intro Ψ
  let V := τ.openProj '' C
  have hVo : IsOpen V := hC.exists_param.1
  obtain ⟨hΨ_def, hΨ_cd, hΨ_in, _⟩ := hC.exists_param.2.choose_spec
  have hV_def : D.IsDefinable V := hΨ_def.1
  have hΨ_comp_cd : ∀ k : Fin n, ContDiffOn ℝ 1 (fun w ↦ Ψ w k) V := fun k ↦
    ((Real.OMinimalStructure.contDiff_coord k).of_le le_top).contDiffOn.comp
      hΨ_cd (mapsTo_univ _ _)
  have hfΨ_cd : ContDiffOn ℝ 1 (fun w ↦ f (Ψ w)) V := by
    rcases hfC with ⟨_, gf, hgf_cd, hgf_eq⟩
    exact hgf_cd.congr fun u hu ↦ by
      have h1 := hΨ_in u hu; change f (Ψ u) = gf u; rw [hgf_eq _ h1.1, h1.2]
  have hΨ_pd : ∀ k : Fin n,
      D.IsDefinableFun V (Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k)) :=
    fun k ↦ Real.OMinimalStructure.IsDefinableFun.partialDeriv hVo (hΨ_def.2 k) i |>.mono
      hV_def fun u hu ↦ ⟨hu, differentiableAt_update_line hVo (hΨ_comp_cd k) hu i⟩
  have hfΨ_pd : D.IsDefinableFun V (Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w))) :=
    Real.OMinimalStructure.IsDefinableFun.partialDeriv hVo (hf.comp_map hΨ_def (mapsTo_univ _ _))
      i |>.mono hV_def fun u hu ↦ ⟨hu, differentiableAt_update_line hVo hfΨ_cd hu i⟩
  let UU : Set (Fin (τ.dim + n) → ℝ) := {z | Real.OMinimalStructure.splitLeft z ∈ U}
  have hUU : D.IsDefinable UU := hU_def.preimage_splitLeft
  have hsplitL : D.IsDefinableMap UU (Real.OMinimalStructure.splitLeft :
      (Fin (τ.dim + n) → ℝ) → (Fin τ.dim → ℝ)) :=
    ⟨hUU, fun j ↦ Real.OMinimalStructure.IsDefinableFun.proj hUU (Fin.castAdd n j)⟩
  have hmem : D.IsDefinable {z : Fin (τ.dim + n) → ℝ |
      Real.OMinimalStructure.splitLeft z ∈ U ∧
      Real.OMinimalStructure.splitRight z ∈
        bouligandGradAvoid f W (Ψ (Real.OMinimalStructure.splitLeft z))} := by
    have hmap : D.IsDefinableMap UU (fun z : Fin (τ.dim + n) → ℝ ↦
        Fin.append (Ψ (Real.OMinimalStructure.splitLeft z))
          (Real.OMinimalStructure.splitRight z)) :=
      ⟨hUU, fun k ↦ Fin.addCases
        (fun a ↦ ((hΨ_def.2 a).comp_map hsplitL fun _ hz ↦ hUV hz).congr fun z _ ↦ by
          dsimp only [Ψ]; simp [Fin.append_left])
        (fun b ↦ (Real.OMinimalStructure.IsDefinableFun.proj hUU (Fin.natAdd τ.dim b)).congr
          fun z _ ↦ (Fin.append_right (Ψ (Real.OMinimalStructure.splitLeft z))
            (Real.OMinimalStructure.splitRight z) b).symm) k⟩
    exact (Real.OMinimalStructure.IsDefinable.preimage_map hmap
      (isDefinable_bouligandGradAvoid_on_open hW_def hf)).of_eq (by
      ext z; simp only [mem_ofPred_eq, UU, Real.OMinimalStructure.splitLeft_append,
        Real.OMinimalStructure.splitRight_append])
  have hlhs := isDefinableFun_sum_fin hUU fun k ↦
    (Real.OMinimalStructure.IsDefinableFun.proj hUU (Fin.natAdd τ.dim k)).mul
      ((hΨ_pd k).comp_map hsplitL fun _ hz ↦ hUV hz)
  have hrhs := hfΨ_pd.comp_map hsplitL fun _ hz ↦ hUV hz
  have hne : D.IsDefinable {z : Fin (τ.dim + n) → ℝ |
      Real.OMinimalStructure.splitLeft z ∈ U ∧
      (∑ k : Fin n, Real.OMinimalStructure.splitRight z k *
        Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k)
          (Real.OMinimalStructure.splitLeft z)) ≠
        Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w))
          (Real.OMinimalStructure.splitLeft z)} :=
    (hUU.sdiff (Real.OMinimalStructure.IsDefinable.eq_fun hlhs hrhs)).of_eq (by
      ext z; simp only [UU, Set.mem_sdiff, mem_ofPred_eq, Function.comp_apply]
      change (Real.OMinimalStructure.splitLeft z ∈ U ∧
        ¬(Real.OMinimalStructure.splitLeft z ∈ U ∧
          (∑ k : Fin n, Real.OMinimalStructure.splitRight z k *
            Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k)
              (Real.OMinimalStructure.splitLeft z)) =
            Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w))
              (Real.OMinimalStructure.splitLeft z))) ↔ _
      tauto)
  exact (hmem.inter hne).of_eq (by ext z; simp only [mem_inter_iff, mem_ofPred_eq]; tauto)

private lemma isDefinable_bad_on_cell {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {W : Set (Fin n → ℝ)}
    (hW_def : D.IsDefinable W) (hf : D.IsDefinableFun Set.univ f)
    {τ : Real.OMinimalStructure.CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell 1 τ C) (hfC : D.IsCellFunOn 1 τ C f) :
    let V := τ.openProj '' C
    let Ψ := hC.exists_param.2.choose
    D.IsDefinable {u : Fin τ.dim → ℝ | u ∈ V ∧ ∃ g ∈ bouligandGradAvoid f W (Ψ u),
      ∃ i : Fin τ.dim, (∑ k : Fin n, g k *
        Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) u) ≠
        Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) u} := by
  intro V Ψ
  have hV_def : D.IsDefinable V := hC.exists_param.2.choose_spec.1.1
  refine ((Real.OMinimalStructure.IsDefinable.iUnion_fin fun i ↦
    isDefinable_bad_graph_on_subset hW_def hf hC hfC hV_def subset_rfl i).exists_append).of_eq
    (Set.ext fun u ↦ ?_)
  simp only [mem_ofPred_eq, mem_iUnion, Real.OMinimalStructure.splitLeft_append,
    Real.OMinimalStructure.splitRight_append]
  tauto

private lemma slope_gt_bound_contradiction {M s₀ t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (_hs₀ : 0 ≤ s₀) (hs₀_t : 2 * s₀ ≤ (t₂ - t₁) / 2)
    {g_ys g_ψ : ℝ → ℝ} (hgt : M * (t₂ - t₁) < g_ys t₂ - g_ys t₁)
    (hψ_bd : |g_ψ t₂ - g_ψ t₁| ≤ (M - 1) * (t₂ - t₁))
    (hy₁ : |g_ys t₁ - g_ψ t₁| < s₀) (hy₂ : |g_ys t₂ - g_ψ t₂| < s₀) : False := by
  have htri : |g_ys t₂ - g_ys t₁| ≤
      |g_ys t₂ - g_ψ t₂| + |g_ψ t₂ - g_ψ t₁| + |g_ψ t₁ - g_ys t₁| := by
    have h1 := abs_add_le (g_ys t₂ - g_ψ t₂) (g_ψ t₂ - g_ψ t₁)
    have h2 := abs_add_le ((g_ys t₂ - g_ψ t₂) + (g_ψ t₂ - g_ψ t₁)) (g_ψ t₁ - g_ys t₁)
    have heq : (g_ys t₂ - g_ψ t₂) + (g_ψ t₂ - g_ψ t₁) + (g_ψ t₁ - g_ys t₁) =
        g_ys t₂ - g_ys t₁ := by ring
    rw [heq] at h2; linarith
  have hy1' : |g_ψ t₁ - g_ys t₁| < s₀ := by rw [abs_sub_comm]; exact hy₁
  have hdiff_le : g_ys t₂ - g_ys t₁ ≤ |g_ψ t₂ - g_ψ t₁| + 2 * s₀ :=
    (le_abs_self _).trans (htri.trans (by linarith))
  linarith

private lemma interior_bad_eq_empty_on_cell {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf_lip : LocallyLipschitz f) {W : Set (Fin n → ℝ)}
    (hWo : IsOpen W) (hW_def : D.IsDefinable W) (hf : D.IsDefinableFun Set.univ f)
    (hfW : ContDiffOn ℝ 1 f W) {τ : Real.OMinimalStructure.CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell 1 τ C) (hfC : D.IsCellFunOn 1 τ C f) :
    let V := τ.openProj '' C
    let Ψ := hC.exists_param.2.choose
    interior {u : Fin τ.dim → ℝ | u ∈ V ∧ ∃ g ∈ bouligandGradAvoid f W (Ψ u),
      ∃ i : Fin τ.dim, (∑ k : Fin n, g k *
        Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) u) ≠
        Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) u} = ∅ := by
  intro V Ψ
  have hVo : IsOpen V := hC.exists_param.1
  obtain ⟨hΨ_def, hΨ_cd, hΨ_in, _⟩ := hC.exists_param.2.choose_spec
  have hBad_def := isDefinable_bad_on_cell hW_def hf hC hfC
  rw [Set.eq_empty_iff_forall_notMem]
  intro u₀ hu₀
  have hfΨ_cd : ContDiffOn ℝ 1 (fun w ↦ f (Ψ w)) V := by
    rcases hfC with ⟨_, gf, hgf_cd, hgf_eq⟩
    exact hgf_cd.congr fun u hu ↦ by
      have h1 := hΨ_in u hu; change f (Ψ u) = gf u; rw [hgf_eq _ h1.1, h1.2]
  have hΨ_comp_cd : ∀ k : Fin n, ContDiffOn ℝ 1 (fun w ↦ Ψ w k) V := fun k ↦
    ((Real.OMinimalStructure.contDiff_coord k).of_le le_top).contDiffOn.comp
      hΨ_cd (mapsTo_univ _ _)
  let Bad := {u : Fin τ.dim → ℝ | u ∈ V ∧ ∃ g ∈ bouligandGradAvoid f W (Ψ u),
    ∃ i : Fin τ.dim, (∑ k : Fin n, g k *
      Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) u) ≠
      Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) u}
  let Bad_i : Fin τ.dim → Set (Fin τ.dim → ℝ) := fun i ↦
    {u ∈ interior Bad | ∃ g ∈ bouligandGradAvoid f W (Ψ u), (∑ k : Fin n, g k *
      Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) u) ≠
      Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) u}
  have hBad_i_def : ∀ i : Fin τ.dim, D.IsDefinable (Bad_i i) := fun i ↦
    (isDefinable_bad_graph_on_subset hW_def hf hC hfC hBad_def.interior
      (interior_subset.trans fun _ h ↦ h.1) i).exists_append.of_eq (Set.ext fun u ↦ by
      simp only [Bad_i, Bad, mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
        Real.OMinimalStructure.splitRight_append]; tauto)
  have hcov_i : interior Bad ⊆ ⋃ i : Fin τ.dim, Bad_i i := fun u hu ↦ by
    obtain ⟨_, g, hg, i, hi⟩ := interior_subset hu
    exact mem_iUnion.2 ⟨i, hu, g, hg, hi⟩
  obtain ⟨𝒟₀, h𝒟₀, hcompat₀⟩ := Real.OMinimalStructure.exists_cellPartition_zero
    (insert (interior Bad) (Finset.univ.image Bad_i)) fun A hA ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact hBad_def.interior
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA'; exact hBad_i_def i
  obtain ⟨U₀, hU₀𝒟, _, hU₀cell, hU₀dim, hU₀_sub⟩ := h𝒟₀.exists_open_cell_subset_of_isOpen
    isOpen_interior ⟨u₀, hu₀⟩ fun C hC ↦ hcompat₀ C hC _ (Finset.mem_insert_self _ _)
  obtain ⟨u₁, hu₁⟩ := hU₀cell.nonempty
  obtain ⟨i, hiU₁⟩ := mem_iUnion.1 (hcov_i (hU₀_sub hu₁))
  have hU₀_Badi : U₀ ⊆ Bad_i i := by
    rcases hcompat₀ U₀ hU₀𝒟 (Bad_i i) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem Bad_i (Finset.mem_univ i))) with h | hd
    · exact h
    · exact False.elim (disjoint_left.1 hd hu₁ hiU₁)
  let Sg : Set (Fin (τ.dim + n) → ℝ) :=
    {z | Real.OMinimalStructure.splitLeft z ∈ U₀ ∧
      Real.OMinimalStructure.splitRight z ∈
        bouligandGradAvoid f W (Ψ (Real.OMinimalStructure.splitLeft z)) ∧
      (∑ k : Fin n, Real.OMinimalStructure.splitRight z k *
        Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k)
          (Real.OMinimalStructure.splitLeft z)) ≠
        Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w))
          (Real.OMinimalStructure.splitLeft z)}
  have hSg_def : D.IsDefinable Sg :=
    isDefinable_bad_graph_on_subset hW_def hf hC hfC hU₀cell.isDefinable
      (hU₀_sub.trans (interior_subset.trans fun _ h ↦ h.1)) i
  obtain ⟨gs, hgs_def, hgs_sel⟩ := Real.OMinimalStructure.exists_definableMap_skolem hSg_def
  -- Shrink `U₀` to `U₁ ⊆ U₀` where every `gs · k` is `C¹`.
  have hshrink : ∀ (m : ℕ), m ≤ n →
      ∃ U₁ : Set (Fin τ.dim → ℝ), IsOpen U₁ ∧ U₁.Nonempty ∧ D.IsDefinable U₁ ∧ U₁ ⊆ U₀ ∧
        ∀ k : Fin n, k.1 < m → ContDiffOn ℝ 1 (fun u ↦ gs u k) U₁ := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨U₀, hU₀cell.isOpen_of_dim_eq hU₀dim, hU₀cell.nonempty, hU₀cell.isDefinable,
        subset_rfl, fun k hk ↦ by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨U₁, hU₁o, hU₁ne, hU₁def, hU₁sub, hcont⟩ := ih (Nat.le_of_succ_le hm)
      let k₀ : Fin n := ⟨m, hm⟩
      obtain ⟨U₂, hU₂o, hU₂ne, hU₂def, hU₂sub, hk₀⟩ :=
        Real.OMinimalStructure.exists_contDiffOn_one_open_subset hU₁o hU₁ne
          ((hgs_def.2 k₀).restrict hU₁def (subset_univ U₁))
      refine ⟨U₂, hU₂o, hU₂ne, hU₂def, hU₂sub.trans hU₁sub, fun k hk ↦ ?_⟩
      by_cases hkm : k.1 < m
      · exact (hcont k hkm).mono hU₂sub
      · have hk_eq : k = k₀ := Fin.ext (by dsimp only [k₀]; omega); subst hk_eq; exact hk₀
  obtain ⟨U₁, hU₁o, hU₁ne, hU₁def, hU₁sub, hgs_cd⟩ := hshrink n le_rfl
  let Sy : Set (Fin ((τ.dim + 1) + n) → ℝ) :=
    {z | Fin.init (Real.OMinimalStructure.splitLeft z) ∈ U₁ ∧
      0 < Real.OMinimalStructure.splitLeft z (Fin.last τ.dim) ∧
      Real.OMinimalStructure.splitRight z ∈ W ∧
      (∀ a : Fin n, |Real.OMinimalStructure.splitRight z a -
        Ψ (Fin.init (Real.OMinimalStructure.splitLeft z)) a| <
        Real.OMinimalStructure.splitLeft z (Fin.last τ.dim)) ∧
      DifferentiableAt ℝ f (Real.OMinimalStructure.splitRight z) ∧
      (∀ a : Fin n, |clmToPi (fderiv ℝ f (Real.OMinimalStructure.splitRight z)) a -
        gs (Fin.init (Real.OMinimalStructure.splitLeft z)) a| <
        Real.OMinimalStructure.splitLeft z (Fin.last τ.dim))}
  have hSy_def : D.IsDefinable Sy := by
    let UW : Set (Fin ((τ.dim + 1) + n) → ℝ) :=
      {z | Fin.init (Real.OMinimalStructure.splitLeft z) ∈ U₁ ∧
        Real.OMinimalStructure.splitRight z ∈ W}
    have hU₁V : U₁ ⊆ V := (hU₁sub.trans hU₀_sub).trans (interior_subset.trans fun _ h ↦ h.1)
    have hUW : D.IsDefinable UW :=
      ((hU₁def.preimage_coord Fin.castSucc).preimage_splitLeft).inter hW_def.preimage_splitRight
    have hInit : D.IsDefinableMap UW
        (fun z : Fin ((τ.dim + 1) + n) → ℝ ↦ Fin.init (Real.OMinimalStructure.splitLeft z)) :=
      ⟨hUW, fun j ↦ Real.OMinimalStructure.IsDefinableFun.proj hUW (Fin.castAdd n j.castSucc)⟩
    have hΨ_dist : D.IsDefinable {z : Fin ((τ.dim + 1) + n) → ℝ | z ∈ UW ∧
        ∀ a : Fin n, |Real.OMinimalStructure.splitRight z a -
          Ψ (Fin.init (Real.OMinimalStructure.splitLeft z)) a| <
          Real.OMinimalStructure.splitLeft z (Fin.last τ.dim)} :=
      (hUW.inter (Real.OMinimalStructure.IsDefinable.iInter_fin fun a ↦
        (Real.OMinimalStructure.IsDefinable.lt_fun
          ((Real.OMinimalStructure.IsDefinableFun.proj hUW (Fin.natAdd (τ.dim + 1) a)).sub
            ((hΨ_def.2 a).comp_map hInit fun _ hz ↦ hU₁V hz.1)).abs
          (Real.OMinimalStructure.IsDefinableFun.proj hUW
            (Fin.castAdd n (Fin.last τ.dim)))).of_eq (by
          ext z; rfl))).of_eq
        (by
          ext z
          simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Function.comp_apply]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun a ↦ (h2 a).2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun a ↦ ⟨h1, h2 a⟩⟩⟩)
    have hfd_w : D.IsDefinable {z : Fin ((τ.dim + 1) + n) → ℝ | z ∈ UW ∧
        DifferentiableAt ℝ f (Real.OMinimalStructure.splitRight z) ∧
        ∀ a : Fin n, |clmToPi (fderiv ℝ f (Real.OMinimalStructure.splitRight z)) a -
          gs (Fin.init (Real.OMinimalStructure.splitLeft z)) a| <
          Real.OMinimalStructure.splitLeft z (Fin.last τ.dim)} := by
      let E : ℕ := ((τ.dim + 1) + n) + n
      let hUE : D.IsDefinable (Set.univ : Set (Fin E → ℝ)) :=
        Real.OMinimalStructure.IsDefinable.univ D E
      let σyg : Fin (n + n) → Fin E :=
        Fin.addCases (fun a ↦ Fin.castAdd n (Fin.natAdd (τ.dim + 1) a)) (fun a ↦ Fin.natAdd _ a)
      have hfdE : D.IsDefinable {q : Fin E → ℝ |
          HasFDerivAt f (piToCLM (Real.OMinimalStructure.splitRight q))
            (Real.OMinimalStructure.splitRight (Real.OMinimalStructure.splitLeft q))} := by
        refine ((isDefinable_hasFDerivAt_graph hf).preimage_coord σyg).of_eq (Set.ext fun q ↦ ?_)
        have hL : Real.OMinimalStructure.splitLeft (q ∘ σyg) =
            Real.OMinimalStructure.splitRight (Real.OMinimalStructure.splitLeft q) := by
          ext a
          change q (Fin.addCases _ _ (Fin.castAdd n a)) =
            q (Fin.castAdd n (Fin.natAdd (τ.dim + 1) a))
          rw [Fin.addCases_left]
        have hR : Real.OMinimalStructure.splitRight (q ∘ σyg) =
            Real.OMinimalStructure.splitRight q := by
          ext a
          change q (Fin.addCases _ _ (Fin.natAdd n a)) = q (Fin.natAdd _ a)
          rw [Fin.addCases_right]
        change HasFDerivAt f (piToCLM (Real.OMinimalStructure.splitRight (q ∘ σyg)))
            (Real.OMinimalStructure.splitLeft (q ∘ σyg)) ↔ _
        rw [hL, hR]; rfl
      have hInitE : D.IsDefinableMap Set.univ
          (fun q : Fin E → ℝ ↦ Fin.init (Real.OMinimalStructure.splitLeft
            (Real.OMinimalStructure.splitLeft q))) :=
        ⟨hUE, fun j ↦ Real.OMinimalStructure.IsDefinableFun.proj hUE
          (Fin.castAdd n (Fin.castAdd n j.castSucc))⟩
      have hgs_dist : D.IsDefinable {q : Fin E → ℝ |
          ∀ a : Fin n, |Real.OMinimalStructure.splitRight q a -
            gs (Fin.init (Real.OMinimalStructure.splitLeft
              (Real.OMinimalStructure.splitLeft q))) a| <
            Real.OMinimalStructure.splitLeft
              (Real.OMinimalStructure.splitLeft q) (Fin.last τ.dim)} :=
        (Real.OMinimalStructure.IsDefinable.iInter_fin fun a ↦
          (Real.OMinimalStructure.IsDefinable.lt_fun
            ((Real.OMinimalStructure.IsDefinableFun.proj hUE (Fin.natAdd ((τ.dim + 1) + n) a)).sub
              ((hgs_def.2 a).comp_map hInitE (mapsTo_univ _ _))).abs
            (Real.OMinimalStructure.IsDefinableFun.proj hUE
              (Fin.castAdd n (Fin.castAdd n (Fin.last τ.dim))))).of_eq (by
            ext q; rfl)).of_eq
          (by ext q; simp only [mem_iInter, mem_ofPred_eq, Function.comp_apply, mem_univ,
              true_and]; rfl)
      refine (hUW.inter ((hfdE.inter hgs_dist).exists_append)).of_eq (Set.ext fun z ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff]
      refine and_congr_right fun _ ↦ ⟨fun ⟨w, hfd, hdist⟩ ↦ ?_, fun ⟨hd, hdist⟩ ↦ ?_⟩
      · have hfd' : HasFDerivAt f (piToCLM w) (Real.OMinimalStructure.splitRight z) := by
          rw [mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
            Real.OMinimalStructure.splitRight_append] at hfd
          exact hfd
        have hdist' : ∀ a : Fin n, |w a - gs (Fin.init (Real.OMinimalStructure.splitLeft z)) a| <
            Real.OMinimalStructure.splitLeft z (Fin.last τ.dim) := by
          rw [mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
            Real.OMinimalStructure.splitRight_append] at hdist
          exact hdist
        exact ⟨hfd'.differentiableAt, fun a ↦ by
          simpa [hfd'.fderiv, clmToPi_piToCLM] using hdist' a⟩
      · refine ⟨clmToPi (fderiv ℝ f (Real.OMinimalStructure.splitRight z)), ?_, ?_⟩
        · change HasFDerivAt f
            (piToCLM (Real.OMinimalStructure.splitRight (Fin.append z _)))
            (Real.OMinimalStructure.splitRight (Real.OMinimalStructure.splitLeft (Fin.append z _)))
          rw [Real.OMinimalStructure.splitLeft_append, Real.OMinimalStructure.splitRight_append,
            piToCLM_clmToPi]
          exact hd.hasFDerivAt
        · change ∀ a : Fin n, |Real.OMinimalStructure.splitRight (Fin.append z _) a -
            gs (Fin.init (Real.OMinimalStructure.splitLeft
              (Real.OMinimalStructure.splitLeft (Fin.append z _)))) a| <
            Real.OMinimalStructure.splitLeft
              (Real.OMinimalStructure.splitLeft (Fin.append z _)) (Fin.last τ.dim)
          simpa only [Real.OMinimalStructure.splitLeft_append,
            Real.OMinimalStructure.splitRight_append] using hdist
    have hs_pos :=
      Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.castAdd n (Fin.last τ.dim))
    refine (hUW.inter (hs_pos.inter (hΨ_dist.inter hfd_w))).of_eq (Set.ext fun z ↦ ?_)
    simp only [Sy, mem_inter_iff, mem_ofPred_eq, UW]; tauto
  obtain ⟨ys, hys_def, hys_sel⟩ := Real.OMinimalStructure.exists_definableMap_skolem hSy_def
  have hys_prop : ∀ u ∈ U₁, ∀ s : ℝ, 0 < s →
      ys (Fin.snoc u s) ∈ W ∧
      (∀ a : Fin n, |ys (Fin.snoc u s) a - Ψ u a| < s) ∧
      DifferentiableAt ℝ f (ys (Fin.snoc u s)) ∧
      (∀ a : Fin n, |clmToPi (fderiv ℝ f (ys (Fin.snoc u s))) a - gs u a| < s) := by
    intro u hu s hs
    have hgs_in := hgs_sel u (by
      obtain ⟨_, g, hg, hneq⟩ := hU₀_Badi (hU₁sub hu)
      exact ⟨g, by simpa [Sg] using ⟨hU₁sub hu, hg, hneq⟩⟩)
    simp only [Sg, mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
      Real.OMinimalStructure.splitRight_append] at hgs_in
    obtain ⟨u_seq, hu_lim, hud, huf⟩ := hgs_in.2.1
    have hx_ball : ∀ᶠ k in atTop, ∀ a : Fin n, |u_seq k a - Ψ u a| < s := by
      filter_upwards [hu_lim (Metric.ball_mem_nhds (Ψ u) hs)] with k hk a
      have := norm_le_pi_norm (u_seq k - Ψ u) a
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      exact this.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hk)
    have hv_ball : ∀ᶠ k in atTop, ∀ a : Fin n,
        |clmToPi (fderiv ℝ f (u_seq k)) a - gs u a| < s := by
      filter_upwards [huf (Metric.ball_mem_nhds (gs u) hs)] with k hk a
      have := norm_le_pi_norm (clmToPi (fderiv ℝ f (u_seq k)) - gs u) a
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      exact this.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hk)
    obtain ⟨k, hk1, hk2⟩ := (hx_ball.and hv_ball).exists
    have hsel := hys_sel (Fin.snoc u s) ⟨u_seq k, by
      simpa [Sy, Real.OMinimalStructure.splitLeft_append, Real.OMinimalStructure.splitRight_append]
        using ⟨hu, hs, (hud k).1, hk1, (hud k).2, hk2⟩⟩
    simp only [Sy, mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
      Real.OMinimalStructure.splitRight_append, Fin.init_snoc, Fin.snoc_last] at hsel
    exact hsel.2.2
  have hgs_neq : ∀ u ∈ U₁, (∑ k : Fin n, gs u k *
      Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) u) ≠
      Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) u := fun u hu ↦ by
    have hgs_in := hgs_sel u (by
      obtain ⟨_, g, hg, hneq⟩ := hU₀_Badi (hU₁sub hu)
      exact ⟨g, by simpa [Sg] using ⟨hU₁sub hu, hg, hneq⟩⟩)
    simp only [Sg, mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
      Real.OMinimalStructure.splitRight_append] at hgs_in
    exact hgs_in.2.2
  let U₁_strip : Set (Fin (τ.dim + 1) → ℝ) :=
    {z | Fin.init z ∈ U₁ ∧ 0 < z (Fin.last τ.dim) ∧ z (Fin.last τ.dim) < 1}
  have hU₁_strip_o : IsOpen U₁_strip :=
    (hU₁o.preimage (continuous_pi fun j ↦ continuous_apply j.castSucc)).inter
      ((isOpen_lt continuous_const (continuous_apply (Fin.last τ.dim))).inter
        (isOpen_lt (continuous_apply (Fin.last τ.dim)) continuous_const))
  have hU₁_strip_def : D.IsDefinable U₁_strip :=
    (hU₁def.preimage_init).inter
      ((Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last τ.dim)).inter
        (Real.OMinimalStructure.IsDefinable.coord_lt_const D (Fin.last τ.dim) 1))
  have hys_cd_dense : ∀ m : ℕ, m ≤ n →
      ∃ G : Set (Fin (τ.dim + 1) → ℝ), IsOpen G ∧ D.IsDefinable G ∧ G ⊆ U₁_strip ∧
        interior (U₁_strip \ G) = ∅ ∧ ∀ k : Fin n, k.1 < m → ContDiffOn ℝ 1 (fun z ↦ ys z k) G := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨U₁_strip, hU₁_strip_o, hU₁_strip_def, subset_rfl,
        by simp, fun k hk ↦ by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨G₁, hG₁o, hG₁def, hG₁sub, hG₁int, hG₁cd⟩ := ih (Nat.le_of_succ_le hm)
      let k₀ : Fin n := ⟨m, hm⟩
      obtain ⟨G₂, hG₂o, hG₂def, hG₂sub, hk₀_cd, hG₂int⟩ :=
        Real.OMinimalStructure.exists_open_dense_contDiffOn hG₁o
          ((hys_def.2 k₀).restrict hG₁def (subset_univ G₁)) (k := 1) (by norm_num)
      have hG_int : interior (U₁_strip \ G₂) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        let O := interior (U₁_strip \ G₂)
        have hOG₁ : (O ∩ G₁).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hsub : O ⊆ U₁_strip \ G₁ := fun w hw ↦
            ⟨(interior_subset hw).1, fun hw1 ↦ Set.notMem_empty w (hemp ▸ ⟨hw, hw1⟩)⟩
          have hz' := interior_maximal hsub isOpen_interior hz
          rw [hG₁int] at hz'; exact hz'
        obtain ⟨w, hwO, hwG₁⟩ := hOG₁
        have hsubG : O ∩ G₁ ⊆ G₁ \ G₂ := fun q hq ↦ ⟨hq.2, (interior_subset hq.1).2⟩
        have hw' := interior_maximal hsubG (isOpen_interior.inter hG₁o) ⟨hwO, hwG₁⟩
        rw [hG₂int] at hw'; exact hw'
      refine ⟨G₂, hG₂o, hG₂def, hG₂sub.trans hG₁sub, hG_int, fun k hk ↦ ?_⟩
      by_cases hkm : k.1 < m
      · exact (hG₁cd k hkm).mono hG₂sub
      · have hk_eq : k = k₀ := Fin.ext (by dsimp only [k₀]; omega); subst hk_eq; simpa using hk₀_cd
  obtain ⟨G_cd, hG_cd_o, hG_cd_def, hG_cd_sub, hG_cd_int, hys_cd⟩ := hys_cd_dense n le_rfl
  obtain ⟨a₁, b₁, δ₁, hab₁, hδ₁_pos, hδ₁_le, hbox₁_U₁, hbox₁_sub⟩ :=
    exists_box_Ioo_subset_of_dense_open hU₁o hU₁ne hU₁def zero_lt_one hG_cd_def hG_cd_int
  let Box₁ : Set (Fin τ.dim → ℝ) := Set.pi Set.univ fun j ↦ Ioo (a₁ j) (b₁ j)
  have hBox₁_V : Box₁ ⊆ V :=
    hbox₁_U₁.trans ((hU₁sub.trans hU₀_sub).trans (interior_subset.trans fun _ h ↦ h.1))
  let u_mid : Fin τ.dim → ℝ := fun j ↦ (a₁ j + b₁ j) / 2
  let a₂ : Fin τ.dim → ℝ := fun j ↦ u_mid j - (b₁ j - a₁ j) / 4
  let b₂ : Fin τ.dim → ℝ := fun j ↦ u_mid j + (b₁ j - a₁ j) / 4
  have hab₂ : ∀ j, a₂ j < b₂ j := fun j ↦ by dsimp only [a₂, b₂, u_mid]; linarith [hab₁ j]
  let Box₂ : Set (Fin τ.dim → ℝ) := Set.pi Set.univ fun j ↦ Ioo (a₂ j) (b₂ j)
  let K₂ : Set (Fin τ.dim → ℝ) := Set.pi Set.univ fun j ↦ Icc (a₂ j) (b₂ j)
  have hK₂_sub : K₂ ⊆ Box₁ := fun u hu j _ ↦ by
    have hj := hu j (mem_univ j)
    dsimp only [a₂, b₂, u_mid] at hj
    exact ⟨by linarith [hj.1, hab₁ j], by linarith [hj.2, hab₁ j]⟩
  have hK₂_cpt : IsCompact K₂ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK₂_ne : K₂.Nonempty := ⟨u_mid, fun j _ ↦ by
    dsimp only [a₂, b₂, u_mid]; exact ⟨by linarith [hab₁ j], by linarith [hab₁ j]⟩⟩
  have hBox₂_o : IsOpen Box₂ := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hBox₂_def : D.IsDefinable Box₂ :=
    (Real.OMinimalStructure.IsSmoothCell.isSmoothCell_box D 0 hab₂).isDefinable
  have hex_M : ∃ M : ℝ, 0 < M ∧ ∀ k : Fin n, ∀ u ∈ K₂,
      |Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) u| + 1 ≤ M := by
    have hcont : ∀ k : Fin n, ContinuousOn
        (fun u ↦ |Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) u| + 1) K₂ := fun k ↦
      ((continuous_partialDeriv_of_contDiffOn hVo (hΨ_comp_cd k) i).mono
        (hK₂_sub.trans hBox₁_V)).abs.add continuousOn_const
    by_cases hn : n = 0
    · subst hn; exact ⟨1, one_pos, fun k ↦ Fin.elim0 k⟩
    · choose xk hxK hxk using fun k : Fin n ↦ hK₂_cpt.exists_isMaxOn hK₂_ne (hcont k)
      let M₀ := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, Nat.pos_of_ne_zero hn⟩,
        Finset.mem_univ _⟩ fun k ↦
          |Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (xk k)| + 1
      refine ⟨max M₀ 1, by positivity, fun k u hu ↦ ?_⟩
      exact (hxk k hu).trans ((Finset.le_sup' (f := fun k ↦
        |Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (xk k)| + 1)
        (Finset.mem_univ k)).trans (le_max_left _ _))
  obtain ⟨M, hM_pos, hM_bd⟩ := hex_M
  let D₂ : Set (Fin (τ.dim + 1) → ℝ) :=
    {z | Fin.init z ∈ Box₂ ∧ 0 < z (Fin.last τ.dim) ∧ z (Fin.last τ.dim) < δ₁}
  have hD₂o : IsOpen D₂ :=
    (hBox₂_o.preimage (continuous_pi fun j ↦ continuous_apply j.castSucc)).inter
      ((isOpen_lt continuous_const (continuous_apply (Fin.last τ.dim))).inter
        (isOpen_lt (continuous_apply (Fin.last τ.dim)) continuous_const))
  have hD₂def : D.IsDefinable D₂ := (hBox₂_def.preimage_init).inter
    ((Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last τ.dim)).inter
      (Real.OMinimalStructure.IsDefinable.coord_lt_const D (Fin.last τ.dim) δ₁))
  have hD₂G : D₂ ⊆ G_cd := fun z hz ↦ by
    have hz1 : Fin.init z ∈ Box₁ := hK₂_sub (fun j _ ↦ Ioo_subset_Icc_self (hz.1 j (mem_univ j)))
    simpa using hbox₁_sub (Fin.init z) hz1 (z (Fin.last τ.dim)) ⟨hz.2.1, hz.2.2⟩
  have hpd_ys_def : ∀ k : Fin n, D.IsDefinableFun D₂
      (Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)) := fun k ↦
    (Real.OMinimalStructure.IsDefinableFun.partialDeriv hD₂o
      ((hys_def.2 k).restrict hD₂def (subset_univ D₂)) (Fin.castSucc i)).mono hD₂def fun z hz ↦
      ⟨hz, differentiableAt_update_line hG_cd_o (hys_cd k k.isLt) (hD₂G hz) (Fin.castSucc i)⟩
  have hstep_k : ∀ m : ℕ, m ≤ n →
      ∃ (a b : Fin τ.dim → ℝ) (δm : ℝ), (∀ j, a j < b j) ∧ 0 < δm ∧ δm ≤ δ₁ ∧
        (Set.pi Set.univ fun j ↦ Ioo (a j) (b j)) ⊆ Box₂ ∧
        ∀ k : Fin n, k.1 < m → ∀ u ∈ Set.pi Set.univ (fun j ↦ Ioo (a j) (b j)),
          ∀ s ∈ Ioo 0 δm, |Real.OMinimalStructure.partialDeriv (Fin.castSucc i)
            (fun z ↦ ys z k) (Fin.snoc u s)| ≤ M := by
    intro m
    induction m with
    | zero => intro _; exact ⟨a₂, b₂, δ₁, hab₂, hδ₁_pos, le_rfl, subset_rfl, fun k hk ↦ by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨a, b, δm, hab, hδm, hδm_le, hbox_sub, hk_prev⟩ := ih (Nat.le_of_succ_le hm)
      let k₀ : Fin n := ⟨m, hm⟩
      let Box_m : Set (Fin τ.dim → ℝ) := Set.pi Set.univ fun j ↦ Ioo (a j) (b j)
      have hBox_m_o : IsOpen Box_m := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
      have hBox_m_ne : Box_m.Nonempty :=
        ⟨fun j ↦ (a j + b j) / 2, fun j _ ↦ ⟨by linarith [hab j], by linarith [hab j]⟩⟩
      have hBox_m_def : D.IsDefinable Box_m :=
        (Real.OMinimalStructure.IsSmoothCell.isSmoothCell_box D 0 hab).isDefinable
      let pd : (Fin (τ.dim + 1) → ℝ) → ℝ :=
        Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k₀)
      have hpd_def : D.IsDefinableFun D₂ pd := hpd_ys_def k₀
      let S : Fin 3 → Set (Fin (τ.dim + 1) → ℝ) :=
        ![{z ∈ D₂ | M < pd z}, {z ∈ D₂ | pd z < -M}, {z ∈ D₂ | |pd z| ≤ M}]
      have hS_def : ∀ j : Fin 3, D.IsDefinable (S j) := fun j ↦ by
        fin_cases j
        · exact Real.OMinimalStructure.IsDefinable.lt_fun
            (Real.OMinimalStructure.IsDefinableFun.const hD₂def M) hpd_def
        · exact Real.OMinimalStructure.IsDefinable.lt_fun
            hpd_def (Real.OMinimalStructure.IsDefinableFun.const hD₂def (-M))
        · exact Real.OMinimalStructure.IsDefinable.le_fun
            hpd_def.abs (Real.OMinimalStructure.IsDefinableFun.const hD₂def M)
      obtain ⟨a', b', δ', j, hab', hδ', hδ'le, hbox'_sub, hS_sub⟩ :=
        exists_box_Ioo_subset_of_definable_cover (r := 3) (by norm_num) hBox_m_o hBox_m_ne
          hBox_m_def hδm hS_def fun u hu s hs ↦ by
            have hz : Fin.snoc u s ∈ D₂ :=
              ⟨by simpa [Fin.init_snoc] using hbox_sub hu,
                by simpa [Fin.snoc_last] using hs.1,
                by simpa [Fin.snoc_last] using hs.2.trans_le hδm_le⟩
            rcases lt_or_ge M (pd (Fin.snoc u s)) with h1 | h1
            · exact ⟨0, hz, h1⟩
            · rcases lt_or_ge (pd (Fin.snoc u s)) (-M) with h2 | h2
              · exact ⟨1, hz, h2⟩
              · exact ⟨2, hz, abs_le.2 ⟨h2, h1⟩⟩
      let Box' : Set (Fin τ.dim → ℝ) := Set.pi Set.univ fun l ↦ Ioo (a' l) (b' l)
      have hBox'_sub_K₂ : Box' ⊆ K₂ :=
        fun u hu l _ ↦ Ioo_subset_Icc_self (hbox_sub (hbox'_sub hu) l (mem_univ l))
      have h_bd_k₀ : ∀ u ∈ Box', ∀ s ∈ Ioo 0 δ', |pd (Fin.snoc u s)| ≤ M := by
        let u_c : Fin τ.dim → ℝ := fun l ↦ (a' l + b' l) / 2
        let t₁ : ℝ := a' i + (b' i - a' i) / 4
        let t₂ : ℝ := a' i + 3 * (b' i - a' i) / 4
        have ht₁₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith [hab' i]
        have hseg : ∀ t ∈ Icc t₁ t₂, Function.update u_c i t ∈ Box' := fun t ht l _ ↦ by
          by_cases hli : l = i
          · subst hli; simp only [Function.update_self, mem_Ioo]
            have h1 := ht.1; have h2 := ht.2; dsimp only [t₁, t₂] at h1 h2
            exact ⟨by linarith [hab' l], by linarith [hab' l]⟩
          · simp only [Function.update_of_ne hli, u_c, mem_Ioo]
            exact ⟨by linarith [hab' l], by linarith [hab' l]⟩
        let s₀ : ℝ := min (δ' / 2) ((t₂ - t₁) / 4)
        have hs₀_pos : 0 < s₀ := lt_min (half_pos hδ') (by linarith)
        have hs₀_lt : s₀ < δ' := (min_le_left _ _).trans_lt (half_lt_self hδ')
        have hs₀_t : 2 * s₀ ≤ (t₂ - t₁) / 2 := by
          linarith [min_le_right (δ' / 2) ((t₂ - t₁) / 4)]
        let g_ys : ℝ → ℝ := fun t ↦ ys (Fin.snoc (Function.update u_c i t) s₀) k₀
        let g_ψ : ℝ → ℝ := fun t ↦ Ψ (Function.update u_c i t) k₀
        have hg_ys_diff : ∀ t ∈ Icc t₁ t₂, HasDerivAt g_ys
            (pd (Fin.snoc (Function.update u_c i t) s₀)) t := fun t ht ↦
          hasDerivAt_snoc_update_line hG_cd_o (hys_cd k₀ k₀.isLt)
            (hD₂G ⟨by simpa [Fin.init_snoc] using hbox_sub (hbox'_sub (hseg t ht)),
              by simpa [Fin.snoc_last] using hs₀_pos,
              by simpa [Fin.snoc_last] using hs₀_lt.trans_le (hδ'le.trans hδm_le)⟩)
        have hg_ψ_diff : ∀ t ∈ Icc t₁ t₂, HasDerivAt g_ψ
            (Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k₀)
              (Function.update u_c i t)) t := fun t ht ↦
          hasDerivAt_update_line hVo (hΨ_comp_cd k₀)
            (hBox₁_V (hK₂_sub (hBox'_sub_K₂ (hseg t ht))))
        have hy₁ := (hys_prop (Function.update u_c i t₁)
          (hbox₁_U₁ (hK₂_sub (hBox'_sub_K₂ (hseg t₁ ⟨le_rfl, ht₁₂.le⟩)))) s₀ hs₀_pos).2.1 k₀
        have hy₂ := (hys_prop (Function.update u_c i t₂)
          (hbox₁_U₁ (hK₂_sub (hBox'_sub_K₂ (hseg t₂ ⟨ht₁₂.le, le_rfl⟩)))) s₀ hs₀_pos).2.1 k₀
        have hψ_bd : |g_ψ t₂ - g_ψ t₁| ≤ (M - 1) * (t₂ - t₁) := by
          obtain ⟨η, hη, hslope_ψ⟩ := exists_hasDerivAt_eq_slope g_ψ
            (fun t ↦ Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k₀)
              (Function.update u_c i t)) ht₁₂
            (fun t ht ↦ (hg_ψ_diff t ht).continuousAt.continuousWithinAt)
            fun t ht ↦ hg_ψ_diff t (Ioo_subset_Icc_self ht)
          have h1 := hM_bd k₀ (Function.update u_c i η)
            (hBox'_sub_K₂ (hseg η (Ioo_subset_Icc_self hη)))
          have h2 : |(g_ψ t₂ - g_ψ t₁) / (t₂ - t₁)| ≤ M - 1 := by
            rw [← hslope_ψ]; linarith
          rwa [abs_div, abs_of_pos (sub_pos.2 ht₁₂), div_le_iff₀ (sub_pos.2 ht₁₂)] at h2
        fin_cases j
        · exfalso
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g_ys
            (fun t ↦ pd (Fin.snoc (Function.update u_c i t) s₀)) ht₁₂
            (fun t ht ↦ (hg_ys_diff t ht).continuousAt.continuousWithinAt)
            fun t ht ↦ hg_ys_diff t (Ioo_subset_Icc_self ht)
          have hgt : M * (t₂ - t₁) < g_ys t₂ - g_ys t₁ := (lt_div_iff₀ (sub_pos.2 ht₁₂)).1
            (hslope ▸ (hS_sub (Function.update u_c i ξ) (hseg ξ (Ioo_subset_Icc_self hξ))
              s₀ ⟨hs₀_pos, hs₀_lt⟩).2)
          exact slope_gt_bound_contradiction ht₁₂ hs₀_pos.le hs₀_t hgt hψ_bd hy₁ hy₂
        · exfalso
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g_ys
            (fun t ↦ pd (Fin.snoc (Function.update u_c i t) s₀)) ht₁₂
            (fun t ht ↦ (hg_ys_diff t ht).continuousAt.continuousWithinAt)
            fun t ht ↦ hg_ys_diff t (Ioo_subset_Icc_self ht)
          have hlt : (g_ys t₂ - g_ys t₁) / (t₂ - t₁) < -M :=
            hslope ▸ (hS_sub (Function.update u_c i ξ) (hseg ξ (Ioo_subset_Icc_self hξ))
              s₀ ⟨hs₀_pos, hs₀_lt⟩).2
          have hgt : M * (t₂ - t₁) < (-g_ys) t₂ - (-g_ys) t₁ := by
            have hlt' := (div_lt_iff₀ (sub_pos.2 ht₁₂)).1 hlt
            change M * (t₂ - t₁) < -g_ys t₂ - -g_ys t₁; linarith
          refine slope_gt_bound_contradiction (g_ψ := -g_ψ) ht₁₂ hs₀_pos.le hs₀_t hgt ?_ ?_ ?_
          · change |-g_ψ t₂ - -g_ψ t₁| ≤ (M - 1) * (t₂ - t₁)
            have heq : |-g_ψ t₂ - -g_ψ t₁| = |g_ψ t₂ - g_ψ t₁| := by
              rw [show -g_ψ t₂ - -g_ψ t₁ = -(g_ψ t₂ - g_ψ t₁) by ring, abs_neg]
            rwa [heq]
          · change |-g_ys t₁ - -g_ψ t₁| < s₀
            have heq : |-g_ys t₁ - -g_ψ t₁| = |g_ys t₁ - g_ψ t₁| := by
              rw [show -g_ys t₁ - -g_ψ t₁ = -(g_ys t₁ - g_ψ t₁) by ring, abs_neg]
            rwa [heq]
          · change |-g_ys t₂ - -g_ψ t₂| < s₀
            have heq : |-g_ys t₂ - -g_ψ t₂| = |g_ys t₂ - g_ψ t₂| := by
              rw [show -g_ys t₂ - -g_ψ t₂ = -(g_ys t₂ - g_ψ t₂) by ring, abs_neg]
            rwa [heq]
        · intro u hu s hs; exact (hS_sub u hu s hs).2
      refine ⟨a', b', δ', hab', hδ', hδ'le.trans hδm_le, hbox'_sub.trans hbox_sub,
        fun k hk u hu s hs ↦ ?_⟩
      by_cases hkm : k.1 < m
      · exact hk_prev k hkm u (hbox'_sub hu) s ⟨hs.1, hs.2.trans_le hδ'le⟩
      · have hk_eq : k = k₀ := Fin.ext (by dsimp only [k₀]; omega); subst hk_eq
        exact h_bd_k₀ u hu s hs
  obtain ⟨a₃, b₃, δ₃, hab₃, hδ₃_pos, hδ₃_le, hbox₃_Box₂, hbd_ys⟩ := hstep_k n le_rfl
  let Box₃ : Set (Fin τ.dim → ℝ) := Set.pi Set.univ fun j ↦ Ioo (a₃ j) (b₃ j)
  have hBox₃_U₁ : Box₃ ⊆ U₁ :=
    fun u hu ↦ hbox₁_U₁ (hK₂_sub (fun l _ ↦ Ioo_subset_Icc_self (hbox₃_Box₂ hu l (mem_univ l))))
  have hBox₃_V : Box₃ ⊆ V :=
    hBox₃_U₁.trans ((hU₁sub.trans hU₀_sub).trans (interior_subset.trans fun _ h ↦ h.1))
  let u_c : Fin τ.dim → ℝ := fun l ↦ (a₃ l + b₃ l) / 2
  let t₁ : ℝ := a₃ i + (b₃ i - a₃ i) / 4
  let t₂ : ℝ := a₃ i + 3 * (b₃ i - a₃ i) / 4
  have ht₁₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith [hab₃ i]
  let γ : ℝ → Fin τ.dim → ℝ := fun t ↦ Function.update u_c i t
  have hγ_Box₃ : ∀ t ∈ Icc t₁ t₂, γ t ∈ Box₃ := fun t ht l _ ↦ by
    by_cases hli : l = i
    · subst hli; simp only [γ, Function.update_self, mem_Ioo]
      have h1 := ht.1; have h2 := ht.2; dsimp only [t₁, t₂] at h1 h2
      exact ⟨by linarith [hab₃ l], by linarith [hab₃ l]⟩
    · simp only [γ, Function.update_of_ne hli, u_c, mem_Ioo]
      exact ⟨by linarith [hab₃ l], by linarith [hab₃ l]⟩
  have hγ_U₁ : ∀ t ∈ Icc t₁ t₂, γ t ∈ U₁ := fun t ht ↦ hBox₃_U₁ (hγ_Box₃ t ht)
  have hγ_V : ∀ t ∈ Icc t₁ t₂, γ t ∈ V := fun t ht ↦ hBox₃_V (hγ_Box₃ t ht)
  let discr : ℝ → ℝ := fun t ↦
    (∑ k : Fin n, gs (γ t) k * Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t)) -
      Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) (γ t)
  have hγ_cont : Continuous γ := continuous_pi fun l ↦ by
    by_cases hli : l = i
    · subst hli; simp only [γ, Function.update_self]; exact continuous_id
    · simp only [γ, Function.update_of_ne hli]; exact continuous_const
  have hgs_t_cont : ∀ k : Fin n, ContinuousOn (fun t ↦ gs (γ t) k) (Icc t₁ t₂) :=
    fun k ↦ (hgs_cd k k.isLt).continuousOn.comp hγ_cont.continuousOn hγ_U₁
  have hgs_pd_cont : ∀ k : Fin n, ContinuousOn
      (fun t ↦ Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t)) (Icc t₁ t₂) :=
    fun k ↦ (continuous_partialDeriv_of_contDiffOn hU₁o (hgs_cd k k.isLt) i).comp
      hγ_cont.continuousOn hγ_U₁
  have hdiscr_cont : ContinuousOn discr (Icc t₁ t₂) :=
    (continuousOn_finsetSum _ fun k _ ↦ (hgs_t_cont k).mul
      ((continuous_partialDeriv_of_contDiffOn hVo (hΨ_comp_cd k) i).comp
        hγ_cont.continuousOn hγ_V)).sub
      ((continuous_partialDeriv_of_contDiffOn hVo hfΨ_cd i).comp hγ_cont.continuousOn hγ_V)
  have hex_C : ∃ C : ℝ, 0 < C ∧ ∀ k : Fin n, ∀ t ∈ Icc t₁ t₂,
      |gs (γ t) k| ≤ C ∧ |Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t)| ≤ C := by
    by_cases hn : n = 0
    · subst hn; exact ⟨1, one_pos, fun k ↦ Fin.elim0 k⟩
    · have hne_I : (Icc t₁ t₂).Nonempty := ⟨t₁, left_mem_Icc.2 ht₁₂.le⟩
      choose ta hta hta_max using fun k : Fin n ↦
        isCompact_Icc.exists_isMaxOn hne_I (hgs_t_cont k).abs
      choose tb htb htb_max using fun k : Fin n ↦
        isCompact_Icc.exists_isMaxOn hne_I (hgs_pd_cont k).abs
      let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let Ca := Finset.univ.sup' ⟨k0, Finset.mem_univ k0⟩ fun k ↦ |gs (γ (ta k)) k|
      let Cb := Finset.univ.sup' ⟨k0, Finset.mem_univ k0⟩ fun k ↦
        |Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ (tb k))|
      refine ⟨max (max Ca Cb) 1, by positivity, fun k t ht ↦ ⟨?_, ?_⟩⟩
      · exact (hta_max k ht).trans ((Finset.le_sup' (f := fun k ↦ |gs (γ (ta k)) k|)
          (Finset.mem_univ k)).trans ((le_max_left _ _).trans (le_max_left _ _)))
      · exact (htb_max k ht).trans ((Finset.le_sup' (f := fun k ↦
          |Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ (tb k))|)
          (Finset.mem_univ k)).trans ((le_max_right _ _).trans (le_max_left _ _)))
  obtain ⟨C, hC_pos, hC_bd⟩ := hex_C
  have hlim_int : Tendsto (fun _ : ℕ ↦ ∫ t in t₁..t₂, discr t) atTop (𝓝 0) := by
    have hftc_Ψ : ∫ t in t₁..t₂,
        Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) (γ t) =
        f (Ψ (γ t₂)) - f (Ψ (γ t₁)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_update_line hVo hfΨ_cd (hγ_V t (uIcc_of_le ht₁₂.le ▸ ht)))
        (((continuous_partialDeriv_of_contDiffOn hVo hfΨ_cd i).comp hγ_cont.continuousOn
          hγ_V).intervalIntegrable_of_Icc ht₁₂.le)
    let s_seq : ℕ → ℝ := fun m ↦ min (δ₃ / 2) ((m : ℝ) + 1)⁻¹
    have hs_pos : ∀ m, 0 < s_seq m := fun m ↦ lt_min (half_pos hδ₃_pos) (by positivity)
    have hs_lt : ∀ m, s_seq m < δ₃ := fun m ↦ (min_le_left _ _).trans_lt (half_lt_self hδ₃_pos)
    have hs_tend : Tendsto s_seq atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ (hs_pos m).le) (fun m ↦ min_le_right (δ₃ / 2) ((m : ℝ) + 1)⁻¹)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let err : ℕ → ℝ := fun m ↦
      (f (ys (Fin.snoc (γ t₂) (s_seq m))) - f (Ψ (γ t₂))) -
      (f (ys (Fin.snoc (γ t₁) (s_seq m))) - f (Ψ (γ t₁))) -
      (∫ t in t₁..t₂, ∑ k : Fin n,
        (clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) (s_seq m)))) k - gs (γ t) k) *
          Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
            (Fin.snoc (γ t) (s_seq m))) -
      (∑ k : Fin n, (gs (γ t₂) k * (ys (Fin.snoc (γ t₂) (s_seq m)) k - Ψ (γ t₂) k) -
        gs (γ t₁) k * (ys (Fin.snoc (γ t₁) (s_seq m)) k - Ψ (γ t₁) k) -
        ∫ t in t₁..t₂, Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
          (ys (Fin.snoc (γ t) (s_seq m)) k - Ψ (γ t) k)))
    have herr_eq : ∀ m : ℕ, ∫ t in t₁..t₂, discr t = err m := fun m ↦ by
      let s := s_seq m
      have hs0 := hs_pos m
      have hsδ := hs_lt m
      have hzD₂ : ∀ t ∈ Icc t₁ t₂, Fin.snoc (γ t) s ∈ D₂ := fun t ht ↦
        ⟨by simpa [Fin.init_snoc] using hbox₃_Box₂ (hγ_Box₃ t ht),
          by simpa [Fin.snoc_last] using hs0,
          by simpa [Fin.snoc_last] using hsδ.trans_le hδ₃_le⟩
      have hys_t_cd : ∀ k : Fin n, ∀ t ∈ Icc t₁ t₂, HasDerivAt
          (fun r ↦ ys (Fin.snoc (γ r) s) k)
          (Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
            (Fin.snoc (γ t) s)) t :=
        fun k t ht ↦ hasDerivAt_snoc_update_line hG_cd_o (hys_cd k k.isLt) (hD₂G (hzD₂ t ht))
      have hf_ys_hd : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun r ↦ f (ys (Fin.snoc (γ r) s)))
          (∑ k : Fin n, clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) s))) k *
            Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) s)) t := fun t ht ↦ by
        have hWmem := (hys_prop (γ t) (hγ_U₁ t ht) s hs0).1
        have hfd_f :=
          ((hfW.contDiffAt (hWo.mem_nhds hWmem)).differentiableAt one_ne_zero).hasFDerivAt
        have hcomp := hfd_f.comp_hasDerivAt t (hasDerivAt_pi.mpr fun k ↦ hys_t_cd k t ht)
        have heq : fderiv ℝ f (ys (Fin.snoc (γ t) s))
            (fun k ↦ Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) s)) =
            ∑ k : Fin n, clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) s))) k *
              Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                (Fin.snoc (γ t) s) := by
          conv_lhs => rw [← piToCLM_clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) s)))]
          rw [piToCLM_apply]; rfl
        rwa [← heq]
      have hys_pd_cont : ∀ k : Fin n, ContinuousOn (fun t ↦
          Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
            (Fin.snoc (γ t) s)) (Icc t₁ t₂) := fun k ↦
        (continuous_partialDeriv_of_contDiffOn hG_cd_o (hys_cd k k.isLt) (Fin.castSucc i)).comp
          ((continuous_pi fun j ↦ Fin.lastCases
            (by simp only [Fin.snoc_last]; exact continuous_const)
            (fun l ↦ by
              simp only [Fin.snoc_castSucc]
              by_cases hli : l = i
              · subst hli; simp only [γ, Function.update_self]; exact continuous_id
              · simp only [γ, Function.update_of_ne hli]; exact continuous_const) j).continuousOn)
          fun t ht ↦ hD₂G (hzD₂ t ht)
      have hf_ys_cont : ContinuousOn (fun t ↦ ∑ k : Fin n,
          clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) s))) k *
            Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) s)) (Icc t₁ t₂) := by
        have hys_cont : ContinuousOn (fun t ↦ ys (Fin.snoc (γ t) s)) (Icc t₁ t₂) :=
          continuousOn_pi.2 fun k t ht ↦ (hys_t_cd k t ht).continuousAt.continuousWithinAt
        have hf_fcont : ContinuousOn (fderiv ℝ f) W :=
          (hfW.continuousOn_fderivWithin hWo.uniqueDiffOn le_rfl).congr fun w hw ↦
            (fderivWithin_of_isOpen hWo hw).symm
        exact continuousOn_finsetSum _ fun k _ ↦
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).continuous.comp_continuousOn
            (hf_fcont.comp hys_cont fun t ht ↦ (hys_prop (γ t) (hγ_U₁ t ht) s hs0).1)).mul
            (hys_pd_cont k)
      have hftc_fys := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hf_ys_hd t (uIcc_of_le ht₁₂.le ▸ ht))
        (hf_ys_cont.intervalIntegrable_of_Icc ht₁₂.le)
      have hftc_ibp : ∀ k : Fin n,
          (∫ t in t₁..t₂, gs (γ t) k *
            (Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) s) -
              Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t))) =
          gs (γ t₂) k * (ys (Fin.snoc (γ t₂) s) k - Ψ (γ t₂) k) -
          gs (γ t₁) k * (ys (Fin.snoc (γ t₁) s) k - Ψ (γ t₁) k) -
          ∫ t in t₁..t₂, Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
            (ys (Fin.snoc (γ t) s) k - Ψ (γ t) k) := fun k ↦ by
        have hd_gs : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun r ↦ gs (γ r) k)
            (Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t)) t :=
          fun t ht ↦ hasDerivAt_update_line hU₁o (hgs_cd k k.isLt) (hγ_U₁ t ht)
        have hd_Ψ : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun r ↦ Ψ (γ r) k)
            (Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t)) t :=
          fun t ht ↦ hasDerivAt_update_line hVo (hΨ_comp_cd k) (hγ_V t ht)
        have hd_prod : ∀ t ∈ uIcc t₁ t₂, HasDerivAt
            (fun r ↦ gs (γ r) k * (ys (Fin.snoc (γ r) s) k - Ψ (γ r) k))
            (Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
                (ys (Fin.snoc (γ t) s) k - Ψ (γ t) k) +
              gs (γ t) k * (Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                (Fin.snoc (γ t) s) -
                Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t))) t := by
          intro t ht; rw [uIcc_of_le ht₁₂.le] at ht
          exact (hd_gs t ht).mul ((hys_t_cd k t ht).sub (hd_Ψ t ht))
        have hc1 : IntervalIntegrable (fun t ↦
            Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
              (ys (Fin.snoc (γ t) s) k - Ψ (γ t) k)) volume t₁ t₂ :=
          ((hgs_pd_cont k).mul (ContinuousOn.sub
            (fun t ht ↦ (hys_t_cd k t ht).continuousAt.continuousWithinAt)
            (fun t ht ↦ (hd_Ψ t ht).continuousAt.continuousWithinAt))).intervalIntegrable_of_Icc
            ht₁₂.le
        have hc2 : IntervalIntegrable (fun t ↦ gs (γ t) k *
            (Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) s) -
              Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t))) volume t₁ t₂ :=
          ((hgs_t_cont k).mul ((hys_pd_cont k).sub
            ((continuous_partialDeriv_of_contDiffOn hVo (hΨ_comp_cd k) i).comp
              hγ_cont.continuousOn hγ_V))).intervalIntegrable_of_Icc ht₁₂.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (hc1.add hc2)
        rw [intervalIntegral.integral_add hc1 hc2] at hftc; linarith
      have hint_discr : ∫ t in t₁..t₂, discr t =
          (∫ t in t₁..t₂, ∑ k : Fin n, gs (γ t) k *
            Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t)) -
          ∫ t in t₁..t₂, Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) (γ t) :=
        intervalIntegral.integral_sub
          ((continuousOn_finsetSum _ fun k _ ↦ (hgs_t_cont k).mul
            ((continuous_partialDeriv_of_contDiffOn hVo (hΨ_comp_cd k) i).comp
              hγ_cont.continuousOn hγ_V)).intervalIntegrable_of_Icc ht₁₂.le)
          (((continuous_partialDeriv_of_contDiffOn hVo hfΨ_cd i).comp
            hγ_cont.continuousOn hγ_V).intervalIntegrable_of_Icc ht₁₂.le)
      have hint_term1 : ∫ t in t₁..t₂, ∑ k : Fin n,
          (clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) s))) k - gs (γ t) k) *
            Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) s) =
          (f (ys (Fin.snoc (γ t₂) s)) - f (ys (Fin.snoc (γ t₁) s))) -
            ∫ t in t₁..t₂, ∑ k : Fin n, gs (γ t) k *
              Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                (Fin.snoc (γ t) s) := by
        have hcB : IntervalIntegrable (fun t ↦ ∑ k : Fin n, gs (γ t) k *
            Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) s)) volume t₁ t₂ :=
          (continuousOn_finsetSum _ fun k _ ↦ (hgs_t_cont k).mul
            (hys_pd_cont k)).intervalIntegrable_of_Icc ht₁₂.le
        have hsub_fn : (fun t ↦ ∑ k : Fin n,
            (clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) s))) k - gs (γ t) k) *
              Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                (Fin.snoc (γ t) s)) =
            (fun t ↦ (∑ k : Fin n, clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) s))) k *
              Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                (Fin.snoc (γ t) s)) -
              (∑ k : Fin n, gs (γ t) k *
                Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                  (Fin.snoc (γ t) s))) := by
          ext t; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsub_fn, intervalIntegral.integral_sub
          (hf_ys_cont.intervalIntegrable_of_Icc ht₁₂.le) hcB, hftc_fys]
      have hint_term2 : ∑ k : Fin n, (gs (γ t₂) k * (ys (Fin.snoc (γ t₂) s) k - Ψ (γ t₂) k) -
          gs (γ t₁) k * (ys (Fin.snoc (γ t₁) s) k - Ψ (γ t₁) k) -
          ∫ t in t₁..t₂, Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
            (ys (Fin.snoc (γ t) s) k - Ψ (γ t) k)) =
          (∫ t in t₁..t₂, ∑ k : Fin n, gs (γ t) k *
            Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) s)) -
          (∫ t in t₁..t₂, ∑ k : Fin n, gs (γ t) k *
            Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t)) := by
        simp_rw [← hftc_ibp]
        have hc1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable (fun t ↦
            gs (γ t) k * Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) s)) volume t₁ t₂ := fun k _ ↦
          ((hgs_t_cont k).mul (hys_pd_cont k)).intervalIntegrable_of_Icc ht₁₂.le
        have hc2 : ∀ k ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable (fun t ↦
            gs (γ t) k * Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t))
            volume t₁ t₂ := fun k _ ↦
          ((hgs_t_cont k).mul ((continuous_partialDeriv_of_contDiffOn hVo (hΨ_comp_cd k) i).comp
            hγ_cont.continuousOn hγ_V)).intervalIntegrable_of_Icc ht₁₂.le
        have hsum_int : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ → ℝ),
            (∀ k ∈ s, IntervalIntegrable (g k) volume t₁ t₂) →
            ∫ t in t₁..t₂, ∑ k ∈ s, g k t = ∑ k ∈ s, ∫ t in t₁..t₂, g k t := by
          intro s g hg; classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            have h1 := hg a (Finset.mem_insert_self a s)
            have h2 : IntervalIntegrable (fun t ↦ ∑ k ∈ s, g k t) volume t₁ t₂ := by
              have h2' := IntervalIntegrable.sum s fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
              convert h2' using 1; ext t; simp [Finset.sum_apply]
            simp only [Finset.sum_insert ha]
            rw [intervalIntegral.integral_add h1 h2,
              ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)]
        have heq : ∑ k : Fin n, (∫ t in t₁..t₂, gs (γ t) k *
              (Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                (Fin.snoc (γ t) s) -
                Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t))) =
            ∑ k : Fin n, ((∫ t in t₁..t₂, gs (γ t) k *
                Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                  (Fin.snoc (γ t) s)) -
              (∫ t in t₁..t₂, gs (γ t) k *
                Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (γ t))) :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp_rw [mul_sub]
            exact intervalIntegral.integral_sub (hc1 k (Finset.mem_univ k))
              (hc2 k (Finset.mem_univ k))
        rw [heq, Finset.sum_sub_distrib, ← hsum_int _ _ hc1, ← hsum_int _ _ hc2]
      dsimp only [err]; rw [hint_discr, hftc_Ψ, hint_term1, hint_term2]; ring
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have hy_t₂ : Tendsto (fun m ↦ ys (Fin.snoc (γ t₂) (s_seq m))) atTop (𝓝 (Ψ (γ t₂))) :=
        tendsto_pi_nhds.2 fun k ↦ tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
          (fun _ ↦ dist_nonneg) (fun m ↦ (hys_prop (γ t₂) (hγ_U₁ t₂ (right_mem_Icc.2 ht₁₂.le))
            (s_seq m) (hs_pos m)).2.1 k |>.le) hs_tend
      have hy_t₁ : Tendsto (fun m ↦ ys (Fin.snoc (γ t₁) (s_seq m))) atTop (𝓝 (Ψ (γ t₁))) :=
        tendsto_pi_nhds.2 fun k ↦ tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
          (fun _ ↦ dist_nonneg) (fun m ↦ (hys_prop (γ t₁) (hγ_U₁ t₁ (left_mem_Icc.2 ht₁₂.le))
            (s_seq m) (hs_pos m)).2.1 k |>.le) hs_tend
      have hf2 : Tendsto (fun m ↦ f (ys (Fin.snoc (γ t₂) (s_seq m))) - f (Ψ (γ t₂)))
          atTop (𝓝 0) := by
        simpa [sub_self] using (hf_lip.continuous.continuousAt.tendsto.comp hy_t₂).sub
          (tendsto_const_nhds (x := f (Ψ (γ t₂))))
      have hf1 : Tendsto (fun m ↦ f (ys (Fin.snoc (γ t₁) (s_seq m))) - f (Ψ (γ t₁)))
          atTop (𝓝 0) := by
        simpa [sub_self] using (hf_lip.continuous.continuousAt.tendsto.comp hy_t₁).sub
          (tendsto_const_nhds (x := f (Ψ (γ t₁))))
      have hint1 : Tendsto (fun m ↦ ∫ t in t₁..t₂, ∑ k : Fin n,
          (clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) (s_seq m)))) k - gs (γ t) k) *
            Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
              (Fin.snoc (γ t) (s_seq m))) atTop (𝓝 0) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ ?_) ((tendsto_const_nhds (x := (n : ℝ) * M * (t₂ - t₁))).mul hs_tend |>.trans
            (by simp))
        simp only [sub_zero, Real.norm_eq_abs]
        have hbd : ∀ t ∈ uIoc t₁ t₂,
            ‖∑ k : Fin n, (clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) (s_seq m)))) k - gs (γ t) k) *
              Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                (Fin.snoc (γ t) (s_seq m))‖ ≤ (n : ℝ) * M * s_seq m := fun t ht ↦ by
          have htI : t ∈ Icc t₁ t₂ := uIcc_of_le ht₁₂.le ▸ uIoc_subset_uIcc ht
          calc
            ‖∑ k : Fin n, _‖ ≤ ∑ k : Fin n,
                ‖(clmToPi (fderiv ℝ f (ys (Fin.snoc (γ t) (s_seq m)))) k - gs (γ t) k) *
                  Real.OMinimalStructure.partialDeriv (Fin.castSucc i) (fun z ↦ ys z k)
                    (Fin.snoc (γ t) (s_seq m))‖ := norm_sum_le _ _
            _ ≤ ∑ _ : Fin n, s_seq m * M := Finset.sum_le_sum fun k _ ↦ by
                rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                exact mul_le_mul ((hys_prop (γ t) (hγ_U₁ t htI) (s_seq m) (hs_pos m)).2.2.2 k).le
                  (hbd_ys k k.isLt (γ t) (hγ_Box₃ t htI) (s_seq m) ⟨hs_pos m, hs_lt m⟩)
                  (abs_nonneg _) (hs_pos m).le
            _ = (n : ℝ) * M * s_seq m := by simp; ring
        simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 ht₁₂), mul_assoc, mul_comm, mul_left_comm]
          using intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hibp_lim : Tendsto (fun m ↦ ∑ k : Fin n,
          (gs (γ t₂) k * (ys (Fin.snoc (γ t₂) (s_seq m)) k - Ψ (γ t₂) k) -
            gs (γ t₁) k * (ys (Fin.snoc (γ t₁) (s_seq m)) k - Ψ (γ t₁) k) -
            ∫ t in t₁..t₂, Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
              (ys (Fin.snoc (γ t) (s_seq m)) k - Ψ (γ t) k))) atTop (𝓝 0) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ ?_) ((tendsto_const_nhds (x := (n : ℝ) * (2 * C + C * (t₂ - t₁)))).mul
            hs_tend |>.trans (by simp))
        simp only [sub_zero, Real.norm_eq_abs]
        calc
          |∑ k : Fin n, _| ≤ ∑ k : Fin n,
              |gs (γ t₂) k * (ys (Fin.snoc (γ t₂) (s_seq m)) k - Ψ (γ t₂) k) -
                gs (γ t₁) k * (ys (Fin.snoc (γ t₁) (s_seq m)) k - Ψ (γ t₁) k) -
                ∫ t in t₁..t₂, Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
                  (ys (Fin.snoc (γ t) (s_seq m)) k - Ψ (γ t) k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, (2 * C + C * (t₂ - t₁)) * s_seq m := Finset.sum_le_sum fun k _ ↦ by
              have hterm2 : |gs (γ t₂) k * (ys (Fin.snoc (γ t₂) (s_seq m)) k - Ψ (γ t₂) k)| ≤
                  C * s_seq m := by
                rw [abs_mul]; exact mul_le_mul (hC_bd k t₂ (right_mem_Icc.2 ht₁₂.le)).1
                  ((hys_prop (γ t₂) (hγ_U₁ t₂ (right_mem_Icc.2 ht₁₂.le)) (s_seq m)
                    (hs_pos m)).2.1 k).le (abs_nonneg _) hC_pos.le
              have hterm1 : |gs (γ t₁) k * (ys (Fin.snoc (γ t₁) (s_seq m)) k - Ψ (γ t₁) k)| ≤
                  C * s_seq m := by
                rw [abs_mul]; exact mul_le_mul (hC_bd k t₁ (left_mem_Icc.2 ht₁₂.le)).1
                  ((hys_prop (γ t₁) (hγ_U₁ t₁ (left_mem_Icc.2 ht₁₂.le)) (s_seq m)
                    (hs_pos m)).2.1 k).le (abs_nonneg _) hC_pos.le
              have hint_k : |∫ t in t₁..t₂,
                  Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
                    (ys (Fin.snoc (γ t) (s_seq m)) k - Ψ (γ t) k)| ≤
                  C * s_seq m * (t₂ - t₁) := by
                have hbd_t : ∀ t ∈ uIoc t₁ t₂,
                    ‖Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
                      (ys (Fin.snoc (γ t) (s_seq m)) k - Ψ (γ t) k)‖ ≤ C * s_seq m := fun t ht ↦ by
                  have htI : t ∈ Icc t₁ t₂ := uIcc_of_le ht₁₂.le ▸ uIoc_subset_uIcc ht
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul (hC_bd k t htI).2
                    ((hys_prop (γ t) (hγ_U₁ t htI) (s_seq m) (hs_pos m)).2.1 k).le
                    (abs_nonneg _) hC_pos.le
                simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 ht₁₂)] using
                  intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
              have htri1 := abs_sub
                (gs (γ t₂) k * (ys (Fin.snoc (γ t₂) (s_seq m)) k - Ψ (γ t₂) k) -
                  gs (γ t₁) k * (ys (Fin.snoc (γ t₁) (s_seq m)) k - Ψ (γ t₁) k))
                (∫ t in t₁..t₂, Real.OMinimalStructure.partialDeriv i (fun u ↦ gs u k) (γ t) *
                  (ys (Fin.snoc (γ t) (s_seq m)) k - Ψ (γ t) k))
              have htri2 := abs_sub
                (gs (γ t₂) k * (ys (Fin.snoc (γ t₂) (s_seq m)) k - Ψ (γ t₂) k))
                (gs (γ t₁) k * (ys (Fin.snoc (γ t₁) (s_seq m)) k - Ψ (γ t₁) k))
              linarith
          _ = (n : ℝ) * (2 * C + C * (t₂ - t₁)) * s_seq m := by simp; ring
      simpa [err] using ((hf2.sub hf1).sub hint1).sub hibp_lim
    exact herr_lim.congr fun m ↦ (herr_eq m).symm
  have hint_zero : ∫ t in t₁..t₂, discr t = 0 := tendsto_nhds_unique tendsto_const_nhds hlim_int
  have hconst_sign : (∀ t ∈ Icc t₁ t₂, 0 < discr t) ∨ (∀ t ∈ Icc t₁ t₂, discr t < 0) := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨a, ha, ha_le⟩, ⟨b, hb, hb_ge⟩⟩ := hboth
    obtain ⟨c, hc, hc0⟩ := isPreconnected_Icc.intermediate_value₂ ha hb hdiscr_cont
      continuousOn_const ha_le hb_ge
    exact sub_ne_zero.2 (hgs_neq (γ c) (hγ_U₁ c hc)) hc0
  rcases hconst_sign with hpos | hneg
  · obtain ⟨c, hc, hc_min⟩ := isCompact_Icc.exists_isMinOn ⟨t₁, left_mem_Icc.2 ht₁₂.le⟩ hdiscr_cont
    have hpos_c : 0 < discr c := hpos c hc
    have hle : (t₂ - t₁) * discr c ≤ ∫ t in t₁..t₂, discr t := by
      have hm := intervalIntegral.integral_mono_on ht₁₂.le (intervalIntegrable_const (μ := volume))
        (hdiscr_cont.intervalIntegrable_of_Icc ht₁₂.le) fun t ht ↦ hc_min ht
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
    nlinarith [sub_pos.2 ht₁₂]
  · obtain ⟨c, hc, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, left_mem_Icc.2 ht₁₂.le⟩ hdiscr_cont
    have hneg_c : discr c < 0 := hneg c hc
    have hle : ∫ t in t₁..t₂, discr t ≤ (t₂ - t₁) * discr c := by
      have hm := intervalIntegral.integral_mono_on ht₁₂.le
        (hdiscr_cont.intervalIntegrable_of_Icc ht₁₂.le) (intervalIntegrable_const (μ := volume))
        fun t ht ↦ hc_max ht
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
    nlinarith [sub_pos.2 ht₁₂]

private structure TangentCompatiblePiece (D : Real.OMinimalStructure) (n : ℕ)
    (f : (Fin n → ℝ) → ℝ) (W : Set (Fin n → ℝ)) where
  carrier : Set (Fin n → ℝ)
  τ : Real.OMinimalStructure.CellType n
  cellSet : Set (Fin n → ℝ)
  hcell : D.IsSmoothCell 1 τ cellSet
  hfun : D.IsCellFunOn 1 τ cellSet f
  hsub : carrier ⊆ cellSet
  hcompat : ∀ x ∈ carrier, ∀ g ∈ bouligandGradAvoid f W x, ∀ i : Fin τ.dim,
    (∑ k : Fin n, g k * Real.OMinimalStructure.partialDeriv i
      (fun w ↦ hcell.exists_param.2.choose w k) (τ.openProj x)) =
      Real.OMinimalStructure.partialDeriv i
        (fun w ↦ f (hcell.exists_param.2.choose w)) (τ.openProj x)

private lemma exists_tangentCompatiblePartition {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf_lip : LocallyLipschitz f) {W : Set (Fin n → ℝ)}
    (hWo : IsOpen W) (hW_def : D.IsDefinable W) (hf : D.IsDefinableFun Set.univ f)
    (hfW : ContDiffOn ℝ 1 f W) :
    ∃ pieces : Finset (TangentCompatiblePiece D n f W), (⋃ p ∈ pieces, p.carrier) = Set.univ := by
  classical
  have hcell_refine : ∀ d : ℕ, d ≤ n → ∀ {τ : Real.OMinimalStructure.CellType n}
      {C : Set (Fin n → ℝ)}, τ.dim = d → D.IsSmoothCell 1 τ C → D.IsCellFunOn 1 τ C f →
      ∃ pieces : Finset (TangentCompatiblePiece D n f W), (⋃ p ∈ pieces, p.carrier) = C := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd τ C hdim hC hfC; subst hdim
      let V : Set (Fin τ.dim → ℝ) := τ.openProj '' C
      let Ψ := hC.exists_param.2.choose
      have hVo : IsOpen V := hC.exists_param.1
      obtain ⟨hΨ_def, hΨ_cd, hΨ_in, hΨ_inv⟩ := hC.exists_param.2.choose_spec
      let Bad : Set (Fin τ.dim → ℝ) := {u ∈ V | ∃ g ∈ bouligandGradAvoid f W (Ψ u),
        ∃ i : Fin τ.dim, (∑ k : Fin n, g k *
          Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) u) ≠
          Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) u}
      have hBad_def := isDefinable_bad_on_cell hW_def hf hC hfC
      have hBad_int := interior_bad_eq_empty_on_cell hf_lip hWo hW_def hf hfW hC hfC
      obtain ⟨𝒟, h𝒟, hcompat⟩ := Real.OMinimalStructure.exists_cellPartition_smooth
        (D := D) (k := 1) (hk := by norm_num) {V, Bad} fun A hA ↦ by
          rcases Finset.mem_insert.mp hA with rfl | hA'
          · exact hΨ_def.1
          · rw [Finset.mem_singleton.mp hA']; exact hBad_def
      let 𝒟V : Finset (Set (Fin τ.dim → ℝ)) := 𝒟.filter (· ⊆ V)
      have h𝒟V_cov : ⋃ B ∈ 𝒟V, B = V := by
        ext u; simp only [mem_iUnion, exists_prop, 𝒟V, Finset.mem_filter]
        refine ⟨fun ⟨B, ⟨_, hBV⟩, huB⟩ ↦ hBV huB, fun huV ↦ ?_⟩
        obtain ⟨B, hB, huB⟩ := mem_iUnion₂.1 (h𝒟.2.2 ▸ mem_univ u)
        rcases hcompat B hB V (Finset.mem_insert_self V {Bad}) with hBV | hdisj
        · exact ⟨B, ⟨hB, hBV⟩, huB⟩
        · exact False.elim (disjoint_left.1 hdisj huB huV)
      have hpiece : ∀ B ∈ 𝒟V, ∃ pB : Finset (TangentCompatiblePiece D n f W),
          (⋃ p ∈ pB, p.carrier) = Ψ '' B := by
        intro B hB
        have hB𝒟 : B ∈ 𝒟 := (Finset.mem_filter.1 hB).1
        have hBV : B ⊆ V := (Finset.mem_filter.1 hB).2
        obtain ⟨σ, hBcell⟩ := h𝒟.1 B hB𝒟
        obtain ⟨τB, hCB_cell, hdimB⟩ := hC.image_param_cell hΨ_in hΨ_inv hBcell hBV
        have hCB_fun : D.IsCellFunOn 1 τB (Ψ '' B) f :=
          hCB_cell.isCellFunOn_subset (by rintro _ ⟨u, hu, rfl⟩; exact (hΨ_in u (hBV hu)).1) hfC
        rcases hcompat B hB𝒟 Bad (Finset.mem_insert_of_mem (Finset.mem_singleton_self Bad)) with
            hBad | hdisj
        · have hlt : τB.dim < τ.dim := by
            rw [hdimB]
            refine lt_of_le_of_ne σ.dim_le fun heq ↦ ?_
            have hBo : IsOpen B := hBcell.isOpen_of_dim_eq heq
            obtain ⟨u₀, hu₀⟩ := hBcell.nonempty
            have hint := interior_maximal hBad hBo hu₀
            rw [hBad_int] at hint; exact hint
          exact ih τB.dim hlt (hlt.le.trans hd) rfl hCB_cell hCB_fun
        · refine ⟨{⟨Ψ '' B, τ, C, hC, hfC, by rintro _ ⟨u, hu, rfl⟩; exact (hΨ_in u (hBV hu)).1,
              fun x hx g hg i ↦ ?_⟩}, by simp⟩
          obtain ⟨u, huB, rfl⟩ := hx
          have hnot : u ∉ Bad := disjoint_left.1 hdisj huB
          rw [(hΨ_in u (hBV huB)).2]
          by_contra hneq; exact hnot ⟨hBV huB, g, hg, i, hneq⟩
      choose pB hpB using fun B : 𝒟V ↦ hpiece B.1 B.2
      refine ⟨𝒟V.attach.biUnion pB, ?_⟩
      ext x; simp only [mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨p, ⟨B, hpB_mem⟩, hxp⟩
        obtain ⟨u, huB, rfl⟩ := (hpB B).symm ▸ mem_iUnion₂.2 ⟨p, hpB_mem, hxp⟩
        exact (hΨ_in u ((Finset.mem_filter.1 B.2).2 huB)).1
      · intro hxC
        have huV : τ.openProj x ∈ V := ⟨x, hxC, rfl⟩
        rw [← h𝒟V_cov] at huV
        obtain ⟨B, hB, huB⟩ := mem_iUnion₂.1 huV
        have hxU : x ∈ ⋃ p ∈ pB ⟨B, hB⟩, p.carrier :=
          (hpB ⟨B, hB⟩).symm ▸ ⟨τ.openProj x, huB, hΨ_inv x hxC⟩
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxU
        exact ⟨p, ⟨⟨B, hB⟩, hp⟩, hxp⟩
  obtain ⟨𝒟, h𝒟, _, _, hfun⟩ := Real.OMinimalStructure.exists_cellPartition_smooth_fin
    (D := D) (k := 1) (hk := by norm_num) ∅ (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun _ : Fin 1 ↦ Set.univ) (fun _ ↦ f) (fun _ ↦ hf)
  have hcell_pieces : ∀ C ∈ 𝒟, ∃ pC : Finset (TangentCompatiblePiece D n f W),
      (⋃ p ∈ pC, p.carrier) = C := fun C hC ↦ by
    obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC
    exact hcell_refine τ.dim τ.dim_le rfl hCcell (hfun C hC τ hCcell 0 (subset_univ C))
  choose pC hpC using fun C : 𝒟 ↦ hcell_pieces C.1 C.2
  refine ⟨𝒟.attach.biUnion pC, ?_⟩
  ext x; simp only [mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_attach, true_and,
    mem_univ, iff_true]
  obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 (h𝒟.2.2 ▸ mem_univ x)
  have hxU : x ∈ ⋃ p ∈ pC ⟨C, hC⟩, p.carrier := by rw [hpC ⟨C, hC⟩]; exact hxC
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxU
  exact ⟨p, ⟨⟨C, hC⟩, hp⟩, hxp⟩

end TangentPartition

/-! ### 2. Bolte–Pauwels Definable Clarke Theorems -/

section MainTheorems

/-- **Bolte–Pauwels Definable Clarke Theorem (Scalar Jacobian)**: every locally Lipschitz
`D`-definable function `f : (Fin n → ℝ) → ℝ` admits `VariationalAnalysis.clarkeJacobian f` as a
conservative Jacobian. -/
theorem isConservativeJacobian_clarke_of_definable {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf_lip : LocallyLipschitz f) (hf_def : D.IsDefinableFun Set.univ f) :
    IsConservativeJacobian f (VariationalAnalysis.clarkeJacobian f) := by
  classical
  obtain ⟨W, hWo, hW_def, _, hfW, hW_int⟩ :=
    Real.OMinimalStructure.exists_open_dense_contDiffOn (D := D) isOpen_univ hf_def (k := 1)
      (by norm_num)
  have hW_null : volume (Set.univ \ W) = 0 := volume_eq_zero_of_isDefinable_interior_eq_empty
    ((Real.OMinimalStructure.IsDefinable.univ D n).sdiff hW_def) hW_int
  obtain ⟨pieces, hcov⟩ := exists_tangentCompatiblePartition hf_lip hWo hW_def hf_def hfW
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; obtain ⟨_, U, hU, hlip⟩ := hf_lip x
    exact VariationalAnalysis.nonempty_clarkeJacobian hU hlip
  · intro x; obtain ⟨K, U, hU, hlip⟩ := hf_lip x
    exact ⟨interior U, interior_mem_nhds.2 hU, (K : ℝ), fun y hy L hL ↦
      VariationalAnalysis.norm_le_of_mem_clarkeJacobian
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset) hlip hL⟩
  · refine isSeqClosed_iff_isClosed.1 fun p_seq ⟨x, L⟩ hp_mem hp_lim ↦ ?_
    obtain ⟨_, U, hU, hlip⟩ := hf_lip x
    exact VariationalAnalysis.mem_clarkeJacobian_of_tendsto hU hlip
      ((continuous_fst.tendsto (x, L)).comp hp_lim) hp_mem
      ((continuous_snd.tendsto (x, L)).comp hp_lim)
  · intro ρ hρ
    have hfρ_ac : IsACPath (f ∘ ρ) := hρ.comp_locallyLipschitz hf_lip
    let Iso : TangentCompatiblePiece D n f W → Set ℝ := fun p ↦
      {t ∈ {s : ℝ | ρ s ∈ p.carrier} | ∃ r > 0, Metric.ball t r ∩ {s : ℝ | ρ s ∈ p.carrier} = {t}}
    have hUnion_null : volume (⋃ p ∈ pieces, Iso p) = 0 :=
      (measure_biUnion_null_iff pieces.countable_toSet).2 fun p _ ↦
        (countable_isolated_points {s : ℝ | ρ s ∈ p.carrier}).measure_zero volume
    have hae_notIso : ∀ᵐ t ∂volume, t ∉ ⋃ p ∈ pieces, Iso p := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬ a ∉ ⋃ p ∈ pieces, Iso p} = ⋃ p ∈ pieces, Iso p := by ext a; simp
      rw [hset]; exact hUnion_null
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hfρ_ac.ae_differentiableAt,
      (ae_restrict_iff' measurableSet_Icc).2 hρ.ae_differentiableAt,
      ae_restrict_of_ae hae_notIso] with t hfρt hρt hnotIso
    refine ⟨hfρt, fun _ L hL ↦ ?_⟩
    obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 (hcov.symm ▸ mem_univ (ρ t))
    have ht_not_iso : t ∉ Iso p := fun h ↦ hnotIso (mem_iUnion₂.2 ⟨p, hp, h⟩)
    have hex_seq : ∀ k : ℕ, ∃ s : ℝ, s ∈ Metric.ball t ((k : ℝ) + 1)⁻¹ ∩
        {s : ℝ | ρ s ∈ p.carrier} ∧ s ≠ t := fun k ↦ by
      by_contra hnone; push Not at hnone
      apply ht_not_iso
      refine ⟨htp, ((k : ℝ) + 1)⁻¹, by positivity, ?_⟩
      ext s; simp only [mem_inter_iff, mem_singleton_iff]
      exact ⟨fun hs ↦ hnone s hs,
        fun hs ↦ by rcases hs with rfl; exact ⟨Metric.mem_ball_self (by positivity), htp⟩⟩
    choose t_seq ht_mem ht_ne using hex_seq
    have ht_lim : Tendsto t_seq atTop (𝓝[≠] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (Metric.mem_ball.1 (ht_mem k).1).le)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))),
        .of_forall ht_ne⟩
    let V := p.τ.openProj '' p.cellSet
    let Ψ := p.hcell.exists_param.2.choose
    have hVo : IsOpen V := p.hcell.exists_param.1
    obtain ⟨_, hΨ_cd, hΨ_in, hΨ_inv⟩ := p.hcell.exists_param.2.choose_spec
    let u := p.τ.openProj ∘ ρ
    have hu_diff : DifferentiableAt ℝ u t :=
      (p.τ.contDiff_openProj.differentiable (by simp) (ρ t)).comp t hρt
    have hu_in : ∀ s : ℝ, ρ s ∈ p.carrier → Ψ (u s) = ρ s ∧ u s ∈ V := fun s hs ↦
      ⟨hΨ_inv (ρ s) (p.hsub hs), ⟨ρ s, p.hsub hs, rfl⟩⟩
    have hΨ_diff : HasFDerivAt Ψ (fderiv ℝ Ψ (u t)) (u t) :=
      ((hΨ_cd.contDiffAt (hVo.mem_nhds (hu_in t htp).2)).differentiableAt one_ne_zero).hasFDerivAt
    have hΨu_diff : HasDerivAt (Ψ ∘ u) (fderiv ℝ Ψ (u t) (deriv u t)) t :=
      hΨ_diff.comp_hasDerivAt t hu_diff.hasDerivAt
    have hρ_slope := (hasDerivAt_iff_tendsto_slope.1 hρt.hasDerivAt).comp ht_lim
    have hΨu_slope : Tendsto (slope ρ t ∘ t_seq) atTop (𝓝 (fderiv ℝ Ψ (u t) (deriv u t))) :=
      ((hasDerivAt_iff_tendsto_slope.1 hΨu_diff).comp ht_lim).congr fun k ↦ by
        simp only [Function.comp_apply, slope, (hu_in (t_seq k) (ht_mem k).2).1, (hu_in t htp).1]
    have hderiv_ρ_eq : deriv ρ t = fderiv ℝ Ψ (u t) (deriv u t) :=
      tendsto_nhds_unique hρ_slope hΨu_slope
    have hfΨ_cd : ContDiffOn ℝ 1 (fun w ↦ f (Ψ w)) V := by
      rcases p.hfun with ⟨_, gf, hgf_cd, hgf_eq⟩
      exact hgf_cd.congr fun w hw ↦ by
        have h1 := hΨ_in w hw; change f (Ψ w) = gf w; rw [hgf_eq _ h1.1, h1.2]
    have hfΨ_diff : HasFDerivAt (fun w ↦ f (Ψ w)) (fderiv ℝ (fun w ↦ f (Ψ w)) (u t)) (u t) :=
      ((hfΨ_cd.contDiffAt (hVo.mem_nhds (hu_in t htp).2)).differentiableAt one_ne_zero).hasFDerivAt
    have hfΨu_diff : HasDerivAt (fun s ↦ f (Ψ (u s)))
        (fderiv ℝ (fun w ↦ f (Ψ w)) (u t) (deriv u t)) t :=
      hfΨ_diff.comp_hasDerivAt t hu_diff.hasDerivAt
    have hfρ_slope := (hasDerivAt_iff_tendsto_slope.1 hfρt.hasDerivAt).comp ht_lim
    have hfΨu_slope : Tendsto (slope (f ∘ ρ) t ∘ t_seq) atTop
        (𝓝 (fderiv ℝ (fun w ↦ f (Ψ w)) (u t) (deriv u t))) :=
      ((hasDerivAt_iff_tendsto_slope.1 hfΨu_diff).comp ht_lim).congr fun k ↦ by
        simp only [Function.comp_apply, slope, (hu_in (t_seq k) (ht_mem k).2).1, (hu_in t htp).1]
    have hderiv_fρ_eq : deriv (f ∘ ρ) t = fderiv ℝ (fun w ↦ f (Ψ w)) (u t) (deriv u t) :=
      tendsto_nhds_unique hfρ_slope hfΨu_slope
    have hcl_mem : clmToPi L ∈ clarkeGrad f (ρ t) := by
      rw [mem_clarkeGrad_iff, piToCLM_clmToPi]; exact hL
    have hcov_avoid := clarkeGrad_subset_convexHull_avoid hW_null hf_lip (ρ t) hcl_mem
    have haff : ∀ g ∈ bouligandGradAvoid f W (ρ t), piToCLM g (deriv ρ t) = deriv (f ∘ ρ) t := by
      intro g hg
      rw [hderiv_ρ_eq, hderiv_fρ_eq, piToCLM_apply]
      have hdu : deriv u t = ∑ i : Fin p.τ.dim, deriv u t i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdu, map_sum]
      conv_rhs => rw [hdu, map_sum]
      simp only [map_smul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpd_Ψ : ∀ k : Fin n, fderiv ℝ Ψ (u t) (Pi.single i (1 : ℝ)) k =
          Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (u t) := fun k ↦ by
        have hΨ_k_cd : ContDiffOn ℝ 1 (fun w ↦ Ψ w k) V :=
          ((Real.OMinimalStructure.contDiff_coord k).of_le le_top).contDiffOn.comp
            hΨ_cd (mapsTo_univ _ _)
        have h1 : fderiv ℝ (fun w ↦ Ψ w k) (u t) (Pi.single i (1 : ℝ)) =
            fderiv ℝ Ψ (u t) (Pi.single i (1 : ℝ)) k := by
          have hproj :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt.comp
              (u t) hΨ_diff
          exact congrFun (congrArg DFunLike.coe hproj.fderiv) (Pi.single i 1)
        rw [← h1]
        exact partialDeriv_eq_fderiv_single hVo hΨ_k_cd (hu_in t htp).2 i
      have hpd_fΨ : fderiv ℝ (fun w ↦ f (Ψ w)) (u t) (Pi.single i (1 : ℝ)) =
          Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) (u t) :=
        partialDeriv_eq_fderiv_single hVo hfΨ_cd (hu_in t htp).2 i
      simp_rw [hpd_Ψ, hpd_fΨ]
      have hc := p.hcompat (ρ t) htp g hg i
      calc
        ∑ k : Fin n, g k *
            (deriv u t i * Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (u t)) =
            deriv u t i * ∑ k : Fin n, g k *
              Real.OMinimalStructure.partialDeriv i (fun w ↦ Ψ w k) (u t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = deriv u t i * Real.OMinimalStructure.partialDeriv i (fun w ↦ f (Ψ w)) (u t) :=
          congrArg (deriv u t i * ·) hc
    have hconv : convexHull ℝ (bouligandGradAvoid f W (ρ t)) ⊆
        {g : Fin n → ℝ | piToCLM g (deriv ρ t) = deriv (f ∘ ρ) t} :=
      convexHull_min haff fun g₁ hg₁ g₂ hg₂ a b _ _ hab ↦ by
        simp only [mem_ofPred_eq, piToCLM_apply, add_dotProduct, smul_dotProduct,
          smul_eq_mul] at hg₁ hg₂ ⊢
        linear_combination a * hg₁ + b * hg₂ + deriv (f ∘ ρ) t * hab
    have hres := hconv hcov_avoid
    simp only [mem_ofPred_eq, piToCLM_clmToPi] at hres
    exact hres.symm

end MainTheorems

end Optimization
