module

public import PaperLib.Dynamics.TakensEmbedding.Basic
public import PaperLib.Dynamics.TakensEmbedding.PeriodicOrbit
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

import PaperLib.Dynamics.TakensEmbedding.LinearAlgebra
import PaperLib.Dynamics.TakensEmbedding.LocalPerturbation
import PaperLib.Dynamics.TakensEmbedding.Openness
import PaperLib.Dynamics.TakensEmbedding.Sard
import PaperLib.Geometry.Manifold.ImmersionOpenness
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Separation.Regular

/-!
# Density of Delay-Coordinate Smooth Embeddings Near Immersions

Given a compact Hausdorff smooth manifold $M$ of dimension $d = \dim_{\mathbb{R}} E$ and a $C^2$
diffeomorphism $\varphi \colon M \to M$ whose periodic points of period at most $4d$ are
elementary, any $C^2$ observable $g_0 \colon M \to \mathbb{R}$ whose $(2d+1)$-step
delay-coordinate map is a $C^2$ immersion can be approximated arbitrarily closely in the weak
Whitney $C^2$ topology by an observable $g$ whose $(2d+1)$-step delay-coordinate map is a $C^2$
smooth embedding.

All results are proved unconditionally under standard Lean axioms, accompanying
(`\label{sec:takens-embedding-density}`).

## Main declarations

* `Dynamics.exists_isSmoothEmbedding_delayCoordinateMap_near_of_isImmersion`: density of $C^2$
  observables yielding a $(2d+1)$-step delay-coordinate smooth embedding near any observable whose
  delay-coordinate map is already a $C^2$ immersion, for a fixed $C^2$ diffeomorphism with
  elementary periodic points of period at most $4d$.
-/

public section

open Function Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace Dynamics

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem exists_pairwise_disjoint_open_nhds [T2Space M] {ι : Type*} [Finite ι]
    {p : ι → M} (hp : Injective p) :
    ∃ W : ι → Set M, (∀ i, IsOpen (W i)) ∧ (∀ i, p i ∈ W i) ∧ Pairwise (Disjoint on W) := by
  classical
  have hsep : ∀ i j : ι, i ≠ j →
      ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ p i ∈ U ∧ p j ∈ V ∧ Disjoint U V :=
    fun i j hij ↦ t2_separation (hp.ne hij)
  choose U V hUo hVo hUi hVj hUV using hsep
  refine ⟨fun i ↦ ⋂ (j : ι) (hij : i ≠ j), U i j hij ∩ V j i hij.symm, ?_, ?_, ?_⟩
  · intro i
    refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun hij ↦ ?_
    exact (hUo i j hij).inter (hVo j i hij.symm)
  · intro i
    simp only [mem_iInter, mem_inter_iff]
    intro j hij
    exact ⟨hUi i j hij, hVj j i hij.symm⟩
  · intro i j hij
    exact (hUV i j hij).mono
      (fun z hz ↦ (mem_iInter₂.mp hz j hij).1)
      (fun z hz ↦ (mem_iInter₂.mp hz i hij.symm).2)

private theorem exists_pairwise_disjoint_open_nhds_and_disjoint_open [T2Space M]
    {ι κ : Type*} [Finite ι] [Finite κ] {p : ι → M} {q : κ → M}
    (hp : Injective p) (hdisj : ∀ i k, p i ≠ q k) :
    ∃ (W : ι → Set M) (Wy : Set M),
      (∀ i, IsOpen (W i)) ∧ IsOpen Wy ∧
      (∀ i, p i ∈ W i) ∧ (∀ k, q k ∈ Wy) ∧
      Pairwise (Disjoint on W) ∧ (∀ i, Disjoint (W i) Wy) := by
  obtain ⟨W₀, hW₀o, hW₀m, hW₀d⟩ := exists_pairwise_disjoint_open_nhds hp
  choose U V hUo hVo hUi hVk hUV using fun i k ↦ t2_separation (hdisj i k)
  let W : ι → Set M := fun i ↦ W₀ i ∩ ⋂ k : κ, U i k
  let Wy : Set M := ⋃ k : κ, ⋂ i : ι, V i k
  refine ⟨W, Wy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hW₀o i).inter (isOpen_iInter_of_finite fun k ↦ hUo i k)
  · exact isOpen_iUnion fun k ↦ isOpen_iInter_of_finite fun i ↦ hVo i k
  · intro i
    exact ⟨hW₀m i, mem_iInter.mpr fun k ↦ hUi i k⟩
  · intro k
    exact mem_iUnion.mpr ⟨k, mem_iInter.mpr fun i ↦ hVk i k⟩
  · intro i j hij
    exact (hW₀d hij).mono inter_subset_left inter_subset_left
  · intro i
    rw [Set.disjoint_left]
    intro z hzW hzWy
    obtain ⟨k, hzk⟩ := mem_iUnion.mp hzWy
    exact (hUV i k).le_bot ⟨mem_iInter.mp hzW.2 k, mem_iInter.mp hzk i⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem exists_compact_nhd_subset_chart_and_maps [CompactSpace M] [T2Space M]
    {ι : Type*} [Finite ι] (x : M) {f : ι → M → M} (hf : ∀ i, Continuous (f i))
    {W : ι → Set M} (hW : ∀ i, IsOpen (W i)) (hxW : ∀ i, f i x ∈ W i) :
    ∃ A : Set M, IsCompact A ∧ x ∈ interior A ∧
      A ⊆ (extChartAt 𝓘(ℝ, E) x).source ∧ ∀ i, f i '' A ⊆ W i := by
  let U : Set M := (extChartAt 𝓘(ℝ, E) x).source ∩ ⋂ i : ι, f i ⁻¹' W i
  have hUo : IsOpen U :=
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).inter
      (isOpen_iInter_of_finite fun i ↦ (hW i).preimage (hf i))
  have hxU : x ∈ U := ⟨mem_extChartAt_source x, mem_iInter.mpr hxW⟩
  obtain ⟨A, hAc, hxA, hAU⟩ := exists_compact_subset hUo hxU
  refine ⟨A, hAc, hxA, hAU.trans inter_subset_left, fun i ↦ ?_⟩
  intro y hy
  obtain ⟨z, hzA, rfl⟩ := hy
  exact mem_iInter.mp (hAU hzA).2 i

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem contMDiffMap_add_sum_smul_apply {ι : Type*} [Fintype ι]
    (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (ψ : ι → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (a : ι → ℝ) (z : M) :
    (g + ∑ i : ι, a i • ψ i) z = g z + ∑ i : ι, a i * ψ i z := by
  change g z + (∑ i : ι, a i • ψ i) z = g z + ∑ i : ι, a i * ψ i z
  congr 1
  classical
  have hsum : ∀ s : Finset ι,
      (∑ i ∈ s, a i • ψ i : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) z = ∑ i ∈ s, a i * ψ i z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      change (a j • ψ j) z + (∑ i ∈ s, a i • ψ i : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) z = _
      rw [ih]
      rfl
  exact hsum Finset.univ

private theorem exists_injOn_finite_near [T2Space M]
    {S : Set M} (hS : S.Finite) (g₀ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {U : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hU : IsOpen U) (hg₀ : g₀ ∈ U) :
    ∃ g ∈ U, InjOn g S := by
  classical
  suffices hfin : ∀ F : Finset M, ∃ g ∈ U, InjOn g (F : Set M) by
    obtain ⟨g, hgU, hginj⟩ := hfin hS.toFinset
    refine ⟨g, hgU, ?_⟩
    simpa only [Set.Finite.coe_toFinset] using hginj
  intro F
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨g₀, hg₀, by simp⟩
  | @insert x F hxF ih =>
    obtain ⟨g₁, hg₁U, hg₁inj⟩ := ih
    have hFc : IsOpen (F : Set M)ᶜ := F.finite_toSet.isClosed.isOpen_compl
    have hxFc : ({x} : Set M) ⊆ (F : Set M)ᶜ := by
      intro z hz
      rw [mem_singleton_iff.mp hz]
      exact hxF
    obtain ⟨β, hβ1, hβ0⟩ :=
      exists_contMDiffMap_one_on_compact (E := E) isCompact_singleton hFc hxFc
    let γ : ℝ → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun t ↦ g₁ + ∑ _i : Unit, t • β
    have hγ_cont : Continuous γ :=
      (continuous_linearCombination_contMDiffMap g₁ (fun _ : Unit ↦ β)).comp
        (continuous_pi fun _ ↦ continuous_id)
    have hγ0 : γ 0 = g₁ := by
      simp [γ]
    have hpre : IsOpen (γ ⁻¹' U) := hU.preimage hγ_cont
    have h0pre : (0 : ℝ) ∈ γ ⁻¹' U := by
      rw [mem_preimage, hγ0]
      exact hg₁U
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0pre
    let bad : Set ℝ := (fun y ↦ g₁ y - g₁ x) '' (F : Set M)
    have hbad_fin : bad.Finite := F.finite_toSet.image _
    have hIoo_inf : (Ioo (-δ) δ).Infinite := Ioo_infinite (by linarith)
    obtain ⟨t, htIoo, htbad⟩ := (hIoo_inf.sdiff hbad_fin).nonempty
    have htU : γ t ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact htIoo
    refine ⟨γ t, htU, ?_⟩
    have hγ_val : ∀ z : M, γ t z = g₁ z + t * β z := by
      intro z
      simpa only [γ, Fintype.sum_unique] using
        contMDiffMap_add_sum_smul_apply g₁ (fun _ : Unit ↦ β) (fun _ ↦ t) z
    have hγ_x : γ t x = g₁ x + t := by
      rw [hγ_val, hβ1 x (mem_singleton x), mul_one]
    have hγ_F : ∀ y ∈ F, γ t y = g₁ y := by
      intro y hy
      rw [hγ_val, hβ0 y (by simpa using hy), mul_zero, add_zero]
    intro y₁ hy₁ y₂ hy₂ heq
    rw [Finset.coe_insert, mem_insert_iff] at hy₁ hy₂
    rcases hy₁ with rfl | hy₁ <;> rcases hy₂ with rfl | hy₂
    · rfl
    · exfalso
      rw [hγ_x, hγ_F y₂ hy₂] at heq
      exact htbad ⟨y₂, hy₂, by linarith⟩
    · exfalso
      rw [hγ_F y₁ hy₁, hγ_x] at heq
      exact htbad ⟨y₁, hy₁, by linarith⟩
    · rw [hγ_F y₁ hy₁, hγ_F y₂ hy₂] at heq
      exact hg₁inj hy₁ hy₂ heq

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_chart_delayDiff
    (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (m : ℕ)
    (x y : M) {A B : Set M}
    (hA : A ⊆ (extChartAt 𝓘(ℝ, E) x).source) (hB : B ⊆ (extChartAt 𝓘(ℝ, E) y).source) :
    ∀ pq ∈ (extChartAt 𝓘(ℝ, E) x '' A) ×ˢ (extChartAt 𝓘(ℝ, E) y '' B),
      DifferentiableAt ℝ
        (fun pq : E × E ↦
          delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) y).symm pq.2) -
          delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) x).symm pq.1)) pq := by
  have hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) 2 (delayCoordinateMap m φ g) :=
    contMDiff_delayCoordinateMap φ.contMDiff g.contMDiff
  have hcomp : ∀ (z : M) (w : M), w ∈ (extChartAt 𝓘(ℝ, E) z).source →
      DifferentiableAt ℝ
        (delayCoordinateMap m φ g ∘ (extChartAt 𝓘(ℝ, E) z).symm)
        (extChartAt 𝓘(ℝ, E) z w) := by
    intro z w hw
    have hmem : extChartAt 𝓘(ℝ, E) z w ∈ (chartAt E z).target := by
      simpa [extChartAt_target] using (extChartAt 𝓘(ℝ, E) z).map_source hw
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) z).symm
        (extChartAt 𝓘(ℝ, E) z w) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := z)).contMDiffAt
        ((chartAt E z).open_target.mem_nhds hmem)).of_le (by decide)
    have hcd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) 2
        (delayCoordinateMap m φ g ∘ (extChartAt 𝓘(ℝ, E) z).symm)
        (extChartAt 𝓘(ℝ, E) z w) :=
      (hΦ.contMDiffAt).comp (extChartAt 𝓘(ℝ, E) z w) hsymm
    rw [contMDiffAt_iff_contDiffAt] at hcd
    exact hcd.differentiableAt (by decide)
  rintro ⟨p, q⟩ ⟨⟨u, huA, rfl⟩, ⟨v, hvB, rfl⟩⟩
  have h1 : DifferentiableAt ℝ
      (fun pq : E × E ↦ delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) y).symm pq.2))
      (extChartAt 𝓘(ℝ, E) x u, extChartAt 𝓘(ℝ, E) y v) :=
    DifferentiableAt.comp (g := delayCoordinateMap m φ g ∘ (extChartAt 𝓘(ℝ, E) y).symm)
      (f := Prod.snd) (extChartAt 𝓘(ℝ, E) x u, extChartAt 𝓘(ℝ, E) y v)
      (hcomp y v (hB hvB)) differentiableAt_snd
  have h2 : DifferentiableAt ℝ
      (fun pq : E × E ↦ delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) x).symm pq.1))
      (extChartAt 𝓘(ℝ, E) x u, extChartAt 𝓘(ℝ, E) y v) :=
    DifferentiableAt.comp (g := delayCoordinateMap m φ g ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (f := Prod.fst) (extChartAt 𝓘(ℝ, E) x u, extChartAt 𝓘(ℝ, E) y v)
      (hcomp x u (hA huA)) differentiableAt_fst
  exact h1.sub h2

private theorem finrank_prod_lt_finrank_delay :
    Module.finrank ℝ (E × E) < Module.finrank ℝ (Fin (2 * Module.finrank ℝ E + 1) → ℝ) := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]
  omega

private theorem exists_delay_perturbation_disjoint_orbits [CompactSpace M] [T2Space M]
    (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {x y : M}
    (hxP : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * Module.finrank ℝ E → (φ : M → M)^[q] x ≠ x)
    (hdisj : ∀ j k : Fin (2 * Module.finrank ℝ E + 1),
      (φ : M → M)^[j.1] x ≠ (φ : M → M)^[k.1] y) :
    ∃ A B : Set M, IsCompact A ∧ IsCompact B ∧ x ∈ interior A ∧ y ∈ interior B ∧
      ∀ (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {W : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯},
        IsOpen W → g ∈ W →
        ∃ g' ∈ W, ∀ q ∈ A ×ˢ B,
          delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g' q.1 ≠
          delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g' q.2 := by
  let d := Module.finrank ℝ E
  let m := 2 * d + 1
  have hx_inj : Injective (fun j : Fin m ↦ (φ : M → M)^[j.1] x) :=
    pairwise_ne_iterate_of_not_periodic φ.injective fun q hq1 hqm ↦ hxP q hq1 (by omega)
  obtain ⟨Wx, Wy, hWxo, hWyo, hWxm, hWym, hWxd, hWxy⟩ :=
    exists_pairwise_disjoint_open_nhds_and_disjoint_open hx_inj hdisj
  obtain ⟨A, hAc, hxA, hAs, hAW⟩ := exists_compact_nhd_subset_chart_and_maps (E := E) x
    (f := fun j : Fin m ↦ (φ : M → M)^[j.1])
    (fun j ↦ φ.continuous.iterate j.1) hWxo hWxm
  obtain ⟨B, hBc, hyB, hBs, hBW⟩ := exists_compact_nhd_subset_chart_and_maps (E := E) y
    (f := fun k : Fin m ↦ (φ : M → M)^[k.1])
    (fun k ↦ φ.continuous.iterate k.1) (fun _ ↦ hWyo) hWym
  choose β hβ1 hβ0 using fun j : Fin m ↦
    exists_contMDiffMap_one_on_compact (E := E) (hAc.image (φ.continuous.iterate j.1))
      (hWxo j) (hAW j)
  refine ⟨A, B, hAc, hBc, hxA, hyB, ?_⟩
  intro g W hW hgW
  let γ : (Fin m → ℝ) → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun a ↦ g + ∑ i : Fin m, a i • β i
  have hγ_cont : Continuous γ := continuous_linearCombination_contMDiffMap g β
  have hγ0 : γ 0 = g := by
    simp [γ]
  have h0pre : (0 : Fin m → ℝ) ∈ γ ⁻¹' W := by
    rw [mem_preimage, hγ0]
    exact hgW
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hW.preimage hγ_cont) 0 h0pre
  let F : E × E → (Fin m → ℝ) := fun pq ↦
    delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) y).symm pq.2) -
    delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) x).symm pq.1)
  let U_AB : Set (E × E) := (extChartAt 𝓘(ℝ, E) x '' A) ×ˢ (extChartAt 𝓘(ℝ, E) y '' B)
  have hF_diff : ∀ pq ∈ U_AB, DifferentiableAt ℝ F pq :=
    differentiableAt_chart_delayDiff φ g m x y hAs hBs
  obtain ⟨a, ha_norm, ha_not⟩ :=
    exists_notMem_image_of_finrank_lt (finrank_prod_lt_finrank_delay (E := E)) hF_diff hδ
  have haW : γ a ∈ W := by
    apply hball
    simpa [Metric.mem_ball, dist_zero_right] using ha_norm
  refine ⟨γ a, haW, ?_⟩
  rintro ⟨u, v⟩ ⟨huA, hvB⟩ heq
  apply ha_not
  refine ⟨(extChartAt 𝓘(ℝ, E) x u, extChartAt 𝓘(ℝ, E) y v),
    ⟨⟨u, huA, rfl⟩, ⟨v, hvB, rfl⟩⟩, ?_⟩
  ext j
  have hcoord := congrFun heq j
  simp only [delayCoordinateMap_apply] at hcoord
  have hu_eval : γ a ((φ : M → M)^[j.1] u) = g ((φ : M → M)^[j.1] u) + a j := by
    rw [contMDiffMap_add_sum_smul_apply]
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [hβ1 j _ ⟨u, huA, rfl⟩, mul_one]
    · intro i _ hij
      have hnot : (φ : M → M)^[j.1] u ∉ Wx i := fun hi ↦
        (hWxd hij).le_bot ⟨hi, hAW j ⟨u, huA, rfl⟩⟩
      rw [hβ0 i _ hnot, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hv_eval : γ a ((φ : M → M)^[j.1] v) = g ((φ : M → M)^[j.1] v) := by
    rw [contMDiffMap_add_sum_smul_apply]
    have hzero : ∑ i : Fin m, a i * β i ((φ : M → M)^[j.1] v) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : (φ : M → M)^[j.1] v ∉ Wx i := fun hi ↦
        (hWxy i).le_bot ⟨hi, hBW j ⟨v, hvB, rfl⟩⟩
      rw [hβ0 i _ hnot, mul_zero]
    rw [hzero, add_zero]
  rw [hu_eval, hv_eval] at hcoord
  change delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) y).symm (extChartAt 𝓘(ℝ, E) y v)) j -
      delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x u)) j = a j
  rw [(extChartAt 𝓘(ℝ, E) x).left_inv (hAs huA), (extChartAt 𝓘(ℝ, E) y).left_inv (hBs hvB)]
  simp only [delayCoordinateMap_apply]
  linarith

private theorem exists_delay_perturbation_same_orbit [CompactSpace M] [T2Space M]
    (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {x y : M}
    (hxP : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * Module.finrank ℝ E → (φ : M → M)^[q] x ≠ x)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * Module.finrank ℝ E)
    (hyx : y = (φ : M → M)^[r] x) :
    ∃ A B : Set M, IsCompact A ∧ IsCompact B ∧ x ∈ interior A ∧ y ∈ interior B ∧
      ∀ (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {W : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯},
        IsOpen W → g ∈ W →
        ∃ g' ∈ W, ∀ q ∈ A ×ˢ B,
          delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g' q.1 ≠
          delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g' q.2 := by
  let d := Module.finrank ℝ E
  let m := 2 * d + 1
  have hx_inj : Injective (fun t : Fin (m + r) ↦ (φ : M → M)^[t.1] x) := by
    have h0 := pairwise_ne_iterate_of_not_periodic (m := 2 * d + r) φ.injective
      fun q hq1 hqm ↦ hxP q hq1 (by omega)
    intro t₁ t₂ hEq
    have hfin : (⟨t₁.1, by omega⟩ : Fin (2 * d + r + 1)) = ⟨t₂.1, by omega⟩ := h0 hEq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  obtain ⟨Wt, hWto, hWtm, hWtd⟩ := exists_pairwise_disjoint_open_nhds hx_inj
  obtain ⟨A, hAc, hxA, hAs, hAW⟩ := exists_compact_nhd_subset_chart_and_maps (E := E) x
    (f := fun j : Fin m ↦ (φ : M → M)^[j.1])
    (fun j ↦ φ.continuous.iterate j.1)
    (W := fun j : Fin m ↦ Wt ⟨j.1, by omega⟩)
    (fun j ↦ hWto ⟨j.1, by omega⟩)
    (fun j ↦ hWtm ⟨j.1, by omega⟩)
  have hy_mem : ∀ j : Fin m, (φ : M → M)^[j.1] y ∈ Wt ⟨j.1 + r, by omega⟩ := by
    intro j
    rw [hyx, ← iterate_add_apply]
    exact hWtm ⟨j.1 + r, by omega⟩
  obtain ⟨B, hBc, hyB, hBs, hBW⟩ := exists_compact_nhd_subset_chart_and_maps (E := E) y
    (f := fun j : Fin m ↦ (φ : M → M)^[j.1])
    (fun j ↦ φ.continuous.iterate j.1)
    (W := fun j : Fin m ↦ Wt ⟨j.1 + r, by omega⟩)
    (fun j ↦ hWto ⟨j.1 + r, by omega⟩) hy_mem
  let Kt : Fin (m + r) → Set M := fun t ↦
    (if h : t.1 < m then (φ : M → M)^[t.1] '' A else ∅) ∪
    (if h : r ≤ t.1 then (φ : M → M)^[t.1 - r] '' B else ∅)
  have hKtc : ∀ t : Fin (m + r), IsCompact (Kt t) := by
    intro t
    refine IsCompact.union ?_ ?_
    · split_ifs
      · exact hAc.image (φ.continuous.iterate t.1)
      · exact isCompact_empty
    · split_ifs
      · exact hBc.image (φ.continuous.iterate (t.1 - r))
      · exact isCompact_empty
  have hKtW : ∀ t : Fin (m + r), Kt t ⊆ Wt t := by
    intro t z hz
    rcases hz with hzA | hzB
    · split_ifs at hzA with htm
      · exact hAW ⟨t.1, htm⟩ hzA
      · exact hzA.elim
    · split_ifs at hzB with hrt
      · have hsub : t.1 - r < m := by omega
        have hmem := hBW ⟨t.1 - r, hsub⟩ hzB
        have heq : (⟨t.1 - r + r, by omega⟩ : Fin (m + r)) = t := Fin.ext (by dsimp; omega)
        rwa [heq] at hmem
      · exact hzB.elim
  choose β hβ1 hβ0 using fun t : Fin (m + r) ↦
    exists_contMDiffMap_one_on_compact (E := E) (hKtc t) (hWto t) (hKtW t)
  obtain ⟨R, hR⟩ := exists_rightInverse_shiftDiff m r hr1
  refine ⟨A, B, hAc, hBc, hxA, hyB, ?_⟩
  intro g W hW hgW
  let γ : (Fin m → ℝ) → C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun b ↦ g + ∑ t : Fin (m + r), R b t • β t
  have hγ_cont : Continuous γ :=
    (continuous_linearCombination_contMDiffMap g β).comp R.continuous_of_finiteDimensional
  have hγ0 : γ 0 = g := by
    simp [γ]
  have h0pre : (0 : Fin m → ℝ) ∈ γ ⁻¹' W := by
    rw [mem_preimage, hγ0]
    exact hgW
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hW.preimage hγ_cont) 0 h0pre
  let F : E × E → (Fin m → ℝ) := fun pq ↦
    delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) y).symm pq.2) -
    delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) x).symm pq.1)
  let U_AB : Set (E × E) := (extChartAt 𝓘(ℝ, E) x '' A) ×ˢ (extChartAt 𝓘(ℝ, E) y '' B)
  have hF_diff : ∀ pq ∈ U_AB, DifferentiableAt ℝ F pq :=
    differentiableAt_chart_delayDiff φ g m x y hAs hBs
  obtain ⟨b, hb_norm, hb_not⟩ :=
    exists_notMem_image_of_finrank_lt (finrank_prod_lt_finrank_delay (E := E)) hF_diff hδ
  have hbW : γ b ∈ W := by
    apply hball
    simpa [Metric.mem_ball, dist_zero_right] using hb_norm
  refine ⟨γ b, hbW, ?_⟩
  rintro ⟨u, v⟩ ⟨huA, hvB⟩ heq
  apply hb_not
  refine ⟨(extChartAt 𝓘(ℝ, E) x u, extChartAt 𝓘(ℝ, E) y v),
    ⟨⟨u, huA, rfl⟩, ⟨v, hvB, rfl⟩⟩, ?_⟩
  ext j
  have hcoord := congrFun heq j
  simp only [delayCoordinateMap_apply] at hcoord
  let t₁ : Fin (m + r) := ⟨j.1, by omega⟩
  let t₂ : Fin (m + r) := ⟨j.1 + r, by omega⟩
  have hu_mem_K : (φ : M → M)^[j.1] u ∈ Kt t₁ := by
    left
    have hlt : t₁.1 < m := j.2
    split_ifs
    exact ⟨u, huA, rfl⟩
  have hv_mem_K : (φ : M → M)^[j.1] v ∈ Kt t₂ := by
    right
    have hge : r ≤ t₂.1 := by dsimp only [t₂]; omega
    split_ifs
    have hsub : t₂.1 - r = j.1 := by dsimp only [t₂]; omega
    rw [hsub]
    exact ⟨v, hvB, rfl⟩
  have hu_eval : γ b ((φ : M → M)^[j.1] u) = g ((φ : M → M)^[j.1] u) + R b t₁ := by
    rw [contMDiffMap_add_sum_smul_apply]
    congr 1
    rw [Finset.sum_eq_single t₁]
    · rw [hβ1 t₁ _ hu_mem_K, mul_one]
    · intro t _ hne
      have hnot : (φ : M → M)^[j.1] u ∉ Wt t := fun ht ↦
        (hWtd hne).le_bot ⟨ht, hKtW t₁ hu_mem_K⟩
      rw [hβ0 t _ hnot, mul_zero]
    · intro ht
      exact (ht (Finset.mem_univ t₁)).elim
  have hv_eval : γ b ((φ : M → M)^[j.1] v) = g ((φ : M → M)^[j.1] v) + R b t₂ := by
    rw [contMDiffMap_add_sum_smul_apply]
    congr 1
    rw [Finset.sum_eq_single t₂]
    · rw [hβ1 t₂ _ hv_mem_K, mul_one]
    · intro t _ hne
      have hnot : (φ : M → M)^[j.1] v ∉ Wt t := fun ht ↦
        (hWtd hne).le_bot ⟨ht, hKtW t₂ hv_mem_K⟩
      rw [hβ0 t _ hnot, mul_zero]
    · intro ht
      exact (ht (Finset.mem_univ t₂)).elim
  rw [hu_eval, hv_eval] at hcoord
  have hshift := hR b j
  change delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) y).symm (extChartAt 𝓘(ℝ, E) y v)) j -
      delayCoordinateMap m φ g ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x u)) j = b j
  rw [(extChartAt 𝓘(ℝ, E) x).left_inv (hAs huA), (extChartAt 𝓘(ℝ, E) y).left_inv (hBs hvB)]
  simp only [delayCoordinateMap_apply]
  linarith

private theorem exists_local_pair_separation_nhd [CompactSpace M] [T2Space M]
    (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {x y : M} (hxy : x ≠ y)
    (hnotP : ¬ ((∃ p : ℕ, 1 ≤ p ∧ p ≤ 4 * Module.finrank ℝ E ∧ (φ : M → M)^[p] x = x) ∧
                (∃ p : ℕ, 1 ≤ p ∧ p ≤ 4 * Module.finrank ℝ E ∧ (φ : M → M)^[p] y = y))) :
    ∃ A B : Set M, IsCompact A ∧ IsCompact B ∧ x ∈ interior A ∧ y ∈ interior B ∧
      ∀ (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {W : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯},
        IsOpen W → g ∈ W →
        ∃ g' ∈ W, ∀ q ∈ A ×ˢ B,
          delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g' q.1 ≠
          delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g' q.2 := by
  let d := Module.finrank ℝ E
  let m := 2 * d + 1
  have hsymm : ∀ {u v : M},
      (∃ A B : Set M, IsCompact A ∧ IsCompact B ∧ v ∈ interior A ∧ u ∈ interior B ∧
        ∀ (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {W : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯},
          IsOpen W → g ∈ W →
          ∃ g' ∈ W, ∀ q ∈ A ×ˢ B,
            delayCoordinateMap m φ g' q.1 ≠ delayCoordinateMap m φ g' q.2) →
      (∃ A B : Set M, IsCompact A ∧ IsCompact B ∧ u ∈ interior A ∧ v ∈ interior B ∧
        ∀ (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {W : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯},
          IsOpen W → g ∈ W →
          ∃ g' ∈ W, ∀ q ∈ A ×ˢ B,
            delayCoordinateMap m φ g' q.1 ≠ delayCoordinateMap m φ g' q.2) := by
    intro u v ⟨A, B, hAc, hBc, hvA, huB, hsep⟩
    refine ⟨B, A, hBc, hAc, huB, hvA, fun g W hW hgW ↦ ?_⟩
    obtain ⟨g', hg'W, hg'sep⟩ := hsep g hW hgW
    exact ⟨g', hg'W, fun ⟨p, q⟩ ⟨hp, hq⟩ hEq ↦ hg'sep (q, p) ⟨hq, hp⟩ hEq.symm⟩
  by_cases hdisj : ∀ j k : Fin m, (φ : M → M)^[j.1] x ≠ (φ : M → M)^[k.1] y
  · by_cases hxP : ∃ p : ℕ, 1 ≤ p ∧ p ≤ 4 * d ∧ (φ : M → M)^[p] x = x
    · have hyP : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * d → (φ : M → M)^[q] y ≠ y := by
        intro q hq1 hqd hEq
        exact hnotP ⟨hxP, ⟨q, hq1, hqd, hEq⟩⟩
      exact hsymm (exists_delay_perturbation_disjoint_orbits φ hyP fun j k ↦ (hdisj k j).symm)
    · have hxP' : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * d → (φ : M → M)^[q] x ≠ x := by
        intro q hq1 hqd hEq
        exact hxP ⟨q, hq1, hqd, hEq⟩
      exact exists_delay_perturbation_disjoint_orbits φ hxP' hdisj
  · push Not at hdisj
    obtain ⟨j₀, k₀, hjk⟩ := hdisj
    have hφ_inj : Injective (φ : M → M) := φ.injective
    have hne : j₀.1 ≠ k₀.1 := by
      intro hEq
      rw [hEq] at hjk
      exact hxy ((hφ_inj.iterate k₀.1) hjk)
    have hper_iff : ∀ {u v : M} {r : ℕ}, v = (φ : M → M)^[r] u →
        ((∃ p : ℕ, 1 ≤ p ∧ p ≤ 4 * d ∧ (φ : M → M)^[p] u = u) ↔
         (∃ p : ℕ, 1 ≤ p ∧ p ≤ 4 * d ∧ (φ : M → M)^[p] v = v)) := by
      intro u v r hvu
      subst hvu
      constructor
      · rintro ⟨p, hp1, hpd, hpu⟩
        refine ⟨p, hp1, hpd, ?_⟩
        rw [← iterate_add_apply, add_comm, iterate_add_apply, hpu]
      · rintro ⟨p, hp1, hpd, hpu⟩
        refine ⟨p, hp1, hpd, ?_⟩
        apply hφ_inj.iterate r
        rw [← iterate_add_apply, add_comm, iterate_add_apply]
        exact hpu
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let r := k₀.1 - j₀.1
      have hxr : x = (φ : M → M)^[r] y := by
        apply hφ_inj.iterate j₀.1
        rw [← iterate_add_apply]
        have hadd : j₀.1 + r = k₀.1 := by omega
        rw [hadd]
        exact hjk
      have hyP : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * d → (φ : M → M)^[q] y ≠ y := by
        intro q hq1 hqd hEq
        have hy : ∃ p : ℕ, 1 ≤ p ∧ p ≤ 4 * d ∧ (φ : M → M)^[p] y = y := ⟨q, hq1, hqd, hEq⟩
        exact hnotP ⟨(hper_iff hxr).mp hy, hy⟩
      exact hsymm (exists_delay_perturbation_same_orbit φ hyP (by omega) (by omega) hxr)
    · let r := j₀.1 - k₀.1
      have hyr : y = (φ : M → M)^[r] x := by
        apply hφ_inj.iterate k₀.1
        rw [← iterate_add_apply]
        have hadd : k₀.1 + r = j₀.1 := by omega
        rw [hadd]
        exact hjk.symm
      have hxP : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * d → (φ : M → M)^[q] x ≠ x := by
        intro q hq1 hqd hEq
        have hx : ∃ p : ℕ, 1 ≤ p ∧ p ≤ 4 * d ∧ (φ : M → M)^[p] x = x := ⟨q, hq1, hqd, hEq⟩
        exact hnotP ⟨hx, (hper_iff hyr).mp hx⟩
      exact exists_delay_perturbation_same_orbit φ hxP (by omega) (by omega) hyr

private theorem exists_isSmoothEmbedding_delayCoordinateMap_of_finrank_zero
    [CompactSpace M] [T2Space M]
    (hd : Module.finrank ℝ E = 0)
    {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    {g₀ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (himm : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin (2 * Module.finrank ℝ E + 1) → ℝ) 2
      (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g₀))
    {U : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hU : IsOpen U) (hg₀ : g₀ ∈ U) :
    ∃ g ∈ U, Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin (2 * Module.finrank ℝ E + 1) → ℝ) 2
      (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g) := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hd
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsrc : (extChartAt 𝓘(ℝ, E) x).source = {x} := by
      ext y
      constructor
      · intro hy
        have heq : extChartAt 𝓘(ℝ, E) x y = extChartAt 𝓘(ℝ, E) x x := Subsingleton.elim _ _
        exact (extChartAt 𝓘(ℝ, E) x).injOn hy (mem_extChartAt_source x) heq
      · rintro rfl
        exact mem_extChartAt_source _
    rw [← hsrc]
    exact isOpen_extChartAt_source x
  have : Finite M := finite_of_compact_of_discrete
  let m := 2 * Module.finrank ℝ E + 1
  let U₁ : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    U ∩ {g | Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) 2 (delayCoordinateMap m φ g)}
  have hU₁ : IsOpen U₁ :=
    hU.inter (isOpen_setOf_isImmersion_delayCoordinateMap_fixed (by decide) m φ)
  obtain ⟨g, ⟨hgU, hg_imm⟩, hginj⟩ :=
    exists_injOn_finite_near (E := E) Set.finite_univ g₀ hU₁ ⟨hg₀, himm⟩
  refine ⟨g, hgU, hg_imm, ?_⟩
  have hdelay_inj : Injective (delayCoordinateMap m φ g) := by
    intro x y hxy
    have h0 : g x = g y := by
      simpa only [delayCoordinateMap_apply, Fin.val_mk, iterate_zero, id_eq] using
        congrFun hxy ⟨0, by omega⟩
    exact hginj (mem_univ x) (mem_univ y) h0
  have hcont : Continuous (delayCoordinateMap m φ g) :=
    (contMDiff_delayCoordinateMap φ.contMDiff g.contMDiff).continuous
  exact (hcont.isClosedEmbedding hdelay_inj).isEmbedding

end Helpers

/-- **Density of delay-coordinate smooth embeddings near immersions.** On a compact Hausdorff
smooth manifold $M$ modelled on a finite-dimensional real normed space $E$ of dimension
$d = \dim_{\mathbb{R}} E$, let $\varphi \colon M \to M$ be a $C^2$ diffeomorphism whose periodic
points of period at most $4d$ are elementary. If $g_0 \in C^2(M, \mathbb{R})$ has a
$(2d+1)$-step delay-coordinate map that is a $C^2$ immersion, then every weak Whitney $C^2$
open neighborhood $U$ of $g_0$ contains an observable $g \in U$ whose $(2d+1)$-step
delay-coordinate map is a $C^2$ smooth embedding. -/
theorem exists_isSmoothEmbedding_delayCoordinateMap_near_of_isImmersion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ : HasElementaryPeriodicPoints (4 * Module.finrank ℝ E) φ)
    {g₀ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (himm : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin (2 * Module.finrank ℝ E + 1) → ℝ) 2
      (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g₀))
    {U : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hU : IsOpen U) (hg₀ : g₀ ∈ U) :
    ∃ g ∈ U, Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Fin (2 * Module.finrank ℝ E + 1) → ℝ) 2
      (delayCoordinateMap (2 * Module.finrank ℝ E + 1) φ g) := by
  let d := Module.finrank ℝ E
  let m := 2 * d + 1
  by_cases hd : d = 0
  · exact exists_isSmoothEmbedding_delayCoordinateMap_of_finrank_zero hd himm hU hg₀
  -- Step 1: Uniform local injectivity near the diagonal.
  let f₀ : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, Fin m → ℝ), Fin m → ℝ⟯ :=
    delayCoordinateContMDiffMap m φ.toContMDiffMap g₀
  obtain ⟨C, hCo, hCcov, U_loc_f, hU_loc_f, hCinj⟩ :=
    ContMDiffMap.exists_finite_cover_uniform_injOn_of_isImmersion f₀ himm (by decide)
  obtain ⟨V_loc_f, hV_loc_sub, hV_loc_open, hf₀V⟩ := mem_nhds_iff.mp hU_loc_f
  let U_loc : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    (fun g ↦ delayCoordinateContMDiffMap m φ.toContMDiffMap g) ⁻¹' V_loc_f
  have hU_loc_open : IsOpen U_loc :=
    hV_loc_open.preimage (continuous_delayCoordinateContMDiffMap_of_fixed m φ)
  let U₁ : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    U ∩ U_loc ∩ {g | Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) 2 (delayCoordinateMap m φ g)}
  have hU₁_open : IsOpen U₁ :=
    (hU.inter hU_loc_open).inter
      (isOpen_setOf_isImmersion_delayCoordinateMap_fixed (by decide) m φ)
  have hg₀U₁ : g₀ ∈ U₁ := ⟨⟨hg₀, hf₀V⟩, himm⟩
  let Δ_open : Set (M × M) := ⋃ V ∈ C, V ×ˢ V
  have hΔ_open : IsOpen Δ_open := isOpen_biUnion fun V hV ↦ (hCo V hV).prod (hCo V hV)
  let K_off : Set (M × M) := Δ_openᶜ
  have hK_off_compact : IsCompact K_off := hΔ_open.isClosed_compl.isCompact
  have hK_off_ne : ∀ q ∈ K_off, q.1 ≠ q.2 := by
    rintro ⟨x, y⟩ hq hxy
    dsimp only at hxy
    subst hxy
    have hx : x ∈ ⋃ V ∈ C, V := hCcov.symm ▸ mem_univ x
    obtain ⟨V, hVC, hxV⟩ := mem_iUnion₂.mp hx
    exact hq (mem_iUnion₂.mpr ⟨V, hVC, hxV, hxV⟩)
  -- Step 2: Separate distinct periodic points of period at most 4 * d.
  let P : Set M := {x : M | ∃ p : ℕ, 1 ≤ p ∧ p ≤ 4 * d ∧ (φ : M → M)^[p] x = x}
  have hP_fin : P.Finite := hφ.finite_periodicPoints
  obtain ⟨g₁, hg₁U₁, hg₁inj⟩ := exists_injOn_finite_near (E := E) hP_fin g₀ hU₁_open hg₀U₁
  let V_sep : Set (M × M) :=
    {z : M × M | delayCoordinateMap m φ g₁ z.1 ≠ delayCoordinateMap m φ g₁ z.2}
  have hV_sep_open : IsOpen V_sep :=
    isOpen_ne_fun
      ((contMDiff_delayCoordinateMap φ.contMDiff g₁.contMDiff).continuous.comp continuous_fst)
      ((contMDiff_delayCoordinateMap φ.contMDiff g₁.contMDiff).continuous.comp continuous_snd)
  let F_PP : Set (M × M) := K_off ∩ (P ×ˢ P)
  have hF_PP_closed : IsClosed F_PP :=
    ((hP_fin.prod hP_fin).subset inter_subset_right).isClosed
  have hF_PP_disj : Disjoint F_PP V_sepᶜ := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hqK, hxP, hyP⟩ hnot
    apply hnot
    intro hEq
    have h0 : g₁ x = g₁ y := by
      simpa only [delayCoordinateMap_apply, Fin.val_mk, iterate_zero, id_eq] using
        congrFun hEq ⟨0, by omega⟩
    exact hK_off_ne (x, y) hqK (hg₁inj hxP hyP h0)
  obtain ⟨W_PP, V_PP, hW_PP_open, hV_PP_open, hF_sub, hVc_sub, hdisj_PP⟩ :=
    normal_separation hF_PP_closed hV_sep_open.isClosed_compl hF_PP_disj
  have hcl_sub : closure W_PP ⊆ V_sep := by
    have h1 : closure W_PP ⊆ V_PPᶜ :=
      closure_minimal hdisj_PP.subset_compl_right hV_PP_open.isClosed_compl
    exact h1.trans fun z hz ↦ by
      by_contra hnot
      exact hz (hVc_sub hnot)
  let K_PP : Set (M × M) := K_off ∩ closure W_PP
  have hK_PP_compact : IsCompact K_PP := hK_off_compact.inter_right isClosed_closure
  have hg₁_K_PP : ∀ q ∈ K_PP, delayCoordinateMap m φ g₁ q.1 ≠ delayCoordinateMap m φ g₁ q.2 :=
    fun q hq ↦ hcl_sub hq.2
  let K_rem : Set (M × M) := K_off \ W_PP
  have hK_rem_compact : IsCompact K_rem := hK_off_compact.diff hW_PP_open
  -- Step 3 & 4: Cover K_rem by finitely many locally separable compact rectangles and induct.
  have hbox : ∀ q ∈ K_rem, ∃ A B : Set M,
      IsCompact A ∧ IsCompact B ∧ q.1 ∈ interior A ∧ q.2 ∈ interior B ∧
      ∀ (g : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {W : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯},
        IsOpen W → g ∈ W →
        ∃ g' ∈ W, ∀ p ∈ A ×ˢ B,
          delayCoordinateMap m φ g' p.1 ≠ delayCoordinateMap m φ g' p.2 := by
    intro q hq
    have hq_notP : ¬ (q.1 ∈ P ∧ q.2 ∈ P) := fun hP ↦ hq.2 (hF_sub ⟨hq.1, hP⟩)
    exact exists_local_pair_separation_nhd φ (hK_off_ne q hq.1) hq_notP
  choose A B hAc hBc hAi hBi hABsep using fun (q : K_rem) ↦ hbox q.1 q.2
  have hK_rem_cov : K_rem ⊆ ⋃ q : K_rem, interior (A q) ×ˢ interior (B q) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hAi ⟨z, hz⟩, hBi ⟨z, hz⟩⟩
  obtain ⟨T, hTcov⟩ := hK_rem_compact.elim_finite_subcover
    (fun q : K_rem ↦ interior (A q) ×ˢ interior (B q))
    (fun q ↦ isOpen_interior.prod isOpen_interior) hK_rem_cov
  have hind : ∀ S : Finset K_rem,
      ∃ g ∈ U₁, ∀ z ∈ K_PP ∪ ⋃ q ∈ S, A q ×ˢ B q,
        delayCoordinateMap m φ g z.1 ≠ delayCoordinateMap m φ g z.2 := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨g₁, hg₁U₁, ?_⟩
      simpa using hg₁_K_PP
    | @insert q S hqS ih =>
      obtain ⟨g, hgU₁, hg_sep⟩ := ih
      let K_prev : Set (M × M) := K_PP ∪ ⋃ r ∈ S, A r ×ˢ B r
      have hK_prev_compact : IsCompact K_prev :=
        hK_PP_compact.union (S.isCompact_biUnion fun r _ ↦ (hAc r).prod (hBc r))
      let W_cur : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
        U₁ ∩ {h | ∀ z ∈ K_prev, delayCoordinateMap m φ h z.1 ≠ delayCoordinateMap m φ h z.2}
      have hW_cur_open : IsOpen W_cur :=
        hU₁_open.inter (isOpen_setOf_injective_on_compact_delayCoordinateMap m φ hK_prev_compact)
      obtain ⟨g', ⟨hg'U₁, hg'prev⟩, hg'q⟩ := hABsep q g hW_cur_open ⟨hgU₁, hg_sep⟩
      refine ⟨g', hg'U₁, ?_⟩
      intro z hz
      rcases hz with hzPP | hzU
      · exact hg'prev z (Or.inl hzPP)
      · obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.mp hzU
        rw [Finset.mem_insert] at hr
        rcases hr with rfl | hrS
        · exact hg'q z hzr
        · exact hg'prev z (Or.inr (mem_iUnion₂.mpr ⟨r, hrS, hzr⟩))
  obtain ⟨g, hgU₁, hg_sep⟩ := hind T
  refine ⟨g, hgU₁.1.1, hgU₁.2, ?_⟩
  have hdelay_inj : Injective (delayCoordinateMap m φ g) := by
    intro x y hxy
    by_cases hΔ : (x, y) ∈ Δ_open
    · obtain ⟨V, hVC, hxV, hyV⟩ := mem_iUnion₂.mp hΔ
      exact hCinj (delayCoordinateContMDiffMap m φ.toContMDiffMap g)
        (hV_loc_sub hgU₁.1.2) V hVC hxV hyV hxy
    · exfalso
      have hKoff : (x, y) ∈ K_off := hΔ
      have hmem : (x, y) ∈ K_PP ∪ ⋃ q ∈ T, A q ×ˢ B q := by
        by_cases hW : (x, y) ∈ W_PP
        · exact Or.inl ⟨hKoff, subset_closure hW⟩
        · right
          have hrem : (x, y) ∈ K_rem := ⟨hKoff, hW⟩
          obtain ⟨q, hqT, hxA, hyB⟩ := mem_iUnion₂.mp (hTcov hrem)
          exact mem_iUnion₂.mpr ⟨q, hqT, interior_subset hxA, interior_subset hyB⟩
      exact hg_sep (x, y) hmem hxy
  have hcont : Continuous (delayCoordinateMap m φ g) :=
    (contMDiff_delayCoordinateMap φ.contMDiff g.contMDiff).continuous
  exact (hcont.isClosedEmbedding hdelay_inj).isEmbedding

end Dynamics

end
