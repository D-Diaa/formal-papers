module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Seminorm
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# Nachbin's Smooth Stone–Weierstrass Approximation Theorem

On a compact Hausdorff smooth manifold without boundary modeled on a finite-dimensional real normed
space, Leopoldo Nachbin's 1949 theorem characterizes dense subalgebras of `C^∞(M, ℝ)` in the weak
`C^∞` Whitney topology by point separation and tangent-vector separation:

1. **Point and tangent separation (`ContMDiffMap.SeparatesPoints`,
   `ContMDiffMap.SeparatesTangents`)**: intrinsic separation predicates on subsets of
   `C^∞⟮I, M; ℝ⟯`, monotonicity, and finite Euclidean smooth-embedding extraction
   (`ContMDiffMap.exists_smoothEmbedding_euclideanSpace_of_separates`) via dimension-descent on
   tangent kernels, local immersion injectivity, and off-diagonal compact subcovers.
2. **Nachbin's `C^∞` density theorem (`ContMDiffMap.dense_of_separatesPoints_separatesTangents`,
   `ContMDiffMap.topologicalClosure_eq_top_of_separatesPoints_separatesTangents`)**: smooth ambient
   extension from a compactly embedded submanifold into `EuclideanSpace ℝ (Fin N)`, weak-Whitney
   continuity of smooth precomposition, and multivariate `C^k` Weierstrass polynomial synthesis.
   Includes chart-`C^k` seminorm approximation (`ContMDiffMap.exists_mem_chartCkSeminorm_lt`) and
   the non-unital subring corollary (`ContMDiffMap.dense_of_mul_mem_of_nonvanishing`).
3. **Circle witness and sharpness of tangent separation**: density of the real coordinate
   trigonometric subalgebra on `Circle` (`ContMDiffMap.dense_adjoin_circle_re_im`) and a compact
   `Circle` subalgebra separating all points (hence uniformly dense in `C(Circle, ℝ)`) whose
   differentials vanish at `1 : Circle` and which is strictly non-dense in the weak `C^∞` Whitney
   topology (`ContMDiffMap.exists_subalgebra_separatesPoints_not_dense_circle`).

## Main declarations

* `ContMDiffMap.SeparatesPoints`, `ContMDiffMap.separatesPoints_def`,
  `ContMDiffMap.separatesPoints_iff`, `ContMDiffMap.SeparatesPoints.mono`.
* `ContMDiffMap.SeparatesTangents`, `ContMDiffMap.separatesTangents_def`,
  `ContMDiffMap.separatesTangents_iff`, `ContMDiffMap.SeparatesTangents.mono`.
* `ContMDiffMap.exists_smoothEmbedding_euclideanSpace_of_separates`.
* `ContMDiffMap.instIsTopologicalRingManifoldWeakWhitney`,
  `ContMDiffMap.dense_of_separatesPoints_separatesTangents`,
  `ContMDiffMap.topologicalClosure_eq_top_of_separatesPoints_separatesTangents`,
  `ContMDiffMap.exists_mem_chartCkSeminorm_lt`,
  `ContMDiffMap.dense_of_mul_mem_of_nonvanishing`.
* `ContMDiffMap.dense_adjoin_circle_re_im`,
  `ContMDiffMap.exists_subalgebra_separatesPoints_not_dense_circle`.
-/

public section

noncomputable section

open Bundle Function Filter Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

/-! ### 1. Point and tangent separation predicates -/

section SeparationPredicates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A subset `S ⊆ C^∞⟮I, M; ℝ⟯` **separates points** of `M` if any two distinct points of `M` take
distinct values under some smooth function in `S`. -/
def SeparatesPoints (S : Set C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ ⦃x y : M⦄, x ≠ y → ∃ f ∈ S, f x ≠ f y

/-- Definitional unfolding of `ContMDiffMap.SeparatesPoints`. -/
theorem separatesPoints_def (S : Set C^∞⟮I, M; ℝ⟯) :
    SeparatesPoints S ↔ ∀ ⦃x y : M⦄, x ≠ y → ∃ f ∈ S, f x ≠ f y := Iff.rfl

/-- Characterization of `ContMDiffMap.SeparatesPoints`. -/
theorem separatesPoints_iff {S : Set C^∞⟮I, M; ℝ⟯} :
    SeparatesPoints S ↔ ∀ ⦃x y : M⦄, x ≠ y → ∃ f ∈ S, f x ≠ f y := Iff.rfl

/-- Point separation is monotone with respect to set inclusion. -/
theorem SeparatesPoints.mono {S T : Set C^∞⟮I, M; ℝ⟯} (hS : SeparatesPoints S) (hST : S ⊆ T) :
    SeparatesPoints T :=
  fun _ _ hxy ↦ let ⟨f, hf, hne⟩ := hS hxy; ⟨f, hST hf, hne⟩

/-- A subset `S ⊆ C^∞⟮I, M; ℝ⟯` **separates tangent vectors** of `M` if for every point `x : M` and
every nonzero tangent vector `v : TangentSpace I x`, some `f ∈ S` satisfies `mfderiv I 𝓘(ℝ) f x v ≠
0`. -/
def SeparatesTangents (S : Set C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → ∃ f ∈ S, mfderiv I 𝓘(ℝ) f x v ≠ 0

/-- Definitional unfolding of `ContMDiffMap.SeparatesTangents`. -/
theorem separatesTangents_def (S : Set C^∞⟮I, M; ℝ⟯) :
    SeparatesTangents S ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → ∃ f ∈ S, mfderiv I 𝓘(ℝ) f x v ≠ 0 := Iff.rfl

/-- Characterization of `ContMDiffMap.SeparatesTangents`. -/
theorem separatesTangents_iff {S : Set C^∞⟮I, M; ℝ⟯} :
    SeparatesTangents S ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → ∃ f ∈ S, mfderiv I 𝓘(ℝ) f x v ≠ 0 := Iff.rfl

/-- Tangent-vector separation is monotone with respect to set inclusion. -/
theorem SeparatesTangents.mono {S T : Set C^∞⟮I, M; ℝ⟯} (hS : SeparatesTangents S) (hST : S ⊆ T) :
    SeparatesTangents T :=
  fun x v hv ↦ let ⟨f, hf, hne⟩ := hS x v hv; ⟨f, hST hf, hne⟩

end SeparationPredicates

/-! ### 2. Finite Euclidean smooth-embedding extraction -/

section EvalEuclideanHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private def evalEuclidean {n : ℕ} (g : Fin n → C^∞⟮I, M; ℝ⟯) (x : M) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ g i x

private lemma contMDiff_evalEuclidean {n : ℕ} (g : Fin n → C^∞⟮I, M; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (evalEuclidean g) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv
  have heq : evalEuclidean g = e ∘ fun x i ↦ g i x := rfl
  rw [heq]
  exact e.contDiff.contMDiff.comp (contMDiff_pi_module_iff.mpr fun i ↦ (g i).contMDiff)

private lemma proj_mvfderiv_evalEuclidean {n : ℕ} (g : Fin n → C^∞⟮I, M; ℝ⟯) (x : M)
    (v : TangentSpace I x) (i : Fin n) :
    (mvfderiv I (evalEuclidean g) x v).ofLp i = mvfderiv I (g i) x v := by
  have hcomp : EuclideanSpace.proj i ∘ evalEuclidean g = g i := rfl
  have hd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (evalEuclidean g) x :=
    (contMDiff_evalEuclidean g).mdifferentiableAt (by simp)
  simpa [← hcomp] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).mvfderiv_comp_apply hd v).symm

private lemma injective_mfderiv_of_ker_eq_bot {n : ℕ} (g : Fin n → C^∞⟮I, M; ℝ⟯) (x : M)
    (hker : ∀ v : TangentSpace I x, (∀ i, mvfderiv I (g i) x v = 0) → v = 0) :
    Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (evalEuclidean g) x) := by
  rw [← TauCeti.injective_mvfderiv_iff]
  intro v w hvw
  have hsub : mvfderiv I (evalEuclidean g) x (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  refine sub_eq_zero.mp (hker (v - w) fun i ↦ ?_)
  rw [← proj_mvfderiv_evalEuclidean g x (v - w) i, hsub]
  rfl

end EvalEuclideanHelpers

section FiniteKernelHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma exists_fin_ker_eq_bot_of_separatesTangents {S : Set C^∞⟮I, M; ℝ⟯}
    (htan : SeparatesTangents S) (x : M) :
    ∃ (r : ℕ) (g : Fin r → C^∞⟮I, M; ℝ⟯), (∀ i, g i ∈ S) ∧
      ∀ v : TangentSpace I x, (∀ i, mvfderiv I (g i) x v = 0) → v = 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  suffices ∀ (k : ℕ) (W : Submodule ℝ (TangentSpace I x)), Module.finrank ℝ W ≤ k →
      ∃ (r : ℕ) (g : Fin r → C^∞⟮I, M; ℝ⟯), (∀ i, g i ∈ S) ∧
        ∀ v ∈ W, (∀ i, mvfderiv I (g i) x v = 0) → v = 0 by
    obtain ⟨r, g, hgS, hker⟩ := this (Module.finrank ℝ (TangentSpace I x)) ⊤ (by simp [finrank_top])
    exact ⟨r, g, hgS, fun v hv ↦ hker v Submodule.mem_top hv⟩
  intro k
  induction k with
  | zero =>
    intro W hW
    refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun v hv _ ↦ ?_⟩
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    rwa [hbot, Submodule.mem_bot] at hv
  | succ k ih =>
    intro W hW
    by_cases hW0 : W = ⊥
    · refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun v hv _ ↦ ?_⟩
      rwa [hW0, Submodule.mem_bot] at hv
    · obtain ⟨v₀, hv₀W, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
      obtain ⟨f₀, hf₀S, hdf₀⟩ := htan x v₀ hv₀ne
      let K : Submodule ℝ (TangentSpace I x) := W ⊓ LinearMap.ker (mvfderiv I f₀ x).toLinearMap
      have hlt : K < W := lt_of_le_of_ne inf_le_left fun hKW ↦ hdf₀ <| by
        have hv₀K : v₀ ∈ K := hKW ▸ hv₀W
        have hmv0 : mvfderiv I f₀ x v₀ = 0 := hv₀K.2
        rw [mvfderiv_apply_eq_mfderiv_apply] at hmv0
        exact (NormedSpace.fromTangentSpace (f₀ x)).injective (hmv0.trans (map_zero _).symm)
      have hdimK : Module.finrank ℝ K ≤ k :=
        Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hW)
      obtain ⟨r, g, hgS, hker⟩ := ih K hdimK
      refine ⟨r + 1, Fin.cons f₀ g, Fin.cases hf₀S hgS, fun v hvW hall ↦ ?_⟩
      have hvK : v ∈ K := ⟨hvW, hall 0⟩
      exact hker v hvK fun i ↦ hall i.succ

end FiniteKernelHelpers

section LocalImmersionHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma eventually_injective_mfderiv_and_injOn {n : ℕ} (g : Fin n → C^∞⟮I, M; ℝ⟯) (x : M)
    (hinj : Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (evalEuclidean g) x)) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (evalEuclidean g) y)) ∧
      InjOn (evalEuclidean g) U := by
  have hcmd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (evalEuclidean g) :=
    contMDiff_evalEuclidean g
  obtain ⟨t, ht_nhds, hinj_t⟩ := hcmd.contMDiffAt.exists_mem_nhds_injOn (by simp) hinj
  obtain ⟨V_inj, hV_sub_t, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp ht_nhds
  let U_imm : Set M :=
    {y : M | Manifold.IsImmersionAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (evalEuclidean g) y}
  have hU_imm_open : IsOpen U_imm := _root_.IsOpen.isImmersionAt
  have hx_imm : x ∈ U_imm :=
    (hcmd.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (mem_univ x) (by simp)).mpr
      hinj
  refine ⟨V_inj ∩ U_imm, hV_open.inter hU_imm_open, ⟨hxV, hx_imm⟩, ?_,
    (hinj_t.mono hV_sub_t).mono inter_subset_left⟩
  rintro y ⟨-, hy_imm⟩
  exact hy_imm.mfderiv_injective (by simp)

end LocalImmersionHelpers

section FiniteEmbeddingExtraction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Finite Smooth-Embedding Extraction.** On a compact boundaryless smooth manifold `M` modeled
on a finite-dimensional real normed space `E`, any subset `S ⊆ C^∞⟮I, M; ℝ⟯` separating points and
tangent vectors contains finitely many functions `g : Fin N → C^∞⟮I, M; ℝ⟯` whose joint evaluation
map `x ↦ (g i x)_i` is a `C^∞` smooth embedding into `EuclideanSpace ℝ (Fin N)`. -/
theorem exists_smoothEmbedding_euclideanSpace_of_separates [CompactSpace M]
    {S : Set C^∞⟮I, M; ℝ⟯} (hpt : SeparatesPoints S) (htan : SeparatesTangents S) :
    ∃ (N : ℕ) (g : Fin N → C^∞⟮I, M; ℝ⟯), (∀ i, g i ∈ S) ∧
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
        (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) := by
  classical
  -- Step 1: Extract a finite tuple giving an immersion and local injectivity on an open cover.
  have hloc : ∀ x : M, ∃ (r : ℕ) (g : Fin r → C^∞⟮I, M; ℝ⟯) (U : Set M),
      (∀ i, g i ∈ S) ∧ IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (evalEuclidean g) y)) ∧
      InjOn (evalEuclidean g) U := fun x ↦ by
    obtain ⟨r, g, hgS, hker⟩ := exists_fin_ker_eq_bot_of_separatesTangents htan x
    obtain ⟨U, hUopen, hxU, hinjU, hinjOn⟩ :=
      eventually_injective_mfderiv_and_injOn g x (injective_mfderiv_of_ker_eq_bot g x hker)
    exact ⟨r, g, U, hgS, hUopen, hxU, hinjU, hinjOn⟩
  choose r_x g_x U_x hg_xS hU_open hx_U hinj_U hinjOn_U using hloc
  obtain ⟨F_cov, hF_cov⟩ := isCompact_univ.elim_finite_subcover U_x hU_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hx_U x⟩
  let idx_imm := Σ x : F_cov, Fin (r_x x.1)
  let e_imm : idx_imm ≃ Fin (Fintype.card idx_imm) := Fintype.equivFin idx_imm
  let m₁ := Fintype.card idx_imm
  let g₁ : Fin m₁ → C^∞⟮I, M; ℝ⟯ := fun j ↦ g_x (e_imm.symm j).1.1 (e_imm.symm j).2
  have hg₁S : ∀ j, g₁ j ∈ S := fun _ ↦ hg_xS _ _
  -- Step 2: Separate off-diagonal pairs outside `Ω = ⋃ x ∈ F_cov, U_x x ×ˢ U_x x`.
  let Ω : Set (M × M) := ⋃ x : F_cov, U_x x.1 ×ˢ U_x x.1
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun x ↦ (hU_open x.1).prod (hU_open x.1)
  let L : Set (M × M) := Ωᶜ
  have hL_compact : IsCompact L := hΩ_open.isClosed_compl.isCompact
  have hL_ne : ∀ p ∈ L, p.1 ≠ p.2 := by
    rintro ⟨x, y⟩ hp hxy
    dsimp only at hxy
    subst hxy
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF_cov (mem_univ x))
    exact hp (mem_iUnion.mpr ⟨⟨z, hzF⟩, hxz, hxz⟩)
  have hsep_L : ∀ p : L, ∃ (h : C^∞⟮I, M; ℝ⟯) (W : Set (M × M)),
      h ∈ S ∧ IsOpen W ∧ p.1 ∈ W ∧ ∀ q ∈ W, h q.1 ≠ h q.2 := fun p ↦ by
    obtain ⟨h, hhS, hne⟩ := hpt (hL_ne p.1 p.2)
    let W : Set (M × M) := {q | h q.1 ≠ h q.2}
    have hW_open : IsOpen W := isOpen_ne_fun ((map_continuous h).comp continuous_fst)
      ((map_continuous h).comp continuous_snd)
    exact ⟨h, W, hhS, hW_open, hne, fun _ hq ↦ hq⟩
  choose h_p W_p hh_pS hW_p_open hp_W hsep_W using hsep_L
  obtain ⟨F_sep, hF_sep⟩ := hL_compact.elim_finite_subcover (fun p : L ↦ W_p p)
    (fun p ↦ hW_p_open p) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hp_W ⟨x, hx⟩⟩
  let e_sep : F_sep ≃ Fin (Fintype.card F_sep) := Fintype.equivFin F_sep
  let m₂ := Fintype.card F_sep
  let g₂ : Fin m₂ → C^∞⟮I, M; ℝ⟯ := fun j ↦ h_p (e_sep.symm j).1
  have hg₂S : ∀ j, g₂ j ∈ S := fun _ ↦ hh_pS _
  -- Step 3: Concatenate `g₁` and `g₂` into `g : Fin (m₁ + m₂) → C^∞⟮I, M; ℝ⟯`.
  let N := m₁ + m₂
  let g : Fin N → C^∞⟮I, M; ℝ⟯ := Fin.append g₁ g₂
  have hgS : ∀ i, g i ∈ S := Fin.addCases
    (fun i ↦ by simpa [g, Fin.append_left] using hg₁S i)
    (fun i ↦ by simpa [g, Fin.append_right] using hg₂S i)
  have hcmd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ (evalEuclidean g) :=
    contMDiff_evalEuclidean g
  have hinj_global : Injective (evalEuclidean g) := by
    intro x y hxy
    have h_coord : ∀ i : Fin N, g i x = g i y := fun i ↦ congrArg (fun v ↦ v.ofLp i) hxy
    by_cases hΩ : (x, y) ∈ Ω
    · obtain ⟨z, hxz, hyz⟩ := mem_iUnion.mp hΩ
      refine hinjOn_U z.1 hxz hyz ?_
      ext k
      have hk := h_coord (Fin.castAdd m₂ (e_imm ⟨z, k⟩))
      simp only [g, Fin.append_left, g₁] at hk
      rw [Equiv.symm_apply_apply] at hk
      exact hk
    · obtain ⟨p, hpF, hxyW⟩ := mem_iUnion₂.mp (hF_sep hΩ)
      exfalso
      refine hsep_W p (x, y) hxyW ?_
      have hk := h_coord (Fin.natAdd m₁ (e_sep ⟨p, hpF⟩))
      simp only [g, Fin.append_right, g₂] at hk
      rw [Equiv.symm_apply_apply] at hk
      exact hk
  have hinj_deriv : ∀ x : M,
      Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (evalEuclidean g) x) := by
    intro x
    rw [← TauCeti.injective_mvfderiv_iff]
    intro v w hvw
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF_cov (mem_univ x))
    refine (TauCeti.injective_mvfderiv_iff.mpr (hinj_U z x hxz)) ?_
    ext k
    let idx₀ : Fin N := Fin.castAdd m₂ (e_imm ⟨⟨z, hzF⟩, k⟩)
    have hk : (mvfderiv I (evalEuclidean g) x v).ofLp idx₀ =
        (mvfderiv I (evalEuclidean g) x w).ofLp idx₀ :=
      congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp idx₀) hvw
    rw [proj_mvfderiv_evalEuclidean, proj_mvfderiv_evalEuclidean] at hk ⊢
    simp only [idx₀, g, Fin.append_left, g₁] at hk
    rw [Equiv.symm_apply_apply] at hk
    exact hk
  refine ⟨N, g, hgS, ⟨hcmd.isImmersion_of_injective_mfderiv (by simp) hinj_deriv,
    (hcmd.continuous.isClosedEmbedding hinj_global).isEmbedding⟩⟩

end FiniteEmbeddingExtraction

/-! ### 3. Nachbin's `C^∞` Stone–Weierstrass density theorem -/

section PolynomialHelpers

private lemma contDiff_mvPolynomial_eval {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ MvPolynomial.eval y.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq =>
    simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    have hXi : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ y.ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    simpa [map_mul] using hp.mul hXi

private def mvPolynomialSmoothMap {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N); 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y ↦ MvPolynomial.eval y.ofLp p, (contDiff_mvPolynomial_eval p).contMDiff⟩

private lemma mvPolynomialSmoothMap_comp_evalEuclidean {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (g : Fin N → C^∞⟮I, M; ℝ⟯) (p : MvPolynomial (Fin N) ℝ) :
    (mvPolynomialSmoothMap p).comp ⟨evalEuclidean g, contMDiff_evalEuclidean g⟩ =
      MvPolynomial.aeval g p := by
  ext x
  change MvPolynomial.eval (fun i ↦ g i x) p = (MvPolynomial.aeval g p) x
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp]

private lemma dense_mvPolynomialSmoothMap (N : ℕ) :
    Dense (Set.range (mvPolynomialSmoothMap (N := N))) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨F, hFU⟩
  have hnhds : U ∈ 𝓝 F := hU.mem_nhds hFU
  obtain ⟨s, r, hr, hball⟩ :=
    (withSeminorms_manifoldWeakWhitney
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (M := EuclideanSpace ℝ (Fin N))
      (F := ℝ) (n := (⊤ : ℕ∞))).mem_nhds_iff F U |>.mp hnhds
  let K_set : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋃ i ∈ s, Subtype.val '' (i.2.2 : Set (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) i.1).target)
  have hK_compact : IsCompact K_set :=
    s.isCompact_biUnion fun i _ ↦ i.2.2.isCompact.image continuous_subtype_val
  let k : ℕ := s.sup fun i ↦ i.2.1.1
  have hF_cd : ContDiff ℝ (k : ℕ∞) (F : EuclideanSpace ℝ (Fin N) → ℝ) :=
    F.contMDiff.contDiff.of_le (by simp)
  obtain ⟨p, hp⟩ := ShallowNetwork.exists_mvPolynomial_iteratedFDeriv_sub_lt hK_compact hF_cd hr
  refine ⟨mvPolynomialSmoothMap p, ?_, ⟨p, rfl⟩⟩
  apply hball
  rw [Seminorm.mem_ball]
  refine Seminorm.finset_sup_apply_lt hr fun ⟨x₀, ⟨m, hm⟩, Kᵢ⟩ hi ↦ ?_
  rw [chartSeminormFamily_apply, chartDerivativeSeminorm_lt_iff _ _ _ _ _ hr]
  intro z hz
  have hm_le : m ≤ k := Finset.le_sup (f := fun j :
      Σ x : EuclideanSpace ℝ (Fin N),
        {m : ℕ // m ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)} ×
          TopologicalSpace.Compacts (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) x).target ↦
      j.2.1.1) hi
  have hzK : (z : EuclideanSpace ℝ (Fin N)) ∈ K_set :=
    mem_iUnion₂.mpr ⟨⟨x₀, ⟨m, hm⟩, Kᵢ⟩, hi, ⟨z, hz, rfl⟩⟩
  have hsub := chartIteratedFDeriv_self_apply (n := (⊤ : ℕ∞))
    (mvPolynomialSmoothMap p - F) x₀ m hm z
  have hsub' : (mvPolynomialSmoothMap p - F).iteratedFDerivContinuousMap m hm z.1 =
      iteratedFDeriv ℝ m (fun y ↦ MvPolynomial.eval y.ofLp p - F y) z.1 :=
    iteratedFDerivContinuousMap_apply (mvPolynomialSmoothMap p - F) m hm z.1
  exact (congrArg norm (hsub.trans hsub')).trans_lt (hp m hm_le z.1 hzK)

end PolynomialHelpers

section NachbinDensity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise multiplication of smooth real-valued maps is jointly continuous in the weak `C^∞`
Whitney topology, making `C^∞⟮I, M; ℝ⟯` a topological ring. -/
scoped instance instIsTopologicalRingManifoldWeakWhitney : IsTopologicalRing C^∞⟮I, M; ℝ⟯ := by
  refine IsTopologicalSemiring.toIsTopologicalRing
    { toContinuousAdd :=
        (isTopologicalAddGroup_manifoldWeakWhitney (n := (⊤ : ℕ∞))).toContinuousAdd
      toContinuousMul := ⟨?_⟩ }
  let mulSmooth : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun p ↦ p.1 * p.2, contDiff_mul.contMDiff⟩
  let inlMap : C^∞⟮I, M; 𝓘(ℝ, ℝ →L[ℝ] ℝ × ℝ), ℝ →L[ℝ] ℝ × ℝ⟯ :=
    ⟨fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ, contMDiff_const⟩
  let inrMap : C^∞⟮I, M; 𝓘(ℝ, ℝ →L[ℝ] ℝ × ℝ), ℝ →L[ℝ] ℝ × ℝ⟯ :=
    ⟨fun _ ↦ ContinuousLinearMap.inr ℝ ℝ ℝ, contMDiff_const⟩
  let pairMap : C^∞⟮I, M; ℝ⟯ × C^∞⟮I, M; ℝ⟯ → C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯ :=
    fun fg ↦ clmApplyLinearMap (n := (⊤ : ℕ∞)) inlMap fg.1 +
      clmApplyLinearMap (n := (⊤ : ℕ∞)) inrMap fg.2
  have hpair_cont : Continuous pairMap :=
    ((continuous_clmApplyLinearMap (n := (⊤ : ℕ∞)) inlMap).comp continuous_fst).add
      ((continuous_clmApplyLinearMap (n := (⊤ : ℕ∞)) inrMap).comp continuous_snd)
  have hmul_cont : Continuous (fun fg : C^∞⟮I, M; ℝ⟯ × C^∞⟮I, M; ℝ⟯ ↦
      mulSmooth.comp (pairMap fg)) := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    exact (continuous_comp_manifoldWeakWhitney (n := (⊤ : ℕ∞))).comp
      (continuous_const.prodMk hpair_cont)
  refine hmul_cont.congr fun ⟨f, g⟩ ↦ ?_
  ext x
  have hpair_x : pairMap (f, g) x = (f x, g x) := by
    have hadd : pairMap (f, g) x =
        clmApplyLinearMap (n := (⊤ : ℕ∞)) inlMap f x +
          clmApplyLinearMap (n := (⊤ : ℕ∞)) inrMap g x := rfl
    rw [hadd, clmApplyLinearMap_apply, clmApplyLinearMap_apply]
    ext <;> simp [inlMap, inrMap]
  change (pairMap (f, g) x).1 * (pairMap (f, g) x).2 = f x * g x
  rw [hpair_x]

/-- **Nachbin's Smooth Stone–Weierstrass Theorem.** On a compact boundaryless smooth manifold `M`
modeled on a finite-dimensional real normed space `E`, any unital `ℝ`-subalgebra
`A ≤ C^∞⟮I, M; ℝ⟯` separating points and tangent vectors is dense in `C^∞⟮I, M; ℝ⟯` with respect to
the weak `C^∞` Whitney topology. -/
theorem dense_of_separatesPoints_separatesTangents [CompactSpace M]
    (A : Subalgebra ℝ C^∞⟮I, M; ℝ⟯)
    (hpt : SeparatesPoints (A : Set C^∞⟮I, M; ℝ⟯))
    (htan : SeparatesTangents (A : Set C^∞⟮I, M; ℝ⟯)) :
    Dense (A : Set C^∞⟮I, M; ℝ⟯) := by
  obtain ⟨N, g, hgA, hemb⟩ := exists_smoothEmbedding_euclideanSpace_of_separates hpt htan
  let Φemb : TauCeti.SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : ℕ∞) M
      (EuclideanSpace ℝ (Fin N)) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (evalEuclidean g) hemb
  let Φmap : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯ :=
    ⟨evalEuclidean g, contMDiff_evalEuclidean g⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨f, hfU⟩
  obtain ⟨F, hF_eq, -, -⟩ := Φemb.exists_contMDiffMap_extension_hasCompactSupport f
    isCompact_univ isOpen_univ (subset_univ _)
  have hF_comp : ContMDiffMap.comp F Φmap = f := by
    ext x
    have hx : F (Φemb x) = f x := hF_eq (mem_univ x)
    have hΦx : Φemb x = Φmap x := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ x
    rw [hΦx] at hx
    exact hx
  have hpre_cont : Continuous (fun G :
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N); 𝓘(ℝ), ℝ⟯ ↦
        ContMDiffMap.comp G Φmap) := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    exact (continuous_comp_manifoldWeakWhitney (n := (⊤ : ℕ∞))).comp
      (continuous_id.prodMk continuous_const)
  have hpre_open : IsOpen ((fun G ↦ ContMDiffMap.comp G Φmap) ⁻¹' U) := hU.preimage hpre_cont
  have hF_pre : F ∈ (fun G ↦ ContMDiffMap.comp G Φmap) ⁻¹' U := by
    simpa [mem_preimage, hF_comp] using hfU
  obtain ⟨G, hGU, p, rfl⟩ :=
    dense_iff_inter_open.mp (dense_mvPolynomialSmoothMap N) _ hpre_open ⟨F, hF_pre⟩
  refine ⟨ContMDiffMap.comp (mvPolynomialSmoothMap p) Φmap, hGU, ?_⟩
  rw [mvPolynomialSmoothMap_comp_evalEuclidean]
  have hle : Algebra.adjoin ℝ (Set.range g) ≤ A :=
    Algebra.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hgA)
  apply hle
  rw [← MvPolynomial.aeval_range]
  exact ⟨p, rfl⟩

/-- Topological-closure formulation of Nachbin's smooth Stone–Weierstrass theorem: a unital
`ℝ`-subalgebra of `C^∞⟮I, M; ℝ⟯` separating points and tangent vectors has `topologicalClosure`
equal to `⊤`. -/
theorem topologicalClosure_eq_top_of_separatesPoints_separatesTangents [CompactSpace M]
    (A : Subalgebra ℝ C^∞⟮I, M; ℝ⟯)
    (hpt : SeparatesPoints (A : Set C^∞⟮I, M; ℝ⟯))
    (htan : SeparatesTangents (A : Set C^∞⟮I, M; ℝ⟯)) :
    A.topologicalClosure = ⊤ := by
  rw [← SetLike.coe_set_eq, Subalgebra.topologicalClosure_coe, Algebra.coe_top,
    ← dense_iff_closure_eq]
  exact dense_of_separatesPoints_separatesTangents A hpt htan

/-- Compact chart `C^k` seminorm formulation of Nachbin's theorem: for every `f ∈ C^∞⟮I, M; ℝ⟯`,
chart center `x`, compact subset `K` of the extended chart target, order `k : ℕ`, and `ε > 0`, some
`p ∈ A` approximates `f` within `ε` in `chartCkSeminorm`. -/
theorem exists_mem_chartCkSeminorm_lt [CompactSpace M]
    (A : Subalgebra ℝ C^∞⟮I, M; ℝ⟯)
    (hpt : SeparatesPoints (A : Set C^∞⟮I, M; ℝ⟯))
    (htan : SeparatesTangents (A : Set C^∞⟮I, M; ℝ⟯))
    (f : C^∞⟮I, M; ℝ⟯) (x : M) (K : TopologicalSpace.Compacts (extChartAt I x).target)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ A, chartCkSeminorm (n := (⊤ : ℕ∞)) x K k (by simp) (p - f) < ε := by
  have hdense := dense_of_separatesPoints_separatesTangents A hpt htan
  obtain ⟨p, hp_ball, hpA⟩ := Dense.inter_open_nonempty hdense
    ((chartCkSeminorm (n := (⊤ : ℕ∞)) x K k (by simp)).ball f ε)
    (isOpen_ball_chartCkSeminorm (n := (⊤ : ℕ∞)) x K k (by simp) f ε)
    ⟨f, by simpa using hε⟩
  rw [Seminorm.mem_ball] at hp_ball
  exact ⟨p, hpA, hp_ball⟩

/-- **Non-unital Nachbin corollary.** An `ℝ`-linear subspace `S ≤ C^∞⟮I, M; ℝ⟯` closed under
pointwise multiplication that separates points, separates tangent vectors, and vanishes at no point
of `M` is dense in `C^∞⟮I, M; ℝ⟯` for the weak `C^∞` Whitney topology. -/
theorem dense_of_mul_mem_of_nonvanishing [CompactSpace M]
    (S : Submodule ℝ C^∞⟮I, M; ℝ⟯)
    (hmul : ∀ ⦃f g : C^∞⟮I, M; ℝ⟯⦄, f ∈ S → g ∈ S → f * g ∈ S)
    (hpt : SeparatesPoints (S : Set C^∞⟮I, M; ℝ⟯))
    (htan : SeparatesTangents (S : Set C^∞⟮I, M; ℝ⟯))
    (hnonvan : ∀ x : M, ∃ h ∈ S, h x ≠ 0) :
    Dense (S : Set C^∞⟮I, M; ℝ⟯) := by
  -- Step 1: Build a strictly positive element `P ∈ S`.
  have hpos_ex : ∃ P ∈ S, ∀ x : M, 0 < P x := by
    choose h_x hh_xS hne_x using hnonvan
    let U : M → Set M := fun x ↦ {y : M | 0 < (h_x x y) ^ 2}
    have hU_open : ∀ x, IsOpen (U x) := fun x ↦
      isOpen_lt continuous_const ((map_continuous (h_x x)).pow 2)
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦
      mem_iUnion.mpr ⟨x, sq_pos_of_ne_zero (hne_x x)⟩
    refine ⟨∑ x ∈ F, h_x x * h_x x, S.sum_mem fun x _ ↦ hmul (hh_xS x) (hh_xS x), fun y ↦ ?_⟩
    obtain ⟨x₀, hx₀F, hy₀⟩ := mem_iUnion₂.mp (hF (mem_univ y))
    have hy₀_pos : 0 < h_x x₀ y * h_x x₀ y := by
      simpa [U, sq] using hy₀
    have heval : (∑ x ∈ F, h_x x * h_x x) y = ∑ x ∈ F, h_x x y * h_x x y := by
      change (coeFnAddMonoidHom (∑ x ∈ F, h_x x * h_x x)) y = _
      rw [map_sum, Finset.sum_apply]
      rfl
    rw [heval]
    exact lt_of_lt_of_le hy₀_pos
      (Finset.single_le_sum (fun x _ ↦ mul_self_nonneg (h_x x y)) hx₀F)
  obtain ⟨P, hPS, hP_pos⟩ := hpos_ex
  -- Step 2: Show `1 ∈ closure (S : Set C^∞⟮I, M; ℝ⟯)`.
  have hone_cl : (1 : C^∞⟮I, M; ℝ⟯) ∈ closure (S : Set C^∞⟮I, M; ℝ⟯) := by
    by_cases hM : Nonempty M
    · obtain ⟨x_min, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (map_continuous P).continuousOn
      obtain ⟨x_max, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
        (map_continuous P).continuousOn
      let a : ℝ := P x_min
      let b : ℝ := P x_max
      have ha_pos : 0 < a := hP_pos x_min
      let e1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
          (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
      let U_opens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
        ⟨{y | a / 2 < e1 y}, isOpen_lt continuous_const e1.continuous⟩
      let K₁ : Set (EuclideanSpace ℝ (Fin 1)) := e1.symm '' Set.Icc a b
      have hK₁_compact : IsCompact K₁ := isCompact_Icc.image e1.symm.continuous
      have hK₁_sub : K₁ ⊆ (U_opens : Set (EuclideanSpace ℝ (Fin 1))) := by
        rintro _ ⟨t, ht, rfl⟩
        change a / 2 < e1 (e1.symm t)
        rw [e1.apply_symm_apply]
        linarith [ht.1]
      have hsub_emb : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (⊤ : ℕ∞) (Subtype.val : U_opens → _) :=
        Manifold.IsSmoothEmbedding.of_opens U_opens
      let K_emb : TauCeti.SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (⊤ : ℕ∞) U_opens (EuclideanSpace ℝ (Fin 1)) :=
        TauCeti.SmoothEmbedding.ofIsSmoothEmbedding Subtype.val hsub_emb
      let inv_sub : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), U_opens; 𝓘(ℝ), ℝ⟯ :=
        ⟨fun y ↦ (e1 y.1)⁻¹,
          (e1.contDiff.contMDiff.comp hsub_emb.contMDiff).inv₀ fun y ↦ by
            have hy : a / 2 < e1 y.1 := y.2
            exact (lt_trans (half_pos ha_pos) hy).ne'⟩
      have hK₁_closed : IsClosed (K_emb '' (Subtype.val ⁻¹' K₁)) := by
        have heq_img : K_emb '' (Subtype.val ⁻¹' K₁) = K₁ := by
          have hcoe : (K_emb : U_opens → EuclideanSpace ℝ (Fin 1)) = Subtype.val :=
            TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
          rw [hcoe]
          exact (Subtype.image_preimage_coe (U_opens : Set _) K₁).trans
            (inter_eq_right.mpr hK₁_sub)
        rw [heq_img]
        exact hK₁_compact.isClosed
      obtain ⟨G_inv, hG_eq, -⟩ := K_emb.exists_contMDiffMap_extension inv_sub hK₁_closed
        isOpen_univ (subset_univ _)
      let P_euc : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), EuclideanSpace ℝ (Fin 1)⟯ :=
        ⟨fun x ↦ e1.symm (P x), e1.symm.contDiff.contMDiff.comp P.contMDiff⟩
      have hPG_one : P * ContMDiffMap.comp G_inv P_euc = 1 := by
        ext x
        have hx_mem : P x ∈ Set.Icc a b := ⟨hmin (mem_univ x), hmax (mem_univ x)⟩
        have hxK₁ : e1.symm (P x) ∈ K₁ := ⟨P x, hx_mem, rfl⟩
        have hxU : e1.symm (P x) ∈ U_opens := hK₁_sub hxK₁
        have hGx : G_inv (e1.symm (P x)) = (P x)⁻¹ := by
          have h := hG_eq (show (⟨e1.symm (P x), hxU⟩ : U_opens) ∈ Subtype.val ⁻¹' K₁ from hxK₁)
          have hK_pt : K_emb ⟨e1.symm (P x), hxU⟩ = e1.symm (P x) :=
            TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _
          have h' : G_inv (K_emb ⟨e1.symm (P x), hxU⟩) = (e1 (e1.symm (P x)))⁻¹ := h
          rw [hK_pt, e1.apply_symm_apply] at h'
          exact h'
        change P x * G_inv (e1.symm (P x)) = 1
        rw [hGx, mul_inv_cancel₀ (hP_pos x).ne']
      rw [_root_.mem_closure_iff]
      intro V hV h1V
      have : ProperSpace E := FiniteDimensional.proper ℝ E
      have hmulX_cont : Continuous (fun G :
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), EuclideanSpace ℝ (Fin 1); 𝓘(ℝ), ℝ⟯ ↦
            P * ContMDiffMap.comp G P_euc) :=
        continuous_const.mul <|
          (continuous_comp_manifoldWeakWhitney (n := (⊤ : ℕ∞))).comp
            (continuous_id.prodMk continuous_const)
      have hpre_open : IsOpen ((fun G ↦ P * ContMDiffMap.comp G P_euc) ⁻¹' V) :=
        hV.preimage hmulX_cont
      have hG_pre : G_inv ∈ (fun G ↦ P * ContMDiffMap.comp G P_euc) ⁻¹' V := by
        simpa [mem_preimage, hPG_one] using h1V
      obtain ⟨_, hqV, q, rfl⟩ :=
        dense_iff_inter_open.mp (dense_mvPolynomialSmoothMap 1) _ hpre_open ⟨G_inv, hG_pre⟩
      refine ⟨P * ContMDiffMap.comp (mvPolynomialSmoothMap q) P_euc, hqV, ?_⟩
      have hP_eval : ContMDiffMap.comp (mvPolynomialSmoothMap q) P_euc =
          MvPolynomial.aeval (fun _ : Fin 1 ↦ P) q := by
        have hP_euc_eq : P_euc = ⟨evalEuclidean (fun _ : Fin 1 ↦ P),
            contMDiff_evalEuclidean (fun _ : Fin 1 ↦ P)⟩ := by
          ext x i
          fin_cases i
          change (e1.symm (P x)).ofLp 0 = P x
          simp [e1]
        rw [hP_euc_eq, mvPolynomialSmoothMap_comp_evalEuclidean]
      rw [hP_eval]
      have hmul_aeval : ∀ r : MvPolynomial (Fin 1) ℝ,
          P * MvPolynomial.aeval (fun _ : Fin 1 ↦ P) r ∈ S := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c =>
          have hceq : P * MvPolynomial.aeval (fun _ : Fin 1 ↦ P) (MvPolynomial.C c) = c • P := by
            ext x
            simp [Algebra.algebraMap_eq_smul_one]
          rw [hceq]
          exact S.smul_mem c hPS
        | add r₁ r₂ hr₁ hr₂ =>
          rw [map_add, mul_add]
          exact S.add_mem hr₁ hr₂
        | mul_X r₁ i hr₁ =>
          fin_cases i
          rw [map_mul, MvPolynomial.aeval_X, ← mul_assoc]
          exact hmul hr₁ hPS
      exact hmul_aeval q
    · rw [not_nonempty_iff] at hM
      have h10 : (1 : C^∞⟮I, M; ℝ⟯) = 0 := by ext x; exact hM.elim x
      rw [h10]
      exact subset_closure S.zero_mem
  -- Step 3: Let `A = Algebra.adjoin ℝ (S : Set C^∞⟮I, M; ℝ⟯)`. Since `S` is closed under
  -- multiplication and addition, every element of `A` has the form `c • 1 + s` with `s ∈ S`, hence
  -- lies in `closure S`, while `A` is dense by Nachbin's theorem.
  let A : Subalgebra ℝ C^∞⟮I, M; ℝ⟯ := Algebra.adjoin ℝ (S : Set C^∞⟮I, M; ℝ⟯)
  have hSA : (S : Set C^∞⟮I, M; ℝ⟯) ⊆ A := Algebra.subset_adjoin
  have hA_dense : Dense (A : Set C^∞⟮I, M; ℝ⟯) :=
    dense_of_separatesPoints_separatesTangents A (hpt.mono hSA) (htan.mono hSA)
  have hA_sub_cl : (A : Set C^∞⟮I, M; ℝ⟯) ⊆ closure (S : Set C^∞⟮I, M; ℝ⟯) := by
    let B : Subalgebra ℝ C^∞⟮I, M; ℝ⟯ :=
      { carrier := {f | ∃ c : ℝ, ∃ s ∈ S, f = c • 1 + s}
        mul_mem' := by
          rintro _ _ ⟨c₁, s₁, hs₁, rfl⟩ ⟨c₂, s₂, hs₂, rfl⟩
          refine ⟨c₁ * c₂, c₁ • s₂ + c₂ • s₁ + s₁ * s₂,
            S.add_mem (S.add_mem (S.smul_mem c₁ hs₂) (S.smul_mem c₂ hs₁)) (hmul hs₁ hs₂), ?_⟩
          ext x
          simp only [coe_add, coe_mul, coe_smul, coe_one, Pi.add_apply, Pi.mul_apply,
            Pi.smul_apply, Pi.one_apply, smul_eq_mul]
          ring
        one_mem' := ⟨1, 0, S.zero_mem, by simp⟩
        add_mem' := by
          rintro _ _ ⟨c₁, s₁, hs₁, rfl⟩ ⟨c₂, s₂, hs₂, rfl⟩
          refine ⟨c₁ + c₂, s₁ + s₂, S.add_mem hs₁ hs₂, ?_⟩
          rw [add_smul]
          abel
        zero_mem' := ⟨0, 0, S.zero_mem, by simp⟩
        algebraMap_mem' c := ⟨c, 0, S.zero_mem, by simp [Algebra.algebraMap_eq_smul_one]⟩ }
    have hAB : A ≤ B := Algebra.adjoin_le fun s hs ↦ ⟨0, s, hs, by simp⟩
    intro f hfA
    obtain ⟨c, s, hs, rfl⟩ := hAB hfA
    have : IsTopologicalAddGroup C^∞⟮I, M; ℝ⟯ :=
      isTopologicalAddGroup_manifoldWeakWhitney (n := (⊤ : ℕ∞))
    have : PolynormableSpace ℝ C^∞⟮I, M; ℝ⟯ :=
      polynormableSpace_manifoldWeakWhitney (n := (⊤ : ℕ∞))
    let Scl : Submodule ℝ C^∞⟮I, M; ℝ⟯ := S.topologicalClosure
    have h1_Scl : (1 : C^∞⟮I, M; ℝ⟯) ∈ Scl := by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact hone_cl
    have hs_Scl : s ∈ Scl := S.le_topologicalClosure hs
    have hmem : c • (1 : C^∞⟮I, M; ℝ⟯) + s ∈ Scl := Scl.add_mem (Scl.smul_mem c h1_Scl) hs_Scl
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
    exact hmem
  rw [dense_iff_closure_eq] at hA_dense ⊢
  exact subset_antisymm (subset_univ _)
    (hA_dense ▸ closure_minimal hA_sub_cl isClosed_closure)

end NachbinDensity

/-! ### 4. Circle witness and sharpness of tangent separation -/

section CircleWitnessAndSharpness

attribute [local instance] finrank_real_complex_fact'

/-- Local `1`-dimensional charted-space instance on `Circle` for `Submonoid.unitSphere ℂ`
unification. -/
local instance circleChartedSpaceAux :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

private def circleReSmooth : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
  ⟨fun z : Circle ↦ (z : ℂ).re,
    Complex.reCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))⟩

private def circleImSmooth : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
  ⟨fun z : Circle ↦ (z : ℂ).im,
    Complex.imCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))⟩

/-- **Circle Trigonometric Density.** On `Circle`, the unital `ℝ`-subalgebra of
`C^∞⟮𝓡 1, Circle; ℝ⟯` generated by `z ↦ z.1.re` and `z ↦ z.1.im` is dense in the weak `C^∞`
Whitney topology. -/
theorem dense_adjoin_circle_re_im :
    Dense ((Algebra.adjoin ℝ
      ({⟨fun z : Circle ↦ (z : ℂ).re,
          Complex.reCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))⟩,
        ⟨fun z : Circle ↦ (z : ℂ).im,
          Complex.imCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))⟩} :
        Set C^∞⟮𝓡 1, Circle; ℝ⟯)) : Set C^∞⟮𝓡 1, Circle; ℝ⟯) := by
  let S₀ : Set C^∞⟮𝓡 1, Circle; ℝ⟯ := {circleReSmooth, circleImSmooth}
  let A : Subalgebra ℝ C^∞⟮𝓡 1, Circle; ℝ⟯ := Algebra.adjoin ℝ S₀
  apply dense_of_separatesPoints_separatesTangents A
  · intro z w hzw
    have hzw_c : (z : ℂ) ≠ (w : ℂ) := fun h ↦ hzw (Subtype.ext h)
    by_cases hre : (z : ℂ).re ≠ (w : ℂ).re
    · exact ⟨circleReSmooth, Algebra.subset_adjoin (Or.inl rfl), hre⟩
    · push Not at hre
      have him : (z : ℂ).im ≠ (w : ℂ).im := fun him ↦ hzw_c (Complex.ext hre him)
      exact ⟨circleImSmooth, Algebra.subset_adjoin (Or.inr rfl), him⟩
  · intro z v hv
    let z_sph : Metric.sphere (0 : ℂ) 1 := z
    let v_sph : TangentSpace (𝓡 1) z_sph := v
    have hinj : Injective (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z_sph) :=
      injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z_sph
    have hmap0 :
        mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z_sph
          (0 : TangentSpace (𝓡 1) z_sph) = 0 :=
      (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z_sph).map_zero
    have hu_ne : mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z_sph v_sph ≠ 0 :=
      fun h0 ↦ hv (hinj (h0.trans hmap0.symm))
    have hcoe_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z_sph :=
      (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)).mdifferentiableAt one_ne_zero
    have hre_deriv : mvfderiv (𝓡 1) circleReSmooth z v =
        (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z_sph v_sph).re :=
      Complex.reCLM.mvfderiv_comp_apply hcoe_md v_sph
    have him_deriv : mvfderiv (𝓡 1) circleImSmooth z v =
        (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z_sph v_sph).im :=
      Complex.imCLM.mvfderiv_comp_apply hcoe_md v_sph
    by_cases hre0 : (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z_sph v_sph).re ≠ 0
    · refine ⟨circleReSmooth, Algebra.subset_adjoin (Or.inl rfl), ?_⟩
      intro h0
      apply hre0
      rw [← hre_deriv, mvfderiv_apply_eq_mfderiv_apply, h0]
      rfl
    · push Not at hre0
      have him0 : (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z_sph v_sph).im ≠ 0 :=
        fun him0 ↦ hu_ne (Complex.ext hre0 him0)
      refine ⟨circleImSmooth, Algebra.subset_adjoin (Or.inr rfl), ?_⟩
      intro h0
      apply him0
      rw [← him_deriv, mvfderiv_apply_eq_mfderiv_apply, h0]
      rfl

/-- **Sharpness of Tangent Separation on `Circle`.** There exists a unital `ℝ`-subalgebra
`A₀ ≤ C^∞⟮𝓡 1, Circle; ℝ⟯` that separates all points of `Circle` (and whose image in `C(Circle, ℝ)`
is uniformly dense), yet fails `ContMDiffMap.SeparatesTangents` and is not dense in
`C^∞⟮𝓡 1, Circle; ℝ⟯` in the weak `C^∞` Whitney topology. -/
theorem exists_subalgebra_separatesPoints_not_dense_circle :
    ∃ A₀ : Subalgebra ℝ C^∞⟮𝓡 1, Circle; ℝ⟯,
      SeparatesPoints (A₀ : Set C^∞⟮𝓡 1, Circle; ℝ⟯) ∧
      Dense ((Subalgebra.map
        ({ toFun := fun f ↦ (f : C(Circle, ℝ))
           map_one' := rfl
           map_mul' := fun _ _ ↦ rfl
           map_zero' := rfl
           map_add' := fun _ _ ↦ rfl
           commutes' := fun _ ↦ rfl } : C^∞⟮𝓡 1, Circle; ℝ⟯ →ₐ[ℝ] C(Circle, ℝ)) A₀) :
        Set C(Circle, ℝ)) ∧
      ¬ SeparatesTangents (A₀ : Set C^∞⟮𝓡 1, Circle; ℝ⟯) ∧
      ¬ Dense (A₀ : Set C^∞⟮𝓡 1, Circle; ℝ⟯) := by
  let x₀ : Circle := 1
  let A₀ : Subalgebra ℝ C^∞⟮𝓡 1, Circle; ℝ⟯ :=
    { carrier := {f : C^∞⟮𝓡 1, Circle; ℝ⟯ | mvfderiv (𝓡 1) f x₀ = 0}
      mul_mem' := by
        intro f g hf hg
        have hdf : MDifferentiableAt (𝓡 1) 𝓘(ℝ) f x₀ :=
          f.contMDiff.mdifferentiableAt (by simp)
        have hdg : MDifferentiableAt (𝓡 1) 𝓘(ℝ) g x₀ :=
          g.contMDiff.mdifferentiableAt (by simp)
        have hmul := mvfderiv_mul hdf hdg
        change mvfderiv (𝓡 1) (⇑f * ⇑g) x₀ = 0
        rw [hmul, hf, hg, smul_zero, smul_zero, add_zero]
      one_mem' := by
        change mvfderiv (𝓡 1) (fun _ : Circle ↦ (1 : ℝ)) x₀ = 0
        simp [mvfderiv]
      add_mem' := by
        intro f g hf hg
        have hdf : MDifferentiableAt (𝓡 1) 𝓘(ℝ) f x₀ :=
          f.contMDiff.mdifferentiableAt (by simp)
        have hdg : MDifferentiableAt (𝓡 1) 𝓘(ℝ) g x₀ :=
          g.contMDiff.mdifferentiableAt (by simp)
        change mvfderiv (𝓡 1) (⇑f + ⇑g) x₀ = 0
        rw [mvfderiv_add hdf hdg, hf, hg, add_zero]
      zero_mem' := by
        change mvfderiv (𝓡 1) (fun _ : Circle ↦ (0 : ℝ)) x₀ = 0
        simp [mvfderiv]
      algebraMap_mem' c := by
        change mvfderiv (𝓡 1) (fun _ : Circle ↦ c) x₀ = 0
        simp [mvfderiv] }
  -- Point separation via smooth bump functions avoiding `x₀`.
  have hpt : SeparatesPoints (A₀ : Set C^∞⟮𝓡 1, Circle; ℝ⟯) := by
    intro z w hzw
    have bump_away : ∀ (p q : Circle), p ≠ x₀ → p ≠ q →
        ∃ b : C^∞⟮𝓡 1, Circle; ℝ⟯, b ∈ A₀ ∧ b p = 1 ∧ b q = 0 := by
      intro p q hp₀ hpq
      have hU : ({x₀, q}ᶜ : Set Circle) ∈ 𝓝 p :=
        (isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds
          (by simp [hp₀, hpq])
      obtain ⟨b, -, hb_supp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 1) p).mem_iff.mp hU
      let bf : C^∞⟮𝓡 1, Circle; ℝ⟯ := ⟨b, b.contMDiff⟩
      have hzero_x₀ : (bf : Circle → ℝ) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
        have hx₀_not : x₀ ∉ tsupport (bf : Circle → ℝ) := fun hx ↦ hb_supp hx (Or.inl rfl)
        exact Filter.eventually_of_mem (isClosed_tsupport _ |>.isOpen_compl.mem_nhds hx₀_not)
          fun y hy ↦ Function.notMem_support.mp fun hys ↦ hy (subset_tsupport _ hys)
      have hbf_A₀ : bf ∈ A₀ := by
        change mvfderiv (𝓡 1) bf x₀ = 0
        rw [hzero_x₀.mvfderiv_eq]
        simp [mvfderiv]
      have hbf_q : bf q = 0 := by
        by_contra hnq
        exact hb_supp (subset_tsupport _ hnq) (Or.inr rfl)
      exact ⟨bf, hbf_A₀, b.eq_one, hbf_q⟩
    by_cases hz₀ : z = x₀
    · subst hz₀
      obtain ⟨bf, hbfA₀, hbf_w, hbf_z⟩ := bump_away w x₀ hzw.symm hzw.symm
      exact ⟨bf, hbfA₀, by rw [hbf_z, hbf_w]; exact zero_ne_one⟩
    · obtain ⟨bf, hbfA₀, hbf_z, hbf_w⟩ := bump_away z w hz₀ hzw
      exact ⟨bf, hbfA₀, by rw [hbf_z, hbf_w]; exact one_ne_zero⟩
  -- Uniform density in `C(Circle, ℝ)` via Stone–Weierstrass.
  let toContAlg : C^∞⟮𝓡 1, Circle; ℝ⟯ →ₐ[ℝ] C(Circle, ℝ) :=
    { toFun := fun f ↦ (f : C(Circle, ℝ))
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hcont_sep : (Subalgebra.map toContAlg A₀).SeparatesPoints := by
    intro z w hzw
    obtain ⟨f, hfA₀, hne⟩ := hpt hzw
    exact ⟨⇑(toContAlg f), ⟨toContAlg f, Subalgebra.mem_map.mpr ⟨f, hfA₀, rfl⟩, rfl⟩, hne⟩
  have hcont_dense : Dense ((Subalgebra.map toContAlg A₀) : Set C(Circle, ℝ)) := by
    have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (Subalgebra.map toContAlg A₀) hcont_sep
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, htop]
    rfl
  -- Non-separation of tangents and non-density in `C^∞⟮𝓡 1, Circle; ℝ⟯`.
  let u₁ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (NormedSpace.fromTangentSpace (0 : ℝ)) h0
    simp [u₁] at h1
  let v₀ : TangentSpace (𝓡 1) x₀ := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 u₁
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hu₁_ne (TauCeti.injective_mfderiv_circleExp 0 (h0.trans (map_zero _).symm))
  have hnot_tan : ¬ SeparatesTangents (A₀ : Set C^∞⟮𝓡 1, Circle; ℝ⟯) := by
    intro htan
    obtain ⟨f, hfA₀, hdf⟩ := htan x₀ v₀ hv₀_ne
    have hf0 : mvfderiv (𝓡 1) f x₀ = 0 := hfA₀
    have hmfd0 : mfderiv (𝓡 1) 𝓘(ℝ) f x₀ = 0 := TauCeti.mvfderiv_eq_zero_iff.mp hf0
    rw [hmfd0, zero_apply] at hdf
    exact hdf rfl
  -- Show `circleImSmooth ∉ closure A₀` using continuity of `chartIteratedFDeriv` at `(x₀, 1)`.
  have hnot_dense : ¬ Dense (A₀ : Set C^∞⟮𝓡 1, Circle; ℝ⟯) := by
    intro hdense
    let z₀_chart : (extChartAt (𝓡 1) x₀).target :=
      ⟨extChartAt (𝓡 1) x₀ x₀, mem_extChartAt_target x₀⟩
    let ev1 : C^∞⟮𝓡 1, Circle; ℝ⟯ → (EuclideanSpace ℝ (Fin 1) [×1]→L[ℝ] ℝ) :=
      fun f ↦ chartIteratedFDeriv (n := (⊤ : ℕ∞)) f x₀ 1 (by simp) z₀_chart
    have hev1_cont : Continuous ev1 :=
      (continuous_eval_const z₀_chart).comp
        (continuous_chartIteratedFDeriv (n := (⊤ : ℕ∞)) x₀ 1 (by simp))
    have hev1_eq_fderiv : ∀ (f : C^∞⟮𝓡 1, Circle; ℝ⟯) (w : EuclideanSpace ℝ (Fin 1)),
        ev1 f (fun _ : Fin 1 ↦ w) =
          fderiv ℝ (f ∘ (extChartAt (𝓡 1) x₀).symm) (extChartAt (𝓡 1) x₀ x₀) w := by
      intro f w
      have hf_diff : DifferentiableAt ℝ (f ∘ (extChartAt (𝓡 1) x₀).symm)
          (extChartAt (𝓡 1) x₀ x₀) :=
        ((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn.contDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))).differentiableAt
          (by simp)
      dsimp only [ev1, z₀_chart]
      rw [chartIteratedFDeriv_self_target_apply,
        iteratedFDerivWithin_one_apply
          ((uniqueDiffOn_extChartAt_target x₀) _ (mem_extChartAt_target x₀)),
        fderivWithin_eq_fderiv
          ((isOpen_extChartAt_target x₀).uniqueDiffWithinAt (mem_extChartAt_target x₀)) hf_diff]
    have hev1_A₀ : ∀ f ∈ A₀, ev1 f = 0 := by
      intro f hfA₀
      have hfd0 : fderiv ℝ (f ∘ (extChartAt (𝓡 1) x₀).symm) (extChartAt (𝓡 1) x₀ x₀) = 0 :=
        (TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
          (IsManifold.chart_mem_maximalAtlas (x₀ : Metric.sphere (0 : ℂ) 1))
          (mem_chart_source _ (x₀ : Metric.sphere (0 : ℂ) 1))).mp hfA₀
      ext u
      have hu_eq : u = fun _ : Fin 1 ↦ u 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hu_eq, hev1_eq_fderiv, hfd0, zero_apply, zero_apply]
    have hcl_zero : ∀ f ∈ closure (A₀ : Set C^∞⟮𝓡 1, Circle; ℝ⟯), ev1 f = 0 := by
      have hclosed : IsClosed {f : C^∞⟮𝓡 1, Circle; ℝ⟯ | ev1 f = 0} :=
        isClosed_eq hev1_cont continuous_const
      exact fun f hf ↦ closure_minimal (fun g hg ↦ hev1_A₀ g hg) hclosed hf
    have him_zero : ev1 circleImSmooth = 0 := hcl_zero circleImSmooth (hdense circleImSmooth)
    have him_mv : mvfderiv (𝓡 1) circleImSmooth x₀ = 0 := by
      refine (TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
        (IsManifold.chart_mem_maximalAtlas (x₀ : Metric.sphere (0 : ℂ) 1))
        (mem_chart_source _ (x₀ : Metric.sphere (0 : ℂ) 1))).mpr ?_
      ext w
      change fderiv ℝ (circleImSmooth ∘ (extChartAt (𝓡 1) x₀).symm)
        (extChartAt (𝓡 1) x₀ x₀) w = 0
      rw [← hev1_eq_fderiv, him_zero, zero_apply]
    have him_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ) circleImSmooth (Circle.exp 0) :=
      circleImSmooth.contMDiff.mdifferentiableAt (by simp)
    have hsin : (circleImSmooth : Circle → ℝ) ∘ Circle.exp = Real.sin := by
      ext t
      change (Circle.exp t : ℂ).im = Real.sin t
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hspan := TauCeti.toSpanSingleton_deriv_comp_circleExp (t := 0) him_md
    have hderiv_sin : deriv Real.sin 0 = 1 := by
      have hd := (Real.hasDerivAt_sin 0).deriv
      rwa [Real.cos_zero] at hd
    rw [hsin, hderiv_sin] at hspan
    have hx₀_eq : Circle.exp 0 = x₀ := by simp [x₀]
    have hmfd0 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) circleImSmooth (Circle.exp 0) = 0 := by
      rw [hx₀_eq]
      exact TauCeti.mvfderiv_eq_zero_iff.mp him_mv
    have hspan0 : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = 0 := by
      rw [hspan, hmfd0]
      ext
      rfl
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hspan0
    simp at h
  exact ⟨A₀, hpt, hcont_dense, hnot_tan, hnot_dense⟩

end CircleWitnessAndSharpness

end ContMDiffMap
