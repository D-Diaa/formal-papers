module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalFrame

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Smooth Orthonormal $\mathrm{b}$-Cotangent Fiber Frames

Constructs the smooth embedding of the local $\mathrm{b}$-cotangent fibers into
`AdaptedAtlas.FiberAmbient`, smooth well-founded Gram–Schmidt orthonormalization `gsVec`,
smooth orthonormal fiber frames `orthoFrame`/`orthoFrameAdj`, the chart-independent fiber
projection `fiberProj`, smooth orthogonal frame transitions `orthoRot`, and the smooth
invertible frame matrix `cotFrameMat` relating $\mathrm{b}$-cotangent coordinates to
orthonormal fiber coordinates.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.gsVec`,
  `Microlocal.SemiclassicalAnalysis.gsVec_orthonormal`,
  `Microlocal.SemiclassicalAnalysis.span_range_gsVec_eq`,
  `Microlocal.SemiclassicalAnalysis.gsVec_contMDiffOn`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.FiberAmbient`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.cotEmbed`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.cotEmbed_bCotrans`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.cotEmbed_injective`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.orthoVec`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.orthoFrame`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.orthoFrameAdj`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.fiberProj`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.orthoRot`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.cotFrameMat`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.cotFrameMat_inv_contMDiffOn`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.cotFrameMat_trans`.
-/

public section

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff Matrix RealInnerProductSpace

namespace Microlocal

namespace SemiclassicalAnalysis

universe u

section GramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contMDiffOn_finset_sum {EM HM M ι F : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Finset ι} {f : ι → M → F} {U : Set M}
    (hf : ∀ i ∈ s, ContMDiffOn I 𝓘(ℝ, F) ∞ (f i) U) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (contMDiffOn_const (c := (0 : F)))
  | insert a s ha ih =>
    have h1 : ContMDiffOn I 𝓘(ℝ, F) ∞ (f a) U := hf a (Finset.mem_insert_self a s)
    have h2 : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun x ↦ ∑ i ∈ s, f i x) U :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma contMDiffOn_finset_prod {EM HM M ι : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {s : Finset ι} {f : ι → M → ℝ} {U : Set M}
    (hf : ∀ i ∈ s, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using (contMDiffOn_const (c := (1 : ℝ)))
  | insert a s ha ih =>
    have h1 : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f a) U := hf a (Finset.mem_insert_self a s)
    have h2 : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ∏ i ∈ s, f i x) U :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = f a * fun x ↦ ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact h1.mul h2

/-- Well-founded Gram–Schmidt orthonormalization of a finite family `v : Fin (n + 1) → E`. -/
def gsVec {n : ℕ} (v : Fin (n + 1) → E) : ℕ → E
  | m =>
    if hm : m < n + 1 then
      let u := v ⟨m, hm⟩ - ∑ j : Fin m, ⟪gsVec v j.val, v ⟨m, hm⟩⟫ • gsVec v j.val
      ‖u‖⁻¹ • u
    else 0

/-- Unfolding equation for `gsVec v m` when `m < n + 1`. -/
lemma gsVec_eq {n : ℕ} (v : Fin (n + 1) → E) {m : ℕ} (hm : m < n + 1) :
    gsVec v m =
      let u := v ⟨m, hm⟩ - ∑ j : Fin m, ⟪gsVec v j.val, v ⟨m, hm⟩⟫ • gsVec v j.val
      ‖u‖⁻¹ • u := by
  rw [gsVec]
  simp only [hm, ↓reduceDIte]

/-- Each Gram–Schmidt vector `gsVec v m` lies in the span of $\{v_0, \dots, v_m\}$. -/
lemma gsVec_mem_span {n : ℕ} (v : Fin (n + 1) → E) :
    ∀ m (_ : m < n + 1),
      gsVec v m ∈ Submodule.span ℝ {w : E | ∃ j : Fin (n + 1), j.val ≤ m ∧ w = v j} := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rw [gsVec_eq v hm]
    dsimp only
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.subset_span ⟨⟨m, hm⟩, le_rfl, rfl⟩
    · refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      have hjlt : j.val < m := j.isLt
      have hsub : Submodule.span ℝ {w : E | ∃ k : Fin (n + 1), k.val ≤ j.val ∧ w = v k} ≤
          Submodule.span ℝ {w : E | ∃ k : Fin (n + 1), k.val ≤ m ∧ w = v k} :=
        Submodule.span_mono fun _ ⟨k, hk, hw⟩ ↦ ⟨k, hk.trans hjlt.le, hw⟩
      exact hsub (ih j.val hjlt (hjlt.trans hm))

/-- For linearly independent `v`, the unnormalized Gram–Schmidt residual at step `m` is nonzero. -/
lemma gsVec_raw_ne_zero {n : ℕ} {v : Fin (n + 1) → E} (hli : LinearIndependent ℝ v)
    {m : ℕ} (hm : m < n + 1) :
    v ⟨m, hm⟩ - ∑ j : Fin m, ⟪gsVec v j.val, v ⟨m, hm⟩⟫ • gsVec v j.val ≠ 0 := by
  intro h0
  have heq : v ⟨m, hm⟩ = ∑ j : Fin m, ⟪gsVec v j.val, v ⟨m, hm⟩⟫ • gsVec v j.val :=
    sub_eq_zero.mp h0
  have hmem : v ⟨m, hm⟩ ∈ Submodule.span ℝ (v '' {k : Fin (n + 1) | k ≠ ⟨m, hm⟩}) := by
    rw [heq]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have hgj := gsVec_mem_span v j.val (j.isLt.trans hm)
    have hsub : Submodule.span ℝ {w : E | ∃ k : Fin (n + 1), k.val ≤ j.val ∧ w = v k} ≤
        Submodule.span ℝ (v '' {k : Fin (n + 1) | k ≠ ⟨m, hm⟩}) := by
      refine Submodule.span_mono ?_
      rintro w ⟨k, hk, rfl⟩
      refine ⟨k, ?_, rfl⟩
      intro hkm
      have : k.val = m := congrArg Fin.val hkm
      omega
    exact hsub hgj
  exact (linearIndependent_iff_notMem_span.mp hli ⟨m, hm⟩) (by simpa [Set.image] using hmem)

/-- Pairwise inner products of the Gram–Schmidt vectors `gsVec v` for `i ≤ m < n + 1`. -/
lemma gsVec_inner_eq {n : ℕ} {v : Fin (n + 1) → E} (hli : LinearIndependent ℝ v) :
    ∀ m (_ : m < n + 1) i (_ : i ≤ m),
      ⟪gsVec v i, gsVec v m⟫ = if i = m then 1 else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm i him
    set u := v ⟨m, hm⟩ - ∑ j : Fin m, ⟪gsVec v j.val, v ⟨m, hm⟩⟫ • gsVec v j.val
    have hu_ne : u ≠ 0 := gsVec_raw_ne_zero hli hm
    have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
    have hgm : gsVec v m = ‖u‖⁻¹ • u := gsVec_eq v hm
    rcases lt_or_eq_of_le him with hilt | rfl
    · simp only [hilt.ne, ↓reduceIte]
      rw [hgm, real_inner_smul_right, inner_sub_right, inner_sum]
      have hsum : ∑ j : Fin m, ⟪gsVec v i, ⟪gsVec v j.val, v ⟨m, hm⟩⟫ • gsVec v j.val⟫ =
          ⟪gsVec v i, v ⟨m, hm⟩⟫ := by
        rw [Finset.sum_eq_single ⟨i, hilt⟩]
        · rw [real_inner_smul_right, ih i hilt (hilt.trans hm) i le_rfl]
          simp
        · intro j _ hji
          rw [real_inner_smul_right]
          have hne : j.val ≠ i := fun h ↦ hji (Fin.ext h)
          have horth : ⟪gsVec v i, gsVec v j.val⟫ = 0 := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [real_inner_comm, ih i hilt (hilt.trans hm) j.val hlt.le]
              simp only [hlt.ne, ↓reduceIte]
            · rw [ih j.val j.isLt (j.isLt.trans hm) i hgt.le]
              simp only [hgt.ne, ↓reduceIte]
          rw [horth, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, sub_self, mul_zero]
    · simp only [↓reduceIte]
      rw [hgm, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm_ne]

/-- The Gram–Schmidt family `fun a ↦ gsVec v a.val` is orthonormal when `v` is linearly
independent. -/
lemma gsVec_orthonormal {n : ℕ} {v : Fin (n + 1) → E} (hli : LinearIndependent ℝ v) :
    Orthonormal ℝ (fun a : Fin (n + 1) ↦ gsVec v a.val) := by
  rw [orthonormal_iff_ite]
  intro a b
  rcases le_total a.val b.val with hab | hba
  · rw [gsVec_inner_eq hli b.val b.isLt a.val hab]
    by_cases h : a = b
    · subst h; simp
    · have hne : a.val ≠ b.val := fun hv ↦ h (Fin.ext hv)
      simp [h, hne]
  · rw [real_inner_comm, gsVec_inner_eq hli a.val a.isLt b.val hba]
    by_cases h : a = b
    · subst h; simp
    · have hne : b.val ≠ a.val := fun hv ↦ h (Fin.ext hv.symm)
      simp [h, hne]

/-- For linearly independent `v`, the Gram–Schmidt family spans the same subspace as `v`. -/
lemma span_range_gsVec_eq {n : ℕ} {v : Fin (n + 1) → E} (hli : LinearIndependent ℝ v) :
    Submodule.span ℝ (Set.range (fun a : Fin (n + 1) ↦ gsVec v a.val)) =
      Submodule.span ℝ (Set.range v) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have hmem := gsVec_mem_span v a.val a.isLt
    have hsub : Submodule.span ℝ {w : E | ∃ j : Fin (n + 1), j.val ≤ a.val ∧ w = v j} ≤
        Submodule.span ℝ (Set.range v) :=
      Submodule.span_mono fun _ ⟨j, _, hw⟩ ↦ ⟨j, hw.symm⟩
    exact hsub hmem
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have haux : ∀ m (hm : m < n + 1),
        v ⟨m, hm⟩ ∈ Submodule.span ℝ (Set.range (fun b : Fin (n + 1) ↦ gsVec v b.val)) := by
      intro m hm
      set u := v ⟨m, hm⟩ - ∑ j : Fin m, ⟪gsVec v j.val, v ⟨m, hm⟩⟫ • gsVec v j.val
      have hu_ne : u ≠ 0 := gsVec_raw_ne_zero hli hm
      have hgm : gsVec v m = ‖u‖⁻¹ • u := gsVec_eq v hm
      have hu_eq : u = ‖u‖ • gsVec v m := by
        rw [hgm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne), one_smul]
      have hv_eq : v ⟨m, hm⟩ =
          ‖u‖ • gsVec v m + ∑ j : Fin m, ⟪gsVec v j.val, v ⟨m, hm⟩⟫ • gsVec v j.val := by
        rw [← hu_eq]; dsimp only [u]; abel
      rw [hv_eq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩))
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨⟨j.val, j.isLt.trans hm⟩, rfl⟩
    exact haux a.val a.isLt

/-- Two orthonormal families with the same span induce the same orthogonal projection. -/
lemma orthonormal_proj_eq_of_span_eq {n : ℕ} {e f : Fin (n + 1) → E}
    (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hspan : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range f)) (v : E) :
    ∑ a : Fin (n + 1), ⟪e a, v⟫ • e a = ∑ a : Fin (n + 1), ⟪f a, v⟫ • f a := by
  set pe := ∑ a : Fin (n + 1), ⟪e a, v⟫ • e a
  set pf := ∑ a : Fin (n + 1), ⟪f a, v⟫ • f a
  have hpe_mem : pe ∈ Submodule.span ℝ (Set.range e) :=
    Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hpf_mem : pf ∈ Submodule.span ℝ (Set.range e) := by
    rw [hspan]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hdiff_mem : pe - pf ∈ Submodule.span ℝ (Set.range e) := Submodule.sub_mem _ hpe_mem hpf_mem
  have horth_e : ∀ w ∈ Submodule.span ℝ (Set.range e), ⟪w, v - pe⟫ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ a : Fin (n + 1), ⟪e b, ⟪e a, v⟫ • e a⟫ = ⟪e b, v⟫ := by
        rw [Finset.sum_eq_single b]
        · rw [real_inner_smul_right, (orthonormal_iff_ite.mp he) b b]
          simp
        · intro a _ hab
          rw [real_inner_smul_right, (orthonormal_iff_ite.mp he) b a]
          simp [Ne.symm hab]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hsum, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have horth_f : ∀ w ∈ Submodule.span ℝ (Set.range e), ⟪w, v - pf⟫ = 0 := by
    intro w hw
    rw [hspan] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ a : Fin (n + 1), ⟪f b, ⟪f a, v⟫ • f a⟫ = ⟪f b, v⟫ := by
        rw [Finset.sum_eq_single b]
        · rw [real_inner_smul_right, (orthonormal_iff_ite.mp hf) b b]
          simp
        · intro a _ hab
          rw [real_inner_smul_right, (orthonormal_iff_ite.mp hf) b a]
          simp [Ne.symm hab]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hsum, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hinner0 : ⟪pe - pf, pe - pf⟫ = 0 := by
    have hsplit : pe - pf = (v - pf) - (v - pe) := by abel
    have hrew : ⟪pe - pf, pe - pf⟫ = ⟪pe - pf, (v - pf) - (v - pe)⟫ :=
      congrArg (inner ℝ (pe - pf)) hsplit
    rw [hrew, inner_sub_right, horth_f _ hdiff_mem, horth_e _ hdiff_mem, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)

/-- Gram–Schmidt orthonormalization preserves smoothness on `U` for any smooth, pointwise
linearly independent family `v : Fin (n + 1) → M → E`. -/
lemma gsVec_contMDiffOn {n : ℕ} {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {v : Fin (n + 1) → M → E} {U : Set M}
    (hv : ∀ b : Fin (n + 1), ContMDiffOn I 𝓘(ℝ, E) ∞ (v b) U)
    (hli : ∀ x ∈ U, LinearIndependent ℝ (fun b ↦ v b x)) :
    ∀ m (_ : m < n + 1), ContMDiffOn I 𝓘(ℝ, E) ∞ (fun x ↦ gsVec (fun b ↦ v b x) m) U := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let u : M → E := fun x ↦
      v ⟨m, hm⟩ x - ∑ j : Fin m, ⟪gsVec (fun b ↦ v b x) j.val, v ⟨m, hm⟩ x⟫ •
        gsVec (fun b ↦ v b x) j.val
    have hu_cd : ContMDiffOn I 𝓘(ℝ, E) ∞ u U := by
      refine (hv ⟨m, hm⟩).sub (contMDiffOn_finset_sum fun j _ ↦ ?_)
      have hgj := ih j.val j.isLt (j.isLt.trans hm)
      have hinner : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun x ↦ ⟪gsVec (fun b ↦ v b x) j.val, v ⟨m, hm⟩ x⟫) U :=
        (contDiff_inner (𝕜 := ℝ)).contMDiff.comp_contMDiffOn (hgj.prodMk_space (hv ⟨m, hm⟩))
      exact hinner.smul hgj
    have hu_ne : ∀ x ∈ U, u x ≠ 0 := fun x hx ↦ gsVec_raw_ne_zero (hli x hx) hm
    have hnorm_cd : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ‖u x‖) U := fun x hx ↦
      (contDiffAt_norm ℝ (hu_ne x hx)).contMDiffAt.comp_contMDiffWithinAt x (hu_cd x hx)
    have hinv_cd : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ‖u x‖⁻¹) U :=
      hnorm_cd.inv₀ fun x hx ↦ norm_ne_zero_iff.mpr (hu_ne x hx)
    refine (hinv_cd.smul hu_cd).congr fun x _ ↦ ?_
    exact gsVec_eq (fun b ↦ v b x) hm

end GramSchmidt

namespace AdaptedAtlas

section FiberFrame

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Ambient Euclidean space into which the $\mathrm{b}$-cotangent bundle embeds smoothly. -/
abbrev FiberAmbient := EuclideanSpace ℝ (Fin A.card × Fin (n + 1))

/-- Matrix entry of the global cotangent embedding on chart `k`. -/
def cotEmbedEntry (k : Fin A.card) (x : X) (p : Fin A.card × Fin (n + 1)) (b : Fin (n + 1)) : ℝ :=
  Set.indicator (A.chartOpen p.1) (fun y ↦ A.chi p.1 y * A.bCotrans p.1 k y p.2 b) x

/-- The `b`-th column vector of the global cotangent embedding over chart `k`. -/
def cotEmbedVec (k : Fin A.card) (x : X) (b : Fin (n + 1)) : A.FiberAmbient :=
  WithLp.toLp 2 fun p ↦ A.cotEmbedEntry k x p b

/-- Linear embedding of the local $\mathrm{b}$-cotangent fiber $\mathbb{R}^{n+1}$ on chart `k`
into `FiberAmbient A`. -/
def cotEmbed (k : Fin A.card) (x : X) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] A.FiberAmbient :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ WithLp.toLp 2 fun p ↦ ∑ b : Fin (n + 1), A.cotEmbedEntry k x p b * η b
      map_add' := fun η₁ η₂ ↦ by
        ext p; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c η ↦ by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring }

@[simp] lemma cotEmbed_apply (k : Fin A.card) (x : X) (η : EuclideanSpace ℝ (Fin (n + 1)))
    (p : Fin A.card × Fin (n + 1)) :
    (A.cotEmbed k x η) p = ∑ b : Fin (n + 1), A.cotEmbedEntry k x p b * η b := by
  unfold cotEmbed; rfl

/-- Expansion of `cotEmbed k x η` as a linear combination of the column vectors
`cotEmbedVec k x b`. -/
lemma cotEmbed_eq_sum_cotEmbedVec (k : Fin A.card) (x : X) (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.cotEmbed k x η = ∑ b : Fin (n + 1), η b • A.cotEmbedVec k x b := by
  ext p
  rw [cotEmbed_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, cotEmbedVec, mul_comm]

/-- Evaluating `cotEmbed k x` on the `b`-th standard basis vector yields `cotEmbedVec k x b`. -/
lemma cotEmbed_single (k : Fin A.card) (x : X) (b : Fin (n + 1)) :
    A.cotEmbed k x (EuclideanSpace.single b (1 : ℝ)) = A.cotEmbedVec k x b := by
  rw [A.cotEmbed_eq_sum_cotEmbedVec, Finset.sum_eq_single b]
  · simp
  · intro c _ hcb; simp [hcb]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Each entry of the global cotangent embedding matrix is smooth on `chartOpen k`. -/
lemma cotEmbedEntry_contMDiffOn (k : Fin A.card) (p : Fin A.card × Fin (n + 1)) (b : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ A.cotEmbedEntry k x p b) (A.chartOpen k) := by
  intro x hxk
  by_cases hxp : x ∈ A.chartOpen p.1
  · have hopen : IsOpen (A.chartOpen p.1 ∩ A.chartOpen k) :=
      (A.isOpen_chartOpen p.1).inter (A.isOpen_chartOpen k)
    have hcd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ A.chi p.1 y * A.bCotrans p.1 k y p.2 b)
        (A.chartOpen p.1 ∩ A.chartOpen k) :=
      (A.chi p.1).contMDiff.contMDiffOn.mul (A.bCotrans_contMDiffOn p.1 k p.2 b)
    refine ((hcd x ⟨hxp, hxk⟩).contMDiffAt (hopen.mem_nhds ⟨hxp, hxk⟩)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((A.isOpen_chartOpen p.1).mem_nhds hxp) fun y hy ↦ ?_)
      |>.contMDiffWithinAt
    exact Set.indicator_of_mem hy _
  · have hnot : x ∉ tsupport (A.chi p.1) := fun h ↦ hxp (A.tsupport_chi_subset p.1 h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isClosed_tsupport (A.chi p.1)).isOpen_compl.mem_nhds hnot)
        fun y hy ↦ ?_) |>.contMDiffWithinAt
    have h0 : A.chi p.1 y = 0 := image_eq_zero_of_notMem_tsupport hy
    unfold cotEmbedEntry
    by_cases hyp : y ∈ A.chartOpen p.1
    · rw [Set.indicator_of_mem hyp, h0, zero_mul]
    · rw [Set.indicator_of_notMem hyp]

/-- Each column vector `cotEmbedVec k · b` of the cotangent embedding is smooth on
`chartOpen k`. -/
lemma cotEmbedVec_contMDiffOn (k : Fin A.card) (b : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, A.FiberAmbient) ∞ (fun x ↦ A.cotEmbedVec k x b)
      (A.chartOpen k) := by
  have heq : (fun x ↦ A.cotEmbedVec k x b) =
      fun x ↦ ∑ p : Fin A.card × Fin (n + 1),
        A.cotEmbedEntry k x p b • EuclideanSpace.single p (1 : ℝ) := by
    funext x; ext p
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single p]
    · simp [cotEmbedVec]
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [heq]
  exact contMDiffOn_finset_sum fun p _ ↦
    (A.cotEmbedEntry_contMDiffOn k p b).smul contMDiffOn_const

/-- Equivariance of the cotangent embedding under the $\mathrm{b}$-cotangent cocycle `bCotrans`
on $W_k \cap W_j$. -/
lemma cotEmbed_bCotrans {k j : Fin A.card} {x : X}
    (hxk : x ∈ A.chartOpen k) (hxj : x ∈ A.chartOpen j) (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.cotEmbed k x (WithLp.toLp 2 (A.bCotrans k j x *ᵥ η)) = A.cotEmbed j x η := by
  ext ⟨i, a⟩
  simp only [cotEmbed_apply, cotEmbedEntry, Matrix.mulVec, dotProduct]
  by_cases hxi : x ∈ A.chartOpen i
  · simp only [Set.indicator_of_mem hxi]
    calc ∑ b : Fin (n + 1), A.chi i x * A.bCotrans i k x a b *
            ∑ c : Fin (n + 1), A.bCotrans k j x b c * η c
        = A.chi i x * ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
            A.bCotrans i k x a b * A.bCotrans k j x b c * η c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = A.chi i x * ∑ c : Fin (n + 1),
            (∑ b : Fin (n + 1), A.bCotrans i k x a b * A.bCotrans k j x b c) * η c := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ c : Fin (n + 1), A.chi i x * A.bCotrans i j x a c * η c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hmul := congrArg (fun M : Matrix _ _ ℝ ↦ M a c) (A.bCotrans_mul hxi hxk hxj)
          rw [Matrix.mul_apply] at hmul
          rw [hmul]; ring
  · simp [Set.indicator_of_notMem hxi]

/-- The local $\mathrm{b}$-cotangent embedding `cotEmbed k x` is injective on `chartOpen k`. -/
lemma cotEmbed_injective {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k) :
    Function.Injective (A.cotEmbed k x) := by
  rw [injective_iff_map_eq_zero]
  intro η hη
  obtain ⟨i, hi⟩ : ∃ i : Fin A.card, A.chi i x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ i : Fin A.card, (A.chi i x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hnone i, zero_pow two_ne_zero]
    linarith [A.sum_chi_sq x]
  have hxi : x ∈ A.chartOpen i := A.tsupport_chi_subset i (subset_tsupport _ hi)
  have hmv : A.bCotrans i k x *ᵥ (η : Fin (n + 1) → ℝ) = 0 := by
    ext a
    have h0 := congrArg (fun v : A.FiberAmbient ↦ v (i, a)) hη
    simp only [cotEmbed_apply, cotEmbedEntry, Set.indicator_of_mem hxi, PiLp.zero_apply] at h0
    have hmul : A.chi i x * (A.bCotrans i k x *ᵥ (η : Fin (n + 1) → ℝ)) a = 0 := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      simpa only [mul_assoc] using h0
    exact (mul_eq_zero.mp hmul).resolve_left hi
  have hη0 : (η : Fin (n + 1) → ℝ) = 0 := by
    have h1 := congrArg (A.bCotrans k i x *ᵥ ·) hmv
    rw [Matrix.mulVec_mulVec, A.bCotrans_mul hxk hxi hxk, A.bCotrans_self hxk,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  ext a; exact congrFun hη0 a

/-- The column vectors `cotEmbedVec k x` are linearly independent over $\mathbb{R}$ for
$x \in W_k$. -/
lemma cotEmbedVec_linearIndependent {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k) :
    LinearIndependent ℝ (A.cotEmbedVec k x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : A.cotEmbed k x (WithLp.toLp 2 c) = 0 := by
    rw [A.cotEmbed_eq_sum_cotEmbedVec]; exact hc
  have hzero : WithLp.toLp 2 c = 0 := A.cotEmbed_injective hxk (h0.trans (map_zero _).symm)
  intro a; exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v a) hzero

/-- Orthonormal Gram–Schmidt $\mathrm{b}$-cotangent frame vectors in `FiberAmbient A`
over chart `k`. -/
def orthoVec (k : Fin A.card) (x : X) (a : Fin (n + 1)) : A.FiberAmbient :=
  gsVec (A.cotEmbedVec k x) a.val

/-- The Gram–Schmidt fiber frame vectors `orthoVec k x` are orthonormal on `chartOpen k`. -/
lemma orthoVec_orthonormal {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k) :
    Orthonormal ℝ (A.orthoVec k x) :=
  gsVec_orthonormal (A.cotEmbedVec_linearIndependent hxk)

/-- Each orthonormal fiber frame vector `orthoVec k · a` is smooth on `chartOpen k`. -/
lemma orthoVec_contMDiffOn (k : Fin A.card) (a : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, A.FiberAmbient) ∞ (fun x ↦ A.orthoVec k x a)
      (A.chartOpen k) :=
  gsVec_contMDiffOn (fun b ↦ A.cotEmbedVec_contMDiffOn k b)
    (fun _ hx ↦ A.cotEmbedVec_linearIndependent hx) a.val a.isLt

/-- The orthonormal frame `orthoVec k x` spans the same fiber subspace as `cotEmbedVec k x`. -/
lemma span_range_orthoVec {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k) :
    Submodule.span ℝ (Set.range (A.orthoVec k x)) =
      Submodule.span ℝ (Set.range (A.cotEmbedVec k x)) :=
  span_range_gsVec_eq (A.cotEmbedVec_linearIndependent hxk)

/-- The embedded $\mathrm{b}$-cotangent fiber subspace is independent of the chart on
$W_j \cap W_k$. -/
lemma span_range_cotEmbedVec_eq {j k : Fin A.card} {x : X}
    (hxj : x ∈ A.chartOpen j) (hxk : x ∈ A.chartOpen k) :
    Submodule.span ℝ (Set.range (A.cotEmbedVec j x)) =
      Submodule.span ℝ (Set.range (A.cotEmbedVec k x)) := by
  have hle : ∀ {i l : Fin A.card}, x ∈ A.chartOpen i → x ∈ A.chartOpen l →
      Submodule.span ℝ (Set.range (A.cotEmbedVec i x)) ≤
        Submodule.span ℝ (Set.range (A.cotEmbedVec l x)) := by
    intro i l hxi hxl
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [← A.cotEmbed_single i x b, ← A.cotEmbed_bCotrans hxl hxi,
      A.cotEmbed_eq_sum_cotEmbedVec]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  exact le_antisymm (hle hxj hxk) (hle hxk hxj)

/-- Isometric linear embedding of $\mathbb{R}^{n+1}$ into `FiberAmbient A` via `orthoVec k x`. -/
def orthoFrame (k : Fin A.card) (x : X) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] A.FiberAmbient :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ ∑ a : Fin (n + 1), ξ a • A.orthoVec k x a
      map_add' := fun ξ₁ ξ₂ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ξ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }

/-- Adjoint projection from `FiberAmbient A` to $\mathbb{R}^{n+1}$ via `orthoVec k x`. -/
def orthoFrameAdj (k : Fin A.card) (x : X) :
    A.FiberAmbient →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun a ↦ ⟪A.orthoVec k x a, v⟫
      map_add' := fun v₁ v₂ ↦ by ext a; simp [inner_add_right]
      map_smul' := fun c v ↦ by ext a; simp [real_inner_smul_right] }

@[simp] lemma orthoFrame_apply (k : Fin A.card) (x : X) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    A.orthoFrame k x ξ = ∑ a : Fin (n + 1), ξ a • A.orthoVec k x a := by
  unfold orthoFrame; rfl

@[simp] lemma orthoFrameAdj_apply (k : Fin A.card) (x : X) (v : A.FiberAmbient)
    (a : Fin (n + 1)) :
    (A.orthoFrameAdj k x v) a = ⟪A.orthoVec k x a, v⟫ := by
  unfold orthoFrameAdj; rfl

/-- Left-inverse identity $O_k(x)^* O_k(x) = \mathrm{id}$ on `chartOpen k`. -/
lemma orthoFrameAdj_orthoFrame {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    A.orthoFrameAdj k x (A.orthoFrame k x ξ) = ξ := by
  ext a
  rw [orthoFrameAdj_apply, orthoFrame_apply, inner_sum, Finset.sum_eq_single a]
  · rw [real_inner_smul_right, (orthonormal_iff_ite.mp (A.orthoVec_orthonormal hxk)) a a]
    simp
  · intro b _ hba
    rw [real_inner_smul_right, (orthonormal_iff_ite.mp (A.orthoVec_orthonormal hxk)) a b]
    simp [Ne.symm hba]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- The orthonormal frame map `orthoFrame k x` is an isometry on `chartOpen k`. -/
lemma norm_orthoFrame {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖A.orthoFrame k x ξ‖ = ‖ξ‖ := by
  have hsq : ‖A.orthoFrame k x ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, orthoFrame_apply, sum_inner, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single a]
    · rw [real_inner_smul_right, (orthonormal_iff_ite.mp (A.orthoVec_orthonormal hxk)) a a]
      simp [Real.norm_eq_abs, sq]
    · intro b _ hba
      rw [real_inner_smul_right, (orthonormal_iff_ite.mp (A.orthoVec_orthonormal hxk)) a b]
      simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  nlinarith [norm_nonneg (A.orthoFrame k x ξ), norm_nonneg ξ]

/-- Chart independence of the orthogonal fiber projection $O_k(x) O_k(x)^*$ on $W_j \cap W_k$. -/
lemma orthoFrame_orthoFrameAdj_eq {j k : Fin A.card} {x : X}
    (hxj : x ∈ A.chartOpen j) (hxk : x ∈ A.chartOpen k) (v : A.FiberAmbient) :
    A.orthoFrame j x (A.orthoFrameAdj j x v) = A.orthoFrame k x (A.orthoFrameAdj k x v) := by
  have hspan : Submodule.span ℝ (Set.range (A.orthoVec j x)) =
      Submodule.span ℝ (Set.range (A.orthoVec k x)) := by
    rw [A.span_range_orthoVec hxj, A.span_range_orthoVec hxk,
      A.span_range_cotEmbedVec_eq hxj hxk]
  exact orthonormal_proj_eq_of_span_eq (A.orthoVec_orthonormal hxj)
    (A.orthoVec_orthonormal hxk) hspan v

/-- Chart-independent orthogonal projection onto the embedded $\mathrm{b}$-cotangent fiber
over `x`. -/
def fiberProj (x : X) (v : A.FiberAmbient) : A.FiberAmbient :=
  let k := Classical.choose (A.exists_mem_chartOpen x)
  A.orthoFrame k x (A.orthoFrameAdj k x v)

/-- On any chart open set `chartOpen k`, `fiberProj x` equals $O_k(x) O_k(x)^*$. -/
lemma fiberProj_eq_of_mem_chartOpen {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k)
    (v : A.FiberAmbient) :
    A.fiberProj x v = A.orthoFrame k x (A.orthoFrameAdj k x v) :=
  A.orthoFrame_orthoFrameAdj_eq (Classical.choose_spec (A.exists_mem_chartOpen x)) hxk v

/-- The fiber projection `fiberProj x` fixes the range of `orthoFrame k x` for $x \in W_k$. -/
lemma fiberProj_orthoFrame {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    A.fiberProj x (A.orthoFrame k x ξ) = A.orthoFrame k x ξ := by
  rw [A.fiberProj_eq_of_mem_chartOpen hxk, A.orthoFrameAdj_orthoFrame hxk]

/-- The fiber projection `fiberProj x` maps `0` to `0`. -/
lemma fiberProj_zero (x : X) : A.fiberProj x 0 = 0 := by
  obtain ⟨k, hxk⟩ := A.exists_mem_chartOpen x
  rw [A.fiberProj_eq_of_mem_chartOpen hxk, map_zero, map_zero]

/-- On the embedded fiber at $x \in W_k$, the adjoint frame map `orthoFrameAdj k x` preserves
the Euclidean norm. -/
lemma norm_orthoFrameAdj_of_fiberProj {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k)
    {v : A.FiberAmbient} (hv : A.fiberProj x v = v) :
    ‖A.orthoFrameAdj k x v‖ = ‖v‖ := by
  rw [← A.norm_orthoFrame hxk, ← A.fiberProj_eq_of_mem_chartOpen hxk, hv]

/-- Joint continuity of the fiber projection `(x, v) ↦ fiberProj x v` on
$X \times \mathrm{FiberAmbient}$. -/
lemma fiberProj_continuous : Continuous (fun p : X × A.FiberAmbient ↦ A.fiberProj p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, v⟩
  obtain ⟨k, hxk⟩ := A.exists_mem_chartOpen x
  have hnhds : A.chartOpen k ×ˢ (Set.univ : Set A.FiberAmbient) ∈ 𝓝 (x, v) :=
    ((A.isOpen_chartOpen k).prod isOpen_univ).mem_nhds ⟨hxk, trivial⟩
  have hcont : ContinuousOn
      (fun p : X × A.FiberAmbient ↦ ∑ a : Fin (n + 1), ⟪A.orthoVec k p.1 a, p.2⟫ •
        A.orthoVec k p.1 a)
      (A.chartOpen k ×ˢ (Set.univ : Set A.FiberAmbient)) := by
    refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
    have ho : ContinuousOn (fun p : X × A.FiberAmbient ↦ A.orthoVec k p.1 a)
        (A.chartOpen k ×ˢ (Set.univ : Set A.FiberAmbient)) :=
      (A.orthoVec_contMDiffOn k a).continuousOn.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    exact (ho.inner (𝕜 := ℝ) continuous_snd.continuousOn).smul ho
  refine (hcont.continuousAt hnhds).congr (Filter.eventually_of_mem hnhds fun p hp ↦ ?_)
  exact (A.fiberProj_eq_of_mem_chartOpen hp.1 p.2).symm

/-- Smooth orthogonal frame transition map $O_{ij}(x) = O_i(x)^* O_j(x)$ on $W_i \cap W_j$. -/
def orthoRot (i j : Fin A.card) (x : X) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (A.orthoFrameAdj i x).comp (A.orthoFrame j x)

/-- On an embedded fiber vector `v`, `orthoRot i j x` intertwines the adjoint frame coordinates
from chart `j` to chart `i`. -/
lemma orthoRot_apply_orthoFrameAdj {i j : Fin A.card} {x : X}
    (hxj : x ∈ A.chartOpen j) {v : A.FiberAmbient} (hv : A.fiberProj x v = v) :
    A.orthoRot i j x (A.orthoFrameAdj j x v) = A.orthoFrameAdj i x v := by
  simp only [orthoRot, ContinuousLinearMap.comp_apply, ← A.fiberProj_eq_of_mem_chartOpen hxj, hv]

/-- The orthogonal frame transition `orthoRot i j x` preserves the Euclidean norm on
$W_i \cap W_j$. -/
lemma norm_orthoRot {i j : Fin A.card} {x : X}
    (hxi : x ∈ A.chartOpen i) (hxj : x ∈ A.chartOpen j) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖A.orthoRot i j x ξ‖ = ‖ξ‖ := by
  have h1 : A.fiberProj x (A.orthoFrame j x ξ) = A.orthoFrame j x ξ :=
    A.fiberProj_orthoFrame hxj ξ
  rw [orthoRot, ContinuousLinearMap.comp_apply, A.norm_orthoFrameAdj_of_fiberProj hxi h1,
    A.norm_orthoFrame hxj]

/-- Coordinate formula for `orthoRot i j x ξ` in terms of inner products of frame vectors. -/
lemma orthoRot_apply_coord (i j : Fin A.card) (x : X) (ξ : EuclideanSpace ℝ (Fin (n + 1)))
    (a : Fin (n + 1)) :
    (A.orthoRot i j x ξ) a =
      ∑ b : Fin (n + 1), ⟪A.orthoVec i x a, A.orthoVec j x b⟫ * ξ b := by
  simp only [orthoRot, ContinuousLinearMap.comp_apply, orthoFrameAdj_apply, orthoFrame_apply,
    inner_sum, real_inner_smul_right, mul_comm]

/-- Each matrix entry `⟪orthoVec i · a, orthoVec j · b⟫` of `orthoRot i j` is smooth on
$W_i \cap W_j$. -/
lemma orthoRot_entry_contMDiffOn (i j : Fin A.card) (a b : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ ⟪A.orthoVec i x a, A.orthoVec j x b⟫)
      (A.chartOpen i ∩ A.chartOpen j) :=
  (contDiff_inner (𝕜 := ℝ)).contMDiff.comp_contMDiffOn
    (((A.orthoVec_contMDiffOn i a).mono inter_subset_left).prodMk_space
      ((A.orthoVec_contMDiffOn j b).mono inter_subset_right))

/-- Invertible smooth matrix $M_k(x) = O_k(x)^* E_k(x)$ relating local $\mathrm{b}$-cotangent
coordinates $\eta$ to orthonormal fiber coordinates $\xi = M_k(x) \eta$. -/
def cotFrameMat (k : Fin A.card) (x : X) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b ↦ ⟪A.orthoVec k x a, A.cotEmbedVec k x b⟫

/-- Entry formula for the frame change matrix `cotFrameMat k x`. -/
lemma cotFrameMat_apply (k : Fin A.card) (x : X) (a b : Fin (n + 1)) :
    A.cotFrameMat k x a b = ⟪A.orthoVec k x a, A.cotEmbedVec k x b⟫ := by
  unfold cotFrameMat; rfl

/-- Action of `cotFrameMat k x` on $\eta \in \mathbb{R}^{n+1}$ agrees with
$O_k(x)^* E_k(x) \eta$. -/
lemma cotFrameMat_mulVec_eq {k : Fin A.card} {x : X} (η : EuclideanSpace ℝ (Fin (n + 1))) :
    WithLp.toLp 2 (A.cotFrameMat k x *ᵥ (η : Fin (n + 1) → ℝ)) =
      A.orthoFrameAdj k x (A.cotEmbed k x η) := by
  ext a
  rw [orthoFrameAdj_apply, A.cotEmbed_eq_sum_cotEmbedVec, inner_sum]
  change (A.cotFrameMat k x *ᵥ (η : Fin (n + 1) → ℝ)) a = _
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_smul_right, A.cotFrameMat_apply, mul_comm]

/-- Factorization $O_k(x) (M_k(x) \eta) = E_k(x) \eta$ on `chartOpen k`. -/
lemma orthoFrame_cotFrameMat {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k)
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.orthoFrame k x (WithLp.toLp 2 (A.cotFrameMat k x *ᵥ (η : Fin (n + 1) → ℝ))) =
      A.cotEmbed k x η := by
  rw [A.cotFrameMat_mulVec_eq]
  have hmem : A.cotEmbed k x η ∈ Submodule.span ℝ (Set.range (A.orthoVec k x)) := by
    rw [A.span_range_orthoVec hxk, A.cotEmbed_eq_sum_cotEmbedVec]
    exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  generalize A.cotEmbed k x η = w at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨b, rfl⟩
    rw [orthoFrame_apply, Finset.sum_eq_single b]
    · rw [orthoFrameAdj_apply, (orthonormal_iff_ite.mp (A.orthoVec_orthonormal hxk)) b b]
      simp
    · intro a _ hab
      rw [orthoFrameAdj_apply, (orthonormal_iff_ite.mp (A.orthoVec_orthonormal hxk)) a b]
      simp [hab]
    · intro h; exact absurd (Finset.mem_univ b) h
  | zero => simp
  | add w₁ w₂ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul c w₁ _ h => simp only [map_smul, h]

/-- The frame matrix `cotFrameMat k x` is invertible for every $x \in W_k$. -/
lemma cotFrameMat_det_ne_zero {k : Fin A.card} {x : X} (hxk : x ∈ A.chartOpen k) :
    (A.cotFrameMat k x).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h0 : A.cotEmbed k x (WithLp.toLp 2 v) = 0 := by
    rw [← A.orthoFrame_cotFrameMat hxk, hv0, WithLp.toLp_zero, map_zero]
  have hvz : WithLp.toLp 2 v = 0 := A.cotEmbed_injective hxk (h0.trans (map_zero _).symm)
  exact hv_ne (funext fun a ↦ congrArg (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ u a) hvz)

/-- Each entry of `cotFrameMat k` is smooth on `chartOpen k`. -/
lemma cotFrameMat_contMDiffOn (k : Fin A.card) (a b : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ A.cotFrameMat k x a b) (A.chartOpen k) := by
  have heq : (fun x ↦ A.cotFrameMat k x a b) =
      fun x ↦ ⟪A.orthoVec k x a, A.cotEmbedVec k x b⟫ :=
    funext fun x ↦ A.cotFrameMat_apply k x a b
  rw [heq]
  exact (contDiff_inner (𝕜 := ℝ)).contMDiff.comp_contMDiffOn
    ((A.orthoVec_contMDiffOn k a).prodMk_space (A.cotEmbedVec_contMDiffOn k b))

/-- Each entry of the inverse frame matrix `(cotFrameMat k ·)⁻¹` is smooth on `chartOpen k`. -/
lemma cotFrameMat_inv_contMDiffOn (k : Fin A.card) (a b : Fin (n + 1)) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ (A.cotFrameMat k x)⁻¹ a b) (A.chartOpen k) := by
  have hdet_cd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x ↦ (A.cotFrameMat k x).det)
      (A.chartOpen k) := by
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact contMDiffOn_finset_sum fun σ _ ↦ contMDiffOn_const.mul
      (contMDiffOn_finset_prod fun c _ ↦ A.cotFrameMat_contMDiffOn k (σ c) c)
  have hadj_cd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ (A.cotFrameMat k x).adjugate a b) (A.chartOpen k) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine contMDiffOn_finset_sum fun σ _ ↦ contMDiffOn_const.mul
      (contMDiffOn_finset_prod fun c _ ↦ ?_)
    by_cases hcb : σ c = b
    · simp only [hcb, Matrix.updateRow_self]
      exact contMDiffOn_const
    · simp only [Matrix.updateRow_ne hcb]
      exact A.cotFrameMat_contMDiffOn k (σ c) c
  have hinv_cd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ (A.cotFrameMat k x).det⁻¹ * (A.cotFrameMat k x).adjugate a b) (A.chartOpen k) :=
    (hdet_cd.inv₀ fun _ hx ↦ A.cotFrameMat_det_ne_zero hx).mul hadj_cd
  refine hinv_cd.congr fun x _ ↦ ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

/-- Intertwining identity $O_{ij}(x) M_j(x) \eta = M_i(x) C_{ij}(x) \eta$ on $W_i \cap W_j$. -/
lemma cotFrameMat_trans {i j : Fin A.card} {x : X}
    (hxi : x ∈ A.chartOpen i) (hxj : x ∈ A.chartOpen j) (η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.orthoRot i j x (WithLp.toLp 2 (A.cotFrameMat j x *ᵥ (η : Fin (n + 1) → ℝ))) =
      WithLp.toLp 2 (A.cotFrameMat i x *ᵥ (A.bCotrans i j x *ᵥ (η : Fin (n + 1) → ℝ))) := by
  rw [orthoRot, ContinuousLinearMap.comp_apply, A.orthoFrame_cotFrameMat hxj,
    ← A.cotEmbed_bCotrans hxi hxj, A.cotFrameMat_mulVec_eq]

end FiberFrame

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
