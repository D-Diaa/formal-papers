/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Semi-Riemannian Signature Splitting and Lorentzian Reverse Inequalities

Quadratic and bilinear Witt bounds and orthogonal-splitting theorems for symmetric nondegenerate
forms of indefinite signature, together with the Lorentzian reverse Cauchy--Schwarz inequality,
its collinearity equality characterization, and the Lorentzian reverse triangle inequality.

## Main declarations

* `PaperLib.QuadraticForm.finrank_le_sigPos_of_isTotallyIsotropic`,
  `PaperLib.QuadraticForm.finrank_le_sigNeg_of_isTotallyIsotropic`,
  `PaperLib.QuadraticForm.finrank_le_min_sigPos_sigNeg_of_isTotallyIsotropic`.
* `PaperLib.LinearMap.BilinForm.nondegenerate_restrict_iff_isCompl_orthogonal`,
  `PaperLib.LinearMap.BilinForm.sigPos_restrict_add_sigPos_orthogonal`,
  `PaperLib.LinearMap.BilinForm.sigNeg_restrict_add_sigNeg_orthogonal`,
  `PaperLib.LinearMap.BilinForm.posDef_orthogonal_of_timelike`,
  `PaperLib.LinearMap.BilinForm.sigNeg_orthogonal_spacelike_eq`,
  `PaperLib.LinearMap.BilinForm.null_hyperplane_radical`.
* `PaperLib.LorentzianSpacetime.sq_apply_ge_mul_of_causal`,
  `PaperLib.LorentzianSpacetime.sq_apply_eq_mul_iff_not_linearIndependent`,
  `PaperLib.LorentzianSpacetime.reverse_triangle_ineq_of_isFutureCausalVector`.
-/

public section

noncomputable section

open Manifold Module Set
open scoped ContDiff Manifold

/-! ### 1. Quadratic and Bilinear Witt Bounds and Orthogonal Splitting -/

namespace PaperLib.QuadraticForm

section WittBound

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- Any totally isotropic subspace for a nondegenerate quadratic form over a linearly ordered
field has dimension at most `sigPos Q`. -/
theorem finrank_le_sigPos_of_isTotallyIsotropic (Q : _root_.QuadraticForm 𝕜 V)
    (hQ : Q.Nondegenerate) {W : Submodule 𝕜 V} (hW : Q.IsTotallyIsotropic W) :
    Module.finrank 𝕜 W ≤ sigPos Q := by
  have hle := _root_.QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := -Q) (V := W) fun x hx ↦ by simp [hW.apply_eq_zero hx]
  rw [sigPos_neg] at hle
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ
  omega

/-- Any totally isotropic subspace for a nondegenerate quadratic form over a linearly ordered
field has dimension at most `sigNeg Q`. -/
theorem finrank_le_sigNeg_of_isTotallyIsotropic (Q : _root_.QuadraticForm 𝕜 V)
    (hQ : Q.Nondegenerate) {W : Submodule 𝕜 V} (hW : Q.IsTotallyIsotropic W) :
    Module.finrank 𝕜 W ≤ sigNeg Q := by
  have hle := _root_.QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := Q) (V := W) fun x hx ↦ (hW.apply_eq_zero hx).le
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ
  omega

/-- **Witt index bound.** Any totally isotropic subspace for a nondegenerate quadratic form over a
linearly ordered field has dimension at most `min (sigPos Q) (sigNeg Q)`. -/
theorem finrank_le_min_sigPos_sigNeg_of_isTotallyIsotropic (Q : _root_.QuadraticForm 𝕜 V)
    (hQ : Q.Nondegenerate) {W : Submodule 𝕜 V} (hW : Q.IsTotallyIsotropic W) :
    Module.finrank 𝕜 W ≤ min (sigPos Q) (sigNeg Q) :=
  le_min (finrank_le_sigPos_of_isTotallyIsotropic Q hQ hW)
    (finrank_le_sigNeg_of_isTotallyIsotropic Q hQ hW)

end WittBound

end PaperLib.QuadraticForm

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap.BilinForm

section OrthogonalSplitting

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- On a finite-dimensional space, the restriction of a symmetric bilinear form `B` to `W` is
nondegenerate iff `W` and `B.orthogonal W` are complementary. -/
theorem nondegenerate_restrict_iff_isCompl_orthogonal {B : _root_.LinearMap.BilinForm 𝕜 V}
    (hBs : B.IsSymm) (W : Submodule 𝕜 V) :
    (B.restrict W).Nondegenerate ↔ IsCompl W (B.orthogonal W) :=
  B.restrict_nondegenerate_iff_isCompl_orthogonal hBs.isRefl

/-- For a symmetric bilinear form `B` nondegenerate on `W`, `sigPos` splits additively over `W`
and `B.orthogonal W`. -/
theorem sigPos_restrict_add_sigPos_orthogonal {B : _root_.LinearMap.BilinForm 𝕜 V}
    (hBs : B.IsSymm) {W : Submodule 𝕜 V} (hW : (B.restrict W).Nondegenerate) :
    _root_.sigPos (B.restrict W).toQuadraticMap +
        _root_.sigPos (B.restrict (B.orthogonal W)).toQuadraticMap =
      _root_.sigPos B.toQuadraticMap :=
  (sigPos_of_isCompl_orthogonal hBs ((nondegenerate_restrict_iff_isCompl_orthogonal hBs W).mp hW)
    fun x hx _ hy ↦ (mem_orthogonal_iff.mp hy) x hx).symm

/-- For a symmetric bilinear form `B` nondegenerate on `W`, `sigNeg` splits additively over `W`
and `B.orthogonal W`. -/
theorem sigNeg_restrict_add_sigNeg_orthogonal {B : _root_.LinearMap.BilinForm 𝕜 V}
    (hBs : B.IsSymm) {W : Submodule 𝕜 V} (hW : (B.restrict W).Nondegenerate) :
    _root_.sigNeg (B.restrict W).toQuadraticMap +
        _root_.sigNeg (B.restrict (B.orthogonal W)).toQuadraticMap =
      _root_.sigNeg B.toQuadraticMap :=
  (sigNeg_of_isCompl_orthogonal hBs ((nondegenerate_restrict_iff_isCompl_orthogonal hBs W).mp hW)
    fun x hx _ hy ↦ (mem_orthogonal_iff.mp hy) x hx).symm

end OrthogonalSplitting

section LorentzianBilin

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem restrict_span_singleton_posDef {B : _root_.LinearMap.BilinForm ℝ V}
    {v : V} (hv : 0 < B v v) :
    (B.restrict (ℝ ∙ v)).toQuadraticMap.PosDef := fun u hu ↦ by
  rcases Submodule.mem_span_singleton.mp u.2 with ⟨c, hcv⟩
  have hc : c ≠ 0 := by rintro rfl; exact hu (Subtype.ext (by simpa using hcv.symm))
  change 0 < B (u : V) (u : V)
  simp only [← hcv, map_smul, _root_.LinearMap.smul_apply, smul_eq_mul]
  nlinarith [mul_self_pos.mpr hc]

/-- For a symmetric nondegenerate Lorentzian form (`sigNeg = 1`), the orthogonal complement of any
timelike vector `v` (`B v v < 0`) is strictly positive definite. -/
theorem posDef_orthogonal_of_timelike {B : _root_.LinearMap.BilinForm ℝ V}
    (hBs : B.IsSymm) (hB : B.Nondegenerate) (hsig : _root_.sigNeg B.toQuadraticMap = 1)
    {v : V} (hv : B v v < 0) :
    (B.restrict (B.orthogonal (ℝ ∙ v))).toQuadraticMap.PosDef := by
  have hW : (B.restrict (ℝ ∙ v)).Nondegenerate :=
    (nondegenerate_restrict_iff_isCompl_orthogonal hBs (ℝ ∙ v)).mpr
      (B.isCompl_span_singleton_orthogonal hv.ne)
  have hneg := restrict_span_singleton_posDef (B := -B) (neg_pos.mpr hv)
  have hq : ((-B).restrict (ℝ ∙ v)).toQuadraticMap = -(B.restrict (ℝ ∙ v)).toQuadraticMap := rfl
  rw [hq] at hneg
  have hinfo := (_root_.QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hneg
  have hpos0 : _root_.sigPos (B.restrict (ℝ ∙ v)).toQuadraticMap = 0 := by
    simpa only [sigNeg_neg] using hinfo.1
  have hnd1 : (B.restrict (ℝ ∙ v)).toQuadraticMap.Nondegenerate :=
    QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      (by rw [← QuadraticMap.radical_neg]; exact hinfo.2)
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd1
  rw [hpos0, zero_add, finrank_span_singleton (ne_zero_of_not_isOrtho_self v hv.ne)] at hsum
  have hadd := sigNeg_restrict_add_sigNeg_orthogonal hBs hW
  rw [hsum, hsig] at hadd
  have hnd_perp := B.restrict_nondegenerate_orthogonal_spanSingleton hB hBs.isRefl hv.ne
  have hflip : _root_.LinearMap.flip (B.restrict (B.orthogonal (ℝ ∙ v))) =
      B.restrict (B.orthogonal (ℝ ∙ v)) := by ext x y; exact hBs.eq (y : V) (x : V)
  exact (_root_.QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr
    ⟨by omega, QuadraticMap.nondegenerate_iff_radical_eq_bot.mp (hnd_perp.toQuadraticMap hflip)⟩

/-- For a symmetric nondegenerate Lorentzian form (`sigNeg = 1`), the orthogonal complement of any
spacelike vector `v` (`0 < B v v`) remains Lorentzian (`sigNeg = 1`). -/
theorem sigNeg_orthogonal_spacelike_eq {B : _root_.LinearMap.BilinForm ℝ V}
    (hBs : B.IsSymm) (hsig : _root_.sigNeg B.toQuadraticMap = 1) {v : V} (hv : 0 < B v v) :
    _root_.sigNeg (B.restrict (B.orthogonal (ℝ ∙ v))).toQuadraticMap = 1 := by
  have hW : (B.restrict (ℝ ∙ v)).Nondegenerate :=
    (nondegenerate_restrict_iff_isCompl_orthogonal hBs (ℝ ∙ v)).mpr
      (B.isCompl_span_singleton_orthogonal hv.ne')
  have hpos0 : _root_.sigNeg (B.restrict (ℝ ∙ v)).toQuadraticMap = 0 :=
    ((_root_.QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp
      (restrict_span_singleton_posDef hv)).1
  have hadd := sigNeg_restrict_add_sigNeg_orthogonal hBs hW
  rwa [hpos0, hsig, zero_add] at hadd

end LorentzianBilin

end PaperLib.LinearMap.BilinForm

namespace PaperLib.LorentzianSpacetime

private theorem not_linearIndependent_pair_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v w : V} (hv0 : v ≠ 0) : ¬ LinearIndependent ℝ ![v, w] ↔ w ∈ ℝ ∙ v := by
  rw [LinearIndependent.pair_iff, Submodule.mem_span_singleton, not_forall]
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨-c, fun h ↦ one_ne_zero (h 1 (by simp [← hc, neg_smul])).2⟩⟩
  rintro ⟨s, hs⟩; push Not at hs; rcases hs with ⟨t, hst, hne⟩
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero, smul_eq_zero, hv0, or_false] at hst
    exact hne hst rfl
  refine ⟨-s / t, ?_⟩
  have heq : t • w = (-s) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hst
  rw [div_eq_mul_inv, mul_comm, mul_smul, ← heq, ← mul_smul, inv_mul_cancel₀ ht, one_smul]

end PaperLib.LorentzianSpacetime

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap.BilinForm

/-- **Null hyperplane radical theorem.** In a symmetric nondegenerate Lorentzian space
(`sigNeg = 1`), the orthogonal hyperplane `k^⊥` of a nonzero null vector `k` contains `ℝ ∙ k`, is
positive semidefinite, and has `ℝ ∙ k` as its exact null cone `B u u = 0`. -/
theorem null_hyperplane_radical {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : _root_.LinearMap.BilinForm ℝ V}
    (hBs : B.IsSymm) (hB : B.Nondegenerate) (hsig : _root_.sigNeg B.toQuadraticMap = 1)
    {k : V} (hkk : B k k = 0) (hk0 : k ≠ 0) :
    ℝ ∙ k ≤ B.orthogonal (ℝ ∙ k) ∧
      ∀ u ∈ B.orthogonal (ℝ ∙ k), 0 ≤ B u u ∧ (B u u = 0 ↔ u ∈ ℝ ∙ k) := by
  have hle : ℝ ∙ k ≤ B.orthogonal (ℝ ∙ k) := fun x hx ↦ (mem_orthogonal_iff.mpr fun y hy ↦ by
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    simp only [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul, hkk, mul_zero])
  refine ⟨hle, fun u hu ↦ ?_⟩
  have hku : B k u = 0 := (mem_orthogonal_iff.mp hu) k (Submodule.mem_span_singleton_self k)
  have huu_nn : 0 ≤ B u u := by
    by_contra hneg; push Not at hneg
    have hpd := posDef_orthogonal_of_timelike hBs hB hsig hneg
    have hk_orth : k ∈ B.orthogonal (ℝ ∙ u) := mem_orthogonal_iff.mpr fun y hy ↦ by
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      simp only [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul, hBs.eq u k, hku, mul_zero]
    have hpos := hpd ⟨k, hk_orth⟩ fun hbot ↦ hk0 (congrArg Subtype.val hbot)
    simp only [_root_.LinearMap.BilinMap.toQuadraticMap_apply,
      _root_.LinearMap.BilinForm.restrict_apply, _root_.LinearMap.domRestrict_apply, hkk] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  refine ⟨huu_nn, ⟨fun huu0 ↦ ?_, fun hu_span ↦ ?_⟩⟩
  · by_contra hu_not
    let S : Submodule ℝ V := Submodule.span ℝ {k, u}
    have hS : S ≤ B.orthogonal S := fun x hx ↦ (mem_orthogonal_iff.mpr fun y hy ↦ by
      rcases Submodule.mem_span_pair.mp hx with ⟨a₁, b₁, rfl⟩
      rcases Submodule.mem_span_pair.mp hy with ⟨a₂, b₂, rfl⟩
      simp only [map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply,
        smul_eq_mul, hkk, hku, huu0, hBs.eq u k]; ring)
    have hbound := finrank_le_sigNeg_of_isTotallyIsotropic hBs hB hS
    rw [hsig] at hbound
    have hli : LinearIndependent ℝ ![k, u] := by
      by_contra hdep
      exact hu_not ((LorentzianSpacetime.not_linearIndependent_pair_iff hk0).mp hdep)
    have hS_eq : S = Submodule.span ℝ (Set.range ![k, u]) := by
      dsimp only [S]; congr 1; ext z; simp [or_comm]
    have hdim : Module.finrank ℝ S = 2 := by
      rw [hS_eq, finrank_span_eq_card hli, Fintype.card_fin]
    omega
  · rcases Submodule.mem_span_singleton.mp hu_span with ⟨c, rfl⟩; simp [map_smul, hkk]

end PaperLib.LinearMap.BilinForm

/-! ### 2. Lorentzian Reverse Cauchy--Schwarz and Reverse Triangle Inequalities -/

namespace PaperLib.LorentzianSpacetime

open TauCeti.Manifold

section ReverseCauchySchwarz

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem ortho_proj_timelike_id
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {v w : TangentSpace I x} (hvv : g x v v < 0) :
    let t₀ : ℝ := -g x v w / g x v v
    g x v (t₀ • v + w) = 0 ∧
      g x (t₀ • v + w) (t₀ • v + w) * g x v v = g x v v * g x w w - (g x v w) ^ 2 := by
  intro t₀
  refine ⟨by simp only [map_add, map_smul, smul_eq_mul, t₀]; field_simp [hvv.ne]; ring, ?_⟩
  have hexp : g x (t₀ • v + w) (t₀ • v + w) = t₀ ^ 2 * g x v v + 2 * t₀ * g x v w + g x w w := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.apply_comm x w v]; ring
  rw [hexp]; dsimp only [t₀]; field_simp [hvv.ne]; ring

/-- **Lorentzian reverse Cauchy--Schwarz inequality.** In a Lorentzian metric of signature
`(n, 1)`, any two causal vectors `v, w` at `x` satisfy `g x v v * g x w w ≤ (g x v w) ^ 2`. -/
theorem sq_apply_ge_mul_of_causal {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) {x : M} {v w : TangentSpace I x}
    (hv : IsCausalVector g x v) (_hw : IsCausalVector g x w) :
    g x v v * g x w w ≤ (g x v w) ^ 2 := by
  have ⟨hvv, _⟩ := (isCausalVector_iff g x v).mp hv
  rcases hvv.eq_or_lt with hvv0 | hvv_lt
  · rw [hvv0, zero_mul]; exact sq_nonneg _
  · obtain ⟨hperp, hcalc⟩ := ortho_proj_timelike_id g (w := w) hvv_lt
    have hle : g x v v * g x w w - (g x v w) ^ 2 ≤ 0 := by
      rw [← hcalc]; exact mul_nonpos_of_nonneg_of_nonpos
        (hg.nonneg_of_ortho_timelike hvv_lt hperp) hvv_lt.le
    linarith

/-- **Equality in Lorentzian reverse Cauchy--Schwarz.** For two causal vectors `v, w` at `x` in
a Lorentzian metric of signature `(n, 1)`, `g x v v * g x w w = (g x v w) ^ 2` holds iff
`v` and `w` are linearly dependent. -/
theorem sq_apply_eq_mul_iff_not_linearIndependent {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) {x : M} {v w : TangentSpace I x}
    (hv : IsCausalVector g x v) (hw : IsCausalVector g x w) :
    g x v v * g x w w = (g x v w) ^ 2 ↔ ¬ LinearIndependent ℝ ![v, w] := by
  have ⟨hvv, hv0⟩ := (isCausalVector_iff g x v).mp hv
  have ⟨hww, _⟩ := (isCausalVector_iff g x w).mp hw
  rw [not_linearIndependent_pair_iff hv0]
  rcases hvv.eq_or_lt with hvv0 | hvv_lt
  · rw [hvv0, zero_mul, eq_comm, sq_eq_zero_iff]
    have hsig : _root_.sigNeg (g x).toBilinForm.toQuadraticMap = 1 := by
      rw [← ContMDiffNondegenerateMetric.signature_snd g x, (isLorentzianMetric_iff n g).mp hg x]
    rcases hww.eq_or_lt with hww0 | hww_lt
    · have hrad := (LinearMap.BilinForm.null_hyperplane_radical (g.symm x) (g.nondegenerate x)
        hsig hvv0 hv0).2 w
      refine ⟨fun hvw ↦ ((hrad ?_).2).mp hww0, fun hwv ↦ ?_⟩
      · rw [_root_.LinearMap.BilinForm.mem_orthogonal_iff]; intro _ hy
        rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
        simp [map_smul, ContinuousLinearMap.toBilinForm_apply, hvw]
      · rcases Submodule.mem_span_singleton.mp hwv with ⟨c, rfl⟩; simp [map_smul, hvv0]
    · refine ⟨fun hvw ↦ False.elim ?_, fun hwv ↦ False.elim ?_⟩
      · linarith [hg.pos_of_ortho_timelike hww_lt (by rw [g.apply_comm]; exact hvw) hv0]
      · rcases Submodule.mem_span_singleton.mp hwv with ⟨c, rfl⟩
        have hmul : c * c * g x v v < 0 := by
          simpa [map_smul, smul_apply, smul_eq_mul, mul_assoc] using hww_lt
        rw [hvv0, mul_zero] at hmul; exact lt_irrefl 0 hmul
  · obtain ⟨hperp, hcalc⟩ := ortho_proj_timelike_id g (w := w) hvv_lt
    set t₀ : ℝ := -g x v w / g x v v
    refine ⟨fun heq ↦ ?_, fun hwv ↦ ?_⟩
    · have hzero : g x (t₀ • v + w) (t₀ • v + w) = 0 :=
        (mul_eq_zero.mp (by rw [hcalc, heq, sub_self])).resolve_right hvv_lt.ne
      have hu0 : t₀ • v + w = 0 := by
        by_contra hne
        exact (hg.pos_of_ortho_timelike hvv_lt hperp hne).ne' hzero
      exact Submodule.mem_span_singleton.mpr
        ⟨-t₀, by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_right hu0).symm⟩
    · rcases Submodule.mem_span_singleton.mp hwv with ⟨c, rfl⟩
      simp only [map_smul, smul_apply, smul_eq_mul]; ring

/-- **Lorentzian reverse triangle inequality.** In a time-oriented Lorentzian spacetime, any two
future-pointing causal vectors `v, w` at `x` satisfy
`√(-g x v v) + √(-g x w w) ≤ √(-g x (v + w) (v + w))`. -/
theorem reverse_triangle_ineq_of_isFutureCausalVector {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {x : M}
    {v w : TangentSpace I x}
    (hv : IsFutureCausalVector τ x v) (hw : IsFutureCausalVector τ x w) :
    Real.sqrt (-g x v v) + Real.sqrt (-g x w w) ≤ Real.sqrt (-g x (v + w) (v + w)) := by
  have ⟨hvv, _⟩ := (isFutureCausalVector_iff τ x v).mp hv
  have ⟨hww, _⟩ := (isFutureCausalVector_iff τ x w).mp hw
  have hvw : g x v w ≤ 0 := hg.apply_nonpos_of_isFutureCausalVector hv hw
  have hcs := sq_apply_ge_mul_of_causal hg hv.isCausalVector hw.isCausalVector
  have hcs' : (-g x v v) * (-g x w w) ≤ (-g x v w) ^ 2 := by nlinarith
  have hsqrt_prod : Real.sqrt (-g x v v) * Real.sqrt (-g x w w) ≤ -g x v w := by
    rw [← Real.sqrt_mul (neg_nonneg.mpr hvv)]; exact Real.sqrt_le_iff.mpr ⟨neg_nonneg.mpr hvw, hcs'⟩
  refine Real.le_sqrt_of_sq_le ?_
  have hadd : -g x (v + w) (v + w) = -g x v v - g x w w - 2 * g x v w := by
    simp only [map_add, add_apply, g.apply_comm x w v]; ring
  rw [add_sq, Real.sq_sqrt (neg_nonneg.mpr hvv), Real.sq_sqrt (neg_nonneg.mpr hww), hadd]
  linarith

end ReverseCauchySchwarz

end PaperLib.LorentzianSpacetime

end
