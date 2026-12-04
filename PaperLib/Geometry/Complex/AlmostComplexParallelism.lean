module

public import PaperLib.Geometry.Complex.Automorphism
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis

import PaperLib.Geometry.Complex.RiemannianSurface

/-!
# Double Absolute Parallelism on Four-Dimensional Almost Complex Manifolds

Differential-geometric theory of four-dimensional smooth almost complex manifolds $(M, J)$ with
non-degenerate Nijenhuis torsion: dimension-four almost complex linear algebra, the pointwise
torsion subspace $\mathcal{V}_x$ and pseudoholomorphic naturality, distinguished vector fields and
adapted frames, the canonical transversal field $T = [X, JX]$, and the $\mathbb{Z}_2$-principal
double cover $F \to M$ together with explicit witnesses on $\mathbb{C}^2$ and $\mathbb{R}^4$.

## Main declarations

- `TauCeti.AlmostComplexStructure.basisFourOfNotMem`,
  `TauCeti.SmoothAlmostComplexStructure.torsionSubspace`,
  `TauCeti.SmoothAlmostComplexStructure.finrank_torsionSubspace_eq_two`,
  `TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_zero_of_mem_torsionSubspace`,
  `TauCeti.IsPseudoholomorphic.mfderiv_nijenhuis`,
  `TauCeti.SmoothAlmostComplexStructure.AreLocallyEquivalentAt`.
- `TauCeti.SmoothAlmostComplexStructure.IsDistinguishedFieldOn`,
  `TauCeti.SmoothAlmostComplexStructure.IsDistinguishedField`,
  `TauCeti.SmoothAlmostComplexStructure.IsDistinguishedVectorAt`,
  `TauCeti.SmoothAlmostComplexStructure.HasLocalDistinguishedFields`,
  `TauCeti.SmoothAlmostComplexStructure.IsDistinguishedFieldOn.eq_or_eq_neg_at`,
  `TauCeti.SmoothAlmostComplexStructure.IsDistinguishedFieldOn.adaptedBasis`,
  `TauCeti.SmoothAlmostComplexStructure.canonicalTransversalField`,
  `TauCeti.pseudoholomorphicSubgroup_fix_adaptedFrame`.
- `TauCeti.AdaptedFrameCover`, `TauCeti.AdaptedFrameCover.proj`,
  `TauCeti.AdaptedFrameCover.negInvolution`, `TauCeti.AdaptedFrameCover.isCoveringMap_proj`,
  `TauCeti.AdaptedFrameCover.exists_continuous_section_iff_exists_isDistinguishedField`,
  `TauCeti.AdaptedFrameCover.not_connectedSpace_iff_exists_isDistinguishedField`,
  `TauCeti.not_hasLocalDistinguishedFields_ofComplexManifold_prod`,
  `TauCeti.exists_smoothAlmostComplexStructure_hasLocalDistinguishedFields`.
-/

@[expose] public section
open Bundle Filter Function Module Set Topology VectorField
open scoped Bundle ContDiff Manifold
noncomputable section

namespace TauCeti
open PaperLib.SmoothAlmostComplexStructure (applyField coe_applyField)

/-! ### Dimension-four almost complex linear algebra -/

section DimFourLinearAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If $v \ne 0$ and $w \notin \mathrm{span}_{\mathbb{R}}\{v, J v\}$ in a real vector space with
an almost complex structure $J$, then `![v, J v, w, J w]` is $\mathbb{R}$-linearly independent. -/
theorem AlmostComplexStructure.linearIndependent_four_of_notMem_span
    (J : AlmostComplexStructure V) {v w : V} (hv : v ≠ 0)
    (hw : w ∉ Submodule.span ℝ ({v, J v} : Set V)) :
    LinearIndependent ℝ ![v, J v, w, J w] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_four] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have hcd : c 2 = 0 ∧ c 3 = 0 := by
    by_contra h
    have hpos : 0 < c 2 ^ 2 + c 3 ^ 2 := (not_and_or.mp h).elim
      (fun h2 ↦ by nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (c 3)])
      (fun h3 ↦ by nlinarith [sq_nonneg (c 2), sq_pos_of_ne_zero h3])
    have h1 : c 2 • w + c 3 • J w = (-c 0) • v + (-c 1) • J v :=
      eq_of_sub_eq_zero (by rw [← hc]; module)
    have h2 : c 2 • J w - c 3 • w = (-c 0) • J v + c 1 • v := by
      have hJ := congrArg J h1; simp only [map_add, map_smul, J.apply_apply, smul_neg] at hJ
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hJ]; module)
    have hw_eq : (c 2 ^ 2 + c 3 ^ 2) • w =
        (-(c 2 * c 0 + c 3 * c 1)) • v + (c 3 * c 0 - c 2 * c 1) • J v := by
      have hcomb := congrArg₂ (· - ·) (congrArg (c 2 • ·) h1) (congrArg (c 3 • ·) h2)
      simp only [smul_add, smul_sub, smul_smul] at hcomb
      exact (by module : _ = (c 2 * c 2) • w + (c 2 * c 3) • J w -
        ((c 3 * c 2) • J w - (c 3 * c 3) • w)).trans (hcomb.trans (by module))
    have hspan : (c 2 ^ 2 + c 3 ^ 2) • w ∈ Submodule.span ℝ ({v, J v} : Set V) :=
      hw_eq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    exact hw (inv_smul_smul₀ hpos.ne' w ▸ Submodule.smul_mem _ (c 2 ^ 2 + c 3 ^ 2)⁻¹ hspan)
  have hp := Fintype.linearIndependent_iff.mp (J.linearIndependent_pair_of_ne_zero hv) ![c 0, c 1]
    (by rw [hcd.1, hcd.2, zero_smul, zero_smul, add_zero, add_zero] at hc
        simpa [Fin.sum_univ_two] using hc)
  intro i; fin_cases i <;> [exact hp 0; exact hp 1; exact hcd.1; exact hcd.2]

/-- Four-element basis `![v, J v, w, J w]` of a four-dimensional almost complex vector space. -/
def AlmostComplexStructure.basisFourOfNotMem (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V = 4) {v w : V} (hv : v ≠ 0)
    (hw : w ∉ Submodule.span ℝ ({v, J v} : Set V)) : Module.Basis (Fin 4) ℝ V :=
  basisOfLinearIndependentOfCardEqFinrank (J.linearIndependent_four_of_notMem_span hv hw)
    (by simp [hV])
@[simp, grind =] theorem AlmostComplexStructure.basisFourOfNotMem_apply
    (J : AlmostComplexStructure V) (hV : Module.finrank ℝ V = 4) {v w : V} (hv : v ≠ 0)
    (hw : w ∉ Submodule.span ℝ ({v, J v} : Set V)) (i : Fin 4) :
    J.basisFourOfNotMem hV hv hw i = ![v, J v, w, J w] i := by simp [basisFourOfNotMem]
end DimFourLinearAlgebra

/-! ### Pointwise torsion subspace and dimension-four structure -/

namespace SmoothAlmostComplexStructure
section TorsionSubspace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- The pointwise torsion subspace $\mathcal{V}_x \subseteq T_x M$ spanned by the image of the
Nijenhuis tensor $N_J(x)$. -/
def torsionSubspace (x : M) : Submodule ℝ (TangentSpace I x) :=
  ⨆ v : TangentSpace I x, LinearMap.range (J.nijenhuis x v).toLinearMap

/-- Definitional characterization of `SmoothAlmostComplexStructure.torsionSubspace`. -/
theorem torsionSubspace_def (x : M) :
    J.torsionSubspace x = ⨆ v, LinearMap.range (J.nijenhuis x v).toLinearMap := rfl

/-- Every value of the Nijenhuis tensor at `x` lies in `J.torsionSubspace x`. -/
theorem nijenhuis_mem_torsionSubspace (x : M) (v w : TangentSpace I x) :
    J.nijenhuis x v w ∈ J.torsionSubspace x := Submodule.mem_iSup_of_mem v ⟨w, rfl⟩

theorem nijenhuis_apply_self_right (x : M) (v : TangentSpace I x) :
    J.nijenhuis x v (J x v) = 0 := by
  rw [J.nijenhuis_apply_right, J.nijenhuis_self]; change -(J.toEndomorphism x 0) = 0; simp
theorem nijenhuis_apply_self_left (x : M) (v : TangentSpace I x) :
    J.nijenhuis x (J x v) v = 0 := by
  rw [J.nijenhuis_apply_left, J.nijenhuis_self]; change -(J.toEndomorphism x 0) = 0; simp

/-- The torsion subspace $\mathcal{V}_x$ is invariant under $J_x$. -/
theorem apply_mem_torsionSubspace {x : M} {u : TangentSpace I x}
    (hu : u ∈ J.torsionSubspace x) : J x u ∈ J.torsionSubspace x := by
  refine (show Submodule.map (J.toEndomorphism x).toLinearMap (J.torsionSubspace x) ≤
      J.torsionSubspace x from ?_) ⟨u, hu, rfl⟩
  rw [torsionSubspace, Submodule.map_iSup]; refine iSup_le fun v ↦ ?_; rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  change J x (J.nijenhuis x v w) ∈ J.torsionSubspace x
  rw [show J x (J.nijenhuis x v w) = J.nijenhuis x (J x v) (-w) by
    rw [map_neg, J.nijenhuis_apply_left, _root_.neg_neg]]
  exact J.nijenhuis_mem_torsionSubspace x (J x v) (-w)

@[simp, grind =] theorem apply_mem_torsionSubspace_iff {x : M} {u : TangentSpace I x} :
    J x u ∈ J.torsionSubspace x ↔ u ∈ J.torsionSubspace x :=
  ⟨fun h ↦ by have h2 := J.apply_mem_torsionSubspace h; rw [J.apply_apply] at h2
              exact (Submodule.neg_mem_iff _).mp h2, J.apply_mem_torsionSubspace⟩
@[simp, grind =] theorem torsionSubspace_eq_bot_iff {x : M} :
    J.torsionSubspace x = ⊥ ↔ J.nijenhuis x = 0 :=
  ⟨fun h ↦ by ext v w; have hm := J.nijenhuis_mem_torsionSubspace x v w
              rwa [h, Submodule.mem_bot] at hm,
   fun hN ↦ by rw [torsionSubspace, iSup_eq_bot]; intro v; rw [LinearMap.range_eq_bot]
               ext w; simp [hN]⟩

omit [FiniteDimensional ℝ E] in
private lemma linearIndependent_pair_at {x : M} {v : TangentSpace I x} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, J x v] := by
  convert (J.almostComplexStructureAt x).linearIndependent_pair_of_ne_zero hv using 1
  ext i; fin_cases i <;> simp

/-- In real dimension four, if $N_J(x)(v, w) \ne 0$, then $\mathcal{V}_x$ is spanned by
$N_J(x)(v, w)$ and $J_x(N_J(x)(v, w))$. -/
theorem torsionSubspace_eq_span_of_nijenhuis_ne_zero (hE : Module.finrank ℝ E = 4) {x : M}
    {v w : TangentSpace I x} (hvw : J.nijenhuis x v w ≠ 0) :
    J.torsionSubspace x =
      Submodule.span ℝ ({J.nijenhuis x v w, J x (J.nijenhuis x v w)} : Set _) := by
  have hTx := (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans hE
  have hv : v ≠ 0 := fun h0 ↦ hvw (by simp [h0])
  have hw : w ∉ Submodule.span ℝ ({v, J.almostComplexStructureAt x v} : Set _) := by
    rw [J.almostComplexStructureAt_apply, Submodule.mem_span_pair]
    rintro ⟨a, b, rfl⟩; exact hvw (by simp)
  let b := (J.almostComplexStructureAt x).basisFourOfNotMem hTx hv hw
  let S := Submodule.span ℝ ({J.nijenhuis x v w, J x (J.nijenhuis x v w)} : Set _)
  have hmemS (i j : Fin 4) : J.nijenhuis x (b i) (b j) ∈ S := by
    have h0 : J.nijenhuis x v w ∈ S := Submodule.subset_span (by simp)
    have h1 : J x (J.nijenhuis x v w) ∈ S := Submodule.subset_span (by simp)
    have hb : b 0 = v ∧ b 1 = J x v ∧ b 2 = w ∧ b 3 = J x w := by simp [b]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
        nijenhuis_self, nijenhuis_apply_self_right, nijenhuis_apply_self_left, Submodule.zero_mem]
    · exact h0
    · rw [J.nijenhuis_apply_right]; exact S.neg_mem h1
    · rw [J.nijenhuis_apply_left]; exact S.neg_mem h1
    · rw [J.nijenhuis_apply_both]; exact S.neg_mem h0
    · rw [J.nijenhuis_antisymm]; exact S.neg_mem h0
    · rw [J.nijenhuis_antisymm, J.nijenhuis_apply_left, _root_.neg_neg]; exact h1
    · rw [J.nijenhuis_antisymm, J.nijenhuis_apply_right, _root_.neg_neg]; exact h1
    · rw [J.nijenhuis_antisymm, J.nijenhuis_apply_both, _root_.neg_neg]; exact h0
  refine le_antisymm ?_ (Submodule.span_le.mpr fun u hu ↦ hu.elim
    (fun h ↦ h ▸ J.nijenhuis_mem_torsionSubspace x v w)
    (fun h ↦ h ▸ J.apply_mem_torsionSubspace (J.nijenhuis_mem_torsionSubspace x v w)))
  rw [torsionSubspace]; refine iSup_le fun a ↦ ?_; rintro _ ⟨c, rfl⟩
  change J.nijenhuis x a c ∈ S; rw [← b.sum_repr a, ← b.sum_repr c]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  exact S.sum_mem fun j _ ↦ S.smul_mem _ <| S.sum_mem fun i _ ↦ S.smul_mem _ (hmemS i j)

/-- In real dimension four, if $N_J(x) \ne 0$, then the torsion subspace $\mathcal{V}_x$ has real
dimension $2$. -/
theorem finrank_torsionSubspace_eq_two (hE : Module.finrank ℝ E = 4) {x : M}
    (hN : J.nijenhuis x ≠ 0) : Module.finrank ℝ (J.torsionSubspace x) = 2 := by
  obtain ⟨v, w, hvw⟩ : ∃ v w : TangentSpace I x, J.nijenhuis x v w ≠ 0 := by
    by_contra h; push Not at h; exact hN (by ext v w; exact h v w)
  rw [J.torsionSubspace_eq_span_of_nijenhuis_ne_zero hE hvw,
    show ({J.nijenhuis x v w, J x (J.nijenhuis x v w)} : Set _) =
      Set.range ![J.nijenhuis x v w, J x (J.nijenhuis x v w)] by ext; simp [or_comm],
    finrank_span_eq_card (J.linearIndependent_pair_at hvw), Fintype.card_fin]

/-- In real dimension four, any nonzero vector $u \in \mathcal{V}_x$ generates $\mathcal{V}_x$
together with $J_x u$. -/
theorem torsionSubspace_eq_span_of_mem_ne_zero (hE : Module.finrank ℝ E = 4) {x : M}
    {u : TangentSpace I x} (hu : u ∈ J.torsionSubspace x) (hne : u ≠ 0) :
    J.torsionSubspace x = Submodule.span ℝ ({u, J x u} : Set _) := by
  have hN : J.nijenhuis x ≠ 0 := fun h0 ↦ hne (by
    rwa [J.torsionSubspace_eq_bot_iff.mpr h0, Submodule.mem_bot] at hu)
  refine (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (by rintro z (rfl | rfl); exacts [hu, J.apply_mem_torsionSubspace hu]))
    ?_).symm
  rw [show ({u, J x u} : Set _) = Set.range ![u, J x u] by ext; simp [or_comm],
    finrank_span_eq_card (J.linearIndependent_pair_at hne), Fintype.card_fin,
    J.finrank_torsionSubspace_eq_two hE hN]

/-- In real dimension four, the Nijenhuis tensor vanishes identically on
$\mathcal{V}_x \times \mathcal{V}_x$. -/
theorem nijenhuis_eq_zero_of_mem_torsionSubspace (hE : Module.finrank ℝ E = 4) {x : M}
    {v w : TangentSpace I x} (hv : v ∈ J.torsionSubspace x) (hw : w ∈ J.torsionSubspace x) :
    J.nijenhuis x v w = 0 := by
  by_cases h0 : v = 0
  · simp [h0]
  · rw [J.torsionSubspace_eq_span_of_mem_ne_zero hE hv h0, Submodule.mem_span_pair] at hw
    obtain ⟨a, b, rfl⟩ := hw; simp

/-- In real dimension four, if $u \in \mathcal{V}_x \setminus \{0\}$ and $t \notin \mathcal{V}_x$,
then `![u, J x u, t, J x t]` forms an $\mathbb{R}$-basis of $T_x M$. -/
def adaptedBasisOfNotMem (hE : Module.finrank ℝ E = 4) {x : M}
    {u t : TangentSpace I x} (hu : u ∈ J.torsionSubspace x) (hne : u ≠ 0)
    (ht : t ∉ J.torsionSubspace x) : Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
  (J.almostComplexStructureAt x).basisFourOfNotMem
    ((tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans hE) (w := t) hne (by
      rwa [J.almostComplexStructureAt_apply, ← J.torsionSubspace_eq_span_of_mem_ne_zero hE hu hne])

@[simp, grind =] theorem adaptedBasisOfNotMem_apply (hE : Module.finrank ℝ E = 4) {x : M}
    {u t : TangentSpace I x} (hu : u ∈ J.torsionSubspace x) (hne : u ≠ 0)
    (ht : t ∉ J.torsionSubspace x) (i : Fin 4) :
    J.adaptedBasisOfNotMem hE hu hne ht i = ![u, J x u, t, J x t] i := by
  simp [adaptedBasisOfNotMem]

end TorsionSubspace
end SmoothAlmostComplexStructure

/-! ### Pseudoholomorphic naturality and local equivalence -/

section Naturality

variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold I'' ∞ P]

omit [IsManifold I ∞ M] in
private lemma tangentSpaceCast_apply_heq {y₁ y₂ : M} (h : y₁ = y₂) (v : TangentSpace I y₁) :
    HEq (tangentSpaceCast I y₁ y₂ v) v := by subst h; exact HEq.rfl

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
private lemma openPartialHomeomorph_mfderiv_inv (φ : OpenPartialHomeomorph M N)
    (hφ : ContMDiffOn I I' ∞ φ φ.source) (hφs : ContMDiffOn I' I ∞ φ.symm φ.target)
    {y : M} (hy : y ∈ φ.source) :
    (∀ v, (mfderiv I I' φ y).inverse (mfderiv I I' φ y v) = v) ∧
    (∀ w, mfderiv I I' φ y ((mfderiv I I' φ y).inverse w) = w) ∧
    (∀ w, HEq ((mfderiv I I' φ y).inverse w) (mfderiv I' I φ.symm (φ y) w)) := by
  have hd := (hφ.contMDiffAt (φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hds := (hφs.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hy))).mdifferentiableAt
    (by simp)
  let g : TangentSpace I' (φ y) →L[ℝ] TangentSpace I y :=
    (tangentSpaceCast I (φ.symm (φ y)) y).toContinuousLinearMap.comp (mfderiv I' I φ.symm (φ y))
  have hL : g.comp (mfderiv I I' φ y) = ContinuousLinearMap.id ℝ (TangentSpace I y) := by
    ext v; have hev : (φ.symm ∘ φ) =ᶠ[𝓝 y] id :=
      Filter.mem_of_superset (φ.open_source.mem_nhds hy) fun _ hz ↦ φ.left_inv hz
    have h1 := DFunLike.congr_fun ((mfderiv_comp y hds hd).symm.trans hev.mfderiv_eq) v
    rw [mfderiv_id] at h1
    exact eq_of_heq ((tangentSpaceCast_apply_heq (φ.left_inv hy) _).trans
      ((heq_of_eq h1).trans (tangentSpaceCast_apply_heq (φ.left_inv hy).symm v)))
  have hR : (mfderiv I I' φ y).comp g = ContinuousLinearMap.id ℝ (TangentSpace I' (φ y)) := by
    ext w; have hev : (φ ∘ φ.symm) =ᶠ[𝓝 (φ y)] id :=
      Filter.mem_of_superset (φ.open_target.mem_nhds (φ.map_source hy)) fun _ hz ↦ φ.right_inv hz
    have h1 := DFunLike.congr_fun
      ((mfderiv_comp (φ y) (by rwa [φ.left_inv hy]) hds).symm.trans hev.mfderiv_eq) w
    rw [mfderiv_id] at h1
    exact eq_of_heq (((by rintro _ rfl u; exact HEq.rfl : ∀ {z : M} (hz : z = y)
      (u : TangentSpace I z), HEq (mfderiv I I' φ y (tangentSpaceCast I z y u))
        (mfderiv I I' φ z u)) (φ.left_inv hy) _).trans ((heq_of_eq h1).trans
          (tangentSpaceCast_apply_heq (I := I') (congrArg φ (φ.left_inv hy)).symm w)))
  have hinv : (mfderiv I I' φ y).inverse = g := ContinuousLinearMap.inverse_eq hR hL
  exact ⟨fun v ↦ hinv ▸ DFunLike.congr_fun hL v, fun w ↦ hinv ▸ DFunLike.congr_fun hR w,
    fun w ↦ hinv ▸ tangentSpaceCast_apply_heq (φ.left_inv hy) _⟩

private lemma exists_mdiffAt_tangent_extend {y₀ : N} (u : TangentSpace I' y₀) :
    ∃ U : ∀ y : N, TangentSpace I' y, MDiffAt (T% U) y₀ ∧ U y₀ = u := by
  let e := trivializationAt E' (TangentSpace I') y₀
  have hy : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  refine ⟨fun y ↦ e.symm y (e ⟨y₀, u⟩).2, ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp),
    e.symm_apply_apply_mk hy u⟩
  rw [contMDiffAt_section_iff]
  refine (contMDiffAt_const (c := (e ⟨y₀, u⟩).2)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hy] with y hyB
  change (e ⟨y, e.symm y (e ⟨y₀, u⟩).2⟩).2 = (e ⟨y₀, u⟩).2; rw [e.apply_mk_symm hyB]

/-- On an open pseudoholomorphic chart `φ : OpenPartialHomeomorph M N`, the differential at
`x ∈ φ.source` intertwines the Nijenhuis tensors of `J` and `J'`. -/
theorem mfderiv_nijenhuis_of_openPartialHomeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    (φ : OpenPartialHomeomorph M N)
    (hφ : ContMDiffOn I I' ∞ φ φ.source) (hφs : ContMDiffOn I' I ∞ φ.symm φ.target)
    (hhol : IsPseudoholomorphicOn J J' φ φ.source)
    {x : M} (hx : x ∈ φ.source) (v w : TangentSpace I x) :
    mfderiv I I' φ x (J.nijenhuis x v w) =
      J'.nijenhuis (φ x) (mfderiv I I' φ x v) (mfderiv I I' φ x w) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨V, hV, hVx0⟩ := exists_mdiffAt_tangent_extend (I' := I') (mfderiv I I' φ x v)
  obtain ⟨W, hW, hWx0⟩ := exists_mdiffAt_tangent_extend (I' := I') (mfderiv I I' φ x w)
  have hmp_mdiff {U : ∀ y : N, TangentSpace I' y} (hU : MDiffAt (T% U) (φ x)) :
      MDiffAt (T% (VectorField.mpullback I I' φ U)) x := by
    have htsym : MDiffAt (tangentMap I' I φ.symm) ⟨φ x, U (φ x)⟩ :=
      ((hφs.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).contMDiffAt_tangentMap
        (m := ∞) (by simp)).mdifferentiableAt (by simp)
    refine (htsym.comp x (hU.comp x ((hφ.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)))).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    exact TotalSpace.ext (φ.left_inv hy).symm
      ((openPartialHomeomorph_mfderiv_inv φ hφ hφs hy).2.2 (U (φ y)))
  have hcomm_ev (U : ∀ y : N, TangentSpace I' y) :
      (fun y ↦ J y (VectorField.mpullback I I' φ U y)) =ᶠ[𝓝 x]
        VectorField.mpullback I I' φ (fun z ↦ J' z (U z)) := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    obtain ⟨hL, hR, _⟩ := openPartialHomeomorph_mfderiv_inv φ hφ hφs hy
    have h1 := ((isPseudoholomorphicOn_iff.mp hhol y hy).isPseudoholomorphicAt_of_mem_nhds
      (φ.open_source.mem_nhds hy)).mfderiv_apply_commute ((mfderiv I I' φ y).inverse (U (φ y)))
    rw [hR] at h1; have h2 := congrArg (mfderiv I I' φ y).inverse h1; rw [hL] at h2; exact h2
  have hφ_cmd :=
    (hφ.contMDiffAt (φ.open_source.mem_nhds hx)).of_le (m := minSmoothness ℝ 2) (by simp)
  have hbr {U₁ U₂ : ∀ y : N, TangentSpace I' y} (h₁ : MDiffAt (T% U₁) (φ x))
      (h₂ : MDiffAt (T% U₂) (φ x)) :=
    (VectorField.mpullback_mlieBracket h₁ h₂ hφ_cmd le_rfl).symm
  obtain ⟨hLx, hRx, _⟩ := openPartialHomeomorph_mfderiv_inv φ hφ hφs hx
  have hN := J.nijenhuis_apply (hmp_mdiff hV) (hmp_mdiff hW)
  have hN' := J'.nijenhuis_apply hV hW
  rw [VectorField.mpullback_apply, hVx0, hLx, VectorField.mpullback_apply, hWx0, hLx] at hN
  rw [hVx0, hWx0] at hN'
  rw [(hcomm_ev V).mlieBracket_vectorField_eq (hcomm_ev W),
    (hcomm_ev V).mlieBracket_vectorField_eq
      (EventuallyEq.rfl (f := VectorField.mpullback I I' φ W)),
    (EventuallyEq.rfl (f := VectorField.mpullback I I' φ V)).mlieBracket_vectorField_eq
      (hcomm_ev W),
    hbr (J'.mdifferentiableAt_apply hV) (J'.mdifferentiableAt_apply hW),
    hbr hV hW, hbr (J'.mdifferentiableAt_apply hV) hW, hbr hV (J'.mdifferentiableAt_apply hW)] at hN
  have hhol_x := (isPseudoholomorphicOn_iff.mp hhol x hx).isPseudoholomorphicAt_of_mem_nhds
    (φ.open_source.mem_nhds hx)
  rw [hN, hN']
  simp only [map_sub, hhol_x.mfderiv_apply_commute, VectorField.mpullback_apply, hRx]

/-- Any smooth pseudoholomorphic diffeomorphism intertwines the Nijenhuis tensors of the source
and target almost complex structures. -/
theorem IsPseudoholomorphic.mfderiv_nijenhuis [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    {φ : M ≃ₘ^∞⟮I, I'⟯ N} (hφ : IsPseudoholomorphic J J' φ)
    (x : M) (v w : TangentSpace I x) :
    mfderiv I I' φ x (J.nijenhuis x v w) =
      J'.nijenhuis (φ x) (mfderiv I I' φ x v) (mfderiv I I' φ x w) :=
  mfderiv_nijenhuis_of_openPartialHomeomorph φ.toHomeomorph.toOpenPartialHomeomorph
    φ.contMDiff.contMDiffOn φ.symm.contMDiff.contMDiffOn
    (isPseudoholomorphicOn_iff.mpr fun y _ ↦
      (isPseudoholomorphic_iff.mp hφ y).isPseudoholomorphicWithinAt)
    (Set.mem_univ x) v w

/-- Any smooth pseudoholomorphic diffeomorphism maps the torsion subspace at `x` onto the
torsion subspace at `φ x`. -/
theorem IsPseudoholomorphic.map_torsionSubspace [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    {φ : M ≃ₘ^∞⟮I, I'⟯ N} (hφ : IsPseudoholomorphic J J' φ) (x : M) :
    Submodule.map (mfderiv I I' φ x).toLinearMap (J.torsionSubspace x) =
      J'.torsionSubspace (φ x) := by
  refine le_antisymm ?_ ?_
  · rw [SmoothAlmostComplexStructure.torsionSubspace, Submodule.map_iSup]
    refine iSup_le fun v ↦ ?_; rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    change mfderiv I I' φ x (J.nijenhuis x v w) ∈ J'.torsionSubspace (φ x)
    rw [hφ.mfderiv_nijenhuis x v w]; exact J'.nijenhuis_mem_torsionSubspace (φ x) _ _
  · obtain ⟨_, hR, _⟩ := openPartialHomeomorph_mfderiv_inv φ.toHomeomorph.toOpenPartialHomeomorph
      φ.contMDiff.contMDiffOn φ.symm.contMDiff.contMDiffOn (Set.mem_univ x)
    have hR' : ∀ w', mfderiv I I' φ x ((mfderiv I I' φ x).inverse w') = w' := hR
    rw [SmoothAlmostComplexStructure.torsionSubspace]
    refine iSup_le fun v' ↦ ?_; rintro _ ⟨w', rfl⟩
    exact ⟨J.nijenhuis x ((mfderiv I I' φ x).inverse v') ((mfderiv I I' φ x).inverse w'),
      J.nijenhuis_mem_torsionSubspace x _ _,
      by change mfderiv I I' φ x _ = _; rw [hφ.mfderiv_nijenhuis, hR', hR']; rfl⟩

namespace SmoothAlmostComplexStructure
/-- Two almost complex manifolds $(M, J)$ and $(N, J')$ are **locally equivalent** at points
$p \in M$ and $q \in N$ if there exists a smooth open partial diffeomorphism sending $p$ to $q$
that is $(J, J')$-pseudoholomorphic on its source. -/
def AreLocallyEquivalentAt (J : SmoothAlmostComplexStructure I M)
    (J' : SmoothAlmostComplexStructure I' N) (p : M) (q : N) : Prop :=
  ∃ φ : OpenPartialHomeomorph M N, p ∈ φ.source ∧ φ p = q ∧
    ContMDiffOn I I' ∞ φ φ.source ∧ ContMDiffOn I' I ∞ φ.symm φ.target ∧
    IsPseudoholomorphicOn J J' φ φ.source
@[simp, grind =] theorem areLocallyEquivalentAt_iff (J : SmoothAlmostComplexStructure I M)
    (J' : SmoothAlmostComplexStructure I' N) (p : M) (q : N) :
    AreLocallyEquivalentAt J J' p q ↔
      ∃ φ : OpenPartialHomeomorph M N, p ∈ φ.source ∧ φ p = q ∧
        ContMDiffOn I I' ∞ φ φ.source ∧ ContMDiffOn I' I ∞ φ.symm φ.target ∧
        IsPseudoholomorphicOn J J' φ φ.source := Iff.rfl

/-- Local equivalence of almost complex manifolds is reflexive. -/
theorem AreLocallyEquivalentAt.refl (J : SmoothAlmostComplexStructure I M) (p : M) :
    AreLocallyEquivalentAt J J p p :=
  ⟨OpenPartialHomeomorph.refl M, Set.mem_univ p, rfl, contMDiffOn_id, contMDiffOn_id,
    isPseudoholomorphicOn_iff.mpr fun x _ ↦
      (isPseudoholomorphicAt_id J x).isPseudoholomorphicWithinAt⟩

/-- Local equivalence of almost complex manifolds is symmetric. -/
theorem AreLocallyEquivalentAt.symm {J : SmoothAlmostComplexStructure I M}
    {J' : SmoothAlmostComplexStructure I' N} {p : M} {q : N}
    (h : AreLocallyEquivalentAt J J' p q) : AreLocallyEquivalentAt J' J q p := by
  obtain ⟨φ, hp, rfl, hφ, hφs, hhol⟩ := h
  refine ⟨φ.symm, φ.map_source hp, φ.left_inv hp, hφs, hφ,
    isPseudoholomorphicOn_iff.mpr fun y hy ↦ ?_⟩
  have hx := φ.map_target hy
  have hhol_x := (isPseudoholomorphicOn_iff.mp hhol (φ.symm y) hx).isPseudoholomorphicAt_of_mem_nhds
    (φ.open_source.mem_nhds hx)
  obtain ⟨hL, hR, hH⟩ := openPartialHomeomorph_mfderiv_inv φ hφ hφs hx
  have hds := (hφs.contMDiffAt (φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  refine (isPseudoholomorphicAt_of_hasMFDerivAt hds.hasMFDerivAt fun w ↦ ?_)
    |>.isPseudoholomorphicWithinAt
  have hφy : φ (φ.symm y) = y := φ.right_inv hy
  have heq (u : TangentSpace I' y) :
      (mfderiv I I' φ (φ.symm y)).inverse (hφy.symm ▸ u) = mfderiv I' I φ.symm y u :=
    eq_of_heq ((hH (hφy.symm ▸ u)).trans
      ((by rintro _ rfl; exact HEq.rfl : ∀ {z : N} (hz : z = y),
        HEq (mfderiv I' I φ.symm z (hz.symm ▸ u)) (mfderiv I' I φ.symm y u)) hφy))
  have hJcast : J' (φ (φ.symm y)) (hφy.symm ▸ w) = hφy.symm ▸ J' y w :=
    (by rintro _ rfl; rfl : ∀ {z : N} (hz : z = y), J' z (hz.symm ▸ w) = hz.symm ▸ J' y w) hφy
  have h1 := hhol_x.mfderiv_apply_commute ((mfderiv I I' φ (φ.symm y)).inverse (hφy.symm ▸ w))
  rw [hR, hJcast] at h1
  have h2 := congrArg (mfderiv I I' φ (φ.symm y)).inverse h1
  rw [hL, heq w, heq (J' y w)] at h2; exact h2.symm

/-- Local equivalence of almost complex manifolds is transitive. -/
theorem AreLocallyEquivalentAt.trans {J : SmoothAlmostComplexStructure I M}
    {J' : SmoothAlmostComplexStructure I' N} {J'' : SmoothAlmostComplexStructure I'' P}
    {p : M} {q : N} {r : P}
    (h₁ : AreLocallyEquivalentAt J J' p q) (h₂ : AreLocallyEquivalentAt J' J'' q r) :
    AreLocallyEquivalentAt J J'' p r := by
  obtain ⟨φ, hp, rfl, hφ, hφs, hhol₁⟩ := h₁; obtain ⟨ψ, hq, rfl, hψ, hψs, hhol₂⟩ := h₂
  exact ⟨φ.trans ψ, ⟨hp, hq⟩, rfl, hψ.comp (hφ.mono Set.inter_subset_left) fun _ hx ↦ hx.2,
    hφs.comp (hψs.mono Set.inter_subset_left) fun _ hy ↦ hy.2,
    isPseudoholomorphicOn_iff.mpr fun x hx ↦
      (((isPseudoholomorphicOn_iff.mp hhol₂ (φ x) hx.2).isPseudoholomorphicAt_of_mem_nhds
        (ψ.open_source.mem_nhds hx.2)).comp
        ((isPseudoholomorphicOn_iff.mp hhol₁ x hx.1).isPseudoholomorphicAt_of_mem_nhds
          (φ.open_source.mem_nhds hx.1))).isPseudoholomorphicWithinAt⟩

/-- Every global smooth pseudoholomorphic diffeomorphism witnesses local equivalence. -/
theorem _root_.TauCeti.IsPseudoholomorphic.areLocallyEquivalentAt
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    {φ : M ≃ₘ^∞⟮I, I'⟯ N} (hφ : IsPseudoholomorphic J J' φ) (p : M) :
    AreLocallyEquivalentAt J J' p (φ p) :=
  ⟨φ.toHomeomorph.toOpenPartialHomeomorph, Set.mem_univ p, rfl,
    φ.contMDiff.contMDiffOn, φ.symm.contMDiff.contMDiffOn,
    isPseudoholomorphicOn_iff.mpr fun x _ ↦
      (isPseudoholomorphic_iff.mp hφ x).isPseudoholomorphicWithinAt⟩

private lemma nijenhuis_ne_zero_of_areLocallyEquivalentAt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    {p : M} {q : N} (h : AreLocallyEquivalentAt J J' p q) (hne : J.nijenhuis p ≠ 0) :
    J'.nijenhuis q ≠ 0 := by
  intro h0; obtain ⟨φ, hp, rfl, hφ, hφs, hhol⟩ := h
  obtain ⟨hL, _, _⟩ := openPartialHomeomorph_mfderiv_inv φ hφ hφs hp
  apply hne; ext v w
  have hnat := mfderiv_nijenhuis_of_openPartialHomeomorph φ hφ hφs hhol hp v w
  rw [h0] at hnat; simpa [hL] using congrArg (mfderiv I I' φ p).inverse hnat

/-- Local equivalence preserves non-vanishing of the Nijenhuis tensor. -/
theorem AreLocallyEquivalentAt.nijenhuis_ne_zero_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    {p : M} {q : N} (h : AreLocallyEquivalentAt J J' p q) :
    J.nijenhuis p ≠ 0 ↔ J'.nijenhuis q ≠ 0 :=
  ⟨nijenhuis_ne_zero_of_areLocallyEquivalentAt h,
    nijenhuis_ne_zero_of_areLocallyEquivalentAt h.symm⟩
end SmoothAlmostComplexStructure
end Naturality

/-! ### Distinguished vector fields, adapted frames, and uniqueness up to sign -/

namespace SmoothAlmostComplexStructure
section DistinguishedFields
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

omit [FiniteDimensional ℝ E] in
/-- Helper: applying $J$ preserves `ContMDiffOn` of local vector fields. -/
private lemma contMDiffOn_apply {U : Set M} {X : ∀ x : M, TangentSpace I x}
    (hX : ContMDiffOn I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)) U) :
    ContMDiffOn I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (J x (X x))) U :=
  J.toEndomorphism.contMDiff.contMDiffOn.clm_bundle_apply hX

/-- Tensoriality of $[f X, J(f X)]$ modulo the torsion subspace: at any point $x$ where
$X_x \in \mathcal{V}_x$, we have $[f X, J(f X)]_x - f(x)^2 [X, JX]_x \in \mathcal{V}_x$. -/
theorem mlieBracket_smul_sub_sq_smul_mem_torsionSubspace {x : M}
    {f : M → ℝ} {X : ∀ y : M, TangentSpace I y}
    (hf : MDiffAt f x) (hX : MDiffAt (T% X) x) (hXm : X x ∈ J.torsionSubspace x) :
    VectorField.mlieBracket I (f • X) (fun y ↦ J y ((f • X) y)) x -
      (f x) ^ 2 • VectorField.mlieBracket I X (fun y ↦ J y (X y)) x ∈ J.torsionSubspace x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hJX : MDiffAt (T% (fun y ↦ J y (X y))) x := J.mdifferentiableAt_apply hX
  rw [show (fun y ↦ J y ((f • X) y)) = f • fun y ↦ J y (X y) from
      funext fun y ↦ map_smul (J.toEndomorphism y) (f y) (X y),
    VectorField.mlieBracket_smul_left hf hX, VectorField.mlieBracket_smul_right hf hJX,
    show (-(mvfderiv I f x ((f • fun y ↦ J y (X y)) x))) • X x +
        f x • (mvfderiv I f x (X x) • J x (X x) +
          f x • mlieBracket I X (fun y ↦ J y (X y)) x) -
        f x ^ 2 • mlieBracket I X (fun y ↦ J y (X y)) x =
        (-(mvfderiv I f x ((f • fun y ↦ J y (X y)) x))) • X x +
          (f x * mvfderiv I f x (X x)) • J x (X x) by
      rw [smul_add, smul_smul, smul_smul, ← sq]; abel]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hXm)
    (Submodule.smul_mem _ _ (J.apply_mem_torsionSubspace hXm))

/-- Generalized tensoriality: for $Y = a X + b (JX)$ with $X_x \in \mathcal{V}_x$, we have
$[Y, JY]_x - (a(x)^2 + b(x)^2)[X, JX]_x \in \mathcal{V}_x$. -/
theorem mlieBracket_linComb_sub_mem_torsionSubspace {x : M}
    {a b : M → ℝ} {X : ∀ y : M, TangentSpace I y}
    (ha : MDiffAt a x) (hb : MDiffAt b x) (hX : MDiffAt (T% X) x)
    (hXm : X x ∈ J.torsionSubspace x) :
    let Y : ∀ y : M, TangentSpace I y := a • X + b • fun y ↦ J y (X y)
    VectorField.mlieBracket I Y (fun y ↦ J y (Y y)) x -
      (a x ^ 2 + b x ^ 2) • VectorField.mlieBracket I X (fun y ↦ J y (X y)) x ∈
        J.torsionSubspace x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  intro Y; have hJX := J.mdifferentiableAt_apply hX; have hJXm := J.apply_mem_torsionSubspace hXm
  have hJY : (fun y ↦ J y (Y y)) = a • (fun y ↦ J y (X y)) + (-b) • X := by
    ext y
    change (J.toEndomorphism y) (a y • X y + b y • (J.toEndomorphism y) (X y)) =
      a y • (J.toEndomorphism y) (X y) + (-b y) • X y
    rw [map_add, map_smul, map_smul, show (J.toEndomorphism y) ((J.toEndomorphism y) (X y)) =
      -(X y) from J.apply_apply y (X y), smul_neg, neg_smul]
  have h1 : mlieBracket I Y (fun y ↦ J y (Y y)) x =
      mlieBracket I (a • X) (a • fun y ↦ J y (X y)) x + mlieBracket I (a • X) ((-b) • X) x +
      mlieBracket I (b • fun y ↦ J y (X y)) (a • fun y ↦ J y (X y)) x +
      mlieBracket I (b • fun y ↦ J y (X y)) ((-b) • X) x := by
    rw [hJY, mlieBracket_add_left (ha.smul_section hX) (hb.smul_section hJX),
      mlieBracket_add_right (ha.smul_section hJX) (hb.neg.smul_section hX),
      mlieBracket_add_right (ha.smul_section hJX) (hb.neg.smul_section hX)]; abel
  have hself {f g : M → ℝ} {Z : ∀ y : M, TangentSpace I y} (hf : MDiffAt f x) (hg : MDiffAt g x)
      (hZ : MDiffAt (T% Z) x) (hZm : Z x ∈ J.torsionSubspace x) :
      mlieBracket I (f • Z) (g • Z) x ∈ J.torsionSubspace x := by
    rw [mlieBracket_smul_left hf hZ, mlieBracket_smul_right hg hZ, mlieBracket_self,
      Pi.zero_apply, smul_zero, add_zero, smul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hZm) (Submodule.smul_mem _ _ hZm)
  have ht1 : mlieBracket I (a • X) (a • fun y ↦ J y (X y)) x -
      a x ^ 2 • mlieBracket I X (fun y ↦ J y (X y)) x ∈ J.torsionSubspace x := by
    have h := J.mlieBracket_smul_sub_sq_smul_mem_torsionSubspace ha hX hXm
    rwa [show (fun y ↦ J y ((a • X) y)) = a • fun y ↦ J y (X y) from
      funext fun y ↦ map_smul (J.toEndomorphism y) (a y) (X y)] at h
  have ht4 : mlieBracket I (b • fun y ↦ J y (X y)) ((-b) • X) x -
      b x ^ 2 • mlieBracket I X (fun y ↦ J y (X y)) x ∈ J.torsionSubspace x := by
    have h := J.mlieBracket_smul_sub_sq_smul_mem_torsionSubspace hb hJX hJXm
    rw [show (fun y ↦ J y ((b • fun z ↦ J z (X z)) y)) = (-b) • X from funext fun y ↦ by
      change (J.toEndomorphism y) (b y • (J.toEndomorphism y) (X y)) = (-b y) • X y
      rw [map_smul, show (J.toEndomorphism y) ((J.toEndomorphism y) (X y)) =
        -(X y) from J.apply_apply y (X y), smul_neg, neg_smul],
      show mlieBracket I (fun y ↦ J y (X y)) (fun y ↦ J y (J y (X y))) x =
        mlieBracket I X (fun y ↦ J y (X y)) x by
      rw [show (fun y ↦ J y (J y (X y))) = -X from funext fun y ↦ J.apply_apply y (X y),
        mlieBracket_neg_right, mlieBracket_swap_apply, _root_.neg_neg]] at h
    exact h
  rw [show mlieBracket I Y (fun y ↦ J y (Y y)) x -
      (a x ^ 2 + b x ^ 2) • mlieBracket I X (fun y ↦ J y (X y)) x =
      (mlieBracket I (a • X) (a • fun y ↦ J y (X y)) x -
        a x ^ 2 • mlieBracket I X (fun y ↦ J y (X y)) x) +
      mlieBracket I (a • X) ((-b) • X) x + mlieBracket I (b • fun y ↦ J y (X y))
        (a • fun y ↦ J y (X y)) x + (mlieBracket I (b • fun y ↦ J y (X y)) ((-b) • X) x -
        b x ^ 2 • mlieBracket I X (fun y ↦ J y (X y)) x) by rw [h1, add_smul]; abel]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ ht1 (hself ha hb.neg hX hXm)) (hself hb ha hJX hJXm)) ht4

/-- A vector field `X` is **distinguished** on `U` if it is smooth on `U` and satisfies
$X_x \in \mathcal{V}_x$, $X_x \ne 0$, and $N_J(X_x, [X, JX]_x) = X_x$ for every $x \in U$. -/
def IsDistinguishedFieldOn (U : Set M) (X : ∀ x : M, TangentSpace I x) : Prop :=
  ContMDiffOn I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)) U ∧
    ∀ x ∈ U, X x ∈ J.torsionSubspace x ∧ X x ≠ 0 ∧
      J.nijenhuis x (X x) (VectorField.mlieBracket I X (fun y ↦ J y (X y)) x) = X x

@[simp, grind =] theorem isDistinguishedFieldOn_iff (U : Set M) (X : ∀ x : M, TangentSpace I x) :
    J.IsDistinguishedFieldOn U X ↔ ContMDiffOn I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)) U ∧
      ∀ x ∈ U, X x ∈ J.torsionSubspace x ∧ X x ≠ 0 ∧
        J.nijenhuis x (X x) (VectorField.mlieBracket I X (fun y ↦ J y (X y)) x) = X x := Iff.rfl

/-- A global smooth vector field `X` is **distinguished** for `J` if at every point `x`,
$X_x \in \mathcal{V}_x$, $X_x \ne 0$, and $N_J(X_x, [X, JX]_x) = X_x$. -/
def IsDistinguishedField (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  ∀ x : M, X x ∈ J.torsionSubspace x ∧ X x ≠ 0 ∧
    J.nijenhuis x (X x) (VectorField.mlieBracket I X (applyField J X) x) = X x

@[simp, grind =] theorem isDistinguishedField_iff
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    J.IsDistinguishedField X ↔ ∀ x : M, X x ∈ J.torsionSubspace x ∧ X x ≠ 0 ∧
      J.nijenhuis x (X x) (VectorField.mlieBracket I X (applyField J X) x) = X x := Iff.rfl

theorem isDistinguishedField_iff_isDistinguishedFieldOn_univ
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    J.IsDistinguishedField X ↔ J.IsDistinguishedFieldOn Set.univ X := by
  simp only [IsDistinguishedField, IsDistinguishedFieldOn, coe_applyField]
  exact ⟨fun h ↦ ⟨X.contMDiff.contMDiffOn, fun x _ ↦ h x⟩, fun h x ↦ h.2 x (Set.mem_univ x)⟩

theorem IsDistinguishedFieldOn.mono {J : SmoothAlmostComplexStructure I M}
    {U V : Set M} {X : ∀ x : M, TangentSpace I x}
    (hX : J.IsDistinguishedFieldOn U X) (hVU : V ⊆ U) : J.IsDistinguishedFieldOn V X :=
  ⟨hX.1.mono hVU, fun x hx ↦ hX.2 x (hVU hx)⟩

/-- Negating a vector field preserves `[X, JX]`. -/
theorem mlieBracket_neg_apply_self (X : ∀ x : M, TangentSpace I x) (x : M) :
    VectorField.mlieBracket I (-X) (fun y ↦ J y ((-X) y)) x =
      VectorField.mlieBracket I X (fun y ↦ J y (X y)) x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [show (fun y ↦ J y ((-X) y)) = -(fun y ↦ J y (X y)) from
    funext fun y ↦ map_neg (J.toEndomorphism y) (X y),
    mlieBracket_neg_left, mlieBracket_neg_right, _root_.neg_neg]

theorem mlieBracket_neg_applyField (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    VectorField.mlieBracket I (-X) (applyField J (-X)) =
      VectorField.mlieBracket I X (applyField J X) := by
  simp only [coe_applyField]; exact funext (J.mlieBracket_neg_apply_self X)

theorem IsDistinguishedFieldOn.neg {J : SmoothAlmostComplexStructure I M}
    {U : Set M} {X : ∀ x : M, TangentSpace I x} (hX : J.IsDistinguishedFieldOn U X) :
    J.IsDistinguishedFieldOn U (-X) := by
  refine ⟨((contMDiffOn_const (c := (-1 : ℝ))).smul_section hX.1).congr fun y _ ↦
    TotalSpace.ext rfl (heq_of_eq (neg_one_smul ℝ (X y)).symm), fun x hx ↦ ?_⟩
  obtain ⟨hmem, hne, hN⟩ := hX.2 x hx
  refine ⟨Submodule.neg_mem _ hmem, neg_ne_zero.mpr hne, ?_⟩
  rw [J.mlieBracket_neg_apply_self X x, Pi.neg_apply, map_neg, _root_.neg_apply, hN]

theorem IsDistinguishedField.neg {J : SmoothAlmostComplexStructure I M}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (hX : J.IsDistinguishedField X) :
    J.IsDistinguishedField (-X) :=
  (J.isDistinguishedField_iff_isDistinguishedFieldOn_univ _).mpr
    ((J.isDistinguishedField_iff_isDistinguishedFieldOn_univ _).mp hX).neg

/-- A tangent vector $v \in T_p M$ is **distinguished** at $p$ if it is the value at $p$ of some
local smooth distinguished vector field on an open neighborhood of $p$. -/
def IsDistinguishedVectorAt (p : M) (v : TangentSpace I p) : Prop :=
  ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ X : ∀ x : M, TangentSpace I x,
    J.IsDistinguishedFieldOn U X ∧ X p = v

@[simp, grind =] theorem isDistinguishedVectorAt_iff (p : M) (v : TangentSpace I p) :
    J.IsDistinguishedVectorAt p v ↔ ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ X : ∀ x : M, TangentSpace I x, J.IsDistinguishedFieldOn U X ∧ X p = v := Iff.rfl
theorem IsDistinguishedVectorAt.mem_torsionSubspace {J : SmoothAlmostComplexStructure I M}
    {p : M} {v : TangentSpace I p} (hv : J.IsDistinguishedVectorAt p v) :
    v ∈ J.torsionSubspace p := by obtain ⟨U, _, hp, X, hX, rfl⟩ := hv; exact (hX.2 p hp).1
theorem IsDistinguishedVectorAt.ne_zero {J : SmoothAlmostComplexStructure I M}
    {p : M} {v : TangentSpace I p} (hv : J.IsDistinguishedVectorAt p v) : v ≠ 0 := by
  obtain ⟨U, _, hp, X, hX, rfl⟩ := hv; exact (hX.2 p hp).2.1
theorem IsDistinguishedVectorAt.neg {J : SmoothAlmostComplexStructure I M}
    {p : M} {v : TangentSpace I p} (hv : J.IsDistinguishedVectorAt p v) :
    J.IsDistinguishedVectorAt p (-v) := by
  obtain ⟨U, hU, hp, X, hX, rfl⟩ := hv; exact ⟨U, hU, hp, -X, hX.neg, rfl⟩
theorem isDistinguishedVectorAt_neg_iff {p : M} {v : TangentSpace I p} :
    J.IsDistinguishedVectorAt p (-v) ↔ J.IsDistinguishedVectorAt p v :=
  ⟨fun h ↦ by simpa using h.neg, IsDistinguishedVectorAt.neg⟩

/-- An almost complex manifold $(M, J)$ **admits local distinguished fields** if every point lies
in an open set supporting a smooth distinguished vector field. -/
def HasLocalDistinguishedFields : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ X : ∀ x : M, TangentSpace I x,
    J.IsDistinguishedFieldOn U X

@[simp, grind =] theorem hasLocalDistinguishedFields_iff :
    J.HasLocalDistinguishedFields ↔ ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ X : ∀ x : M, TangentSpace I x, J.IsDistinguishedFieldOn U X := Iff.rfl
theorem IsDistinguishedField.hasLocalDistinguishedFields {J : SmoothAlmostComplexStructure I M}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (hX : J.IsDistinguishedField X) :
    J.HasLocalDistinguishedFields :=
  fun p ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ p, X,
    (J.isDistinguishedField_iff_isDistinguishedFieldOn_univ X).mp hX⟩

private lemma exists_mdiff_coeffs_in_torsionSubspace (hE : Module.finrank ℝ E = 4)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) {X Y : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (X y)) U)
    (hY : ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (Y y)) U)
    (hXm : ∀ y ∈ U, X y ∈ J.torsionSubspace y) (hXne : ∀ y ∈ U, X y ≠ 0)
    (hYm : ∀ y ∈ U, Y y ∈ J.torsionSubspace y) :
    ∃ a b : M → ℝ, MDiffAt a x ∧ MDiffAt b x ∧
      Y =ᶠ[𝓝 x] (a • X + b • fun y ↦ J y (X y)) := by
  let e := trivializationAt E (TangentSpace I) x
  have hxB : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let coord (Z : ∀ y : M, TangentSpace I y) (y : M) : E := (e ⟨y, Z y⟩).2
  have hcmd {Z : ∀ y : M, TangentSpace I y}
      (hZ : ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (Z y)) U) : MDiffAt (coord Z) x :=
    ((contMDiffAt_section_iff x).mp (hZ.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp)
  have hJX := J.contMDiffOn_apply hX
  have hli_x : LinearIndependent ℝ ![coord X x, coord (fun y ↦ J y (X y)) x] := by
    convert (J.linearIndependent_pair_at (hXne x hx)).map'
      (e.continuousLinearEquivAt ℝ x hxB).toLinearEquiv.toLinearMap (LinearEquiv.ker _) using 1
    ext i; fin_cases i <;> simp [coord, Trivialization.continuousLinearEquivAt_apply]
  let S := Submodule.span ℝ (Set.range ![coord X x, coord (fun y ↦ J y (X y)) x])
  let bS : Module.Basis (Fin 2) ℝ S := Module.Basis.span hli_x
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl S
  let pr := Submodule.projectionOnto S Q hQ
  let α : Fin 2 → (E →L[ℝ] ℝ) := fun i ↦ (bS.coord i ∘ₗ pr).toContinuousLinearMap
  have hdual (i j : Fin 2) : α i (![coord X x, coord (fun y ↦ J y (X y)) x] j) =
      if i = j then 1 else 0 := by
    have hbj : (bS j : E) = ![coord X x, coord (fun y ↦ J y (X y)) x] j :=
      congrArg Subtype.val (Module.Basis.span_apply hli_x j)
    rw [← hbj]; change bS.coord i (pr (bS j : E)) = _
    rw [Submodule.projectionOnto_apply_left hQ (bS j), bS.coord_apply, bS.repr_self]
    simp [Finsupp.single_apply, eq_comm]
  let m00 y := α 0 (coord X y); let m01 y := α 0 (coord (fun z ↦ J z (X z)) y)
  let m10 y := α 1 (coord X y); let m11 y := α 1 (coord (fun z ↦ J z (X z)) y)
  let r0 y := α 0 (coord Y y); let r1 y := α 1 (coord Y y)
  let detM y := m00 y * m11 y - m01 y * m10 y
  let a y := (r0 y * m11 y - m01 y * r1 y) / detM y
  let b y := (m00 y * r1 y - r0 y * m10 y) / detM y
  have hmd {i : Fin 2} {Z : ∀ y : M, TangentSpace I y}
      (hZ : ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (Z y)) U) :
      MDiffAt (fun y ↦ α i (coord Z y)) x :=
    ((α i).differentiable.mdifferentiable _).comp x (hcmd hZ)
  have hdet_md : MDiffAt detM x := ((hmd hX).mul (hmd hJX)).sub ((hmd hJX).mul (hmd hX))
  have hdet_ne : detM x ≠ 0 := by
    have hd : m00 x = 1 ∧ m01 x = 0 ∧ m10 x = 0 ∧ m11 x = 1 :=
      ⟨by simpa [m00] using hdual 0 0, by simpa [m01] using hdual 0 1,
       by simpa [m10] using hdual 1 0, by simpa [m11] using hdual 1 1⟩
    simp [detM, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  refine ⟨a, b, (((hmd hY).mul (hmd hJX)).sub ((hmd hJX).mul (hmd hY))).div hdet_md hdet_ne,
    (((hmd hX).mul (hmd hY)).sub ((hmd hY).mul (hmd hX))).div hdet_md hdet_ne, ?_⟩
  filter_upwards [hU.mem_nhds hx, e.open_baseSet.mem_nhds hxB,
    hdet_md.continuousAt.eventually_ne hdet_ne] with y hyU hyB hdet_y
  have hYspan := hYm y hyU
  rw [J.torsionSubspace_eq_span_of_mem_ne_zero hE (hXm y hyU) (hXne y hyU),
    Submodule.mem_span_pair] at hYspan
  obtain ⟨c, d, hcd⟩ := hYspan
  have hlin : coord Y y = c • coord X y + d • coord (fun z ↦ J z (X z)) y := by
    change (e ⟨y, Y y⟩).2 = _
    rw [← hcd, (e.linear ℝ hyB).map_add, (e.linear ℝ hyB).map_smul, (e.linear ℝ hyB).map_smul]
  have heq0 : r0 y = c * m00 y + d * m01 y := by simp [r0, m00, m01, hlin]
  have heq1 : r1 y = c * m10 y + d * m11 y := by simp [r1, m10, m11, hlin]
  have hca : a y = c := by dsimp only [a, detM]; rw [div_eq_iff hdet_y, heq0, heq1]; ring
  have hdb : b y = d := by dsimp only [b, detM]; rw [div_eq_iff hdet_y, heq0, heq1]; ring
  change Y y = a y • X y + b y • J y (X y); rw [hca, hdb, hcd]

/-- **Uniqueness up to sign of distinguished vector fields** (pointwise): in real dimension four,
any two distinguished fields on an open set `U` agree up to sign at every point of `U`. -/
theorem IsDistinguishedFieldOn.eq_or_eq_neg_at (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {U : Set M} (hU : IsOpen U)
    {X Y : ∀ x : M, TangentSpace I x}
    (hX : J.IsDistinguishedFieldOn U X) (hY : J.IsDistinguishedFieldOn U Y)
    {x : M} (hx : x ∈ U) : Y x = X x ∨ Y x = -X x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨a, b, ha, hb, hYev⟩ := J.exists_mdiff_coeffs_in_torsionSubspace hE hU hx hX.1 hY.1
    (fun y hy ↦ (hX.2 y hy).1) (fun y hy ↦ (hX.2 y hy).2.1) (fun y hy ↦ (hY.2 y hy).1)
  have hXmd := (hX.1.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hbr_eq := hYev.mlieBracket_vectorField_eq (hYev.mono fun y hy ↦ congrArg (J y) hy)
  have hmem := J.mlieBracket_linComb_sub_mem_torsionSubspace ha hb hXmd (hX.2 x hx).1
  have hYx : Y x = a x • X x + b x • J x (X x) := hYev.eq_of_nhds
  have hNY : a x • X x + b x • J x (X x) =
      (a x ^ 2 + b x ^ 2) • (a x • X x - b x • J x (X x)) := by
    have hdiff : J.nijenhuis x (Y x) (mlieBracket I Y (fun y ↦ J y (Y y)) x -
        (a x ^ 2 + b x ^ 2) • mlieBracket I X (fun y ↦ J y (X y)) x) = 0 :=
      J.nijenhuis_eq_zero_of_mem_torsionSubspace hE (hY.2 x hx).1 (hbr_eq ▸ hmem)
    rw [map_sub, sub_eq_zero] at hdiff
    calc a x • X x + b x • J x (X x) = Y x := hYx.symm
      _ = J.nijenhuis x (Y x) (mlieBracket I Y (fun y ↦ J y (Y y)) x) := (hY.2 x hx).2.2.symm
      _ = (a x ^ 2 + b x ^ 2) • (a x • X x - b x • J x (X x)) := by
          rw [hdiff, map_smul, hYx, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
            J.nijenhuis_apply_left, (hX.2 x hx).2.2, smul_neg, sub_eq_add_neg]
  have hcomb : ((a x ^ 2 + b x ^ 2) * a x - a x) • X x +
      (-((a x ^ 2 + b x ^ 2) * b x) - b x) • J x (X x) = 0 :=
    (show _ = (a x ^ 2 + b x ^ 2) • (a x • X x - b x • J x (X x)) -
      (a x • X x + b x • J x (X x)) by module).trans (sub_eq_zero.mpr hNY.symm)
  have hli := Fintype.linearIndependent_iff.mp (J.linearIndependent_pair_at (hX.2 x hx).2.1)
    ![(a x ^ 2 + b x ^ 2) * a x - a x, -((a x ^ 2 + b x ^ 2) * b x) - b x]
    (by simpa [Fin.sum_univ_two] using hcomb)
  have hc0 : (a x ^ 2 + b x ^ 2) * a x - a x = 0 := hli 0
  have hc1 : -((a x ^ 2 + b x ^ 2) * b x) - b x = 0 := hli 1
  have hb0 : b x = 0 := (mul_eq_zero.mp (by linarith :
    (a x ^ 2 + b x ^ 2 + 1) * b x = 0)).resolve_left (by positivity)
  have ha_ne : a x ≠ 0 := fun ha0 ↦
    (hY.2 x hx).2.1 (by rw [hYx, ha0, hb0, zero_smul, zero_smul, add_zero])
  have ha_sq : a x ^ 2 = 1 := by
    rw [hb0] at hc0
    linarith [(mul_eq_zero.mp (by linarith : a x * (a x ^ 2 - 1) = 0)).resolve_left ha_ne]
  exact (sq_eq_one_iff.mp ha_sq).imp (fun h1 ↦ by simp [hYx, h1, hb0])
    (fun h2 ↦ by simp [hYx, h2, hb0])

/-- Two local distinguished fields on an open set `U` agree locally with `X` or `-X` near `x`. -/
theorem IsDistinguishedFieldOn.eventuallyEq_or_eventuallyEq_neg (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {U : Set M} (hU : IsOpen U)
    {X Y : ∀ x : M, TangentSpace I x}
    (hX : J.IsDistinguishedFieldOn U X) (hY : J.IsDistinguishedFieldOn U Y)
    {x : M} (hx : x ∈ U) : Y =ᶠ[𝓝 x] X ∨ Y =ᶠ[𝓝 x] -X := by
  let e := trivializationAt E (TangentSpace I) x
  have hxB : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hXc := ((contMDiffAt_section_iff x).mp (hX.1.contMDiffAt (hU.mem_nhds hx))).continuousAt
  have hYc := ((contMDiffAt_section_iff x).mp (hY.1.contMDiffAt (hU.mem_nhds hx))).continuousAt
  have hX0 : (e ⟨x, X x⟩).2 ≠ 0 := fun h0 ↦ (hX.2 x hx).2.1 <|
    (e.continuousLinearEquivAt ℝ x hxB).injective (by rw [map_zero]; exact h0)
  rcases hX.eq_or_eq_neg_at hE hU hY hx with hpos | hneg
  · left
    have hne : (e ⟨x, Y x⟩).2 + (e ⟨x, X x⟩).2 ≠ 0 := by
      rw [hpos, ← two_smul ℝ]; exact smul_ne_zero two_ne_zero hX0
    filter_upwards [hU.mem_nhds hx, e.open_baseSet.mem_nhds hxB,
      (hYc.add hXc).eventually_ne hne] with y hyU hyB hne_y
    exact (hX.eq_or_eq_neg_at hE hU hY hyU).resolve_right fun hn ↦ hne_y (by
      change (e ⟨y, Y y⟩).2 + (e ⟨y, X y⟩).2 = 0; rw [hn, (e.linear ℝ hyB).map_neg, neg_add_cancel])
  · right
    have hne : (e ⟨x, Y x⟩).2 - (e ⟨x, X x⟩).2 ≠ 0 := by
      rw [hneg, (e.linear ℝ hxB).map_neg, sub_eq_add_neg, ← two_smul ℝ, smul_neg, neg_ne_zero]
      exact smul_ne_zero two_ne_zero hX0
    filter_upwards [hU.mem_nhds hx, e.open_baseSet.mem_nhds hxB,
      (hYc.sub hXc).eventually_ne hne] with y hyU hyB hne_y
    exact (hX.eq_or_eq_neg_at hE hU hY hyU).resolve_left fun hp ↦ hne_y (by
      change (e ⟨y, Y y⟩).2 - (e ⟨y, X y⟩).2 = 0; rw [hp, sub_self])

/-- On a connected open set `U`, two distinguished fields agree everywhere on `U` or are opposite
everywhere on `U`. -/
theorem IsDistinguishedFieldOn.eq_or_eq_neg_on_connected (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {U : Set M} (hU : IsOpen U) (hconn : IsPreconnected U)
    {X Y : ∀ x : M, TangentSpace I x}
    (hX : J.IsDistinguishedFieldOn U X) (hY : J.IsDistinguishedFieldOn U Y) :
    (∀ x ∈ U, Y x = X x) ∨ (∀ x ∈ U, Y x = -X x) := by
  have hne_neg : ∀ x ∈ U, X x ≠ -X x := fun x hx h0 ↦ (hX.2 x hx).2.1 <|
    (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h0 :
      (2 : ℝ) • X x = 0)).resolve_left two_ne_zero
  have hS₁ : IsOpen {x ∈ U | Y x = X x} := isOpen_iff_mem_nhds.mpr fun x ⟨hxU, hx⟩ ↦
    (hX.eventuallyEq_or_eventuallyEq_neg hE hU hY hxU).elim
      (fun hp ↦ by filter_upwards [hU.mem_nhds hxU, hp] with y hyU hy using ⟨hyU, hy⟩)
      (fun hn ↦ absurd (hx.symm.trans hn.eq_of_nhds) (hne_neg x hxU))
  have hS₂ : IsOpen {x ∈ U | Y x = -X x} := isOpen_iff_mem_nhds.mpr fun x ⟨hxU, hx⟩ ↦
    (hX.eventuallyEq_or_eventuallyEq_neg hE hU hY hxU).elim
      (fun hp ↦ absurd (hp.eq_of_nhds.symm.trans hx) (hne_neg x hxU))
      (fun hn ↦ by filter_upwards [hU.mem_nhds hxU, hn] with y hyU hy using ⟨hyU, hy⟩)
  exact (hconn.subset_or_subset hS₁ hS₂
    (Set.disjoint_left.mpr fun x h1 h2 ↦ hne_neg x h1.1 (h1.2.symm.trans h2.2))
    fun x hx ↦ (hX.eq_or_eq_neg_at hE hU hY hx).elim (fun h ↦ Or.inl ⟨hx, h⟩)
      (fun h ↦ Or.inr ⟨hx, h⟩)).imp (fun h1 x hx ↦ (h1 hx).2) (fun h2 x hx ↦ (h2 hx).2)

/-- Two distinguished tangent vectors at the same point agree up to sign. -/
theorem IsDistinguishedVectorAt.eq_or_eq_neg (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {p : M} {v w : TangentSpace I p}
    (hv : J.IsDistinguishedVectorAt p v) (hw : J.IsDistinguishedVectorAt p w) :
    w = v ∨ w = -v := by
  obtain ⟨U₁, hU₁, hp₁, X₁, hX₁, rfl⟩ := hv; obtain ⟨U₂, hU₂, hp₂, X₂, hX₂, rfl⟩ := hw
  exact (hX₁.mono Set.inter_subset_left).eq_or_eq_neg_at hE (hU₁.inter hU₂)
    (hX₂.mono Set.inter_subset_right) ⟨hp₁, hp₂⟩

/-- Any two local distinguished fields near `x` produce the exact same transversal bracket
`[X, JX] x` at `x`. -/
theorem IsDistinguishedFieldOn.mlieBracket_eq (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    {X Y : ∀ x : M, TangentSpace I x}
    (hX : J.IsDistinguishedFieldOn U X) (hY : J.IsDistinguishedFieldOn V Y)
    {x : M} (hxU : x ∈ U) (hxV : x ∈ V) :
    VectorField.mlieBracket I Y (fun y ↦ J y (Y y)) x =
      VectorField.mlieBracket I X (fun y ↦ J y (X y)) x := by
  rcases (hX.mono Set.inter_subset_left).eventuallyEq_or_eventuallyEq_neg hE (hU.inter hV)
    (hY.mono Set.inter_subset_right) ⟨hxU, hxV⟩ with hpos | hneg
  · exact hpos.mlieBracket_vectorField_eq (hpos.mono fun y hy ↦ congrArg (J y) hy)
  · rw [hneg.mlieBracket_vectorField_eq (hneg.mono fun y hy ↦ congrArg (J y) hy),
      J.mlieBracket_neg_apply_self X x]

/-- For any distinguished field `X` on `U`, `[X, JX] x` lies outside $\mathcal{V}_x$. -/
theorem IsDistinguishedFieldOn.mlieBracket_notMem_torsionSubspace (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {U : Set M} {X : ∀ x : M, TangentSpace I x}
    (hX : J.IsDistinguishedFieldOn U X) {x : M} (hx : x ∈ U) :
    VectorField.mlieBracket I X (fun y ↦ J y (X y)) x ∉ J.torsionSubspace x := fun hmem ↦
  (hX.2 x hx).2.1 <| (hX.2 x hx).2.2.symm.trans <|
    J.nijenhuis_eq_zero_of_mem_torsionSubspace hE (hX.2 x hx).1 hmem

/-- The **adapted frame** `(X x, J x (X x), [X, JX] x, J x ([X, JX] x))` at `x ∈ U`, bundled as a
basis of `TangentSpace I x`. -/
def IsDistinguishedFieldOn.adaptedBasis (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {U : Set M} {X : ∀ x : M, TangentSpace I x}
    (hX : J.IsDistinguishedFieldOn U X) {x : M} (hx : x ∈ U) :
    Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
  J.adaptedBasisOfNotMem hE (hX.2 x hx).1 (hX.2 x hx).2.1
    (hX.mlieBracket_notMem_torsionSubspace hE hx)

@[simp, grind =] theorem IsDistinguishedFieldOn.adaptedBasis_apply (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {U : Set M} {X : ∀ x : M, TangentSpace I x}
    (hX : J.IsDistinguishedFieldOn U X) {x : M} (hx : x ∈ U) (i : Fin 4) :
    hX.adaptedBasis hE hx i =
      ![X x, J x (X x), VectorField.mlieBracket I X (fun y ↦ J y (X y)) x,
        J x (VectorField.mlieBracket I X (fun y ↦ J y (X y)) x)] i := by
  simp [adaptedBasis]

/-- The canonical globally defined smooth transversal vector field $T = [X, JX]$ on a
four-dimensional almost complex manifold admitting local distinguished fields. -/
def canonicalTransversalField (hE : Module.finrank ℝ E = 4)
    (hJ : J.HasLocalDistinguishedFields) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun p :=
    let hU := Classical.choose_spec (hJ p); let X := Classical.choose hU.2.2
    VectorField.mlieBracket I X (fun y ↦ J y (X y)) p
  contMDiff_toFun := by
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    intro p; obtain ⟨U, hU, hp, X, hX⟩ := hJ p
    have hbr : ContMDiffAt I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y (VectorField.mlieBracket I X (fun z ↦ J z (X z)) y)) p :=
      ((ContMDiffWithinAt.mlieBracketWithin_vectorField (m := ∞) (n := ∞)
        (hX.1 p hp) (J.contMDiffOn_apply hX.1 p hp) hU.uniqueMDiffOn hp (by simp)).contMDiffAt
        (hU.mem_nhds hp)).congr_of_eventuallyEq (Filter.mem_of_superset (hU.mem_nhds hp) fun y hy ↦
          TotalSpace.ext rfl (heq_of_eq (mlieBracketWithin_of_isOpen hU hy).symm))
    refine hbr.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hp] with y hy
    have hyU := Classical.choose_spec (hJ y)
    exact TotalSpace.ext rfl
      (heq_of_eq (hX.mlieBracket_eq hE hU hyU.1 (Classical.choose_spec hyU.2.2) hy hyU.2.1))

/-- On any open set supporting a distinguished field `X`, `canonicalTransversalField` agrees
with `[X, JX]`. -/
theorem canonicalTransversalField_eq_mlieBracket (hE : Module.finrank ℝ E = 4)
    (hJ : J.HasLocalDistinguishedFields) {U : Set M} (hU : IsOpen U)
    {X : ∀ x : M, TangentSpace I x} (hX : J.IsDistinguishedFieldOn U X) {x : M} (hx : x ∈ U) :
    J.canonicalTransversalField hE hJ x = VectorField.mlieBracket I X (fun y ↦ J y (X y)) x := by
  have hyU := Classical.choose_spec (hJ x)
  exact hX.mlieBracket_eq hE hU hyU.1 (Classical.choose_spec hyU.2.2) hx hyU.2.1
end DistinguishedFields
end SmoothAlmostComplexStructure

/-! ### Pseudoholomorphic pushforward of distinguished fields and adapted frames -/

section PseudoholomorphicPushforward
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] in
private lemma diffeomorph_mpullback_symm_apply_map (φ : M ≃ₘ^∞⟮I, I'⟯ N)
    (X : ∀ x : M, TangentSpace I x) (x : M) :
    VectorField.mpullback I' I φ.symm X (φ x) = mfderiv I I' φ x (X x) := by
  obtain ⟨_, _, hH⟩ := openPartialHomeomorph_mfderiv_inv
    φ.symm.toHomeomorph.toOpenPartialHomeomorph
    φ.symm.contMDiff.contMDiffOn φ.contMDiff.contMDiffOn (Set.mem_univ (φ x))
  exact eq_of_heq ((hH (X (φ.symm (φ x)))).trans
    ((by rintro _ rfl; exact HEq.rfl : ∀ {z : M}, z = x →
      HEq (mfderiv I I' φ z (X z)) (mfderiv I I' φ x (X x))) (φ.symm_apply_apply x)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma diffeomorph_mpullback_symm_J_apply
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    {φ : M ≃ₘ^∞⟮I, I'⟯ N} (hφ : IsPseudoholomorphic J J' φ)
    (X : ∀ x : M, TangentSpace I x) :
    (fun z ↦ J' z (VectorField.mpullback I' I φ.symm X z)) =
      VectorField.mpullback I' I φ.symm (fun w ↦ J w (X w)) := by
  ext z; obtain ⟨x, hx_eq⟩ := φ.surjective z; change φ x = z at hx_eq; subst hx_eq
  rw [diffeomorph_mpullback_symm_apply_map, diffeomorph_mpullback_symm_apply_map]
  exact ((isPseudoholomorphic_iff.mp hφ x).mfderiv_apply_commute (X x)).symm

/-- Pushforward of a local distinguished field along a smooth pseudoholomorphic diffeomorphism is
again distinguished on the image open set. -/
theorem IsPseudoholomorphic.isDistinguishedFieldOn_mpullback_symm
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    {φ : M ≃ₘ^∞⟮I, I'⟯ N} (hφ : IsPseudoholomorphic J J' φ)
    {U : Set M} (hU : IsOpen U) {X : ∀ x : M, TangentSpace I x}
    (hX : J.IsDistinguishedFieldOn U X) :
    J'.IsDistinguishedFieldOn (φ.symm ⁻¹' U) (VectorField.mpullback I' I φ.symm X) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨((φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
      (hX.1.comp φ.symm.contMDiff.contMDiffOn fun _ hz ↦ hz)).congr fun z _ ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨x, hx_eq⟩ := φ.surjective z; change φ x = z at hx_eq; subst hx_eq
    exact TotalSpace.ext (by simp) ((heq_of_eq (diffeomorph_mpullback_symm_apply_map φ X x)).trans
      ((by rintro _ rfl; exact HEq.rfl : ∀ {w : M}, w = x →
        HEq (mfderiv I I' φ x (X x)) (mfderiv I I' φ w (X w))) (φ.symm_apply_apply x)))
  · obtain ⟨x, hx_eq⟩ := φ.surjective y; change φ x = y at hx_eq; subst hx_eq
    have hx : x ∈ U := by simpa using hy
    have hY_x := diffeomorph_mpullback_symm_apply_map φ X x
    have hXmd : MDiffAt (T% X) (φ.symm (φ x)) := by
      rw [φ.symm_apply_apply x]
      exact (hX.1.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hbr : mlieBracket I' (VectorField.mpullback I' I φ.symm X)
        (fun z ↦ J' z (VectorField.mpullback I' I φ.symm X z)) (φ x) =
        mfderiv I I' φ x (mlieBracket I X (fun w ↦ J w (X w)) x) := by
      rw [diffeomorph_mpullback_symm_J_apply hφ X, ← diffeomorph_mpullback_symm_apply_map]
      exact (VectorField.mpullback_mlieBracket hXmd (J.mdifferentiableAt_apply hXmd)
        (φ.symm.contMDiff.of_le (by simp)).contMDiffAt le_rfl).symm
    refine ⟨by rw [← hφ.map_torsionSubspace x, hY_x]; exact ⟨X x, (hX.2 x hx).1, rfl⟩,
      fun h0 ↦ (hX.2 x hx).2.1 <| by
        have h1 := Diffeomorph.mfderiv_symm_apply_mfderiv_apply φ (by simp) x (X x)
        rw [← hY_x, h0, map_zero] at h1; exact h1.symm, ?_⟩
    rw [hY_x, hbr, ← hφ.mfderiv_nijenhuis x (X x), (hX.2 x hx).2.2]

/-- Any smooth pseudoholomorphic diffeomorphism sends distinguished tangent vectors at `p` to
distinguished tangent vectors at `φ p`. -/
theorem IsPseudoholomorphic.isDistinguishedVectorAt_mfderiv
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    {φ : M ≃ₘ^∞⟮I, I'⟯ N} (hφ : IsPseudoholomorphic J J' φ)
    {p : M} {v : TangentSpace I p} (hv : J.IsDistinguishedVectorAt p v) :
    J'.IsDistinguishedVectorAt (φ p) (mfderiv I I' φ p v) := by
  obtain ⟨U, hU, hp, X, hX, rfl⟩ := hv
  exact ⟨φ.symm ⁻¹' U, hU.preimage φ.symm.continuous, by simpa using hp,
    VectorField.mpullback I' I φ.symm X, hφ.isDistinguishedFieldOn_mpullback_symm hU hX,
    diffeomorph_mpullback_symm_apply_map φ X p⟩

/-- Any smooth pseudoholomorphic diffeomorphism intertwines the canonical transversal vector
fields of four-dimensional almost complex manifolds admitting local distinguished fields. -/
theorem IsPseudoholomorphic.mfderiv_canonicalTransversalField
    (hE : Module.finrank ℝ E = 4) (hE' : Module.finrank ℝ E' = 4)
    {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}
    (hJ : J.HasLocalDistinguishedFields) (hJ' : J'.HasLocalDistinguishedFields)
    {φ : M ≃ₘ^∞⟮I, I'⟯ N} (hφ : IsPseudoholomorphic J J' φ) (p : M) :
    mfderiv I I' φ p (J.canonicalTransversalField hE hJ p) =
      J'.canonicalTransversalField hE' hJ' (φ p) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, hp, X, hX⟩ := hJ p
  rw [J.canonicalTransversalField_eq_mlieBracket hE hJ hU hX hp,
    J'.canonicalTransversalField_eq_mlieBracket hE' hJ' (hU.preimage φ.symm.continuous)
      (hφ.isDistinguishedFieldOn_mpullback_symm hU hX) (by simpa using hp),
    diffeomorph_mpullback_symm_J_apply hφ X, ← diffeomorph_mpullback_symm_apply_map]
  have hXmd : MDiffAt (T% X) (φ.symm (φ p)) := by
    rw [φ.symm_apply_apply p]; exact (hX.1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  exact VectorField.mpullback_mlieBracket (I := I') (I' := I) (f := φ.symm)
    hXmd (J.mdifferentiableAt_apply hXmd) (φ.symm.contMDiff.of_le (by simp)).contMDiffAt le_rfl

/-- A pseudoholomorphic self-diffeomorphism fixing a point `p` fixes `T p` and `J p (T p)` and
sends any distinguished vector `v` at `p` to `±v`. -/
theorem pseudoholomorphicSubgroup_fix_adaptedFrame (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.HasLocalDistinguishedFields)
    {φ : M ≃ₘ^∞⟮I, I⟯ M} (hφ : φ ∈ PaperLib.Diffeomorph.pseudoholomorphicSubgroup J)
    {p : M} (hφp : φ p = p) {v : TangentSpace I p} (hv : J.IsDistinguishedVectorAt p v) :
    (mfderiv I I φ p v = v ∨ mfderiv I I φ p v = -v) ∧
      mfderiv I I φ p (J.canonicalTransversalField hE hJ p) =
        J.canonicalTransversalField hE hJ p ∧
      mfderiv I I φ p (J p (J.canonicalTransversalField hE hJ p)) =
        J p (J.canonicalTransversalField hE hJ p) := by
  have hhol : IsPseudoholomorphic J J φ :=
    PaperLib.Diffeomorph.mem_pseudoholomorphicSubgroup_iff.mp hφ
  have hv' : J.IsDistinguishedVectorAt p (mfderiv I I φ p v) := by
    have h1 := hhol.isDistinguishedVectorAt_mfderiv hv; rwa [hφp] at h1
  have hT : mfderiv I I φ p (J.canonicalTransversalField hE hJ p) =
      J.canonicalTransversalField hE hJ p :=
    eq_of_heq ((heq_of_eq (hhol.mfderiv_canonicalTransversalField hE hE hJ hJ p)).trans
      ((by rintro _ rfl; exact HEq.rfl : ∀ {q : M}, q = p →
        HEq (J.canonicalTransversalField hE hJ q) (J.canonicalTransversalField hE hJ p)) hφp))
  have hJT : mfderiv I I φ p (J p (J.canonicalTransversalField hE hJ p)) =
      J p (J.canonicalTransversalField hE hJ p) :=
    eq_of_heq ((heq_of_eq ((isPseudoholomorphic_iff.mp hhol p).mfderiv_apply_commute _)).trans
      ((by rintro _ rfl w _ h; cases eq_of_heq h; exact HEq.rfl :
        ∀ {q : M}, q = p → ∀ (w : TangentSpace I q) (w' : TangentSpace I p),
          HEq w w' → HEq (J q w) (J p w')) hφp _ _ (heq_of_eq hT)))
  exact ⟨hv.eq_or_eq_neg hE hv', hT, hJT⟩

end PseudoholomorphicPushforward

/-! ### The $\mathbb{Z}_2$-principal double cover of distinguished vectors -/

section DoubleCover
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **adapted frame double cover** $F \subseteq TM$ consisting of all distinguished tangent
vectors of a smooth almost complex manifold $(M, J)$. -/
abbrev AdaptedFrameCover (J : SmoothAlmostComplexStructure I M) : Type _ :=
  { z : TangentBundle I M // J.IsDistinguishedVectorAt z.1 z.2 }

namespace AdaptedFrameCover
/-- The natural projection $\pi : F \to M$ sending $(p, v)$ to $p$. -/
def proj (J : SmoothAlmostComplexStructure I M) (z : AdaptedFrameCover J) : M := z.1.1
theorem proj_def (J : SmoothAlmostComplexStructure I M) (z : AdaptedFrameCover J) :
    proj J z = z.1.1 := rfl
@[simp, grind =] theorem proj_apply (J : SmoothAlmostComplexStructure I M)
    (z : AdaptedFrameCover J) : proj J z = z.1.1 := rfl
/-- The covering projection $\pi : F \to M$ is continuous. -/
theorem continuous_proj (J : SmoothAlmostComplexStructure I M) : Continuous (proj J) :=
  (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val

omit [FiniteDimensional ℝ E] in
/-- Fiberwise negation on the tangent bundle `TangentBundle I M` is continuous. -/
theorem continuous_tangentBundle_neg :
    Continuous (fun z : TangentBundle I M ↦ (⟨z.1, -z.2⟩ : TangentBundle I M)) := by
  rw [continuous_iff_continuousAt]; intro z
  let e := trivializationAt E (TangentSpace I) z.1
  have hz : z ∈ e.source := e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' z.1)
  have he_inv : ContinuousAt e.toPartialEquiv.symm (z.1, -(e z).2) :=
    e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds
      (e.mem_target.mpr (FiberBundle.mem_baseSet_trivializationAt' z.1)))
  have hf : ContinuousAt (fun w : TangentBundle I M ↦ (w.1, -(e w).2)) z :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.prodMk
      (continuous_neg.continuousAt.comp (continuous_snd.continuousAt.comp
        (e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hz))))
  refine (ContinuousAt.comp (g := e.toPartialEquiv.symm)
    (f := fun w : TangentBundle I M ↦ (w.1, -(e w).2)) he_inv hf).congr ?_
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  have hwB : w.1 ∈ e.baseSet := e.mem_source.mp hw
  have h1 : (⟨w.1, -w.2⟩ : TangentBundle I M) ∈ e.source := e.mem_source.mpr hwB
  have h2 : e ⟨w.1, -w.2⟩ = (w.1, -(e w).2) :=
    Prod.ext (e.proj_toFun _ h1) ((e.linear ℝ hwB).map_neg w.2)
  change e.toPartialEquiv.symm (w.1, -(e w).2) = ⟨w.1, -w.2⟩; rw [← h2]
  exact e.toPartialEquiv.left_inv h1

/-- The free deck involution $\iota : F \to F$ sending $(p, v)$ to $(p, -v)$. -/
def negInvolution (J : SmoothAlmostComplexStructure I M) :
    AdaptedFrameCover J ≃ₜ AdaptedFrameCover J where
  toFun z := ⟨⟨z.1.1, -z.1.2⟩, z.2.neg⟩
  invFun z := ⟨⟨z.1.1, -z.1.2⟩, z.2.neg⟩
  left_inv z := Subtype.ext (TotalSpace.ext rfl (heq_of_eq (_root_.neg_neg z.1.2)))
  right_inv z := Subtype.ext (TotalSpace.ext rfl (heq_of_eq (_root_.neg_neg z.1.2)))
  continuous_toFun :=
    (continuous_tangentBundle_neg (I := I) (M := M)).comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun :=
    (continuous_tangentBundle_neg (I := I) (M := M)).comp continuous_subtype_val |>.subtype_mk _

@[simp, grind =] theorem negInvolution_apply (J : SmoothAlmostComplexStructure I M)
    (z : AdaptedFrameCover J) : (negInvolution J z).1 = ⟨z.1.1, -z.1.2⟩ := rfl
@[simp] theorem negInvolution_negInvolution (J : SmoothAlmostComplexStructure I M)
    (z : AdaptedFrameCover J) : negInvolution J (negInvolution J z) = z :=
  (negInvolution J).left_inv z
@[simp] theorem proj_negInvolution (J : SmoothAlmostComplexStructure I M)
    (z : AdaptedFrameCover J) : proj J (negInvolution J z) = proj J z := rfl
/-- The deck involution $\iota$ acts freely on `AdaptedFrameCover J`. -/
theorem negInvolution_ne_self (J : SmoothAlmostComplexStructure I M)
    (z : AdaptedFrameCover J) : negInvolution J z ≠ z := fun h ↦
  z.2.ne_zero <| (smul_eq_zero.mp (by
    rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr
      (congrArg (fun w : AdaptedFrameCover J ↦ (w.1.2 : E)) h) : (2 : ℝ) • z.1.2 = 0)).resolve_left
    two_ne_zero

private lemma eq_or_eq_negInvolution_of_proj_eq (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {z₁ z₂ : AdaptedFrameCover J}
    (h : proj J z₁ = proj J z₂) : z₂ = z₁ ∨ z₂ = negInvolution J z₁ := by
  rcases z₁ with ⟨⟨p₁, v₁⟩, hv₁⟩; rcases z₂ with ⟨⟨p₂, v₂⟩, hv₂⟩
  change p₁ = p₂ at h; subst h
  rcases hv₁.eq_or_eq_neg hE hv₂ with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma isOpen_sheet_eq (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {U : Set M} (hU : IsOpen U)
    {X : ∀ x : M, TangentSpace I x} (hX : J.IsDistinguishedFieldOn U X) :
    IsOpen {z : AdaptedFrameCover J | z.1.1 ∈ U ∧ z.1.2 = X z.1.1} := by
  rw [isOpen_iff_mem_nhds]; rintro z ⟨hzU, hzEq⟩
  let y := z.1.1; let e := trivializationAt E (TangentSpace I) y
  have hyB : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
  have hXc := ((contMDiffAt_section_iff y).mp (hX.1.contMDiffAt (hU.mem_nhds hzU))).continuousAt
  have hzc : ContinuousAt (fun w : AdaptedFrameCover J ↦ (e w.1).2) z :=
    ContinuousAt.comp (f := Subtype.val) (g := fun t : TangentBundle I M ↦ (e t).2)
      (continuous_snd.continuousAt.comp
        (e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr hyB))))
      continuous_subtype_val.continuousAt
  have hXwc : ContinuousAt (fun w : AdaptedFrameCover J ↦ (e ⟨w.1.1, X w.1.1⟩).2) z :=
    ContinuousAt.comp (f := proj J) (g := fun x ↦ (e ⟨x, X x⟩).2) hXc
      (continuous_proj J).continuousAt
  have hX0 : (e ⟨y, X y⟩).2 ≠ 0 := fun h0 ↦ (hX.2 y hzU).2.1 <|
    (e.continuousLinearEquivAt ℝ y hyB).injective (by rw [map_zero]; exact h0)
  have hne : (e z.1).2 + (e ⟨y, X y⟩).2 ≠ 0 := by
    rw [show z.1 = ⟨y, X y⟩ from TotalSpace.ext rfl (heq_of_eq hzEq), ← two_smul ℝ]
    exact smul_ne_zero two_ne_zero hX0
  filter_upwards [(continuous_proj J).continuousAt.eventually (hU.mem_nhds hzU),
    (continuous_proj J).continuousAt.eventually (e.open_baseSet.mem_nhds hyB),
    (hzc.add hXwc).eventually_ne hne] with w hwU hwB hsum
  have hwB' : w.1.1 ∈ e.baseSet := hwB
  have hwx : J.IsDistinguishedVectorAt w.1.1 (X w.1.1) := ⟨U, hU, hwU, X, hX, rfl⟩
  refine ⟨hwU, (hwx.eq_or_eq_neg hE w.2).resolve_right fun hn' ↦ hsum ?_⟩
  change (e w.1).2 + (e ⟨w.1.1, X w.1.1⟩).2 = 0
  rw [show w.1 = ⟨w.1.1, -X w.1.1⟩ from TotalSpace.ext rfl (heq_of_eq hn'),
    (e.linear ℝ hwB').map_neg, neg_add_cancel]

/-- On any open set supporting a smooth distinguished field `X`, `AdaptedFrameCover.proj J` is
evenly covered with discrete two-element fiber `Bool`. -/
theorem isEvenlyCovered_bool (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {X : ∀ x : M, TangentSpace I x} (hX : J.IsDistinguishedFieldOn U X) :
    IsEvenlyCovered (proj J) p Bool := by
  classical
  have hne_neg : ∀ y ∈ U, X y ≠ -X y := fun y hy h0 ↦ (hX.2 y hy).2.1 <|
    (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h0 :
      (2 : ℝ) • X y = 0)).resolve_left two_ne_zero
  have hmemX : ∀ y ∈ U, J.IsDistinguishedVectorAt y (X y) := fun y hy ↦ ⟨U, hU, hy, X, hX, rfl⟩
  let H : proj J ⁻¹' U ≃ₜ U × Bool :=
    { toFun z := (⟨z.1.1.1, z.2⟩, decide (z.1.1.2 = X z.1.1.1))
      invFun yb := ⟨⟨⟨yb.1.1, if yb.2 then X yb.1.1 else -X yb.1.1⟩,
        by cases yb.2 <;> [exact (hmemX yb.1.1 yb.1.2).neg; exact hmemX yb.1.1 yb.1.2]⟩, yb.1.2⟩
      left_inv z := by
        rcases (hmemX z.1.1.1 z.2).eq_or_eq_neg hE z.1.2 with hpos | hneg
        · ext <;> simp [hpos]
        · exact Subtype.ext (Subtype.ext (TotalSpace.ext rfl
            (by simp [hneg, (hne_neg z.1.1.1 z.2).symm])))
      right_inv yb := by
        cases h : yb.2
        · exact Prod.ext (Subtype.ext rfl)
            (by simp [h, decide_eq_false (hne_neg yb.1.1 yb.1.2).symm])
        · exact Prod.ext (Subtype.ext rfl) (by simp [h])
      continuous_toFun := by
        refine Continuous.prodMk
          ((continuous_proj J).comp continuous_subtype_val |>.subtype_mk _) ?_
        rw [continuous_discrete_rng]; rintro (_ | _)
        · rw [show (fun z : proj J ⁻¹' U ↦ decide (z.1.1.2 = X z.1.1.1)) ⁻¹' {false} =
              Subtype.val ⁻¹' {z : AdaptedFrameCover J | z.1.1 ∈ U ∧ z.1.2 = -X z.1.1} from
            Set.ext fun z ↦ ⟨fun hne ↦ ⟨z.2,
              ((hmemX z.1.1.1 z.2).eq_or_eq_neg hE z.1.2).resolve_left (by simpa using hne)⟩,
              fun ⟨_, hn⟩ ↦ by
                simp [show z.1.1.2 ≠ X z.1.1.1 from fun h ↦ hne_neg z.1.1.1 z.2 (h.symm.trans hn)]⟩]
          exact (isOpen_sheet_eq hE hU hX.neg).preimage continuous_subtype_val
        · rw [show (fun z : proj J ⁻¹' U ↦ decide (z.1.1.2 = X z.1.1.1)) ⁻¹' {true} =
              Subtype.val ⁻¹' {z : AdaptedFrameCover J | z.1.1 ∈ U ∧ z.1.2 = X z.1.1} from
            Set.ext fun z ↦ by have hzU : z.1.1.1 ∈ U := z.2; simp [hzU]]
          exact (isOpen_sheet_eq hE hU hX).preimage continuous_subtype_val
      continuous_invFun := by
        rw [continuous_iff_continuousAt]; rintro ⟨⟨y, hy⟩, b⟩
        have hb : ∀ᶠ q : U × Bool in 𝓝 (⟨y, hy⟩, b), q.2 = b :=
          continuous_snd.continuousAt.eventually
            ((isOpen_discrete {b}).mem_nhds (Set.mem_singleton b))
        refine tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr ?_)
        have hstep {Y : ∀ x : M, TangentSpace I x} (hY : J.IsDistinguishedFieldOn U Y) (b₀ : Bool) :
            ContinuousAt (fun q : U × Bool ↦ TotalSpace.mk' E q.1.1 (Y q.1.1)) (⟨y, hy⟩, b₀) :=
          ContinuousAt.comp (f := fun q : U × Bool ↦ q.1.1) (g := fun x ↦ TotalSpace.mk' E x (Y x))
            (hY.1.continuousOn.continuousAt (hU.mem_nhds hy))
            (continuous_subtype_val.comp continuous_fst).continuousAt
        cases b <;> [exact (hstep hX.neg false).congr (by filter_upwards [hb] with q hq; simp [hq]);
                     exact (hstep hX true).congr (by filter_upwards [hb] with q hq; simp [hq])] }
  exact ⟨inferInstance, U, hp, hU, hU.preimage (continuous_proj J), H, fun _ ↦ rfl⟩

/-- The projection $\pi : F \to M$ is a covering map whenever $(M, J)$ admits local distinguished
fields. -/
theorem isCoveringMap_proj (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.HasLocalDistinguishedFields) :
    IsCoveringMap (proj J) := fun p ↦
  let ⟨_, hU, hp, _, hX⟩ := hJ p; (isEvenlyCovered_bool hE hU hp hX).to_isEvenlyCovered_preimage
/-- Every fiber of the adapted frame double cover has cardinality $2$. -/
theorem natCard_fiber_eq_two (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.HasLocalDistinguishedFields) (p : M) :
    Nat.card (proj J ⁻¹' {p}) = 2 := by
  obtain ⟨U, hU, hp, X, hX⟩ := hJ p
  rw [Nat.card_congr (isEvenlyCovered_bool hE hU hp hX).fiberHomeomorph.toEquiv.symm]; simp

/-- The adapted frame double cover admits a continuous global section if and only if $(M, J)$
admits a global smooth distinguished vector field. -/
theorem exists_continuous_section_iff_exists_isDistinguishedField (hE : Module.finrank ℝ E = 4)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.HasLocalDistinguishedFields) :
    (∃ s : M → AdaptedFrameCover J, Continuous s ∧ ∀ x, proj J (s x) = x) ↔
      ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, J.IsDistinguishedField X := by
  refine ⟨fun ⟨s, hs, hproj⟩ ↦ ?_, fun ⟨X, hX⟩ ↦
    ⟨fun x ↦ ⟨⟨x, X x⟩, ⟨Set.univ, isOpen_univ, trivial, X,
      (J.isDistinguishedField_iff_isDistinguishedFieldOn_univ X).mp hX, rfl⟩⟩,
      X.contMDiff.continuous.subtype_mk _, fun _ ↦ rfl⟩⟩
  have hsheet {p : M} {U : Set M} (hU : IsOpen U) (hp : p ∈ U) {Y : ∀ x : M, TangentSpace I x}
      (hY : J.IsDistinguishedFieldOn U Y)
      (hEq : s p = ⟨⟨p, Y p⟩, ⟨U, hU, hp, Y, hY, rfl⟩⟩) :
      ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ J.IsDistinguishedFieldOn W Y ∧
        ∀ x ∈ W, (s x).1 = TotalSpace.mk' E x (Y x) :=
    ⟨s ⁻¹' {z : AdaptedFrameCover J | z.1.1 ∈ U ∧ z.1.2 = Y z.1.1},
      (isOpen_sheet_eq hE hU hY).preimage hs, ⟨by rw [hEq]; exact hp, by rw [hEq]⟩,
      hY.mono fun x hx ↦ by have hpx : (s x).1.1 = x := hproj x; rw [← hpx]; exact hx.1,
      fun x hx ↦ TotalSpace.ext (hproj x) ((heq_of_eq hx.2).trans
        ((by rintro _ rfl; exact HEq.rfl : ∀ {q : M}, q = x → HEq (Y q) (Y x)) (hproj x)))⟩
  have hloc (p : M) : ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ Y : ∀ x : M, TangentSpace I x,
      J.IsDistinguishedFieldOn W Y ∧ ∀ x ∈ W, (s x).1 = TotalSpace.mk' E x (Y x) := by
    obtain ⟨U, hU, hp, X, hX⟩ := hJ p
    rcases eq_or_eq_negInvolution_of_proj_eq hE (hproj p).symm
        (z₁ := ⟨⟨p, X p⟩, ⟨U, hU, hp, X, hX, rfl⟩⟩) with hpos | hneg
    · obtain ⟨W, hW, hpW, hYW, hEq⟩ := hsheet hU hp hX hpos; exact ⟨W, hW, hpW, X, hYW, hEq⟩
    · obtain ⟨W, hW, hpW, hYW, hEq⟩ := hsheet hU hp hX.neg hneg; exact ⟨W, hW, hpW, -X, hYW, hEq⟩
  let Xfun : ∀ x : M, TangentSpace I x := fun x ↦ (s x).1.2
  have hXfun_mk (x : M) : TotalSpace.mk' E x (Xfun x) = (s x).1 :=
    TotalSpace.ext (hproj x).symm HEq.rfl
  refine ⟨⟨Xfun, fun p ↦ ?_⟩, fun p ↦ ?_⟩
  · obtain ⟨W, hW, hpW, Y, hY, heq⟩ := hloc p
    exact (hY.1.contMDiffAt (hW.mem_nhds hpW)).congr_of_eventuallyEq
      (Filter.mem_of_superset (hW.mem_nhds hpW) fun x hx ↦ (hXfun_mk x).trans (heq x hx))
  · obtain ⟨W, hW, hpW, Y, hY, heq⟩ := hloc p
    have hev : Xfun =ᶠ[𝓝 p] Y := Filter.mem_of_superset (hW.mem_nhds hpW) fun x hx ↦
      congrArg (fun t : TangentBundle I M ↦ (t.2 : E)) ((hXfun_mk x).trans (heq x hx))
    rw [PaperLib.SmoothAlmostComplexStructure.coe_applyField]
    change Xfun p ∈ J.torsionSubspace p ∧ Xfun p ≠ 0 ∧
      J.nijenhuis p (Xfun p) (mlieBracket I Xfun (fun y ↦ J y (Xfun y)) p) = Xfun p
    rw [hev.eq_of_nhds, hev.mlieBracket_vectorField_eq (hev.mono fun y hy ↦ congrArg (J y) hy)]
    exact hY.2 p hpW

/-- On a connected four-dimensional almost complex manifold admitting local distinguished fields,
the double cover `AdaptedFrameCover J` is disconnected if and only if $(M, J)$ admits a global
smooth distinguished vector field. -/
theorem not_connectedSpace_iff_exists_isDistinguishedField (hE : Module.finrank ℝ E = 4)
    [ConnectedSpace M] {J : SmoothAlmostComplexStructure I M} (hJ : J.HasLocalDistinguishedFields) :
    ¬ ConnectedSpace (AdaptedFrameCover J) ↔
      ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, J.IsDistinguishedField X := by
  classical
  rw [← exists_continuous_section_iff_exists_isDistinguishedField hE hJ]
  have hopen := (isCoveringMap_proj hE hJ).isOpenMap
  refine ⟨fun hnot ↦ ?_, fun ⟨s, hs, hproj⟩ hconn ↦ ?_⟩
  · have hneF : Nonempty (AdaptedFrameCover J) := by
      obtain ⟨p⟩ := ‹ConnectedSpace M›.toNonempty; obtain ⟨U, hU, hp, X, hX⟩ := hJ p
      exact ⟨⟨⟨p, X p⟩, ⟨U, hU, hp, X, hX, rfl⟩⟩⟩
    have hnotpre : ¬ IsPreconnected (Set.univ : Set (AdaptedFrameCover J)) := fun hp ↦
      hnot (@ConnectedSpace.mk _ _ ⟨hp⟩ hneF)
    rw [isPreconnected_iff_subset_of_disjoint_closed] at hnotpre; push Not at hnotpre
    obtain ⟨A, B, hAc, hBc, hcov, hdisj, hA, hB⟩ := hnotpre
    have hAB : Aᶜ = B := Set.ext fun z ↦
      ⟨fun hz ↦ (hcov trivial).resolve_left hz, fun hz hA' ↦ by
        have hm : z ∈ Set.univ ∩ (A ∩ B) := ⟨trivial, hA', hz⟩; rwa [hdisj] at hm⟩
    have hAo : IsOpen A := isClosed_compl_iff.mp (hAB ▸ hBc)
    have hAco : IsOpen Aᶜ := hAc.isOpen_compl
    let ι := negInvolution J
    let F₁ : Set (AdaptedFrameCover J) := A ∩ ι ⁻¹' Aᶜ
    let F₂ : Set (AdaptedFrameCover J) := A ∩ ι ⁻¹' A
    let F₀ : Set (AdaptedFrameCover J) := Aᶜ ∩ ι ⁻¹' Aᶜ
    have hF₁ : IsOpen F₁ := hAo.inter (hAco.preimage ι.continuous)
    have hF₂ : IsOpen F₂ := hAo.inter (hAo.preimage ι.continuous)
    have hF₀ : IsOpen F₀ := hAco.inter (hAco.preimage ι.continuous)
    have hcovM : (Set.univ : Set M) ⊆ proj J '' F₁ ∪ (proj J '' F₀ ∪ proj J '' F₂) := fun p _ ↦ by
      obtain ⟨U, hU, hp, X, hX⟩ := hJ p
      let z : AdaptedFrameCover J := ⟨⟨p, X p⟩, ⟨U, hU, hp, X, hX, rfl⟩⟩
      by_cases hz : z ∈ A <;> by_cases hι : ι z ∈ A
      · exact Or.inr (Or.inr ⟨z, ⟨hz, hι⟩, rfl⟩)
      · exact Or.inl ⟨z, ⟨hz, hι⟩, rfl⟩
      · exact Or.inl ⟨ι z, ⟨hι, by simpa [ι] using hz⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨z, ⟨hz, hι⟩, rfl⟩)
    have hdisj1 : Disjoint (proj J '' F₁) (proj J '' F₀ ∪ proj J '' F₂) :=
      Set.disjoint_left.mpr fun _ ⟨z₁, hz₁, hp₁⟩ h ↦ h.elim
        (fun ⟨z₀, hz₀, hp₀⟩ ↦ (eq_or_eq_negInvolution_of_proj_eq hE (hp₁.trans hp₀.symm)).elim
          (fun h ↦ hz₀.1 (h ▸ hz₁.1)) (fun h ↦ hz₀.2 (by simpa [ι, h] using hz₁.1)))
        (fun ⟨z₂, hz₂, hp₂⟩ ↦ (eq_or_eq_negInvolution_of_proj_eq hE (hp₁.trans hp₂.symm)).elim
          (fun h ↦ hz₁.2 (h ▸ hz₂.2)) (fun h ↦ hz₁.2 (h ▸ hz₂.1)))
    have hM₁ : ∀ p : M, ∃ z ∈ F₁, proj J z = p := fun p ↦ by
      rcases isPreconnected_univ.subset_or_subset (hopen _ hF₁)
          ((hopen _ hF₀).union (hopen _ hF₂)) hdisj1 hcovM with h1 | h02
      · exact h1 trivial
      · exfalso
        have hdisj02 : Disjoint (proj J '' F₀) (proj J '' F₂) :=
          Set.disjoint_left.mpr fun _ ⟨z₀, hz₀, hp₀⟩ ⟨z₂, hz₂, hp₂⟩ ↦
            (eq_or_eq_negInvolution_of_proj_eq hE (hp₀.trans hp₂.symm)).elim
              (fun h ↦ hz₀.1 (h ▸ hz₂.1)) (fun h ↦ hz₀.2 (h ▸ hz₂.1))
        rcases isPreconnected_univ.subset_or_subset (hopen _ hF₀) (hopen _ hF₂) hdisj02 h02
            with h0 | h2
        · obtain ⟨z, _, hznotB⟩ := Set.not_subset.mp hB
          obtain ⟨z₀, hz₀, hp₀⟩ := h0 (Set.mem_univ (proj J z))
          have hzA : z ∈ A := by by_contra h; exact hznotB (hAB ▸ h)
          exact (eq_or_eq_negInvolution_of_proj_eq hE hp₀).elim
            (fun h ↦ hz₀.1 (h ▸ hzA)) (fun h ↦ hz₀.2 (h ▸ hzA))
        · obtain ⟨z, _, hznotA⟩ := Set.not_subset.mp hA
          obtain ⟨z₂, hz₂, hp₂⟩ := h2 (Set.mem_univ (proj J z))
          exact (eq_or_eq_negInvolution_of_proj_eq hE hp₂).elim
            (fun h ↦ hznotA (h ▸ hz₂.1)) (fun h ↦ hznotA (h ▸ hz₂.2))
    let s : M → AdaptedFrameCover J := fun p ↦ Classical.choose (hM₁ p)
    have hs (p : M) : s p ∈ F₁ ∧ proj J (s p) = p := Classical.choose_spec (hM₁ p)
    refine ⟨s, continuous_def.mpr fun V hV ↦ ?_, fun p ↦ (hs p).2⟩
    rw [show s ⁻¹' V = proj J '' (F₁ ∩ V) from Set.ext fun p ↦
      ⟨fun hp ↦ ⟨s p, ⟨(hs p).1, hp⟩, (hs p).2⟩, fun ⟨z, ⟨hz₁, hzV⟩, hp⟩ ↦ by
        have heq : s p = z := (eq_or_eq_negInvolution_of_proj_eq hE (hp.trans (hs p).2.symm)).elim
          id (fun h ↦ absurd (by simpa [ι, h] using hz₁.1 : ι (s p) ∈ A) (hs p).1.2)
        simpa [heq] using hzV⟩]
    exact hopen _ (hF₁.inter hV)
  · obtain ⟨X, hX⟩ := (exists_continuous_section_iff_exists_isDistinguishedField hE hJ).mp
      ⟨s, hs, hproj⟩
    obtain ⟨p⟩ := ‹ConnectedSpace M›.toNonempty
    have hXon := (J.isDistinguishedField_iff_isDistinguishedFieldOn_univ X).mp hX
    have hne_neg : ∀ x : M, X x ≠ -X x := fun x h0 ↦ (hX x).2.1 <|
      (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h0 :
        (2 : ℝ) • X x = 0)).resolve_left two_ne_zero
    have hmemX (x : M) : J.IsDistinguishedVectorAt x (X x) :=
      ⟨Set.univ, isOpen_univ, trivial, X, hXon, rfl⟩
    rcases hconn.isPreconnected_univ.subset_or_subset
        (isOpen_sheet_eq hE isOpen_univ hXon) (isOpen_sheet_eq hE isOpen_univ hXon.neg)
        (Set.disjoint_left.mpr fun z h1 h2 ↦ hne_neg z.1.1 (h1.2.symm.trans h2.2))
        (fun z _ ↦ ((hmemX z.1.1).eq_or_eq_neg hE z.2).elim (fun h ↦ Or.inl ⟨trivial, h⟩)
          (fun h ↦ Or.inr ⟨trivial, h⟩)) with h1 | h2
    · exact hne_neg p (h1 (Set.mem_univ ⟨⟨p, -X p⟩, (hmemX p).neg⟩)).2.symm
    · exact hne_neg p (h2 (Set.mem_univ ⟨⟨p, X p⟩, hmemX p⟩)).2

end AdaptedFrameCover
end DoubleCover

section Witnesses
/-- Negative witness: the standard complex structure on `ℂ × ℂ` admits no local distinguished
vector fields. -/
theorem not_hasLocalDistinguishedFields_ofComplexManifold_prod :
    ¬ (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)).HasLocalDistinguishedFields
    := fun h ↦ let ⟨_, _, _, X, hX⟩ := h 0
  (hX.2 0 ‹_›).2.1 (by
    have h1 := (hX.2 0 ‹_›).2.2
    rw [SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold] at h1; simpa using h1.symm)

/-- Positive witness: any `SmoothAlmostComplexStructure` with `HasLocalDistinguishedFields` on a
nonempty manifold has nonempty `AdaptedFrameCover` and `torsionSubspace ≠ ⊥` everywhere. -/
theorem nonempty_adaptedFrameCover_of_hasLocalDistinguishedFields {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Nonempty M] {J : SmoothAlmostComplexStructure I M} (hJ : J.HasLocalDistinguishedFields) :
    Nonempty (AdaptedFrameCover J) ∧ ∀ p : M, J.torsionSubspace p ≠ ⊥ :=
  let ⟨p⟩ := ‹Nonempty M›; let ⟨_, _, hp, X, hX⟩ := hJ p
  ⟨⟨⟨⟨p, X p⟩, ⟨_, ‹_›, hp, X, hX, rfl⟩⟩⟩, fun q ↦ let ⟨_, _, hq, Y, hY⟩ := hJ q
    fun hbot ↦ (hY.2 q hq).2.1 (by have hm := (hY.2 q hq).1; rwa [hbot, Submodule.mem_bot] at hm)⟩
private def witnessEnd (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let p : Fin 4 → StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) := EuclideanSpace.proj
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i 1
  (-p 3 x • p 0 - (1 + p 3 x ^ 2) • p 1).smulRight (e 0) + (p 0 + p 3 x • p 1).smulRight (e 1) +
    (p 0 x • p 0 + (p 0 x * p 3 x) • p 1 - p 3).smulRight (e 2) +
    ((-p 0 x) • p 1 + p 2).smulRight (e 3)
private lemma contDiff_witnessEnd : ContDiff ℝ (⊤ : ℕ∞) witnessEnd := by
  have hc (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ EuclideanSpace.proj (𝕜 := ℝ) i x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((((hc 3).neg.smul contDiff_const).sub
    ((contDiff_const.add ((hc 3).pow 2)).smul contDiff_const)).smulRight contDiff_const).add
    ((contDiff_const.add ((hc 3).smul contDiff_const)).smulRight contDiff_const) |>.add
    ((((hc 0).smul contDiff_const).add
      (((hc 0).mul (hc 3)).smul contDiff_const)).sub contDiff_const |>.smulRight contDiff_const)
    |>.add ((((hc 0).neg.smul contDiff_const).add contDiff_const).smulRight contDiff_const)
private lemma witnessEnd_sq (x v : EuclideanSpace ℝ (Fin 4)) :
    witnessEnd x (witnessEnd x v) = -v := by ext i; fin_cases i <;> simp [witnessEnd] <;> ring
private def witnessACS :
    SmoothAlmostComplexStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
  (ContMDiffAlmostComplexStructure.ofModel witnessEnd contDiff_witnessEnd witnessEnd_sq).toSmooth

/-- Unconditional positive witness: an explicit polynomial smooth almost complex structure on
`EuclideanSpace ℝ (Fin 4)` admitting a global smooth distinguished field, hence satisfying
`HasLocalDistinguishedFields` with nonempty `AdaptedFrameCover`. -/
theorem exists_smoothAlmostComplexStructure_hasLocalDistinguishedFields :
    ∃ J : SmoothAlmostComplexStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      J.HasLocalDistinguishedFields ∧ Nonempty (AdaptedFrameCover J) := by
  let p : Fin 4 → StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) := EuclideanSpace.proj
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i 1
  let X : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)); EuclideanSpace ℝ (Fin 4),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) → Type _)⟯ :=
    ⟨fun _ ↦ e 0, (contMDiff_vectorSpace_iff_contDiff (V := fun _ ↦ e 0)).mpr contDiff_const⟩
  have hJend (y : EuclideanSpace ℝ (Fin 4)) :
      (witnessACS.toEndomorphism y : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) =
        witnessEnd y := by simp [witnessACS]; rfl
  have hAe0 : (fun y ↦ witnessEnd y (e 0)) = fun y ↦ -p 3 y • e 0 + e 1 + p 0 y • e 2 :=
    funext fun y ↦ by ext i; fin_cases i <;> simp [witnessEnd, p, e]
  have hAe2 : (fun y ↦ witnessEnd y (e 2)) = fun _ ↦ e 3 :=
    funext fun y ↦ by ext i; fin_cases i <;> simp [witnessEnd, e]
  have hf0 (x : EuclideanSpace ℝ (Fin 4)) :
      fderiv ℝ (fun y ↦ witnessEnd y (e 0)) x = (-p 3).smulRight (e 0) + (p 0).smulRight (e 2) := by
    rw [hAe0]; exact (((((p 3).hasFDerivAt (x := x)).neg.smul_const (e 0)).add_const (e 1)).add
      (((p 0).hasFDerivAt (x := x)).smul_const (e 2))).fderiv
  have hbr (x : EuclideanSpace ℝ (Fin 4)) :
      VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) X (applyField witnessACS X) x =
        e 2 := by
    have hJX : (applyField witnessACS X : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
        fun y ↦ witnessEnd y (e 0) := by
      rw [coe_applyField]; exact funext fun y ↦ congrArg (· (e 0)) (hJend y)
    refine (VectorField.mlieBracket_const_left_model_space (𝕜 := ℝ)
      (F := EuclideanSpace ℝ (Fin 4)) (e 0) (applyField witnessACS X) x).trans ?_
    change (fderiv ℝ (applyField witnessACS X) x (e 0) : EuclideanSpace ℝ (Fin 4)) = e 2
    rw [show fderiv ℝ (applyField witnessACS X) x = fderiv ℝ (fun y ↦ witnessEnd y (e 0)) x from
      congrArg (fun g ↦ fderiv ℝ g x) hJX, hf0 x]; ext i; fin_cases i <;> simp [p, e]
  have hN (x : EuclideanSpace ℝ (Fin 4)) : witnessACS.nijenhuis x (e 0) (e 2) = e 0 := by
    refine (witnessACS.nijenhuis_eq_fderiv witnessEnd x
      (Filter.Eventually.of_forall hJend) (e 0) (e 2)).trans ?_
    change (fderiv ℝ (fun y ↦ witnessEnd y (e 2)) x (witnessEnd x (e 0)) -
      fderiv ℝ (fun y ↦ witnessEnd y (e 0)) x (witnessEnd x (e 2)) +
      witnessEnd x (fderiv ℝ (fun y ↦ witnessEnd y (e 0)) x (e 2)) -
      witnessEnd x (fderiv ℝ (fun y ↦ witnessEnd y (e 2)) x (e 0)) : EuclideanSpace ℝ (Fin 4)) = e 0
    rw [hAe2, fderiv_const_apply, hf0 x]; ext i; fin_cases i <;> simp [witnessEnd, p, e]
  have hX : witnessACS.IsDistinguishedField X := fun x ↦ by
    have he0 : (X x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) = e 0 := rfl
    have he0_ne : (e 0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h0; simp [e] at h1
    rw [he0, hbr x]
    exact ⟨hN x ▸ witnessACS.nijenhuis_mem_torsionSubspace x (e 0) (e 2), he0_ne, hN x⟩
  exact ⟨witnessACS, hX.hasLocalDistinguishedFields,
    (nonempty_adaptedFrameCover_of_hasLocalDistinguishedFields hX.hasLocalDistinguishedFields).1⟩
end Witnesses
end TauCeti
end
