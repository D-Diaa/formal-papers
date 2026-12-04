module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.LineEquivariance

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Geometry of Lines and Line-Complement Manifolds on Complex Del Pezzo Surfaces

Building on the intrinsic geometric lines `AlgebraicGeometry.delPezzoLine` and their Weyl-group
equivariance from `PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.LineEquivariance`,
this module
establishes the smooth rational curve structure and exact intersection geometry of lines on complex
del Pezzo surfaces ($3 \le r \le 8$), defines the closed line divisor
`AlgebraicGeometry.delPezzoLineDivisor` ($L_r = \bigcup_{\ell \in \mathcal{E}(r)} L(\ell)$) and the
open line-complement complex surface `AlgebraicGeometry.delPezzoLineComplement`
($Y_r = X_r \setminus L_r$), constructs Weyl-group biholomorphisms on $Y_r$, proves that $Y_r$ is
nonempty, dense, and path-connected for all $0 \le r \le 8$, and shows that the smooth locus
$L(\ell)^{\circ} = L(\ell) \setminus \bigcup_{\ell' \neq \ell} L(\ell')$ of every line is
nonempty and connected ($3 \le r \le 8$).

## Main declarations

* `AlgebraicGeometry.exists_closedEmbedding_delPezzoLine`,
  `AlgebraicGeometry.nonempty_delPezzoLine`, `AlgebraicGeometry.delPezzoLine_ne_of_ne`,
  `AlgebraicGeometry.disjoint_delPezzoLine_of_form_eq_zero`,
  `AlgebraicGeometry.finite_inter_delPezzoLine`,
  `AlgebraicGeometry.existsUnique_mem_inter_delPezzoLine_of_form_eq_one`:
  smooth rational curve embeddings $\mathbb{P}^1(\mathbb{C}) \hookrightarrow X_r$, distinctness,
  and exact intersection theory of geometric lines.
* `AlgebraicGeometry.delPezzoLineDivisor`, `AlgebraicGeometry.isClosed_delPezzoLineDivisor`,
  `AlgebraicGeometry.image_delPezzoLineDivisor_weylWordBlowupEquiv`:
  the closed Weyl-invariant line divisor $L_r \subseteq X_r$.
* `AlgebraicGeometry.delPezzoLineComplement`,
  `AlgebraicGeometry.blowdown_not_mem_range_of_mem_delPezzoLineComplement`,
  `AlgebraicGeometry.weylWordLineComplementEquiv`,
  `AlgebraicGeometry.nonempty_delPezzoLineComplement`,
  `AlgebraicGeometry.dense_delPezzoLineComplement`,
  `AlgebraicGeometry.isPathConnected_delPezzoLineComplement`:
  the open line-complement complex manifold $Y_r = X_r \setminus L_r$ and its connectedness.
* `AlgebraicGeometry.delPezzoLineSmoothLocus`,
  `AlgebraicGeometry.nonempty_delPezzoLineSmoothLocus`,
  `AlgebraicGeometry.isConnected_delPezzoLineSmoothLocus`:
  nonemptiness and connectedness of the smooth locus $L(\ell)^\circ$ of each line.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold OnePoint LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ²" => Fin 2 → ℂ
local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)
local notation "𝓘₂" => 𝓘(ℂ, Fin 2 → ℂ)

/-! ### 1. Smooth Rational Curve Structure and Line Intersections -/

section LineGeometry

private lemma exists_weylWord_map_eq_exceptional_zero {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) :
    ∃ w : DelPezzoWeylWord r, w.eval.1 ℓ = delPezzoExceptional r ⟨0, by omega⟩ := by
  obtain ⟨gW, hgW_mem, hgW_eq⟩ :=
    exists_mem_delPezzoWeylGroup_map_exceptional_of_isDelPezzoMinusOne hr3 hr8 hℓ
  obtain ⟨w₀, hw₀⟩ := DelPezzoWeylWord.exists_eval_eq_of_mem hgW_mem
  refine ⟨w₀.inv, ?_⟩
  rw [DelPezzoWeylWord.eval_inv]
  have hw0 : w₀.eval.1 (delPezzoExceptional r ⟨0, by omega⟩) = ℓ := by
    rw [hw₀]; exact hgW_eq
  rw [← hw0]
  exact w₀.eval.1.symm_apply_apply _

private lemma continuous_mvEval_fin2' (H : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun z : ℂ² ↦ MvPolynomial.eval z H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply k)

private lemma continuous_mvEval_fin3' (F : MvPolynomial (Fin 3) ℂ) :
    Continuous (fun v : ℂ³ ↦ MvPolynomial.eval v F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply k)

private lemma isClosed_projPolyVanishes' {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) : IsClosed {q : ℙ² | projPolyVanishes F q} := by
  let V0 := {v : ℂ³ // v ≠ 0}
  have : Nonempty V0 := ⟨⟨![1, 0, 0], by simp⟩⟩
  have hq : IsOpenQuotientMap (Projectivization.mk' ℂ (V := ℂ³)) :=
    Projectivization.isOpenQuotientMap_mk'
  rw [← hq.isQuotientMap.isClosed_preimage]
  have hpre : Projectivization.mk' ℂ ⁻¹' {q : ℙ² | projPolyVanishes F q} =
      {v : V0 | MvPolynomial.eval v.1 F = 0} := by
    ext v; exact projPolyVanishes_mk_iff_of_isHomogeneous hF v.1 v.2
  rw [hpre]
  exact isClosed_eq ((continuous_mvEval_fin3' F).comp continuous_subtype_val) continuous_const

/-- Every geometric $(-1)$-curve $L(\ell)$ ($\ell \in \mathcal{E}(r)$, $3 \le r \le 8$) is a
holomorphically closed-embedded smooth rational curve $\mathbb{P}^1(\mathbb{C}) \hookrightarrow X_r$
with exact range `delPezzoLine hr8 hgp ℓ`. -/
theorem exists_closedEmbedding_delPezzoLine {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) :
    ∃ f : OnePoint ℂ → ComplexPlaneBlowup pts,
      ContMDiff 𝓘(ℂ) 𝓘₂ ω f ∧ Topology.IsClosedEmbedding f ∧
        Set.range f = delPezzoLine hr8 hgp ℓ := by
  obtain ⟨w, hw⟩ := exists_weylWord_map_eq_exceptional_zero hr3 hr8 hℓ
  let e := weylWordBlowupEquiv hr8 hgp w
  let pts' := weylWordPts hr8 hgp w
  have himg : e '' delPezzoLine hr8 hgp ℓ = exceptionalCurve pts' ⟨0, by omega⟩ := by
    rw [image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ, hw, delPezzoLine_exceptional]
  obtain ⟨g, hg⟩ := exists_centeredFrameAt (pts' ⟨0, by omega⟩)
  refine ⟨e.symm ∘ exceptionalCurveMap pts' ⟨0, by omega⟩ g hg,
    e.symm.contMDiff.comp (contMDiff_exceptionalCurveMap pts' ⟨0, by omega⟩ g hg),
    e.symm.toHomeomorph.isClosedEmbedding.comp
      (isClosedEmbedding_exceptionalCurveMap pts' ⟨0, by omega⟩ g hg), ?_⟩
  rw [Set.range_comp, range_exceptionalCurveMap, ← himg, Set.image_image]
  simp only [Diffeomorph.symm_apply_apply, Set.image_id']

/-- Every geometric $(-1)$-curve $L(\ell)$ ($\ell \in \mathcal{E}(r)$, $3 \le r \le 8$) is
nonempty. -/
theorem nonempty_delPezzoLine {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) :
    (delPezzoLine hr8 hgp ℓ).Nonempty := by
  obtain ⟨f, _, _, hrange⟩ := exists_closedEmbedding_delPezzoLine hr3 hr8 hgp hℓ
  exact ⟨f ∞, hrange ▸ ⟨∞, rfl⟩⟩

private lemma delPezzoForm_exceptional_left {r : ℕ} (i : Fin r) (v : ℤ × (Fin r → ℤ)) :
    delPezzoForm r (delPezzoExceptional r i) v = -v.2 i := by
  rw [delPezzoForm_apply, delPezzoExceptional_fst, zero_mul, zero_sub,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [delPezzoExceptional_snd, hj])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp [delPezzoExceptional_snd]

private lemma exists_weylWord_pair_reduce {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {ℓ₁ ℓ₂ : ℤ × (Fin r → ℤ)} (hℓ₁ : IsDelPezzoMinusOne r ℓ₁) (hℓ₂ : IsDelPezzoMinusOne r ℓ₂) :
    ∃ w : DelPezzoWeylWord r,
      w.eval.1 ℓ₁ = delPezzoExceptional r ⟨0, by omega⟩ ∧ IsDelPezzoMinusOne r (w.eval.1 ℓ₂) := by
  obtain ⟨w, hw⟩ := exists_weylWord_map_eq_exceptional_zero hr3 hr8 hℓ₁
  exact ⟨w, hw, (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff w.eval.2 ℓ₂).mpr hℓ₂⟩

private lemma one_le_fst_of_isDelPezzoMinusOne_not_exceptional {r : ℕ} (hr8 : r ≤ 8)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ)
    (hE : ¬ ∃ j : Fin r, ℓ = delPezzoExceptional r j) : 1 ≤ ℓ.1 := by
  have h0 := (degree_bounds_of_isDelPezzoMinusOne hr8 hℓ).1
  rcases eq_or_lt_of_le h0 with hz | hp
  · exact (hE (exists_eq_delPezzoExceptional_of_fst_eq_zero hℓ hz.symm)).elim
  · exact Int.add_one_le_iff.mpr hp

/-- Orthogonal $(-1)$-classes ($B_r(\ell_1, \ell_2) = 0$) define disjoint geometric lines
$L(\ell_1) \cap L(\ell_2) = \varnothing$. -/
theorem disjoint_delPezzoLine_of_form_eq_zero {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ₁ ℓ₂ : ℤ × (Fin r → ℤ)} (hℓ₁ : IsDelPezzoMinusOne r ℓ₁) (hℓ₂ : IsDelPezzoMinusOne r ℓ₂)
    (hform : delPezzoForm r ℓ₁ ℓ₂ = 0) :
    Disjoint (delPezzoLine hr8 hgp ℓ₁) (delPezzoLine hr8 hgp ℓ₂) := by
  obtain ⟨w, hw, hℓ₂'⟩ := exists_weylWord_pair_reduce hr3 hr8 hℓ₁ hℓ₂
  let e := weylWordBlowupEquiv hr8 hgp w
  have he_inj : Function.Injective (e : ComplexPlaneBlowup pts → _) := e.injective
  let pts' := weylWordPts hr8 hgp w
  have hgp' := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
  set ℓ₂' := w.eval.1 ℓ₂
  have hform' : delPezzoForm r (delPezzoExceptional r ⟨0, by omega⟩) ℓ₂' = 0 := by
    rw [← hw, delPezzoForm_of_mem_delPezzoWeylGroup w.eval.2, hform]
  have h20 : ℓ₂'.2 ⟨0, by omega⟩ = 0 := by
    rw [delPezzoForm_exceptional_left] at hform'; omega
  rw [← Set.disjoint_image_iff he_inj,
    image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ₁,
    image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ₂, hw, delPezzoLine_exceptional]
  by_cases hE : ∃ j : Fin r, ℓ₂' = delPezzoExceptional r j
  · obtain ⟨j, hj⟩ := hE
    change Disjoint _ (delPezzoLine hr8 hgp' ℓ₂')
    rw [hj, delPezzoLine_exceptional]
    have hne : (⟨0, by omega⟩ : Fin r) ≠ j := fun h ↦ by
      rw [hj, ← h] at h20; simp at h20
    exact disjoint_exceptionalCurve hne
  · have hd1 : 1 ≤ ℓ₂'.1 := one_le_fst_of_isDelPezzoMinusOne_not_exceptional hr8 hℓ₂' hE
    let F := delPezzoLinePoly hr8 hgp' hℓ₂' hd1
    have hF := delPezzoLinePoly_mem hr8 hgp' hℓ₂' hd1
    have hF0 := delPezzoLinePoly_ne_zero hr8 hgp' hℓ₂' hd1
    have hnot_van : ¬ projPolyVanishes F (pts' ⟨0, by omega⟩) := by
      have hnm := not_hasProjMultiplicityAtLeast_succ_of_isDelPezzoMinusOne hr8 hgp' hℓ₂' hd1
        hF hF0 ⟨0, by omega⟩
      have hm0 : (-ℓ₂'.2 ⟨0, by omega⟩).toNat = 0 := by rw [h20]; simp
      rw [hm0, zero_add, hasProjMultiplicityAtLeast_one_iff] at hnm
      exact hnm
    rw [delPezzoLine_eq_closure_of_mem hr8 hgp' hℓ₂' hd1 hF hF0, Set.disjoint_left]
    intro x hxE hxL
    have hcl_van : IsClosed {y : ComplexPlaneBlowup pts' | projPolyVanishes F y.blowdown} :=
      (isClosed_projPolyVanishes' (mem_polyMultiplicitySpace_iff.mp hF).1).preimage
        contMDiff_blowdown.continuous
    have hx_van : projPolyVanishes F x.blowdown :=
      closure_minimal (by rintro _ ⟨_, h⟩; exact h) hcl_van hxL
    rw [mem_exceptionalCurve_iff] at hxE
    exact hnot_van (hxE ▸ hx_van)

private lemma eval_zero_of_mem_delPezzoLine_exceptionalCurveMap_coe {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) {i : Fin r}
    (g : ℂ³ ≃ₗ[ℂ] ℂ³) (hg : IsCenteredFrameAt (pts i) g)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1)
    {F : MvPolynomial (Fin 3) ℂ}
    (hF : F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun k ↦ (-ℓ.2 k).toNat)) (hF0 : F ≠ 0)
    {m : ℕ} {H : MvPolynomial (Fin 2) ℂ}
    (hH : projBlowupChartPoly g.toLinearMap F = MvPolynomial.X 0 ^ m * H)
    {z : ℂ} (hz : exceptionalCurveMap pts i g hg (z : OnePoint ℂ) ∈ delPezzoLine hr8 hgp ℓ) :
    MvPolynomial.eval ![0, z] H = 0 := by
  have hF_hom : F.IsHomogeneous ℓ.1.toNat := (mem_polyMultiplicitySpace_iff.mp hF).1
  rw [delPezzoLine_eq_closure_of_mem hr8 hgp hℓ hd1 hF hF0, exceptionalCurveMap_coe] at hz
  let φ := framedBlowupChartMap pts i g hg false
  have hφ_emb := isOpenEmbedding_framedBlowupChartMap pts i g hg false
  let w₀ : framedChartDomain pts i g false :=
    ⟨![0, z], mem_framedChartDomain_of_coord_eq_zero pts i g hg false rfl⟩
  have hw₀_cl : w₀ ∈ closure (φ ⁻¹' {y : ComplexPlaneBlowup pts |
      y.blowdown ∉ Set.range pts ∧ projPolyVanishes F y.blowdown}) := by
    rw [mem_closure_iff_nhds] at hz ⊢
    intro U hU
    have hφU : φ '' U ∈ 𝓝 (φ w₀) := hφ_emb.isOpenMap.image_mem_nhds hU
    obtain ⟨y, hyU, hyS⟩ := hz (φ '' U) hφU
    obtain ⟨w, hwU, rfl⟩ := hyU
    exact ⟨w, hwU, hyS⟩
  have hsub : φ ⁻¹' {y : ComplexPlaneBlowup pts |
      y.blowdown ∉ Set.range pts ∧ projPolyVanishes F y.blowdown} ⊆
      {w : framedChartDomain pts i g false | MvPolynomial.eval w.1 H = 0} := by
    rintro w ⟨hnot, hvan⟩
    have hw0_ne : w.1 0 ≠ 0 := fun hw0 ↦ by
      apply hnot; refine ⟨i, ?_⟩
      have hbd := blowdown_framedBlowupChartMap pts i g hg false w
      simp only [Bool.false_eq_true, ↓reduceIte, hw0, zero_mul] at hbd
      exact ((isCenteredFrameAt_def _ _).mp hg).symm.trans hbd.symm
    have hev : MvPolynomial.eval (g.toLinearMap ![1, w.1 0, w.1 0 * w.1 1]) F = 0 := by
      have hbd := blowdown_framedBlowupChartMap pts i g hg false w
      simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      rw [hbd, projPolyVanishes_mk_iff_of_isHomogeneous hF_hom] at hvan
      exact hvan
    have hmul : (w.1 0) ^ m * MvPolynomial.eval w.1 H = 0 := by
      have h1 := congrArg (MvPolynomial.eval w.1) hH
      rw [eval_projBlowupChartPoly, map_mul, map_pow, MvPolynomial.eval_X] at h1
      exact h1.symm.trans hev
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m hw0_ne)
  have hcl : IsClosed {w : framedChartDomain pts i g false | MvPolynomial.eval w.1 H = 0} :=
    isClosed_eq ((continuous_mvEval_fin2' H).comp continuous_subtype_val) continuous_const
  simpa [w₀] using closure_minimal hsub hcl hw₀_cl

/-- Any two distinct geometric $(-1)$-curves $L(\ell_1)$ and $L(\ell_2)$ ($3 \le r \le 8$) intersect
in finitely many points. -/
theorem finite_inter_delPezzoLine {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ₁ ℓ₂ : ℤ × (Fin r → ℤ)} (hℓ₁ : IsDelPezzoMinusOne r ℓ₁) (hℓ₂ : IsDelPezzoMinusOne r ℓ₂)
    (hne : ℓ₁ ≠ ℓ₂) :
    (delPezzoLine hr8 hgp ℓ₁ ∩ delPezzoLine hr8 hgp ℓ₂).Finite := by
  obtain ⟨w, hw, hℓ₂'⟩ := exists_weylWord_pair_reduce hr3 hr8 hℓ₁ hℓ₂
  let e := weylWordBlowupEquiv hr8 hgp w
  let pts' := weylWordPts hr8 hgp w
  have hgp' := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
  set ℓ₂' := w.eval.1 ℓ₂
  have hne' : delPezzoExceptional r ⟨0, by omega⟩ ≠ ℓ₂' := fun h ↦
    hne (w.eval.1.injective (hw.trans h))
  have he_inj : Function.Injective (e : ComplexPlaneBlowup pts → _) := e.injective
  suffices hfin : (delPezzoLine hr8 hgp' (delPezzoExceptional r ⟨0, by omega⟩) ∩
      delPezzoLine hr8 hgp' ℓ₂').Finite by
    have himg : e '' (delPezzoLine hr8 hgp ℓ₁ ∩ delPezzoLine hr8 hgp ℓ₂) =
        delPezzoLine hr8 hgp' (delPezzoExceptional r ⟨0, by omega⟩) ∩
          delPezzoLine hr8 hgp' ℓ₂' := by
      rw [Set.image_inter he_inj, image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ₁,
        image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ₂, hw]
    exact Set.Finite.of_finite_image (himg.symm ▸ hfin) he_inj.injOn
  rw [delPezzoLine_exceptional]
  by_cases hE : ∃ j : Fin r, ℓ₂' = delPezzoExceptional r j
  · obtain ⟨j, hj⟩ := hE
    rw [hj, delPezzoLine_exceptional]
    have hne0j : (⟨0, by omega⟩ : Fin r) ≠ j := fun h ↦ hne' (by rw [hj, h])
    rw [(disjoint_exceptionalCurve hne0j).inter_eq]; exact Set.finite_empty
  · have hd1 : 1 ≤ ℓ₂'.1 := one_le_fst_of_isDelPezzoMinusOne_not_exceptional hr8 hℓ₂' hE
    let F := delPezzoLinePoly hr8 hgp' hℓ₂' hd1
    have hF := delPezzoLinePoly_mem hr8 hgp' hℓ₂' hd1
    have hF0 := delPezzoLinePoly_ne_zero hr8 hgp' hℓ₂' hd1
    have hF_hom : F.IsHomogeneous ℓ₂'.1.toNat := (mem_polyMultiplicitySpace_iff.mp hF).1
    let m₀ : ℕ := (-ℓ₂'.2 ⟨0, by omega⟩).toNat
    obtain ⟨g, hg⟩ := exists_centeredFrameAt (pts' ⟨0, by omega⟩)
    have hmult0 : HasProjMultiplicityAtLeast F (pts' ⟨0, by omega⟩) m₀ :=
      (mem_polyMultiplicitySpace_iff.mp hF).2 ⟨0, by omega⟩
    have he0 : g ![1, 0, 0] ≠ 0 := g.map_ne_zero_iff.mpr (by simp)
    obtain ⟨H, hH⟩ :=
      (hasProjMultiplicityAtLeast_iff_affine_or_blowup hF_hom g he0 hg m₀).2.mp hmult0
    let P : Polynomial ℂ := MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) H
    have hP_ne : P ≠ 0 := fun h0 ↦
      not_hasProjMultiplicityAtLeast_succ_of_isDelPezzoMinusOne hr8 hgp' hℓ₂' hd1 hF hF0
        ⟨0, by omega⟩
        ((aeval_zero_X_eq_zero_iff_hasProjMultiplicityAtLeast_succ hF_hom g he0 hg hH).mp h0)
    have hP_eval : ∀ z : ℂ, P.eval z = MvPolynomial.eval ![0, z] H := fun z ↦ by
      have hcomp := MvPolynomial.comp_aeval_apply
        (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) (Polynomial.aeval z) H
      have heq : (fun k : Fin 2 ↦ Polynomial.aeval z
          ((![0, Polynomial.X] : Fin 2 → Polynomial ℂ) k)) = ![0, z] := by
        ext k; fin_cases k <;> simp
      rw [heq, MvPolynomial.aeval_eq_eval] at hcomp
      simpa [P, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hcomp
    let f := exceptionalCurveMap pts' ⟨0, by omega⟩ g hg
    have hsub : exceptionalCurve pts' ⟨0, by omega⟩ ∩ delPezzoLine hr8 hgp' ℓ₂' ⊆
        f '' ({(∞ : OnePoint ℂ)} ∪
          (fun z : ℂ ↦ (z : OnePoint ℂ)) '' (P.roots.toFinset : Set ℂ)) := by
      rintro x ⟨hxE, hxL⟩
      rw [← range_exceptionalCurveMap pts' ⟨0, by omega⟩ g hg] at hxE
      obtain ⟨t, rfl⟩ := hxE
      refine ⟨t, ?_, rfl⟩
      induction t using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe z =>
        refine Or.inr ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ?_), rfl⟩
        rw [Polynomial.IsRoot.def, hP_eval z]
        exact eval_zero_of_mem_delPezzoLine_exceptionalCurveMap_coe hr8 hgp' g hg hℓ₂' hd1 hF hF0
          hH hxL
    exact (((Set.finite_singleton (∞ : OnePoint ℂ)).union
      ((P.roots.toFinset.finite_toSet).image _)).image f).subset hsub

/-- Distinct $(-1)$-classes $\ell_1 \ne \ell_2 \in \mathcal{E}(r)$ ($3 \le r \le 8$) give distinct
geometric lines $L(\ell_1) \ne L(\ell_2)$. -/
theorem delPezzoLine_ne_of_ne {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ₁ ℓ₂ : ℤ × (Fin r → ℤ)} (hℓ₁ : IsDelPezzoMinusOne r ℓ₁) (hℓ₂ : IsDelPezzoMinusOne r ℓ₂)
    (hne : ℓ₁ ≠ ℓ₂) :
    delPezzoLine hr8 hgp ℓ₁ ≠ delPezzoLine hr8 hgp ℓ₂ := by
  intro heq
  have hfin : (delPezzoLine hr8 hgp ℓ₁).Finite := by
    simpa [heq] using finite_inter_delPezzoLine hr3 hr8 hgp hℓ₁ hℓ₂ hne
  obtain ⟨f, _, hf_emb, hrange⟩ := exists_closedEmbedding_delPezzoLine hr3 hr8 hgp hℓ₁
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_emb.injective
  exact hinf (hrange ▸ hfin)

private noncomputable def swap12Equiv : ℂ³ ≃ₗ[ℂ] ℂ³ :=
  LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap (1 : Fin 3) 2)

private lemma swap12Equiv_apply (v : ℂ³) : swap12Equiv v = ![v 0, v 2, v 1] := by
  ext i; fin_cases i
  · change v (Equiv.swap (1 : Fin 3) 2 0) = v 0; simp [Equiv.swap_apply_of_ne_of_ne]
  · change v (Equiv.swap (1 : Fin 3) 2 1) = v 2; simp
  · change v (Equiv.swap (1 : Fin 3) 2 2) = v 1; simp

private lemma projAffineChartPoly_swap12 (g : ℂ³ ≃ₗ[ℂ] ℂ³) (F : MvPolynomial (Fin 3) ℂ) :
    projAffineChartPoly (swap12Equiv.trans g).toLinearMap F =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (projAffineChartPoly g.toLinearMap F) := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_projAffineChartPoly, MvPolynomial.eval_rename, eval_projAffineChartPoly]
  have h1 : (swap12Equiv.trans g).toLinearMap ![1, z 0, z 1] = g ![1, z 1, z 0] := by
    change g (swap12Equiv ![1, z 0, z 1]) = _; rw [swap12Equiv_apply]; rfl
  have h2 : (z ∘ Equiv.swap (0 : Fin 2) 1 : ℂ²) = ![z 1, z 0] := by
    ext i; fin_cases i <;> simp
  rw [h1, h2]; rfl

private lemma coeff_swap12_projAffineChartPoly (g : ℂ³ ≃ₗ[ℂ] ℂ³) (F : MvPolynomial (Fin 3) ℂ)
    (a b : ℕ) :
    (projAffineChartPoly (swap12Equiv.trans g).toLinearMap F).coeff
        (Finsupp.equivFunOnFinite.symm ![a, b]) =
      (projAffineChartPoly g.toLinearMap F).coeff (Finsupp.equivFunOnFinite.symm ![b, a]) := by
  have hmap : Finsupp.equivFunOnFinite.symm ![a, b] =
      Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (Finsupp.equivFunOnFinite.symm ![b, a]) := by
    ext i; rw [Finsupp.mapDomain_equiv_apply]
    fin_cases i <;> simp
  rw [projAffineChartPoly_swap12, hmap,
    MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]

private lemma not_mem_delPezzoLine_exceptionalCurveMap_infty {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) {i : Fin r}
    (g : ℂ³ ≃ₗ[ℂ] ℂ³) (hg : IsCenteredFrameAt (pts i) g)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1)
    {F : MvPolynomial (Fin 3) ℂ}
    (hF : F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun k ↦ (-ℓ.2 k).toNat)) (hF0 : F ≠ 0)
    (hm1 : (-ℓ.2 i).toNat = 1)
    (hb : (projAffineChartPoly g.toLinearMap F).coeff (Finsupp.equivFunOnFinite.symm ![0, 1]) ≠ 0) :
    exceptionalCurveMap pts i g hg ∞ ∉ delPezzoLine hr8 hgp ℓ := by
  intro hmem
  have hF_hom : F.IsHomogeneous ℓ.1.toNat := (mem_polyMultiplicitySpace_iff.mp hF).1
  let g' : ℂ³ ≃ₗ[ℂ] ℂ³ := swap12Equiv.trans g
  have he0' : g' ![1, 0, 0] ≠ 0 := g'.map_ne_zero_iff.mpr (by simp)
  have hg' : IsCenteredFrameAt (pts i) g' := by
    rw [isCenteredFrameAt_def]
    have h1 : g' ![1, 0, 0] = g ![1, 0, 0] := by
      change g (swap12Equiv ![1, 0, 0]) = g ![1, 0, 0]; rw [swap12Equiv_apply]; simp
    simpa [h1] using (isCenteredFrameAt_def _ _).mp hg
  have hmult1 : HasProjMultiplicityAtLeast F (pts i) 1 :=
    hm1 ▸ (mem_polyMultiplicitySpace_iff.mp hF).2 i
  obtain ⟨H', hH'⟩ := (hasProjMultiplicityAtLeast_iff_affine_or_blowup hF_hom g' he0' hg' 1).2.mp
    hmult1
  have hH'00 : MvPolynomial.eval ![0, 0] H' ≠ 0 := by
    have haev := aeval_zero_X_of_projBlowupChartPoly_eq_mul g'.toLinearMap F hH'
    have hcomp := MvPolynomial.comp_aeval_apply
      (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) (Polynomial.aeval (0 : ℂ)) H'
    have heq : (fun k : Fin 2 ↦ Polynomial.aeval (0 : ℂ)
        ((![0, Polynomial.X] : Fin 2 → Polynomial ℂ) k)) = ![0, 0] := by
      ext k; fin_cases k <;> simp
    rw [heq, MvPolynomial.aeval_eq_eval] at hcomp
    have hval : MvPolynomial.eval ![0, 0] H' =
        (projAffineChartPoly g'.toLinearMap F).coeff (Finsupp.equivFunOnFinite.symm ![1, 0]) := by
      rw [← hcomp, haev, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Polynomial.aeval_def]
    rw [hval, coeff_swap12_projAffineChartPoly]
    exact hb
  rw [delPezzoLine_eq_closure_of_mem hr8 hgp hℓ hd1 hF hF0, exceptionalCurveMap_infty] at hmem
  let φ := framedBlowupChartMap pts i g hg true
  have hφ_emb := isOpenEmbedding_framedBlowupChartMap pts i g hg true
  let w₀ : framedChartDomain pts i g true :=
    ⟨![0, 0], mem_framedChartDomain_of_coord_eq_zero pts i g hg true rfl⟩
  have hw₀_cl : w₀ ∈ closure (φ ⁻¹' {y : ComplexPlaneBlowup pts |
      y.blowdown ∉ Set.range pts ∧ projPolyVanishes F y.blowdown}) := by
    rw [mem_closure_iff_nhds] at hmem ⊢
    intro U hU
    obtain ⟨y, ⟨w, hwU, rfl⟩, hyS⟩ := hmem (φ '' U) (hφ_emb.isOpenMap.image_mem_nhds hU)
    exact ⟨w, hwU, hyS⟩
  have hsub : φ ⁻¹' {y : ComplexPlaneBlowup pts |
      y.blowdown ∉ Set.range pts ∧ projPolyVanishes F y.blowdown} ⊆
      {w : framedChartDomain pts i g true | MvPolynomial.eval ![w.1 1, w.1 0] H' = 0} := by
    rintro w ⟨hnot, hvan⟩
    have hw1_ne : w.1 1 ≠ 0 := fun hw1 ↦ by
      apply hnot; refine ⟨i, ?_⟩
      have hbd := blowdown_framedBlowupChartMap pts i g hg true w
      simp only [↓reduceIte, hw1, mul_zero] at hbd
      exact ((isCenteredFrameAt_def _ _).mp hg).symm.trans hbd.symm
    have hev : MvPolynomial.eval (g'.toLinearMap ![1, w.1 1, w.1 1 * w.1 0]) F = 0 := by
      have hbd := blowdown_framedBlowupChartMap pts i g hg true w
      simp only [↓reduceIte] at hbd
      rw [hbd, projPolyVanishes_mk_iff_of_isHomogeneous hF_hom] at hvan
      have hvec : g'.toLinearMap ![1, w.1 1, w.1 1 * w.1 0] = g ![1, w.1 0 * w.1 1, w.1 1] := by
        change g (swap12Equiv ![1, w.1 1, w.1 1 * w.1 0]) = _
        rw [swap12Equiv_apply]; congr 1; ext k; fin_cases k <;> simp [mul_comm]
      rwa [hvec]
    have hmul : w.1 1 * MvPolynomial.eval ![w.1 1, w.1 0] H' = 0 := by
      have h1 := congrArg (MvPolynomial.eval ![w.1 1, w.1 0]) hH'
      rw [eval_projBlowupChartPoly, map_mul, pow_one, MvPolynomial.eval_X] at h1
      simpa using h1.symm.trans hev
    exact (mul_eq_zero.mp hmul).resolve_left hw1_ne
  have hcl : IsClosed
      {w : framedChartDomain pts i g true | MvPolynomial.eval ![w.1 1, w.1 0] H' = 0} :=
    isClosed_eq ((continuous_mvEval_fin2' H').comp (continuous_pi fun k ↦ by
      fin_cases k
      · exact (continuous_apply 1).comp continuous_subtype_val
      · exact (continuous_apply 0).comp continuous_subtype_val)) continuous_const
  exact hH'00 (by simpa [w₀] using closure_minimal hsub hcl hw₀_cl)

/-- If $B_r(\ell_1, \ell_2) = 1$ ($\ell_1, \ell_2 \in \mathcal{E}(r)$, $3 \le r \le 8$), then
$L(\ell_1)$ and $L(\ell_2)$ intersect in a unique point. -/
theorem existsUnique_mem_inter_delPezzoLine_of_form_eq_one {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ₁ ℓ₂ : ℤ × (Fin r → ℤ)} (hℓ₁ : IsDelPezzoMinusOne r ℓ₁) (hℓ₂ : IsDelPezzoMinusOne r ℓ₂)
    (hform : delPezzoForm r ℓ₁ ℓ₂ = 1) :
    ∃! x : ComplexPlaneBlowup pts, x ∈ delPezzoLine hr8 hgp ℓ₁ ∧ x ∈ delPezzoLine hr8 hgp ℓ₂ := by
  obtain ⟨w, hw, hℓ₂'⟩ := exists_weylWord_pair_reduce hr3 hr8 hℓ₁ hℓ₂
  let e := weylWordBlowupEquiv hr8 hgp w
  let pts' := weylWordPts hr8 hgp w
  have hgp' := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
  set ℓ₂' := w.eval.1 ℓ₂
  have hform' : delPezzoForm r (delPezzoExceptional r ⟨0, by omega⟩) ℓ₂' = 1 := by
    rw [← hw, delPezzoForm_of_mem_delPezzoWeylGroup w.eval.2, hform]
  have h20 : ℓ₂'.2 ⟨0, by omega⟩ = -1 := by
    rw [delPezzoForm_exceptional_left] at hform'; omega
  have hnotE : ¬ ∃ j : Fin r, ℓ₂' = delPezzoExceptional r j := by
    rintro ⟨j, hj⟩; rw [hj] at h20
    by_cases hj0 : j = ⟨0, by omega⟩ <;> simp [hj0] at h20
  have hd1 : 1 ≤ ℓ₂'.1 := one_le_fst_of_isDelPezzoMinusOne_not_exceptional hr8 hℓ₂' hnotE
  let F := delPezzoLinePoly hr8 hgp' hℓ₂' hd1
  have hF := delPezzoLinePoly_mem hr8 hgp' hℓ₂' hd1
  have hF0 := delPezzoLinePoly_ne_zero hr8 hgp' hℓ₂' hd1
  have hF_hom : F.IsHomogeneous ℓ₂'.1.toNat := (mem_polyMultiplicitySpace_iff.mp hF).1
  have hm1 : (-ℓ₂'.2 ⟨0, by omega⟩).toNat = 1 := by rw [h20]; simp
  obtain ⟨g₀, hg₀⟩ := exists_centeredFrameAt (pts' ⟨0, by omega⟩)
  have hmult1 : HasProjMultiplicityAtLeast F (pts' ⟨0, by omega⟩) 1 :=
    hm1 ▸ (mem_polyMultiplicitySpace_iff.mp hF).2 ⟨0, by omega⟩
  have hnot2 : ¬ HasProjMultiplicityAtLeast F (pts' ⟨0, by omega⟩) 2 := by
    have hnm := not_hasProjMultiplicityAtLeast_succ_of_isDelPezzoMinusOne hr8 hgp' hℓ₂' hd1 hF hF0
      ⟨0, by omega⟩
    rwa [hm1] at hnm
  have hex_frame : ∃ (g : ℂ³ ≃ₗ[ℂ] ℂ³) (_ : IsCenteredFrameAt (pts' ⟨0, by omega⟩) g),
      (projAffineChartPoly g.toLinearMap F).coeff (Finsupp.equivFunOnFinite.symm ![0, 1]) ≠ 0 := by
    by_cases h01 : (projAffineChartPoly g₀.toLinearMap F).coeff
        (Finsupp.equivFunOnFinite.symm ![0, 1]) ≠ 0
    · exact ⟨g₀, hg₀, h01⟩
    · push Not at h01
      have h10 : (projAffineChartPoly g₀.toLinearMap F).coeff
          (Finsupp.equivFunOnFinite.symm ![1, 0]) ≠ 0 := by
        intro h10_0
        have he0 : g₀ ![1, 0, 0] ≠ 0 := g₀.map_ne_zero_iff.mpr (by simp)
        obtain ⟨H₀, hH₀⟩ :=
          (hasProjMultiplicityAtLeast_iff_affine_or_blowup hF_hom g₀ he0 hg₀ 1).2.mp hmult1
        apply hnot2
        rw [← aeval_zero_X_eq_zero_iff_hasProjMultiplicityAtLeast_succ hF_hom g₀ he0 hg₀ hH₀,
          aeval_zero_X_of_projBlowupChartPoly_eq_mul g₀.toLinearMap F hH₀,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp [h01, h10_0]
      refine ⟨swap12Equiv.trans g₀, ?_, ?_⟩
      · rw [isCenteredFrameAt_def]
        have h1 : (swap12Equiv.trans g₀) ![1, 0, 0] = g₀ ![1, 0, 0] := by
          change g₀ (swap12Equiv ![1, 0, 0]) = g₀ ![1, 0, 0]; rw [swap12Equiv_apply]; simp
        simpa [h1] using (isCenteredFrameAt_def _ _).mp hg₀
      · rwa [coeff_swap12_projAffineChartPoly]
  obtain ⟨g, hg, hb⟩ := hex_frame
  have he0 : g ![1, 0, 0] ≠ 0 := g.map_ne_zero_iff.mpr (by simp)
  obtain ⟨H, hH⟩ := (hasProjMultiplicityAtLeast_iff_affine_or_blowup hF_hom g he0 hg 1).2.mp hmult1
  let a : ℂ := (projAffineChartPoly g.toLinearMap F).coeff (Finsupp.equivFunOnFinite.symm ![1, 0])
  let b : ℂ := (projAffineChartPoly g.toLinearMap F).coeff (Finsupp.equivFunOnFinite.symm ![0, 1])
  have hP_eq : MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) H =
      Polynomial.C a + Polynomial.C b * Polynomial.X := by
    rw [aeval_zero_X_of_projBlowupChartPoly_eq_mul g.toLinearMap F hH, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [a, b]
  have hP_ne : MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) H ≠ 0 := by
    intro h0
    have hcoeff1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) (hP_eq.symm.trans h0)
    exact hb (by simpa [b] using hcoeff1)
  have hH_eval0 : ∀ z : ℂ, MvPolynomial.eval ![0, z] H = a + b * z := fun z ↦ by
    have hcomp := MvPolynomial.comp_aeval_apply
      (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) (Polynomial.aeval z) H
    have heq : (fun k : Fin 2 ↦ Polynomial.aeval z
        ((![0, Polynomial.X] : Fin 2 → Polynomial ℂ) k)) = ![0, z] := by
      ext k; fin_cases k <;> simp
    rw [heq, MvPolynomial.aeval_eq_eval] at hcomp
    rw [← hcomp, hP_eq]; simp [Polynomial.aeval_def]
  let u : ℂ := -a / b
  have hHu : MvPolynomial.eval ![0, u] H = 0 := by
    rw [hH_eval0]; dsimp [u]; rw [mul_div_cancel₀ _ hb]; ring
  let y₀ : ComplexPlaneBlowup pts' := exceptionalCurveMap pts' ⟨0, by omega⟩ g hg (u : OnePoint ℂ)
  have hy₀_mem : y₀ ∈ exceptionalCurve pts' ⟨0, by omega⟩ ∧ y₀ ∈ delPezzoLine hr8 hgp' ℓ₂' := by
    refine ⟨blowdown_exceptionalCurveMap pts' ⟨0, by omega⟩ g hg (u : OnePoint ℂ), ?_⟩
    rw [delPezzoLine_eq_closure_of_mem hr8 hgp' hℓ₂' hd1 hF hF0, mem_closure_iff_nhds]
    intro U hU
    let φ := framedBlowupChartMap pts' ⟨0, by omega⟩ g hg false
    have hφ_cont := (contMDiff_framedBlowupChartMap pts' ⟨0, by omega⟩ g hg false).continuous
    let w₀ : framedChartDomain pts' ⟨0, by omega⟩ g false :=
      ⟨![0, u], mem_framedChartDomain_of_coord_eq_zero pts' ⟨0, by omega⟩ g hg false rfl⟩
    have hy₀_eq : y₀ = φ w₀ := exceptionalCurveMap_coe pts' ⟨0, by omega⟩ g hg u
    have hpre_open : IsOpen (Subtype.val '' (φ ⁻¹' interior U)) :=
      (framedChartDomain pts' ⟨0, by omega⟩ g false).2.isOpenEmbedding_subtypeVal.isOpenMap _
        (isOpen_interior.preimage hφ_cont)
    have h0u_mem : (![0, u] : ℂ²) ∈ Subtype.val '' (φ ⁻¹' interior U) :=
      ⟨w₀, mem_interior_iff_mem_nhds.mpr (hy₀_eq ▸ hU), rfl⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open ![0, u] h0u_mem
    obtain ⟨t, z, ht0, ht_lt, hzu_lt, hHtz⟩ :=
      exists_root_near_of_aeval_zero_X_ne_zero hHu hP_ne hε_pos
    have htz_dist : dist (![t, z] : ℂ²) ![0, u] < ε := by
      rw [dist_pi_lt_iff hε_pos]
      intro k; fin_cases k
      · simpa [dist_zero_right] using ht_lt
      · simpa [dist_eq_norm] using hzu_lt
    obtain ⟨w, hwU, hw_eq⟩ := hball htz_dist
    have hw_not : (φ w).blowdown ∉ Set.range pts' := by
      rintro ⟨k, hk⟩
      have hbd := blowdown_framedBlowupChartMap pts' ⟨0, by omega⟩ g hg false w
      by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0
        simp only [Bool.false_eq_true, ↓reduceIte] at hbd
        rw [hbd, ← (isCenteredFrameAt_def _ _).mp hg, Projectivization.mk_eq_mk_iff] at hk
        obtain ⟨c, hc⟩ := hk
        have hc' : (c : ℂ) • ![1, w.1 0, w.1 0 * w.1 1] = ![1, 0, 0] :=
          g.injective (by rw [map_smul]; exact hc)
        have hc1 : (c : ℂ) * w.1 0 = 0 := by simpa using congrFun hc' 1
        have hw0_0 : w.1 0 = 0 := (mul_eq_zero.mp hc1).resolve_left c.ne_zero
        have hw0 : w.1 0 = t := by simpa using congrFun hw_eq 0
        exact ht0 (hw0 ▸ hw0_0)
      · exact (mem_framedChartDomain_iff.mp w.2) ⟨k, hk0, hk.trans hbd⟩
    have hw_van : projPolyVanishes F (φ w).blowdown := by
      have hbd := blowdown_framedBlowupChartMap pts' ⟨0, by omega⟩ g hg false w
      simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      rw [hbd, projPolyVanishes_mk_iff_of_isHomogeneous hF_hom]
      change MvPolynomial.eval (g.toLinearMap ![1, w.1 0, w.1 0 * w.1 1]) F = 0
      rw [← eval_projBlowupChartPoly, hH, map_mul, pow_one, MvPolynomial.eval_X, hw_eq, hHtz,
        mul_zero]
    exact ⟨φ w, interior_subset hwU, hw_not, hw_van⟩
  have hy₀_uniq : ∀ y : ComplexPlaneBlowup pts',
      y ∈ exceptionalCurve pts' ⟨0, by omega⟩ ∧ y ∈ delPezzoLine hr8 hgp' ℓ₂' → y = y₀ := by
    rintro y ⟨hyE, hyL⟩
    rw [← range_exceptionalCurveMap pts' ⟨0, by omega⟩ g hg] at hyE
    obtain ⟨t, rfl⟩ := hyE
    induction t using OnePoint.rec with
    | infty =>
      exact (not_mem_delPezzoLine_exceptionalCurveMap_infty hr8 hgp' g hg hℓ₂' hd1 hF hF0 hm1
        hb hyL).elim
    | coe z =>
      have hz0 := eval_zero_of_mem_delPezzoLine_exceptionalCurveMap_coe hr8 hgp' g hg hℓ₂' hd1
        hF hF0 hH hyL
      rw [hH_eval0 z] at hz0
      have hzu : z = u := by
        dsimp [u]; rw [eq_div_iff hb]; linear_combination hz0
      rw [hzu]
  refine ⟨e.symm y₀, ?_, ?_⟩
  · have h1 : e '' delPezzoLine hr8 hgp ℓ₁ = exceptionalCurve pts' ⟨0, by omega⟩ := by
      rw [image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ₁, hw, delPezzoLine_exceptional]
    have h2 : e '' delPezzoLine hr8 hgp ℓ₂ = delPezzoLine hr8 hgp' ℓ₂' :=
      image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ₂
    constructor
    · rw [← h1] at hy₀_mem; obtain ⟨x, hx, hxe⟩ := hy₀_mem.1
      rwa [← e.symm_apply_apply x, hxe] at hx
    · rw [← h2] at hy₀_mem; obtain ⟨x, hx, hxe⟩ := hy₀_mem.2
      rwa [← e.symm_apply_apply x, hxe] at hx
  · rintro x ⟨hx1, hx2⟩
    have hex1 : e x ∈ exceptionalCurve pts' ⟨0, by omega⟩ := by
      rw [← delPezzoLine_exceptional hr8 hgp' ⟨0, by omega⟩, ← hw,
        ← image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ₁]
      exact ⟨x, hx1, rfl⟩
    have hex2 : e x ∈ delPezzoLine hr8 hgp' ℓ₂' := by
      rw [← image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ₂]
      exact ⟨x, hx2, rfl⟩
    have heq := hy₀_uniq (e x) ⟨hex1, hex2⟩
    rw [← heq, e.symm_apply_apply]

end LineGeometry

/-! ### 2. Line Divisor, Line-Complement Manifold, and Smooth Line Loci -/

section LineComplementAndSmoothLocus

private lemma one_lt_rank_real_complex : 1 < Module.rank ℝ ℂ := by
  have hli : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul, mul_one] at hc
    have hre := congrArg Complex.re hc
    have him := congrArg Complex.im hc
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    fin_cases i <;> assumption
  exact (show (1 : Cardinal) < 2 by exact_mod_cast (by decide : 1 < 2)).trans_le
    (by simpa using hli.cardinal_le_rank)

/-- The line divisor $L_r = \bigcup_{\ell \in \mathcal{E}(r)} L(\ell) \subseteq
\mathrm{Bl}_{\mathrm{pts}}(\mathbb{P}^2)$ ($r \le 8$). -/
noncomputable def delPezzoLineDivisor {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) : Set (ComplexPlaneBlowup pts) :=
  ⋃ ℓ ∈ delPezzoMinusOneFinset r, delPezzoLine hr8 hgp ℓ

/-- Membership in `delPezzoLineDivisor` characterizes the union of all $(-1)$-curves. -/
@[simp, grind =] theorem mem_delPezzoLineDivisor_iff {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {x : ComplexPlaneBlowup pts} :
    x ∈ delPezzoLineDivisor hr8 hgp ↔
      ∃ ℓ : ℤ × (Fin r → ℤ), IsDelPezzoMinusOne r ℓ ∧ x ∈ delPezzoLine hr8 hgp ℓ := by
  simp only [delPezzoLineDivisor, Set.mem_iUnion,
    mem_delPezzoMinusOneFinset_iff hr8, exists_prop]

/-- The line divisor `delPezzoLineDivisor hr8 hgp` is closed in `ComplexPlaneBlowup pts`. -/
theorem isClosed_delPezzoLineDivisor {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    IsClosed (delPezzoLineDivisor hr8 hgp) :=
  (delPezzoMinusOneFinset r).finite_toSet.isClosed_biUnion fun ℓ _ ↦
    isClosed_delPezzoLine hr8 hgp ℓ

/-- Weyl-group biholomorphisms preserve the total line divisor $L_r$. -/
theorem image_delPezzoLineDivisor_weylWordBlowupEquiv {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (w : DelPezzoWeylWord r) :
    weylWordBlowupEquiv hr8 hgp w '' delPezzoLineDivisor hr8 hgp =
      delPezzoLineDivisor hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ℓ, hℓ, hxℓ⟩ := (mem_delPezzoLineDivisor_iff hr8 hgp).mp hx
    rw [mem_delPezzoLineDivisor_iff]
    refine ⟨w.eval.1 ℓ, (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff w.eval.2 ℓ).mpr hℓ, ?_⟩
    rw [← image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ]
    exact ⟨x, hxℓ, rfl⟩
  · intro hy
    obtain ⟨ℓ', hℓ', hyℓ'⟩ := (mem_delPezzoLineDivisor_iff hr8 _).mp hy
    let ℓ := w.eval.1.symm ℓ'
    have hℓ : IsDelPezzoMinusOne r ℓ :=
      (isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff w.eval.2 ℓ).mp (by simpa [ℓ] using hℓ')
    have himg : weylWordBlowupEquiv hr8 hgp w '' delPezzoLine hr8 hgp ℓ =
        delPezzoLine hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) ℓ' := by
      simpa [ℓ] using image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ
    rw [← himg] at hyℓ'
    obtain ⟨x, hxℓ, rfl⟩ := hyℓ'
    exact ⟨x, (mem_delPezzoLineDivisor_iff hr8 hgp).mpr ⟨ℓ, hℓ, hxℓ⟩, rfl⟩

/-- The open line-complement complex surface $Y_r = X_r \setminus L_r$ ($r \le 8$). -/
noncomputable def delPezzoLineComplement {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    TopologicalSpace.Opens (ComplexPlaneBlowup pts) :=
  ⟨(delPezzoLineDivisor hr8 hgp)ᶜ, (isClosed_delPezzoLineDivisor hr8 hgp).isOpen_compl⟩

/-- Membership in `delPezzoLineComplement` means avoiding every geometric line $L(\ell)$. -/
@[simp, grind =] theorem mem_delPezzoLineComplement_iff {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {x : ComplexPlaneBlowup pts} :
    x ∈ delPezzoLineComplement hr8 hgp ↔
      ∀ ℓ : ℤ × (Fin r → ℤ), IsDelPezzoMinusOne r ℓ → x ∉ delPezzoLine hr8 hgp ℓ := by
  change x ∉ delPezzoLineDivisor hr8 hgp ↔ _
  simp [mem_delPezzoLineDivisor_iff hr8 hgp]

/-- Every point of the line-complement surface $Y_r$ projects off the blow-up centers
`Set.range pts`. -/
theorem blowdown_not_mem_range_of_mem_delPezzoLineComplement {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineComplement hr8 hgp) :
    x.blowdown ∉ Set.range pts := by
  rintro ⟨i, hi⟩
  have hnot := (mem_delPezzoLineComplement_iff hr8 hgp).mp hx (delPezzoExceptional r i)
    (isDelPezzoMinusOne_exceptional r i)
  rw [delPezzoLine_exceptional, mem_exceptionalCurve_iff] at hnot
  exact hnot hi.symm

/-- Restriction of `weylWordBlowupEquiv hr8 hgp w` to a biholomorphism between open line-complement
complex surfaces $Y_r \xrightarrow{\sim} Y'_r$. -/
noncomputable def weylWordLineComplementEquiv {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (w : DelPezzoWeylWord r) :
    delPezzoLineComplement hr8 hgp ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯
      delPezzoLineComplement hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) := by
  let e := weylWordBlowupEquiv hr8 hgp w
  let hgp' := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
  have hfwd : ∀ x : delPezzoLineComplement hr8 hgp, e x.1 ∈ delPezzoLineComplement hr8 hgp' := by
    intro x hmem
    have hmem' : e x.1 ∈ e '' delPezzoLineDivisor hr8 hgp := by
      rwa [image_delPezzoLineDivisor_weylWordBlowupEquiv hr8 hgp w]
    obtain ⟨y, hy, hye⟩ := hmem'
    exact x.2 (e.injective hye ▸ hy)
  have hbwd :
      ∀ y : delPezzoLineComplement hr8 hgp', e.symm y.1 ∈ delPezzoLineComplement hr8 hgp := by
    intro y hmem
    have hmem' : y.1 ∈ delPezzoLineDivisor hr8 hgp' := by
      rw [← image_delPezzoLineDivisor_weylWordBlowupEquiv hr8 hgp w]
      exact ⟨e.symm y.1, hmem, e.apply_symm_apply y.1⟩
    exact y.2 hmem'
  have hval_cont : ContMDiff 𝓘₂ 𝓘₂ ω (Subtype.val : delPezzoLineComplement hr8 hgp → _) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (delPezzoLineComplement hr8 hgp) id).mpr contMDiff_id
  have hval'_cont : ContMDiff 𝓘₂ 𝓘₂ ω (Subtype.val : delPezzoLineComplement hr8 hgp' → _) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (delPezzoLineComplement hr8 hgp') id).mpr contMDiff_id
  exact
    { toFun := fun x ↦ ⟨e x.1, hfwd x⟩
      invFun := fun y ↦ ⟨e.symm y.1, hbwd y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
        (e.contMDiff.comp hval_cont)
      contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
        (e.symm.contMDiff.comp hval'_cont) }

@[simp, grind =] theorem val_weylWordLineComplementEquiv {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (w : DelPezzoWeylWord r)
    (x : delPezzoLineComplement hr8 hgp) :
    (weylWordLineComplementEquiv hr8 hgp w x).1 = weylWordBlowupEquiv hr8 hgp w x.1 := by rfl

@[simp, grind =] theorem val_weylWordLineComplementEquiv_symm {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (w : DelPezzoWeylWord r)
    (y : delPezzoLineComplement hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w)) :
    ((weylWordLineComplementEquiv hr8 hgp w).symm y).1 =
      (weylWordBlowupEquiv hr8 hgp w).symm y.1 := by rfl

private noncomputable def lineDivisorProdPoly {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) : MvPolynomial (Fin 3) ℂ := by
  classical
  exact ∏ ℓ ∈ (delPezzoMinusOneFinset r).attach,
    if hd1 : 1 ≤ ℓ.1.1 then
      delPezzoLinePoly hr8 hgp ((mem_delPezzoMinusOneFinset_iff hr8).mp ℓ.2) hd1
    else 1

private lemma lineDivisorProdPoly_ne_zero {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    lineDivisorProdPoly hr8 hgp ≠ 0 := by
  classical
  dsimp only [lineDivisorProdPoly]
  exact Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ by
    split_ifs with hd1
    · exact delPezzoLinePoly_ne_zero hr8 hgp _ hd1
    · exact one_ne_zero

private lemma mem_delPezzoLineComplement_of_eval_prod_ne_zero {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {x : ComplexPlaneBlowup pts} (hx_not : x.blowdown ∉ Set.range pts)
    {v : ℂ³} (hv : v ≠ 0) (hmk : Projectivization.mk ℂ v hv = x.blowdown)
    (hP : MvPolynomial.eval v (lineDivisorProdPoly hr8 hgp) ≠ 0) :
    x ∈ delPezzoLineComplement hr8 hgp := by
  classical
  rw [mem_delPezzoLineComplement_iff]
  intro ℓ hℓ hxℓ
  by_cases hE : ∃ i : Fin r, ℓ = delPezzoExceptional r i
  · obtain ⟨i, rfl⟩ := hE
    rw [delPezzoLine_exceptional, mem_exceptionalCurve_iff] at hxℓ
    exact hx_not ⟨i, hxℓ.symm⟩
  · have hd1 : 1 ≤ ℓ.1 := by
      have h0 := (degree_bounds_of_isDelPezzoMinusOne hr8 hℓ).1
      rcases eq_or_lt_of_le h0 with hz | hp
      · exact (hE (exists_eq_delPezzoExceptional_of_fst_eq_zero hℓ hz.symm)).elim
      · exact Int.add_one_le_iff.mpr hp
    have hvan := (mem_delPezzoLine_of_not_mem_range hr8 hgp hℓ hd1
      (delPezzoLinePoly_mem hr8 hgp hℓ hd1) (delPezzoLinePoly_ne_zero hr8 hgp hℓ hd1)
      hx_not).mp hxℓ
    rw [← hmk, projPolyVanishes_mk_iff_of_isHomogeneous
      (mem_polyMultiplicitySpace_iff.mp (delPezzoLinePoly_mem hr8 hgp hℓ hd1)).1] at hvan
    apply hP
    dsimp only [lineDivisorProdPoly]
    rw [map_prod]
    refine Finset.prod_eq_zero (i := ⟨ℓ, (mem_delPezzoMinusOneFinset_iff hr8).mpr hℓ⟩)
      (Finset.mem_attach _ _) ?_
    rw [dite_eq_left hd1]
    exact hvan

private lemma eval_lineDivisorProdPoly_ne_zero_of_mem {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineComplement hr8 hgp)
    {v : ℂ³} (hv : v ≠ 0) (hmk : Projectivization.mk ℂ v hv = x.blowdown) :
    MvPolynomial.eval v (lineDivisorProdPoly hr8 hgp) ≠ 0 := by
  classical
  have hx_not := blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp hx
  dsimp only [lineDivisorProdPoly]
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ by
    split_ifs with hd1
    · have hℓ := (mem_delPezzoMinusOneFinset_iff hr8).mp ℓ.2
      intro h0
      have hvan : projPolyVanishes (delPezzoLinePoly hr8 hgp hℓ hd1) x.blowdown := by
        rw [← hmk, projPolyVanishes_mk_iff_of_isHomogeneous
          (mem_polyMultiplicitySpace_iff.mp (delPezzoLinePoly_mem hr8 hgp hℓ hd1)).1]
        exact h0
      exact (mem_delPezzoLineComplement_iff hr8 hgp).mp hx ℓ.1 hℓ
        ((mem_delPezzoLine_of_not_mem_range hr8 hgp hℓ hd1
          (delPezzoLinePoly_mem hr8 hgp hℓ hd1) (delPezzoLinePoly_ne_zero hr8 hgp hℓ hd1)
          hx_not).mpr hvan)
    · simp

/-- The open line-complement surface $Y_r = X_r \setminus L_r$ is nonempty for all
$0 \le r \le 8$. -/
theorem nonempty_delPezzoLineComplement {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    (delPezzoLineComplement hr8 hgp : Set (ComplexPlaneBlowup pts)).Nonempty := by
  have hlin : ∀ i : Fin r, ∃ L : MvPolynomial (Fin 3) ℂ, L ≠ 0 ∧ L.IsHomogeneous 1 ∧
      MvPolynomial.eval (pts i).rep L = 0 := fun i ↦ by
    have hrep := (pts i).rep_ne_zero
    have hex : ∃ a : Fin 3, (pts i).rep a ≠ 0 := by
      by_contra! h; exact hrep (funext h)
    obtain ⟨a, ha⟩ := hex
    let b : Fin 3 := a.succAbove 0
    have hab : a ≠ b := (Fin.succAbove_ne a 0).symm
    let L : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.C ((pts i).rep a) * MvPolynomial.X b -
        MvPolynomial.C ((pts i).rep b) * MvPolynomial.X a
    refine ⟨L, ?_, ?_, ?_⟩
    · intro h0
      have hv := congrArg (MvPolynomial.eval (Pi.single b (1 : ℂ))) h0
      simp only [L, map_zero, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Pi.single_eq_same, Pi.single_eq_of_ne hab, mul_one, mul_zero, sub_zero] at hv
      exact ha hv
    · exact ((MvPolynomial.isHomogeneous_X ℂ b).C_mul _).sub
        ((MvPolynomial.isHomogeneous_X ℂ a).C_mul _)
    · simp only [L, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring
  choose L hL0 hL_hom hL_van using hlin
  let Q : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 * lineDivisorProdPoly hr8 hgp * ∏ i : Fin r, L i
  have hQ0 : Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (lineDivisorProdPoly_ne_zero hr8 hgp))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hL0 i)
  have hex_v : ∃ v : ℂ³, MvPolynomial.eval v Q ≠ 0 := by
    by_contra! hall
    exact hQ0 (MvPolynomial.funext fun v ↦ by simpa using hall v)
  obtain ⟨v, hvQ⟩ := hex_v
  simp only [Q, map_mul, MvPolynomial.eval_X, map_prod] at hvQ
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hvQ
  have hvP : MvPolynomial.eval v (lineDivisorProdPoly hr8 hgp) ≠ 0 := fun h ↦ by simp [h] at hvQ
  have hvL : ∀ i : Fin r, MvPolynomial.eval v (L i) ≠ 0 := fun i h ↦
    hvQ (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero])
  have hnot : Projectivization.mk ℂ v hv0 ∉ Set.range pts := by
    rintro ⟨i, hi⟩
    rw [← (pts i).mk_rep, Projectivization.mk_eq_mk_iff] at hi
    obtain ⟨c, hc⟩ := hi
    have h0 : MvPolynomial.eval (c • v) (L i) = 0 := hc.symm ▸ hL_van i
    rw [Units.smul_def, (hL_hom i).eval_smul, mul_eq_zero] at h0
    exact hvL i (h0.resolve_left (pow_ne_zero 1 c.ne_zero))
  let qv : blowupComplementOpens pts := ⟨Projectivization.mk ℂ v hv0, hnot⟩
  refine ⟨liftFromComplement pts qv,
    mem_delPezzoLineComplement_of_eval_prod_ne_zero hr8 hgp (by simpa [qv] using hnot) hv0
      (blowdown_liftFromComplement pts qv).symm hvP⟩

private lemma finite_bad_param_on_line {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {v₀ v₁ : ℂ³}
    (hli : ∀ a b : ℂ, a • v₀ + b • v₁ = 0 → a = 0 ∧ b = 0)
    (hv₁ : MvPolynomial.eval v₁ (lineDivisorProdPoly hr8 hgp) ≠ 0) :
    let w : ℂ → ℂ³ := fun t ↦ (1 - t) • v₀ + t • v₁
    have hw_ne : ∀ t : ℂ, w t ≠ 0 := fun t h0 ↦ by
      have ⟨h1, h2⟩ := hli (1 - t) t h0; rw [h2, sub_zero] at h1; exact one_ne_zero h1
    ({t : ℂ | Projectivization.mk ℂ (w t) (hw_ne t) ∈ Set.range pts ∨
      MvPolynomial.eval (w t) (lineDivisorProdPoly hr8 hgp) = 0}).Finite := by
  intro w hw_ne
  change ({t : ℂ | Projectivization.mk ℂ (w t) (hw_ne t) ∈ Set.range pts} ∪
    {t : ℂ | MvPolynomial.eval (w t) (lineDivisorProdPoly hr8 hgp) = 0}).Finite
  refine Set.Finite.union ?_ ?_
  · have hsub : {t : ℂ | Projectivization.mk ℂ (w t) (hw_ne t) ∈ Set.range pts} =
        ⋃ i : Fin r, {t : ℂ | Projectivization.mk ℂ (w t) (hw_ne t) = pts i} := by
      ext t; simp [Set.mem_range, eq_comm]
    rw [hsub]
    refine Set.finite_iUnion fun i ↦ Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
    change Projectivization.mk ℂ (w t₁) _ = pts i at ht₁
    change Projectivization.mk ℂ (w t₂) _ = pts i at ht₂
    have heq : Projectivization.mk ℂ (w t₁) (hw_ne t₁) = Projectivization.mk ℂ (w t₂) (hw_ne t₂) :=
      ht₁.trans ht₂.symm
    rw [Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨c, hc⟩ := heq
    have hcomb : ((c : ℂ) * (1 - t₂) - (1 - t₁)) • v₀ + ((c : ℂ) * t₂ - t₁) • v₁ = 0 := by
      have h1 : (c : ℂ) • w t₂ - w t₁ = 0 := by simpa [Units.smul_def] using sub_eq_zero.mpr hc
      rw [← h1]; dsimp [w]; module
    obtain ⟨h0, h1⟩ := hli _ _ hcomb
    have hc1 : (c : ℂ) = 1 := by linear_combination h0 + h1
    linear_combination -h1 + t₂ * hc1
  · let Q : Polynomial ℂ := MvPolynomial.aeval
      (fun k : Fin 3 ↦ (1 - Polynomial.X) * Polynomial.C (v₀ k) +
        Polynomial.X * Polynomial.C (v₁ k)) (lineDivisorProdPoly hr8 hgp)
    have hQ_eval : ∀ t : ℂ, Q.eval t = MvPolynomial.eval (w t) (lineDivisorProdPoly hr8 hgp) := by
      intro t
      have hcomp := MvPolynomial.comp_aeval_apply
        (fun k : Fin 3 ↦ (1 - Polynomial.X) * Polynomial.C (v₀ k) +
          Polynomial.X * Polynomial.C (v₁ k))
        (Polynomial.aeval t) (lineDivisorProdPoly hr8 hgp)
      have heq : (fun k : Fin 3 ↦ Polynomial.aeval t
          ((1 - Polynomial.X) * Polynomial.C (v₀ k) + Polynomial.X * Polynomial.C (v₁ k))) =
          w t := by
        ext k; simp [w, Polynomial.aeval_def]; ring
      rw [heq, MvPolynomial.aeval_eq_eval] at hcomp
      simpa [Q, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hcomp
    have hQ0 : Q ≠ 0 := fun h0 ↦ hv₁ (by
      have h1 := hQ_eval 1
      rw [h0, Polynomial.eval_zero] at h1
      simpa [w] using h1.symm)
    refine (Q.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hQ0).mpr (by rw [Polynomial.IsRoot.def, hQ_eval t]; exact ht))

/-- The line-complement surface $Y_r = X_r \setminus L_r$ is dense in
$\mathrm{Bl}_{\mathrm{pts}}(\mathbb{P}^2)$ for all $0 \le r \le 8$. -/
theorem dense_delPezzoLineComplement {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    Dense (delPezzoLineComplement hr8 hgp : Set (ComplexPlaneBlowup pts)) := by
  obtain ⟨x₁, hx₁⟩ := nonempty_delPezzoLineComplement hr8 hgp
  rw [dense_iff_inter_open]
  intro U hUo hUne
  have hlift_dense : Dense (Set.range (liftFromComplement pts)) :=
    (dense_liftFromComplement_coordTorus pts).mono (by rintro _ ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
  obtain ⟨_, hq₀U, ⟨q₀, rfl⟩⟩ := (dense_iff_inter_open.mp hlift_dense) U hUo hUne
  by_cases h0Y : liftFromComplement pts q₀ ∈ delPezzoLineComplement hr8 hgp
  · exact ⟨liftFromComplement pts q₀, hq₀U, h0Y⟩
  let v₀ : ℂ³ := q₀.1.rep
  let v₁ : ℂ³ := x₁.blowdown.rep
  have hli : ∀ a b : ℂ, a • v₀ + b • v₁ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb; simp only [zero_smul, add_zero, smul_eq_zero] at hab
      exact ⟨hab.resolve_right q₀.1.rep_ne_zero, rfl⟩
    · have ha : a ≠ 0 := fun ha0 ↦ by
        rw [ha0, zero_smul, zero_add, smul_eq_zero] at hab
        exact hb (hab.resolve_right x₁.blowdown.rep_ne_zero)
      have hmk : q₀.1 = x₁.blowdown := by
        rw [← q₀.1.mk_rep, ← x₁.blowdown.mk_rep, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (-b / a) (div_ne_zero (neg_ne_zero.mpr hb) ha), ?_⟩
        have h1 : a • v₀ = (-b) • v₁ := eq_neg_of_add_eq_zero_left hab |> fun h ↦ by
          simpa [neg_smul] using h
        rw [Units.smul_def, Units.val_mk0, div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ ha]
      have hx_eq : liftFromComplement pts q₀ = x₁ := by
        have hx₁_not := blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp hx₁
        rw [show q₀ = ⟨x₁.blowdown, hx₁_not⟩ from Subtype.ext hmk]
        exact liftFromComplement_blowdown hx₁_not
      exact (h0Y (hx_eq ▸ hx₁)).elim
  have hv₁P : MvPolynomial.eval v₁ (lineDivisorProdPoly hr8 hgp) ≠ 0 :=
    eval_lineDivisorProdPoly_ne_zero_of_mem hr8 hgp hx₁ x₁.blowdown.rep_ne_zero x₁.blowdown.mk_rep
  let w : ℂ → ℂ³ := fun t ↦ (1 - t) • v₀ + t • v₁
  have hw_ne : ∀ t : ℂ, w t ≠ 0 := fun t h0 ↦ by
    have ⟨h1, h2⟩ := hli (1 - t) t h0; rw [h2, sub_zero] at h1; exact one_ne_zero h1
  have hbad_fin := finite_bad_param_on_line hr8 hgp hli hv₁P
  let φ : ℂ → ℙ² := fun t ↦ Projectivization.mk ℂ (w t) (hw_ne t)
  have hφ_cont : Continuous φ :=
    Projectivization.isOpenQuotientMap_mk'.continuous.comp
      (Continuous.subtype_mk
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)) _)
  let V : Set ℂ := φ ⁻¹' (Set.range pts)ᶜ
  have hV_open : IsOpen V := (Set.finite_range pts).isClosed.isOpen_compl.preimage hφ_cont
  have hφ0 : φ 0 = q₀.1 := by simp [φ, w, v₀]
  have h0V : (0 : ℂ) ∈ V := by change φ 0 ∉ Set.range pts; rw [hφ0]; exact q₀.2
  have hlift_cont : Continuous (fun t : V ↦ liftFromComplement pts ⟨φ t.1, t.2⟩) :=
    (contMDiff_liftFromComplement pts).continuous.comp
      (Continuous.subtype_mk (hφ_cont.comp continuous_subtype_val) _)
  let W : Set ℂ := Subtype.val '' ((fun t : V ↦ liftFromComplement pts ⟨φ t.1, t.2⟩) ⁻¹' U)
  have hW_open : IsOpen W :=
    hV_open.isOpenEmbedding_subtypeVal.isOpenMap _ (hUo.preimage hlift_cont)
  have h0W : (0 : ℂ) ∈ W := by
    refine ⟨⟨0, h0V⟩, ?_, rfl⟩
    change liftFromComplement pts ⟨φ 0, h0V⟩ ∈ U
    rwa [show (⟨φ 0, h0V⟩ : blowupComplementOpens pts) = q₀ from Subtype.ext hφ0]
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  have hball_inf : (Metric.ball (0 : ℂ) ε).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((ε / (n + 2 : ℝ) : ℝ) : ℂ))
      (fun m n h ↦ ?_) (fun n ↦ ?_)
    · have hr := congrArg Complex.re h
      simp only [Complex.ofReal_re] at hr
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv := (div_eq_div_iff hm.ne' hn.ne').mp hr
      have hmn : (m : ℝ) = (n : ℝ) := by nlinarith
      exact_mod_cast hmn
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
  obtain ⟨t, ht_ball, ht_good⟩ := hball_inf.exists_notMem_finite hbad_fin
  obtain ⟨⟨t', ht'V⟩, ht'U, rfl⟩ := hball ht_ball
  have hnot_bad : Projectivization.mk ℂ (w t') (hw_ne t') ∉ Set.range pts ∧
      MvPolynomial.eval (w t') (lineDivisorProdPoly hr8 hgp) ≠ 0 := by
    simpa [not_or] using ht_good
  let qt' : blowupComplementOpens pts := ⟨φ t', ht'V⟩
  have hqt'_not : (liftFromComplement pts qt').blowdown ∉ Set.range pts := by
    rw [blowdown_liftFromComplement]; exact ht'V
  refine ⟨liftFromComplement pts qt', ht'U,
    mem_delPezzoLineComplement_of_eval_prod_ne_zero hr8 hgp hqt'_not (hw_ne t')
      (blowdown_liftFromComplement pts qt').symm hnot_bad.2⟩

/-- The open line-complement surface $Y_r = X_r \setminus L_r$ is path-connected for all
$0 \le r \le 8$. -/
theorem isPathConnected_delPezzoLineComplement {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    IsPathConnected (delPezzoLineComplement hr8 hgp : Set (ComplexPlaneBlowup pts)) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_delPezzoLineComplement hr8 hgp
  refine ⟨x₀, hx₀, fun x₁ hx₁ ↦ ?_⟩
  by_cases hbd : x₀.blowdown = x₁.blowdown
  · have hx_eq : x₀ = x₁ := by
      have h0 := blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp hx₀
      have h1 := blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp hx₁
      rw [← liftFromComplement_blowdown h0, ← liftFromComplement_blowdown h1]
      exact congrArg (liftFromComplement pts) (Subtype.ext hbd)
    subst hx_eq; exact JoinedIn.refl hx₀
  let v₀ : ℂ³ := x₀.blowdown.rep
  let v₁ : ℂ³ := x₁.blowdown.rep
  have hli : ∀ a b : ℂ, a • v₀ + b • v₁ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb; simp only [zero_smul, add_zero, smul_eq_zero] at hab
      exact ⟨hab.resolve_right x₀.blowdown.rep_ne_zero, rfl⟩
    · have ha : a ≠ 0 := fun ha0 ↦ by
        rw [ha0, zero_smul, zero_add, smul_eq_zero] at hab
        exact hb (hab.resolve_right x₁.blowdown.rep_ne_zero)
      exfalso; apply hbd
      rw [← x₀.blowdown.mk_rep, ← x₁.blowdown.mk_rep, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (-b / a) (div_ne_zero (neg_ne_zero.mpr hb) ha), ?_⟩
      have h1 : a • v₀ = (-b) • v₁ := eq_neg_of_add_eq_zero_left hab |> fun h ↦ by
        simpa [neg_smul] using h
      rw [Units.smul_def, Units.val_mk0, div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ ha]
  have hv₀P : MvPolynomial.eval v₀ (lineDivisorProdPoly hr8 hgp) ≠ 0 :=
    eval_lineDivisorProdPoly_ne_zero_of_mem hr8 hgp hx₀ x₀.blowdown.rep_ne_zero x₀.blowdown.mk_rep
  have hv₁P : MvPolynomial.eval v₁ (lineDivisorProdPoly hr8 hgp) ≠ 0 :=
    eval_lineDivisorProdPoly_ne_zero_of_mem hr8 hgp hx₁ x₁.blowdown.rep_ne_zero x₁.blowdown.mk_rep
  let w : ℂ → ℂ³ := fun t ↦ (1 - t) • v₀ + t • v₁
  have hw_ne : ∀ t : ℂ, w t ≠ 0 := fun t h0 ↦ by
    have ⟨h1, h2⟩ := hli (1 - t) t h0; rw [h2, sub_zero] at h1; exact one_ne_zero h1
  let B : Set ℂ := {t : ℂ | Projectivization.mk ℂ (w t) (hw_ne t) ∈ Set.range pts ∨
    MvPolynomial.eval (w t) (lineDivisorProdPoly hr8 hgp) = 0}
  have hB_fin : B.Finite := finite_bad_param_on_line hr8 hgp hli hv₁P
  have h0_good : (0 : ℂ) ∈ Bᶜ := by
    simp only [Set.mem_compl_iff, B, Set.mem_ofPred_eq, not_or]
    refine ⟨?_, by simpa [w] using hv₀P⟩
    have hmk0 : Projectivization.mk ℂ (w 0) (hw_ne 0) = x₀.blowdown := by simp [w, v₀]
    rw [hmk0]; exact blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp hx₀
  have h1_good : (1 : ℂ) ∈ Bᶜ := by
    simp only [Set.mem_compl_iff, B, Set.mem_ofPred_eq, not_or]
    refine ⟨?_, by simpa [w] using hv₁P⟩
    have hmk1 : Projectivization.mk ℂ (w 1) (hw_ne 1) = x₁.blowdown := by simp [w, v₁]
    rw [hmk1]; exact blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp hx₁
  have hpc : IsPathConnected Bᶜ :=
    TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank (E := ℂ) one_lt_rank_real_complex hB_fin
  obtain ⟨γ, hγB⟩ := hpc.joinedIn 0 h0_good 1 h1_good
  let φ : ℂ → ℙ² := fun t ↦ Projectivization.mk ℂ (w t) (hw_ne t)
  have hφ_cont : Continuous φ :=
    Projectivization.isOpenQuotientMap_mk'.continuous.comp
      (Continuous.subtype_mk
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)) _)
  have hγ_not : ∀ s : unitInterval, φ (γ s) ∉ Set.range pts := fun s ↦
    (not_or.mp (hγB s)).1
  have hγ_P : ∀ s : unitInterval, MvPolynomial.eval (w (γ s)) (lineDivisorProdPoly hr8 hgp) ≠ 0 :=
    fun s ↦ (not_or.mp (hγB s)).2
  refine ⟨{
    toFun := fun s ↦ liftFromComplement pts ⟨φ (γ s), hγ_not s⟩
    continuous_toFun := (contMDiff_liftFromComplement pts).continuous.comp
      (Continuous.subtype_mk (hφ_cont.comp γ.continuous) _)
    source' := by
      have h0 : φ (γ 0) = x₀.blowdown := by simp [φ, w, v₀]
      have hnot0 := blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp hx₀
      rw [show (⟨φ (γ 0), hγ_not 0⟩ : blowupComplementOpens pts) = ⟨x₀.blowdown, hnot0⟩ from
        Subtype.ext h0]
      exact liftFromComplement_blowdown hnot0
    target' := by
      have h1 : φ (γ 1) = x₁.blowdown := by simp [φ, w, v₁]
      have hnot1 := blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp hx₁
      rw [show (⟨φ (γ 1), hγ_not 1⟩ : blowupComplementOpens pts) = ⟨x₁.blowdown, hnot1⟩ from
        Subtype.ext h1]
      exact liftFromComplement_blowdown hnot1 }, fun s ↦ ?_⟩
  let qs : blowupComplementOpens pts := ⟨φ (γ s), hγ_not s⟩
  exact mem_delPezzoLineComplement_of_eval_prod_ne_zero hr8 hgp
    (by simpa [qs] using hγ_not s) (hw_ne (γ s))
    (blowdown_liftFromComplement pts qs).symm (hγ_P s)

/-- The line-complement manifold `delPezzoLineComplement hr8 hgp` is nonempty. -/
instance instNonemptyDelPezzoLineComplement {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    Nonempty (delPezzoLineComplement hr8 hgp) :=
  (nonempty_delPezzoLineComplement hr8 hgp).to_subtype

/-- The line-complement manifold `delPezzoLineComplement hr8 hgp` is path-connected. -/
instance instPathConnectedSpaceDelPezzoLineComplement {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    PathConnectedSpace (delPezzoLineComplement hr8 hgp) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_delPezzoLineComplement hr8 hgp)

/-- The line-complement manifold `delPezzoLineComplement hr8 hgp` is connected. -/
instance instConnectedSpaceDelPezzoLineComplement {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    ConnectedSpace (delPezzoLineComplement hr8 hgp) :=
  inferInstance

/-- The smooth locus $L(\ell)^{\circ} = L(\ell) \setminus \bigcup_{\ell' \neq \ell} L(\ell')$ of a
geometric line $L(\ell)$ inside the line divisor $L_r$. -/
noncomputable def delPezzoLineSmoothLocus {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (ℓ : ℤ × (Fin r → ℤ)) :
    Set (ComplexPlaneBlowup pts) :=
  delPezzoLine hr8 hgp ℓ \
    ⋃ ℓ' ∈ (delPezzoMinusOneFinset r).erase ℓ, delPezzoLine hr8 hgp ℓ'

/-- The smooth locus $L(\ell)^{\circ}$ of every line $\ell \in \mathcal{E}(r)$ ($3 \le r \le 8$) is
connected. -/
theorem isConnected_delPezzoLineSmoothLocus {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) :
    IsConnected (delPezzoLineSmoothLocus hr8 hgp ℓ) := by
  obtain ⟨f, _, hf_emb, hrange⟩ := exists_closedEmbedding_delPezzoLine hr3 hr8 hgp hℓ
  let B : Set (ComplexPlaneBlowup pts) :=
    ⋃ ℓ' ∈ (delPezzoMinusOneFinset r).erase ℓ,
      (delPezzoLine hr8 hgp ℓ ∩ delPezzoLine hr8 hgp ℓ')
  have hB_fin : B.Finite :=
    ((delPezzoMinusOneFinset r).erase ℓ).finite_toSet.biUnion fun ℓ' hℓ' ↦
      finite_inter_delPezzoLine hr3 hr8 hgp hℓ
        ((mem_delPezzoMinusOneFinset_iff hr8).mp (Finset.mem_of_mem_erase hℓ'))
        (Finset.ne_of_mem_erase hℓ').symm
  have hpre_fin : (f ⁻¹' B).Finite := hB_fin.preimage hf_emb.injective.injOn
  have hconn : IsConnected (f ⁻¹' B)ᶜ :=
    TauCeti.isConnected_compl_of_finite_of_one_lt_rank (E := ℂ) one_lt_rank_real_complex hpre_fin
  have himg : f '' (f ⁻¹' B)ᶜ = delPezzoLineSmoothLocus hr8 hgp ℓ := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨hrange ▸ ⟨t, rfl⟩, ?_⟩
      intro hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨ℓ', hℓ', hft⟩ := hmem
      exact ht (Set.mem_iUnion₂.mpr ⟨ℓ', hℓ', hrange ▸ ⟨t, rfl⟩, hft⟩)
    · rintro ⟨hxℓ, hxnot⟩
      rw [← hrange] at hxℓ
      obtain ⟨t, rfl⟩ := hxℓ
      refine ⟨t, fun htB ↦ ?_, rfl⟩
      simp only [B, Set.mem_preimage, Set.mem_iUnion, exists_prop] at htB
      obtain ⟨ℓ', hℓ', _, hft⟩ := htB
      exact hxnot (Set.mem_iUnion₂.mpr ⟨ℓ', hℓ', hft⟩)
  rw [← himg]
  exact hconn.image f hf_emb.continuous.continuousOn

/-- The smooth locus $L(\ell)^{\circ}$ of every line $\ell \in \mathcal{E}(r)$ ($3 \le r \le 8$) is
nonempty. -/
theorem nonempty_delPezzoLineSmoothLocus {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) :
    (delPezzoLineSmoothLocus hr8 hgp ℓ).Nonempty :=
  (isConnected_delPezzoLineSmoothLocus hr3 hr8 hgp hℓ).nonempty

end LineComplementAndSmoothLocus

end AlgebraicGeometry
