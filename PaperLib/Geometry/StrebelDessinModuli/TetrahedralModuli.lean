module

public import PaperLib.Geometry.StrebelDessinModuli.FourPoleModuli
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.CanonicalModels
public import PaperLib.Geometry.StrebelDessinModuli.SphereCriticalGraph

import PaperLib.Geometry.StrebelDessinModuli.CombinatorialClassification
import PaperLib.Geometry.StrebelDessinModuli.ConformalRigidity
import PaperLib.Geometry.StrebelDessinModuli.CriticalGraph
import PaperLib.Geometry.StrebelDessinModuli.CriticalGraphIso
import PaperLib.Geometry.StrebelDessinModuli.ExtremalLengthBound
import PaperLib.Geometry.StrebelDessinModuli.GenusZeroUniformization
import PaperLib.Geometry.StrebelDessinModuli.GluedStrebel
import PaperLib.Geometry.StrebelDessinModuli.PoleDiskBounds
import PaperLib.Geometry.StrebelDessinModuli.TetrahedralLimit
import PaperLib.Geometry.StrebelDessinModuli.TetrahedralPositivity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable

/-!
# Tetrahedral Moduli Homeomorphism

Constructs the canonical homeomorphism
`strebelFourSimpleZeroHomeomorph : StrebelFourSimpleZeroModuli ≃ₜ OpenSimplex3Mod3`
matching the critical metric ribbon graph of every unit-residue four-simple-zero Strebel
differential on `OnePoint ℂ` with the corresponding point of
$\Delta^\circ_3 / (\mathbb{Z}/3\mathbb{Z})$:

* `strebelFourSimpleZeroHomeomorph`: the homeomorphism
  `StrebelFourSimpleZeroModuli ≃ₜ OpenSimplex3Mod3`.
* `strebelFourSimpleZeroHomeomorph_ofQuadDiff_eq_iff`: exact metric-isomorphism characterization
  matching Conjunct 6 of `IsSphereStrebelRibbonCorrespondence`.
-/

public noncomputable section

open Complex Filter Metric OnePoint Polynomial Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

open PaperLib.Geometry.StrebelDessinModuli

section Helpers

private theorem isUnitFourSimpleZeroStrebel_of_pullback_tetra (x : openSimplex3)
    (e : GluedSurface (tetraGluedRibbon x) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : q.pullback e = GluedSurface.gluedStrebelDiff (tetraGluedRibbon x)) :
    IsUnitFourSimpleZeroStrebel q ∧
      PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
        tetrahedralRibbonGraph (openSimplex3Weight x) := by
  classical
  let D := tetraGluedRibbon x
  let es : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ GluedSurface D := e.symm
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) es := es.contMDiff.mdifferentiable (by simp)
  let q0 : QuadraticDifferential (GluedSurface D) := GluedSurface.gluedStrebelDiff D
  have hq_eq : q0.pullback es = q := by
    change (GluedSurface.gluedStrebelDiff D).pullback e.symm = q
    rw [← hq, ← q.pullback_comp hes_md he_md,
      show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, QuadraticDifferential.pullback_id]
  let P0 : Finset (GluedSurface D) := GluedSurface.polesFinset D
  let L0 : GluedSurface D → ℝ := GluedSurface.poleCircum D
  have hst0 : q0.IsStrebelOn P0 L0 := GluedSurface.isStrebelOn_gluedStrebelDiff D
  let P : Finset (OnePoint ℂ) := P0.map es.symm.toEquiv.toEmbedding
  have hP_card : P.card = 4 := by
    simp only [P, P0, Finset.card_map, GluedSurface.card_polesFinset]
    rw [show D.G = tetrahedralRibbonGraph from tetraGluedRibbon_G x,
      faceCount_tetrahedralRibbonGraph]
  have hP_card3 : 3 ≤ P.card := by omega
  have hL_eq : L0 ∘ es = (fun _ ↦ (1 : ℝ)) := by
    funext p
    change GluedSurface.poleCircum D (es p) = 1
    cases es p with
    | face g _ _ => exact tetraGluedRibbon_facePerim x g
    | edge _ _ _ => rfl
    | vertex _ => rfl
  have hst : q.IsStrebelOn P (fun _ ↦ 1) := by
    rw [← hq_eq, ← hL_eq]; exact hst0.pullback_diffeomorph es
  have hF : 3 ≤ D.G.faceCount := by
    rw [tetraGluedRibbon_G, faceCount_tetrahedralRibbonGraph]; omega
  have hdeg3 : D.G.HasMinVertexDegreeThree := by
    rw [tetraGluedRibbon_G, PaperLib.RibbonGraph.hasMinVertexDegreeThree_iff]
    intro v
    have h3 := tetrahedralRibbonGraph.isTrivalent_iff.mp isTrivalent_tetrahedralRibbonGraph v
    omega
  have hV0_eq : GluedSurface.vertsFinset D = q0.zeroFinset :=
    GluedSurface.vertsFinset_eq_zeroFinset D hdeg3
  have hZeq : q.zeroFinset = (GluedSurface.vertsFinset D).map es.symm.toEquiv.toEmbedding := by
    rw [hV0_eq]
    ext y
    rw [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top,
      ← hq_eq, order_pullback_diffeomorph es (hst0.meromorphicAt (es y)), Finset.mem_map]
    constructor
    · intro hy
      exact ⟨es y, (QuadraticDifferential.mem_zeroFinset_iff hst0.meromorphicAt
        hst0.order_ne_top).mpr hy, es.symm_apply_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      have h1 := (QuadraticDifferential.mem_zeroFinset_iff hst0.meromorphicAt
        hst0.order_ne_top).mp hz
      simpa [es.apply_symm_apply] using h1
  have hZcard : {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z}.ncard = 4 := by
    have hZset : (q.zeroFinset : Set (OnePoint ℂ)) =
        {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z} := by
      ext z; simp [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top]
    let eV : GluedSurface.vertsFinset D ≃ D.G.Vertex :=
      { toFun := GluedSurface.vertexOfVert D
        invFun := fun v ↦ ⟨GluedSurface.vertex v, GluedSurface.mem_vertsFinset D v⟩
        left_inv := fun z ↦ Subtype.ext (GluedSurface.vertex_vertexOfVert D z)
        right_inv := GluedSurface.vertexOfVert_mk D }
    rw [← hZset, Set.ncard_coe_finset, hZeq, Finset.card_map, ← Fintype.card_coe,
      Fintype.card_congr eV, ← PaperLib.RibbonGraph.vertexCount_def, tetraGluedRibbon_G,
      vertexCount_tetrahedralRibbonGraph]
  have hunit : IsUnitFourSimpleZeroStrebel q := ⟨P, hP_card, hst, hZcard⟩
  have hst' : (q0.pullback es).IsStrebelOn P (L0 ∘ es) := hst0.pullback_diffeomorph es
  have hZeq' : (q0.pullback es).zeroFinset =
      (GluedSurface.vertsFinset D).map es.symm.toEquiv.toEmbedding := by
    rwa [hq_eq]
  let A0 := GluedSurface.gluedCriticalAtlas D hF
  let W : StrebelWitness (q0.pullback es) P (L0 ∘ es) := hst'.nonempty_witness.some
  have hcrit : ((q0.pullback es).zeroFinset : Set (OnePoint ℂ)) ⊆ W.criticalSet := fun _ hz ↦
    W.zero_mem_criticalSet hst'
      ((QuadraticDifferential.mem_zeroFinset_iff hst'.meromorphicAt hst'.order_ne_top).mp hz)
  let A : CriticalAtlas hst' hP_card3 W (q0.pullback es).zeroFinset :=
    (CriticalAtlas.nonempty hst' hP_card3 W (Finset.Subset.refl _) hcrit).some
  let A' : CriticalAtlas hst' hP_card3 W
      ((GluedSurface.vertsFinset D).map es.symm.toEquiv.toEmbedding) :=
    (CriticalAtlas.nonempty hst' hP_card3 W hZeq'.le (hZeq' ▸ hcrit)).some
  have hAA'_aux : ∀ (V : Finset (OnePoint ℂ)) (_hV : V = (q0.pullback es).zeroFinset)
      (A₁ : CriticalAtlas hst' hP_card3 W V),
      PaperLib.RibbonGraph.AreMetricIso A.toRibbonGraph A.edgeLen A₁.toRibbonGraph A₁.edgeLen := by
    rintro V rfl A₁
    exact A.areMetricIso_of_criticalAtlas A₁
  have hAA' :
      PaperLib.RibbonGraph.AreMetricIso A.toRibbonGraph A.edgeLen A'.toRibbonGraph A'.edgeLen :=
    hAA'_aux _ hZeq'.symm A'
  have hA'A0 :
      PaperLib.RibbonGraph.AreMetricIso A'.toRibbonGraph A'.edgeLen A0.toRibbonGraph A0.edgeLen :=
    A0.areMetricIso_pullback es A'
  have hA0G : PaperLib.RibbonGraph.AreMetricIso A0.toRibbonGraph A0.edgeLen
      tetrahedralRibbonGraph (openSimplex3Weight x) :=
    GluedSurface.gluedCriticalAtlas_areMetricIso D hF
  have hiso : PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
      tetrahedralRibbonGraph (openSimplex3Weight x) := by
    rw [← hq_eq]
    exact (sphereCriticalGraph_areMetricIso_atlas A).trans (hAA'.trans (hA'A0.trans hA0G))
  exact ⟨hunit, hiso⟩

private theorem exists_glued_biholomorph_of_tetra_iso {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : IsUnitFourSimpleZeroStrebel q) (x : openSimplex3)
    (hiso : PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
      tetrahedralRibbonGraph (openSimplex3Weight x)) :
    ∃ e : GluedSurface (tetraGluedRibbon x) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ,
      q.pullback e = GluedSurface.gluedStrebelDiff (tetraGluedRibbon x) := by
  obtain ⟨e₁⟩ := exists_biholomorph_gluedSurface_onePoint (tetraGluedRibbon x)
    genus_tetrahedralRibbonGraph
  let D := tetraGluedRibbon x
  have he₁_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e₁ := e₁.contMDiff.mdifferentiable (by simp)
  have he₁s_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e₁.symm := e₁.symm.contMDiff.mdifferentiable (by simp)
  let q₁ : QuadraticDifferential (OnePoint ℂ) := (GluedSurface.gluedStrebelDiff D).pullback e₁.symm
  have hq₁_pb : q₁.pullback e₁ = GluedSurface.gluedStrebelDiff D := by
    change ((GluedSurface.gluedStrebelDiff D).pullback e₁.symm).pullback e₁ = _
    rw [← (GluedSurface.gluedStrebelDiff D).pullback_comp he₁_md he₁s_md,
      show (⇑e₁.symm ∘ ⇑e₁) = id from funext e₁.symm_apply_apply,
      QuadraticDifferential.pullback_id]
  obtain ⟨hq₁, hiso₁⟩ := isUnitFourSimpleZeroStrebel_of_pullback_tetra x e₁ hq₁_pb
  obtain ⟨P, hPcard, hst, _⟩ := hq
  obtain ⟨P₁, hP₁card, hst₁, _⟩ := hq₁
  have hmob : q.IsMobiusEquiv q₁ :=
    (sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv q q₁ P P₁ (fun _ ↦ 1) (fun _ ↦ 1)
      (by omega) hst (by omega) hst₁).mp (hiso.trans hiso₁.symm)
  obtain ⟨g, hg⟩ := hmob
  refine ⟨e₁.trans (mobiusDiffeomorph g), ?_⟩
  have hg_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (mobiusDiffeomorph g) :=
    (mobiusDiffeomorph g).contMDiff.mdifferentiable (by simp)
  change q.pullback ((mobiusDiffeomorph g) ∘ e₁) = GluedSurface.gluedStrebelDiff D
  rw [q.pullback_comp he₁_md hg_md, ← hg, hq₁_pb]

private theorem isStrebelOn_fourPoleSet_of_isUnitFourSimpleZeroStrebel {w μ : ℂ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hq : IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff w μ)) :
    (fourPoleQuadDiff w μ).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1) := by
  obtain ⟨P, _, hst, _⟩ := hq
  have hPeq : P = fourPoleSet w := by
    ext p
    rw [← hst.poleFinset_eq,
      QuadraticDifferential.mem_poleFinset_iff hst.meromorphicAt hst.order_ne_top]
    constructor
    · intro hlt
      by_contra hnot
      exact not_lt.mpr (holomorphicAt_fourPoleQuadDiff_of_notMem w μ hnot).order_nonneg hlt
    · intro hp
      rw [(isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp).2.2.1]; decide
  rwa [hPeq] at hst

private theorem separable_fourPoleNumerator_of_isUnitFourSimpleZeroStrebel {w μ : ℂ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hq : IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff w μ)) :
    (fourPoleNumerator w μ).Separable := by
  classical
  let q := fourPoleQuadDiff w μ
  let P := fourPoleNumerator w μ
  have hP_ne0 : P ≠ 0 := (monic_fourPoleNumerator w μ).ne_zero
  obtain ⟨S, _, hst, hZcard⟩ := hq
  have hZset : (q.zeroFinset : Set (OnePoint ℂ)) =
      {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z} := by
    ext z
    dsimp only [q]
    simp [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top]
  have hZfin : q.zeroFinset.card = 4 := by rw [← Set.ncard_coe_finset, hZset]; exact hZcard
  have hsub : q.zeroFinset ⊆ P.roots.toFinset.image ((↑) : ℂ → OnePoint ℂ) := by
    intro y hy
    have hy_pos : (0 : WithTop ℤ) < q.order y :=
      (QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top).mp hy
    have hy_not_pole : y ∉ fourPoleSet w := fun hp ↦ by
      rw [(isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp).2.2.1] at hy_pos
      exact absurd hy_pos (by decide)
    cases y using OnePoint.rec with
    | infty => exact absurd (by simp : (∞ : OnePoint ℂ) ∈ fourPoleSet w) hy_not_pole
    | coe z =>
      rw [order_fourPoleQuadDiff_coe_of_notMem w μ hy_not_pole] at hy_pos
      have hpos_nat : 0 < P.rootMultiplicity z := by
        have hpos_int : (0 : ℤ) < (P.rootMultiplicity z : ℤ) := WithTop.coe_lt_coe.mp hy_pos
        exact_mod_cast hpos_int
      have hroot : z ∈ P.roots :=
        (Polynomial.mem_roots hP_ne0).mpr ((Polynomial.rootMultiplicity_pos hP_ne0).mp hpos_nat)
      exact Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr hroot, rfl⟩
  have h1 : 4 ≤ P.roots.toFinset.card :=
    hZfin ▸ (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have h3 : P.roots.card ≤ 4 :=
    (Polynomial.card_roots' P).trans_eq (natDegree_fourPoleNumerator w μ)
  have hnodup : P.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  exact (Polynomial.nodup_roots_iff_of_splits hP_ne0 (IsAlgClosed.splits P)).mp hnodup

private theorem exists_openSimplex3_of_isUnitFourSimpleZeroStrebel
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitFourSimpleZeroStrebel q) :
    ∃ x : openSimplex3,
      PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
        tetrahedralRibbonGraph (openSimplex3Weight x) := by
  classical
  have ⟨P, hPcard, hst, hZcard⟩ := hq
  obtain ⟨hconn, _, hmet, ⟨vZero, hvdeg⟩, ⟨fPole, hfperim⟩⟩ :=
    sphereCriticalGraph_spec q P (fun _ ↦ 1) (by omega) hst
  have hZset : (q.zeroFinset : Set (OnePoint ℂ)) =
      {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z} := by
    ext z; simp [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top]
  have hV : (sphereCriticalGraph q).vertexCount = 4 := by
    rw [PaperLib.RibbonGraph.vertexCount_def, Fintype.card_congr vZero, Fintype.card_coe,
      ← Set.ncard_coe_finset, hZset, hZcard]
  have htriv : (sphereCriticalGraph q).IsTrivalent := by
    rw [PaperLib.RibbonGraph.isTrivalent_iff]
    intro v
    have hv := hvdeg v
    have hzpos : (0 : WithTop ℤ) < q.order (vZero v).1 :=
      (QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top).mp (vZero v).2
    rw [hq.order_eq_one hzpos] at hv
    have h3 : (((sphereCriticalGraph q).vertexDegree v : ℤ) : WithTop ℤ) =
        ((3 : ℤ) : WithTop ℤ) := hv.trans (by decide)
    exact_mod_cast WithTop.coe_injective h3
  have hF : (sphereCriticalGraph q).faceCount = 4 := by
    rw [PaperLib.RibbonGraph.faceCount_def, Fintype.card_congr fPole, Fintype.card_coe, hPcard]
  obtain ⟨a, b, c, ha, hb, hc, habc, hiso⟩ :=
    PaperLib.RibbonGraph.exists_tetrahedral_iso_of_deg_three hconn hV htriv hF hmet hfperim
  refine ⟨⟨![a, b, c], fun i ↦ by fin_cases i <;> assumption, habc⟩, ?_⟩
  rw [openSimplex3Weight_def]
  exact hiso.symm

end Helpers

section ModuliBijection

private def moduliToSimplexOnRep (p : LegendreFourSimpleZeroStrebel) : OpenSimplex3Mod3 :=
  Quotient.mk openSimplex3Mod3Setoid
    (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel p.isUnitFourSimpleZero).choose

private theorem moduliToSimplexOnRep_eq_iff (p : LegendreFourSimpleZeroStrebel) (x : openSimplex3) :
    moduliToSimplexOnRep p = Quotient.mk openSimplex3Mod3Setoid x ↔
      PaperLib.RibbonGraph.AreMetricIso
        (sphereCriticalGraph (fourPoleQuadDiff p.w p.μ))
        (sphereCriticalLength (fourPoleQuadDiff p.w p.μ))
        tetrahedralRibbonGraph (openSimplex3Weight x) := by
  let x₀ := (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel p.isUnitFourSimpleZero).choose
  have hx₀ : PaperLib.RibbonGraph.AreMetricIso
      (sphereCriticalGraph (fourPoleQuadDiff p.w p.μ))
      (sphereCriticalLength (fourPoleQuadDiff p.w p.μ))
      tetrahedralRibbonGraph (openSimplex3Weight x₀) :=
    (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel p.isUnitFourSimpleZero).choose_spec
  change Quotient.mk openSimplex3Mod3Setoid x₀ = Quotient.mk openSimplex3Mod3Setoid x ↔ _
  rw [← areMetricIso_openSimplex3Weight_iff]
  exact ⟨fun h ↦ hx₀.trans h, fun h ↦ hx₀.symm.trans h⟩

private theorem moduliToSimplexOnRep_respects (p₁ p₂ : LegendreFourSimpleZeroStrebel)
    (h : legendreFourSimpleZeroSetoid.r p₁ p₂) :
    moduliToSimplexOnRep p₁ = moduliToSimplexOnRep p₂ := by
  let x₁ := (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel p₁.isUnitFourSimpleZero).choose
  let x₂ := (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel p₂.isUnitFourSimpleZero).choose
  have hx₁ :=
    (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel p₁.isUnitFourSimpleZero).choose_spec
  have hx₂ :=
    (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel p₂.isUnitFourSimpleZero).choose_spec
  obtain ⟨P₁, hP₁, hst₁, _⟩ := p₁.isUnitFourSimpleZero
  obtain ⟨P₂, hP₂, hst₂, _⟩ := p₂.isUnitFourSimpleZero
  have h12 : PaperLib.RibbonGraph.AreMetricIso
      (sphereCriticalGraph (fourPoleQuadDiff p₁.w p₁.μ))
      (sphereCriticalLength (fourPoleQuadDiff p₁.w p₁.μ))
      (sphereCriticalGraph (fourPoleQuadDiff p₂.w p₂.μ))
      (sphereCriticalLength (fourPoleQuadDiff p₂.w p₂.μ)) :=
    (sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv _ _ P₁ P₂ (fun _ ↦ 1) (fun _ ↦ 1)
      (by omega) hst₁ (by omega) hst₂).mpr h
  exact (areMetricIso_openSimplex3Weight_iff x₁ x₂).mp ((hx₁.symm.trans h12).trans hx₂)

private theorem gluedStrebelDiff_pullback_symm_pullback (x : openSimplex3)
    (e : GluedSurface (tetraGluedRibbon x) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :
    ((GluedSurface.gluedStrebelDiff (tetraGluedRibbon x)).pullback e.symm).pullback e =
      GluedSurface.gluedStrebelDiff (tetraGluedRibbon x) := by
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  rw [← (GluedSurface.gluedStrebelDiff _).pullback_comp he_md hes_md,
    show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply, QuadraticDifferential.pullback_id]

private def simplexToModuliOnRep (x : openSimplex3) : StrebelFourSimpleZeroModuli :=
  let e := (exists_biholomorph_gluedSurface_onePoint (tetraGluedRibbon x)
    genus_tetrahedralRibbonGraph).some
  let q := (GluedSurface.gluedStrebelDiff (tetraGluedRibbon x)).pullback e.symm
  StrebelFourSimpleZeroModuli.ofQuadDiff
    ⟨q, (isUnitFourSimpleZeroStrebel_of_pullback_tetra x e
      (gluedStrebelDiff_pullback_symm_pullback x e)).1⟩

private theorem simplexToModuliOnRep_eq_ofQuadDiff (x : openSimplex3)
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitFourSimpleZeroStrebel q)
    (hiso : PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
      tetrahedralRibbonGraph (openSimplex3Weight x)) :
    simplexToModuliOnRep x = StrebelFourSimpleZeroModuli.ofQuadDiff ⟨q, hq⟩ := by
  let e := (exists_biholomorph_gluedSurface_onePoint (tetraGluedRibbon x)
    genus_tetrahedralRibbonGraph).some
  let q₁ := (GluedSurface.gluedStrebelDiff (tetraGluedRibbon x)).pullback e.symm
  obtain ⟨hq₁, hiso₁⟩ := isUnitFourSimpleZeroStrebel_of_pullback_tetra x e
    (gluedStrebelDiff_pullback_symm_pullback x e)
  obtain ⟨P₁, hP₁, hst₁, _⟩ := hq₁
  have ⟨P, hP, hst, _⟩ := hq
  change StrebelFourSimpleZeroModuli.ofQuadDiff ⟨q₁, _⟩ =
    StrebelFourSimpleZeroModuli.ofQuadDiff ⟨q, hq⟩
  rw [StrebelFourSimpleZeroModuli.ofQuadDiff_eq_iff]
  exact (sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv q₁ q P₁ P (fun _ ↦ 1) (fun _ ↦ 1)
    (by omega) hst₁ (by omega) hst).mp (hiso₁.trans hiso.symm)

private theorem simplexToModuliOnRep_respects (x y : openSimplex3)
    (h : openSimplex3Mod3Setoid.r x y) :
    simplexToModuliOnRep x = simplexToModuliOnRep y := by
  have hxy : PaperLib.RibbonGraph.AreMetricIso tetrahedralRibbonGraph (openSimplex3Weight x)
      tetrahedralRibbonGraph (openSimplex3Weight y) :=
    (areMetricIso_openSimplex3Weight_iff x y).mpr (Quotient.sound h)
  let e := (exists_biholomorph_gluedSurface_onePoint (tetraGluedRibbon y)
    genus_tetrahedralRibbonGraph).some
  obtain ⟨hqy, hisoy⟩ := isUnitFourSimpleZeroStrebel_of_pullback_tetra y e
    (gluedStrebelDiff_pullback_symm_pullback y e)
  exact (simplexToModuliOnRep_eq_ofQuadDiff x hqy (hisoy.trans hxy.symm)).trans
    (simplexToModuliOnRep_eq_ofQuadDiff y hqy hisoy).symm

private def tetrahedralModuliEquiv : StrebelFourSimpleZeroModuli ≃ OpenSimplex3Mod3 where
  toFun := Quotient.lift moduliToSimplexOnRep moduliToSimplexOnRep_respects
  invFun := Quotient.lift simplexToModuliOnRep simplexToModuliOnRep_respects
  left_inv := by
    intro m
    obtain ⟨p, rfl⟩ := Quotient.exists_rep m
    let x := (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel p.isUnitFourSimpleZero).choose
    have hx :=
      (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel p.isUnitFourSimpleZero).choose_spec
    change simplexToModuliOnRep x = StrebelFourSimpleZeroModuli.mk p
    rw [simplexToModuliOnRep_eq_ofQuadDiff x p.isUnitFourSimpleZero hx,
      StrebelFourSimpleZeroModuli.ofQuadDiff_fourPoleQuadDiff]
  right_inv := by
    intro u
    obtain ⟨x, rfl⟩ := Quotient.exists_rep u
    let e := (exists_biholomorph_gluedSurface_onePoint (tetraGluedRibbon x)
      genus_tetrahedralRibbonGraph).some
    obtain ⟨hq, hiso⟩ := isUnitFourSimpleZeroStrebel_of_pullback_tetra x e
      (gluedStrebelDiff_pullback_symm_pullback x e)
    obtain ⟨p, hp⟩ := exists_legendre_of_isUnitFourSimpleZeroStrebel hq
    have hinv : simplexToModuliOnRep x = Quotient.mk legendreFourSimpleZeroSetoid p := by
      rw [simplexToModuliOnRep_eq_ofQuadDiff x hq hiso,
        ← StrebelFourSimpleZeroModuli.mk_def,
        ← StrebelFourSimpleZeroModuli.ofQuadDiff_fourPoleQuadDiff p,
        StrebelFourSimpleZeroModuli.ofQuadDiff_eq_iff]
      exact hp
    change Quotient.lift moduliToSimplexOnRep moduliToSimplexOnRep_respects
      (simplexToModuliOnRep x) = Quotient.mk openSimplex3Mod3Setoid x
    rw [hinv, Quotient.lift_mk, moduliToSimplexOnRep_eq_iff]
    obtain ⟨P₁, hP₁, hst₁, _⟩ := p.isUnitFourSimpleZero
    obtain ⟨P, hP, hst, _⟩ := hq
    have h12 := (sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv _ _ P₁ P
      (fun _ ↦ 1) (fun _ ↦ 1) (by omega) hst₁ (by omega) hst).mpr hp.symm
    exact h12.trans hiso

private theorem tetrahedralModuliEquiv_ofQuadDiff_eq_iff
    (q : QuadraticDifferential (OnePoint ℂ)) (hq : IsUnitFourSimpleZeroStrebel q)
    (x : openSimplex3) :
    tetrahedralModuliEquiv (StrebelFourSimpleZeroModuli.ofQuadDiff ⟨q, hq⟩) =
      Quotient.mk openSimplex3Mod3Setoid x ↔
      PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
        tetrahedralRibbonGraph (openSimplex3Weight x) := by
  obtain ⟨p, hp⟩ := exists_legendre_of_isUnitFourSimpleZeroStrebel hq
  have hof : StrebelFourSimpleZeroModuli.ofQuadDiff ⟨q, hq⟩ =
      Quotient.mk legendreFourSimpleZeroSetoid p := by
    rw [← StrebelFourSimpleZeroModuli.mk_def,
      ← StrebelFourSimpleZeroModuli.ofQuadDiff_fourPoleQuadDiff p,
      StrebelFourSimpleZeroModuli.ofQuadDiff_eq_iff]
    exact hp
  rw [hof]
  change moduliToSimplexOnRep p = Quotient.mk openSimplex3Mod3Setoid x ↔ _
  rw [moduliToSimplexOnRep_eq_iff]
  obtain ⟨P₁, hP₁, hst₁, _⟩ := p.isUnitFourSimpleZero
  obtain ⟨P, hP, hst, _⟩ := hq
  have h12 := (sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv _ q P₁ P
    (fun _ ↦ 1) (fun _ ↦ 1) (by omega) hst₁ (by omega) hst).mpr hp.symm
  exact ⟨fun h ↦ h12.symm.trans h, fun h ↦ h12.trans h⟩

end ModuliBijection

section Continuity

private theorem continuous_tetrahedralModuliEquiv : Continuous tetrahedralModuliEquiv := by
  refine continuous_quot_lift _ ?_
  rw [continuous_iff_seqContinuous]
  intro p p₀ hp
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let K : Set (Fin 3 → ℝ) := {v | (∀ i : Fin 3, 0 ≤ v i) ∧ v 0 + v 1 + v 2 = 1}
  have hK_compact : IsCompact K := by
    have hK_sub : K ⊆ Set.pi Set.univ fun (_ : Fin 3) ↦ Set.Icc (0 : ℝ) 1 := by
      intro v hv i _
      refine ⟨hv.1 i, ?_⟩
      have h0 := hv.1 0; have h1 := hv.1 1; have h2 := hv.1 2; have hs := hv.2
      fin_cases i
      · change v 0 ≤ 1; linarith
      · change v 1 ≤ 1; linarith
      · change v 2 ≤ 1; linarith
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {v : Fin 3 → ℝ | ∀ i : Fin 3, 0 ≤ v i} := by
        simpa [Set.ofPred_forall] using
          isClosed_iInter fun i : Fin 3 ↦ isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {v : Fin 3 → ℝ | v 0 + v 1 + v 2 = 1} :=
        isClosed_eq
          (((continuous_apply (0 : Fin 3)).add (continuous_apply (1 : Fin 3))).add
            (continuous_apply (2 : Fin 3)))
          continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let x : ℕ → openSimplex3 :=
    fun n ↦ (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel
      (p (ns n)).isUnitFourSimpleZero).choose
  have hx_iso : ∀ n, PaperLib.RibbonGraph.AreMetricIso
      (sphereCriticalGraph (fourPoleQuadDiff (p (ns n)).w (p (ns n)).μ))
      (sphereCriticalLength (fourPoleQuadDiff (p (ns n)).w (p (ns n)).μ))
      tetrahedralRibbonGraph (openSimplex3Weight (x n)) :=
    fun n ↦ (exists_openSimplex3_of_isUnitFourSimpleZeroStrebel
      (p (ns n)).isUnitFourSimpleZero).choose_spec
  have hx_mem : ∀ n, (x n).1 ∈ K := fun n ↦ ⟨fun i ↦ ((x n).2.1 i).le, (x n).2.2⟩
  obtain ⟨y₀, hy₀_mem, ms, hms_mono, hy₀_tend⟩ := hK_compact.tendsto_subseq hx_mem
  have hsub_p : Filter.Tendsto (fun n ↦ (p (ns (ms n))).toProd) Filter.atTop (𝓝 p₀.toProd) := by
    have hval : Continuous LegendreFourSimpleZeroStrebel.toProd :=
      isInducing_toProd_legendre.continuous
    exact (hval.continuousAt.tendsto.comp hp).comp (hns.comp hms_mono.tendsto_atTop)
  have hw_tend : Filter.Tendsto (fun n ↦ (p (ns (ms n))).w) Filter.atTop (𝓝 p₀.w) :=
    continuous_fst.continuousAt.tendsto.comp hsub_p
  have hμ_tend : Filter.Tendsto (fun n ↦ (p (ns (ms n))).μ) Filter.atTop (𝓝 p₀.μ) :=
    continuous_snd.continuousAt.tendsto.comp hsub_p
  choose e he using fun n ↦
    exists_glued_biholomorph_of_tetra_iso (p (ns (ms n))).isUnitFourSimpleZero (x (ms n))
      (hx_iso (ms n))
  have hsep : (fourPoleNumerator p₀.w p₀.μ).Separable :=
    separable_fourPoleNumerator_of_isUnitFourSimpleZeroStrebel p₀.w_ne_zero p₀.w_ne_one
      p₀.isUnitFourSimpleZero
  have hy₀_pos : ∀ i : Fin 3, 0 < y₀ i :=
    pos_limit_edge_of_tendsto_legendre hy₀_tend (fun n ↦ (p (ns (ms n))).w_ne_zero)
      (fun n ↦ (p (ns (ms n))).w_ne_one) p₀.w_ne_zero p₀.w_ne_one hsep hw_tend hμ_tend e he
  let y₀' : openSimplex3 := ⟨y₀, hy₀_pos, hy₀_mem.2⟩
  obtain ⟨e₀, he₀⟩ := exists_biholomorph_gluedSurface_of_tendsto (x₀ := y₀') hy₀_tend
    (fun n ↦ (p (ns (ms n))).w_ne_zero) (fun n ↦ (p (ns (ms n))).w_ne_one)
    p₀.w_ne_zero p₀.w_ne_one hw_tend hμ_tend e he
  have hlim_eq : moduliToSimplexOnRep p₀ = Quotient.mk openSimplex3Mod3Setoid y₀' :=
    (moduliToSimplexOnRep_eq_iff p₀ y₀').mpr
      (isUnitFourSimpleZeroStrebel_of_pullback_tetra y₀' e₀ he₀).2
  refine ⟨ms, ?_⟩
  rw [hlim_eq]
  have hx_tend : Filter.Tendsto (fun n ↦ x (ms n)) Filter.atTop (𝓝 y₀') :=
    tendsto_subtype_rng.mpr hy₀_tend
  exact continuous_quot_mk.continuousAt.tendsto.comp hx_tend

private theorem continuous_tetrahedralModuliEquiv_symm :
    Continuous tetrahedralModuliEquiv.symm := by
  refine continuous_quot_lift _ ?_
  rw [continuous_iff_seqContinuous]
  intro x x₀ hx
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let x' : ℕ → openSimplex3 := fun n ↦ x (ns n)
  have hx' : Filter.Tendsto (fun n ↦ (x' n).1) Filter.atTop (𝓝 x₀.1) :=
    (continuous_subtype_val.continuousAt.tendsto.comp hx).comp hns
  have hex_rep : ∀ n, ∃ (w μ : ℂ) (e : GluedSurface (tetraGluedRibbon (x' n)) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ),
      𝓘(ℂ)⟯ OnePoint ℂ) (hq : IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff w μ)),
      w ≠ 0 ∧ w ≠ 1 ∧ ‖w‖ ≤ 1 ∧ 1 / 2 ≤ ‖w - 1‖ ∧
      (fourPoleQuadDiff w μ).pullback e = GluedSurface.gluedStrebelDiff (tetraGluedRibbon (x' n)) ∧
      simplexToModuliOnRep (x' n) =
        StrebelFourSimpleZeroModuli.ofQuadDiff ⟨fourPoleQuadDiff w μ, hq⟩ := by
    intro n
    let e₁ := (exists_biholomorph_gluedSurface_onePoint (tetraGluedRibbon (x' n))
      genus_tetrahedralRibbonGraph).some
    let q₁ := (GluedSurface.gluedStrebelDiff (tetraGluedRibbon (x' n))).pullback e₁.symm
    obtain ⟨hq₁, hiso₁⟩ := isUnitFourSimpleZeroStrebel_of_pullback_tetra (x' n) e₁
      (gluedStrebelDiff_pullback_symm_pullback (x' n) e₁)
    obtain ⟨p, hp⟩ := exists_legendre_of_isUnitFourSimpleZeroStrebel hq₁
    obtain ⟨w, μ, hw0, hw1, hw_le, hw1_ge, hmob⟩ :=
      exists_s3_normalized_rep p.w_ne_zero p.w_ne_one
    have hq₁_mob : q₁.IsMobiusEquiv (fourPoleQuadDiff w μ) := hp.trans hmob
    have ⟨g, hg⟩ := hq₁_mob
    have hq_unit : IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff w μ) :=
      hg ▸ hq₁.pullback_mobiusDiffeomorph g
    obtain ⟨P₁, hP₁, hst₁, _⟩ := hq₁
    have ⟨P, hP, hst, _⟩ := hq_unit
    have hiso : PaperLib.RibbonGraph.AreMetricIso
        (sphereCriticalGraph (fourPoleQuadDiff w μ))
        (sphereCriticalLength (fourPoleQuadDiff w μ))
        tetrahedralRibbonGraph (openSimplex3Weight (x' n)) :=
      ((sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv _ q₁ P P₁ (fun _ ↦ 1) (fun _ ↦ 1)
        (by omega) hst (by omega) hst₁).mpr hq₁_mob.symm).trans hiso₁
    obtain ⟨e, he⟩ := exists_glued_biholomorph_of_tetra_iso hq_unit (x' n) hiso
    exact ⟨w, μ, e, hq_unit, hw0, hw1, hw_le, hw1_ge, he,
      simplexToModuliOnRep_eq_ofQuadDiff (x' n) hq_unit hiso⟩
  choose w μ e hq_unit hw0 hw1 hw_le hw1_ge he hmod_eq using hex_rep
  have hμ_le : ∀ n, ‖μ n‖ ≤ 1000000 := fun n ↦
    norm_mu_le_of_isStrebelOn (hw_le n)
      (isStrebelOn_fourPoleSet_of_isUnitFourSimpleZeroStrebel (hw0 n) (hw1 n) (hq_unit n))
  let r₀ : ℝ := (tetraGluedRibbon x₀).flatRad / 2
  have hr₀_pos : 0 < r₀ := half_pos (tetraGluedRibbon x₀).flatRad_pos
  have hflat_ev : ∀ᶠ n in Filter.atTop, r₀ ≤ (tetraGluedRibbon (x' n)).flatRad := by
    have hall : ∀ᶠ n in Filter.atTop, ∀ ed : tetrahedralRibbonGraph.Edge,
        4 * r₀ < (tetraGluedRibbon (x' n)).w ed := by
      rw [Filter.eventually_all]
      intro ed
      have hlt : 4 * r₀ < (tetraGluedRibbon x₀).w ed := by
        have h4 := (tetraGluedRibbon x₀).four_mul_flatRad_le ed
        dsimp only [r₀]
        linarith [(tetraGluedRibbon x₀).flatRad_pos]
      exact (tendsto_tetra_w hx' ed).eventually (lt_mem_nhds hlt)
    filter_upwards [hall] with n hn
    change r₀ ≤ (Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (tetraGluedRibbon (x' n)).nonemptyEdge)
      (tetraGluedRibbon (x' n)).w) / 4
    have hinf : 4 * r₀ < Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (tetraGluedRibbon (x' n)).nonemptyEdge)
        (tetraGluedRibbon (x' n)).w := (Finset.lt_inf'_iff _).mpr fun ed _ ↦ hn ed
    linarith
  let c₀ : ℝ := min (r₀ / 4) (Real.log (3 / 2) / (2 * Real.pi))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity)
    (div_pos (Real.log_pos (by norm_num)) (by positivity))
  let lb : ℝ := min (1 / 4 : ℝ) ((1 / 4 : ℝ) * Real.exp (-(4 : ℝ) * Real.log 2 / c₀ ^ 2))
  have hlb_pos : 0 < lb := lt_min (by norm_num) (by positivity)
  have hw_lb_ev : ∀ᶠ n in Filter.atTop, lb ≤ ‖w n‖ := by
    filter_upwards [hflat_ev] with n hn
    have hbd := norm_w_ge_of_min_edge_len (tetraGluedRibbon (x' n))
      (tetraGluedRibbon_facePerim (x' n)) (hw0 n) (hw1 n) (e n) (he n)
    rw [tetraGluedRibbon_G, faceCount_tetrahedralRibbonGraph] at hbd
    have hcn_ge : c₀ ≤ min ((tetraGluedRibbon (x' n)).flatRad / 4)
        (Real.log (3 / 2) / (2 * Real.pi)) :=
      min_le_min (by linarith) le_rfl
    have hsq_le : c₀ ^ 2 ≤
        (min ((tetraGluedRibbon (x' n)).flatRad / 4) (Real.log (3 / 2) / (2 * Real.pi))) ^ 2 :=
      pow_le_pow_left₀ hc₀_pos.le hcn_ge 2
    have hlog2 : 0 ≤ (4 : ℝ) * Real.log 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have hexp_le : -(4 : ℝ) * Real.log 2 / c₀ ^ 2 ≤
        -(4 : ℝ) * Real.log 2 /
          (min ((tetraGluedRibbon (x' n)).flatRad / 4) (Real.log (3 / 2) / (2 * Real.pi))) ^ 2 := by
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hlog2 (pow_pos hc₀_pos 2) hsq_le
    refine (min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hexp_le) (by norm_num))).trans ?_
    simpa [Nat.cast_ofNat] using hbd
  let B : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1000000
  have hB_compact : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hmem_B : ∀ n, (w n, μ n) ∈ B := fun n ↦
    ⟨mem_closedBall_zero_iff.mpr (hw_le n), mem_closedBall_zero_iff.mpr (hμ_le n)⟩
  obtain ⟨⟨w₀, μ₀⟩, _, ms, hms_mono, hpair_tend⟩ := hB_compact.tendsto_subseq hmem_B
  have hw_tend : Filter.Tendsto (fun n ↦ w (ms n)) Filter.atTop (𝓝 w₀) :=
    continuous_fst.continuousAt.tendsto.comp hpair_tend
  have hμ_tend : Filter.Tendsto (fun n ↦ μ (ms n)) Filter.atTop (𝓝 μ₀) :=
    continuous_snd.continuousAt.tendsto.comp hpair_tend
  have hw₀0 : w₀ ≠ 0 := by
    have hge : lb ≤ ‖w₀‖ := ge_of_tendsto hw_tend.norm (hms_mono.tendsto_atTop.eventually hw_lb_ev)
    exact norm_pos_iff.mp (hlb_pos.trans_le hge)
  have hw₀1 : w₀ ≠ 1 := by
    have hge : (1 / 2 : ℝ) ≤ ‖w₀ - 1‖ := ge_of_tendsto (hw_tend.sub tendsto_const_nhds).norm
      (Filter.Eventually.of_forall fun n ↦ hw1_ge (ms n))
    exact sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
  obtain ⟨e₀, he₀⟩ := exists_biholomorph_gluedSurface_of_tendsto
    (hx'.comp hms_mono.tendsto_atTop) (fun n ↦ hw0 (ms n)) (fun n ↦ hw1 (ms n))
    hw₀0 hw₀1 hw_tend hμ_tend (fun n ↦ e (ms n)) (fun n ↦ he (ms n))
  obtain ⟨hq₀, hiso₀⟩ := isUnitFourSimpleZeroStrebel_of_pullback_tetra x₀ e₀ he₀
  let p₀ : LegendreFourSimpleZeroStrebel := ⟨w₀, μ₀, hw₀0, hw₀1, hq₀⟩
  let pseq : ℕ → LegendreFourSimpleZeroStrebel :=
    fun n ↦ ⟨w (ms n), μ (ms n), hw0 (ms n), hw1 (ms n), hq_unit (ms n)⟩
  have hp_tend : Filter.Tendsto pseq Filter.atTop (𝓝 p₀) :=
    tendsto_legendreFourSimpleZeroStrebel_iff.mpr hpair_tend
  have hlim_eq : simplexToModuliOnRep x₀ = StrebelFourSimpleZeroModuli.mk p₀ :=
    (simplexToModuliOnRep_eq_ofQuadDiff x₀ hq₀ hiso₀).trans
      (StrebelFourSimpleZeroModuli.ofQuadDiff_fourPoleQuadDiff p₀)
  have hseq_eq : ∀ n, simplexToModuliOnRep (x' (ms n)) = StrebelFourSimpleZeroModuli.mk (pseq n) :=
    fun n ↦ (hmod_eq (ms n)).trans
      (StrebelFourSimpleZeroModuli.ofQuadDiff_fourPoleQuadDiff (pseq n))
  refine ⟨ms, ?_⟩
  rw [hlim_eq]
  have hcont_mk : Filter.Tendsto (fun n ↦ StrebelFourSimpleZeroModuli.mk (pseq n))
      Filter.atTop (𝓝 (StrebelFourSimpleZeroModuli.mk p₀)) :=
    continuous_quot_mk.continuousAt.tendsto.comp hp_tend
  exact hcont_mk.congr fun n ↦ (hseq_eq n).symm

end Continuity

section PublicAPI

/-- The canonical homeomorphism `StrebelFourSimpleZeroModuli ≃ₜ OpenSimplex3Mod3` associating to
each Möbius class of unit-residue four-simple-zero Strebel differentials on `OnePoint ℂ` the
cyclic-shift class of its tetrahedral critical metric ribbon graph edge lengths. -/
def strebelFourSimpleZeroHomeomorph : StrebelFourSimpleZeroModuli ≃ₜ OpenSimplex3Mod3 where
  toEquiv := tetrahedralModuliEquiv
  continuous_toFun := continuous_tetrahedralModuliEquiv
  continuous_invFun := continuous_tetrahedralModuliEquiv_symm

/-- Exact metric-isomorphism characterization of `strebelFourSimpleZeroHomeomorph`: a unit-residue
four-simple-zero Strebel differential `q` maps to the class of `x : openSimplex3` iff its critical
metric ribbon graph is metric-isomorphic to `(tetrahedralRibbonGraph, openSimplex3Weight x)`. -/
@[simp] theorem strebelFourSimpleZeroHomeomorph_ofQuadDiff_eq_iff
    (q : QuadraticDifferential (OnePoint ℂ)) (hq : IsUnitFourSimpleZeroStrebel q)
    (x : openSimplex3) :
    strebelFourSimpleZeroHomeomorph (StrebelFourSimpleZeroModuli.ofQuadDiff ⟨q, hq⟩) =
      Quotient.mk openSimplex3Mod3Setoid x ↔
      PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
        tetrahedralRibbonGraph (openSimplex3Weight x) :=
  tetrahedralModuliEquiv_ofQuadDiff_eq_iff q hq x

end PublicAPI

end TauCeti.RiemannSurface
