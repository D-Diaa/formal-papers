module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.Lines
public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.LocalLogForm
public import PaperLib.Analysis.Complex.UnipotentMonodromy

import all PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.Lines

import PaperLib.Analysis.SeveralComplexVariables.GleasonProblem
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Logarithmic One-Forms, Poincaré Residues, and Period Nondegeneracy on Complex Del Pezzo Surfaces

Global closed holomorphic `1`-forms on $Y_r = X_r \setminus L_r$ ($3 \le r \le 8$) with
logarithmic poles along all geometric $(-1)$-lines $L(\ell)$ ($\ell \in \mathcal{E}(r)$), adapted
polydisc charts along $L(\ell)^{\circ}$, overlap residue invariance via Gleason's problem on
polydiscs, the $\mathbb{C}$-linear Poincaré residue isomorphism and its integral lattice, Weyl
equivariance, residue injectivity by Liouville vanishing on projective lines, and period
nondegeneracy on piecewise-$C^1$ loops.

## Main declarations

* `AlgebraicGeometry.AdaptedLineChart`, `AlgebraicGeometry.AdaptedLineChart.restrictPunctured`,
  `AlgebraicGeometry.AdaptedLineChart.shrink`, `AlgebraicGeometry.AdaptedLineChart.shift`,
  `AlgebraicGeometry.AdaptedLineChart.transport`, `AlgebraicGeometry.exists_adaptedLineChart`:
  adapted holomorphic polydisc charts along the smooth loci $L(\ell)^{\circ}$.
* `AlgebraicGeometry.adaptedLineChart_transfer_of_mem_inter`,
  `AlgebraicGeometry.adaptedLineChart_residue_eq_of_mem_inter`:
  chart transfer and overlap residue invariance via Gleason division.
* `AlgebraicGeometry.HasLogarithmicPolesAlongLines`, `AlgebraicGeometry.DelPezzoLogFormSpace`,
  `AlgebraicGeometry.delPezzoPoincareResidue`,
  `AlgebraicGeometry.delPezzoPoincareResidue_eq_of_adaptedLineChart`,
  `AlgebraicGeometry.delPezzoIntegralLogFormSpace`,
  `AlgebraicGeometry.delPezzoPoincareResidueInt`,
  `AlgebraicGeometry.pullback_weylWordLineComplementEquiv_mem_delPezzoLogFormSpace`,
  `AlgebraicGeometry.delPezzoPoincareResidue_pullback_weylWordLineComplementEquiv`:
  logarithmic `1`-forms on $Y_r$, Poincaré residues, integral lattice, and Weyl equivariance.
* `AlgebraicGeometry.delPezzoPoincareResidue_injective`,
  `AlgebraicGeometry.delPezzoPoincareResidueInt_injective`,
  `AlgebraicGeometry.periodNondegenerate_delPezzoLogFormSpace`:
  injectivity of the Poincaré residue map and period nondegeneracy on $Y_r$.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold OnePoint LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ²" => Fin 2 → ℂ
local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)
local notation "𝓘₂" => 𝓘(ℂ, Fin 2 → ℂ)

/-! ### 1. Adapted Polydisc Charts on `L(ℓ)°` -/

section AdaptedCharts

/-- An adapted holomorphic polydisc chart `ψ : D(0, ε)² → X_r` centered at `x ∈ L(ℓ)°`:
`ψ` is a holomorphic open embedding and local biholomorphism with `ψ(0, 0) = x`,
`ψ⁻¹(L(ℓ)) = {z₀ = 0}`, and `ψ⁻¹(Y_r) = {z₀ ≠ 0}`. -/
structure AdaptedLineChart {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (ℓ : ℤ × (Fin r → ℤ))
    (x : ComplexPlaneBlowup pts) where
  /-- Radius `ε > 0` of the polydisc chart. -/
  ε : ℝ
  /-- Strict positivity of the polydisc radius `ε`. -/
  hε : 0 < ε
  /-- Holomorphic embedding from `Complex.polydiscOpens ε` to `ComplexPlaneBlowup pts`. -/
  toFun : Complex.polydiscOpens ε → ComplexPlaneBlowup pts
  /-- Holomorphicity (`ContMDiff 𝓘₂ 𝓘₂ ω`) of `toFun`. -/
  contMDiff : ContMDiff 𝓘₂ 𝓘₂ ω toFun
  /-- Topological open-embedding property of `toFun`. -/
  isOpenEmbedding : Topology.IsOpenEmbedding toFun
  /-- Local biholomorphism property of `toFun`. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘₂ 𝓘₂ ω toFun
  /-- Centering condition `toFun 0 = x`. -/
  map_zero : toFun ⟨0, by simp [hε]⟩ = x
  /-- Preimage of the line `delPezzoLine hr8 hgp ℓ` is `{z₀ = 0}`. -/
  mem_line_iff : ∀ z : Complex.polydiscOpens ε,
    toFun z ∈ delPezzoLine hr8 hgp ℓ ↔ z.1 0 = 0
  /-- Preimage of the line complement `delPezzoLineComplement hr8 hgp` is `{z₀ ≠ 0}`. -/
  mem_complement_iff : ∀ z : Complex.polydiscOpens ε,
    toFun z ∈ delPezzoLineComplement hr8 hgp ↔ z.1 0 ≠ 0

private lemma polydiscOpens_eq_ball {ε : ℝ} (hε : 0 < ε) :
    (Complex.polydiscOpens ε : Set ℂ²) = Metric.ball (0 : ℂ²) ε := by
  ext z; rw [SetLike.mem_coe, Complex.mem_polydiscOpens_iff, Metric.mem_ball, dist_pi_lt_iff hε]
  simp only [Pi.zero_apply, dist_zero_right]
  exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩

private lemma polydiscOpens_eq_univ_pi (ε : ℝ) :
    (Complex.polydiscOpens ε : Set ℂ²) = Set.univ.pi (fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) ε) := by
  ext z; simp only [SetLike.mem_coe, Complex.mem_polydiscOpens_iff, Set.mem_pi, Set.mem_univ,
    forall_true_left, Metric.mem_ball, dist_zero_right]
  exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩

private lemma opensMap_of_diffeomorph_props (Φ : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ²)
    {U V : TopologicalSpace.Opens ℂ²} (hUV : ∀ z ∈ U, Φ z ∈ V) :
    let f : U → V := fun z ↦ ⟨Φ z.1, hUV z.1 z.2⟩
    ContMDiff 𝓘₂ 𝓘₂ ω f ∧ Topology.IsOpenEmbedding f ∧ IsLocalDiffeomorph 𝓘₂ 𝓘₂ ω f :=
  let f : U → V := fun z ↦ ⟨Φ z.1, hUV z.1 z.2⟩
  have hf : ContMDiff 𝓘₂ 𝓘₂ ω f :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff V f).mp (Φ.contMDiff.comp contMDiff_subtype_val)
  ⟨hf, V.isOpen.isOpenEmbedding_subtypeVal.of_comp f
      (Φ.toHomeomorph.isOpenEmbedding.comp U.isOpen.isOpenEmbedding_subtypeVal),
    fun z ↦ IsLocalDiffeomorphAt.of_comp_left (e := f)
      ((TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘₂) (n := ω) (U := U) z).comp
        (hg := Φ.isLocalDiffeomorph (z.1 : ℂ²)))
      (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘₂) (n := ω) (U := V) (f z))
      hf.continuous.continuousAt⟩

private lemma opensInclusion_props {U V : TopologicalSpace.Opens ℂ²} (hUV : (U : Set ℂ²) ⊆ V) :
    let f : U → V := fun z ↦ ⟨z.1, hUV z.2⟩
    ContMDiff 𝓘₂ 𝓘₂ ω f ∧ Topology.IsOpenEmbedding f ∧ IsLocalDiffeomorph 𝓘₂ 𝓘₂ ω f :=
  opensMap_of_diffeomorph_props (Diffeomorph.refl 𝓘₂ ℂ² ω) (fun _ hz ↦ hUV hz)

private noncomputable def translationDiffeomorph (a : ℂ²) : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ² where
  toFun z := a + z; invFun z := z - a
  left_inv := add_sub_cancel_left a; right_inv := add_sub_cancel a
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

private noncomputable def swapCoordsDiffeomorph : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ² :=
  let sw : ℂ² → ℂ² := fun z ↦ ![z 1, z 0]
  have hmd : ContMDiff 𝓘₂ 𝓘₂ ω sw := (contDiff_pi.mpr fun i ↦ by fin_cases i <;> exact
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) _).contDiff).contMDiff
  ⟨⟨sw, sw, fun z ↦ by ext i; fin_cases i <;> rfl, fun z ↦ by ext i; fin_cases i <;> rfl⟩,
    hmd, hmd⟩

section
variable {r : ℕ} {hr8 : r ≤ 8} {pts : Fin r ↪ ℙ²} {hgp : IsInDelPezzoGeneralPosition pts}
  {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts}

/-- Restriction of an adapted polydisc chart `φ` to the punctured polydisc
`Complex.puncturedPolydiscOpens φ.ε → delPezzoLineComplement hr8 hgp`. -/
@[expose] noncomputable def AdaptedLineChart.restrictPunctured
    (φ : AdaptedLineChart hr8 hgp ℓ x) :
    Complex.puncturedPolydiscOpens φ.ε → delPezzoLineComplement hr8 hgp :=
  fun z ↦ ⟨φ.toFun ⟨z.1, z.2.1, z.2.2.2⟩, (φ.mem_complement_iff _).mpr z.2.2.1⟩

@[simp, grind =] theorem AdaptedLineChart.val_restrictPunctured
    (φ : AdaptedLineChart hr8 hgp ℓ x) (z : Complex.puncturedPolydiscOpens φ.ε) :
    (φ.restrictPunctured z).1 = φ.toFun ⟨z.1, z.2.1, z.2.2.2⟩ := rfl

/-- Holomorphicity (`ContMDiff 𝓘₂ 𝓘₂ ω`) of `AdaptedLineChart.restrictPunctured`. -/
theorem AdaptedLineChart.contMDiff_restrictPunctured (φ : AdaptedLineChart hr8 hgp ℓ x) :
    ContMDiff 𝓘₂ 𝓘₂ ω φ.restrictPunctured :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    (φ.contMDiff.comp ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val))

/-- Shrinking the polydisc radius of an adapted line chart from `φ.ε` to `δ ∈ (0, φ.ε]`. -/
@[expose] noncomputable def AdaptedLineChart.shrink (φ : AdaptedLineChart hr8 hgp ℓ x)
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ φ.ε) : AdaptedLineChart hr8 hgp ℓ x :=
  let hUV : (Complex.polydiscOpens δ : Set ℂ²) ⊆ Complex.polydiscOpens φ.ε :=
    fun _ hz ↦ ⟨hz.1.trans_le hδε, hz.2.trans_le hδε⟩
  { ε := δ, hε := hδ, toFun := fun z ↦ φ.toFun ⟨z.1, hUV z.2⟩,
    contMDiff := by exact φ.contMDiff.comp (opensInclusion_props hUV).1,
    isOpenEmbedding := by exact φ.isOpenEmbedding.comp (opensInclusion_props hUV).2.1,
    isLocalDiffeomorph := by
      exact fun z ↦ ((opensInclusion_props hUV).2.2 z).comp (hg := φ.isLocalDiffeomorph _),
    map_zero := φ.map_zero, mem_line_iff := fun z ↦ φ.mem_line_iff ⟨z.1, hUV z.2⟩,
    mem_complement_iff := fun z ↦ φ.mem_complement_iff ⟨z.1, hUV z.2⟩ }

@[simp, grind =] theorem AdaptedLineChart.shrink_ε (φ : AdaptedLineChart hr8 hgp ℓ x)
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ φ.ε) : (φ.shrink hδ hδε).ε = δ := rfl

@[simp, grind =] theorem AdaptedLineChart.shrink_toFun_apply (φ : AdaptedLineChart hr8 hgp ℓ x)
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ φ.ε) (z : Complex.polydiscOpens δ) :
    (φ.shrink hδ hδε).toFun z = φ.toFun ⟨z.1, z.2.1.trans_le hδε, z.2.2.trans_le hδε⟩ := rfl

/-- Shifting the basepoint of an adapted chart along `L(ℓ)` by `(0, a₁)` (`‖a₁‖ < φ.ε`) with
shrunk radius `φ.ε - ‖a₁‖`. -/
@[expose] noncomputable def AdaptedLineChart.shift (φ : AdaptedLineChart hr8 hgp ℓ x)
    {a₁ : ℂ} (ha₁ : ‖a₁‖ < φ.ε) :
    AdaptedLineChart hr8 hgp ℓ (φ.toFun ⟨![0, a₁], by simp [φ.hε, ha₁]⟩) :=
  let hsh : ∀ z ∈ Complex.polydiscOpens (φ.ε - ‖a₁‖),
      ![0, a₁] + z ∈ Complex.polydiscOpens φ.ε := fun z hz ↦
    ⟨lt_of_lt_of_le (by simpa using hz.1) (sub_le_self _ (norm_nonneg a₁)),
      (norm_add_le a₁ (z 1)).trans_lt (by linarith [hz.2])⟩
  { ε := φ.ε - ‖a₁‖, hε := sub_pos.mpr ha₁,
    toFun := fun z ↦ φ.toFun ⟨![0, a₁] + z.1, hsh z.1 z.2⟩,
    contMDiff := by
      exact φ.contMDiff.comp
        (opensMap_of_diffeomorph_props (translationDiffeomorph ![0, a₁]) hsh).1,
    isOpenEmbedding := by
      exact φ.isOpenEmbedding.comp
        (opensMap_of_diffeomorph_props (translationDiffeomorph ![0, a₁]) hsh).2.1,
    isLocalDiffeomorph := by
      exact fun z ↦
        ((opensMap_of_diffeomorph_props (translationDiffeomorph ![0, a₁]) hsh).2.2 z).comp
          (hg := φ.isLocalDiffeomorph _),
    map_zero := by dsimp; congr 1; exact Subtype.ext (add_zero _),
    mem_line_iff := fun z ↦ by rw [φ.mem_line_iff]; simp,
    mem_complement_iff := fun z ↦ by rw [φ.mem_complement_iff]; simp }

@[simp, grind =] theorem AdaptedLineChart.shift_ε (φ : AdaptedLineChart hr8 hgp ℓ x)
    {a₁ : ℂ} (ha₁ : ‖a₁‖ < φ.ε) : (φ.shift ha₁).ε = φ.ε - ‖a₁‖ := rfl

@[simp, grind =] theorem AdaptedLineChart.shift_toFun_apply (φ : AdaptedLineChart hr8 hgp ℓ x)
    {a₁ : ℂ} (ha₁ : ‖a₁‖ < φ.ε) (z : Complex.polydiscOpens (φ.ε - ‖a₁‖)) :
    (φ.shift ha₁).toFun z = φ.toFun ⟨![0, a₁] + z.1,
      lt_of_lt_of_le (by simpa using z.2.1) (sub_le_self _ (norm_nonneg a₁)),
      (norm_add_le a₁ (z.1 1)).trans_lt (by linarith [z.2.2])⟩ := rfl

/-- Transport of an adapted line chart along a Weyl-word biholomorphism `weylWordBlowupEquiv`. -/
@[expose] noncomputable def AdaptedLineChart.transport (w : DelPezzoWeylWord r)
    (φ : AdaptedLineChart hr8 hgp ℓ x) :
    AdaptedLineChart hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) (w.eval.1 ℓ)
      (weylWordBlowupEquiv hr8 hgp w x) :=
  let e := weylWordBlowupEquiv hr8 hgp w
  { ε := φ.ε, hε := φ.hε, toFun := e ∘ φ.toFun, contMDiff := e.contMDiff.comp φ.contMDiff,
    isOpenEmbedding := e.toHomeomorph.isOpenEmbedding.comp φ.isOpenEmbedding,
    isLocalDiffeomorph := fun z ↦ (φ.isLocalDiffeomorph z).comp (hg := e.isLocalDiffeomorph _),
    map_zero := by simp [e, φ.map_zero],
    mem_line_iff := fun z ↦ by
      rw [Function.comp_apply, ← image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ]
      exact ⟨fun ⟨y, hy, hy'⟩ ↦ (φ.mem_line_iff z).mp (e.injective hy' ▸ hy),
        fun hz ↦ ⟨φ.toFun z, (φ.mem_line_iff z).mpr hz, rfl⟩⟩,
    mem_complement_iff := fun z ↦ by
      rw [Function.comp_apply, ← φ.mem_complement_iff z]
      exact ⟨fun h ↦ ((val_weylWordLineComplementEquiv_symm hr8 hgp w ⟨_, h⟩).trans
          (e.symm_apply_apply _)) ▸ ((weylWordLineComplementEquiv hr8 hgp w).symm ⟨_, h⟩).2,
        fun h ↦ (val_weylWordLineComplementEquiv hr8 hgp w ⟨_, h⟩) ▸
          (weylWordLineComplementEquiv hr8 hgp w ⟨_, h⟩).2⟩ }

@[simp, grind =] theorem AdaptedLineChart.transport_ε (w : DelPezzoWeylWord r)
    (φ : AdaptedLineChart hr8 hgp ℓ x) : (φ.transport w).ε = φ.ε := rfl

@[simp, grind =] theorem AdaptedLineChart.transport_toFun_apply (w : DelPezzoWeylWord r)
    (φ : AdaptedLineChart hr8 hgp ℓ x) (z : Complex.polydiscOpens φ.ε) :
    (φ.transport w).toFun z = weylWordBlowupEquiv hr8 hgp w (φ.toFun z) := rfl

end

private lemma exists_weylWord_map_eq_exceptional_zero {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) :
    ∃ w : DelPezzoWeylWord r, w.eval.1 ℓ = delPezzoExceptional r ⟨0, by omega⟩ := by
  obtain ⟨gW, hgW_mem, hgW_eq⟩ :=
    exists_mem_delPezzoWeylGroup_map_exceptional_of_isDelPezzoMinusOne hr3 hr8 hℓ
  obtain ⟨w₀, hw₀⟩ := DelPezzoWeylWord.exists_eval_eq_of_mem hgW_mem
  refine ⟨w₀.inv, ?_⟩
  rw [DelPezzoWeylWord.eval_inv, ← (hw₀ ▸ hgW_eq : w₀.eval.1 _ = ℓ)]
  exact w₀.eval.1.symm_apply_apply _

private lemma blowdown_framedBlowupChartMap_eq_center_iff {r : ℕ} {pts : Fin r ↪ ℙ²}
    {i : Fin r} {g : ℂ³ ≃ₗ[ℂ] ℂ³} (hg : IsCenteredFrameAt (pts i) g) (j : Bool)
    (w : framedChartDomain pts i g j) :
    (framedBlowupChartMap pts i g hg j w).blowdown = pts i ↔
      (if j then w.1 1 else w.1 0) = 0 := by
  rw [blowdown_framedBlowupChartMap, ← (isCenteredFrameAt_def (pts i) g).mp hg,
    Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hw0 ↦ ⟨1, ?_⟩⟩
  · have hv := g.injective ((map_smul g c ![1, 0, 0]).trans hc)
    have hc1 : c = 1 := by cases j <;> simpa using congrFun hv 0
    subst hc1; rw [one_smul] at hv
    cases j <;> [exact (congrFun hv 1).symm; exact (congrFun hv 2).symm]
  · rw [one_smul]; apply congrArg g; funext m; cases j <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hw0 <;> fin_cases m <;> simp [hw0]

private lemma exists_adaptedLineChart_exceptional_zero {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp (delPezzoExceptional r ⟨0, by omega⟩)) :
    Nonempty (AdaptedLineChart hr8 hgp (delPezzoExceptional r ⟨0, by omega⟩) x) := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩; let E₀ := delPezzoExceptional r i₀
  obtain ⟨g, hg⟩ := exists_centeredFrameAt (pts i₀)
  obtain ⟨t, rfl⟩ := (range_exceptionalCurveMap pts i₀ g hg) ▸
    ((delPezzoLine_exceptional hr8 hgp i₀) ▸ hx.1)
  let j : Bool := t.elim true (fun _ ↦ false)
  let Φ : ℂ² ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℂ² :=
    t.elim swapCoordsDiffeomorph (fun a ↦ translationDiffeomorph ![0, a])
  have ⟨hΦ0_mem, hΦ_map⟩ : ∃ h : Φ 0 ∈ framedChartDomain pts i₀ g j,
      framedBlowupChartMap pts i₀ g hg j ⟨Φ 0, h⟩ = exceptionalCurveMap pts i₀ g hg t := by
    cases t using OnePoint.rec with
    | infty => exact ⟨mem_framedChartDomain_of_coord_eq_zero pts i₀ g hg true rfl,
        (exceptionalCurveMap_infty pts i₀ g hg).symm⟩
    | coe a => exact ⟨mem_framedChartDomain_of_coord_eq_zero pts i₀ g hg false (add_zero 0),
        by rw [exceptionalCurveMap_coe]; congr 1; exact Subtype.ext (add_zero ![0, a])⟩
  let bad : Set (ComplexPlaneBlowup pts) :=
    ⋃ ℓ' ∈ (delPezzoMinusOneFinset r).erase E₀, delPezzoLine hr8 hgp ℓ'
  have hbad_closed : IsClosed bad := ((delPezzoMinusOneFinset r).erase E₀).finite_toSet
    |>.isClosed_biUnion fun ℓ' _ ↦ isClosed_delPezzoLine hr8 hgp ℓ'
  let chart := framedBlowupChartMap pts i₀ g hg j
  have hS_open : IsOpen (Φ ⁻¹' (Subtype.val '' (chart ⁻¹' badᶜ))) :=
    ((framedChartDomain pts i₀ g j).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (hbad_closed.isOpen_compl.preimage
        (contMDiff_framedBlowupChartMap pts i₀ g hg j).continuous)).preimage Φ.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open 0 ⟨⟨Φ 0, hΦ0_mem⟩, by
    change chart ⟨Φ 0, _⟩ ∉ bad; dsimp [chart]; rw [hΦ_map]; exact hx.2, rfl⟩
  have hUV : ∀ z ∈ Complex.polydiscOpens ε, Φ z ∈ framedChartDomain pts i₀ g j := fun z hz ↦ by
    obtain ⟨w, _, hw⟩ := hball ((polydiscOpens_eq_ball hε) ▸ SetLike.mem_coe.mpr hz); exact hw ▸ w.2
  let ι : Complex.polydiscOpens ε → framedChartDomain pts i₀ g j := fun z ↦ ⟨Φ z.1, hUV z.1 z.2⟩
  have hprops := opensMap_of_diffeomorph_props Φ hUV
  have hline : ∀ z : Complex.polydiscOpens ε, chart (ι z) ∈ delPezzoLine hr8 hgp E₀ ↔ z.1 0 = 0 :=
    fun z ↦ by
      rw [delPezzoLine_exceptional, mem_exceptionalCurve_iff,
        blowdown_framedBlowupChartMap_eq_center_iff hg j (ι z)]
      cases t using OnePoint.rec with
      | infty => exact Iff.rfl
      | coe a => exact show (0 + z.1 0 = 0 ↔ z.1 0 = 0) by simp
  refine ⟨{
    ε := ε, hε := hε, toFun := chart ∘ ι,
    contMDiff := (contMDiff_framedBlowupChartMap pts i₀ g hg j).comp hprops.1,
    isOpenEmbedding := (isOpenEmbedding_framedBlowupChartMap pts i₀ g hg j).comp hprops.2.1,
    isLocalDiffeomorph := fun z ↦
      (hprops.2.2 z).comp (hg := isLocalDiffeomorph_framedBlowupChartMap pts i₀ g hg j (ι z)),
    map_zero := hΦ_map, mem_line_iff := hline,
    mem_complement_iff := fun z ↦ by
      have hnot_bad : chart (ι z) ∉ bad := by
        obtain ⟨w, hwW, hw⟩ := hball ((polydiscOpens_eq_ball hε) ▸ SetLike.mem_coe.mpr z.2)
        simpa [show ι z = w from Subtype.ext hw.symm] using hwW
      rw [Function.comp_apply, mem_delPezzoLineComplement_iff]
      refine ⟨fun h hz0 ↦ h E₀ (isDelPezzoMinusOne_exceptional r i₀) ((hline z).mpr hz0),
        fun hz0 ℓ' hℓ' hmem ↦ ?_⟩
      rcases eq_or_ne ℓ' E₀ with rfl | hℓ'E
      · exact hz0 ((hline z).mp hmem)
      · exact hnot_bad (Set.mem_iUnion₂.mpr ⟨ℓ', Finset.mem_erase.mpr
          ⟨hℓ'E, (mem_delPezzoMinusOneFinset_iff hr8).mpr hℓ'⟩, hmem⟩) }⟩

/-- Weyl-word biholomorphisms map smooth loci of `(-1)`-lines onto smooth loci. -/
theorem weylWord_mem_smoothLocus_iff {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (w : DelPezzoWeylWord r)
    {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts} :
    weylWordBlowupEquiv hr8 hgp w x ∈
      delPezzoLineSmoothLocus hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w)
        (w.eval.1 ℓ) ↔ x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ := by
  let e := weylWordBlowupEquiv hr8 hgp w
  have heq : ∀ ℓ', e x ∈ delPezzoLine hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w)
      (w.eval.1 ℓ') ↔ x ∈ delPezzoLine hr8 hgp ℓ' := fun ℓ' ↦ by
    rw [← image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ']
    exact ⟨fun ⟨y, hy, hy'⟩ ↦ e.injective hy' ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine ⟨fun ⟨hx_line, hx_not⟩ ↦ ⟨(heq ℓ).mp hx_line, fun hmem ↦ hx_not ?_⟩,
      fun ⟨hx_line, hx_not⟩ ↦ ⟨(heq ℓ).mpr hx_line, fun hmem ↦ hx_not ?_⟩⟩ <;>
    simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
  · obtain ⟨ℓ', hℓ'er, hmem'⟩ := hmem
    exact ⟨w.eval.1 ℓ', Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hℓ'er
        (w.eval.1.injective h), (mem_delPezzoMinusOneFinset_iff hr8).mpr
          ((isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff w.eval.2 ℓ').mpr
            ((mem_delPezzoMinusOneFinset_iff hr8).mp (Finset.mem_of_mem_erase hℓ'er)))⟩,
      (heq ℓ').mpr hmem'⟩
  · obtain ⟨ℓ', hℓ'er, hmem'⟩ := hmem; let ℓ'' := w.eval.1.symm ℓ'
    have hℓ'' : w.eval.1 ℓ'' = ℓ' := w.eval.1.apply_symm_apply ℓ'
    exact ⟨ℓ'', Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hℓ'er (h ▸ hℓ'').symm,
      (mem_delPezzoMinusOneFinset_iff hr8).mpr
        ((isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff w.eval.2 ℓ'').mp
          (hℓ''.symm ▸ (mem_delPezzoMinusOneFinset_iff hr8).mp (Finset.mem_of_mem_erase hℓ'er)))⟩,
      (heq ℓ'').mp (hℓ''.symm ▸ hmem')⟩

private noncomputable abbrev pullAdaptedChartBackByWeylWord {r : ℕ} {hr8 : r ≤ 8}
    {pts : Fin r ↪ ℙ²} {hgp : IsInDelPezzoGeneralPosition pts} (w : DelPezzoWeylWord r)
    {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts} (φ' : AdaptedLineChart hr8
      (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) (w.eval.1 ℓ)
      (weylWordBlowupEquiv hr8 hgp w x)) : AdaptedLineChart hr8 hgp ℓ x :=
  let e := weylWordBlowupEquiv hr8 hgp w
  { ε := φ'.ε, hε := φ'.hε, toFun := e.symm ∘ φ'.toFun,
    contMDiff := e.symm.contMDiff.comp φ'.contMDiff,
    isOpenEmbedding := e.symm.toHomeomorph.isOpenEmbedding.comp φ'.isOpenEmbedding,
    isLocalDiffeomorph := fun z ↦
      (φ'.isLocalDiffeomorph z).comp (hg := e.symm.isLocalDiffeomorph _),
    map_zero := by simp [e, φ'.map_zero, Diffeomorph.symm_apply_apply],
    mem_line_iff := fun z ↦ by
      rw [Function.comp_apply, ← φ'.mem_line_iff z,
        ← image_delPezzoLine_weylWordBlowupEquiv hr8 hgp w ℓ]
      exact ⟨fun hy ↦ ⟨_, hy, e.apply_symm_apply _⟩,
        fun ⟨y, hy, hy'⟩ ↦ by rwa [← hy', e.symm_apply_apply]⟩,
    mem_complement_iff := fun z ↦ by
      rw [Function.comp_apply, ← φ'.mem_complement_iff z]
      exact ⟨fun h ↦ ((val_weylWordLineComplementEquiv hr8 hgp w ⟨_, h⟩).trans
          (e.apply_symm_apply _)) ▸ ((weylWordLineComplementEquiv hr8 hgp w) ⟨_, h⟩).2,
        fun h ↦ (val_weylWordLineComplementEquiv_symm hr8 hgp w ⟨_, h⟩) ▸
          ((weylWordLineComplementEquiv hr8 hgp w).symm ⟨_, h⟩).2⟩ }

/-- Every smooth point `x ∈ L(ℓ)°` of a geometric `(-1)`-line ($\ell \in \mathcal{E}(r)$,
$3 \le r \le 8$) admits an adapted holomorphic polydisc chart `AdaptedLineChart hr8 hgp ℓ x`. -/
theorem exists_adaptedLineChart {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ) :
    Nonempty (AdaptedLineChart hr8 hgp ℓ x) := by
  obtain ⟨w, hw⟩ := exists_weylWord_map_eq_exceptional_zero hr3 hr8 hℓ
  obtain ⟨φ'⟩ := exists_adaptedLineChart_exceptional_zero hr3 hr8
    (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w)
    (hw ▸ (weylWord_mem_smoothLocus_iff hr8 hgp w).mpr hx)
  exact ⟨pullAdaptedChartBackByWeylWord w (hw ▸ φ')⟩

end AdaptedCharts

/-! ### 2. Overlap Residue Invariance and Chart Independence via Gleason Division -/

section OverlapResidueInvariance

private noncomputable def proj0 : ℂ² →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0

private lemma contMDiff_opens_inclusion {U V : TopologicalSpace.Opens ℂ²}
    (hUV : (U : Set ℂ²) ⊆ V) :
    ContMDiff 𝓘₂ 𝓘₂ ω (fun z : U ↦ (⟨z.1, hUV z.2⟩ : V)) := contMDiff_inclusion hUV

private lemma contMDiff_opens_comp_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : TopologicalSpace.Opens ℂ²} {s : Set ℂ²} {f : ℂ² → E} (hf : ContDiffOn ℂ ω f s)
    (hU : (U : Set ℂ²) ⊆ s) : ContMDiff 𝓘₂ 𝓘(ℂ, E) ω (fun w : U ↦ f w.1) :=
  (contMDiffOn_iff_contDiffOn.mpr (hf.mono hU)).comp_contMDiff contMDiff_subtype_val fun w ↦ w.2

private lemma pullback_fun_congr {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ² M]
    [IsManifold 𝓘₂ ω M] [TopologicalSpace N] [ChartedSpace ℂ² N] [IsManifold 𝓘₂ ω N]
    {m₁ m₂ : M → N} (hm₁ : ContMDiff 𝓘₂ 𝓘₂ ω m₁) (hm₂ : ContMDiff 𝓘₂ 𝓘₂ ω m₂)
    (h : m₁ = m₂) (η : Complex.HolomorphicOneForm ℂ² N) :
    η.pullback hm₁ = η.pullback hm₂ := by subst h; rfl

private lemma opens_extChartAt_symm_val (U : TopologicalSpace.Opens ℂ²) (y₀ : U)
    {w : ℂ²} (hw : w ∈ (U : Set ℂ²)) : ((extChartAt 𝓘₂ y₀).symm w).1 = w := by
  have hms := (OpenPartialHomeomorph.refl ℂ²).map_subtype_source (s := U) ⟨y₀⟩
    (x := ⟨w, hw⟩) (mem_chart_source ℂ² w)
  simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using
    (OpenPartialHomeomorph.refl ℂ²).subtypeRestr_symm_apply (U := U) ⟨y₀⟩ hms

private lemma mfderiv_comp_val {M N P : Type*} [TopologicalSpace M] [ChartedSpace ℂ² M]
    [TopologicalSpace N] [ChartedSpace ℂ² N] [TopologicalSpace P] [ChartedSpace ℂ² P]
    {g : N → P} {f : M → N} {x : M} (hg : ContMDiffAt 𝓘₂ 𝓘₂ ω g (f x))
    (hf : ContMDiffAt 𝓘₂ 𝓘₂ ω f x) (v : TangentSpace 𝓘₂ x) :
    mfderiv 𝓘₂ 𝓘₂ (g ∘ f) x v = mfderiv 𝓘₂ 𝓘₂ g (f x) (mfderiv 𝓘₂ 𝓘₂ f x v) := by
  rw [mfderiv_comp x (hg.mdifferentiableAt WithTop.top_ne_zero)
    (hf.mdifferentiableAt WithTop.top_ne_zero), ContinuousLinearMap.comp_apply]

private lemma opens_mfderiv_subtypeVal (U : TopologicalSpace.Opens ℂ²) (z : U) :
    mfderiv 𝓘₂ 𝓘₂ (Subtype.val : U → ℂ²) z =
      (tangentSpaceCastModel 𝓘₂ z).toContinuousLinearMap := by
  rw [((contMDiff_subtype_val (I := 𝓘₂) (n := ω) (U := U) z).mdifferentiableAt (by simp)).mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hev : writtenInExtChartAt 𝓘₂ 𝓘₂ z (Subtype.val : U → ℂ²) =ᶠ[𝓝 z.1] id :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds z.2) fun w hw ↦ opens_extChartAt_symm_val U z hw
  ext u; change fderiv ℂ (writtenInExtChartAt 𝓘₂ 𝓘₂ z Subtype.val) z.1
    (tangentSpaceCastModel 𝓘₂ z u) = _; rw [hev.fderiv_eq, fderiv_id]; rfl

private lemma opens_mfderiv_inclusion {U V : TopologicalSpace.Opens ℂ²} (hUV : (U : Set ℂ²) ⊆ V)
    (z : U) (v : TangentSpace 𝓘₂ z) :
    mfderiv 𝓘₂ 𝓘₂ (fun x : U ↦ (⟨x.1, hUV x.2⟩ : V)) z v =
      (tangentSpaceCastModel 𝓘₂ (⟨z.1, hUV z.2⟩ : V)).symm (tangentSpaceCastModel 𝓘₂ z v) := by
  let inc : U → V := fun x ↦ ⟨x.1, hUV x.2⟩
  rw [((contMDiff_opens_inclusion hUV z).mdifferentiableAt (by simp)).mfderiv]
  simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ]
  have hev : writtenInExtChartAt 𝓘₂ 𝓘₂ z inc =ᶠ[𝓝 z.1] id :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds z.2) fun w hw ↦ opens_extChartAt_symm_val U z hw
  change (tangentSpaceCastModel 𝓘₂ (⟨z.1, hUV z.2⟩ : V)).symm
      (fderiv ℂ (writtenInExtChartAt 𝓘₂ 𝓘₂ z inc) z.1 (tangentSpaceCastModel 𝓘₂ z v)) = _
  rw [hev.fderiv_eq, fderiv_id]; rfl

private lemma mfderiv_firstCoord_comp {U V : TopologicalSpace.Opens ℂ²} {f : U → V}
    (hf : ContMDiff 𝓘₂ 𝓘₂ ω f) (z : U) (v : TangentSpace 𝓘₂ z) :
    (tangentSpaceCastModel 𝓘₂ (f z) (mfderiv 𝓘₂ 𝓘₂ f z v)) 0 =
      tangentSpaceCastModel 𝓘(ℂ, ℂ) ((f z).1 0)
        (mfderiv 𝓘₂ 𝓘(ℂ, ℂ) (fun w : U ↦ (f w).1 0) z v) := by
  have hmd := (contMDiff_subtype_val (I := 𝓘₂) (n := ω) (U := V) (f z)).mdifferentiableAt
    (by simp)
  change _ = mfderiv 𝓘₂ 𝓘(ℂ, ℂ) ((proj0 ∘ Subtype.val) ∘ f) z v
  rw [mfderiv_comp z (proj0.differentiableAt.mdifferentiableAt.comp (f z) hmd)
      ((hf z).mdifferentiableAt (by simp)), mfderiv_comp (f z)
      proj0.differentiableAt.mdifferentiableAt hmd, opens_mfderiv_subtypeVal, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]; rfl

private lemma form_apply_congr_eq {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ² M]
    [TopologicalSpace N] [ChartedSpace ℂ² N] (α : (y : N) → TangentSpace 𝓘₂ y →L[ℂ] ℂ)
    {f₁ f₂ : M → N} (hf : f₁ = f₂) (x : M) (v : TangentSpace 𝓘₂ x) :
    α (f₁ x) (mfderiv 𝓘₂ 𝓘₂ f₁ x v) = α (f₂ x) (mfderiv 𝓘₂ 𝓘₂ f₂ x v) := by subst hf; rfl

private lemma form_apply_congr_eventuallyEq {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ² M]
    [TopologicalSpace N] [ChartedSpace ℂ² N] (α : (y : N) → TangentSpace 𝓘₂ y →L[ℂ] ℂ)
    {f₁ f₂ : M → N} {x : M} (hf : f₁ =ᶠ[𝓝 x] f₂) (v : TangentSpace 𝓘₂ x) :
    α (f₁ x) (mfderiv 𝓘₂ 𝓘₂ f₁ x v) = α (f₂ x) (mfderiv 𝓘₂ 𝓘₂ f₂ x v) := by
  have hcast : ∀ {a b : N} (_ : a = b) (u : TangentSpace 𝓘₂ a),
      α a u = α b (tangentSpaceCast 𝓘₂ a b u) := by rintro a _ rfl u; rfl
  rw [hcast hf.self_of_nhds, hf.mfderiv_eq]; rfl

private lemma pullback_dlogFirstCoord_of_firstCoord {ε₁ ε₂ : ℝ}
    {f : Complex.puncturedPolydiscOpens ε₁ → Complex.puncturedPolydiscOpens ε₂}
    (hf : ContMDiff 𝓘₂ 𝓘₂ ω f) (hf0 : ∀ z, (f z).1 0 = z.1 0) :
    (Complex.dlogFirstCoord ε₂).pullback hf = Complex.dlogFirstCoord ε₁ := by
  ext z v; rw [Complex.HolomorphicOneForm.pullback_apply, Complex.dlogFirstCoord_apply,
    Complex.dlogFirstCoord_apply, hf0 z, mfderiv_firstCoord_comp hf]
  have hcast : ∀ {g₁ g₂ : Complex.puncturedPolydiscOpens ε₁ → ℂ}, g₁ = g₂ →
      tangentSpaceCastModel 𝓘(ℂ, ℂ) (g₁ z) (mfderiv 𝓘₂ 𝓘(ℂ, ℂ) g₁ z v) =
        tangentSpaceCastModel 𝓘(ℂ, ℂ) (g₂ z) (mfderiv 𝓘₂ 𝓘(ℂ, ℂ) g₂ z v) := by
    rintro _ _ rfl; rfl
  have hid := mfderiv_firstCoord_comp (contMDiff_id (I := 𝓘₂)) z v
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.coe_id'] at hid
  rw [hcast (funext hf0), ← hid]

private lemma pullback_dlogFirstCoord_eq_dlogOfNonvanishing {ε₁ ε₂ : ℝ}
    {f : Complex.puncturedPolydiscOpens ε₁ → Complex.puncturedPolydiscOpens ε₂}
    (hf : ContMDiff 𝓘₂ 𝓘₂ ω f) :
    let g : Complex.puncturedPolydiscOpens ε₁ → ℂ := fun z ↦ (f z).1 0
    have hg : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω g :=
      proj0.contDiff.contMDiff.comp ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mpr hf)
    have hgne : ∀ z, g z ≠ 0 := fun z ↦ (f z).2.2.1
    (Complex.dlogFirstCoord ε₂).pullback hf = Complex.dlogOfNonvanishing hg hgne := by
  intro g hg hgne; ext z v; rw [Complex.HolomorphicOneForm.pullback_apply,
    Complex.dlogFirstCoord_apply, Complex.dlogOfNonvanishing_apply, mfderiv_firstCoord_comp hf]

private lemma pullback_restrictPolydisc {ε₁ ε₂ : ℝ}
    {f_poly : Complex.polydiscOpens ε₁ → Complex.polydiscOpens ε₂}
    (hf_poly : ContMDiff 𝓘₂ 𝓘₂ ω f_poly)
    {f_punct : Complex.puncturedPolydiscOpens ε₁ → Complex.puncturedPolydiscOpens ε₂}
    (hf_punct : ContMDiff 𝓘₂ 𝓘₂ ω f_punct)
    (hcompat : ∀ z : Complex.puncturedPolydiscOpens ε₁,
      (f_punct z).1 = (f_poly ⟨z.1, z.2.1, z.2.2.2⟩).1)
    (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens ε₂)) :
    (Complex.restrictPolydisc ε₂ θ).pullback hf_punct =
      Complex.restrictPolydisc ε₁ (θ.pullback hf_poly) := by
  ext z v
  have hsub₁ : (Complex.puncturedPolydiscOpens ε₁ : Set ℂ²) ⊆ Complex.polydiscOpens ε₁ :=
    fun _ hw ↦ ⟨hw.1, hw.2.2⟩
  have hsub₂ : (Complex.puncturedPolydiscOpens ε₂ : Set ℂ²) ⊆ Complex.polydiscOpens ε₂ :=
    fun _ hw ↦ ⟨hw.1, hw.2.2⟩
  let inc₁ : Complex.puncturedPolydiscOpens ε₁ → Complex.polydiscOpens ε₁ :=
    fun w ↦ ⟨w.1, hsub₁ w.2⟩
  let inc₂ : Complex.puncturedPolydiscOpens ε₂ → Complex.polydiscOpens ε₂ :=
    fun w ↦ ⟨w.1, hsub₂ w.2⟩
  rw [Complex.HolomorphicOneForm.pullback_apply, Complex.restrictPolydisc_apply,
    Complex.restrictPolydisc_apply, Complex.HolomorphicOneForm.pullback_apply,
    ← opens_mfderiv_inclusion hsub₂, ← opens_mfderiv_inclusion hsub₁,
    ← mfderiv_comp_val (contMDiff_opens_inclusion hsub₂ _) (hf_punct z),
    ← mfderiv_comp_val (hf_poly _) (contMDiff_opens_inclusion hsub₁ z)]
  exact form_apply_congr_eq θ.toFun (funext fun w ↦ Subtype.ext (hcompat w) :
    inc₂ ∘ f_punct = f_poly ∘ inc₁) z v

private lemma pullback_shift_punctured {r : ℕ} {hr8 : r ≤ 8} {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts}
    (φ : AdaptedLineChart hr8 hgp ℓ x) {a₁ : ℂ} (ha₁ : ‖a₁‖ < φ.ε)
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ φ.ε - ‖a₁‖)
    {η : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)}
    {c : ℂ} {θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)}
    (hη : η.pullback φ.contMDiff_restrictPunctured =
      c • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ) :
    ∃ θ' : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens δ),
      η.pullback ((φ.shift ha₁).shrink hδ hδε).contMDiff_restrictPunctured =
        c • Complex.dlogFirstCoord δ + Complex.restrictPolydisc δ θ' := by
  let ψ := (φ.shift ha₁).shrink hδ hδε
  have hpoly : ∀ z : Complex.polydiscOpens δ, ![0, a₁] + z.1 ∈ Complex.polydiscOpens φ.ε :=
    fun z ↦ ⟨lt_of_lt_of_le (by simpa using z.2.1) (hδε.trans (sub_le_self _ (norm_nonneg a₁))),
      (norm_add_le a₁ (z.1 1)).trans_lt (by linarith [z.2.2, hδε])⟩
  let g_poly : Complex.polydiscOpens δ → Complex.polydiscOpens φ.ε :=
    fun z ↦ ⟨![0, a₁] + z.1, hpoly z⟩
  let g_punct : Complex.puncturedPolydiscOpens δ → Complex.puncturedPolydiscOpens φ.ε :=
    fun z ↦ ⟨![0, a₁] + z.1, (hpoly ⟨z.1, z.2.1, z.2.2.2⟩).1, by simpa using z.2.2.1,
      (hpoly ⟨z.1, z.2.1, z.2.2.2⟩).2⟩
  have hg_poly : ContMDiff 𝓘₂ 𝓘₂ ω g_poly := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    ((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_subtype_val)
  have hg_punct : ContMDiff 𝓘₂ 𝓘₂ ω g_punct := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    ((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_subtype_val)
  have hpb : η.pullback ψ.contMDiff_restrictPunctured =
      (η.pullback φ.contMDiff_restrictPunctured).pullback hg_punct := by
    rw [← Complex.HolomorphicOneForm.pullback_comp hg_punct φ.contMDiff_restrictPunctured η]
    exact pullback_fun_congr ψ.contMDiff_restrictPunctured _ (funext fun _ ↦ Subtype.ext rfl) η
  refine ⟨θ.pullback hg_poly, ?_⟩
  rw [hpb, hη, show (c • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ).pullback
      hg_punct = c • (Complex.dlogFirstCoord φ.ε).pullback hg_punct +
        (Complex.restrictPolydisc φ.ε θ).pullback hg_punct from by ext z v; simp,
    pullback_dlogFirstCoord_of_firstCoord hg_punct (fun z ↦ by simp [g_punct]),
    pullback_restrictPolydisc hg_poly hg_punct (fun _ ↦ rfl) θ]

section
variable {r : ℕ} {hr8 : r ≤ 8} {pts : Fin r ↪ ℙ²} {hgp : IsInDelPezzoGeneralPosition pts}
  {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts} (φ : AdaptedLineChart hr8 hgp ℓ x)

private noncomputable def adaptedChartPD :
    PartialDiffeomorph 𝓘₂ 𝓘₂ (Complex.polydiscOpens φ.ε) (ComplexPlaneBlowup pts) ω :=
  have : Nonempty (Complex.polydiscOpens φ.ε) := ⟨⟨0, by simp [φ.hε]⟩⟩
  (φ.isLocalDiffeomorph.isLocalDiffeomorphOn Set.univ).partialDiffeomorphOfInjOn
    isOpen_univ φ.isOpenEmbedding.injective.injOn

private lemma adaptedChartPD_target : (adaptedChartPD φ).target = Set.range φ.toFun :=
  have : Nonempty (Complex.polydiscOpens φ.ε) := ⟨⟨0, by simp [φ.hε]⟩⟩
  (IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target ..).trans Set.image_univ

private lemma adaptedChartPD_coe : ⇑(adaptedChartPD φ) = φ.toFun :=
  have : Nonempty (Complex.polydiscOpens φ.ε) := ⟨⟨0, by simp [φ.hε]⟩⟩
  IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _

private lemma adaptedChartPD_symm_comp_contMDiffAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ² M] {g : M → ComplexPlaneBlowup pts} {q : M} (hg : ContMDiffAt 𝓘₂ 𝓘₂ ω g q)
    (hq : g q ∈ Set.range φ.toFun) :
    ContMDiffAt 𝓘₂ 𝓘₂ ω (fun u ↦ (adaptedChartPD φ).symm (g u)) q := by
  have htgt : g q ∈ (adaptedChartPD φ).target := (adaptedChartPD_target φ).symm ▸ hq
  exact (((adaptedChartPD φ).symm.contMDiffOn _ (show g q ∈ (adaptedChartPD φ).symm.source
    from htgt)).contMDiffAt ((adaptedChartPD φ).open_target.mem_nhds htgt)).comp q hg

end

private lemma mfderiv_surjective_of_comp_localDiffeo {M N P : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ² M] [TopologicalSpace N] [ChartedSpace ℂ² N]
    [TopologicalSpace P] [ChartedSpace ℂ² P]
    {f : M → N} {g : N → P} {h : M → P} (hcomp : h = g ∘ f) {x : M}
    (hf : MDifferentiableAt 𝓘₂ 𝓘₂ f x) (hg : IsLocalDiffeomorphAt 𝓘₂ 𝓘₂ ω g (f x))
    (hh : IsLocalDiffeomorphAt 𝓘₂ 𝓘₂ ω h x) : Function.Surjective (mfderiv 𝓘₂ 𝓘₂ f x) := by
  subst hcomp; let e₁ := hg.mfderivToContinuousLinearEquiv WithTop.top_ne_zero
  let e₂ := hh.mfderivToContinuousLinearEquiv WithTop.top_ne_zero
  refine fun u ↦ ⟨e₂.symm (e₁ u), e₁.injective ?_⟩
  change (mfderiv 𝓘₂ 𝓘₂ g (f x)) (mfderiv 𝓘₂ 𝓘₂ f x (e₂.symm (e₁ u))) = e₁ u
  rw [← ContinuousLinearMap.comp_apply,
    ← mfderiv_comp x (hg.mdifferentiableAt WithTop.top_ne_zero) hf]
  exact e₂.apply_symm_apply (e₁ u)

private lemma fderiv_zero_surjective_of_mfderiv_surjective
    {U V : TopologicalSpace.Opens ℂ²} {g : U → V} {F : ℂ² → ℂ²}
    {w₀ : U} (hw₀ : w₀.1 = 0) (heq : F ∘ (Subtype.val : U → ℂ²) = Subtype.val ∘ g)
    (hF : DifferentiableAt ℂ F 0) (hg : MDifferentiableAt 𝓘₂ 𝓘₂ g w₀)
    (hsurj : Function.Surjective (mfderiv 𝓘₂ 𝓘₂ g w₀)) : Function.Surjective (fderiv ℂ F 0) := by
  intro v; obtain ⟨u, hu⟩ := hsurj ((tangentSpaceCastModel 𝓘₂ (g w₀)).symm v)
  refine ⟨tangentSpaceCastModel 𝓘₂ w₀ u, ?_⟩
  have h1 : (mfderiv 𝓘₂ 𝓘₂ F w₀.1) (tangentSpaceCastModel 𝓘₂ w₀ u) =
      mfderiv 𝓘₂ 𝓘₂ (F ∘ (Subtype.val : U → ℂ²)) w₀ u := by
    rw [show tangentSpaceCastModel 𝓘₂ w₀ u = mfderiv 𝓘₂ 𝓘₂ (Subtype.val : U → ℂ²) w₀ u from by
        rw [opens_mfderiv_subtypeVal]; rfl,
      ← ContinuousLinearMap.comp_apply, ← mfderiv_comp w₀ (hw₀ ▸ hF.mdifferentiableAt)
        ((contMDiff_subtype_val (I := 𝓘₂) (n := ω) (U := U) w₀).mdifferentiableAt (by simp))]
  have h2 : tangentSpaceCastModel 𝓘₂ (g w₀).1 (mfderiv 𝓘₂ 𝓘₂ (Subtype.val ∘ g) w₀ u) = v := by
    change mfderiv 𝓘₂ 𝓘₂ (Subtype.val ∘ g) w₀ u = v
    rw [mfderiv_comp w₀ ((contMDiff_subtype_val (I := 𝓘₂) (n := ω)
        (U := V) (g w₀)).mdifferentiableAt (by simp)) hg,
      ContinuousLinearMap.comp_apply, hu, opens_mfderiv_subtypeVal]
    exact (tangentSpaceCastModel 𝓘₂ (g w₀)).apply_symm_apply v
  have h3 : ∀ {k₁ k₂ : U → ℂ²}, k₁ = k₂ →
      tangentSpaceCastModel 𝓘₂ (k₁ w₀) (mfderiv 𝓘₂ 𝓘₂ k₁ w₀ u) =
        tangentSpaceCastModel 𝓘₂ (k₂ w₀) (mfderiv 𝓘₂ 𝓘₂ k₂ w₀ u) := by rintro _ _ rfl; rfl
  exact (show fderiv ℂ F 0 (tangentSpaceCastModel 𝓘₂ w₀ u) = tangentSpaceCastModel 𝓘₂ (F w₀.1)
    ((mfderiv 𝓘₂ 𝓘₂ F w₀.1) (tangentSpaceCastModel 𝓘₂ w₀ u)) by rw [hw₀, mfderiv_eq_fderiv]; rfl
    ).trans ((congrArg (tangentSpaceCastModel 𝓘₂ _) h1).trans ((h3 heq).trans h2))

/-- **Chart transfer of logarithmic decomposition**: if `η` has logarithmic decomposition with
residue `c₁` in `φ₁` and `φ₂(0, a₂) ∈ Set.range φ₁.toFun ∩ L(ℓ)`, then for sufficiently small
`δ > 0`, `η` has a logarithmic decomposition with the same residue `c₁` in
`(φ₂.shift ha₂).shrink hδ hδε`. -/
theorem adaptedLineChart_transfer_of_mem_inter {r : ℕ} {hr8 : r ≤ 8} {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} {ℓ : ℤ × (Fin r → ℤ)} {x₁ x₂ : ComplexPlaneBlowup pts}
    (φ₁ : AdaptedLineChart hr8 hgp ℓ x₁) (φ₂ : AdaptedLineChart hr8 hgp ℓ x₂)
    {a₂ : ℂ} (ha₂ : ‖a₂‖ < φ₂.ε)
    (hp : φ₂.toFun ⟨![0, a₂], by simp [φ₂.hε, ha₂]⟩ ∈ Set.range φ₁.toFun ∩ delPezzoLine hr8 hgp ℓ)
    {η : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)}
    {c₁ : ℂ} {θ₁ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ₁.ε)}
    (h₁ : η.pullback φ₁.contMDiff_restrictPunctured =
      c₁ • Complex.dlogFirstCoord φ₁.ε + Complex.restrictPolydisc φ₁.ε θ₁) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ φ₂.ε - ‖a₂‖)
      (θ₂' : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens δ)),
      η.pullback ((φ₂.shift ha₂).shrink hδ hδε).contMDiff_restrictPunctured =
        c₁ • Complex.dlogFirstCoord δ + Complex.restrictPolydisc δ θ₂' := by
  classical
  let ψ₂ := φ₂.shift ha₂; let Φ₁ := adaptedChartPD φ₁
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp
    ((Complex.polydiscOpens ψ₂.ε).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (φ₁.isOpenEmbedding.isOpen_range.preimage ψ₂.contMDiff.continuous))
    0 ⟨⟨0, by simp [ψ₂.hε]⟩, ψ₂.map_zero ▸ hp.1, rfl⟩
  let δ₀ : ℝ := min δ₁ ψ₂.ε; have hδ₀ : 0 < δ₀ := lt_min hδ₁ ψ₂.hε
  have hδ₀_map : ∀ w ∈ Complex.polydiscOpens δ₀, ∃ hw : w ∈ Complex.polydiscOpens ψ₂.ε,
      ψ₂.toFun ⟨w, hw⟩ ∈ Set.range φ₁.toFun := fun w hw ↦ by
    obtain ⟨w', hw', rfl⟩ := hball₁ ((Metric.ball_subset_ball (min_le_left _ _))
      ((polydiscOpens_eq_ball hδ₀) ▸ SetLike.mem_coe.mpr hw)); exact ⟨w'.2, hw'⟩
  let inc₀ : Complex.polydiscOpens δ₀ → Complex.polydiscOpens ψ₂.ε :=
    fun w ↦ ⟨w.1, (hδ₀_map w.1 w.2).1⟩
  have hinc₀_pr := opensInclusion_props (U := Complex.polydiscOpens δ₀)
    (V := Complex.polydiscOpens ψ₂.ε) (fun w hw ↦ (hδ₀_map w hw).1)
  let F_dom : Complex.polydiscOpens δ₀ → Complex.polydiscOpens φ₁.ε :=
    fun w ↦ Φ₁.symm (ψ₂.toFun (inc₀ w))
  have hF_dom_md : ContMDiff 𝓘₂ 𝓘₂ ω F_dom := fun w ↦
    adaptedChartPD_symm_comp_contMDiffAt φ₁ ((ψ₂.contMDiff.comp hinc₀_pr.1) w) (hδ₀_map w.1 w.2).2
  let F : ℂ² → ℂ² := Subtype.val.extend (Subtype.val ∘ F_dom) 0
  have hF_eq : ∀ w : Complex.polydiscOpens δ₀, F w.1 = (F_dom w).1 :=
    fun w ↦ Subtype.val_injective.extend_apply (Subtype.val ∘ F_dom) 0 w
  have hF_in : ∀ w (hw : w ∈ Complex.polydiscOpens δ₀), F w ∈ Complex.polydiscOpens φ₁.ε :=
    fun w hw ↦ (hF_eq ⟨w, hw⟩).symm ▸ (F_dom ⟨w, hw⟩).2
  have hF_comm : ∀ w (hw : w ∈ Complex.polydiscOpens δ₀),
      φ₁.toFun ⟨F w, hF_in w hw⟩ = ψ₂.toFun ⟨w, (hδ₀_map w hw).1⟩ := fun w hw ↦ by
    rw [show (⟨F w, hF_in w hw⟩ : Complex.polydiscOpens φ₁.ε) = F_dom ⟨w, hw⟩ from
      Subtype.ext (hF_eq ⟨w, hw⟩), ← adaptedChartPD_coe φ₁]
    exact Φ₁.right_inv ((adaptedChartPD_target φ₁).symm ▸ (hδ₀_map w hw).2)
  have hF_cd : ContDiffOn ℂ ω F (Complex.polydiscOpens δ₀) := contMDiffOn_iff_contDiffOn.mp
    fun w hw ↦ ((contMDiff_subtype_val.comp hF_dom_md ⟨w, hw⟩).extend_subtypeVal
      0).contMDiffWithinAt
  have hF_diff := hF_cd.differentiableOn (by simp)
  have hF0_diff : DifferentiableAt ℂ F 0 := (hF_diff 0 (by simp [hδ₀])).differentiableAt
    ((Complex.polydiscOpens δ₀).isOpen.mem_nhds (by simp [hδ₀]))
  have hF_zero_iff : ∀ w ∈ Complex.polydiscOpens δ₀, F w 0 = 0 ↔ w 0 = 0 := fun w hw ↦ by
    rw [← φ₁.mem_line_iff ⟨F w, hF_in w hw⟩, hF_comm w hw, ψ₂.mem_line_iff]
  have hF_surj : Function.Surjective (fderiv ℂ F 0) := by
    let w₀ : Complex.polydiscOpens δ₀ := ⟨0, by simp [hδ₀]⟩
    have hcomp_eq : ψ₂.toFun ∘ inc₀ = φ₁.toFun ∘ F_dom := funext fun w ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← adaptedChartPD_coe φ₁]
      exact (Φ₁.right_inv ((adaptedChartPD_target φ₁).symm ▸ (hδ₀_map w.1 w.2).2)).symm
    exact fderiv_zero_surjective_of_mfderiv_surjective rfl (funext hF_eq) hF0_diff
      ((hF_dom_md w₀).mdifferentiableAt (by simp)) (mfderiv_surjective_of_comp_localDiffeo
        hcomp_eq ((hF_dom_md w₀).mdifferentiableAt (by simp)) (φ₁.isLocalDiffeomorph (F_dom w₀))
        ((hinc₀_pr.2.2 w₀).comp (hg := ψ₂.isLocalDiffeomorph (inc₀ w₀))))
  let f₀ : ℂ² → ℂ := fun w ↦ F w 0; let u : ℂ² → ℂ := Complex.polydomainGleasonOp 0 f₀ 0
  have hu_diff : DifferentiableOn ℂ u (Complex.polydiscOpens δ₀) := by
    rw [polydiscOpens_eq_univ_pi δ₀]
    exact Complex.differentiableOn_polydomainGleasonOp (fun _ ↦ isOpen_ball)
      ((polydiscOpens_eq_univ_pi δ₀) ▸ by simp [hδ₀])
      ((polydiscOpens_eq_univ_pi δ₀) ▸ proj0.differentiable.comp_differentiableOn hF_diff)
  have hu_cd : ContDiffOn ℂ ω u (Complex.polydiscOpens δ₀) :=
    hu_diff.contDiffOn_of_finiteDimensional (Complex.polydiscOpens δ₀).isOpen
  have hu_fac : ∀ w ∈ Complex.polydiscOpens δ₀, f₀ w = w 0 * u w := fun w hw ↦ by
    by_cases hw0 : w 0 = 0
    · rw [hw0, zero_mul]; exact (hF_zero_iff w hw).mpr hw0
    · dsimp only [u]; rw [Complex.polydomainGleasonOp_of_ne 0 f₀ 0 (by simpa using hw0),
        show Complex.gleasonPivot 0 w 0 = w from by ext k; simp [Complex.gleasonPivot_apply],
        show Complex.gleasonStep 0 w 0 = ![0, w 1] from by ext k; fin_cases k <;>
          simp [Complex.gleasonStep_apply], show f₀ ![0, w 1] = 0 from
          (hF_zero_iff _ ⟨by simp [hδ₀], by simpa using hw.2⟩).mpr rfl,
        sub_zero, Pi.zero_apply, sub_zero, mul_div_cancel₀ _ hw0]
  have hu0_ne : u 0 ≠ 0 := by
    let dir (c : ℂ²) : ℂ →L[ℂ] ℂ² := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c
    have hdir (c : ℂ²) : deriv (f₀ ∘ dir c) 0 = fderiv ℂ F 0 c 0 := by
      have hf₀_at : HasFDerivAt f₀ (proj0.comp (fderiv ℂ F 0)) (dir c 0) :=
        map_zero (dir c) ▸ proj0.hasFDerivAt.comp 0 hF0_diff.hasFDerivAt
      simpa [dir, proj0] using (hf₀_at.comp_hasDerivAt 0 (dir c).hasFDerivAt.hasDerivAt).deriv
    have hder1 : u 0 = fderiv ℂ F 0 ![1, 0] 0 := by
      rw [← hdir ![1, 0]]; dsimp only [u]
      rw [Complex.polydomainGleasonOp_def, show ((0 : ℂ²) 0 : ℂ) = 0 from rfl, dslope_same]
      congr 1; ext t; congr 1; ext k; fin_cases k <;> simp [dir, Complex.gleasonPivot_apply]
    have hder2 : fderiv ℂ F 0 ![0, 1] 0 = 0 := by
      have hev : (f₀ ∘ dir ![0, 1]) =ᶠ[𝓝 0] 0 := Filter.eventually_of_mem
        (Metric.ball_mem_nhds 0 hδ₀) fun t ht ↦ (hF_zero_iff (dir ![0, 1] t)
          ⟨by simp [dir, hδ₀], by simpa [dir] using ht⟩).mpr (by simp [dir])
      rw [← hdir ![0, 1], hev.deriv_eq, deriv_zero, Pi.zero_apply]
    intro hu0; obtain ⟨v, hv⟩ := hF_surj ![1, 0]
    have hv' : v = v 0 • (![1, 0] : ℂ²) + v 1 • ![0, 1] := by ext k; fin_cases k <;> simp
    exact one_ne_zero ((congrFun hv 0).symm.trans (by
      rw [hv', map_add, map_smul, map_smul]; simp [← hder1, hu0, hder2]))
  have hu_cont : ContinuousAt u 0 := ((hu_diff 0 (by simp [hδ₀])).differentiableAt
    ((Complex.polydiscOpens δ₀).isOpen.mem_nhds (by simp [hδ₀]))).continuousAt
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    ((Complex.polydiscOpens δ₀).isOpen.mem_nhds (by simp [hδ₀]))
    (hu_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hu0_ne)))
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    by_contra! hlt
    have hv_ball : (![(δ₀ : ℂ), 0] : ℂ²) ∈ Metric.ball (0 : ℂ²) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; fin_cases i <;>
        simpa [dist_zero_right, Real.norm_of_nonneg hδ₀.le] using ‹_›
    exact lt_irrefl δ₀ (by simpa [Real.norm_of_nonneg hδ₀.le] using (hball_δ hv_ball).1.1)
  have hδ_sub : ∀ w ∈ (Complex.polydiscOpens δ : Set ℂ²), w ∈ Complex.polydiscOpens δ₀ ∧ u w ≠ 0 :=
    fun w hw ↦ hball_δ ((polydiscOpens_eq_ball hδ) ▸ hw)
  let ψ₂' := ψ₂.shrink hδ (hδ_le_δ₀.trans (min_le_right _ _))
  let F_poly : Complex.polydiscOpens δ → Complex.polydiscOpens φ₁.ε :=
    fun w ↦ ⟨F w.1, hF_in w.1 (hδ_sub w.1 w.2).1⟩
  have hF_poly : ContMDiff 𝓘₂ 𝓘₂ ω F_poly := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    (contMDiff_opens_comp_contDiffOn hF_cd fun w hw ↦ (hδ_sub w hw).1)
  let F_punct : Complex.puncturedPolydiscOpens δ → Complex.puncturedPolydiscOpens φ₁.ε :=
    fun w ↦ ⟨F w.1, (hF_in w.1 (hδ_sub w.1 ⟨w.2.1, w.2.2.2⟩).1).1,
      fun h0 ↦ w.2.2.1 ((hF_zero_iff w.1 (hδ_sub w.1 ⟨w.2.1, w.2.2.2⟩).1).mp h0),
      (hF_in w.1 (hδ_sub w.1 ⟨w.2.1, w.2.2.2⟩).1).2⟩
  have hF_punct : ContMDiff 𝓘₂ 𝓘₂ ω F_punct := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    (contMDiff_opens_comp_contDiffOn hF_cd fun w (hw : w ∈ (Complex.puncturedPolydiscOpens δ :
      Set ℂ²)) ↦ (hδ_sub w ⟨hw.1, hw.2.2⟩).1)
  have hpb_η : η.pullback ψ₂'.contMDiff_restrictPunctured =
      (η.pullback φ₁.contMDiff_restrictPunctured).pullback hF_punct := by
    rw [← Complex.HolomorphicOneForm.pullback_comp hF_punct φ₁.contMDiff_restrictPunctured η]
    exact pullback_fun_congr ψ₂'.contMDiff_restrictPunctured
      (φ₁.contMDiff_restrictPunctured.comp hF_punct)
      (funext fun w ↦ Subtype.ext <| (hF_comm w.1 (hδ_sub w.1 ⟨w.2.1, w.2.2.2⟩).1).symm) η
  let u_poly : Complex.polydiscOpens δ → ℂ := fun w ↦ u w.1
  have hu_poly := contMDiff_opens_comp_contDiffOn hu_cd (U := Complex.polydiscOpens δ)
    fun w hw ↦ (hδ_sub w hw).1
  have hu_poly_ne : ∀ w : Complex.polydiscOpens δ, u_poly w ≠ 0 := fun w ↦ (hδ_sub w.1 w.2).2
  have hh_punct : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ) ω (fun w : Complex.puncturedPolydiscOpens δ ↦
      (F_punct w).1 0) :=
    proj0.contDiff.contMDiff.comp ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mpr hF_punct)
  have hdlog_F : (Complex.dlogFirstCoord φ₁.ε).pullback hF_punct = Complex.dlogFirstCoord δ +
      Complex.restrictPolydisc δ (Complex.dlogOfNonvanishing hu_poly hu_poly_ne) := by
    rw [pullback_dlogFirstCoord_eq_dlogOfNonvanishing hF_punct]
    simpa using Complex.dlogOfNonvanishing_firstCoord_pow_mul (a := 1) hu_poly hu_poly_ne
      hh_punct (fun w ↦ (F_punct w).2.2.1) (fun w ↦ by
        simpa [u_poly, F_punct, f₀, pow_one] using hu_fac w.1 (hδ_sub w.1 ⟨w.2.1, w.2.2.2⟩).1)
  refine ⟨δ, hδ, hδ_le_δ₀.trans (min_le_right _ _),
    c₁ • Complex.dlogOfNonvanishing hu_poly hu_poly_ne + θ₁.pullback hF_poly, ?_⟩
  rw [hpb_η, h₁, show (c₁ • Complex.dlogFirstCoord φ₁.ε + Complex.restrictPolydisc φ₁.ε θ₁
      ).pullback hF_punct = c₁ • (Complex.dlogFirstCoord φ₁.ε).pullback hF_punct +
        (Complex.restrictPolydisc φ₁.ε θ₁).pullback hF_punct from by ext z v; simp,
    hdlog_F, pullback_restrictPolydisc hF_poly hF_punct (fun _ ↦ rfl) θ₁,
    Complex.restrictPolydisc_add, Complex.restrictPolydisc_smul, smul_add, add_assoc]

/-- **Overlap residue invariance**: if two adapted line charts `φ₁, φ₂` for `L(ℓ)` intersect at a
point `p ∈ L(ℓ)`, then the logarithmic residue of any `η` at `φ₁` equals its residue at `φ₂`. -/
theorem adaptedLineChart_residue_eq_of_mem_inter {r : ℕ} {hr8 : r ≤ 8} {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} {ℓ : ℤ × (Fin r → ℤ)} {x₁ x₂ : ComplexPlaneBlowup pts}
    (φ₁ : AdaptedLineChart hr8 hgp ℓ x₁) (φ₂ : AdaptedLineChart hr8 hgp ℓ x₂)
    {p : ComplexPlaneBlowup pts}
    (hp : p ∈ Set.range φ₁.toFun ∩ Set.range φ₂.toFun ∩ delPezzoLine hr8 hgp ℓ)
    {η : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)} {c₁ c₂ : ℂ}
    {θ₁ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ₁.ε)}
    {θ₂ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ₂.ε)}
    (h₁ : η.pullback φ₁.contMDiff_restrictPunctured =
      c₁ • Complex.dlogFirstCoord φ₁.ε + Complex.restrictPolydisc φ₁.ε θ₁)
    (h₂ : η.pullback φ₂.contMDiff_restrictPunctured =
      c₂ • Complex.dlogFirstCoord φ₂.ε + Complex.restrictPolydisc φ₂.ε θ₂) : c₁ = c₂ := by
  obtain ⟨⟨hp₁, z₂, rfl⟩, hp_line⟩ := hp
  have hz₂_eq : z₂ = ⟨![0, z₂.1 1], by simp [φ₂.hε, z₂.2.2]⟩ :=
    Subtype.ext (by ext i; fin_cases i <;> simp [(φ₂.mem_line_iff z₂).mp hp_line])
  obtain ⟨δ, hδ, hδε, _, htr₁⟩ :=
    adaptedLineChart_transfer_of_mem_inter φ₁ φ₂ z₂.2.2 (hz₂_eq ▸ ⟨hp₁, hp_line⟩) h₁
  obtain ⟨_, htr₂⟩ := pullback_shift_punctured φ₂ z₂.2.2 hδ hδε h₂
  exact Complex.eq_of_dlogFirstCoord_add_restrictPolydisc_eq hδ (htr₁.symm.trans htr₂)

end OverlapResidueInvariance

/-! ### 3. Logarithmic Forms, Poincaré Residue Map, Integral Lattice, and Weyl Equivariance -/

section LogFormsAndPoincareResidue

/-- A holomorphic `1`-form `η` on `delPezzoLineComplement hr8 hgp` has logarithmic poles along
the configuration of geometric `(-1)`-lines if `η` is closed and around every point of every
smooth locus `delPezzoLineSmoothLocus hr8 hgp ℓ` decomposes in some adapted chart as
`c • dz₀ / z₀ + θ`. -/
def HasLogarithmicPolesAlongLines {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts)
    (η : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)) : Prop :=
  Complex.IsClosedForm η ∧ ∀ ℓ : ℤ × (Fin r → ℤ), IsDelPezzoMinusOne r ℓ →
    ∀ x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ,
      ∃ (φ : AdaptedLineChart hr8 hgp ℓ x) (c : ℂ)
        (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
        η.pullback φ.contMDiff_restrictPunctured =
          c • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ

theorem hasLogarithmicPolesAlongLines_def {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts)
    (η : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)) :
    HasLogarithmicPolesAlongLines hr8 hgp η ↔ Complex.IsClosedForm η ∧
      ∀ ℓ : ℤ × (Fin r → ℤ), IsDelPezzoMinusOne r ℓ → ∀ x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ,
        ∃ (φ : AdaptedLineChart hr8 hgp ℓ x) (c : ℂ)
          (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
          η.pullback φ.contMDiff_restrictPunctured =
            c • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := Iff.rfl

section
variable {r : ℕ} {hr8 : r ≤ 8} {pts : Fin r ↪ ℙ²} {hgp : IsInDelPezzoGeneralPosition pts}

private lemma pullback_recenter_logDecomp {ℓ : ℤ × (Fin r → ℤ)} {y x : ComplexPlaneBlowup pts}
    (hxy : y = x) (ψ₀ : AdaptedLineChart hr8 hgp ℓ y)
    {η : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)} {c : ℂ}
    {θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens ψ₀.ε)}
    (hdec : η.pullback ψ₀.contMDiff_restrictPunctured =
      c • Complex.dlogFirstCoord ψ₀.ε + Complex.restrictPolydisc ψ₀.ε θ) :
    ∃ (ψ : AdaptedLineChart hr8 hgp ℓ x)
      (θ' : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens ψ.ε)),
      η.pullback ψ.contMDiff_restrictPunctured =
        c • Complex.dlogFirstCoord ψ.ε + Complex.restrictPolydisc ψ.ε θ' := hxy ▸ ⟨ψ₀, θ, hdec⟩

private lemma exists_common_adaptedLineChart_add {ℓ : ℤ × (Fin r → ℤ)}
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ)
    {η₁ η₂ : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)}
    {φ₁ φ₂ : AdaptedLineChart hr8 hgp ℓ x} {c₁ c₂ : ℂ}
    {θ₁ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ₁.ε)}
    {θ₂ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ₂.ε)}
    (hdec₁ : η₁.pullback φ₁.contMDiff_restrictPunctured =
      c₁ • Complex.dlogFirstCoord φ₁.ε + Complex.restrictPolydisc φ₁.ε θ₁)
    (hdec₂ : η₂.pullback φ₂.contMDiff_restrictPunctured =
      c₂ • Complex.dlogFirstCoord φ₂.ε + Complex.restrictPolydisc φ₂.ε θ₂) :
    ∃ (ψ : AdaptedLineChart hr8 hgp ℓ x)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens ψ.ε)),
      (η₁ + η₂).pullback ψ.contMDiff_restrictPunctured =
        (c₁ + c₂) • Complex.dlogFirstCoord ψ.ε + Complex.restrictPolydisc ψ.ε θ := by
  have ha₂ : ‖(0 : ℂ)‖ < φ₂.ε := by simpa using φ₂.hε
  have hpt_eq : φ₂.toFun ⟨![0, 0], by simp [φ₂.hε]⟩ = x := by
    rw [show (⟨![0, 0], by simp [φ₂.hε]⟩ : Complex.polydiscOpens φ₂.ε) = ⟨0, by simp [φ₂.hε]⟩
      from Subtype.ext (by ext i; fin_cases i <;> simp), φ₂.map_zero]
  have hp : φ₂.toFun ⟨![0, 0], by simp [φ₂.hε]⟩ ∈ Set.range φ₁.toFun ∩ delPezzoLine hr8 hgp ℓ :=
    ⟨⟨⟨0, by simp [φ₁.hε]⟩, φ₁.map_zero.trans hpt_eq.symm⟩, by rw [hpt_eq]; exact hx.1⟩
  obtain ⟨δ, hδ, hδε, θ₁', htr₁⟩ := adaptedLineChart_transfer_of_mem_inter φ₁ φ₂ ha₂ hp hdec₁
  obtain ⟨θ₂', htr₂⟩ := pullback_shift_punctured φ₂ ha₂ hδ hδε hdec₂
  have hsum : (η₁ + η₂).pullback ((φ₂.shift ha₂).shrink hδ hδε).contMDiff_restrictPunctured =
      (c₁ + c₂) • Complex.dlogFirstCoord δ + Complex.restrictPolydisc δ (θ₁' + θ₂') := by
    rw [show (η₁ + η₂).pullback ((φ₂.shift ha₂).shrink hδ hδε).contMDiff_restrictPunctured =
        η₁.pullback ((φ₂.shift ha₂).shrink hδ hδε).contMDiff_restrictPunctured +
        η₂.pullback ((φ₂.shift ha₂).shrink hδ hδε).contMDiff_restrictPunctured
      from by ext z v; simp, htr₁, htr₂, Complex.restrictPolydisc_add, add_smul]; abel
  exact pullback_recenter_logDecomp hpt_eq ((φ₂.shift ha₂).shrink hδ hδε) hsum

end

/-- The `ℂ`-vector space `H⁰(X_r, Ω¹_{X_r}(log L_r))` of closed holomorphic `1`-forms on
`Y_r = X_r \ L_r` with logarithmic poles along all geometric `(-1)`-lines ($3 \le r \le 8$). -/
noncomputable def DelPezzoLogFormSpace {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    Submodule ℂ (Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)) where
  carrier := {η | HasLogarithmicPolesAlongLines hr8 hgp η}
  zero_mem' := ⟨Complex.isClosedForm_zero, fun ℓ hℓ x hx ↦
    let ⟨φ⟩ := exists_adaptedLineChart hr3 hr8 hgp hℓ hx; ⟨φ, 0, 0, by ext z v; simp⟩⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, fun ℓ hℓ x hx ↦
    let ⟨_, _, _, hdec₁⟩ := h₁.2 ℓ hℓ x hx; let ⟨_, _, _, hdec₂⟩ := h₂.2 ℓ hℓ x hx
    let ⟨ψ, θ, hsum⟩ := exists_common_adaptedLineChart_add hx hdec₁ hdec₂; ⟨ψ, _, θ, hsum⟩⟩
  smul_mem' c η hη := ⟨hη.1.smul c, fun ℓ hℓ x hx ↦ by
    obtain ⟨φ, c₀, θ, hdec⟩ := hη.2 ℓ hℓ x hx; refine ⟨φ, c * c₀, c • θ, ?_⟩
    rw [show (c • η).pullback φ.contMDiff_restrictPunctured =
        c • η.pullback φ.contMDiff_restrictPunctured from by ext z v; simp,
      hdec, smul_add, smul_smul, Complex.restrictPolydisc_smul]⟩

@[simp, grind =] theorem mem_delPezzoLogFormSpace_iff {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (η : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)) :
    η ∈ DelPezzoLogFormSpace hr3 hr8 hgp ↔ HasLogarithmicPolesAlongLines hr8 hgp η := Iff.rfl

section
variable {r : ℕ} {hr3 : 3 ≤ r} {hr8 : r ≤ 8} {pts : Fin r ↪ ℙ²}
  {hgp : IsInDelPezzoGeneralPosition pts}

private lemma local_residue_unique_at {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ)
    {η : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)}
    {φ₁ φ₂ : AdaptedLineChart hr8 hgp ℓ x} {c₁ c₂ : ℂ}
    {θ₁ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ₁.ε)}
    {θ₂ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ₂.ε)}
    (h₁ : η.pullback φ₁.contMDiff_restrictPunctured =
      c₁ • Complex.dlogFirstCoord φ₁.ε + Complex.restrictPolydisc φ₁.ε θ₁)
    (h₂ : η.pullback φ₂.contMDiff_restrictPunctured =
      c₂ • Complex.dlogFirstCoord φ₂.ε + Complex.restrictPolydisc φ₂.ε θ₂) : c₁ = c₂ :=
  adaptedLineChart_residue_eq_of_mem_inter φ₁ φ₂
    ⟨⟨⟨⟨0, by simp [φ₁.hε]⟩, φ₁.map_zero⟩, ⟨⟨0, by simp [φ₂.hε]⟩, φ₂.map_zero⟩⟩, hx.1⟩ h₁ h₂

private lemma local_residue_const_on_chart {ℓ : ℤ × (Fin r → ℤ)} {x₀ y : ComplexPlaneBlowup pts}
    (φ₀ : AdaptedLineChart hr8 hgp ℓ x₀) (hy_range : y ∈ Set.range φ₀.toFun)
    (hy_line : y ∈ delPezzoLine hr8 hgp ℓ)
    {η : Complex.HolomorphicOneForm ℂ² (delPezzoLineComplement hr8 hgp)} {c₀ : ℂ}
    {θ₀ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ₀.ε)}
    (h₀ : η.pullback φ₀.contMDiff_restrictPunctured =
      c₀ • Complex.dlogFirstCoord φ₀.ε + Complex.restrictPolydisc φ₀.ε θ₀) :
    ∃ (φ : AdaptedLineChart hr8 hgp ℓ y)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      η.pullback φ.contMDiff_restrictPunctured =
        c₀ • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := by
  obtain ⟨z, rfl⟩ := hy_range
  have hz_eq : z = ⟨![0, z.1 1], by simp [φ₀.hε, z.2.2]⟩ :=
    Subtype.ext (by ext i; fin_cases i <;> simp [(φ₀.mem_line_iff z).mp hy_line])
  obtain ⟨_, htr⟩ := pullback_shift_punctured φ₀ z.2.2 (sub_pos.mpr z.2.2) le_rfl h₀
  exact pullback_recenter_logDecomp (congrArg φ₀.toFun hz_eq.symm)
    ((φ₀.shift z.2.2).shrink (sub_pos.mpr z.2.2) le_rfl) htr

private lemma existsUnique_poincareResidue (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (hgp : IsInDelPezzoGeneralPosition pts) (η : DelPezzoLogFormSpace hr3 hr8 hgp)
    (ℓ : delPezzoMinusOneFinset r) :
    ∃! c : ℂ, ∃ x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ.1,
      ∃ (φ : AdaptedLineChart hr8 hgp ℓ.1 x)
        (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
        η.1.pullback φ.contMDiff_restrictPunctured =
          c • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ := by
  have hℓ := (mem_delPezzoMinusOneFinset_iff hr8).mp ℓ.2
  obtain ⟨x₀, hx₀⟩ := nonempty_delPezzoLineSmoothLocus hr3 hr8 hgp hℓ
  obtain ⟨φ₀, c₀, θ₀, hdec₀⟩ := η.2.2 ℓ.1 hℓ x₀ hx₀
  have : ConnectedSpace (delPezzoLineSmoothLocus hr8 hgp ℓ.1) :=
    Subtype.connectedSpace (isConnected_delPezzoLineSmoothLocus hr3 hr8 hgp hℓ)
  let S : Set (delPezzoLineSmoothLocus hr8 hgp ℓ.1) :=
    {x | ∃ (φ : AdaptedLineChart hr8 hgp ℓ.1 x.1)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      η.1.pullback φ.contMDiff_restrictPunctured =
        c₀ • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ}
  have hS_open : IsOpen S := isOpen_iff_forall_mem_open.mpr fun x ⟨φ, _, hdec⟩ ↦
    ⟨Subtype.val ⁻¹' Set.range φ.toFun, fun y hy ↦ local_residue_const_on_chart φ hy y.2.1 hdec,
      φ.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val, ⟨⟨0, by simp [φ.hε]⟩,
      φ.map_zero⟩⟩
  have hSc_open : IsOpen Sᶜ := isOpen_iff_forall_mem_open.mpr fun x hx ↦ by
    obtain ⟨φ, c, _, hdec⟩ := η.2.2 ℓ.1 hℓ x.1 x.2
    refine ⟨Subtype.val ⁻¹' Set.range φ.toFun, fun y hy ⟨_, _, hdecy'⟩ ↦ ?_,
      φ.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val, ⟨⟨0, by simp [φ.hε]⟩,
      φ.map_zero⟩⟩
    obtain ⟨_, _, hdecy⟩ := local_residue_const_on_chart φ hy y.2.1 hdec
    have hc : c = c₀ := local_residue_unique_at y.2 hdecy hdecy'; subst hc; exact hx ⟨φ, _, hdec⟩
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩ ⟨⟨x₀, hx₀⟩, φ₀, θ₀, hdec₀⟩
  refine ⟨c₀, ⟨x₀, hx₀, φ₀, θ₀, hdec₀⟩, fun c ⟨x, hx, φ, θ, hdec⟩ ↦ ?_⟩
  obtain ⟨φ', θ', hdec'⟩ := hS_univ ▸ Set.mem_univ (⟨x, hx⟩ : delPezzoLineSmoothLocus hr8 hgp ℓ.1)
  exact local_residue_unique_at hx hdec hdec'

private noncomputable def rawPoincareResidue (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (hgp : IsInDelPezzoGeneralPosition pts) (η : DelPezzoLogFormSpace hr3 hr8 hgp)
    (ℓ : delPezzoMinusOneFinset r) : ℂ :=
  Classical.choose (existsUnique_poincareResidue hr3 hr8 hgp η ℓ).exists

private lemma rawPoincareResidue_eq (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    (hgp : IsInDelPezzoGeneralPosition pts) (η : DelPezzoLogFormSpace hr3 hr8 hgp)
    (ℓ : delPezzoMinusOneFinset r) {x : ComplexPlaneBlowup pts}
    (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ.1) (φ : AdaptedLineChart hr8 hgp ℓ.1 x) (c : ℂ)
    (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε))
    (hdec : η.1.pullback φ.contMDiff_restrictPunctured =
      c • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ) :
    rawPoincareResidue hr3 hr8 hgp η ℓ = c :=
  (existsUnique_poincareResidue hr3 hr8 hgp η ℓ).unique
    (Classical.choose_spec (existsUnique_poincareResidue hr3 hr8 hgp η ℓ).exists)
    ⟨x, hx, φ, θ, hdec⟩

end

/-- The `ℂ`-linear Poincaré residue map sending a logarithmic `1`-form `η ∈ H⁰(X_r, Ω¹(log L_r))`
to its tuple of constant local residues along all `(-1)`-lines $\ell \in \mathcal{E}(r)$. -/
noncomputable def delPezzoPoincareResidue {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) :
    DelPezzoLogFormSpace hr3 hr8 hgp →ₗ[ℂ] (delPezzoMinusOneFinset r → ℂ) where
  toFun := rawPoincareResidue hr3 hr8 hgp
  map_add' η₁ η₂ := by
    ext ℓ; have hℓ := (mem_delPezzoMinusOneFinset_iff hr8).mp ℓ.2
    obtain ⟨x₀, hx₀⟩ := nonempty_delPezzoLineSmoothLocus hr3 hr8 hgp hℓ
    obtain ⟨φ₁, c₁, θ₁, hdec₁⟩ := η₁.2.2 ℓ.1 hℓ x₀ hx₀
    obtain ⟨φ₂, c₂, θ₂, hdec₂⟩ := η₂.2.2 ℓ.1 hℓ x₀ hx₀
    obtain ⟨ψ, θ, hsum⟩ := exists_common_adaptedLineChart_add hx₀ hdec₁ hdec₂
    rw [Pi.add_apply, rawPoincareResidue_eq hr3 hr8 hgp _ ℓ hx₀ ψ _ θ hsum,
      rawPoincareResidue_eq hr3 hr8 hgp η₁ ℓ hx₀ φ₁ c₁ θ₁ hdec₁,
      rawPoincareResidue_eq hr3 hr8 hgp η₂ ℓ hx₀ φ₂ c₂ θ₂ hdec₂]
  map_smul' a η := by
    ext ℓ; have hℓ := (mem_delPezzoMinusOneFinset_iff hr8).mp ℓ.2
    obtain ⟨x₀, hx₀⟩ := nonempty_delPezzoLineSmoothLocus hr3 hr8 hgp hℓ
    obtain ⟨φ, c, θ, hdec⟩ := η.2.2 ℓ.1 hℓ x₀ hx₀
    have hsm : (a • η).1.pullback φ.contMDiff_restrictPunctured =
        (a * c) • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε (a • θ) := by
      change (a • η.1).pullback φ.contMDiff_restrictPunctured = _
      rw [show (a • η.1).pullback φ.contMDiff_restrictPunctured = a • η.1.pullback
        φ.contMDiff_restrictPunctured from by ext z v; simp, hdec, smul_add, smul_smul,
        Complex.restrictPolydisc_smul]
    rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, rawPoincareResidue_eq hr3 hr8 hgp _ ℓ hx₀
      φ _ (a • θ) hsm, rawPoincareResidue_eq hr3 hr8 hgp η ℓ hx₀ φ c θ hdec]

/-- Any adapted chart decomposition `c • dz₀ / z₀ + θ` at any `x ∈ L(ℓ)°` computes the global
Poincaré residue `delPezzoPoincareResidue hr3 hr8 hgp η ℓ = c`. -/
theorem delPezzoPoincareResidue_eq_of_adaptedLineChart {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (η : DelPezzoLogFormSpace hr3 hr8 hgp) (ℓ : delPezzoMinusOneFinset r)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ delPezzoLineSmoothLocus hr8 hgp ℓ.1)
    (φ : AdaptedLineChart hr8 hgp ℓ.1 x) (c : ℂ)
    (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε))
    (hdec : η.1.pullback φ.contMDiff_restrictPunctured =
      c • Complex.dlogFirstCoord φ.ε + Complex.restrictPolydisc φ.ε θ) :
    delPezzoPoincareResidue hr3 hr8 hgp η ℓ = c :=
  rawPoincareResidue_eq hr3 hr8 hgp η ℓ hx φ c θ hdec

/-- The `ℤ`-lattice of logarithmic `1`-forms on `Y_r` whose Poincaré residues along all
`(-1)`-lines lie in `ℤ`. -/
noncomputable def delPezzoIntegralLogFormSpace {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) :
    Submodule ℤ (DelPezzoLogFormSpace hr3 hr8 hgp) where
  carrier := {η | ∀ ℓ : delPezzoMinusOneFinset r,
    ∃ n : ℤ, delPezzoPoincareResidue hr3 hr8 hgp η ℓ = (n : ℂ)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' h₁ h₂ ℓ :=
    let ⟨n₁, hn₁⟩ := h₁ ℓ; let ⟨n₂, hn₂⟩ := h₂ ℓ; ⟨n₁ + n₂, by simp [hn₁, hn₂]⟩
  smul_mem' a η hη ℓ := let ⟨n, hn⟩ := hη ℓ
    ⟨a * n, by rw [map_zsmul, Pi.smul_apply, hn, zsmul_eq_mul, Int.cast_mul]⟩

@[simp, grind =] theorem mem_delPezzoIntegralLogFormSpace_iff {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (η : DelPezzoLogFormSpace hr3 hr8 hgp) :
    η ∈ delPezzoIntegralLogFormSpace hr3 hr8 hgp ↔ ∀ ℓ : delPezzoMinusOneFinset r,
      ∃ n : ℤ, delPezzoPoincareResidue hr3 hr8 hgp η ℓ = (n : ℂ) := Iff.rfl

/-- The `ℤ`-linear integral Poincaré residue homomorphism
`delPezzoIntegralLogFormSpace hr3 hr8 hgp →ₗ[ℤ] (delPezzoMinusOneFinset r → ℤ)`. -/
noncomputable def delPezzoPoincareResidueInt {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) :
    delPezzoIntegralLogFormSpace hr3 hr8 hgp →ₗ[ℤ] (delPezzoMinusOneFinset r → ℤ) where
  toFun η ℓ := Classical.choose (η.2 ℓ)
  map_add' η₁ η₂ := by
    ext ℓ; apply Int.cast_injective (α := ℂ); simp only [Pi.add_apply, Int.cast_add]
    rw [← Classical.choose_spec ((η₁ + η₂).2 ℓ), ← Classical.choose_spec (η₁.2 ℓ),
      ← Classical.choose_spec (η₂.2 ℓ)]
    exact (map_add (delPezzoPoincareResidue hr3 hr8 hgp) η₁.1 η₂.1).symm ▸ rfl
  map_smul' a η := by
    ext ℓ; apply Int.cast_injective (α := ℂ)
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Int.cast_mul]
    rw [← Classical.choose_spec ((a • η).2 ℓ), ← Classical.choose_spec (η.2 ℓ)]
    change delPezzoPoincareResidue hr3 hr8 hgp (a • η.1) ℓ = _; simp [zsmul_eq_mul]

@[simp, grind =] theorem coe_delPezzoPoincareResidueInt {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (η : delPezzoIntegralLogFormSpace hr3 hr8 hgp) (ℓ : delPezzoMinusOneFinset r) :
    (delPezzoPoincareResidueInt hr3 hr8 hgp η ℓ : ℂ) =
      delPezzoPoincareResidue hr3 hr8 hgp η.1 ℓ :=
  (Classical.choose_spec (η.2 ℓ)).symm

private lemma pullback_weylWord_restrictPunctured {r : ℕ} {hr8 : r ≤ 8} {pts : Fin r ↪ ℙ²}
    {hgp : IsInDelPezzoGeneralPosition pts} (w : DelPezzoWeylWord r) {ℓ : ℤ × (Fin r → ℤ)}
    {x : ComplexPlaneBlowup pts} (φ' : AdaptedLineChart hr8
      (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) (w.eval.1 ℓ)
      (weylWordBlowupEquiv hr8 hgp w x))
    (η : Complex.HolomorphicOneForm ℂ²
      (delPezzoLineComplement hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w))) :
    (η.pullback (weylWordLineComplementEquiv hr8 hgp w).contMDiff).pullback
        (pullAdaptedChartBackByWeylWord w φ').contMDiff_restrictPunctured =
      η.pullback φ'.contMDiff_restrictPunctured := by
  let φ := pullAdaptedChartBackByWeylWord w φ'
  rw [← Complex.HolomorphicOneForm.pullback_comp φ.contMDiff_restrictPunctured
    (weylWordLineComplementEquiv hr8 hgp w).contMDiff η]
  exact pullback_fun_congr _ φ'.contMDiff_restrictPunctured (funext fun z ↦ Subtype.ext <| by
    simp only [Function.comp_apply, val_weylWordLineComplementEquiv,
      AdaptedLineChart.val_restrictPunctured]
    exact (weylWordBlowupEquiv hr8 hgp w).apply_symm_apply _) η

/-- Pullback along a Weyl-word biholomorphism `weylWordLineComplementEquiv hr8 hgp w` preserves
`DelPezzoLogFormSpace`. -/
theorem pullback_weylWordLineComplementEquiv_mem_delPezzoLogFormSpace {r : ℕ} (hr3 : 3 ≤ r)
    (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (w : DelPezzoWeylWord r)
    {η : Complex.HolomorphicOneForm ℂ²
      (delPezzoLineComplement hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w))}
    (hη : η ∈ DelPezzoLogFormSpace hr3 hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w)) :
    η.pullback (weylWordLineComplementEquiv hr8 hgp w).contMDiff ∈
      DelPezzoLogFormSpace hr3 hr8 hgp := by
  rw [mem_delPezzoLogFormSpace_iff] at hη ⊢; refine ⟨hη.1.pullback _, fun ℓ hℓ x hx ↦ ?_⟩
  obtain ⟨φ', c, θ', hdec'⟩ := hη.2 (w.eval.1 ℓ)
    ((isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff w.eval.2 ℓ).mpr hℓ) _
    ((weylWord_mem_smoothLocus_iff hr8 hgp w).mpr hx)
  exact ⟨pullAdaptedChartBackByWeylWord w φ', c, θ',
    (pullback_weylWord_restrictPunctured w φ' η).trans hdec'⟩

/-- Weyl-group equivariance of the Poincaré residue map: the residue of `w^* η` along `ℓ` equals
the residue of `η` along `w • ℓ`. -/
theorem delPezzoPoincareResidue_pullback_weylWordLineComplementEquiv {r : ℕ} (hr3 : 3 ≤ r)
    (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (w : DelPezzoWeylWord r)
    (η : DelPezzoLogFormSpace hr3 hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w))
    (ℓ : delPezzoMinusOneFinset r) :
    delPezzoPoincareResidue hr3 hr8 hgp
        ⟨η.1.pullback (weylWordLineComplementEquiv hr8 hgp w).contMDiff,
          pullback_weylWordLineComplementEquiv_mem_delPezzoLogFormSpace hr3 hr8 hgp w η.2⟩ ℓ =
      delPezzoPoincareResidue hr3 hr8 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w) η
        ⟨w.eval.1 ℓ.1, (mem_delPezzoMinusOneFinset_iff hr8).mpr
          ((isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff w.eval.2 ℓ.1).mpr
            ((mem_delPezzoMinusOneFinset_iff hr8).mp ℓ.2))⟩ := by
  have hℓ := (mem_delPezzoMinusOneFinset_iff hr8).mp ℓ.2
  obtain ⟨x, hx⟩ := nonempty_delPezzoLineSmoothLocus hr3 hr8 hgp hℓ
  have hx' := (weylWord_mem_smoothLocus_iff hr8 hgp w).mpr hx
  obtain ⟨φ', c, θ', hdec'⟩ := η.2.2 (w.eval.1 ℓ.1)
    ((isDelPezzoMinusOne_of_mem_delPezzoWeylGroup_iff w.eval.2 ℓ.1).mpr hℓ) _ hx'
  rw [delPezzoPoincareResidue_eq_of_adaptedLineChart hr3 hr8 hgp _ ℓ hx
      (pullAdaptedChartBackByWeylWord w φ') c θ'
      ((pullback_weylWord_restrictPunctured w φ' η.1).trans hdec'),
    delPezzoPoincareResidue_eq_of_adaptedLineChart hr3 hr8 _ η _ hx' φ' c θ' hdec']

end LogFormsAndPoincareResidue

/-! ### 4. Residue Injectivity and Period Nondegeneracy -/

section ResidueInjectivityAndPeriods

private lemma contMDiffAt_extChartAt_symm {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ² M]
    [IsManifold 𝓘₂ ω M] (p : M) {z : ℂ²} (hz : z ∈ (extChartAt 𝓘₂ p).target) :
    ContMDiffAt 𝓘₂ 𝓘₂ ω (extChartAt 𝓘₂ p).symm z :=
  (contMDiffOn_extChartAt_symm (I := 𝓘₂) (n := ω) p z hz).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)

private lemma contDiffWithinAt_chartExpr_pullLoc {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ² M] [IsManifold 𝓘₂ ω M] {U : TopologicalSpace.Opens ℙ²}
    (α : Complex.HolomorphicOneForm ℂ² M) {V : Set U} (hV : IsOpen V)
    {g : U → M} (hg : ∀ q ∈ V, ContMDiffAt 𝓘₂ 𝓘₂ ω g q) (q₀ : U)
    {z₀ : ℂ²} (hz₀ : z₀ ∈ (extChartAt 𝓘₂ q₀).target) (hz₀V : (extChartAt 𝓘₂ q₀).symm z₀ ∈ V) :
    ContDiffWithinAt ℂ ω (Complex.HolomorphicOneForm.chartExpr
      (fun q : U ↦ (α (g q)).comp (mfderiv 𝓘₂ 𝓘₂ g q)) q₀) (extChartAt 𝓘₂ q₀).target z₀ := by
  let eU := extChartAt 𝓘₂ q₀; let q₁ := eU.symm z₀; let eM := extChartAt 𝓘₂ (g q₁)
  let s : Set ℂ² := eU.target ∩ eU.symm ⁻¹' (V ∩ g ⁻¹' eM.source)
  have hs_open : IsOpen s := (continuousOn_extChartAt_symm q₀).isOpen_inter_preimage
    (isOpen_extChartAt_target q₀) (isOpen_iff_mem_nhds.mpr fun q ⟨hqV, hqe⟩ ↦
      Filter.inter_mem (hV.mem_nhds hqV) ((hg q hqV).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (g q₁)).mem_nhds hqe)))
  have hzs : z₀ ∈ s := ⟨hz₀, hz₀V, mem_extChartAt_source (g q₁)⟩
  let ψ : ℂ² → ℂ² := eM ∘ g ∘ eU.symm
  have hψ : ContDiffOn ℂ ω ψ s := fun w hw ↦ by
    have h3 : ContMDiffAt 𝓘₂ 𝓘₂ ω eM (g (eU.symm w)) := contMDiffAt_extChartAt' (I := 𝓘₂)
      (x := g q₁) (by rw [← extChartAt_source (I := 𝓘₂)]; exact hw.2.2)
    simpa [ψ, contMDiffWithinAt_iff_contDiffWithinAt] using (h3.comp w ((hg (eU.symm w)
      hw.2.1).comp w (contMDiffAt_extChartAt_symm q₀ hw.1))).contMDiffWithinAt (s := s)
  have heq : EqOn (Complex.HolomorphicOneForm.chartExpr
        (fun q : U ↦ (α (g q)).comp (mfderiv 𝓘₂ 𝓘₂ g q)) q₀)
      (fun w ↦ (α.inChartAt (g q₁) (ψ w)).comp (fderiv ℂ ψ w)) s := fun w hw ↦ by
    ext v; simp only [Complex.HolomorphicOneForm.chartExpr_apply, ContinuousLinearMap.comp_apply]
    have hev : eM.symm ∘ ψ =ᶠ[𝓝 w] g ∘ eU.symm :=
      Filter.eventually_of_mem (hs_open.mem_nhds hw) fun _ hu ↦ eM.left_inv hu.2.2
    rw [← mfderiv_comp_val (hg (eU.symm w) hw.2.1) (contMDiffAt_extChartAt_symm q₀ hw.1)]
    refine (form_apply_congr_eventuallyEq α.toFun hev.symm _).trans ?_
    rw [mfderiv_comp_val (f := ψ) (x := w) (contMDiffAt_extChartAt_symm (g q₁)
        (eM.map_source hw.2.2)) (hψ.contDiffAt (hs_open.mem_nhds hw)).contMDiffAt,
      show mfderiv 𝓘₂ 𝓘₂ ψ w ((tangentSpaceCastModel 𝓘₂ w).symm v) =
        (tangentSpaceCastModel 𝓘₂ (ψ w)).symm (fderiv ℂ ψ w v) by rw [mfderiv_eq_fderiv]; rfl]
    rfl
  have hclm : ContDiffOn ℂ ω (fun w ↦ (α.inChartAt (g q₁) (ψ w)).comp (fderiv ℂ ψ w)) s :=
    ((α.contDiffOn_chartExpr _).comp hψ fun _ hw ↦ eM.map_source hw.2.2).clm_comp
      ((hψ.fderivWithin hs_open.uniqueDiffOn (m := ω) (n := ω) (by simp)).congr
        fun w hw ↦ (fderivWithin_of_isOpen hs_open hw).symm)
  exact (((hclm z₀ hzs).contDiffAt (hs_open.mem_nhds hzs)).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (hs_open.mem_nhds hzs))).contDiffWithinAt

private lemma contDiffWithinAt_chartExpr_of_eqOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ² M] [IsManifold 𝓘₂ ω M] {U : TopologicalSpace.Opens ℙ²}
    {f : (q : U) → TangentSpace 𝓘₂ q →L[ℂ] ℂ} (α : Complex.HolomorphicOneForm ℂ² M)
    {V : Set U} (hV : IsOpen V) {g : U → M} (hg : ∀ q ∈ V, ContMDiffAt 𝓘₂ 𝓘₂ ω g q)
    (heq : ∀ q ∈ V, f q = (α (g q)).comp (mfderiv 𝓘₂ 𝓘₂ g q)) (q₀ : U)
    {z₀ : ℂ²} (hz₀ : z₀ ∈ (extChartAt 𝓘₂ q₀).target) (hz₀V : (extChartAt 𝓘₂ q₀).symm z₀ ∈ V) :
    ContDiffWithinAt ℂ ω (Complex.HolomorphicOneForm.chartExpr f q₀)
      (extChartAt 𝓘₂ q₀).target z₀ := by
  have hev : Complex.HolomorphicOneForm.chartExpr f q₀ =ᶠ[𝓝 z₀]
      Complex.HolomorphicOneForm.chartExpr (fun q ↦ (α (g q)).comp (mfderiv 𝓘₂ 𝓘₂ g q)) q₀ := by
    filter_upwards [((continuousOn_extChartAt_symm q₀).isOpen_inter_preimage
      (isOpen_extChartAt_target q₀) hV).mem_nhds ⟨hz₀, hz₀V⟩] with w hw
    ext v; simp only [Complex.HolomorphicOneForm.chartExpr_apply, heq _ hw.2]
  exact (contDiffWithinAt_chartExpr_pullLoc α hV hg q₀ hz₀ hz₀V).congr_of_eventuallyEq
    (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds

private lemma chartExpr_eq_iff_eval_eq {U : TopologicalSpace.Opens ℙ²}
    (f₁ f₂ : (q : U) → TangentSpace 𝓘₂ q →L[ℂ] ℂ) (q : U) :
    Complex.HolomorphicOneForm.chartExpr f₁ q (extChartAt 𝓘₂ q q) =
      Complex.HolomorphicOneForm.chartExpr f₂ q (extChartAt 𝓘₂ q q) → f₁ q = f₂ q := by
  intro heq; ext v; let e := extChartAt 𝓘₂ q
  have hev : e.symm ∘ e =ᶠ[𝓝 q] id := Filter.eventually_of_mem
    ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q)) fun _ hu ↦ e.left_inv hu
  have hid : mfderiv 𝓘₂ 𝓘₂ e.symm (e q) (mfderiv 𝓘₂ 𝓘₂ e q v) = v := by
    rw [← mfderiv_comp_val (contMDiffAt_extChartAt_symm q (mem_extChartAt_target q))
      (contMDiffAt_extChartAt (I := 𝓘₂) (x := q)), hev.mfderiv_eq, mfderiv_id]; rfl
  have hw := congrArg (fun T : ℂ² →L[ℂ] ℂ ↦
    T (tangentSpaceCastModel 𝓘₂ (e q) (mfderiv 𝓘₂ 𝓘₂ e q v))) heq
  simp only [Complex.HolomorphicOneForm.chartExpr_apply] at hw
  have hpair : ∀ {a b : U} (_ : a = b) (u : TangentSpace 𝓘₂ a) (w' : TangentSpace 𝓘₂ b),
      HEq u w' → f₁ a u = f₂ a u → f₁ b w' = f₂ b w' := by rintro a _ rfl u _ rfl h; exact h
  exact hpair (e.left_inv (mem_extChartAt_source q)) _ v (heq_of_eq <| (congrArg
    (mfderiv 𝓘₂ 𝓘₂ e.symm (e q)) ((tangentSpaceCastModel 𝓘₂ (e q)).symm_apply_apply _)).trans hid)
    hw

/-- **Injectivity of the Poincaré residue map**: a logarithmic `1`-form on `Y_r` ($3 \le r \le 8$)
whose Poincaré residues along all `(-1)`-lines vanish is identically zero. -/
theorem delPezzoPoincareResidue_injective {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) :
    Function.Injective (delPezzoPoincareResidue hr3 hr8 hgp) := by
  classical
  rw [injective_iff_map_eq_zero]; intro η hres
  let badPairs : Set (ComplexPlaneBlowup pts) := ⋃ ℓ₁ ∈ delPezzoMinusOneFinset r,
    ⋃ ℓ₂ ∈ (delPezzoMinusOneFinset r).erase ℓ₁, delPezzoLine hr8 hgp ℓ₁ ∩ delPezzoLine hr8 hgp ℓ₂
  have hbadPairs_fin : badPairs.Finite := (delPezzoMinusOneFinset r).finite_toSet.biUnion
    fun ℓ₁ h₁ ↦ ((delPezzoMinusOneFinset r).erase ℓ₁).finite_toSet.biUnion fun ℓ₂ h₂ ↦
      finite_inter_delPezzoLine hr3 hr8 hgp ((mem_delPezzoMinusOneFinset_iff hr8).mp h₁)
        ((mem_delPezzoMinusOneFinset_iff hr8).mp (Finset.mem_of_mem_erase h₂))
        (Finset.ne_of_mem_erase h₂).symm
  let F : Set ℙ² := Set.range pts ∪ ComplexPlaneBlowup.blowdown '' badPairs
  have hF : F.Finite := (Set.finite_range pts).union (hbadPairs_fin.image _)
  let U_F : TopologicalSpace.Opens ℙ² := ⟨Fᶜ, hF.isClosed.isOpen_compl⟩
  let L : U_F → ComplexPlaneBlowup pts :=
    fun q ↦ liftFromComplement pts ⟨q.1, fun h ↦ q.2 (Or.inl h)⟩
  have hL_md : ContMDiff 𝓘₂ 𝓘₂ ω L := (contMDiff_liftFromComplement pts).comp
    ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val)
  have hL_emb : Topology.IsOpenEmbedding L := (isOpenEmbedding_liftFromComplement pts).comp
    ((blowupComplementOpens pts).isOpen.isOpenEmbedding_subtypeVal.of_comp _
      U_F.isOpen.isOpenEmbedding_subtypeVal)
  let V_Y : Set U_F := L ⁻¹' (delPezzoLineComplement hr8 hgp : Set (ComplexPlaneBlowup pts))
  have hV_Y_open : IsOpen V_Y := (delPezzoLineComplement hr8 hgp).isOpen.preimage hL_md.continuous
  have hV_Y_dense : Dense V_Y := dense_iff_inter_open.mpr fun W hWo ⟨q₀, hq₀⟩ ↦ by
    obtain ⟨_, ⟨q, hqW, rfl⟩, hxY⟩ := (dense_iff_inter_open.mp (dense_delPezzoLineComplement
      hr8 hgp)) (L '' W) (hL_emb.isOpenMap W hWo) ⟨L q₀, q₀, hq₀, rfl⟩
    exact ⟨q, hqW, hxY⟩
  let g_Y : U_F → delPezzoLineComplement hr8 hgp := Subtype.val.extend
    (fun u : (⟨V_Y, hV_Y_open⟩ : TopologicalSpace.Opens U_F) ↦ ⟨L u.1, u.2⟩)
    (fun _ ↦ Classical.arbitrary _)
  have hg_Y_eq : ∀ q (hq : q ∈ V_Y), g_Y q = ⟨L q, hq⟩ :=
    fun q hq ↦ Subtype.val_injective.extend_apply _ _ ⟨q, hq⟩
  have hg_Y_md : ∀ q ∈ V_Y, ContMDiffAt 𝓘₂ 𝓘₂ ω g_Y q := fun q hq ↦
    ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
      (hL_md.comp contMDiff_subtype_val) ⟨q, hq⟩).extend_subtypeVal _
  have hex_chart : ∀ q : U_F, q ∉ V_Y →
      ∃ (ℓ : delPezzoMinusOneFinset r) (φ : AdaptedLineChart hr8 hgp ℓ.1 (L q))
        (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
        η.1.pullback φ.contMDiff_restrictPunctured = Complex.restrictPolydisc φ.ε θ := by
    intro q hq; change L q ∉ delPezzoLineComplement hr8 hgp at hq
    rw [mem_delPezzoLineComplement_iff] at hq; push Not at hq; obtain ⟨ℓ, hℓ, hxℓ⟩ := hq
    have hsmooth : L q ∈ delPezzoLineSmoothLocus hr8 hgp ℓ := ⟨hxℓ, fun hbad ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hbad; obtain ⟨ℓ₂, h₂er, hx₂⟩ := hbad
      exact q.2 (Or.inr ⟨L q, Set.mem_iUnion₂.mpr ⟨ℓ, (mem_delPezzoMinusOneFinset_iff hr8).mpr hℓ,
        Set.mem_iUnion₂.mpr ⟨ℓ₂, h₂er, hxℓ, hx₂⟩⟩, blowdown_liftFromComplement pts _⟩)⟩
    obtain ⟨φ, c, θ, hdec⟩ := η.2.2 ℓ hℓ (L q) hsmooth
    let ℓF : delPezzoMinusOneFinset r := ⟨ℓ, (mem_delPezzoMinusOneFinset_iff hr8).mpr hℓ⟩
    have hc0 : c = 0 := (delPezzoPoincareResidue_eq_of_adaptedLineChart hr3 hr8 hgp η ℓF hsmooth
      φ c θ hdec).symm.trans (congrArg (fun f : delPezzoMinusOneFinset r → ℂ ↦ f ℓF) hres)
    rw [hc0, zero_smul, zero_add] at hdec; exact ⟨ℓF, φ, θ, hdec⟩
  let g_chart {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts}
      (φ : AdaptedLineChart hr8 hgp ℓ x) (u : U_F) : Complex.polydiscOpens φ.ε :=
    (adaptedChartPD φ).symm (L u)
  have hg_chart_md : ∀ {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts}
      (φ : AdaptedLineChart hr8 hgp ℓ x) {q : U_F}, L q ∈ Set.range φ.toFun →
      ContMDiffAt 𝓘₂ 𝓘₂ ω (g_chart φ) q :=
    fun φ _ hq ↦ adaptedChartPD_symm_comp_contMDiffAt φ (hL_md _) hq
  have hoverlap : ∀ {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts}
      (φ : AdaptedLineChart hr8 hgp ℓ x)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      η.1.pullback φ.contMDiff_restrictPunctured = Complex.restrictPolydisc φ.ε θ →
      ∀ q ∈ V_Y ∩ L ⁻¹' Set.range φ.toFun, (η.1 (g_Y q)).comp (mfderiv 𝓘₂ 𝓘₂ g_Y q) =
        (θ (g_chart φ q)).comp (mfderiv 𝓘₂ 𝓘₂ (g_chart φ) q) := fun φ θ hdec q ⟨hqY, hqφ⟩ ↦ by
    let V_int : Set U_F := V_Y ∩ L ⁻¹' Set.range φ.toFun
    have hV_int : IsOpen V_int :=
      hV_Y_open.inter (φ.isOpenEmbedding.isOpen_range.preimage hL_md.continuous)
    have hmap : ∀ u ∈ L ⁻¹' Set.range φ.toFun, φ.toFun (g_chart φ u) = L u := fun u hu ↦ by
      rw [← adaptedChartPD_coe φ]
      exact (adaptedChartPD φ).right_inv (by rw [adaptedChartPD_target]; exact hu)
    have h_punct : ∀ u ∈ V_int, (g_chart φ u).1 ∈ Complex.puncturedPolydiscOpens φ.ε :=
      fun u ⟨huY, huφ⟩ ↦ ⟨(g_chart φ u).2.1, by
        rw [← φ.mem_complement_iff, hmap u huφ]; exact huY, (g_chart φ u).2.2⟩
    let gpV : (⟨V_int, hV_int⟩ : TopologicalSpace.Opens U_F) →
        Complex.puncturedPolydiscOpens φ.ε := fun u ↦ ⟨(g_chart φ u.1).1, h_punct u.1 u.2⟩
    let g_p : U_F → Complex.puncturedPolydiscOpens φ.ε := Subtype.val.extend gpV fun _ ↦
      ⟨![φ.ε / 2, 0], by simp [Complex.norm_real, abs_of_pos φ.hε, half_lt_self φ.hε,
        φ.hε.ne', φ.hε]⟩
    have hg_p_eq : ∀ u (hu : u ∈ V_int), g_p u = ⟨(g_chart φ u).1, h_punct u hu⟩ :=
      fun u hu ↦ Subtype.val_injective.extend_apply gpV _ ⟨u, hu⟩
    have hg_p_md : ContMDiffAt 𝓘₂ 𝓘₂ ω g_p q := ((TauCeti.ContMDiffAt.subtypeVal_comp_iff
      (Complex.puncturedPolydiscOpens φ.ε) gpV ⟨q, hqY, hqφ⟩).mp
      ((((contMDiff_subtype_val (I := 𝓘₂) (n := ω) (U := Complex.polydiscOpens φ.ε)
        (g_chart φ q)).comp q (hg_chart_md φ hqφ)).comp
        (⟨q, hqY, hqφ⟩ : (⟨V_int, hV_int⟩ : TopologicalSpace.Opens U_F)) (contMDiff_subtype_val _) :
        ContMDiffAt 𝓘₂ 𝓘₂ ω ((Subtype.val ∘ g_chart φ) ∘ Subtype.val) _))).extend_subtypeVal _
    have hsub : (Complex.puncturedPolydiscOpens φ.ε : Set ℂ²) ⊆ Complex.polydiscOpens φ.ε :=
      fun _ hw ↦ ⟨hw.1, hw.2.2⟩
    let inc : Complex.puncturedPolydiscOpens φ.ε → Complex.polydiscOpens φ.ε :=
      fun w ↦ ⟨w.1, hsub w.2⟩
    have hev_Y : φ.restrictPunctured ∘ g_p =ᶠ[𝓝 q] g_Y :=
      Filter.eventually_of_mem (hV_int.mem_nhds ⟨hqY, hqφ⟩) fun u hu ↦ Subtype.ext <| by
        rw [Function.comp_apply, AdaptedLineChart.val_restrictPunctured, hg_Y_eq u hu.1,
          hg_p_eq u hu]; exact hmap u hu.2
    have hev_P : inc ∘ g_p =ᶠ[𝓝 q] g_chart φ := Filter.eventually_of_mem
      (hV_int.mem_nhds ⟨hqY, hqφ⟩) fun u hu ↦ Subtype.ext (by simp [inc, hg_p_eq u hu])
    ext v
    calc η.1 (g_Y q) (mfderiv 𝓘₂ 𝓘₂ g_Y q v)
        = η.1 ((φ.restrictPunctured ∘ g_p) q) (mfderiv 𝓘₂ 𝓘₂ (φ.restrictPunctured ∘ g_p) q v) :=
          form_apply_congr_eventuallyEq η.1.toFun hev_Y.symm v
      _ = (Complex.restrictPolydisc φ.ε θ) (g_p q) (mfderiv 𝓘₂ 𝓘₂ g_p q v) := by
          rw [← hdec, Complex.HolomorphicOneForm.pullback_apply,
            mfderiv_comp_val (φ.contMDiff_restrictPunctured _) hg_p_md]; rfl
      _ = θ ((inc ∘ g_p) q) (mfderiv 𝓘₂ 𝓘₂ (inc ∘ g_p) q v) := by
          rw [Complex.restrictPolydisc_apply, ← opens_mfderiv_inclusion hsub,
            mfderiv_comp_val (contMDiff_opens_inclusion hsub _) hg_p_md]; rfl
      _ = θ (g_chart φ q) (mfderiv 𝓘₂ 𝓘₂ (g_chart φ) q v) :=
          form_apply_congr_eventuallyEq θ.toFun hev_P v
  let etaExt : (q : U_F) → TangentSpace 𝓘₂ q →L[ℂ] ℂ := fun q ↦
    if hq : q ∈ V_Y then (η.1 (g_Y q)).comp (mfderiv 𝓘₂ 𝓘₂ g_Y q)
    else (Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_chart q hq)))
      (g_chart (Classical.choose (Classical.choose_spec (hex_chart q hq))) q)).comp
      (mfderiv 𝓘₂ 𝓘₂ (g_chart (Classical.choose (Classical.choose_spec (hex_chart q hq)))) q)
  have hetaExt_patch : ∀ {ℓ : ℤ × (Fin r → ℤ)} {x : ComplexPlaneBlowup pts}
      (φ : AdaptedLineChart hr8 hgp ℓ x)
      (θ : Complex.HolomorphicOneForm ℂ² (Complex.polydiscOpens φ.ε)),
      η.1.pullback φ.contMDiff_restrictPunctured = Complex.restrictPolydisc φ.ε θ →
      ∀ q ∈ L ⁻¹' Set.range φ.toFun,
        etaExt q = (θ (g_chart φ q)).comp (mfderiv 𝓘₂ 𝓘₂ (g_chart φ) q) := fun φ θ hdec q hqW ↦ by
    by_cases hqY : q ∈ V_Y
    · simp only [etaExt, hqY, ↓reduceDIte]; exact hoverlap φ θ hdec q ⟨hqY, hqW⟩
    · simp only [etaExt, hqY, ↓reduceDIte]
      let φ_q := Classical.choose (Classical.choose_spec (hex_chart q hqY))
      let θ_q := Classical.choose
        (Classical.choose_spec (Classical.choose_spec (hex_chart q hqY)))
      have hdec_q := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hex_chart q hqY)))
      let W₀ : Set U_F := (L ⁻¹' Set.range φ_q.toFun) ∩ (L ⁻¹' Set.range φ.toFun)
      have hW₀_open : IsOpen W₀ := (φ_q.isOpenEmbedding.isOpen_range.preimage hL_md.continuous
        ).inter (φ.isOpenEmbedding.isOpen_range.preimage hL_md.continuous)
      let e := extChartAt 𝓘₂ q
      let f₁ : (u : U_F) → TangentSpace 𝓘₂ u →L[ℂ] ℂ :=
        fun u ↦ (θ_q (g_chart φ_q u)).comp (mfderiv 𝓘₂ 𝓘₂ (g_chart φ_q) u)
      let f₂ : (u : U_F) → TangentSpace 𝓘₂ u →L[ℂ] ℂ :=
        fun u ↦ (θ (g_chart φ u)).comp (mfderiv 𝓘₂ 𝓘₂ (g_chart φ) u)
      have hS_sub : e.target ∩ e.symm ⁻¹' W₀ ⊆ closure (e.target ∩ e.symm ⁻¹' (V_Y ∩ W₀)) :=
        fun w hw ↦ by
          rw [_root_.mem_closure_iff]; intro O hO hwO
          let O' : Set U_F := W₀ ∩ (e.source ∩ e ⁻¹' (O ∩ e.target))
          have hO'_open : IsOpen O' := hW₀_open.inter ((continuousOn_extChartAt q
            ).isOpen_inter_preimage (isOpen_extChartAt_source q) (hO.inter
            (isOpen_extChartAt_target q)))
          obtain ⟨u, huO', huY⟩ := (dense_iff_inter_open.mp hV_Y_dense) O' hO'_open ⟨e.symm w,
            hw.2, e.map_target hw.1, by simpa [e.right_inv hw.1] using ⟨hwO, hw.1⟩⟩
          exact ⟨e u, huO'.2.2.1, huO'.2.2.2, by simpa [e.left_inv huO'.2.1] using ⟨huY, huO'.1⟩⟩
      have hEqOn : Set.EqOn (Complex.HolomorphicOneForm.chartExpr f₁ q)
          (Complex.HolomorphicOneForm.chartExpr f₂ q) (e.target ∩ e.symm ⁻¹' (V_Y ∩ W₀)) :=
        fun w hw ↦ by
          ext v; simp only [Complex.HolomorphicOneForm.chartExpr_apply]
          change f₁ (e.symm w) _ = f₂ (e.symm w) _
          dsimp only [f₁, f₂]
          rw [← hoverlap φ_q θ_q hdec_q (e.symm w) ⟨hw.2.1, hw.2.2.1⟩,
            hoverlap φ θ hdec (e.symm w) ⟨hw.2.1, hw.2.2.2⟩]
      have hCont₁ : ContinuousOn (Complex.HolomorphicOneForm.chartExpr f₁ q)
          (e.target ∩ e.symm ⁻¹' W₀) := fun w hw ↦
        (contDiffWithinAt_chartExpr_pullLoc θ_q hW₀_open
          (fun u hu ↦ hg_chart_md φ_q hu.1) q hw.1 hw.2).continuousWithinAt.mono inter_subset_left
      have hCont₂ : ContinuousOn (Complex.HolomorphicOneForm.chartExpr f₂ q)
          (e.target ∩ e.symm ⁻¹' W₀) := fun w hw ↦
        (contDiffWithinAt_chartExpr_pullLoc θ hW₀_open
          (fun u hu ↦ hg_chart_md φ hu.2) q hw.1 hw.2).continuousWithinAt.mono inter_subset_left
      exact chartExpr_eq_iff_eval_eq f₁ f₂ q (hEqOn.of_subset_closure hCont₁ hCont₂
        (fun _ hw ↦ ⟨hw.1, hw.2.2⟩) hS_sub ⟨mem_extChartAt_target q, by
          change e.symm (e q) ∈ W₀; rw [e.left_inv (mem_extChartAt_source q)]
          exact ⟨⟨⟨0, by simp [φ_q.hε]⟩, φ_q.map_zero⟩, hqW⟩⟩)
  let etaTot : Complex.HolomorphicOneForm ℂ² U_F :=
    { toFun := etaExt
      contDiffOn_chartExpr := fun q₀ z₀ hz₀ ↦ by
        by_cases hq₁ : (extChartAt 𝓘₂ q₀).symm z₀ ∈ V_Y
        · exact contDiffWithinAt_chartExpr_of_eqOn η.1 hV_Y_open hg_Y_md
            (fun q hq ↦ by simp [etaExt, hq]) q₀ hz₀ hq₁
        · obtain ⟨ℓ, φ, θ, hdec⟩ := hex_chart _ hq₁
          exact contDiffWithinAt_chartExpr_of_eqOn θ
            (φ.isOpenEmbedding.isOpen_range.preimage hL_md.continuous)
            (fun u hu ↦ hg_chart_md φ hu) (fun q hq ↦ hetaExt_patch φ θ hdec q hq) q₀ hz₀
            ⟨⟨0, by simp [φ.hε]⟩, φ.map_zero⟩ }
  have hetaTot_zero : etaTot = 0 :=
    Complex.holomorphicOneForm_compl_finite_projPlane_eq_zero hF etaTot
  have hbd_in_UF : ∀ y : delPezzoLineComplement hr8 hgp, y.1.blowdown ∈ U_F := fun y hmem ↦ by
    have hy_not := blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp y.2
    rcases hmem with hy_pts | ⟨x, hx_bad, hxy⟩
    · exact hy_not hy_pts
    · have hxy_eq : x = y.1 := (liftFromComplement_blowdown (hxy ▸ hy_not)).symm.trans
        ((congrArg (liftFromComplement pts) (Subtype.ext hxy)).trans
          (liftFromComplement_blowdown hy_not))
      simp only [badPairs, Set.mem_iUnion, Set.mem_inter_iff, exists_prop] at hx_bad
      obtain ⟨ℓ₁, hℓ₁, _, _, hx₁, _⟩ := hx_bad
      exact (mem_delPezzoLineComplement_iff hr8 hgp).mp y.2 ℓ₁
        ((mem_delPezzoMinusOneFinset_iff hr8).mp hℓ₁) (hxy_eq ▸ hx₁)
  let blowdownY : delPezzoLineComplement hr8 hgp → U_F := fun y ↦ ⟨y.1.blowdown, hbd_in_UF y⟩
  have hblowdownY_md : ContMDiff 𝓘₂ 𝓘₂ ω blowdownY :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_blowdown.comp contMDiff_subtype_val)
  have hpb_eq : etaTot.pullback hblowdownY_md = η.1 := by
    ext y v
    have hL_bd : ∀ u : delPezzoLineComplement hr8 hgp, L (blowdownY u) = u.1 := fun u ↦
      liftFromComplement_blowdown (blowdown_not_mem_range_of_mem_delPezzoLineComplement hr8 hgp u.2)
    have h_in_VY : ∀ u : delPezzoLineComplement hr8 hgp, blowdownY u ∈ V_Y := fun u ↦
      show L (blowdownY u) ∈ delPezzoLineComplement hr8 hgp from (hL_bd u).symm ▸ u.2
    have hcomp_id : g_Y ∘ blowdownY = id := funext fun u ↦
      Subtype.ext (by simp only [Function.comp_apply, id_eq, hg_Y_eq _ (h_in_VY u), hL_bd u])
    have hetaTot_at : etaTot (blowdownY y) =
        (η.1 (g_Y (blowdownY y))).comp (mfderiv 𝓘₂ 𝓘₂ g_Y (blowdownY y)) := by
      change etaExt (blowdownY y) = _; dsimp [etaExt]; split_ifs with h
      exacts [rfl, absurd (h_in_VY y) h]
    rw [Complex.HolomorphicOneForm.pullback_apply, hetaTot_at, ContinuousLinearMap.comp_apply,
      ← mfderiv_comp_val (hg_Y_md (blowdownY y) (h_in_VY y)) (hblowdownY_md y)]
    exact (form_apply_congr_eq η.1.toFun hcomp_id y v).trans (by rw [mfderiv_id]; rfl)
  exact Subtype.ext (hpb_eq.symm.trans (by rw [hetaTot_zero]; ext y v; simp))

/-- **Injectivity of the integral Poincaré residue map**. -/
theorem delPezzoPoincareResidueInt_injective {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) :
    Function.Injective (delPezzoPoincareResidueInt hr3 hr8 hgp) := by
  rw [injective_iff_map_eq_zero]; intro η hres
  refine Subtype.ext (Subtype.ext (congrArg Subtype.val (delPezzoPoincareResidue_injective hr3 hr8
    hgp (funext fun ℓ ↦ ?_))))
  have h1 := coe_delPezzoPoincareResidueInt hr3 hr8 hgp η ℓ
  rw [hres, Pi.zero_apply, Int.cast_zero] at h1; simpa using h1.symm

/-- **Period nondegeneracy on $Y_r$**: every nonzero logarithmic `1`-form in
`DelPezzoLogFormSpace hr3 hr8 hgp` has a nonzero integral along some piecewise-`C¹` loop based at
`y₀`. -/
theorem periodNondegenerate_delPezzoLogFormSpace {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (y₀ : delPezzoLineComplement hr8 hgp) :
    Complex.PeriodNondegenerate (DelPezzoLogFormSpace hr3 hr8 hgp) y₀ := by
  rw [Complex.periodNondegenerate_def]; intro η hη hloops
  have hres0 : delPezzoPoincareResidue hr3 hr8 hgp ⟨η, hη⟩ = 0 := by
    ext ℓ; have hℓ := (mem_delPezzoMinusOneFinset_iff hr8).mp ℓ.2
    obtain ⟨x, hx⟩ := nonempty_delPezzoLineSmoothLocus hr3 hr8 hgp hℓ
    obtain ⟨φ, c, θ, hdec⟩ := hη.2 ℓ.1 hℓ x hx
    obtain ⟨γ, hγ_pw, hγ0, hγ1, hint⟩ := Complex.exists_lasso_loop_eq_two_pi_I_mul η φ.hε
      φ.contMDiff_restrictPunctured hdec y₀
    have hc0 : c = 0 := mul_left_cancel₀ (a := 2 * Real.pi * Complex.I)
      (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
      (by rw [← hint, hloops γ hγ_pw hγ0 hγ1, mul_zero])
    rw [delPezzoPoincareResidue_eq_of_adaptedLineChart hr3 hr8 hgp ⟨η, hη⟩ ℓ hx φ c θ hdec, hc0]
    rfl
  exact congrArg Subtype.val
    (delPezzoPoincareResidue_injective hr3 hr8 hgp (hres0.trans (map_zero _).symm))

end ResidueInjectivityAndPeriods

end AlgebraicGeometry
