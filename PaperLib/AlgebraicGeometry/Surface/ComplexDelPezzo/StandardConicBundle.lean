module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.Lines
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization

/-!
# Standard Conic Bundle Morphism and Local Blow-Up Charts on Complex Del Pezzo Surfaces

For $3 \le r$ and a configuration $p : \mathrm{Fin}\,r \hookrightarrow \mathbb{P}^2(\mathbb{C})$ in
del Pezzo general position, this module constructs the normalized radial projection frame
`AlgebraicGeometry.stdConicFrame`, the $r - 2$ pairwise distinct finite critical values
`AlgebraicGeometry.stdConicPunctures`, the holomorphic surjective standard conic bundle morphism
`AlgebraicGeometry.stdConicBundleMap` ($\phi_{H - E_0} : \mathrm{Bl}_p(\mathbb{P}^2(\mathbb{C}))
\to \mathbb{P}^1(\mathbb{C})$ sending $p_1 \mapsto 0$ and $p_{r-1} \mapsto \infty$), and its
explicit normal-crossing local coordinate formulas in centered blow-up charts at $p_0$,
$p_{k+1}$ ($0 \le k < r - 2$), and $p_{r-1}$.

## Main declarations

* `AlgebraicGeometry.stdConicFrame`, `AlgebraicGeometry.stdConicFrame_e0`,
  `AlgebraicGeometry.stdConicFrame_e1`, `AlgebraicGeometry.stdConicFrame_e2`,
  `AlgebraicGeometry.isCenteredFrameAt_stdConicFrame`:
  projective linear frame aligning `![1, 0, 0]`, `![0, 1, 0]`, `![0, 0, 1]` with `pts 0`,
  `pts 1`, and `pts (r - 1)`.
* `AlgebraicGeometry.stdConicNodeScale`, `AlgebraicGeometry.stdConicNodeScale_ne_zero`,
  `AlgebraicGeometry.stdConicPunctures`, `AlgebraicGeometry.stdConicPunctures_zero`,
  `AlgebraicGeometry.injective_stdConicPunctures`:
  the $r - 2$ distinct finite critical values $\sigma_k \in \mathbb{C}$ ($0 \le k < r - 2$).
* `AlgebraicGeometry.stdConicBundleMap`, `AlgebraicGeometry.contMDiff_stdConicBundleMap`,
  `AlgebraicGeometry.surjective_stdConicBundleMap`,
  `AlgebraicGeometry.stdConicBundleMap_of_blowdown_mk_ne_zero`,
  `AlgebraicGeometry.stdConicBundleMap_of_blowdown_ne_zero_of_ne_zero`,
  `AlgebraicGeometry.stdConicBundleMap_of_blowdown_ne_zero_of_eq_zero`:
  the holomorphic surjective standard conic bundle morphism $\phi_{H - E_0}$.
* `AlgebraicGeometry.stdConicNodeFrame`, `AlgebraicGeometry.isCenteredFrameAt_stdConicNodeFrame`,
  `AlgebraicGeometry.stdConicInftyFrame`, `AlgebraicGeometry.isCenteredFrameAt_stdConicInftyFrame`,
  `AlgebraicGeometry.stdConicBundleMap_framedBlowupChartMap_zero_false`,
  `AlgebraicGeometry.stdConicBundleMap_framedBlowupChartMap_zero_true`,
  `AlgebraicGeometry.stdConicBundleMap_exceptionalCurveMap_zero`,
  `AlgebraicGeometry.stdConicBundleMap_framedBlowupChartMap_node_false`,
  `AlgebraicGeometry.stdConicBundleMap_framedBlowupChartMap_node_true`,
  `AlgebraicGeometry.stdConicBundleMap_framedBlowupChartMap_infty_false_of_ne_zero`,
  `AlgebraicGeometry.stdConicBundleMap_framedBlowupChartMap_infty_false_of_eq_zero`,
  `AlgebraicGeometry.stdConicBundleMap_framedBlowupChartMap_infty_true_of_ne_zero`,
  `AlgebraicGeometry.stdConicBundleMap_framedBlowupChartMap_infty_true_of_eq_zero`:
  local blow-up chart formulas at $p_0$, $p_{k+1}$, and $p_{r-1}$.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold OnePoint LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ²" => Fin 2 → ℂ
local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)
local notation "𝓘₂" => 𝓘(ℂ, Fin 2 → ℂ)

/-! ### 1. Standard Conic Frame and Normalized Radial Projection -/

section StandardConicBundle

private def stdConicTripleEmb {r : ℕ} (hr3 : 3 ≤ r) : Fin 3 ↪ Fin r :=
  ⟨![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨r - 1, by omega⟩], fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · rfl
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · rfl⟩

/-- Projective linear frame sending `![1, 0, 0]`, `![0, 1, 0]`, `![0, 0, 1]` to representatives of
`pts 0`, `pts 1`, and `pts (r - 1)` ($3 \le r$). -/
noncomputable def stdConicFrame {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) : ℂ³ ≃ₗ[ℂ] ℂ³ :=
  let hli := hgp.linearIndependent_three (stdConicTripleEmb hr3)
  let b : Module.Basis (Fin 3) ℂ ℂ³ :=
    Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Module.finrank_fin_fun, Fintype.card_fin])).ge
  (Pi.basisFun ℂ (Fin 3)).equiv b (Equiv.refl _)

@[simp, grind =] theorem stdConicFrame_e0 {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    stdConicFrame hr3 hgp ![1, 0, 0] = (pts ⟨0, by omega⟩).rep := by
  have he0 : (![1, 0, 0] : ℂ³) = Pi.basisFun ℂ (Fin 3) 0 := by
    ext i; fin_cases i <;> simp [Pi.basisFun_apply]
  rw [he0, stdConicFrame, Module.Basis.equiv_apply]
  simp only [Equiv.refl_apply, Module.Basis.mk_apply]
  rfl

@[simp, grind =] theorem stdConicFrame_e1 {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    stdConicFrame hr3 hgp ![0, 1, 0] = (pts ⟨1, by omega⟩).rep := by
  have he1 : (![0, 1, 0] : ℂ³) = Pi.basisFun ℂ (Fin 3) 1 := by
    ext i; fin_cases i <;> simp [Pi.basisFun_apply]
  rw [he1, stdConicFrame, Module.Basis.equiv_apply]
  simp only [Equiv.refl_apply, Module.Basis.mk_apply]
  rfl

@[simp, grind =] theorem stdConicFrame_e2 {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    stdConicFrame hr3 hgp ![0, 0, 1] = (pts ⟨r - 1, by omega⟩).rep := by
  have he2 : (![0, 0, 1] : ℂ³) = Pi.basisFun ℂ (Fin 3) 2 := by
    ext i; fin_cases i <;> simp [Pi.basisFun_apply]
  rw [he2, stdConicFrame, Module.Basis.equiv_apply]
  simp only [Equiv.refl_apply, Module.Basis.mk_apply]
  rfl

/-- `stdConicFrame hr3 hgp` is centered at `pts 0`. -/
theorem isCenteredFrameAt_stdConicFrame {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    IsCenteredFrameAt (pts ⟨0, by omega⟩) (stdConicFrame hr3 hgp) := by
  rw [isCenteredFrameAt_def]
  simp [stdConicFrame_e0]

/-- The middle coordinate of `(stdConicFrame hr3 hgp).symm (pts (k + 1)).rep` ($0 \le k < r - 2$),
nonzero by del Pezzo general position. -/
noncomputable def stdConicNodeScale {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2)) : ℂ :=
  (stdConicFrame hr3 hgp).symm (pts ⟨k.1 + 1, by omega⟩).rep 1

/-- Definitional unfolding of `stdConicNodeScale`. -/
theorem stdConicNodeScale_def {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2)) :
    stdConicNodeScale hr3 hgp k = (stdConicFrame hr3 hgp).symm (pts ⟨k.1 + 1, by omega⟩).rep 1 := by
  rfl

/-- `stdConicNodeScale hr3 hgp k ≠ 0` because `pts 0`, `pts (k + 1)`, `pts (r - 1)` are
non-collinear. -/
theorem stdConicNodeScale_ne_zero {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2)) :
    stdConicNodeScale hr3 hgp k ≠ 0 := by
  intro h0
  let g := stdConicFrame hr3 hgp
  let w := g.symm (pts ⟨k.1 + 1, by omega⟩).rep
  have hw1 : w 1 = 0 := h0
  have hrep : (pts ⟨k.1 + 1, by omega⟩).rep =
      w 0 • (pts ⟨0, by omega⟩).rep + w 2 • (pts ⟨r - 1, by omega⟩).rep := by
    have hw_vec : w = w 0 • ![1, 0, 0] + w 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [hw1]
    calc (pts ⟨k.1 + 1, by omega⟩).rep = g w := (g.apply_symm_apply _).symm
      _ = g (w 0 • ![1, 0, 0] + w 2 • ![0, 0, 1]) := congrArg g hw_vec
      _ = w 0 • g ![1, 0, 0] + w 2 • g ![0, 0, 1] := by rw [map_add, map_smul, map_smul]
      _ = w 0 • (pts ⟨0, by omega⟩).rep + w 2 • (pts ⟨r - 1, by omega⟩).rep := by
          rw [stdConicFrame_e0, stdConicFrame_e2]
  let ι : Fin 3 ↪ Fin r :=
    ⟨![⟨0, by omega⟩, ⟨k.1 + 1, by omega⟩, ⟨r - 1, by omega⟩], fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; omega
      · rfl
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; omega
      · rfl⟩
  have hli := Fintype.linearIndependent_iff.mp (hgp.linearIndependent_three ι)
  have hcomb : ∑ m : Fin 3, (![w 0, -1, w 2] : ℂ³) m • (pts (ι m)).rep = 0 := by
    rw [Fin.sum_univ_three]
    change w 0 • (pts ⟨0, by omega⟩).rep + (-1 : ℂ) • (pts ⟨k.1 + 1, by omega⟩).rep +
      w 2 • (pts ⟨r - 1, by omega⟩).rep = 0
    rw [hrep]; module
  have h1 := hli ![w 0, -1, w 2] hcomb 1
  simp at h1

/-- The $r - 2$ finite critical values $\sigma_k \in \mathbb{C}$ ($0 \le k < r - 2$) of the
standard conic bundle $\phi_{H - E_0}$, corresponding to the reducible fibers over
`pts (k + 1)`. -/
noncomputable def stdConicPunctures {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) : Fin (r - 2) → ℂ := fun k ↦
  (stdConicFrame hr3 hgp).symm (pts ⟨k.1 + 1, by omega⟩).rep 2 / stdConicNodeScale hr3 hgp k

/-- Definitional unfolding of `stdConicPunctures`. -/
theorem stdConicPunctures_def {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2)) :
    stdConicPunctures hr3 hgp k =
      (stdConicFrame hr3 hgp).symm (pts ⟨k.1 + 1, by omega⟩).rep 2 /
        stdConicNodeScale hr3 hgp k := by
  rfl

@[simp, grind =] theorem stdConicPunctures_zero {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    stdConicPunctures hr3 hgp ⟨0, by omega⟩ = 0 := by
  have hw : (stdConicFrame hr3 hgp).symm (pts ⟨1, by omega⟩).rep = ![0, 1, 0] := by
    rw [← stdConicFrame_e1 hr3 hgp, LinearEquiv.symm_apply_apply]
  simp [stdConicPunctures, stdConicNodeScale, hw]

/-- The $r - 2$ finite critical values `stdConicPunctures hr3 hgp` are pairwise distinct. -/
theorem injective_stdConicPunctures {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    Function.Injective (stdConicPunctures hr3 hgp) := by
  intro k₁ k₂ heq
  by_contra hne
  let g := stdConicFrame hr3 hgp
  let w₁ := g.symm (pts ⟨k₁.1 + 1, by omega⟩).rep
  let w₂ := g.symm (pts ⟨k₂.1 + 1, by omega⟩).rep
  have hb₁ : w₁ 1 ≠ 0 := stdConicNodeScale_ne_zero hr3 hgp k₁
  have hb₂ : w₂ 1 ≠ 0 := stdConicNodeScale_ne_zero hr3 hgp k₂
  have hcross : w₁ 2 * w₂ 1 = w₂ 2 * w₁ 1 := (div_eq_div_iff hb₁ hb₂).mp heq
  have hvec : w₂ 1 • w₁ - w₁ 1 • w₂ = (w₂ 1 * w₁ 0 - w₁ 1 * w₂ 0) • ![1, 0, 0] := by
    ext i; fin_cases i
    · simp
    · simp; ring
    · change w₂ 1 * w₁ 2 - w₁ 1 * w₂ 2 = (w₂ 1 * w₁ 0 - w₁ 1 * w₂ 0) * 0
      linear_combination hcross
  have hrel : (w₂ 1 * w₁ 0 - w₁ 1 * w₂ 0) • (pts ⟨0, by omega⟩).rep +
      (-w₂ 1) • (pts ⟨k₁.1 + 1, by omega⟩).rep + w₁ 1 • (pts ⟨k₂.1 + 1, by omega⟩).rep = 0 := by
    have hg_eq := congrArg g hvec
    rw [map_sub, map_smul, map_smul, map_smul, stdConicFrame_e0,
      g.apply_symm_apply, g.apply_symm_apply] at hg_eq
    have h0 : (w₂ 1 * w₁ 0 - w₁ 1 * w₂ 0) • (pts ⟨0, by omega⟩).rep -
        (w₂ 1 • (pts ⟨k₁.1 + 1, by omega⟩).rep - w₁ 1 • (pts ⟨k₂.1 + 1, by omega⟩).rep) = 0 :=
      sub_eq_zero.mpr hg_eq.symm
    rw [← h0]; module
  let ι : Fin 3 ↪ Fin r :=
    ⟨![⟨0, by omega⟩, ⟨k₁.1 + 1, by omega⟩, ⟨k₂.1 + 1, by omega⟩], fun a b hab ↦ by
      have hk : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
      fin_cases a <;> fin_cases b
      · rfl
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; omega
      · rfl
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; omega
      · have := congrArg Fin.val hab; dsimp at this; omega
      · rfl⟩
  have hli := Fintype.linearIndependent_iff.mp (hgp.linearIndependent_three ι)
  have hcomb : ∑ m : Fin 3,
      (![w₂ 1 * w₁ 0 - w₁ 1 * w₂ 0, -w₂ 1, w₁ 1] : ℂ³) m • (pts (ι m)).rep = 0 := by
    rw [Fin.sum_univ_three]
    exact hrel
  have h1 := hli ![w₂ 1 * w₁ 0 - w₁ 1 * w₂ 0, -w₂ 1, w₁ 1] hcomb 2
  exact hb₁ (by simpa using h1)

private lemma dual_rep_zero_eq_zero {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (x : ComplexPlaneBlowup pts) :
    (Projectivization.map (projContragredient (stdConicFrame hr3 hgp)).symm.toLinearMap
      (projContragredient (stdConicFrame hr3 hgp)).symm.injective
      (x.blowupLine ⟨0, by omega⟩)).rep 0 = 0 := by
  let g := stdConicFrame hr3 hgp
  have horth : projOrthogonal (pts ⟨0, by omega⟩) (x.blowupLine ⟨0, by omega⟩) :=
    x.projOrthogonal_pts_blowupLine ⟨0, by omega⟩
  have hmap_p : Projectivization.map g.symm.toLinearMap g.symm.injective (pts ⟨0, by omega⟩) =
      Projectivization.mk ℂ ![1, 0, 0] (by simp) := by
    rw [← (isCenteredFrameAt_def _ _).mp (isCenteredFrameAt_stdConicFrame hr3 hgp),
      Projectivization.map_mk]
    simp only [LinearEquiv.coe_coe, g, LinearEquiv.symm_apply_apply]
  have horth' : projOrthogonal (Projectivization.mk ℂ ![1, 0, 0] (by simp))
      (Projectivization.map (projContragredient g).symm.toLinearMap
        (projContragredient g).symm.injective (x.blowupLine ⟨0, by omega⟩)) := by
    rw [← hmap_p]
    have h1 : Projectivization.map (projContragredient g).symm.toLinearMap
        (projContragredient g).symm.injective (x.blowupLine ⟨0, by omega⟩) =
        Projectivization.map (projContragredient g.symm).toLinearMap
          (projContragredient g.symm).injective (x.blowupLine ⟨0, by omega⟩) := by
      congr 1; exact congrArg LinearEquiv.toLinearMap (projContragredient_symm g)
    rw [h1, projOrthogonal_map_projContragredient_iff]
    exact horth
  set L' := Projectivization.map (projContragredient g).symm.toLinearMap
    (projContragredient g).symm.injective (x.blowupLine ⟨0, by omega⟩)
  rw [← L'.mk_rep, projOrthogonal_mk_iff] at horth'
  simpa [projDot_def] using horth'

private lemma dual_proj_vec_ne_zero {L : ℙ²} (hL0 : L.rep 0 = 0) :
    (![-L.rep 1, L.rep 2] : ℂ²) ≠ 0 := fun h0 ↦ L.rep_ne_zero (funext fun i ↦ by
  fin_cases i
  · exact hL0
  · exact neg_eq_zero.mp (by simpa using congrFun h0 0)
  · simpa using congrFun h0 1)

/-- The standard conic bundle morphism $\phi_{H - E_0} : \mathrm{Bl}_{\mathrm{pts}}(\mathbb{P}^2)
\to \mathbb{P}^1(\mathbb{C})$ ($3 \le r$), normalizing radial projection from `pts 0` so that
`pts 1 ↦ 0` and `pts (r - 1) ↦ ∞`. -/
noncomputable def stdConicBundleMap {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (x : ComplexPlaneBlowup pts) : OnePoint ℂ :=
  let L' := Projectivization.map (projContragredient (stdConicFrame hr3 hgp)).symm.toLinearMap
    (projContragredient (stdConicFrame hr3 hgp)).symm.injective (x.blowupLine ⟨0, by omega⟩)
  (OnePoint.equivProjectivization ℂ).symm
    (Projectivization.mk ℂ ![-L'.rep 1, L'.rep 2]
      (dual_proj_vec_ne_zero (dual_rep_zero_eq_zero hr3 hgp x)))

private lemma stdConicBundleMap_eq_of_dual_mk {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {x : ComplexPlaneBlowup pts}
    {b c : ℂ} (hbc : (![0, b, c] : ℂ³) ≠ 0)
    (hL : Projectivization.map (projContragredient (stdConicFrame hr3 hgp)).symm.toLinearMap
      (projContragredient (stdConicFrame hr3 hgp)).symm.injective (x.blowupLine ⟨0, by omega⟩) =
      Projectivization.mk ℂ ![0, b, c] hbc) :
    stdConicBundleMap hr3 hgp x =
      (OnePoint.equivProjectivization ℂ).symm
        (Projectivization.mk ℂ ![-b, c] fun h0 ↦ hbc (funext fun i ↦ by
          fin_cases i
          · rfl
          · exact neg_eq_zero.mp (by simpa using congrFun h0 0)
          · simpa using congrFun h0 1)) := by
  dsimp only [stdConicBundleMap]
  congr 1
  set L' := Projectivization.map (projContragredient (stdConicFrame hr3 hgp)).symm.toLinearMap
    (projContragredient (stdConicFrame hr3 hgp)).symm.injective (x.blowupLine ⟨0, by omega⟩)
  have hmk : Projectivization.mk ℂ L'.rep L'.rep_ne_zero = Projectivization.mk ℂ ![0, b, c] hbc :=
    L'.mk_rep.trans hL
  rw [Projectivization.mk_eq_mk_iff] at hmk ⊢
  obtain ⟨u, hu⟩ := hmk
  refine ⟨u, funext fun i ↦ ?_⟩
  fin_cases i
  · have h1 : (u : ℂ) * b = L'.rep 1 := by simpa [Units.smul_def] using congrFun hu 1
    change (u : ℂ) * (-b) = -L'.rep 1
    linear_combination -h1
  · have h2 : (u : ℂ) * c = L'.rep 2 := by simpa [Units.smul_def] using congrFun hu 2
    exact h2

private lemma equivProjectivization_symm_mk_of_ne_zero {a b : ℂ} (hb : b ≠ 0)
    (h : (![a, b] : ℂ²) ≠ 0) :
    (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ ![a, b] h) =
      ((a / b : ℂ) : OnePoint ℂ) := by
  apply (OnePoint.equivProjectivization ℂ).injective
  rw [Equiv.apply_symm_apply, OnePoint.equivProjectivization_apply_coe,
    Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 b hb, funext fun i ↦ ?_⟩
  fin_cases i
  · simp [mul_div_cancel₀ _ hb]
  · simp

private lemma equivProjectivization_symm_mk_of_eq_zero {a : ℂ} (ha : a ≠ 0)
    (h : (![a, 0] : ℂ²) ≠ 0) :
    (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ ![a, 0] h) =
      (∞ : OnePoint ℂ) := by
  apply (OnePoint.equivProjectivization ℂ).injective
  rw [Equiv.apply_symm_apply, OnePoint.equivProjectivization_apply_infinity,
    Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 a ha, funext fun i ↦ ?_⟩
  fin_cases i <;> simp

private lemma contMDiffAt_mk_of_eventually' {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [ChartedSpace H M]
    {k : ℕ} {x : M} {F : M → Fin (k + 1) → ℂ} {g : M → ℙ ℂ (Fin (k + 1) → ℂ)}
    (hF : ContMDiffAt I 𝓘(ℂ, Fin (k + 1) → ℂ) ω F x) (hFx : F x ≠ 0)
    (hfg : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, g y = Projectivization.mk ℂ (F y) hy) :
    ContMDiffAt I 𝓘(ℂ, Fin k → ℂ) ω g x := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1), F x j ≠ 0 := by
    by_contra! hall; exact hFx (funext hall)
  have hc (a : Fin (k + 1)) : ContMDiffAt I 𝓘(ℂ) ω (fun y ↦ F y a) x :=
    ((ContinuousLinearMap.proj a : (Fin (k + 1) → ℂ) →L[ℂ] ℂ).contDiff.contMDiff.contMDiffAt).comp
      x hF
  have hR : ContMDiffAt I 𝓘(ℂ, Fin k → ℂ) ω (fun y a ↦ F y (j.succAbove a) / F y j) x :=
    contMDiffAt_pi_module_iff.mpr fun a ↦ by
      have hdiv : ContDiffAt ℂ ω (fun p : ℂ × ℂ ↦ p.1 / p.2) (F x (j.succAbove a), F x j) :=
        contDiffAt_fst.div contDiffAt_snd hj
      exact hdiv.contMDiffAt.comp x ((hc (j.succAbove a)).prodMk_space (hc j))
  refine (((Projectivization.contMDiff_affineChart_symm j ω).contMDiffAt).comp x
    hR).congr_of_eventuallyEq ?_
  filter_upwards [Filter.inter_mem hfg
    ((hc j).continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hj))]
    with y ⟨⟨hy_ne, hgy⟩, hyj⟩
  have hmk := Projectivization.affineChart_mk j (hv := hy_ne)
  simp only [Function.comp_apply, hgy, ← hmk]
  exact ((Projectivization.affineChart j).left_inv
    (by rw [Projectivization.affineChart_source, Projectivization.mk_mem_affineOpen_iff];
        exact hyj)).symm

private lemma contMDiff_projectivizationMap' {m k : ℕ}
    (f : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ)) (hf : Function.Injective f) :
    ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin k → ℂ) ω (Projectivization.map f hf) := fun x ↦ by
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x
  let G : (Fin m → ℂ) → Fin (k + 1) → ℂ := fun z ↦ f (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z)
  have hG : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (k + 1) → ℂ) ω G :=
    (f.toContinuousLinearMap.contDiff.comp
      ((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) i contDiff_id)).contMDiff
  have hci := (Projectivization.contMDiffOn_affineChart i ω).contMDiffAt
    ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
  refine contMDiffAt_mk_of_eventually' (F := G ∘ Projectivization.affineChart i)
    (hG.contMDiffAt.comp x hci) ((map_ne_zero_iff f hf).mpr (Fin.insertNth_one_ne_zero i _)) ?_
  filter_upwards [(Projectivization.isOpen_affineOpen i).mem_nhds hi] with y hy
  refine ⟨(map_ne_zero_iff f hf).mpr (Fin.insertNth_one_ne_zero i _), ?_⟩
  have hmk : Projectivization.mk ℂ
      (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (Projectivization.affineChart i y))
      (Fin.insertNth_one_ne_zero i _) = y := by
    rw [← Projectivization.affineChart_symm_apply]
    exact (Projectivization.affineChart i).left_inv (by rwa [Projectivization.affineChart_source])
  conv_lhs => rw [← hmk]
  simp [Projectivization.map_mk, G]

/-- The standard conic bundle morphism `stdConicBundleMap hr3 hgp` is holomorphic
(`ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) ω`). -/
theorem contMDiff_stdConicBundleMap {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    ContMDiff 𝓘₂ 𝓘(ℂ) ω (stdConicBundleMap hr3 hgp) := by
  let g := stdConicFrame hr3 hgp
  let fL : ComplexPlaneBlowup pts → ℙ² := fun x ↦
    Projectivization.map (projContragredient g).symm.toLinearMap
      (projContragredient g).symm.injective (x.blowupLine ⟨0, by omega⟩)
  have hfL : ContMDiff 𝓘₂ 𝓘₂ ω fL :=
    (contMDiff_projectivizationMap' (projContragredient g).symm.toLinearMap
      (projContragredient g).symm.injective).comp (contMDiff_blowupLine ⟨0, by omega⟩)
  let ψ : ComplexPlaneBlowup pts → ℙ ℂ ℂ² := fun x ↦
    Projectivization.mk ℂ ![-(fL x).rep 1, (fL x).rep 2]
      (dual_proj_vec_ne_zero (dual_rep_zero_eq_zero hr3 hgp x))
  have hneg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ ↦ -z) := contDiff_neg.contMDiff
  have hψ : ContMDiff 𝓘₂ 𝓘(ℂ, Fin 1 → ℂ) ω ψ := fun x ↦ by
    obtain ⟨m, hm⟩ := Projectivization.exists_mem_affineOpen (fL x)
    have hL0 := dual_rep_zero_eq_zero hr3 hgp x
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      rw [← (fL x).mk_rep, Projectivization.mk_mem_affineOpen_iff] at hm
      exact hm hL0
    have hchart : ContMDiffAt 𝓘₂ 𝓘₂ ω (fun y ↦ Projectivization.affineChart m (fL y)) x :=
      ((Projectivization.contMDiffOn_affineChart m ω).contMDiffAt
        ((Projectivization.isOpen_affineOpen m).mem_nhds hm)).comp x (hfL x)
    have hproj (a : Fin 2) : ContMDiff 𝓘₂ 𝓘(ℂ) ω (fun v : ℂ² ↦ v a) :=
      (ContinuousLinearMap.proj a : ℂ² →L[ℂ] ℂ).contDiff.contMDiff
    have hopen : fL ⁻¹' Projectivization.affineOpen m ∈ 𝓝 x :=
      (hfL x).continuousAt.preimage_mem_nhds ((Projectivization.isOpen_affineOpen m).mem_nhds hm)
    fin_cases m
    · exact (hm_ne0 rfl).elim
    · have hcont : ContMDiffAt 𝓘₂ 𝓘(ℂ, Fin 1 → ℂ) ω
          (fun y ↦ (Projectivization.affineChart (0 : Fin 2)).symm
            ![-(Projectivization.affineChart 1 (fL y) 1)]) x := by
        have h1 : ContMDiffAt 𝓘₂ 𝓘(ℂ, Fin 1 → ℂ) ω
            (fun y ↦ ![-(Projectivization.affineChart 1 (fL y) 1)]) x :=
          contMDiffAt_pi_module_iff.mpr fun a ↦ by
            fin_cases a
            exact hneg.contMDiffAt.comp x ((hproj 1).contMDiffAt.comp x hchart)
        exact ((Projectivization.contMDiff_affineChart_symm (0 : Fin 2) ω).contMDiffAt).comp x h1
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [hopen] with y hy
      let v := Projectivization.affineChart 1 (fL y)
      have hmk : Projectivization.mk ℂ ![v 0, 1, v 1] (by simp) = fL y := by
        have h1 : Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) 1 1 v)
            (Fin.insertNth_one_ne_zero 1 v) = fL y := by
          rw [← Projectivization.affineChart_symm_apply]
          exact (Projectivization.affineChart 1).left_inv
            (by rwa [Projectivization.affineChart_source])
        refine ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩).trans h1
        rw [one_smul]; ext a; fin_cases a <;> rfl
      have hrep_eq : Projectivization.mk ℂ (fL y).rep (fL y).rep_ne_zero =
          Projectivization.mk ℂ ![v 0, 1, v 1] (by simp) := (fL y).mk_rep.trans hmk.symm
      rw [Projectivization.mk_eq_mk_iff] at hrep_eq
      obtain ⟨c, hc⟩ := hrep_eq
      have hsymm : (Projectivization.affineChart (0 : Fin 2)).symm ![-v 1] =
          Projectivization.mk ℂ ![1, -v 1] (by simp) := by
        rw [Projectivization.affineChart_symm_apply]
        refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
        rw [one_smul]; ext a; fin_cases a <;> rfl
      change ψ y = (Projectivization.affineChart (0 : Fin 2)).symm ![-v 1]
      rw [hsymm]; dsimp only [ψ]; rw [Projectivization.mk_eq_mk_iff]
      refine ⟨-c, funext fun a ↦ ?_⟩
      fin_cases a
      · have h1 : (c : ℂ) = (fL y).rep 1 := by simpa [Units.smul_def] using congrFun hc 1
        change -(c : ℂ) * 1 = -(fL y).rep 1
        linear_combination -h1
      · have h2 : (c : ℂ) * v 1 = (fL y).rep 2 := by simpa [Units.smul_def] using congrFun hc 2
        change -(c : ℂ) * (-v 1) = (fL y).rep 2
        linear_combination h2
    · have hcont : ContMDiffAt 𝓘₂ 𝓘(ℂ, Fin 1 → ℂ) ω
          (fun y ↦ (Projectivization.affineChart (1 : Fin 2)).symm
            ![-(Projectivization.affineChart 2 (fL y) 1)]) x := by
        have h1 : ContMDiffAt 𝓘₂ 𝓘(ℂ, Fin 1 → ℂ) ω
            (fun y ↦ ![-(Projectivization.affineChart 2 (fL y) 1)]) x :=
          contMDiffAt_pi_module_iff.mpr fun a ↦ by
            fin_cases a
            exact hneg.contMDiffAt.comp x ((hproj 1).contMDiffAt.comp x hchart)
        exact ((Projectivization.contMDiff_affineChart_symm (1 : Fin 2) ω).contMDiffAt).comp x h1
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [hopen] with y hy
      let v := Projectivization.affineChart 2 (fL y)
      have hmk : Projectivization.mk ℂ ![v 0, v 1, 1] (by simp) = fL y := by
        have h1 : Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) 2 1 v)
            (Fin.insertNth_one_ne_zero 2 v) = fL y := by
          rw [← Projectivization.affineChart_symm_apply]
          exact (Projectivization.affineChart 2).left_inv
            (by rwa [Projectivization.affineChart_source])
        refine ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩).trans h1
        rw [one_smul]; ext a; fin_cases a <;> rfl
      have hrep_eq : Projectivization.mk ℂ (fL y).rep (fL y).rep_ne_zero =
          Projectivization.mk ℂ ![v 0, v 1, 1] (by simp) := (fL y).mk_rep.trans hmk.symm
      rw [Projectivization.mk_eq_mk_iff] at hrep_eq
      obtain ⟨c, hc⟩ := hrep_eq
      have hsymm : (Projectivization.affineChart (1 : Fin 2)).symm ![-v 1] =
          Projectivization.mk ℂ ![-v 1, 1] (by simp) := by
        rw [Projectivization.affineChart_symm_apply]
        refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
        rw [one_smul]; ext a; fin_cases a <;> rfl
      change ψ y = (Projectivization.affineChart (1 : Fin 2)).symm ![-v 1]
      rw [hsymm]; dsimp only [ψ]; rw [Projectivization.mk_eq_mk_iff]
      refine ⟨c, funext fun a ↦ ?_⟩
      fin_cases a
      · have h1 : (c : ℂ) * v 1 = (fL y).rep 1 := by simpa [Units.smul_def] using congrFun hc 1
        change (c : ℂ) * (-v 1) = -(fL y).rep 1
        linear_combination -h1
      · have h2 : (c : ℂ) = (fL y).rep 2 := by simpa [Units.smul_def] using congrFun hc 2
        change (c : ℂ) * 1 = (fL y).rep 2
        linear_combination h2
  exact OnePoint.contMDiff_equivProjectivization_symm.comp hψ

/-- In the `false` blow-up chart centered at `pts 0`, `stdConicBundleMap` is the second coordinate
$z_1$. -/
@[simp, grind =] theorem stdConicBundleMap_framedBlowupChartMap_zero_false {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (z : framedChartDomain pts ⟨0, by omega⟩ (stdConicFrame hr3 hgp) false) :
    stdConicBundleMap hr3 hgp
        (framedBlowupChartMap pts ⟨0, by omega⟩ (stdConicFrame hr3 hgp)
          (isCenteredFrameAt_stdConicFrame hr3 hgp) false z) =
      (z.1 1 : OnePoint ℂ) := by
  have hL : Projectivization.map (projContragredient (stdConicFrame hr3 hgp)).symm.toLinearMap
      (projContragredient (stdConicFrame hr3 hgp)).symm.injective
      ((framedBlowupChartMap pts ⟨0, by omega⟩ (stdConicFrame hr3 hgp)
        (isCenteredFrameAt_stdConicFrame hr3 hgp) false z).blowupLine ⟨0, by omega⟩) =
      Projectivization.mk ℂ ![0, -z.1 1, 1] (by simp) := by
    rw [blowupLine_framedBlowupChartMap_self, Projectivization.map_mk]
    simp only [Bool.false_eq_true, ↓reduceIte, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [stdConicBundleMap_eq_of_dual_mk hr3 hgp (by simp) hL,
    equivProjectivization_symm_mk_of_ne_zero one_ne_zero]
  simp

/-- In the `true` blow-up chart centered at `pts 0`, `stdConicBundleMap` sends $(z_0, z_1)$ to
$[1 : z_0] \in \mathbb{P}^1(\mathbb{C})$. -/
theorem stdConicBundleMap_framedBlowupChartMap_zero_true {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts)
    (z : framedChartDomain pts ⟨0, by omega⟩ (stdConicFrame hr3 hgp) true) :
    stdConicBundleMap hr3 hgp
        (framedBlowupChartMap pts ⟨0, by omega⟩ (stdConicFrame hr3 hgp)
          (isCenteredFrameAt_stdConicFrame hr3 hgp) true z) =
      (OnePoint.equivProjectivization ℂ).symm
        (Projectivization.mk ℂ ![1, z.1 0] (by simp)) := by
  have hL : Projectivization.map (projContragredient (stdConicFrame hr3 hgp)).symm.toLinearMap
      (projContragredient (stdConicFrame hr3 hgp)).symm.injective
      ((framedBlowupChartMap pts ⟨0, by omega⟩ (stdConicFrame hr3 hgp)
        (isCenteredFrameAt_stdConicFrame hr3 hgp) true z).blowupLine ⟨0, by omega⟩) =
      Projectivization.mk ℂ ![0, 1, -z.1 0] (by simp) := by
    rw [blowupLine_framedBlowupChartMap_self, Projectivization.map_mk]
    simp only [↓reduceIte, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [stdConicBundleMap_eq_of_dual_mk hr3 hgp (by simp) hL]
  congr 1
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨-1, funext fun i ↦ ?_⟩
  fin_cases i <;> simp

/-- Along the exceptional curve `exceptionalCurveMap pts 0 (stdConicFrame hr3 hgp) _`, the
standard conic bundle morphism is the identity on $\mathbb{P}^1(\mathbb{C})$. -/
@[simp, grind =] theorem stdConicBundleMap_exceptionalCurveMap_zero {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (t : OnePoint ℂ) :
    stdConicBundleMap hr3 hgp
        (exceptionalCurveMap pts ⟨0, by omega⟩ (stdConicFrame hr3 hgp)
          (isCenteredFrameAt_stdConicFrame hr3 hgp) t) = t := by
  induction t using OnePoint.rec with
  | infty =>
    rw [exceptionalCurveMap_infty, stdConicBundleMap_framedBlowupChartMap_zero_true]
    exact equivProjectivization_symm_mk_of_eq_zero one_ne_zero _
  | coe z =>
    rw [exceptionalCurveMap_coe, stdConicBundleMap_framedBlowupChartMap_zero_false]
    rfl

/-- The standard conic bundle morphism `stdConicBundleMap hr3 hgp` is surjective onto
$\mathbb{P}^1(\mathbb{C})$. -/
theorem surjective_stdConicBundleMap {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    Function.Surjective (stdConicBundleMap hr3 hgp) := fun t ↦
  ⟨exceptionalCurveMap pts ⟨0, by omega⟩ (stdConicFrame hr3 hgp)
    (isCenteredFrameAt_stdConicFrame hr3 hgp) t,
    stdConicBundleMap_exceptionalCurveMap_zero hr3 hgp t⟩

/-- Evaluation formula for `stdConicBundleMap` away from `exceptionalCurve pts 0`: if
$g^{-1} \beta(x) = [v_0 : v_1 : v_2]$, then $\phi_{H - E_0}(x) = [v_2 : v_1] \in \mathbb{P}^1$. -/
theorem stdConicBundleMap_of_blowdown_mk_ne_zero {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {x : ComplexPlaneBlowup pts}
    {v : ℂ³} (hv : v ≠ 0) (hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0)
    (hbd : x.blowdown = Projectivization.mk ℂ (stdConicFrame hr3 hgp v)
      ((stdConicFrame hr3 hgp).map_ne_zero_iff.mpr hv)) :
    stdConicBundleMap hr3 hgp x =
      (OnePoint.equivProjectivization ℂ).symm
        (Projectivization.mk ℂ ![v 2, v 1] fun h0 ↦ hv12.elim
          (fun h1 ↦ h1 (by simpa using congrFun h0 1))
          (fun h2 ↦ h2 (by simpa using congrFun h0 0))) := by
  let g := stdConicFrame hr3 hgp
  have hne : x.blowdown ≠ pts ⟨0, by omega⟩ := by
    intro heq
    rw [hbd, ← (isCenteredFrameAt_def _ _).mp (isCenteredFrameAt_stdConicFrame hr3 hgp),
      Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨c, hc⟩ := heq
    have hc' : (c : ℂ) • (![1, 0, 0] : ℂ³) = v := g.injective (by rw [map_smul]; exact hc)
    exact hv12.elim
      (fun h1 ↦ h1 (by simpa using (congrFun hc' 1).symm))
      (fun h2 ↦ h2 (by simpa using (congrFun hc' 2).symm))
  have h021_ne : (![0, -v 2, v 1] : ℂ³) ≠ 0 := fun h0 ↦ hv12.elim
    (fun h1 ↦ h1 (by simpa using congrFun h0 2))
    (fun h2 ↦ h2 (neg_eq_zero.mp (by simpa using congrFun h0 1)))
  have hL_mk : Projectivization.map (projContragredient g).symm.toLinearMap
      (projContragredient g).symm.injective (x.blowupLine ⟨0, by omega⟩) =
      Projectivization.mk ℂ ![0, -v 2, v 1] h021_ne := by
    have hmap_ne : Projectivization.map g.symm.toLinearMap g.symm.injective (pts ⟨0, by omega⟩) ≠
        Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown :=
      fun h ↦ hne.symm (Projectivization.map_injective g.symm.toLinearMap g.symm.injective h)
    have h1 : Projectivization.map g.symm.toLinearMap g.symm.injective (pts ⟨0, by omega⟩) =
        Projectivization.mk ℂ ![1, 0, 0] (by simp) := by
      rw [← (isCenteredFrameAt_def _ _).mp (isCenteredFrameAt_stdConicFrame hr3 hgp),
        Projectivization.map_mk]
      simp only [LinearEquiv.coe_coe, g, LinearEquiv.symm_apply_apply]
    have h2 : Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown =
        Projectivization.mk ℂ v hv := by
      rw [hbd, Projectivization.map_mk]; simp [g]
    have horth1 : projOrthogonal
        (Projectivization.map g.symm.toLinearMap g.symm.injective (pts ⟨0, by omega⟩))
        (Projectivization.mk ℂ ![0, -v 2, v 1] h021_ne) := by
      rw [h1, projOrthogonal_mk_iff]; simp [projDot_def]
    have horth2 : projOrthogonal
        (Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown)
        (Projectivization.mk ℂ ![0, -v 2, v 1] h021_ne) := by
      rw [h2, projOrthogonal_mk_iff]; simp [projDot_def]; ring
    have hcsymm : Projectivization.map (projContragredient g).symm.toLinearMap
        (projContragredient g).symm.injective (x.blowupLine ⟨0, by omega⟩) =
        Projectivization.map (projContragredient g.symm).toLinearMap
          (projContragredient g.symm).injective (x.blowupLine ⟨0, by omega⟩) := by
      congr 1; exact congrArg LinearEquiv.toLinearMap (projContragredient_symm g)
    have horthL1 : projOrthogonal
        (Projectivization.map g.symm.toLinearMap g.symm.injective (pts ⟨0, by omega⟩))
        (Projectivization.map (projContragredient g).symm.toLinearMap
          (projContragredient g).symm.injective (x.blowupLine ⟨0, by omega⟩)) := by
      rw [hcsymm, projOrthogonal_map_projContragredient_iff]
      exact x.projOrthogonal_pts_blowupLine ⟨0, by omega⟩
    have horthL2 : projOrthogonal
        (Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown)
        (Projectivization.map (projContragredient g).symm.toLinearMap
          (projContragredient g).symm.injective (x.blowupLine ⟨0, by omega⟩)) := by
      rw [hcsymm, projOrthogonal_map_projContragredient_iff]
      exact x.projOrthogonal_blowdown_blowupLine ⟨0, by omega⟩
    exact (eq_projJoiningLine_of_projOrthogonal hmap_ne horthL1 horthL2).trans
      (eq_projJoiningLine_of_projOrthogonal hmap_ne horth1 horth2).symm
  rw [stdConicBundleMap_eq_of_dual_mk hr3 hgp h021_ne hL_mk]
  congr 1; simp

/-- Away from `exceptionalCurve pts 0`, if the middle coordinate $v_1$ of
`(stdConicFrame hr3 hgp).symm x.blowdown.rep` is nonzero, then
`stdConicBundleMap hr3 hgp x = (v 2 / v 1 : OnePoint ℂ)`. -/
theorem stdConicBundleMap_of_blowdown_ne_zero_of_ne_zero {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {x : ComplexPlaneBlowup pts}
    (hv1 : (stdConicFrame hr3 hgp).symm x.blowdown.rep 1 ≠ 0) :
    stdConicBundleMap hr3 hgp x =
      (((stdConicFrame hr3 hgp).symm x.blowdown.rep 2 /
        (stdConicFrame hr3 hgp).symm x.blowdown.rep 1 : ℂ) : OnePoint ℂ) := by
  let g := stdConicFrame hr3 hgp
  let v := g.symm x.blowdown.rep
  have hv : v ≠ 0 := g.symm.map_ne_zero_iff.mpr x.blowdown.rep_ne_zero
  have hbd : x.blowdown = Projectivization.mk ℂ (g v) (g.map_ne_zero_iff.mpr hv) := by
    simp [v]
  rw [stdConicBundleMap_of_blowdown_mk_ne_zero hr3 hgp hv (Or.inl hv1) hbd,
    equivProjectivization_symm_mk_of_ne_zero hv1]

/-- Away from `exceptionalCurve pts 0`, if the middle coordinate $v_1$ of
`(stdConicFrame hr3 hgp).symm x.blowdown.rep` vanishes (so $v_2 \ne 0$), then
`stdConicBundleMap hr3 hgp x = ∞`. -/
theorem stdConicBundleMap_of_blowdown_ne_zero_of_eq_zero {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {x : ComplexPlaneBlowup pts}
    (hx : x.blowdown ≠ pts ⟨0, by omega⟩)
    (hv1 : (stdConicFrame hr3 hgp).symm x.blowdown.rep 1 = 0) :
    stdConicBundleMap hr3 hgp x = (∞ : OnePoint ℂ) := by
  let g := stdConicFrame hr3 hgp
  let v := g.symm x.blowdown.rep
  have hv1' : v 1 = 0 := hv1
  have hv : v ≠ 0 := g.symm.map_ne_zero_iff.mpr x.blowdown.rep_ne_zero
  have hv2 : v 2 ≠ 0 := by
    intro h2; apply hx
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    rw [← x.blowdown.mk_rep,
      ← (isCenteredFrameAt_def _ _).mp (isCenteredFrameAt_stdConicFrame hr3 hgp),
      Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v 0) hv0, ?_⟩
    rw [Units.smul_def, Units.val_mk0, ← map_smul]
    have hveq : v 0 • (![1, 0, 0] : ℂ³) = v := by ext i; fin_cases i <;> simp [hv1', h2]
    rw [hveq]; exact g.apply_symm_apply _
  have hbd : x.blowdown = Projectivization.mk ℂ (g v) (g.map_ne_zero_iff.mpr hv) := by
    simp [v]
  rw [stdConicBundleMap_of_blowdown_mk_ne_zero hr3 hgp hv (Or.inr hv2) hbd]
  have hmk : Projectivization.mk ℂ ![v 2, v 1] (by simp [hv2]) =
      Projectivization.mk ℂ ![v 2, 0] (by simp [hv2]) := by simp [hv1']
  rw [hmk, equivProjectivization_symm_mk_of_eq_zero hv2]

end StandardConicBundle

/-! ### 2. Local Blow-Up Chart Formulas at Reducible Fiber Nodes -/

section LocalChartFormulas

/-- Centered projective frame at `pts (k + 1)` ($0 \le k < r - 2$) aligned with `pts 0` and
`pts (r - 1)` so that `stdConicBundleMap` becomes $\sigma_k + z_0 z_1 / b_k$ in the `false`
blow-up chart and $\sigma_k + z_1 / b_k$ in the `true` chart. -/
noncomputable def stdConicNodeFrame {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2)) : ℂ³ ≃ₗ[ℂ] ℂ³ :=
  let g := stdConicFrame hr3 hgp
  let w := g.symm (pts ⟨k.1 + 1, by omega⟩).rep
  let b := stdConicNodeScale hr3 hgp k
  have hb : b ≠ 0 := stdConicNodeScale_ne_zero hr3 hgp k
  let S : ℂ³ ≃ₗ[ℂ] ℂ³ :=
    { toFun := fun x ↦ ![x 0 * w 0 + x 1, x 0 * b, x 0 * w 2 + x 2]
      invFun := fun y ↦ ![y 1 / b, y 0 - (y 1 / b) * w 0, y 2 - (y 1 / b) * w 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp [mul_div_cancel_right₀ _ hb]
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · simp
        · simp [div_mul_cancel₀ _ hb]
        · simp }
  S.trans g

/-- `stdConicNodeFrame hr3 hgp k` is centered at `pts (k + 1)`. -/
theorem isCenteredFrameAt_stdConicNodeFrame {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2)) :
    IsCenteredFrameAt (pts ⟨k.1 + 1, by omega⟩) (stdConicNodeFrame hr3 hgp k) := by
  rw [isCenteredFrameAt_def]
  have h1 : stdConicNodeFrame hr3 hgp k ![1, 0, 0] = (pts ⟨k.1 + 1, by omega⟩).rep := by
    let g := stdConicFrame hr3 hgp
    have hvec : (![(1 : ℂ) * g.symm (pts ⟨k.1 + 1, by omega⟩).rep 0 + 0,
        1 * stdConicNodeScale hr3 hgp k,
        1 * g.symm (pts ⟨k.1 + 1, by omega⟩).rep 2 + 0] : ℂ³) =
        g.symm (pts ⟨k.1 + 1, by omega⟩).rep := by
      ext i; fin_cases i <;> simp [stdConicNodeScale, g]
    change g ![(1 : ℂ) * g.symm (pts ⟨k.1 + 1, by omega⟩).rep 0 + 0,
      1 * stdConicNodeScale hr3 hgp k,
      1 * g.symm (pts ⟨k.1 + 1, by omega⟩).rep 2 + 0] = _
    rw [hvec, g.apply_symm_apply]
  simp [h1]

/-- In the `false` blow-up chart of `stdConicNodeFrame hr3 hgp k` at `pts (k + 1)`,
$\phi_{H - E_0}(z_0, z_1) = \sigma_k + z_0 z_1 / b_k$. -/
@[simp, grind =] theorem stdConicBundleMap_framedBlowupChartMap_node_false {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2))
    (z : framedChartDomain pts ⟨k.1 + 1, by omega⟩ (stdConicNodeFrame hr3 hgp k) false) :
    stdConicBundleMap hr3 hgp
        (framedBlowupChartMap pts ⟨k.1 + 1, by omega⟩ (stdConicNodeFrame hr3 hgp k)
          (isCenteredFrameAt_stdConicNodeFrame hr3 hgp k) false z) =
      ((stdConicPunctures hr3 hgp k +
        z.1 0 * z.1 1 / stdConicNodeScale hr3 hgp k : ℂ) : OnePoint ℂ) := by
  let g := stdConicFrame hr3 hgp
  let w := g.symm (pts ⟨k.1 + 1, by omega⟩).rep
  let b := stdConicNodeScale hr3 hgp k
  have hb : b ≠ 0 := stdConicNodeScale_ne_zero hr3 hgp k
  let v : ℂ³ := ![w 0 + z.1 0, b, w 2 + z.1 0 * z.1 1]
  have hv1 : v 1 ≠ 0 := hb
  have hv : v ≠ 0 := fun h0 ↦ hv1 (by simpa [v] using congrFun h0 1)
  have hbd : (framedBlowupChartMap pts ⟨k.1 + 1, by omega⟩ (stdConicNodeFrame hr3 hgp k)
      (isCenteredFrameAt_stdConicNodeFrame hr3 hgp k) false z).blowdown =
      Projectivization.mk ℂ (g v) (g.map_ne_zero_iff.mpr hv) := by
    rw [blowdown_framedBlowupChartMap]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    change g ![1 * w 0 + z.1 0, 1 * b, 1 * w 2 + z.1 0 * z.1 1] = g v
    simp [v]
  rw [stdConicBundleMap_of_blowdown_mk_ne_zero hr3 hgp hv (Or.inl hv1) hbd,
    equivProjectivization_symm_mk_of_ne_zero hv1]
  congr 1; simp [v, stdConicPunctures, b, w, g, add_div]

/-- In the `true` blow-up chart of `stdConicNodeFrame hr3 hgp k` at `pts (k + 1)`,
$\phi_{H - E_0}(z_0, z_1) = \sigma_k + z_1 / b_k$. -/
@[simp, grind =] theorem stdConicBundleMap_framedBlowupChartMap_node_true {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (k : Fin (r - 2))
    (z : framedChartDomain pts ⟨k.1 + 1, by omega⟩ (stdConicNodeFrame hr3 hgp k) true) :
    stdConicBundleMap hr3 hgp
        (framedBlowupChartMap pts ⟨k.1 + 1, by omega⟩ (stdConicNodeFrame hr3 hgp k)
          (isCenteredFrameAt_stdConicNodeFrame hr3 hgp k) true z) =
      ((stdConicPunctures hr3 hgp k +
        z.1 1 / stdConicNodeScale hr3 hgp k : ℂ) : OnePoint ℂ) := by
  let g := stdConicFrame hr3 hgp
  let w := g.symm (pts ⟨k.1 + 1, by omega⟩).rep
  let b := stdConicNodeScale hr3 hgp k
  have hb : b ≠ 0 := stdConicNodeScale_ne_zero hr3 hgp k
  let v : ℂ³ := ![w 0 + z.1 0 * z.1 1, b, w 2 + z.1 1]
  have hv1 : v 1 ≠ 0 := hb
  have hv : v ≠ 0 := fun h0 ↦ hv1 (by simpa [v] using congrFun h0 1)
  have hbd : (framedBlowupChartMap pts ⟨k.1 + 1, by omega⟩ (stdConicNodeFrame hr3 hgp k)
      (isCenteredFrameAt_stdConicNodeFrame hr3 hgp k) true z).blowdown =
      Projectivization.mk ℂ (g v) (g.map_ne_zero_iff.mpr hv) := by
    rw [blowdown_framedBlowupChartMap]
    simp only [↓reduceIte]
    congr 1
    change g ![1 * w 0 + z.1 0 * z.1 1, 1 * b, 1 * w 2 + z.1 1] = g v
    simp [v]
  rw [stdConicBundleMap_of_blowdown_mk_ne_zero hr3 hgp hv (Or.inl hv1) hbd,
    equivProjectivization_symm_mk_of_ne_zero hv1]
  congr 1; simp [v, stdConicPunctures, b, w, g, add_div]

/-- Centered projective frame at `pts (r - 1)` obtained by cyclically shifting `stdConicFrame` so
that `stdConicBundleMap` becomes $[1 : z_0 z_1]$ in the `false` blow-up chart and $[1 : z_1]$ in
the `true` chart. -/
noncomputable def stdConicInftyFrame {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) : ℂ³ ≃ₗ[ℂ] ℂ³ :=
  let C : ℂ³ ≃ₗ[ℂ] ℂ³ :=
    { toFun := fun x ↦ ![x 1, x 2, x 0]
      invFun := fun y ↦ ![y 2, y 0, y 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp }
  C.trans (stdConicFrame hr3 hgp)

/-- `stdConicInftyFrame hr3 hgp` is centered at `pts (r - 1)`. -/
theorem isCenteredFrameAt_stdConicInftyFrame {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    IsCenteredFrameAt (pts ⟨r - 1, by omega⟩) (stdConicInftyFrame hr3 hgp) := by
  rw [isCenteredFrameAt_def]
  have h1 : stdConicInftyFrame hr3 hgp ![1, 0, 0] = (pts ⟨r - 1, by omega⟩).rep := by
    change stdConicFrame hr3 hgp ![0, 0, 1] = _; exact stdConicFrame_e2 hr3 hgp
  simp [h1]

/-- In the `false` blow-up chart of `stdConicInftyFrame hr3 hgp` at `pts (r - 1)`,
$\phi_{H - E_0}(z_0, z_1) = (z_0 z_1)^{-1}$ when $z_0 z_1 \ne 0$. -/
theorem stdConicBundleMap_framedBlowupChartMap_infty_false_of_ne_zero {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (z : framedChartDomain pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp) false)
    (hz : z.1 0 * z.1 1 ≠ 0) :
    stdConicBundleMap hr3 hgp
        (framedBlowupChartMap pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp)
          (isCenteredFrameAt_stdConicInftyFrame hr3 hgp) false z) =
      (((z.1 0 * z.1 1)⁻¹ : ℂ) : OnePoint ℂ) := by
  let g := stdConicFrame hr3 hgp
  let v : ℂ³ := ![z.1 0, z.1 0 * z.1 1, 1]
  have hv2 : v 2 ≠ 0 := one_ne_zero
  have hv : v ≠ 0 := fun h0 ↦ hv2 (by simpa [v] using congrFun h0 2)
  have hbd : (framedBlowupChartMap pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp)
      (isCenteredFrameAt_stdConicInftyFrame hr3 hgp) false z).blowdown =
      Projectivization.mk ℂ (g v) (g.map_ne_zero_iff.mpr hv) := by
    rw [blowdown_framedBlowupChartMap]; simp [stdConicInftyFrame, v, g]
  rw [stdConicBundleMap_of_blowdown_mk_ne_zero hr3 hgp hv (Or.inr hv2) hbd,
    equivProjectivization_symm_mk_of_ne_zero (by simpa [v] using hz)]
  simp [v]

/-- In the `false` blow-up chart of `stdConicInftyFrame hr3 hgp` at `pts (r - 1)`,
$\phi_{H - E_0}(z_0, z_1) = \infty$ when $z_0 z_1 = 0$. -/
theorem stdConicBundleMap_framedBlowupChartMap_infty_false_of_eq_zero {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (z : framedChartDomain pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp) false)
    (hz : z.1 0 * z.1 1 = 0) :
    stdConicBundleMap hr3 hgp
        (framedBlowupChartMap pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp)
          (isCenteredFrameAt_stdConicInftyFrame hr3 hgp) false z) = (∞ : OnePoint ℂ) := by
  let g := stdConicFrame hr3 hgp
  let v : ℂ³ := ![z.1 0, z.1 0 * z.1 1, 1]
  have hv2 : v 2 ≠ 0 := one_ne_zero
  have hv : v ≠ 0 := fun h0 ↦ hv2 (by simpa [v] using congrFun h0 2)
  have hbd : (framedBlowupChartMap pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp)
      (isCenteredFrameAt_stdConicInftyFrame hr3 hgp) false z).blowdown =
      Projectivization.mk ℂ (g v) (g.map_ne_zero_iff.mpr hv) := by
    rw [blowdown_framedBlowupChartMap]; simp [stdConicInftyFrame, v, g]
  rw [stdConicBundleMap_of_blowdown_mk_ne_zero hr3 hgp hv (Or.inr hv2) hbd]
  have hmk : Projectivization.mk ℂ ![v 2, v 1] (by simp [v]) =
      Projectivization.mk ℂ ![1, 0] (by simp) := by simp [v, hz]
  rw [hmk, equivProjectivization_symm_mk_of_eq_zero one_ne_zero]

/-- In the `true` blow-up chart of `stdConicInftyFrame hr3 hgp` at `pts (r - 1)`,
$\phi_{H - E_0}(z_0, z_1) = z_1^{-1}$ when $z_1 \ne 0$. -/
theorem stdConicBundleMap_framedBlowupChartMap_infty_true_of_ne_zero {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (z : framedChartDomain pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp) true)
    (hz : z.1 1 ≠ 0) :
    stdConicBundleMap hr3 hgp
        (framedBlowupChartMap pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp)
          (isCenteredFrameAt_stdConicInftyFrame hr3 hgp) true z) =
      (((z.1 1)⁻¹ : ℂ) : OnePoint ℂ) := by
  let g := stdConicFrame hr3 hgp
  let v : ℂ³ := ![z.1 0 * z.1 1, z.1 1, 1]
  have hv2 : v 2 ≠ 0 := one_ne_zero
  have hv : v ≠ 0 := fun h0 ↦ hv2 (by simpa [v] using congrFun h0 2)
  have hbd : (framedBlowupChartMap pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp)
      (isCenteredFrameAt_stdConicInftyFrame hr3 hgp) true z).blowdown =
      Projectivization.mk ℂ (g v) (g.map_ne_zero_iff.mpr hv) := by
    rw [blowdown_framedBlowupChartMap]; simp [stdConicInftyFrame, v, g]
  rw [stdConicBundleMap_of_blowdown_mk_ne_zero hr3 hgp hv (Or.inr hv2) hbd,
    equivProjectivization_symm_mk_of_ne_zero (by simpa [v] using hz)]
  simp [v]

/-- In the `true` blow-up chart of `stdConicInftyFrame hr3 hgp` at `pts (r - 1)`,
$\phi_{H - E_0}(z_0, z_1) = \infty$ when $z_1 = 0$. -/
theorem stdConicBundleMap_framedBlowupChartMap_infty_true_of_eq_zero {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (z : framedChartDomain pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp) true)
    (hz : z.1 1 = 0) :
    stdConicBundleMap hr3 hgp
        (framedBlowupChartMap pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp)
          (isCenteredFrameAt_stdConicInftyFrame hr3 hgp) true z) = (∞ : OnePoint ℂ) := by
  let g := stdConicFrame hr3 hgp
  let v : ℂ³ := ![z.1 0 * z.1 1, z.1 1, 1]
  have hv2 : v 2 ≠ 0 := one_ne_zero
  have hv : v ≠ 0 := fun h0 ↦ hv2 (by simpa [v] using congrFun h0 2)
  have hbd : (framedBlowupChartMap pts ⟨r - 1, by omega⟩ (stdConicInftyFrame hr3 hgp)
      (isCenteredFrameAt_stdConicInftyFrame hr3 hgp) true z).blowdown =
      Projectivization.mk ℂ (g v) (g.map_ne_zero_iff.mpr hv) := by
    rw [blowdown_framedBlowupChartMap]; simp [stdConicInftyFrame, v, g]
  rw [stdConicBundleMap_of_blowdown_mk_ne_zero hr3 hgp hv (Or.inr hv2) hbd]
  have hmk : Projectivization.mk ℂ ![v 2, v 1] (by simp [v]) =
      Projectivization.mk ℂ ![1, 0] (by simp) := by simp [v, hz]
  rw [hmk, equivProjectivization_symm_mk_of_eq_zero one_ne_zero]

end LocalChartFormulas

end AlgebraicGeometry
