module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.CremonaPolynomial
public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.PlaneBlowup

import Mathlib.Analysis.Complex.AbsMax

/-!
# Standard Quadratic Cremona Biholomorphisms on Complex Plane Blow-Ups

This module lifts the standard three-point quadratic Cremona involution `stdCremonaPoints`
($3 \le r$) to a global biholomorphism `stdCremonaBlowupEquiv` between simultaneous complex
plane blow-ups `ComplexPlaneBlowup pts` and `ComplexPlaneBlowup (stdCremonaPtsEmb ...)`,
analyzes its action on exceptional curves and coordinate lines, and records symmetry helpers for
`complexPlaneBlowupCongr`, `complexPlaneBlowupLinear`, and `complexPlaneBlowupPerm`.

## Main declarations

* `AlgebraicGeometry.stdCremonaPoints_injective`, `AlgebraicGeometry.isOpen_isInCoordTorus`,
  `AlgebraicGeometry.dense_liftFromComplement_coordTorus`,
  `AlgebraicGeometry.complexPlaneBlowupCongr`: coordinate-torus topology and congruence lifts.
* `AlgebraicGeometry.stdCremonaPtsEmb`, `AlgebraicGeometry.stdCremonaBlowupEquiv`,
  `AlgebraicGeometry.blowdown_stdCremonaBlowupEquiv_of_isInCoordTorus`,
  `AlgebraicGeometry.image_exceptionalCurve_stdCremonaBlowupEquiv_ge`,
  `AlgebraicGeometry.mem_image_exceptionalCurve_stdCremonaBlowupEquiv_of_not_mem_range`,
  `AlgebraicGeometry.finite_exceptionalCurve_blowdown_mem_range_cremona`:
  global standard Cremona biholomorphisms, coordinate-torus blowdown action, exceptional-curve
  images, and finite exceptional overlaps.
* `AlgebraicGeometry.blowdown_complexPlaneBlowupLinear_symm`,
  `AlgebraicGeometry.blowdown_complexPlaneBlowupPerm_symm`:
  inverse blowdown identities for linear and permutation blow-up biholomorphisms.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ²" => Fin 2 → ℂ
local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)
local notation "𝓘₂" => 𝓘(ℂ, Fin 2 → ℂ)

/-! ### 1. Cremona Injectivity, Manifold Helpers, and Torus Density -/

section Helpers

private lemma projectivization_map_symm (A : ℂ³ ≃ₗ[ℂ] ℂ³) (p : ℙ²) :
    Projectivization.map A.symm.toLinearMap A.symm.injective
      (Projectivization.map A.toLinearMap A.injective p) = p := by
  induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]

private lemma projectivization_map_apply_symm (A : ℂ³ ≃ₗ[ℂ] ℂ³) (p : ℙ²) :
    Projectivization.map A.toLinearMap A.injective
      (Projectivization.map A.symm.toLinearMap A.symm.injective p) = p := by
  induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]

/-- A configuration obtained by `stdCremonaPoints` from an injective tuple sending `0, 1, 2` to
the coordinate vertices and `3 ≤ j` into `U_tor` remains injective. -/
theorem stdCremonaPoints_injective {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r → ℙ²}
    (hinj : Function.Injective pts)
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) :
    Function.Injective (stdCremonaPoints pts) := by
  intro i j hij
  by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
  · rw [stdCremonaPoints_of_lt pts hi, stdCremonaPoints_of_lt pts hj] at hij
    exact hinj hij
  · have hge : 3 ≤ j.1 := not_lt.mp hj
    rw [stdCremonaPoints_of_lt pts hi, stdCremonaPoints_of_ge pts hge] at hij
    have h1 := hstd ⟨i.1, hi⟩
    change pts i = stdThreePoints ⟨i.1, hi⟩ at h1
    have hnot : ¬ IsInCoordTorus (pts i) := h1 ▸ not_isInCoordTorus_stdThreePoints ⟨i.1, hi⟩
    exact absurd (hij ▸ (htor j hge).cremonaPoint) hnot
  · have hge : 3 ≤ i.1 := not_lt.mp hi
    rw [stdCremonaPoints_of_ge pts hge, stdCremonaPoints_of_lt pts hj] at hij
    have h1 := hstd ⟨j.1, hj⟩
    change pts j = stdThreePoints ⟨j.1, hj⟩ at h1
    have hnot : ¬ IsInCoordTorus (pts j) := h1 ▸ not_isInCoordTorus_stdThreePoints ⟨j.1, hj⟩
    exact absurd (hij.symm ▸ (htor i hge).cremonaPoint) hnot
  · have hgei : 3 ≤ i.1 := not_lt.mp hi
    have hgej : 3 ≤ j.1 := not_lt.mp hj
    rw [stdCremonaPoints_of_ge pts hgei, stdCremonaPoints_of_ge pts hgej] at hij
    have hcr := congrArg cremonaPoint hij
    rw [cremonaPoint_cremonaPoint_of_isInCoordTorus (htor i hgei),
      cremonaPoint_cremonaPoint_of_isInCoordTorus (htor j hgej)] at hcr
    exact hinj hcr

/-- Reindexing `ComplexPlaneBlowup pts₁` to `ComplexPlaneBlowup pts₂` along pointwise equality
`∀ i, pts₁ i = pts₂ i` as a canonical biholomorphism. -/
noncomputable def complexPlaneBlowupCongr {r : ℕ} {pts₁ pts₂ : Fin r ↪ ℙ²}
    (h : ∀ i, pts₁ i = pts₂ i) :
    ComplexPlaneBlowup pts₁ ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ComplexPlaneBlowup pts₂ where
  toFun x := ⟨x.1, fun i ↦ by rw [← h i]; exact x.2 i⟩
  invFun y := ⟨y.1, fun i ↦ by rw [h i]; exact y.2 i⟩
  left_inv _ := ComplexPlaneBlowup.ext rfl fun _ ↦ rfl
  right_inv _ := ComplexPlaneBlowup.ext rfl fun _ ↦ rfl
  contMDiff_toFun :=
    contMDiff_iff_blowdown_and_blowupLine.mpr ⟨contMDiff_blowdown, fun _ ↦ contMDiff_blowupLine _⟩
  contMDiff_invFun :=
    contMDiff_iff_blowdown_and_blowupLine.mpr ⟨contMDiff_blowdown, fun _ ↦ contMDiff_blowupLine _⟩

@[simp, grind =] theorem blowdown_complexPlaneBlowupCongr {r : ℕ} {pts₁ pts₂ : Fin r ↪ ℙ²}
    (h : ∀ i, pts₁ i = pts₂ i) (x : ComplexPlaneBlowup pts₁) :
    (complexPlaneBlowupCongr h x).blowdown = x.blowdown := by rfl

@[simp, grind =] theorem blowdown_complexPlaneBlowupCongr_symm {r : ℕ} {pts₁ pts₂ : Fin r ↪ ℙ²}
    (h : ∀ i, pts₁ i = pts₂ i) (y : ComplexPlaneBlowup pts₂) :
    ((complexPlaneBlowupCongr h).symm y).blowdown = y.blowdown := by rfl

@[simp, grind =] theorem blowupLine_complexPlaneBlowupCongr {r : ℕ} {pts₁ pts₂ : Fin r ↪ ℙ²}
    (h : ∀ i, pts₁ i = pts₂ i) (x : ComplexPlaneBlowup pts₁) (i : Fin r) :
    (complexPlaneBlowupCongr h x).blowupLine i = x.blowupLine i := by rfl

private lemma contMDiff_complexPlaneBlowupCongr {r : ℕ} {pts₁ pts₂ : Fin r ↪ ℙ²}
    (h : ∀ i, pts₁ i = pts₂ i) : ContMDiff 𝓘₂ 𝓘₂ ω (complexPlaneBlowupCongr h) :=
  contMDiff_iff_blowdown_and_blowupLine.mpr ⟨contMDiff_blowdown, fun _ ↦ contMDiff_blowupLine _⟩

private lemma isInCoordTorus_eq_compl_vanishing :
    {p : ℙ² | IsInCoordTorus p} =
      ({p : ℙ² | p.rep 0 = 0} ∪ {p : ℙ² | p.rep 1 = 0} ∪ {p : ℙ² | p.rep 2 = 0})ᶜ := by
  ext p; rw [Set.mem_ofPred_eq, isInCoordTorus_def, Set.mem_compl_iff, Set.mem_union,
    Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  push Not; refine ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ k ↦ ?_⟩
  fin_cases k <;> assumption

private lemma isClosed_coordZero (k : Fin 3) : IsClosed {p : ℙ² | p.rep k = 0} := by
  let V0 := {v : ℂ³ // v ≠ 0}
  have : Nonempty V0 := ⟨⟨![1, 0, 0], by simp⟩⟩
  have hq : IsOpenQuotientMap (Projectivization.mk' ℂ (V := ℂ³)) :=
    Projectivization.isOpenQuotientMap_mk'
  rw [← hq.isQuotientMap.isClosed_preimage]
  have hpre : Projectivization.mk' ℂ ⁻¹' {p : ℙ² | p.rep k = 0} = {v : V0 | v.1 k = 0} := by
    ext v
    change (Projectivization.mk ℂ v.1 v.2).rep k = 0 ↔ v.1 k = 0
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
    have hvk := congrFun hu k
    rw [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hvk
    rw [← hvk, mul_eq_zero, or_iff_right u.ne_zero]
  rw [hpre]
  exact isClosed_eq ((continuous_apply k).comp continuous_subtype_val) continuous_const

/-- The coordinate torus `U_tor = {p : ℙ² | IsInCoordTorus p}` is open in `ℙ ℂ (Fin 3 → ℂ)`. -/
theorem isOpen_isInCoordTorus : IsOpen {p : ℙ² | IsInCoordTorus p} := by
  rw [isInCoordTorus_eq_compl_vanishing, isOpen_compl_iff]
  exact ((isClosed_coordZero 0).union (isClosed_coordZero 1)).union (isClosed_coordZero 2)

/-- The coordinate torus `U_tor` is dense in `ℙ ℂ (Fin 3 → ℂ)`. -/
theorem dense_isInCoordTorus : Dense {p : ℙ² | IsInCoordTorus p} := by
  intro p; rw [mem_closure_iff_nhds]; intro U hU
  induction p using Projectivization.ind with | h v hv =>
  let w : ℂ³ := fun k ↦ if v k = 0 then 1 else 0
  let V0 := {x : ℂ³ // x ≠ 0}
  let f : ℂ → ℂ³ := fun t ↦ v + t • w
  have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hfv0 : f 0 ≠ 0 := by simpa [f] using hv
  have hnhds : {t : ℂ | f t ≠ 0} ∈ 𝓝 (0 : ℂ) := (isOpen_ne.preimage hf_cont).mem_nhds hfv0
  have hcont0 : ContinuousAt (fun t : {t : ℂ // f t ≠ 0} ↦
      Projectivization.mk ℂ (f t.1) t.2) ⟨0, hfv0⟩ := by
    have hc' : Continuous (fun t : {t : ℂ // f t ≠ 0} ↦
        Projectivization.mk' ℂ (V := ℂ³) ⟨f t.1, t.2⟩) :=
      Projectivization.isOpenQuotientMap_mk'.continuous.comp
        (Continuous.subtype_mk (hf_cont.comp continuous_subtype_val) _)
    exact hc'.continuousAt
  have ht_nhds : (fun t : {t : ℂ // f t ≠ 0} ↦ Projectivization.mk ℂ (f t.1) t.2) ⁻¹' U ∈
      𝓝 (⟨0, hfv0⟩ : {t : ℂ // f t ≠ 0}) := by
    apply hcont0.preimage_mem_nhds
    simpa [f] using hU
  rw [Metric.mem_nhds_iff] at hnhds ht_nhds
  obtain ⟨ε₁, hε₁, hball₁⟩ := hnhds
  obtain ⟨ε₂, hε₂, hball₂⟩ := ht_nhds
  let m : ℝ := min ε₁ ε₂
  have hm : 0 < m := lt_min hε₁ hε₂
  let δ : ℂ := ((m / 2 : ℝ) : ℂ)
  have hδ0 : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hm).ne'
  have hδ_norm : dist δ 0 < m := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hm).le]
    exact half_lt_self hm
  have hδ1 : f δ ≠ 0 := hball₁ (lt_of_lt_of_le hδ_norm (min_le_left _ _))
  have hδ2 : dist (⟨δ, hδ1⟩ : {t : ℂ // f t ≠ 0}) ⟨0, hfv0⟩ < ε₂ :=
    lt_of_lt_of_le hδ_norm (min_le_right _ _)
  refine ⟨Projectivization.mk ℂ (f δ) hδ1, hball₂ hδ2, ?_⟩
  rw [Set.mem_ofPred_eq, isInCoordTorus_mk_iff]
  intro k; dsimp [f, w]; by_cases hk : v k = 0 <;> simp [hk, hδ0]

/-- The image of the coordinate torus inside `(Set.range pts)ᶜ` is dense in `ComplexPlaneBlowup`. -/
theorem dense_liftFromComplement_coordTorus {r : ℕ} (pts : Fin r ↪ ℙ²) :
    Dense (liftFromComplement pts ''
      {q : blowupComplementOpens pts | IsInCoordTorus q.1}) := by
  have hcomp_dense : Dense {q : blowupComplementOpens pts | IsInCoordTorus q.1} := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨x, hxU⟩ := hUne
    have hUo_amb : IsOpen (Subtype.val '' U) :=
      (blowupComplementOpens pts).isOpen.isOpenEmbedding_subtypeVal.isOpenMap U hUo
    obtain ⟨p, ⟨q, hqU, rfl⟩, hp_tor⟩ :=
      dense_iff_inter_open.mp dense_isInCoordTorus (Subtype.val '' U) hUo_amb
        ⟨x.1, Set.mem_image_of_mem _ hxU⟩
    exact ⟨q, hqU, hp_tor⟩
  have hc : Continuous (liftFromComplement pts) := (contMDiff_liftFromComplement pts).continuous
  have hsub : Set.range (liftFromComplement pts) ⊆
      closure (liftFromComplement pts ''
        {q : blowupComplementOpens pts | IsInCoordTorus q.1}) := by
    rintro x ⟨q, rfl⟩
    exact image_closure_subset_closure_image hc ⟨q, hcomp_dense q, rfl⟩
  rw [dense_iff_closure_eq]
  exact Set.eq_univ_of_subset (closure_minimal hsub isClosed_closure)
    (denseRange_liftFromComplement pts).closure_range

private lemma contMDiffAt_mk_of_eventually {k : ℕ} {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞ω} {F : M → Fin (k + 1) → ℂ}
    {g : M → ℙ ℂ (Fin (k + 1) → ℂ)} {x : M}
    (hF : ContMDiffAt I 𝓘(ℂ, Fin (k + 1) → ℂ) n F x) (hx : F x ≠ 0)
    (hfg : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, g y = Projectivization.mk ℂ (F y) hy) :
    ContMDiffAt I 𝓘(ℂ, Fin k → ℂ) n g x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hc (a : Fin (k + 1)) : ContMDiffAt I 𝓘(ℂ) n (fun y ↦ F y a) x :=
    ((ContinuousLinearMap.proj a : (Fin (k + 1) → ℂ) →L[ℂ] ℂ).contDiff.contMDiff.contMDiffAt).comp
      x hF
  have hR : ContMDiffAt I 𝓘(ℂ, Fin k → ℂ) n (fun y a ↦ F y (j.succAbove a) / F y j) x :=
    contMDiffAt_pi_module_iff.mpr fun a ↦ by
      have hdiv : ContDiffAt ℂ n (fun p : ℂ × ℂ ↦ p.1 / p.2) (F x (j.succAbove a), F x j) :=
        contDiffAt_fst.div contDiffAt_snd hj
      exact hdiv.contMDiffAt.comp x ((hc (j.succAbove a)).prodMk_space (hc j))
  refine (((Projectivization.contMDiff_affineChart_symm j n).contMDiffAt).comp x
    hR).congr_of_eventuallyEq ?_
  filter_upwards [Filter.inter_mem hfg
    ((hc j).continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hj))]
    with y ⟨⟨hy_ne, hgy⟩, hyj⟩
  have hmk := Projectivization.affineChart_mk j (hv := hy_ne)
  simp only [Function.comp_apply, hgy, ← hmk]
  exact ((Projectivization.affineChart j).left_inv
    (by rw [Projectivization.affineChart_source, Projectivization.mk_mem_affineOpen_iff];
        exact hyj)).symm

private lemma mk_insertNth_affineChart {m : ℕ} {i : Fin (m + 1)} {y : ℙ ℂ (Fin (m + 1) → ℂ)}
    (hy : y ∈ Projectivization.affineOpen i) :
    Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (Projectivization.affineChart i y))
      (Fin.insertNth_one_ne_zero i _) = y := by
  rw [← Projectivization.affineChart_symm_apply]
  exact (Projectivization.affineChart i).left_inv (by rwa [Projectivization.affineChart_source])

private lemma contMDiff_projectivizationMap {m k : ℕ} {n : ℕ∞ω}
    (f : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ)) (hf : Function.Injective f) :
    ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin k → ℂ) n (Projectivization.map f hf) := fun x ↦ by
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x
  let G : (Fin m → ℂ) → Fin (k + 1) → ℂ := fun z ↦ f (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z)
  have hG : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (k + 1) → ℂ) n G :=
    (f.toContinuousLinearMap.contDiff.comp
      ((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) i contDiff_id)).contMDiff
  have hci := (Projectivization.contMDiffOn_affineChart i n).contMDiffAt
    ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
  refine contMDiffAt_mk_of_eventually (F := G ∘ Projectivization.affineChart i)
    (hG.contMDiffAt.comp x hci) ((map_ne_zero_iff f hf).mpr (Fin.insertNth_one_ne_zero i _)) ?_
  filter_upwards [(Projectivization.isOpen_affineOpen i).mem_nhds hi] with y hy
  refine ⟨(map_ne_zero_iff f hf).mpr (Fin.insertNth_one_ne_zero i _), ?_⟩
  conv_lhs => rw [← mk_insertNth_affineChart hy]
  simp [Projectivization.map_mk, G]

private lemma contMDiffAt_projJoiningLine₂ {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ² M]
    {f g : M → ℙ²} {x : M} (hf : ContMDiffAt 𝓘₂ 𝓘₂ ω f x) (hg : ContMDiffAt 𝓘₂ 𝓘₂ ω g x)
    (hne : f x ≠ g x) :
    ContMDiffAt 𝓘₂ 𝓘₂ ω (fun y ↦ projJoiningLineOn (f y) (g y)) x := by
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen (f x)
  obtain ⟨j, hj⟩ := Projectivization.exists_mem_affineOpen (g x)
  let vf : M → ℂ³ := fun y ↦
    Fin.insertNth (α := fun _ ↦ ℂ) i 1 (Projectivization.affineChart i (f y))
  let vg : M → ℂ³ := fun y ↦
    Fin.insertNth (α := fun _ ↦ ℂ) j 1 (Projectivization.affineChart j (g y))
  have hvf : ContMDiffAt 𝓘₂ 𝓘(ℂ, ℂ³) ω vf x :=
    (((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) i
      contDiff_id).contMDiff.contMDiffAt).comp x
      (((Projectivization.contMDiffOn_affineChart i ω).contMDiffAt
        ((Projectivization.isOpen_affineOpen i).mem_nhds hi)).comp x hf)
  have hvg : ContMDiffAt 𝓘₂ 𝓘(ℂ, ℂ³) ω vg x :=
    (((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) j
      contDiff_id).contMDiff.contMDiffAt).comp x
      (((Projectivization.contMDiffOn_affineChart j ω).contMDiffAt
        ((Projectivization.isOpen_affineOpen j).mem_nhds hj)).comp x hg)
  let crossBilin : ℂ³ × ℂ³ → ℂ³ := fun p ↦ projCross p.1 p.2
  have hcb : ContDiff ℂ ω crossBilin := by
    have heq : crossBilin = fun p : ℂ³ × ℂ³ ↦
        ![p.1 1 * p.2 2 - p.1 2 * p.2 1, p.1 2 * p.2 0 - p.1 0 * p.2 2,
          p.1 0 * p.2 1 - p.1 1 * p.2 0] := funext fun p ↦ projCross_def p.1 p.2
    rw [heq]
    apply contDiff_pi.mpr; intro k
    have hc1 (a : Fin 3) : ContDiff ℂ ω (fun p : ℂ³ × ℂ³ ↦ p.1 a) :=
      (ContinuousLinearMap.proj a : ℂ³ →L[ℂ] ℂ).contDiff.comp contDiff_fst
    have hc2 (a : Fin 3) : ContDiff ℂ ω (fun p : ℂ³ × ℂ³ ↦ p.2 a) :=
      (ContinuousLinearMap.proj a : ℂ³ →L[ℂ] ℂ).contDiff.comp contDiff_snd
    fin_cases k
    · exact ((hc1 1).mul (hc2 2)).sub ((hc1 2).mul (hc2 1))
    · exact ((hc1 2).mul (hc2 0)).sub ((hc1 0).mul (hc2 2))
    · exact ((hc1 0).mul (hc2 1)).sub ((hc1 1).mul (hc2 0))
  let F : M → ℂ³ := fun y ↦ crossBilin (vf y, vg y)
  have hF : ContMDiffAt 𝓘₂ 𝓘(ℂ, ℂ³) ω F x :=
    hcb.contMDiff.contMDiffAt.comp x (hvf.prodMk_space hvg)
  have hFx : F x ≠ 0 := by
    refine projCross_ne_zero_of_mk_ne (Fin.insertNth_one_ne_zero i _)
      (Fin.insertNth_one_ne_zero j _) ?_
    rwa [mk_insertNth_affineChart hi, mk_insertNth_affineChart hj]
  refine contMDiffAt_mk_of_eventually hF hFx ?_
  have hf_open : ∀ᶠ y in 𝓝 x, f y ∈ Projectivization.affineOpen i :=
    hf.continuousAt.preimage_mem_nhds ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
  have hg_open : ∀ᶠ y in 𝓝 x, g y ∈ Projectivization.affineOpen j :=
    hg.continuousAt.preimage_mem_nhds ((Projectivization.isOpen_affineOpen j).mem_nhds hj)
  have hne_open : ∀ᶠ y in 𝓝 x, f y ≠ g y :=
    (hf.continuousAt.prodMk hg.continuousAt).preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  filter_upwards [hf_open, hg_open, hne_open] with y hyf hyg hyne
  have hy_mk_ne : Projectivization.mk ℂ (vf y) (Fin.insertNth_one_ne_zero i _) ≠
      Projectivization.mk ℂ (vg y) (Fin.insertNth_one_ne_zero j _) := by
    rwa [mk_insertNth_affineChart hyf, mk_insertNth_affineChart hyg]
  refine ⟨projCross_ne_zero_of_mk_ne _ _ hy_mk_ne, ?_⟩
  rw [projJoiningLineOn_of_ne hyne]
  have h1 := projJoiningLine_mk (Fin.insertNth_one_ne_zero i _)
    (Fin.insertNth_one_ne_zero j _) hy_mk_ne
  simpa [F, crossBilin, mk_insertNth_affineChart hyf, mk_insertNth_affineChart hyg] using h1

end Helpers

/-! ### 2. Standard and Framed Cremona Biholomorphisms -/

section CremonaBiholomorphism

private def flipPerm (k : Fin 3) : Equiv.Perm (Fin 3) :=
  match k with
  | 0 => Equiv.swap 1 2
  | 1 => Equiv.swap 0 2
  | 2 => Equiv.swap 0 1

private lemma flipPerm_apply_val (k i : Fin 3) :
    flipPerm k i = match k, i with
      | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1
      | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2 := by
  fin_cases k <;> fin_cases i <;> decide

private lemma flipPerm_self (k : Fin 3) : flipPerm k k = k := by
  fin_cases k <;> decide

private lemma flipPerm_apply_third {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    flipPerm a c = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [flipPerm]

private def flipVec (k : Fin 3) : ℂ³ ≃ₗ[ℂ] ℂ³ :=
  LinearEquiv.funCongrLeft ℂ ℂ (flipPerm k)

private lemma flipVec_apply (k : Fin 3) (v : ℂ³) (i : Fin 3) :
    flipVec k v i = v (flipPerm k i) := by
  fin_cases k <;> simp [flipVec, flipPerm]

private lemma flipVec_toLinearMap_apply (k : Fin 3) (v : ℂ³) (i : Fin 3) :
    (flipVec k).toLinearMap v i = v (flipPerm k i) :=
  flipVec_apply k v i

private lemma flipVec_single_self (k : Fin 3) :
    flipVec k (Pi.single k 1) = Pi.single k 1 := by
  funext i; rw [flipVec_apply]; fin_cases k <;> fin_cases i <;>
    simp [flipPerm_apply_val]

private lemma projDot_flipVec (k : Fin 3) (v w : ℂ³) :
    projDot (flipVec k v) (flipVec k w) = projDot v w := by
  fin_cases k <;> simp [projDot_def, flipVec_apply, flipPerm_apply_val] <;> ring

private lemma flipVec_stdThreePoints (k j : Fin 3) :
    Projectivization.map (flipVec k).toLinearMap (flipVec k).injective (stdThreePoints j) =
      stdThreePoints (flipPerm k j) := by
  rw [stdThreePoints_def, stdThreePoints_def, Projectivization.map_mk]
  congr 1; funext i; rw [flipVec_toLinearMap_apply]
  fin_cases k <;> fin_cases j <;> fin_cases i <;>
    simp [flipPerm_apply_val]

private lemma projOrthogonal_stdThreePoints_iff (k : Fin 3) (L : ℙ²) :
    projOrthogonal (stdThreePoints k) L ↔ L.rep k = 0 := by
  have h0 := projOrthogonal_mk_iff (v := Pi.single k (1 : ℂ))
    (fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h k)) L.rep_ne_zero
  rw [← stdThreePoints_def k, L.mk_rep] at h0
  rw [h0, projDot_def]; fin_cases k <;> simp

private lemma projectivization_map_flip_flip (k : Fin 3) (p : ℙ²) :
    Projectivization.map (flipVec k).toLinearMap (flipVec k).injective
      (Projectivization.map (flipVec k).toLinearMap (flipVec k).injective p) = p := by
  induction p using Projectivization.ind with | h v hv =>
  simp only [Projectivization.map_mk]
  congr 1; funext i; rw [flipVec_toLinearMap_apply, flipVec_toLinearMap_apply]
  have hk : flipPerm k (flipPerm k i) = i := by fin_cases k <;> fin_cases i <;> decide
  rw [hk]

private lemma projOrthogonal_flipVec_iff (k : Fin 3) (p L : ℙ²) :
    projOrthogonal (Projectivization.map (flipVec k).toLinearMap (flipVec k).injective p)
        (Projectivization.map (flipVec k).toLinearMap (flipVec k).injective L) ↔
      projOrthogonal p L := by
  induction p using Projectivization.ind with | h v hv =>
  induction L using Projectivization.ind with | h w hw =>
  simp [Projectivization.map_mk, projOrthogonal_mk_iff, projDot_flipVec]

private noncomputable def dualFlipLine {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (x : ComplexPlaneBlowup pts) (k : Fin 3) : ℙ² :=
  Projectivization.map (flipVec k).toLinearMap (flipVec k).injective
    (x.blowupLine ⟨k.1, by omega⟩)

private lemma contMDiff_dualFlipLine {r : ℕ} (hr3 : 3 ≤ r) (pts : Fin r ↪ ℙ²) (k : Fin 3) :
    ContMDiff 𝓘₂ 𝓘₂ ω (fun x : ComplexPlaneBlowup pts ↦ dualFlipLine hr3 x k) :=
  (contMDiff_projectivizationMap (flipVec k).toLinearMap (flipVec k).injective).comp
    (contMDiff_blowupLine ⟨k.1, by omega⟩)

private lemma projOrthogonal_stdThreePoints_dualFlipLine {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (x : ComplexPlaneBlowup pts) (k : Fin 3) :
    projOrthogonal (stdThreePoints k) (dualFlipLine hr3 x k) := by
  have h0 : projOrthogonal (stdThreePoints k) (x.blowupLine ⟨k.1, by omega⟩) := by
    rw [← hstd k]; exact x.projOrthogonal_pts_blowupLine ⟨k.1, by omega⟩
  have h1 := (projOrthogonal_flipVec_iff k (stdThreePoints k) (x.blowupLine ⟨k.1, by omega⟩)).mpr h0
  rwa [flipVec_stdThreePoints, flipPerm_self] at h1

private lemma rep_dualFlipLine_coord_zero {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (x : ComplexPlaneBlowup pts) (k : Fin 3) :
    (dualFlipLine hr3 x k).rep k = 0 :=
  (projOrthogonal_stdThreePoints_iff k _).mp
    (projOrthogonal_stdThreePoints_dualFlipLine hr3 hstd x k)

private lemma rep_blowupLine_coord_zero {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (x : ComplexPlaneBlowup pts) (k : Fin 3) :
    (x.blowupLine ⟨k.1, by omega⟩).rep k = 0 :=
  (projOrthogonal_stdThreePoints_iff k _).mp
    (by rw [← hstd k]; exact x.projOrthogonal_pts_blowupLine ⟨k.1, by omega⟩)

private lemma projDot_projCross_dualFlipLine {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (x : ComplexPlaneBlowup pts) :
    projDot (projCross (dualFlipLine hr3 x 0).rep (dualFlipLine hr3 x 1).rep)
      (dualFlipLine hr3 x 2).rep = 0 := by
  have hrep (k : Fin 3) : ∃ c : ℂˣ, (dualFlipLine hr3 x k).rep =
      c • flipVec k (x.blowupLine ⟨k.1, by omega⟩).rep := by
    let u := (x.blowupLine ⟨k.1, by omega⟩).rep
    have hu : u ≠ 0 := Projectivization.rep_ne_zero _
    have hfl : flipVec k u ≠ 0 :=
      (map_ne_zero_iff (flipVec k).toLinearMap (flipVec k).injective).mpr hu
    have hmk : Projectivization.mk ℂ (flipVec k u) hfl = dualFlipLine hr3 x k := by
      dsimp [dualFlipLine]
      conv_rhs => rw [← (x.blowupLine ⟨k.1, by omega⟩).mk_rep, Projectivization.map_mk]
      rfl
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (flipVec k u) hfl
    exact ⟨c, hmk ▸ hc.symm⟩
  set u0 := (x.blowupLine ⟨0, by omega⟩).rep
  set u1 := (x.blowupLine ⟨1, by omega⟩).rep
  set u2 := (x.blowupLine ⟨2, by omega⟩).rep
  obtain ⟨c0, hc0⟩ := hrep 0
  obtain ⟨c1, hc1⟩ := hrep 1
  obtain ⟨c2, hc2⟩ := hrep 2
  have hz0 : u0 0 = 0 := rep_blowupLine_coord_zero hr3 hstd x 0
  have hz1 : u1 1 = 0 := rep_blowupLine_coord_zero hr3 hstd x 1
  have hz2 : u2 2 = 0 := rep_blowupLine_coord_zero hr3 hstd x 2
  set b := x.blowdown.rep
  have hd0 : projDot b u0 = 0 := x.projOrthogonal_blowdown_blowupLine ⟨0, by omega⟩
  have hd1 : projDot b u1 = 0 := x.projOrthogonal_blowdown_blowupLine ⟨1, by omega⟩
  have hd2 : projDot b u2 = 0 := x.projOrthogonal_blowdown_blowupLine ⟨2, by omega⟩
  simp only [projDot_def, hz0, hz1, hz2, mul_zero, zero_add, add_zero] at hd0 hd1 hd2
  have hcomb : u0 2 * u1 0 * u2 1 + u0 1 * u1 2 * u2 0 = 0 := by
    obtain ⟨m, hm⟩ := Function.ne_iff.mp x.blowdown.rep_ne_zero
    change b m ≠ 0 at hm
    fin_cases m
    · apply mul_left_cancel₀ hm
      change b 0 * (u0 2 * u1 0 * u2 1 + u0 1 * u1 2 * u2 0) = b 0 * 0
      linear_combination (u0 2 * u2 1) * hd1 + (u0 1 * u1 2) * hd2 - (u1 2 * u2 1) * hd0
    · apply mul_left_cancel₀ hm
      change b 1 * (u0 2 * u1 0 * u2 1 + u0 1 * u1 2 * u2 0) = b 1 * 0
      linear_combination (u0 2 * u1 0) * hd2 + (u1 2 * u2 0) * hd0 - (u0 2 * u2 0) * hd1
    · apply mul_left_cancel₀ hm
      change b 2 * (u0 2 * u1 0 * u2 1 + u0 1 * u1 2 * u2 0) = b 2 * 0
      linear_combination (u1 0 * u2 1) * hd0 + (u0 1 * u2 0) * hd1 - (u0 1 * u1 0) * hd2
  rw [hc0, hc1, hc2]
  have hval : projDot (projCross (c0 • flipVec 0 u0) (c1 • flipVec 1 u1)) (c2 • flipVec 2 u2) =
      (c0 : ℂ) * (c1 : ℂ) * (c2 : ℂ) * (u0 2 * u1 0 * u2 1 + u0 1 * u1 2 * u2 0) := by
    simp [projDot_def, projCross_def, flipVec_apply, flipPerm_apply_val, Units.smul_def,
      hz0, hz1, hz2]
    ring
  change projDot (projCross (c0 • flipVec 0 u0) (c1 • flipVec 1 u1)) (c2 • flipVec 2 u2) = 0
  rw [hval, hcomb, mul_zero]

private lemma eq_stdThreePoints_of_two_coord_zero {p : ℙ²} {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : p.rep a = 0) (hb : p.rep b = 0) :
    p = stdThreePoints c := by
  have hcp : p.rep c ≠ 0 := by
    intro hc; apply p.rep_ne_zero; funext i
    have hi : i = a ∨ i = b ∨ i = c := by fin_cases a <;> fin_cases b <;> fin_cases c <;>
      fin_cases i <;> simp_all
    rcases hi with rfl | rfl | rfl <;> assumption
  rw [← p.mk_rep, stdThreePoints_def, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p.rep c) hcp, ?_⟩
  funext i
  have hi : i = a ∨ i = b ∨ i = c := by fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases i <;> simp_all
  rcases hi with rfl | rfl | rfl
  · simp [Pi.single_eq_of_ne hac, ha]
  · simp [Pi.single_eq_of_ne hbc, hb]
  · simp

private lemma dualFlipLine_eq_iff {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (x : ComplexPlaneBlowup pts) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    dualFlipLine hr3 x a = dualFlipLine hr3 x b ↔ x.blowdown = stdThreePoints c := by
  constructor
  · intro heq
    have ha0 := rep_dualFlipLine_coord_zero hr3 hstd x a
    have hb0 : (dualFlipLine hr3 x a).rep b = 0 := by
      rw [heq]; exact rep_dualFlipLine_coord_zero hr3 hstd x b
    have hdc := eq_stdThreePoints_of_two_coord_zero hab hac hbc ha0 hb0
    have hxa : x.blowupLine ⟨a.1, by omega⟩ = stdThreePoints b := by
      have h1 : Projectivization.map (flipVec a).toLinearMap (flipVec a).injective
          (dualFlipLine hr3 x a) = Projectivization.map (flipVec a).toLinearMap
          (flipVec a).injective (stdThreePoints c) := congrArg _ hdc
      dsimp [dualFlipLine] at h1
      rw [projectivization_map_flip_flip a, flipVec_stdThreePoints,
        flipPerm_apply_third hab hac hbc] at h1
      exact h1
    have hxb : x.blowupLine ⟨b.1, by omega⟩ = stdThreePoints a := by
      have h1 : Projectivization.map (flipVec b).toLinearMap (flipVec b).injective
          (dualFlipLine hr3 x b) = Projectivization.map (flipVec b).toLinearMap
          (flipVec b).injective (stdThreePoints c) := congrArg _ (heq.symm.trans hdc)
      dsimp [dualFlipLine] at h1
      rw [projectivization_map_flip_flip b, flipVec_stdThreePoints,
        flipPerm_apply_third hab.symm hbc hac] at h1
      exact h1
    have hba0 : x.blowdown.rep b = 0 := by
      have h := x.projOrthogonal_blowdown_blowupLine ⟨a.1, by omega⟩
      rw [hxa, projOrthogonal_comm] at h
      exact (projOrthogonal_stdThreePoints_iff b _).mp h
    have hbb0 : x.blowdown.rep a = 0 := by
      have h := x.projOrthogonal_blowdown_blowupLine ⟨b.1, by omega⟩
      rw [hxb, projOrthogonal_comm] at h
      exact (projOrthogonal_stdThreePoints_iff a _).mp h
    exact eq_stdThreePoints_of_two_coord_zero hab.symm hbc hac hba0 hbb0
  · intro hbd
    have hxa : x.blowupLine ⟨a.1, by omega⟩ = stdThreePoints b := by
      refine eq_stdThreePoints_of_two_coord_zero hac hab hbc.symm
        (rep_blowupLine_coord_zero hr3 hstd x a) ?_
      have h := x.projOrthogonal_blowdown_blowupLine ⟨a.1, by omega⟩
      rw [hbd] at h
      exact (projOrthogonal_stdThreePoints_iff c _).mp h
    have hxb : x.blowupLine ⟨b.1, by omega⟩ = stdThreePoints a := by
      refine eq_stdThreePoints_of_two_coord_zero hbc hab.symm hac.symm
        (rep_blowupLine_coord_zero hr3 hstd x b) ?_
      have h := x.projOrthogonal_blowdown_blowupLine ⟨b.1, by omega⟩
      rw [hbd] at h
      exact (projOrthogonal_stdThreePoints_iff c _).mp h
    dsimp [dualFlipLine]
    rw [hxa, hxb, flipVec_stdThreePoints, flipVec_stdThreePoints,
      flipPerm_apply_third hac hab hbc.symm, flipPerm_apply_third hbc hab.symm hac.symm]

private lemma dualFlipLine_ne {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {x : ComplexPlaneBlowup pts} {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hne : x.blowdown ≠ stdThreePoints c) :
    dualFlipLine hr3 x a ≠ dualFlipLine hr3 x b :=
  fun h ↦ hne ((dualFlipLine_eq_iff hr3 hstd x hab hac hbc).mp h)

private noncomputable def stdCremonaBlowdown {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (x : ComplexPlaneBlowup pts) : ℙ² := by
  classical
  exact if h2 : x.blowdown ≠ stdThreePoints 2 then
    projJoiningLine (dualFlipLine hr3 x 0) (dualFlipLine hr3 x 1)
      (dualFlipLine_ne hr3 hstd (by decide) (by decide) (by decide) h2)
  else
    projJoiningLine (dualFlipLine hr3 x 1) (dualFlipLine hr3 x 2)
      (dualFlipLine_ne hr3 hstd (by decide) (by decide) (by decide) fun h0 ↦
        injective_stdThreePoints.ne (by decide : (2 : Fin 3) ≠ 0)
          ((not_ne_iff.mp h2).symm.trans h0))

private lemma projOrthogonal_stdCremonaBlowdown {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (x : ComplexPlaneBlowup pts) (k : Fin 3) :
    projOrthogonal (stdCremonaBlowdown hr3 hstd x) (dualFlipLine hr3 x k) := by
  classical
  dsimp [stdCremonaBlowdown]
  have hdet := projDot_projCross_dualFlipLine hr3 hstd x
  by_cases h2 : x.blowdown ≠ stdThreePoints 2
  · rw [dite_eq_left h2]
    fin_cases k <;> dsimp only
    · rw [projOrthogonal_comm]; exact projOrthogonal_left_projJoiningLine _ _ _
    · rw [projOrthogonal_comm]; exact projOrthogonal_right_projJoiningLine _ _ _
    · change projOrthogonal (projJoiningLine (dualFlipLine hr3 x 0) (dualFlipLine hr3 x 1) _)
        (dualFlipLine hr3 x 2)
      rw [projJoiningLine_def, projOrthogonal_comm, ← (dualFlipLine hr3 x 2).mk_rep,
        projOrthogonal_mk_iff, projDot_comm]
      exact hdet
  · rw [dite_eq_right h2]
    fin_cases k <;> dsimp only
    · change projOrthogonal (projJoiningLine (dualFlipLine hr3 x 1) (dualFlipLine hr3 x 2) _)
        (dualFlipLine hr3 x 0)
      rw [projJoiningLine_def, projOrthogonal_comm, ← (dualFlipLine hr3 x 0).mk_rep,
        projOrthogonal_mk_iff]
      have hperm : projDot (dualFlipLine hr3 x 0).rep
          (projCross (dualFlipLine hr3 x 1).rep (dualFlipLine hr3 x 2).rep) =
          projDot (projCross (dualFlipLine hr3 x 0).rep (dualFlipLine hr3 x 1).rep)
            (dualFlipLine hr3 x 2).rep := by
        simp only [projDot_def, projCross_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
      rw [hperm]; exact hdet
    · rw [projOrthogonal_comm]; exact projOrthogonal_left_projJoiningLine _ _ _
    · rw [projOrthogonal_comm]; exact projOrthogonal_right_projJoiningLine _ _ _

private lemma stdCremonaBlowdown_eq_projJoiningLine {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {x : ComplexPlaneBlowup pts} {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hne : x.blowdown ≠ stdThreePoints c) :
    stdCremonaBlowdown hr3 hstd x =
      projJoiningLine (dualFlipLine hr3 x a) (dualFlipLine hr3 x b)
        (dualFlipLine_ne hr3 hstd hab hac hbc hne) :=
  eq_projJoiningLine_of_projOrthogonal (dualFlipLine_ne hr3 hstd hab hac hbc hne)
    ((projOrthogonal_comm).mp (projOrthogonal_stdCremonaBlowdown hr3 hstd x a))
    ((projOrthogonal_comm).mp (projOrthogonal_stdCremonaBlowdown hr3 hstd x b))

private lemma contMDiff_stdCremonaBlowdown {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k) :
    ContMDiff 𝓘₂ 𝓘₂ ω (stdCremonaBlowdown hr3 hstd) := fun x ↦ by
  by_cases h2 : x.blowdown ≠ stdThreePoints 2
  · have hev : stdCremonaBlowdown hr3 hstd =ᶠ[𝓝 x]
        fun y ↦ projJoiningLineOn (dualFlipLine hr3 y 0) (dualFlipLine hr3 y 1) := by
      filter_upwards [(isClosed_singleton.isOpen_compl.preimage
        contMDiff_blowdown.continuous).mem_nhds h2] with y hy
      rw [stdCremonaBlowdown_eq_projJoiningLine hr3 hstd (a := 0) (b := 1) (c := 2)
        (by decide) (by decide) (by decide) hy, projJoiningLineOn_of_ne]
    exact (contMDiffAt_projJoiningLine₂ (contMDiff_dualFlipLine hr3 pts 0 x)
      (contMDiff_dualFlipLine hr3 pts 1 x)
      (dualFlipLine_ne hr3 hstd (by decide) (by decide) (by decide) h2)).congr_of_eventuallyEq hev
  · have h0 : x.blowdown ≠ stdThreePoints 0 := fun h ↦
      injective_stdThreePoints.ne (by decide : (2 : Fin 3) ≠ 0) ((not_ne_iff.mp h2).symm.trans h)
    have hev : stdCremonaBlowdown hr3 hstd =ᶠ[𝓝 x]
        fun y ↦ projJoiningLineOn (dualFlipLine hr3 y 1) (dualFlipLine hr3 y 2) := by
      filter_upwards [(isClosed_singleton.isOpen_compl.preimage
        contMDiff_blowdown.continuous).mem_nhds h0] with y hy
      rw [stdCremonaBlowdown_eq_projJoiningLine hr3 hstd (a := 1) (b := 2) (c := 0)
        (by decide) (by decide) (by decide) hy, projJoiningLineOn_of_ne]
    exact (contMDiffAt_projJoiningLine₂ (contMDiff_dualFlipLine hr3 pts 1 x)
      (contMDiff_dualFlipLine hr3 pts 2 x)
      (dualFlipLine_ne hr3 hstd (by decide) (by decide) (by decide) h0)).congr_of_eventuallyEq hev

private lemma single_one_ne_zero_fin3 (k : Fin 3) : (Pi.single k (1 : ℂ) : ℂ³) ≠ 0 :=
  fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h k)

private lemma projOrthogonal_cremonaPoint_dualFlipLine {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {x : ComplexPlaneBlowup pts} (hx : IsInCoordTorus x.blowdown) (k : Fin 3) :
    projOrthogonal (cremonaPoint x.blowdown) (dualFlipLine hr3 x k) := by
  have hne : pts ⟨k.1, by omega⟩ ≠ x.blowdown := by
    rw [hstd k]; exact fun h ↦ not_isInCoordTorus_stdThreePoints k (h ▸ hx)
  set b := x.blowdown.rep
  have hrep : Projectivization.mk ℂ b x.blowdown.rep_ne_zero = x.blowdown := x.blowdown.mk_rep
  have hbx := (isInCoordTorus_def _).mp hx
  have hw_ne : (![b 1 * b 2, b 0 * b 2, b 0 * b 1] : ℂ³) ≠ 0 := fun h ↦ by
    have h0 : b 1 * b 2 = 0 := by
      simpa only [Matrix.cons_val_zero, Pi.zero_apply] using congrFun h 0
    exact mul_ne_zero (hbx 1) (hbx 2) h0
  have hmk_eq : Projectivization.mk ℂ (Pi.single k (1 : ℂ)) (single_one_ne_zero_fin3 k) =
      pts ⟨k.1, by omega⟩ := ((hstd k).trans (stdThreePoints_def k)).symm
  have hmk_ne : Projectivization.mk ℂ (Pi.single k (1 : ℂ)) (single_one_ne_zero_fin3 k) ≠
      Projectivization.mk ℂ b x.blowdown.rep_ne_zero := by
    rwa [hmk_eq, hrep]
  have hline' : x.blowupLine ⟨k.1, by omega⟩ =
      projJoiningLine (Projectivization.mk ℂ (Pi.single k (1 : ℂ)) (single_one_ne_zero_fin3 k))
        (Projectivization.mk ℂ b x.blowdown.rep_ne_zero) hmk_ne := by
    refine eq_projJoiningLine_of_projOrthogonal hmk_ne ?_ ?_
    · rw [hmk_eq]; exact x.projOrthogonal_pts_blowupLine ⟨k.1, by omega⟩
    · rw [hrep]; exact x.projOrthogonal_blowdown_blowupLine ⟨k.1, by omega⟩
  rw [dualFlipLine, hline']
  conv_lhs => rw [← hrep]
  rw [cremonaPoint_mk_of_ne_zero x.blowdown.rep_ne_zero hw_ne,
    projJoiningLine_mk (single_one_ne_zero_fin3 k) x.blowdown.rep_ne_zero hmk_ne,
    Projectivization.map_mk, projOrthogonal_mk_iff]
  fin_cases k <;>
    simp [projCross_def, flipVec_apply, flipPerm_apply_val, projDot_def] <;> ring

private lemma stdCremonaBlowdown_eq_cremonaPoint {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {x : ComplexPlaneBlowup pts} (hx : IsInCoordTorus x.blowdown) :
    stdCremonaBlowdown hr3 hstd x = cremonaPoint x.blowdown := by
  have hne2 : x.blowdown ≠ stdThreePoints 2 :=
    fun h ↦ not_isInCoordTorus_stdThreePoints 2 (h ▸ hx)
  rw [stdCremonaBlowdown_eq_projJoiningLine hr3 hstd (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) hne2]
  exact (eq_projJoiningLine_of_projOrthogonal
    (dualFlipLine_ne hr3 hstd (by decide) (by decide) (by decide) hne2)
    (projOrthogonal_comm.mp (projOrthogonal_cremonaPoint_dualFlipLine hr3 hstd hx 0))
    (projOrthogonal_comm.mp (projOrthogonal_cremonaPoint_dualFlipLine hr3 hstd hx 1))).symm

private lemma projOrthogonal_stdThreePoints_stdThreePoints_iff (k a : Fin 3) :
    projOrthogonal (stdThreePoints k) (stdThreePoints a) ↔ k ≠ a := by
  rw [stdThreePoints_def, stdThreePoints_def, projOrthogonal_mk_iff]
  fin_cases k <;> fin_cases a <;> simp [projDot_def]

private lemma dualFlipLine_of_blowdown_coord_zero {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {x : ComplexPlaneBlowup pts} {k a b : Fin 3} (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b)
    (hzk : x.blowdown.rep k = 0) (hne : x.blowdown ≠ stdThreePoints a) :
    dualFlipLine hr3 x a = stdThreePoints b := by
  have hbd_ne : pts ⟨a.1, by omega⟩ ≠ x.blowdown := by
    rw [hstd a]; exact fun h ↦ hne h.symm
  have h1 := eq_projJoiningLine_of_projOrthogonal hbd_ne
    (x.projOrthogonal_pts_blowupLine ⟨a.1, by omega⟩)
    (x.projOrthogonal_blowdown_blowupLine ⟨a.1, by omega⟩)
  have h2 := eq_projJoiningLine_of_projOrthogonal hbd_ne
    (by rw [hstd a, projOrthogonal_comm]
        exact (projOrthogonal_stdThreePoints_stdThreePoints_iff k a).mpr hka)
    (by rw [projOrthogonal_comm]; exact (projOrthogonal_stdThreePoints_iff k _).mpr hzk)
  have hba : x.blowupLine ⟨a.1, by omega⟩ = stdThreePoints k := h1.trans h2.symm
  rw [dualFlipLine, hba, flipVec_stdThreePoints, flipPerm_apply_third hab hka.symm hkb.symm]

private lemma fin3_succAbove_ne (k : Fin 3) :
    k ≠ k.succAbove 0 ∧ k ≠ k.succAbove 1 ∧ k.succAbove 0 ≠ k.succAbove 1 :=
  ⟨(Fin.succAbove_ne k 0).symm, (Fin.succAbove_ne k 1).symm,
    fun h ↦ absurd (Fin.succAbove_right_injective h) (by decide)⟩

private lemma stdCremonaBlowdown_rep_eq_zero_of_mem_exceptional {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (k : Fin 3) {x : ComplexPlaneBlowup pts} (hx : x.blowdown = pts ⟨k.1, by omega⟩) :
    (stdCremonaBlowdown hr3 hstd x).rep k = 0 := by
  obtain ⟨hka, hkb, hab⟩ := fin3_succAbove_ne k
  have hzk : x.blowdown.rep (k.succAbove 1) = 0 := by
    have horth := (projOrthogonal_stdThreePoints_stdThreePoints_iff (k.succAbove 1) k).mpr hkb.symm
    rw [← hstd k, ← hx] at horth
    exact (projOrthogonal_stdThreePoints_iff (k.succAbove 1) _).mp horth
  have hne : x.blowdown ≠ stdThreePoints (k.succAbove 0) := by
    rw [hx, hstd k]; exact fun h ↦ hka (injective_stdThreePoints h)
  have hd := dualFlipLine_of_blowdown_coord_zero hr3 hstd hab.symm hkb.symm hka.symm hzk hne
  have horth := projOrthogonal_stdCremonaBlowdown hr3 hstd x (k.succAbove 0)
  change projOrthogonal (stdCremonaBlowdown hr3 hstd x) (dualFlipLine hr3 x (k.succAbove 0))
    at horth
  rwa [hd, projOrthogonal_comm, projOrthogonal_stdThreePoints_iff] at horth

private lemma not_isInCoordTorus_stdCremonaBlowdown {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {x : ComplexPlaneBlowup pts} (hx : ¬ IsInCoordTorus x.blowdown) :
    ¬ IsInCoordTorus (stdCremonaBlowdown hr3 hstd x) := by
  rw [isInCoordTorus_def] at hx; push Not at hx
  obtain ⟨k, hzk⟩ := hx
  obtain ⟨hka, hkb, hab⟩ := fin3_succAbove_ne k
  by_cases hxa : x.blowdown = stdThreePoints (k.succAbove 0)
  · have hxb : x.blowdown ≠ stdThreePoints (k.succAbove 1) := fun h ↦
      hab (injective_stdThreePoints (hxa.symm.trans h))
    have hd := dualFlipLine_of_blowdown_coord_zero hr3 hstd hkb hka hab.symm hzk hxb
    have horth := projOrthogonal_stdCremonaBlowdown hr3 hstd x (k.succAbove 1)
    rw [hd, projOrthogonal_comm, projOrthogonal_stdThreePoints_iff] at horth
    intro ht; exact (isInCoordTorus_def _).mp ht (k.succAbove 0) horth
  · have hd := dualFlipLine_of_blowdown_coord_zero hr3 hstd hka hkb hab hzk hxa
    have horth := projOrthogonal_stdCremonaBlowdown hr3 hstd x (k.succAbove 0)
    rw [hd, projOrthogonal_comm, projOrthogonal_stdThreePoints_iff] at horth
    intro ht; exact (isInCoordTorus_def _).mp ht (k.succAbove 1) horth

private lemma isInCoordTorus_stdCremonaBlowdown_iff {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (x : ComplexPlaneBlowup pts) :
    IsInCoordTorus (stdCremonaBlowdown hr3 hstd x) ↔ IsInCoordTorus x.blowdown := by
  refine ⟨fun h ↦ by_contra fun hn ↦ not_isInCoordTorus_stdCremonaBlowdown hr3 hstd hn h,
    fun hx ↦ ?_⟩
  rw [stdCremonaBlowdown_eq_cremonaPoint hr3 hstd hx]
  exact hx.cremonaPoint

private lemma stdCremonaBlowdown_eq_cremonaPoint_iff {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {x : ComplexPlaneBlowup pts} {p : ℙ²} (hp : IsInCoordTorus p) :
    stdCremonaBlowdown hr3 hstd x = cremonaPoint p ↔ x.blowdown = p := by
  refine ⟨fun heq ↦ ?_, fun hbd ↦ ?_⟩
  · have htor_std : IsInCoordTorus (stdCremonaBlowdown hr3 hstd x) := by
      rw [heq]; exact hp.cremonaPoint
    have htor_x : IsInCoordTorus x.blowdown :=
      (isInCoordTorus_stdCremonaBlowdown_iff hr3 hstd x).mp htor_std
    rw [stdCremonaBlowdown_eq_cremonaPoint hr3 hstd htor_x] at heq
    have hc := congrArg cremonaPoint heq
    rwa [cremonaPoint_cremonaPoint_of_isInCoordTorus htor_x,
      cremonaPoint_cremonaPoint_of_isInCoordTorus hp] at hc
  · rw [stdCremonaBlowdown_eq_cremonaPoint hr3 hstd (hbd ▸ hp), hbd]

private lemma stdCremonaBlowdown_ne_of_ne {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    {x : ComplexPlaneBlowup pts} {i : Fin r} (hi : 3 ≤ i.1) (hne : x.blowdown ≠ pts i) :
    stdCremonaBlowdown hr3 hstd x ≠ cremonaPoint (pts i) :=
  fun h ↦ hne ((stdCremonaBlowdown_eq_cremonaPoint_iff hr3 hstd (htor i hi)).mp h)

private noncomputable def torusDualLine {r : ℕ} {pts : Fin r ↪ ℙ²}
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    (x : ComplexPlaneBlowup pts) (i : Fin r) (hi : 3 ≤ i.1)
    (hx : IsInCoordTorus x.blowdown) : ℙ² :=
  let v : ℂ³ := fun k ↦ (pts i).rep k * x.blowdown.rep k * (x.blowupLine i).rep k
  have hv : v ≠ 0 := fun h ↦ by
    obtain ⟨m, hm⟩ := Function.ne_iff.mp (x.blowupLine i).rep_ne_zero
    have h0 : v m = 0 := congrFun h m
    exact mul_ne_zero (mul_ne_zero ((isInCoordTorus_def _).mp (htor i hi) m)
      ((isInCoordTorus_def _).mp hx m)) hm h0
  Projectivization.mk ℂ v hv

private lemma projOrthogonal_torusDualLine_pts {r : ℕ} {pts : Fin r ↪ ℙ²}
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    (x : ComplexPlaneBlowup pts) {i : Fin r} (hi : 3 ≤ i.1)
    (hx : IsInCoordTorus x.blowdown) :
    projOrthogonal (cremonaPoint (pts i)) (torusDualLine htor x i hi hx) := by
  let u := (pts i).rep
  have hui := (isInCoordTorus_def _).mp (htor i hi)
  have hcr_ne : (![u 1 * u 2, u 0 * u 2, u 0 * u 1] : ℂ³) ≠ 0 := fun h ↦ by
    have h0 : u 1 * u 2 = 0 := by
      simpa only [Matrix.cons_val_zero, Pi.zero_apply] using congrFun h 0
    exact mul_ne_zero (hui 1) (hui 2) h0
  conv_lhs => rw [← (pts i).mk_rep]
  rw [cremonaPoint_mk_of_ne_zero (pts i).rep_ne_zero hcr_ne, torusDualLine,
    projOrthogonal_mk_iff]
  have hd : projDot x.blowdown.rep (x.blowupLine i).rep = 0 :=
    x.projOrthogonal_blowdown_blowupLine i
  simp [projDot_def] at hd ⊢
  linear_combination (u 0 * u 1 * u 2) * hd

private lemma projOrthogonal_torusDualLine_blowdown {r : ℕ} {pts : Fin r ↪ ℙ²}
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    (x : ComplexPlaneBlowup pts) {i : Fin r} (hi : 3 ≤ i.1)
    (hx : IsInCoordTorus x.blowdown) :
    projOrthogonal (cremonaPoint x.blowdown) (torusDualLine htor x i hi hx) := by
  let b := x.blowdown.rep
  have hbx := (isInCoordTorus_def _).mp hx
  have hcr_ne : (![b 1 * b 2, b 0 * b 2, b 0 * b 1] : ℂ³) ≠ 0 := fun h ↦ by
    have h0 : b 1 * b 2 = 0 := by
      simpa only [Matrix.cons_val_zero, Pi.zero_apply] using congrFun h 0
    exact mul_ne_zero (hbx 1) (hbx 2) h0
  conv_lhs => rw [← x.blowdown.mk_rep]
  rw [cremonaPoint_mk_of_ne_zero x.blowdown.rep_ne_zero hcr_ne, torusDualLine,
    projOrthogonal_mk_iff]
  have hd : projDot (pts i).rep (x.blowupLine i).rep = 0 :=
    x.projOrthogonal_pts_blowupLine i
  simp [projDot_def] at hd ⊢
  linear_combination (b 0 * b 1 * b 2) * hd

private lemma contMDiffAt_torusDualLine {r : ℕ} {pts : Fin r ↪ ℙ²}
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    {x : ComplexPlaneBlowup pts} (hx : IsInCoordTorus x.blowdown) {i : Fin r} (hi : 3 ≤ i.1) :
    ContMDiffAt 𝓘₂ 𝓘₂ ω
      (fun y : ComplexPlaneBlowup pts ↦ by
        classical exact
          if hy : IsInCoordTorus y.blowdown then torusDualLine htor y i hi hy
          else stdThreePoints 0) x := by
  classical
  obtain ⟨m, hm⟩ := Projectivization.exists_mem_affineOpen (x.blowupLine i)
  let F_bd : ComplexPlaneBlowup pts → ℂ³ := fun y ↦
    Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (Projectivization.affineChart 0 y.blowdown)
  let F_ln : ComplexPlaneBlowup pts → ℂ³ := fun y ↦
    Fin.insertNth (α := fun _ ↦ ℂ) m 1 (Projectivization.affineChart m (y.blowupLine i))
  let F : ComplexPlaneBlowup pts → ℂ³ := fun y k ↦
    (pts i).rep k * F_bd y k * F_ln y k
  have hx_aff0 : x.blowdown ∈ Projectivization.affineOpen 0 :=
    (Projectivization.mem_affineOpen_iff 0 x.blowdown).mpr ((isInCoordTorus_def _).mp hx 0)
  have hF_bd : ContMDiffAt 𝓘₂ 𝓘(ℂ, ℂ³) ω F_bd x :=
    (((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) 0
      contDiff_id).contMDiff.contMDiffAt).comp x
      (((Projectivization.contMDiffOn_affineChart 0 ω).contMDiffAt
        ((Projectivization.isOpen_affineOpen 0).mem_nhds hx_aff0)).comp x (contMDiff_blowdown x))
  have hF_ln : ContMDiffAt 𝓘₂ 𝓘(ℂ, ℂ³) ω F_ln x :=
    (((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) m
      contDiff_id).contMDiff.contMDiffAt).comp x
      (((Projectivization.contMDiffOn_affineChart m ω).contMDiffAt
        ((Projectivization.isOpen_affineOpen m).mem_nhds hm)).comp x (contMDiff_blowupLine i x))
  have hF : ContMDiffAt 𝓘₂ 𝓘(ℂ, ℂ³) ω F x := by
    let mulBilin : ℂ³ × ℂ³ → ℂ³ := fun p k ↦ (pts i).rep k * p.1 k * p.2 k
    have hmb : ContDiff ℂ ω mulBilin := contDiff_pi.mpr fun k ↦
      ((contDiff_const.mul ((ContinuousLinearMap.proj k : ℂ³ →L[ℂ] ℂ).contDiff.comp
        contDiff_fst)).mul ((ContinuousLinearMap.proj k : ℂ³ →L[ℂ] ℂ).contDiff.comp contDiff_snd))
    exact hmb.contMDiff.contMDiffAt.comp x (hF_bd.prodMk_space hF_ln)
  have hFbd_ne : F_bd x m ≠ 0 := by
    have hmk : Projectivization.mk ℂ (F_bd x) (Fin.insertNth_one_ne_zero 0 _) = x.blowdown :=
      mk_insertNth_affineChart hx_aff0
    have hx' : IsInCoordTorus (Projectivization.mk ℂ (F_bd x) (Fin.insertNth_one_ne_zero 0 _)) :=
      hmk.symm ▸ hx
    exact (isInCoordTorus_mk_iff (F_bd x) (Fin.insertNth_one_ne_zero 0 _)).mp hx' m
  have hFx_ne : F x ≠ 0 := fun h ↦ by
    have hm0 : F x m = 0 := congrFun h m
    have hln1 : F_ln x m = 1 := by simp [F_ln]
    rw [show F x m = (pts i).rep m * F_bd x m * F_ln x m from rfl, hln1, mul_one] at hm0
    exact mul_ne_zero ((isInCoordTorus_def _).mp (htor i hi) m) hFbd_ne hm0
  refine contMDiffAt_mk_of_eventually hF hFx_ne ?_
  have htor_open : ∀ᶠ y in 𝓝 x, IsInCoordTorus y.blowdown :=
    (contMDiff_blowdown.continuous.continuousAt).preimage_mem_nhds
      (isOpen_isInCoordTorus.mem_nhds hx)
  have haff_open : ∀ᶠ y in 𝓝 x, y.blowupLine i ∈ Projectivization.affineOpen m :=
    ((contMDiff_blowupLine i).continuous.continuousAt).preimage_mem_nhds
      ((Projectivization.isOpen_affineOpen m).mem_nhds hm)
  filter_upwards [htor_open, haff_open] with y hy_tor hy_aff
  have hy_aff0 : y.blowdown ∈ Projectivization.affineOpen 0 :=
    (Projectivization.mem_affineOpen_iff 0 y.blowdown).mpr ((isInCoordTorus_def _).mp hy_tor 0)
  have hmk_bd : Projectivization.mk ℂ (F_bd y) (Fin.insertNth_one_ne_zero 0 _) = y.blowdown :=
    mk_insertNth_affineChart hy_aff0
  have hmk_ln : Projectivization.mk ℂ (F_ln y) (Fin.insertNth_one_ne_zero m _) = y.blowupLine i :=
    mk_insertNth_affineChart hy_aff
  obtain ⟨c1, hc1⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ y.blowdown.rep_ne_zero).mp
    (hmk_bd.trans y.blowdown.mk_rep.symm)
  obtain ⟨c2, hc2⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ (y.blowupLine i).rep_ne_zero).mp
    (hmk_ln.trans (y.blowupLine i).mk_rep.symm)
  have hFy_eq : F y = ((c1 * c2 : ℂˣ) : ℂ) •
      (fun k ↦ (pts i).rep k * y.blowdown.rep k * (y.blowupLine i).rep k) := by
    ext k
    have h1 := congrFun hc1 k
    have h2 := congrFun hc2 k
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [show F y k = (pts i).rep k * F_bd y k * F_ln y k from rfl, ← h1, ← h2, Units.val_mul]
    ring
  have hFy_ne : F y ≠ 0 := by
    rw [hFy_eq]; apply smul_ne_zero (c1 * c2).ne_zero
    intro h0
    obtain ⟨a, ha⟩ := Function.ne_iff.mp (y.blowupLine i).rep_ne_zero
    have ha0 : (pts i).rep a * y.blowdown.rep a * (y.blowupLine i).rep a = 0 := congrFun h0 a
    exact mul_ne_zero (mul_ne_zero ((isInCoordTorus_def _).mp (htor i hi) a)
      ((isInCoordTorus_def _).mp hy_tor a)) ha ha0
  refine ⟨hFy_ne, ?_⟩
  rw [dite_eq_left hy_tor, torusDualLine, Projectivization.mk_eq_mk_iff]
  refine ⟨(c1 * c2)⁻¹, ?_⟩
  rw [hFy_eq, Units.smul_def, Units.val_inv_eq_inv_val, smul_smul,
    inv_mul_cancel₀ (c1 * c2).ne_zero, one_smul]

private noncomputable def stdCremonaBlowupLine {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    (x : ComplexPlaneBlowup pts) (i : Fin r) : ℙ² := by
  classical
  exact if hi : i.1 < 3 then dualFlipLine hr3 x ⟨i.1, hi⟩
  else if hx : IsInCoordTorus x.blowdown then torusDualLine htor x i (not_lt.mp hi) hx
  else projJoiningLine (cremonaPoint (pts i)) (stdCremonaBlowdown hr3 hstd x)
    (stdCremonaBlowdown_ne_of_ne hr3 hstd htor (not_lt.mp hi)
      fun h ↦ hx (h.symm ▸ htor i (not_lt.mp hi))).symm

private lemma stdCremonaBlowupLine_eq_projJoiningLine_of_ne {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    {x : ComplexPlaneBlowup pts} {i : Fin r} (hi : 3 ≤ i.1) (hne : x.blowdown ≠ pts i) :
    stdCremonaBlowupLine hr3 hstd htor x i =
      projJoiningLine (cremonaPoint (pts i)) (stdCremonaBlowdown hr3 hstd x)
        (stdCremonaBlowdown_ne_of_ne hr3 hstd htor hi hne).symm := by
  classical
  dsimp [stdCremonaBlowupLine]
  rw [dite_eq_right (not_lt.mpr hi)]
  split_ifs with hx
  · refine eq_projJoiningLine_of_projOrthogonal
      (stdCremonaBlowdown_ne_of_ne hr3 hstd htor hi hne).symm
      (projOrthogonal_torusDualLine_pts htor x hi hx) ?_
    rw [stdCremonaBlowdown_eq_cremonaPoint hr3 hstd hx]
    exact projOrthogonal_torusDualLine_blowdown htor x hi hx
  · rfl

private lemma contMDiff_stdCremonaBlowupLine {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) (i : Fin r) :
    ContMDiff 𝓘₂ 𝓘₂ ω (fun x ↦ stdCremonaBlowupLine hr3 hstd htor x i) := fun x ↦ by
  classical
  by_cases hi : i.1 < 3
  · rw [show (fun y ↦ stdCremonaBlowupLine hr3 hstd htor y i) =
        fun y ↦ dualFlipLine hr3 y ⟨i.1, hi⟩ from
      funext fun y ↦ by dsimp [stdCremonaBlowupLine]; exact dite_eq_left hi]
    exact contMDiff_dualFlipLine hr3 pts ⟨i.1, hi⟩ x
  · have hge : 3 ≤ i.1 := not_lt.mp hi
    by_cases hx : IsInCoordTorus x.blowdown
    · have hev : (fun y ↦ stdCremonaBlowupLine hr3 hstd htor y i) =ᶠ[𝓝 x]
          fun y ↦ if hy : IsInCoordTorus y.blowdown then torusDualLine htor y i hge hy
            else stdThreePoints 0 := by
        filter_upwards [(contMDiff_blowdown.continuous.continuousAt).preimage_mem_nhds
          (isOpen_isInCoordTorus.mem_nhds hx)] with y hy
        have hy' : IsInCoordTorus y.blowdown := hy
        dsimp [stdCremonaBlowupLine]
        rw [dite_eq_right hi, dite_eq_left hy', dite_eq_left hy']
      exact (contMDiffAt_torusDualLine htor hx hge).congr_of_eventuallyEq hev
    · have hne : x.blowdown ≠ pts i := fun h ↦ hx (h.symm ▸ htor i hge)
      have hev : (fun y ↦ stdCremonaBlowupLine hr3 hstd htor y i) =ᶠ[𝓝 x]
          fun y ↦ projJoiningLineOn (cremonaPoint (pts i)) (stdCremonaBlowdown hr3 hstd y) := by
        filter_upwards [(contMDiff_blowdown.continuous.continuousAt).preimage_mem_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds hne)] with y hy
        rw [stdCremonaBlowupLine_eq_projJoiningLine_of_ne hr3 hstd htor hge hy,
          projJoiningLineOn_of_ne]
      exact (contMDiffAt_projJoiningLine₂ contMDiffAt_const
        (contMDiff_stdCremonaBlowdown hr3 hstd x)
        (stdCremonaBlowdown_ne_of_ne hr3 hstd htor hge hne).symm).congr_of_eventuallyEq hev

/-- Embedding of `stdCremonaPoints pts` into `ℙ²(ℂ)` when `pts 0..2 = e_0..e_2` and `pts j ∈ U_tor`
for `j ≥ 3`. -/
noncomputable def stdCremonaPtsEmb {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) : Fin r ↪ ℙ² :=
  ⟨stdCremonaPoints pts, stdCremonaPoints_injective hr3 pts.injective hstd htor⟩

@[simp, grind =] theorem stdCremonaPtsEmb_apply {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) (i : Fin r) :
    stdCremonaPtsEmb hr3 hstd htor i = stdCremonaPoints pts i := by rfl

private noncomputable def stdCremonaBlowupFun {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    (x : ComplexPlaneBlowup pts) : ComplexPlaneBlowup (stdCremonaPtsEmb hr3 hstd htor) :=
  ⟨(stdCremonaBlowdown hr3 hstd x, fun i ↦ stdCremonaBlowupLine hr3 hstd htor x i), fun i ↦ by
    classical
    dsimp only
    by_cases hi : i.1 < 3
    · have heq : stdCremonaBlowupLine hr3 hstd htor x i = dualFlipLine hr3 x ⟨i.1, hi⟩ := by
        dsimp [stdCremonaBlowupLine]; exact dite_eq_left hi
      have hpti : (stdCremonaPtsEmb hr3 hstd htor) i = stdThreePoints ⟨i.1, hi⟩ := by
        rw [stdCremonaPtsEmb_apply, stdCremonaPoints_of_lt _ hi]
        exact hstd ⟨i.1, hi⟩
      rw [hpti, heq]
      exact ⟨projOrthogonal_stdThreePoints_dualFlipLine hr3 hstd x ⟨i.1, hi⟩,
        projOrthogonal_stdCremonaBlowdown hr3 hstd x ⟨i.1, hi⟩⟩
    · have hge : 3 ≤ i.1 := not_lt.mp hi
      simp only [stdCremonaPtsEmb_apply, stdCremonaPoints_of_ge _ hge]
      by_cases hne : x.blowdown = pts i
      · have hx : IsInCoordTorus x.blowdown := hne ▸ htor i hge
        have heq : stdCremonaBlowupLine hr3 hstd htor x i = torusDualLine htor x i hge hx := by
          dsimp [stdCremonaBlowupLine]; rw [dite_eq_right hi, dite_eq_left hx]
        rw [heq]
        refine ⟨projOrthogonal_torusDualLine_pts htor x hge hx, ?_⟩
        rw [stdCremonaBlowdown_eq_cremonaPoint hr3 hstd hx]
        exact projOrthogonal_torusDualLine_blowdown htor x hge hx
      · rw [stdCremonaBlowupLine_eq_projJoiningLine_of_ne hr3 hstd htor hge hne]
        exact ⟨projOrthogonal_left_projJoiningLine _ _ _,
          projOrthogonal_right_projJoiningLine _ _ _⟩⟩

private lemma stdCremonaPtsEmb_hstd {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) :
    ∀ k : Fin 3, (stdCremonaPtsEmb hr3 hstd htor) ⟨k.1, by omega⟩ = stdThreePoints k := fun k ↦ by
  simp [stdCremonaPtsEmb_apply, hstd k]

private lemma stdCremonaPtsEmb_htor {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) :
    ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus ((stdCremonaPtsEmb hr3 hstd htor) j) := fun j hj ↦ by
  rw [stdCremonaPtsEmb_apply, stdCremonaPoints_of_ge _ hj]; exact (htor j hj).cremonaPoint

private lemma stdCremonaPtsEmb_twice {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) (i : Fin r) :
    stdCremonaPtsEmb hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
      (stdCremonaPtsEmb_htor hr3 hstd htor) i = pts i :=
  congrFun (stdCremonaPoints_stdCremonaPoints htor) i

private lemma stdCremonaBlowupFun_congr {r : ℕ} (hr3 : 3 ≤ r) {pts₁ pts₂ : Fin r ↪ ℙ²}
    (hstd₁ : ∀ k : Fin 3, pts₁ ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor₁ : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts₁ j))
    (hstd₂ : ∀ k : Fin 3, pts₂ ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor₂ : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts₂ j))
    (h : ∀ i, pts₁ i = pts₂ i) (x : ComplexPlaneBlowup pts₁) :
    stdCremonaBlowupFun hr3 hstd₂ htor₂ (complexPlaneBlowupCongr h x) =
      complexPlaneBlowupCongr (fun i ↦ by
        simp [stdCremonaPtsEmb_apply, stdCremonaPoints_def, h i])
        (stdCremonaBlowupFun hr3 hstd₁ htor₁ x) := by
  classical
  have hbd_eq : stdCremonaBlowdown hr3 hstd₂ (complexPlaneBlowupCongr h x) =
      stdCremonaBlowdown hr3 hstd₁ x := by
    dsimp [stdCremonaBlowdown, dualFlipLine]
    congr 1
  refine ComplexPlaneBlowup.ext hbd_eq fun i ↦ ?_
  change stdCremonaBlowupLine hr3 hstd₂ htor₂ (complexPlaneBlowupCongr h x) i =
    stdCremonaBlowupLine hr3 hstd₁ htor₁ x i
  by_cases hi : i.1 < 3
  · dsimp [stdCremonaBlowupLine, dualFlipLine]
    rw [dite_eq_left hi, dite_eq_left hi]
    rfl
  · have hge : 3 ≤ i.1 := not_lt.mp hi
    by_cases hne : x.blowdown = pts₁ i
    · have hx : IsInCoordTorus x.blowdown := hne ▸ htor₁ i hge
      have hx' : IsInCoordTorus (complexPlaneBlowupCongr h x).blowdown := hx
      dsimp [stdCremonaBlowupLine]
      rw [dite_eq_right hi, dite_eq_right hi, dite_eq_left hx', dite_eq_left hx]
      simp [torusDualLine, h i]
    · have hne2 : (complexPlaneBlowupCongr h x).blowdown ≠ pts₂ i := by simpa [h i] using hne
      rw [stdCremonaBlowupLine_eq_projJoiningLine_of_ne hr3 hstd₂ htor₂ hge hne2,
        stdCremonaBlowupLine_eq_projJoiningLine_of_ne hr3 hstd₁ htor₁ hge hne]
      convert rfl using 2
      · exact congrArg cremonaPoint (h i)
      · exact hbd_eq

private lemma contMDiff_stdCremonaBlowupFun {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) :
    ContMDiff 𝓘₂ 𝓘₂ ω (stdCremonaBlowupFun hr3 hstd htor) :=
  contMDiff_iff_blowdown_and_blowupLine.mpr
    ⟨contMDiff_stdCremonaBlowdown hr3 hstd, contMDiff_stdCremonaBlowupLine hr3 hstd htor⟩

private lemma stdCremonaBlowupFun_invol {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    (x : ComplexPlaneBlowup pts) :
    complexPlaneBlowupCongr (stdCremonaPtsEmb_twice hr3 hstd htor)
      (stdCremonaBlowupFun hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
        (stdCremonaPtsEmb_htor hr3 hstd htor) (stdCremonaBlowupFun hr3 hstd htor x)) = x := by
  let lhs : ComplexPlaneBlowup pts → ComplexPlaneBlowup pts := fun y ↦
    complexPlaneBlowupCongr (stdCremonaPtsEmb_twice hr3 hstd htor)
      (stdCremonaBlowupFun hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
        (stdCremonaPtsEmb_htor hr3 hstd htor) (stdCremonaBlowupFun hr3 hstd htor y))
  have hlhs_cont : Continuous lhs :=
    ((contMDiff_complexPlaneBlowupCongr (stdCremonaPtsEmb_twice hr3 hstd htor)).comp
      ((contMDiff_stdCremonaBlowupFun hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
        (stdCremonaPtsEmb_htor hr3 hstd htor)).comp
        (contMDiff_stdCremonaBlowupFun hr3 hstd htor))).continuous
  have heq_on : ∀ y ∈ liftFromComplement pts ''
      {q : blowupComplementOpens pts | IsInCoordTorus q.1}, lhs y = y := by
    rintro _ ⟨q, hq, rfl⟩
    have hq_tor : IsInCoordTorus q.1 := hq
    let y := liftFromComplement pts q
    have h1_bd : (stdCremonaBlowupFun hr3 hstd htor y).blowdown = cremonaPoint q.1 := by
      change stdCremonaBlowdown hr3 hstd y = cremonaPoint q.1
      rw [stdCremonaBlowdown_eq_cremonaPoint hr3 hstd (by simpa [y] using hq_tor)]
      simp [y]
    have h1_tor : IsInCoordTorus (stdCremonaBlowupFun hr3 hstd htor y).blowdown := by
      rw [h1_bd]; exact hq_tor.cremonaPoint
    have h2_bd : (lhs y).blowdown = q.1 := by
      change stdCremonaBlowdown hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
        (stdCremonaBlowupFun hr3 hstd htor y) = q.1
      rw [stdCremonaBlowdown_eq_cremonaPoint hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor) h1_tor,
        h1_bd, cremonaPoint_cremonaPoint_of_isInCoordTorus hq_tor]
    have hnot : (lhs y).blowdown ∉ Set.range pts := by rw [h2_bd]; exact q.2
    rw [← liftFromComplement_blowdown hnot]
    exact congrArg (liftFromComplement pts) (Subtype.ext h2_bd)
  have hsub : closure (liftFromComplement pts ''
      {q : blowupComplementOpens pts | IsInCoordTorus q.1}) ⊆
      {y : ComplexPlaneBlowup pts | lhs y = y} :=
    closure_minimal heq_on (isClosed_eq hlhs_cont continuous_id)
  rw [(dense_liftFromComplement_coordTorus pts).closure_eq] at hsub
  exact hsub (Set.mem_univ x)

/-- Standard quadratic Cremona involution lifted to a global biholomorphism
`ComplexPlaneBlowup pts ≃ₘ^ω ComplexPlaneBlowup (stdCremonaPtsEmb hr3 hstd htor)`. -/
noncomputable def stdCremonaBlowupEquiv {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) :
    ComplexPlaneBlowup pts ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ComplexPlaneBlowup (stdCremonaPtsEmb hr3 hstd htor) where
  toFun := stdCremonaBlowupFun hr3 hstd htor
  invFun y := complexPlaneBlowupCongr (stdCremonaPtsEmb_twice hr3 hstd htor)
    (stdCremonaBlowupFun hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
      (stdCremonaPtsEmb_htor hr3 hstd htor) y)
  left_inv := stdCremonaBlowupFun_invol hr3 hstd htor
  right_inv y := by
    have hinvol := stdCremonaBlowupFun_invol hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
      (stdCremonaPtsEmb_htor hr3 hstd htor) y
    have hcongr := stdCremonaBlowupFun_congr hr3
      (stdCremonaPtsEmb_hstd hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
        (stdCremonaPtsEmb_htor hr3 hstd htor))
      (stdCremonaPtsEmb_htor hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
        (stdCremonaPtsEmb_htor hr3 hstd htor))
      hstd htor (stdCremonaPtsEmb_twice hr3 hstd htor)
      (stdCremonaBlowupFun hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
        (stdCremonaPtsEmb_htor hr3 hstd htor) y)
    dsimp only
    rw [hcongr]
    refine ComplexPlaneBlowup.ext ?_ fun i ↦ ?_
    · simpa using congrArg ComplexPlaneBlowup.blowdown hinvol
    · simpa using congrArg (fun z ↦ z.blowupLine i) hinvol
  contMDiff_toFun := contMDiff_stdCremonaBlowupFun hr3 hstd htor
  contMDiff_invFun :=
    (contMDiff_complexPlaneBlowupCongr (stdCremonaPtsEmb_twice hr3 hstd htor)).comp
      (contMDiff_stdCremonaBlowupFun hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
        (stdCremonaPtsEmb_htor hr3 hstd htor))

@[simp, grind =] theorem blowdown_stdCremonaBlowupEquiv_of_isInCoordTorus {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    {x : ComplexPlaneBlowup pts} (hx : IsInCoordTorus x.blowdown) :
    (stdCremonaBlowupEquiv hr3 hstd htor x).blowdown = cremonaPoint x.blowdown :=
  stdCremonaBlowdown_eq_cremonaPoint hr3 hstd hx

@[simp, grind =] theorem blowdown_stdCremonaBlowupEquiv_symm_of_isInCoordTorus {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j))
    {y : ComplexPlaneBlowup (stdCremonaPtsEmb hr3 hstd htor)} (hy : IsInCoordTorus y.blowdown) :
    ((stdCremonaBlowupEquiv hr3 hstd htor).symm y).blowdown = cremonaPoint y.blowdown :=
  stdCremonaBlowdown_eq_cremonaPoint hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor) hy

/-- Image of `exceptionalCurve pts i` ($i \ge 3$) under `stdCremonaBlowupEquiv` equals
`exceptionalCurve (stdCremonaPtsEmb ...) i`. -/
theorem image_exceptionalCurve_stdCremonaBlowupEquiv_ge {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) {i : Fin r} (hi : 3 ≤ i.1) :
    stdCremonaBlowupEquiv hr3 hstd htor '' exceptionalCurve pts i =
      exceptionalCurve (stdCremonaPtsEmb hr3 hstd htor) i := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_exceptionalCurve_iff] at hx ⊢
    change stdCremonaBlowdown hr3 hstd x = (stdCremonaPtsEmb hr3 hstd htor) i
    rw [stdCremonaPtsEmb_apply, stdCremonaPoints_of_ge _ hi,
      stdCremonaBlowdown_eq_cremonaPoint hr3 hstd (hx ▸ htor i hi), hx]
  · refine ⟨(stdCremonaBlowupEquiv hr3 hstd htor).symm y, ?_,
      (stdCremonaBlowupEquiv hr3 hstd htor).apply_symm_apply y⟩
    rw [mem_exceptionalCurve_iff] at hy ⊢
    rw [stdCremonaPtsEmb_apply, stdCremonaPoints_of_ge _ hi] at hy
    change stdCremonaBlowdown hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor) y = pts i
    rw [stdCremonaBlowdown_eq_cremonaPoint hr3 _ (hy ▸ (htor i hi).cremonaPoint), hy,
      cremonaPoint_cremonaPoint_of_isInCoordTorus (htor i hi)]

/-- On the complement of the coordinate vertices $\{0, 1, 2\}$ and their transformed points,
`stdCremonaBlowupEquiv '' exceptionalCurve pts k` ($k < 3$) coincides with the coordinate line
$\{X_k = 0\}$. -/
theorem mem_image_exceptionalCurve_stdCremonaBlowupEquiv_of_not_mem_range {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) (k : Fin 3)
    {y : ComplexPlaneBlowup (stdCremonaPtsEmb hr3 hstd htor)}
    (hy : y.blowdown ∉ Set.range (stdCremonaPtsEmb hr3 hstd htor)) :
    y ∈ stdCremonaBlowupEquiv hr3 hstd htor '' exceptionalCurve pts ⟨k.1, by omega⟩ ↔
      y.blowdown.rep k = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_exceptionalCurve_iff] at hx
    exact stdCremonaBlowdown_rep_eq_zero_of_mem_exceptional hr3 hstd k hx
  · intro hzk
    let a : Fin 3 := k.succAbove 0
    let b : Fin 3 := k.succAbove 1
    have hka : k ≠ a := (Fin.succAbove_ne k 0).symm
    have hkb : k ≠ b := (Fin.succAbove_ne k 1).symm
    have hab : a ≠ b := fun h ↦ absurd (Fin.succAbove_right_injective h) (by decide)
    refine ⟨(stdCremonaBlowupEquiv hr3 hstd htor).symm y, ?_,
      (stdCremonaBlowupEquiv hr3 hstd htor).apply_symm_apply y⟩
    rw [mem_exceptionalCurve_iff, hstd k]
    change stdCremonaBlowdown hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor) y = stdThreePoints k
    have hnea : y.blowdown ≠ stdThreePoints a := fun h ↦ hy ⟨⟨a.1, by omega⟩, by
      simpa [stdCremonaPtsEmb_apply, hstd a] using h.symm⟩
    have hneb : y.blowdown ≠ stdThreePoints b := fun h ↦ hy ⟨⟨b.1, by omega⟩, by
      simpa [stdCremonaPtsEmb_apply, hstd b] using h.symm⟩
    have hda := dualFlipLine_of_blowdown_coord_zero hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
      hka hkb hab hzk hnea
    have hdb := dualFlipLine_of_blowdown_coord_zero hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor)
      hkb hka hab.symm hzk hneb
    have hoa := projOrthogonal_stdCremonaBlowdown hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor) y a
    have hob := projOrthogonal_stdCremonaBlowdown hr3 (stdCremonaPtsEmb_hstd hr3 hstd htor) y b
    rw [hda, projOrthogonal_comm, projOrthogonal_stdThreePoints_iff] at hoa
    rw [hdb, projOrthogonal_comm, projOrthogonal_stdThreePoints_iff] at hob
    exact eq_stdThreePoints_of_two_coord_zero hab hka.symm hkb.symm hob hoa

/-- Only finitely many points on `exceptionalCurve pts ⟨k, _⟩` ($k < 3$) map into
`blowdown ⁻¹' Set.range pts'` under `stdCremonaBlowupEquiv`. -/
theorem finite_exceptionalCurve_blowdown_mem_range_cremona {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    (htor : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (pts j)) (k : Fin 3) :
    {x : ComplexPlaneBlowup pts | x ∈ exceptionalCurve pts ⟨k.1, by omega⟩ ∧
      (stdCremonaBlowupEquiv hr3 hstd htor x).blowdown ∈
        Set.range (stdCremonaPtsEmb hr3 hstd htor)}.Finite := by
  let f : ComplexPlaneBlowup pts → ℙ² := fun x ↦ x.blowupLine ⟨k.1, by omega⟩
  have hfin : (f '' {x | x ∈ exceptionalCurve pts ⟨k.1, by omega⟩ ∧
      (stdCremonaBlowupEquiv hr3 hstd htor x).blowdown ∈
        Set.range (stdCremonaPtsEmb hr3 hstd htor)}).Finite := by
    refine (Set.finite_range fun m : Fin 3 ↦ stdThreePoints m).subset ?_
    rintro _ ⟨x, ⟨hx, ⟨j, hj⟩⟩, rfl⟩
    rw [mem_exceptionalCurve_iff] at hx
    let a : Fin 3 := k.succAbove 0
    let b : Fin 3 := k.succAbove 1
    have hka : k ≠ a := (Fin.succAbove_ne k 0).symm
    have hkb : k ≠ b := (Fin.succAbove_ne k 1).symm
    have hab : a ≠ b := fun h ↦ absurd (Fin.succAbove_right_injective h) (by decide)
    have hzk_y : (stdCremonaBlowupEquiv hr3 hstd htor x).blowdown.rep k = 0 :=
      stdCremonaBlowdown_rep_eq_zero_of_mem_exceptional hr3 hstd k hx
    have hj_lt : j.1 < 3 := by
      by_contra! hj_ge
      have hzk_j : ((stdCremonaPtsEmb hr3 hstd htor) j).rep k = 0 := hj.symm ▸ hzk_y
      exact (isInCoordTorus_def _).mp (stdCremonaPtsEmb_htor hr3 hstd htor j hj_ge) k hzk_j
    let m : Fin 3 := ⟨j.1, hj_lt⟩
    have hj_eq : (stdCremonaPtsEmb hr3 hstd htor) j = stdThreePoints m := by
      rw [stdCremonaPtsEmb_apply, stdCremonaPoints_of_lt _ hj_lt]
      exact (congrArg pts (Fin.ext rfl)).trans (hstd m)
    have hstd_y : (stdCremonaBlowupEquiv hr3 hstd htor x).blowdown = stdThreePoints m :=
      hj.symm.trans hj_eq
    have hm_ne_k : m ≠ k := fun hmk ↦ by
      subst hmk
      rw [hstd_y] at hzk_y
      have hnk : (stdThreePoints m).rep m ≠ 0 := fun h0 ↦
        (projOrthogonal_stdThreePoints_stdThreePoints_iff m m).mp
          ((projOrthogonal_stdThreePoints_iff m _).mpr h0) rfl
      exact hnk hzk_y
    let n : Fin 3 := if m = a then b else a
    have hkn : k ≠ n := by dsimp [n]; split_ifs <;> assumption
    have hmn : m ≠ n := by
      dsimp [n]; split_ifs with hma
      · exact hma ▸ hab
      · exact hma
    have hdual_eq : dualFlipLine hr3 x k = stdThreePoints n := by
      refine eq_stdThreePoints_of_two_coord_zero hm_ne_k.symm hkn hmn ?_ ?_
      · exact rep_dualFlipLine_coord_zero hr3 hstd x k
      · have horth := projOrthogonal_stdCremonaBlowdown hr3 hstd x k
        change projOrthogonal (stdCremonaBlowupEquiv hr3 hstd htor x).blowdown
          (dualFlipLine hr3 x k) at horth
        rw [hstd_y] at horth
        exact (projOrthogonal_stdThreePoints_iff m _).mp horth
    have hf_eq : f x = stdThreePoints m := by
      have h1 := congrArg (Projectivization.map (flipVec k).toLinearMap (flipVec k).injective)
        hdual_eq
      dsimp [dualFlipLine] at h1
      rw [projectivization_map_flip_flip k, flipVec_stdThreePoints,
        flipPerm_apply_third hm_ne_k.symm hkn hmn] at h1
      exact h1
    exact ⟨m, hf_eq.symm⟩
  refine hfin.of_finite_image (fun x hx y hy hxy ↦ ?_)
  exact ComplexPlaneBlowup.eq_of_blowdown_eq_of_blowupLine_eq
    (hx.1.trans hy.1.symm) hxy fun l hl hbd ↦ hl (pts.injective (hbd.trans hx.1))

@[simp, grind =] theorem blowdown_complexPlaneBlowupLinear_symm {r : ℕ} {pts : Fin r ↪ ℙ²}
    (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (y : ComplexPlaneBlowup (pts.trans ⟨Projectivization.map A.toLinearMap A.injective,
      Projectivization.map_injective A.toLinearMap A.injective⟩)) :
    ((complexPlaneBlowupLinear pts A).symm y).blowdown =
      Projectivization.map A.symm.toLinearMap A.symm.injective y.blowdown := by
  have h := congrArg (Projectivization.map A.symm.toLinearMap A.symm.injective)
    (blowdown_complexPlaneBlowupLinear pts A ((complexPlaneBlowupLinear pts A).symm y))
  rw [(complexPlaneBlowupLinear pts A).apply_symm_apply y, projectivization_map_symm A] at h
  exact h.symm

@[simp, grind =] theorem blowdown_complexPlaneBlowupPerm_symm {r : ℕ} {pts : Fin r ↪ ℙ²}
    (σ : Equiv.Perm (Fin r)) (y : ComplexPlaneBlowup (σ.symm.toEmbedding.trans pts)) :
    ((complexPlaneBlowupPerm pts σ).symm y).blowdown = y.blowdown := by
  have h := blowdown_complexPlaneBlowupPerm pts σ ((complexPlaneBlowupPerm pts σ).symm y)
  rw [(complexPlaneBlowupPerm pts σ).apply_symm_apply y] at h
  exact h.symm

end CremonaBiholomorphism

end AlgebraicGeometry
