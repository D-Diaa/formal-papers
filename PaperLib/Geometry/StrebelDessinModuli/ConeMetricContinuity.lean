module

public import PaperLib.Geometry.StrebelDessinModuli.ConeRingContinuity

import Mathlib.Topology.UniformSpace.Compact

/-!
# Forward Continuity of the Song–Cheng–Li–Xu Moduli Map

Establishes pointwise convergence of the cone spherical metric density `strebelConeMetric` along
converging sequences in `LegendreFourSimpleZeroStrebel`, and proves continuity of the induced
moduli map `strebelModuliMap : StrebelFourSimpleZeroModuli → FourThreePiModuli`.

## Main declarations

* `strebelModuliMap`: canonical moduli map `StrebelFourSimpleZeroModuli → FourThreePiModuli`
  descending from `strebelConeMetric`.
* `strebelModuliMap_mk`, `strebelModuliMap_ofQuadDiff`: `@[simp]` evaluation formulas.
* `continuous_strebelModuliMap`: continuity of `strebelModuliMap`.
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups NNReal

namespace TauCeti.RiemannSurface

open PaperLib.Geometry.StrebelDessinModuli

/-! ### 1. Accessors, Ring-Atlas Transport, and Four-Pole Symmetries -/

private def lVal (p : LegendreFourSimpleZeroStrebel) : ℂ × ℂ := p.toProd

private lemma lVal_fst_ne_zero (p : LegendreFourSimpleZeroStrebel) : (lVal p).1 ≠ 0 := p.w_ne_zero

private lemma lVal_fst_ne_one (p : LegendreFourSimpleZeroStrebel) : (lVal p).1 ≠ 1 := p.w_ne_one

private lemma lVal_isUnit (p : LegendreFourSimpleZeroStrebel) :
    IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff (lVal p).1 (lVal p).2) := p.isUnitFourSimpleZero

private lemma continuous_lVal : Continuous lVal := isInducing_toProd_legendre.continuous

private lemma tendsto_legendre_iff {f : ℕ → LegendreFourSimpleZeroStrebel}
    {x : LegendreFourSimpleZeroStrebel} :
    Tendsto f atTop (𝓝 x) ↔ Tendsto (fun n ↦ lVal (f n)) atTop (𝓝 (lVal x)) :=
  tendsto_legendreFourSimpleZeroStrebel_iff

private lemma zero_mem_fourPoleSet (w : ℂ) : ((0 : ℂ) : OnePoint ℂ) ∈ fourPoleSet w :=
  (mem_fourPoleSet w _).mpr (Or.inl rfl)

private lemma one_mem_fourPoleSet (w : ℂ) : ((1 : ℂ) : OnePoint ℂ) ∈ fourPoleSet w :=
  (mem_fourPoleSet w _).mpr (Or.inr (Or.inl rfl))

private lemma self_mem_fourPoleSet (w : ℂ) : (w : OnePoint ℂ) ∈ fourPoleSet w :=
  (mem_fourPoleSet w _).mpr (Or.inr (Or.inr (Or.inl rfl)))

private lemma infty_mem_fourPoleSet (w : ℂ) : (∞ : OnePoint ℂ) ∈ fourPoleSet w :=
  (mem_fourPoleSet w _).mpr (Or.inr (Or.inr (Or.inr rfl)))

private def ringAtlasCongr {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P₁ P₂ : Finset (OnePoint ℂ)} (hq : q₁ = q₂) (hP : P₁ = P₂) (D : RingAtlas q₁ P₁) :
    RingAtlas q₂ P₂ where
  U p := D.U ⟨p.1, hP ▸ p.2⟩
  φ p := D.φ ⟨p.1, hP ▸ p.2⟩
  ψ p := D.ψ ⟨p.1, hP ▸ p.2⟩
  isOpen_mem p := D.isOpen_mem ⟨p.1, hP ▸ p.2⟩
  pairwise_disjoint _ _ hne :=
    D.pairwise_disjoint (fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)))
  dense_iUnion := by
    have hunion : (⋃ p : P₂, D.U ⟨p.1, hP ▸ p.2⟩) = ⋃ p : P₁, D.U p := by
      subst hP; rfl
    rw [hunion]; exact D.dense_iUnion
  mapsTo_φ p := D.mapsTo_φ ⟨p.1, hP ▸ p.2⟩
  mapsTo_ψ p := D.mapsTo_ψ ⟨p.1, hP ▸ p.2⟩
  leftInvOn p := D.leftInvOn ⟨p.1, hP ▸ p.2⟩
  rightInvOn p := D.rightInvOn ⟨p.1, hP ▸ p.2⟩
  φ_zero p := D.φ_zero ⟨p.1, hP ▸ p.2⟩
  mdiff_φ p := D.mdiff_φ ⟨p.1, hP ▸ p.2⟩
  mdiff_ψ p := D.mdiff_ψ ⟨p.1, hP ▸ p.2⟩
  pullback_coeff p w hw := by
    subst hq; exact D.pullback_coeff ⟨p.1, hP ▸ p.2⟩ w hw

private lemma strebelDensityOf_ringAtlasCongr {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P₁ P₂ : Finset (OnePoint ℂ)} (hq : q₁ = q₂) (hP : P₁ = P₂) (D : RingAtlas q₁ P₁) :
    strebelDensityOf (ringAtlasCongr hq hP D) = strebelDensityOf D := by
  subst hq; subst hP; rfl

private lemma ringAtlasCongr_U {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P₁ P₂ : Finset (OnePoint ℂ)} (hq : q₁ = q₂) (hP : P₁ = P₂) (D : RingAtlas q₁ P₁)
    (p : P₂) : (ringAtlasCongr hq hP D).U p = D.U ⟨p.1, hP ▸ p.2⟩ := by
  subst hq; subst hP; rfl

private lemma ringAtlasCongr_ψ {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P₁ P₂ : Finset (OnePoint ℂ)} (hq : q₁ = q₂) (hP : P₁ = P₂) (D : RingAtlas q₁ P₁)
    (p : P₂) : (ringAtlasCongr hq hP D).ψ p = D.ψ ⟨p.1, hP ▸ p.2⟩ := by
  subst hq; subst hP; rfl

private lemma mobiusMapMem {P : Finset (OnePoint ℂ)} (A : GL (Fin 2) ℂ)
    {x : OnePoint ℂ} (hx : x ∈ P.map (mobiusDiffeomorph A).symm.toEquiv.toEmbedding) :
    mobiusDiffeomorph A x ∈ P := by
  rcases Finset.mem_map.mp hx with ⟨a, ha, hae⟩
  have hx' : (mobiusDiffeomorph A).symm a = x := hae
  rw [← hx', (mobiusDiffeomorph A).apply_symm_apply]
  exact ha

private def pullbackAtlas {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (D : RingAtlas q P) (A : GL (Fin 2) ℂ) :
    RingAtlas (q.pullback (mobiusDiffeomorph A))
      (P.map (mobiusDiffeomorph A).symm.toEquiv.toEmbedding) where
  U p' := (mobiusDiffeomorph A) ⁻¹' D.U ⟨mobiusDiffeomorph A p'.1, mobiusMapMem A p'.2⟩
  φ p' := (mobiusDiffeomorph A).symm ∘ D.φ ⟨mobiusDiffeomorph A p'.1, mobiusMapMem A p'.2⟩
  ψ p' := D.ψ ⟨mobiusDiffeomorph A p'.1, mobiusMapMem A p'.2⟩ ∘ mobiusDiffeomorph A
  isOpen_mem p' := ⟨(D.isOpen_mem _).1.preimage (mobiusDiffeomorph A).continuous,
    (D.isOpen_mem _).2⟩
  pairwise_disjoint p₁ p₂ hne :=
    (D.pairwise_disjoint (fun h ↦ hne (Subtype.ext <|
      (mobiusDiffeomorph A).injective (congrArg Subtype.val h)))).preimage _
  dense_iUnion := by
    let e := mobiusDiffeomorph A
    have hunion : (⋃ p' : P.map e.symm.toEquiv.toEmbedding,
        e ⁻¹' D.U ⟨e p'.1, mobiusMapMem A p'.2⟩) = e ⁻¹' (⋃ p : P, D.U p) := by
      ext x
      simp only [mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨p', hp'⟩; exact ⟨⟨e p'.1, mobiusMapMem A p'.2⟩, hp'⟩
      · rintro ⟨p, hp⟩
        refine ⟨⟨e.symm p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩, ?_⟩
        have hto : (⟨e (e.symm p.1), mobiusMapMem A
            (Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩)⟩ : P) = p :=
          Subtype.ext (e.apply_symm_apply p.1)
        rwa [hto]
    rw [hunion]
    exact dense_iff_inter_open.mpr fun U hUo hUne ↦ by
      obtain ⟨y, hyU, hy⟩ := D.dense_iUnion.inter_open_nonempty (e '' U)
        (e.toHomeomorph.isOpenMap U hUo) (hUne.image e)
      obtain ⟨x, hxU, rfl⟩ := hyU
      exact ⟨x, hxU, hy⟩
  mapsTo_φ p' w hw := by
    simp only [mem_preimage, Function.comp_apply, (mobiusDiffeomorph A).apply_symm_apply]
    exact D.mapsTo_φ _ hw
  mapsTo_ψ p' x hx := D.mapsTo_ψ _ hx
  leftInvOn p' w hw := by
    simp only [Function.comp_apply, (mobiusDiffeomorph A).apply_symm_apply]
    exact D.leftInvOn _ hw
  rightInvOn p' x hx := by
    simp only [Function.comp_apply, D.rightInvOn _ hx, (mobiusDiffeomorph A).symm_apply_apply]
  φ_zero p' := by
    simp only [Function.comp_apply, D.φ_zero]
    exact (mobiusDiffeomorph A).symm_apply_apply p'.1
  mdiff_φ p' := fun w hw ↦
    (((mobiusDiffeomorph A).symm.contMDiff.mdifferentiable (by simp) _).comp w
      (D.mdiffAt_φ _ hw)).mdifferentiableWithinAt
  mdiff_ψ p' := (D.mdiff_ψ _).comp
    ((mobiusDiffeomorph A).contMDiff.mdifferentiable (by simp)).mdifferentiableOn (fun _ hx ↦ hx)
  pullback_coeff p' w hw := by
    let e := mobiusDiffeomorph A
    let p : P := ⟨e p'.1, mobiusMapMem A p'.2⟩
    have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e : OnePoint ℂ → OnePoint ℂ) :=
      e.contMDiff.mdifferentiable (by simp)
    have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e.symm : OnePoint ℂ → OnePoint ℂ) :=
      e.symm.contMDiff.mdifferentiable (by simp)
    have hcomp : (q.pullback e).pullback (e.symm ∘ D.φ p) w = q.pullback (D.φ p) w := by
      have h2 := q.pullback_comp_apply
        ((hes_md (D.φ p w)).comp w (D.mdiffAt_φ p hw.1)) (he_md (e.symm (D.φ p w)))
      have heq : (e : OnePoint ℂ → OnePoint ℂ) ∘ (e.symm ∘ D.φ p) = D.φ p :=
        funext fun t ↦ e.apply_symm_apply _
      rw [← h2, heq]
    have hcoeff : ((q.pullback e).pullback (e.symm ∘ D.φ p)).coeff
        (OpenPartialHomeomorph.refl ℂ) w =
        (q.pullback (D.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) w := by
      rw [QuadraticDifferential.coeff_def, QuadraticDifferential.coeff_def]
      have h' : (q.pullback e).pullback (e.symm ∘ D.φ p)
          ((OpenPartialHomeomorph.refl ℂ).symm w) =
          q.pullback (D.φ p) ((OpenPartialHomeomorph.refl ℂ).symm w) := hcomp
      rw [h']
    rw [hcoeff, D.pullback_coeff p w hw]

private lemma pullbackAtlas_U {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (D : RingAtlas q P) (A : GL (Fin 2) ℂ)
    (p' : P.map (mobiusDiffeomorph A).symm.toEquiv.toEmbedding) :
    (pullbackAtlas D A).U p' =
      (mobiusDiffeomorph A) ⁻¹' D.U ⟨mobiusDiffeomorph A p'.1, mobiusMapMem A p'.2⟩ := rfl

private lemma pullbackAtlas_ψ {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (D : RingAtlas q P) (A : GL (Fin 2) ℂ)
    (p' : P.map (mobiusDiffeomorph A).symm.toEquiv.toEmbedding) :
    (pullbackAtlas D A).ψ p' =
      D.ψ ⟨mobiusDiffeomorph A p'.1, mobiusMapMem A p'.2⟩ ∘ mobiusDiffeomorph A := rfl

private lemma strebelDensityOf_pullbackAtlas {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} (hP : 3 ≤ P.card) (D : RingAtlas q P) (A : GL (Fin 2) ℂ) {z : ℂ}
    (hd : A 1 0 * z + A 1 1 ≠ 0) :
    strebelDensityOf (pullbackAtlas D A) z =
      strebelDensityOf D ((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)) *
        ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det / (A 1 0 * z + A 1 1) ^ 2‖ ^ 2 := by
  have hcard : 3 ≤ (P.map (mobiusDiffeomorph A).symm.toEquiv.toEmbedding).card := by
    rwa [Finset.card_map]
  rw [strebelDensityOf_eq_of_ringAtlas hcard (pullbackAtlas D A) (D.pullbackMobius A),
    strebelDensityOf_pullbackMobius D A hd]

private lemma fourPole_isStrebelOn (p : LegendreFourSimpleZeroStrebel) :
    (fourPoleQuadDiff (lVal p).1 (lVal p).2).IsStrebelOn (fourPoleSet (lVal p).1) (fun _ ↦ 1) := by
  obtain ⟨P, _, hst, _⟩ := lVal_isUnit p
  have hP_eq : P = fourPoleSet (lVal p).1 := by
    rw [← hst.poleFinset_eq]
    ext x
    rw [QuadraticDifferential.mem_poleFinset_iff hst.meromorphicAt hst.order_ne_top]
    constructor
    · intro hlt
      by_contra hnot
      exact not_lt.mpr (holomorphicAt_fourPoleQuadDiff_of_notMem (lVal p).1 (lVal p).2 hnot
        ).order_nonneg hlt
    · intro hx
      rw [(isStrebelRingPole_fourPoleQuadDiff (lVal_fst_ne_zero p) (lVal_fst_ne_one p)
        (lVal p).2 hx).2.2.1]
      decide
  rwa [hP_eq] at hst

private lemma mobOneSub_det : (-1 : ℂ) * 1 - 1 * 0 ≠ 0 := by norm_num

private def mobOneSub : GL (Fin 2) ℂ := mkGL2 (-1) 1 0 1 mobOneSub_det

private lemma mobInv_det : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num

private def mobInv : GL (Fin 2) ℂ := mkGL2 0 1 1 0 mobInv_det

private lemma kleinZeroW_det {w : ℂ} (hw1 : w ≠ 1) : (1 : ℂ) * (-1) - (-w) * 1 ≠ 0 := by
  rw [show (1 : ℂ) * (-1) - (-w) * 1 = w - 1 by ring]
  exact sub_ne_zero.mpr hw1

private def kleinZeroW (w : ℂ) (hw1 : w ≠ 1) : GL (Fin 2) ℂ :=
  mkGL2 1 (-w) 1 (-1) (kleinZeroW_det hw1)

private lemma mobOneSub_smul_coe (z : ℂ) :
    mobOneSub • (z : OnePoint ℂ) = (((1 - z : ℂ)) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp only [mobOneSub, mkGL2_val, Matrix.of_apply, zero_mul, zero_add, one_ne_zero, ↓reduceIte,
    div_one]
  congr 1; ring

private lemma mobOneSub_smul_infty : mobOneSub • (∞ : OnePoint ℂ) = ∞ := by
  rw [OnePoint.smul_infty_eq_ite]; simp [mobOneSub]

private lemma mobOneSub_inv_smul (x : OnePoint ℂ) : mobOneSub⁻¹ • x = mobOneSub • x := by
  rw [inv_smul_eq_iff]
  induction x using OnePoint.rec with
  | infty => simp [mobOneSub_smul_infty]
  | coe z => simp [mobOneSub_smul_coe]

private lemma mobInv_smul_coe (z : ℂ) :
    mobInv • (z : OnePoint ℂ) = if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; simp [mobInv]

private lemma mobInv_smul_infty : mobInv • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [mobInv]

private lemma mobInv_inv_smul (x : OnePoint ℂ) : mobInv⁻¹ • x = mobInv • x := by
  rw [inv_smul_eq_iff]
  induction x using OnePoint.rec with
  | infty => simp [mobInv_smul_infty, mobInv_smul_coe]
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp [mobInv_smul_coe, mobInv_smul_infty]
    · simp [mobInv_smul_coe, hz]

private lemma kleinZeroW_smul_coe {w : ℂ} (hw1 : w ≠ 1) (z : ℂ) :
    kleinZeroW w hw1 • (z : OnePoint ℂ) =
      if z - 1 = 0 then ∞ else (((z - w) / (z - 1) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [kleinZeroW, ← sub_eq_add_neg]

private lemma kleinZeroW_smul_infty {w : ℂ} (hw1 : w ≠ 1) :
    kleinZeroW w hw1 • (∞ : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [kleinZeroW]

private lemma kleinZeroW_inv_smul {w : ℂ} (hw1 : w ≠ 1) (x : OnePoint ℂ) :
    (kleinZeroW w hw1)⁻¹ • x = kleinZeroW w hw1 • x := by
  rw [inv_smul_eq_iff]
  induction x using OnePoint.rec with
  | infty => simp [kleinZeroW_smul_infty, kleinZeroW_smul_coe]
  | coe z =>
    by_cases hz1 : z = 1
    · subst hz1; simp [kleinZeroW_smul_coe, kleinZeroW_smul_infty]
    · have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hw1' : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
      have hden : (z - w) / (z - 1) - 1 = (1 - w) / (z - 1) := by field_simp [hz1']; ring
      have hden_ne : (z - w) / (z - 1) - 1 ≠ 0 := hden ▸ div_ne_zero hw1' hz1'
      simp only [kleinZeroW_smul_coe, hz1', ↓reduceIte, hden_ne]
      congr 1; field_simp [hz1', hw1']; ring

private lemma pullback_klein_zero_w {w : ℂ} (hw1 : w ≠ 1) (μ : ℂ) :
    (fourPoleQuadDiff w μ).pullback (mobiusDiffeomorph (kleinZeroW w hw1)) =
      fourPoleQuadDiff w μ := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hmap : ∀ q ∈ fourPoleSet w, kleinZeroW w hw1 • q ∈ fourPoleSet w := fun q hq ↦ by
    rw [mem_fourPoleSet] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp [kleinZeroW_smul_coe, kleinZeroW_smul_infty, hw1']
  refine pullback_mobiusDiffeomorph_eq_of_coeff (P₁ := fourPoleSet w) (P₂ := fourPoleSet w)
    (by simp) (by simp) (fun _ hp ↦ fourPoleQuadDiff_apply_eq_zero hp)
    (fun _ hp ↦ fourPoleQuadDiff_apply_eq_zero hp) hmap
    (fun p hp hgp ↦ hp (by
      have h1 := hmap _ hgp
      rwa [← kleinZeroW_inv_smul hw1, inv_smul_smul] at h1)) fun z hz hden ↦ ?_
  have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ zero_mem_fourPoleSet w)
  have hz1 : z ≠ 1 := fun h ↦ hz (h ▸ one_mem_fourPoleSet w)
  have hzw : z ≠ w := fun h ↦ hz (h ▸ self_mem_fourPoleSet w)
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hdet : ((kleinZeroW w hw1 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = w - 1 := by
    rw [Matrix.det_fin_two]; change (1 : ℂ) * (-1) - (-w) * 1 = w - 1; ring
  have hnum : kleinZeroW w hw1 0 0 * z + kleinZeroW w hw1 0 1 = z - w := by
    change (1 : ℂ) * z + (-w) = z - w; ring
  have hden_eq : kleinZeroW w hw1 1 0 * z + kleinZeroW w hw1 1 1 = z - 1 := by
    change (1 : ℂ) * z + (-1) = z - 1; ring
  rw [hdet, hnum, hden_eq, coeff_fourPoleQuadDiff_affineChart, coeff_fourPoleQuadDiff_affineChart]
  set u : ℂ := (z - w) / (z - 1)
  have hu0 : u * (z - 1) = z - w := div_mul_cancel₀ (z - w) hz1'
  have hu1 : (u - 1) * (z - 1) = 1 - w := by linear_combination hu0
  have huw : (u - w) * (z - 1) = z * (1 - w) := by linear_combination hu0
  have hum : (μ - 2 * u) * (z - 1) = μ * (z - 1) - 2 * (z - w) := by linear_combination -2 * hu0
  have hev_u : (fourPoleNumerator w μ).eval u =
      (1 - w) ^ 2 * (fourPoleNumerator w μ).eval z / (z - 1) ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hz1')]
    simp only [fourPoleNumerator_def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_ofNat]
    calc ((u - 1) ^ 2 * (u - w) ^ 2 + u ^ 2 * (u - w) ^ 2 + u ^ 2 * (u - 1) ^ 2 +
            (μ - 2 * u) * u * (u - 1) * (u - w)) * (z - 1) ^ 4
        = ((u - 1) * (z - 1)) ^ 2 * ((u - w) * (z - 1)) ^ 2 +
            (u * (z - 1)) ^ 2 * ((u - w) * (z - 1)) ^ 2 +
            (u * (z - 1)) ^ 2 * ((u - 1) * (z - 1)) ^ 2 +
            ((μ - 2 * u) * (z - 1)) * (u * (z - 1)) *
              ((u - 1) * (z - 1)) * ((u - w) * (z - 1)) := by ring
      _ = (1 - w) ^ 2 * ((z - 1) ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - w) ^ 2 +
            z ^ 2 * (z - 1) ^ 2 + (μ - 2 * z) * z * (z - 1) * (z - w)) := by
          rw [hu0, hu1, huw, hum]; ring
  have hden_u : u ^ 2 * (u - 1) ^ 2 * (u - w) ^ 2 =
      z ^ 2 * (z - w) ^ 2 * (1 - w) ^ 4 / (z - 1) ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 hz1')]
    calc u ^ 2 * (u - 1) ^ 2 * (u - w) ^ 2 * (z - 1) ^ 6
        = (u * (z - 1)) ^ 2 * ((u - 1) * (z - 1)) ^ 2 * ((u - w) * (z - 1)) ^ 2 := by ring
      _ = z ^ 2 * (z - w) ^ 2 * (1 - w) ^ 4 := by rw [hu0, hu1, huw]; ring
  rw [hev_u, hden_u]
  set c : ℂ := -(1 / (4 * (Real.pi : ℂ) ^ 2))
  set Pz : ℂ := (fourPoleNumerator w μ).eval z
  field_simp [hz0, hz1', hzw', h1w]; ring

private lemma paramOneSub_mem (p : LegendreFourSimpleZeroStrebel) :
    (1 - (lVal p).1, 2 - (lVal p).2).1 ≠ 0 ∧ (1 - (lVal p).1, 2 - (lVal p).2).1 ≠ 1 ∧
      IsUnitFourSimpleZeroStrebel
        (fourPoleQuadDiff (1 - (lVal p).1, 2 - (lVal p).2).1
          (1 - (lVal p).1, 2 - (lVal p).2).2) :=
  ⟨sub_ne_zero.mpr (lVal_fst_ne_one p).symm,
    fun h ↦ lVal_fst_ne_zero p (by linear_combination -h), by
      dsimp only
      rw [← pullback_one_sub_fourPoleQuadDiff]
      exact (lVal_isUnit p).pullback_mobiusDiffeomorph mobOneSub⟩

private def paramOneSub (p : LegendreFourSimpleZeroStrebel) : LegendreFourSimpleZeroStrebel :=
  ⟨1 - (lVal p).1, 2 - (lVal p).2,
    (paramOneSub_mem p).1, (paramOneSub_mem p).2.1, (paramOneSub_mem p).2.2⟩

private lemma paramInv_mem (p : LegendreFourSimpleZeroStrebel) :
    ((lVal p).1⁻¹, (lVal p).2 / (lVal p).1).1 ≠ 0 ∧
      ((lVal p).1⁻¹, (lVal p).2 / (lVal p).1).1 ≠ 1 ∧
      IsUnitFourSimpleZeroStrebel
        (fourPoleQuadDiff ((lVal p).1⁻¹, (lVal p).2 / (lVal p).1).1
          ((lVal p).1⁻¹, (lVal p).2 / (lVal p).1).2) :=
  ⟨inv_ne_zero (lVal_fst_ne_zero p), inv_ne_one.mpr (lVal_fst_ne_one p), by
    dsimp only
    rw [← pullback_inv_fourPoleQuadDiff (lVal_fst_ne_zero p)]
    exact (lVal_isUnit p).pullback_mobiusDiffeomorph mobInv⟩

private def paramInv (p : LegendreFourSimpleZeroStrebel) : LegendreFourSimpleZeroStrebel :=
  ⟨(lVal p).1⁻¹, (lVal p).2 / (lVal p).1,
    (paramInv_mem p).1, (paramInv_mem p).2.1, (paramInv_mem p).2.2⟩

private lemma map_fourPoleSet_mobOneSub (w : ℂ) :
    (fourPoleSet w).map (mobiusDiffeomorph mobOneSub).symm.toEquiv.toEmbedding =
      fourPoleSet (1 - w) := by
  ext x
  simp only [Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk,
    mobiusDiffeomorph_symm, mobiusDiffeomorph_apply, mobOneSub_inv_smul, mem_fourPoleSet]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;>
      simp [mobOneSub_smul_coe, mobOneSub_smul_infty]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨((1 : ℂ) : OnePoint ℂ), Or.inr (Or.inl rfl), by simp [mobOneSub_smul_coe]⟩
    · exact ⟨((0 : ℂ) : OnePoint ℂ), Or.inl rfl, by simp [mobOneSub_smul_coe]⟩
    · exact ⟨(w : OnePoint ℂ), Or.inr (Or.inr (Or.inl rfl)), by simp [mobOneSub_smul_coe]⟩
    · exact ⟨∞, Or.inr (Or.inr (Or.inr rfl)), mobOneSub_smul_infty⟩

private lemma map_fourPoleSet_mobInv {w : ℂ} (hw0 : w ≠ 0) :
    (fourPoleSet w).map (mobiusDiffeomorph mobInv).symm.toEquiv.toEmbedding =
      fourPoleSet w⁻¹ := by
  ext x
  simp only [Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk,
    mobiusDiffeomorph_symm, mobiusDiffeomorph_apply, mobInv_inv_smul, mem_fourPoleSet]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;>
      simp [mobInv_smul_coe, mobInv_smul_infty, hw0]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨∞, Or.inr (Or.inr (Or.inr rfl)), mobInv_smul_infty⟩
    · exact ⟨((1 : ℂ) : OnePoint ℂ), Or.inr (Or.inl rfl), by simp [mobInv_smul_coe]⟩
    · exact ⟨(w : OnePoint ℂ), Or.inr (Or.inr (Or.inl rfl)), by simp [mobInv_smul_coe, hw0]⟩
    · exact ⟨((0 : ℂ) : OnePoint ℂ), Or.inl rfl, by simp [mobInv_smul_coe]⟩

private lemma map_fourPoleSet_kleinZeroW {w : ℂ} (hw1 : w ≠ 1) :
    (fourPoleSet w).map (mobiusDiffeomorph (kleinZeroW w hw1)).symm.toEquiv.toEmbedding =
      fourPoleSet w := by
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  ext x
  simp only [Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk,
    mobiusDiffeomorph_symm, mobiusDiffeomorph_apply, kleinZeroW_inv_smul, mem_fourPoleSet]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;>
      simp [kleinZeroW_smul_coe, kleinZeroW_smul_infty, hw1']
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(w : OnePoint ℂ), Or.inr (Or.inr (Or.inl rfl)), by
        simp [kleinZeroW_smul_coe, hw1']⟩
    · exact ⟨∞, Or.inr (Or.inr (Or.inr rfl)), kleinZeroW_smul_infty hw1⟩
    · exact ⟨((0 : ℂ) : OnePoint ℂ), Or.inl rfl, by simp [kleinZeroW_smul_coe]⟩
    · exact ⟨((1 : ℂ) : OnePoint ℂ), Or.inr (Or.inl rfl), by simp [kleinZeroW_smul_coe]⟩

/-! ### 2. `PoleConvergence` at `0` for Converging Legendre Sequences -/

private def fourPoleFactor (w μ z : ℂ) : ℂ :=
  -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (fourPoleNumerator w μ).eval z /
    ((z - 1) ^ 2 * (z - w) ^ 2)

private lemma fourPoleFactor_zero {w : ℂ} (hw0 : w ≠ 0) (μ : ℂ) :
    fourPoleFactor w μ 0 = -(1 / (4 * (Real.pi : ℂ) ^ 2)) := by
  unfold fourPoleFactor
  have hev : (fourPoleNumerator w μ).eval 0 = w ^ 2 := by
    simp [fourPoleNumerator_def]
  rw [hev]
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  field_simp [hw2]; ring

private lemma fourPoleFactor_eq (w μ z : ℂ) (hz : (z : OnePoint ℂ) ∉ fourPoleSet w) :
    z ^ 2 * (fourPoleQuadDiff w μ).coeff affineChart z = fourPoleFactor w μ z := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (by simp [h])
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (by simp [h])
  rw [coeff_fourPoleQuadDiff_affineChart, fourPoleFactor]
  field_simp [hz0, hz1, hzw]

private lemma fourPole_card (p : LegendreFourSimpleZeroStrebel) :
    3 ≤ (fourPoleSet (lVal p).1).card := by
  rw [card_fourPoleSet (lVal_fst_ne_zero p) (lVal_fst_ne_one p)]; decide

private lemma fourPole_dom_isOpen (pStar : LegendreFourSimpleZeroStrebel) :
    IsOpen (({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ) :=
  (Set.toFinite ({(1 : ℂ), (lVal pStar).1} : Set ℂ)).isClosed.isOpen_compl

private lemma fourPole_zeroMemDom (pStar : LegendreFourSimpleZeroStrebel) :
    (0 : ℂ) ∈ ({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨zero_ne_one, (lVal_fst_ne_zero pStar).symm⟩

private lemma fourPole_memDom (pStar : LegendreFourSimpleZeroStrebel) (z : ℂ)
    (hz : (z : OnePoint ℂ) ∉ fourPoleSet (lVal pStar).1) :
    z ∈ ({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨fun h ↦ hz (by simp [h]), fun h ↦ hz (by simp [h])⟩

private lemma fourPole_domAvoid (pStar : LegendreFourSimpleZeroStrebel) (z : ℂ)
    (hz : z ∈ ({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ) (hz0 : z ≠ 0) :
    (z : OnePoint ℂ) ∉ fourPoleSet (lVal pStar).1 := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  rw [mem_fourPoleSet]; push Not
  exact ⟨fun h ↦ hz0 (OnePoint.coe_injective h), fun h ↦ hz.1 (OnePoint.coe_injective h),
    fun h ↦ hz.2 (OnePoint.coe_injective h), OnePoint.coe_ne_infty z⟩

private lemma fourPole_diffFactorStar (pStar : LegendreFourSimpleZeroStrebel) :
    DifferentiableOn ℂ (fourPoleFactor (lVal pStar).1 (lVal pStar).2)
      (({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ) := fun z hz ↦ by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  have hden : (z - 1) ^ 2 * (z - (lVal pStar).1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hz.1)) (pow_ne_zero 2 (sub_ne_zero.mpr hz.2))
  have hpoly : DifferentiableAt ℂ
      (fun u ↦ (fourPoleNumerator (lVal pStar).1 (lVal pStar).2).eval u) z :=
    (Polynomial.differentiable _).differentiableAt
  exact (((differentiableAt_const _).mul hpoly).div
    (((differentiableAt_id.sub_const 1).pow 2).mul
      ((differentiableAt_id.sub_const (lVal pStar).1).pow 2)) hden).differentiableWithinAt

private lemma fourPole_diffFactor
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar)) (K : Set ℂ) (hK : IsCompact K)
    (hK_sub : K ⊆ ({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fourPoleFactor (lVal (pSeq n)).1 (lVal (pSeq n)).2) V ∧
      (∀ z ∈ V, z ≠ 0 → (z : OnePoint ℂ) ∉ fourPoleSet (lVal (pSeq n)).1) := by
  have hw_notK : (lVal pStar).1 ∉ K := fun hm ↦ by
    have := hK_sub hm; simp at this
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hw_notK)
  let V : Set ℂ := ({(1 : ℂ)} ∪ closedBall (lVal pStar).1 (r / 2))ᶜ
  have hV_open : IsOpen V := (isClosed_singleton.union isClosed_closedBall).isOpen_compl
  have hK_V : K ⊆ V := fun z hz ↦ by
    simp only [V, mem_compl_iff, mem_union, mem_singleton_iff, not_or]
    refine ⟨fun h1 ↦ ?_, fun hcb ↦ hr_sub (closedBall_subset_ball (by linarith) hcb) hz⟩
    have := hK_sub hz; simp [h1] at this
  have hw_lim : Tendsto (fun n ↦ (lVal (pSeq n)).1) atTop (𝓝 (lVal pStar).1) :=
    (continuous_fst.comp continuous_lVal).tendsto pStar |>.comp hpLim
  refine ⟨V, hV_open, hK_V, ?_⟩
  filter_upwards [hw_lim.eventually (ball_mem_nhds (lVal pStar).1 (by positivity : 0 < r / 2))]
    with n hn
  have hwn_cb : (lVal (pSeq n)).1 ∈ closedBall (lVal pStar).1 (r / 2) := ball_subset_closedBall hn
  refine ⟨fun z hz ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · simp only [V, mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hz
    have hzw : z ≠ (lVal (pSeq n)).1 := fun h ↦ hz.2 (h ▸ hwn_cb)
    have hden : (z - 1) ^ 2 * (z - (lVal (pSeq n)).1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hz.1)) (pow_ne_zero 2 (sub_ne_zero.mpr hzw))
    have hpoly : DifferentiableAt ℂ
        (fun u ↦ (fourPoleNumerator (lVal (pSeq n)).1 (lVal (pSeq n)).2).eval u) z :=
      (Polynomial.differentiable _).differentiableAt
    exact (((differentiableAt_const _).mul hpoly).div
      (((differentiableAt_id.sub_const 1).pow 2).mul
        ((differentiableAt_id.sub_const (lVal (pSeq n)).1).pow 2)) hden).differentiableWithinAt
  · simp only [V, mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hz
    have hzw : z ≠ (lVal (pSeq n)).1 := fun h ↦ hz.2 (h ▸ hwn_cb)
    rw [mem_fourPoleSet]; push Not
    exact ⟨fun h ↦ hz0 (OnePoint.coe_injective h), fun h ↦ hz.1 (OnePoint.coe_injective h),
      fun h ↦ hzw (OnePoint.coe_injective h), OnePoint.coe_ne_infty z⟩

private lemma fourPole_unifFactor
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar)) (K : Set ℂ) (hK : IsCompact K)
    (hK_sub : K ⊆ ({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ) :
    TendstoUniformlyOn (fun n ↦ fourPoleFactor (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleFactor (lVal pStar).1 (lVal pStar).2) atTop K := by
  have hw_notK : (lVal pStar).1 ∉ K := fun hm ↦ by
    have := hK_sub hm; simp at this
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hw_notK)
  let F : ℂ × (ℂ × ℂ) → ℂ := fun x ↦
    -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      ((x.1 - 1) ^ 2 * (x.1 - x.2.1) ^ 2 + x.1 ^ 2 * (x.1 - x.2.1) ^ 2 +
        x.1 ^ 2 * (x.1 - 1) ^ 2 +
        (x.2.2 - 2 * x.1) * x.1 * (x.1 - 1) * (x.1 - x.2.1)) /
      ((x.1 - 1) ^ 2 * (x.1 - x.2.1) ^ 2)
  have hF_eq : ∀ w μ z : ℂ, F (z, (w, μ)) = fourPoleFactor w μ z := fun w μ z ↦ by
    simp [F, fourPoleFactor, fourPoleNumerator_def]
  let S : Set (ℂ × (ℂ × ℂ)) := K ×ˢ closedBall (lVal pStar) (r / 2)
  have hS_comp : IsCompact S := hK.prod (isCompact_closedBall _ _)
  have hnum_cont : Continuous (fun y : ℂ × (ℂ × ℂ) ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      ((y.1 - 1) ^ 2 * (y.1 - y.2.1) ^ 2 + y.1 ^ 2 * (y.1 - y.2.1) ^ 2 +
        y.1 ^ 2 * (y.1 - 1) ^ 2 +
        (y.2.2 - 2 * y.1) * y.1 * (y.1 - 1) * (y.1 - y.2.1))) := by fun_prop
  have hden_cont : Continuous (fun y : ℂ × (ℂ × ℂ) ↦
      (y.1 - 1) ^ 2 * (y.1 - y.2.1) ^ 2) := by fun_prop
  have hF_cont : ContinuousOn F S := fun x hx ↦ by
    have hzK : x.1 ∈ K := hx.1
    have hz1 : x.1 ≠ 1 := fun h1 ↦ by have := hK_sub hzK; simp [h1] at this
    have hzw : x.1 ≠ x.2.1 := by
      intro h
      have hdist : dist x.2.1 (lVal pStar).1 ≤ r / 2 :=
        (max_le_iff.mp (by simpa only [Metric.mem_closedBall, Prod.dist_eq] using hx.2)).1
      have hball : x.1 ∈ ball (lVal pStar).1 r := by
        rw [Metric.mem_ball, h]; linarith
      exact hr_sub hball hzK
    have hden : (x.1 - 1) ^ 2 * (x.1 - x.2.1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hz1)) (pow_ne_zero 2 (sub_ne_zero.mpr hzw))
    exact (hnum_cont.continuousAt.div hden_cont.continuousAt hden).continuousWithinAt
  have hF_unif := hS_comp.uniformContinuousOn_of_continuous hF_cont
  have hp_val : Tendsto (fun n ↦ lVal (pSeq n)) atTop (𝓝 (lVal pStar)) :=
    continuous_lVal.tendsto pStar |>.comp hpLim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hF_unif ε hε
  have hev : ∀ᶠ n in atTop, dist (lVal (pSeq n)) (lVal pStar) < min δ (r / 2) :=
    Metric.tendsto_atTop.mp hp_val (min δ (r / 2)) (lt_min hδ_pos (by positivity))
      |> Filter.eventually_atTop.mpr
  filter_upwards [hev] with n hn z hzK
  have hpn_cb : lVal (pSeq n) ∈ closedBall (lVal pStar) (r / 2) :=
    (lt_of_lt_of_le hn (min_le_right _ _)).le
  have hdist_prod : dist (z, lVal pStar) (z, lVal (pSeq n)) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
    exact lt_of_lt_of_le hn (min_le_left _ _)
  have hres := hδ (z, lVal pStar) ⟨hzK, mem_closedBall_self (by positivity)⟩
    (z, lVal (pSeq n)) ⟨hzK, hpn_cb⟩ hdist_prod
  simpa [hF_eq] using hres

private def fourPoleConvergence
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1)) : PoleConvergence where
  q n := fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2
  qStar := fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2
  poles n := fourPoleSet (lVal (pSeq n)).1
  polesStar := fourPoleSet (lVal pStar).1
  cardPoles n := fourPole_card (pSeq n)
  cardPolesStar := fourPole_card pStar
  isStrebel n := fourPole_isStrebelOn (pSeq n)
  isStrebelStar := fourPole_isStrebelOn pStar
  atlas := D
  atlasStar := DStar
  zeroMem n := zero_mem_fourPoleSet (lVal (pSeq n)).1
  zeroMemStar := zero_mem_fourPoleSet (lVal pStar).1
  inftyMem n := infty_mem_fourPoleSet (lVal (pSeq n)).1
  inftyMemStar := infty_mem_fourPoleSet (lVal pStar).1
  dom := ({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ
  isOpenDom := fourPole_dom_isOpen pStar
  zeroMemDom := fourPole_zeroMemDom pStar
  memDomOfNotMemPolesStar := fourPole_memDom pStar
  domAvoid := fourPole_domAvoid pStar
  factor n := fourPoleFactor (lVal (pSeq n)).1 (lVal (pSeq n)).2
  factorStar := fourPoleFactor (lVal pStar).1 (lVal pStar).2
  factorZero n := fourPoleFactor_zero (lVal_fst_ne_zero (pSeq n)) (lVal (pSeq n)).2
  factorStarZero := fourPoleFactor_zero (lVal_fst_ne_zero pStar) (lVal pStar).2
  factorEq n z hz := fourPoleFactor_eq (lVal (pSeq n)).1 (lVal (pSeq n)).2 z hz
  factorStarEq z hz := fourPoleFactor_eq (lVal pStar).1 (lVal pStar).2 z hz
  diffFactorStar := fourPole_diffFactorStar pStar
  diffFactor := fourPole_diffFactor pSeq pStar hpLim
  unifFactor := fourPole_unifFactor pSeq pStar hpLim

private lemma fourPoleConvergence_atlas
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1)) (n : ℕ) :
    (fourPoleConvergence pSeq pStar hpLim D DStar).atlas n = D n := rfl

private lemma fourPoleConvergence_atlasStar
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1)) :
    (fourPoleConvergence pSeq pStar hpLim D DStar).atlasStar = DStar := rfl

/-! ### 3. Uniform Pole Neighborhoods, Scale Convergence, and Pointwise Density Limit -/

private lemma fourPole_eventually_nbhd_zero
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) δ,
      (z : OnePoint ℂ) ∈ (D n).U ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ := by
  let C := fourPoleConvergence pSeq pStar hpLim D DStar
  have hev := C.eventually_closedBall_subset_U (R₁ := 1 / 2) (by norm_num) (by norm_num)
  let W₀ : Set ℂ := {z : ℂ | (z : OnePoint ℂ) ∈ DStar.U C.zeroPoleStar ∧
    DStar.ψ C.zeroPoleStar (z : OnePoint ℂ) ∈ ball (0 : ℂ) (1 / 2)}
  have hW₀_open : IsOpen W₀ := by
    have hU_open : IsOpen {z : ℂ | (z : OnePoint ℂ) ∈ DStar.U C.zeroPoleStar} :=
      (DStar.isOpen_mem C.zeroPoleStar).1.preimage OnePoint.continuous_coe
    have hcont : ContinuousOn (fun z : ℂ ↦ DStar.ψ C.zeroPoleStar (z : OnePoint ℂ))
        {z : ℂ | (z : OnePoint ℂ) ∈ DStar.U C.zeroPoleStar} := fun z hz ↦
      (DStar.differentiableAt_ψ_coe C.zeroPoleStar hz).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage hU_open isOpen_ball
  have h0_W₀ : (0 : ℂ) ∈ W₀ := by
    refine ⟨(DStar.isOpen_mem C.zeroPoleStar).2, ?_⟩
    have hψ0 : DStar.ψ C.zeroPoleStar ((0 : ℂ) : OnePoint ℂ) = 0 := DStar.ψ_pole C.zeroPoleStar
    rw [hψ0]; exact mem_ball_self (by norm_num)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW₀_open 0 h0_W₀
  refine ⟨δ, hδ_pos, ?_⟩
  filter_upwards [hev] with n hn z hz
  have hzW := hδ_sub hz
  have h1 : DStar.φ C.zeroPoleStar (DStar.ψ C.zeroPoleStar (z : OnePoint ℂ)) ∈
      (D n).U (C.zeroPole n) := hn _ (ball_subset_closedBall hzW.2)
  rwa [DStar.rightInvOn C.zeroPoleStar hzW.1] at h1

private lemma tendsto_paramOneSub {pSeq : ℕ → LegendreFourSimpleZeroStrebel}
    {pStar : LegendreFourSimpleZeroStrebel} (hpLim : Tendsto pSeq atTop (𝓝 pStar)) :
    Tendsto (fun n ↦ paramOneSub (pSeq n)) atTop (𝓝 (paramOneSub pStar)) := by
  rw [tendsto_legendre_iff]
  have hp_val : Tendsto (fun n ↦ lVal (pSeq n)) atTop (𝓝 (lVal pStar)) :=
    continuous_lVal.tendsto pStar |>.comp hpLim
  have hf : Continuous (fun x : ℂ × ℂ ↦ (1 - x.1, 2 - x.2)) := by fun_prop
  exact hf.continuousAt.tendsto.comp hp_val

private lemma tendsto_paramInv {pSeq : ℕ → LegendreFourSimpleZeroStrebel}
    {pStar : LegendreFourSimpleZeroStrebel} (hpLim : Tendsto pSeq atTop (𝓝 pStar)) :
    Tendsto (fun n ↦ paramInv (pSeq n)) atTop (𝓝 (paramInv pStar)) := by
  rw [tendsto_legendre_iff]
  have hp_val : Tendsto (fun n ↦ lVal (pSeq n)) atTop (𝓝 (lVal pStar)) :=
    continuous_lVal.tendsto pStar |>.comp hpLim
  have hf : ContinuousAt (fun x : ℂ × ℂ ↦ (x.1⁻¹, x.2 / x.1)) (lVal pStar) :=
    (continuousAt_fst.inv₀ (lVal_fst_ne_zero pStar)).prodMk
      (continuousAt_snd.div continuousAt_fst (lVal_fst_ne_zero pStar))
  exact hf.tendsto.comp hp_val

private lemma pullback_paramOneSub_eq (p : LegendreFourSimpleZeroStrebel) :
    (fourPoleQuadDiff (lVal p).1 (lVal p).2).pullback (mobiusDiffeomorph mobOneSub) =
      fourPoleQuadDiff (lVal (paramOneSub p)).1 (lVal (paramOneSub p)).2 :=
  pullback_one_sub_fourPoleQuadDiff (lVal p).1 (lVal p).2

private lemma map_fourPoleSet_paramOneSub (p : LegendreFourSimpleZeroStrebel) :
    (fourPoleSet (lVal p).1).map (mobiusDiffeomorph mobOneSub).symm.toEquiv.toEmbedding =
      fourPoleSet (lVal (paramOneSub p)).1 :=
  map_fourPoleSet_mobOneSub (lVal p).1

private lemma pullback_paramInv_eq (p : LegendreFourSimpleZeroStrebel) :
    (fourPoleQuadDiff (lVal p).1 (lVal p).2).pullback (mobiusDiffeomorph mobInv) =
      fourPoleQuadDiff (lVal (paramInv p)).1 (lVal (paramInv p)).2 :=
  pullback_inv_fourPoleQuadDiff (lVal_fst_ne_zero p) (lVal p).2

private lemma map_fourPoleSet_paramInv (p : LegendreFourSimpleZeroStrebel) :
    (fourPoleSet (lVal p).1).map (mobiusDiffeomorph mobInv).symm.toEquiv.toEmbedding =
      fourPoleSet (lVal (paramInv p)).1 :=
  map_fourPoleSet_mobInv (lVal_fst_ne_zero p)

private def atlasOneSub (p : LegendreFourSimpleZeroStrebel)
    (D : RingAtlas (fourPoleQuadDiff (lVal p).1 (lVal p).2) (fourPoleSet (lVal p).1)) :
    RingAtlas (fourPoleQuadDiff (lVal (paramOneSub p)).1 (lVal (paramOneSub p)).2)
      (fourPoleSet (lVal (paramOneSub p)).1) :=
  ringAtlasCongr (pullback_paramOneSub_eq p)
    (map_fourPoleSet_paramOneSub p) (pullbackAtlas D mobOneSub)

private def atlasInv (p : LegendreFourSimpleZeroStrebel)
    (D : RingAtlas (fourPoleQuadDiff (lVal p).1 (lVal p).2) (fourPoleSet (lVal p).1)) :
    RingAtlas (fourPoleQuadDiff (lVal (paramInv p)).1 (lVal (paramInv p)).2)
      (fourPoleSet (lVal (paramInv p)).1) :=
  ringAtlasCongr (pullback_paramInv_eq p)
    (map_fourPoleSet_paramInv p) (pullbackAtlas D mobInv)

private def atlasKlein (p : LegendreFourSimpleZeroStrebel)
    (D : RingAtlas (fourPoleQuadDiff (lVal p).1 (lVal p).2) (fourPoleSet (lVal p).1)) :
    RingAtlas (fourPoleQuadDiff (lVal p).1 (lVal p).2) (fourPoleSet (lVal p).1) :=
  ringAtlasCongr (pullback_klein_zero_w (lVal_fst_ne_one p) (lVal p).2)
    (map_fourPoleSet_kleinZeroW (lVal_fst_ne_one p))
    (pullbackAtlas D (kleinZeroW (lVal p).1 (lVal_fst_ne_one p)))

private lemma mem_U_atlasOneSub_zero {p : LegendreFourSimpleZeroStrebel}
    (D : RingAtlas (fourPoleQuadDiff (lVal p).1 (lVal p).2) (fourPoleSet (lVal p).1)) (u : ℂ) :
    (u : OnePoint ℂ) ∈ (atlasOneSub p D).U ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ ↔
      (((1 - u : ℂ)) : OnePoint ℂ) ∈ D.U ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ := by
  rw [atlasOneSub, ringAtlasCongr_U, pullbackAtlas_U]
  simp only [mem_preimage, mobiusDiffeomorph_apply, mobOneSub_smul_coe]
  have h1 : (⟨((1 - 0 : ℂ) : OnePoint ℂ), by simp⟩ : fourPoleSet (lVal p).1) =
      ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ := Subtype.ext (by simp)
  exact iff_of_eq (congrArg (fun q ↦ (((1 - u : ℂ)) : OnePoint ℂ) ∈ D.U q) h1)

private lemma mem_U_atlasInv_zero {p : LegendreFourSimpleZeroStrebel}
    (D : RingAtlas (fourPoleQuadDiff (lVal p).1 (lVal p).2) (fourPoleSet (lVal p).1))
    {u : ℂ} (hu0 : u ≠ 0) :
    (u : OnePoint ℂ) ∈ (atlasInv p D).U ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ ↔
      ((u⁻¹ : ℂ) : OnePoint ℂ) ∈ D.U ⟨∞, by simp⟩ := by
  rw [atlasInv, ringAtlasCongr_U, pullbackAtlas_U]
  simp only [mem_preimage, mobiusDiffeomorph_apply, mobInv_smul_coe, hu0, ↓reduceIte]

private lemma mem_U_atlasKlein_zero {p : LegendreFourSimpleZeroStrebel}
    (D : RingAtlas (fourPoleQuadDiff (lVal p).1 (lVal p).2) (fourPoleSet (lVal p).1))
    {u : ℂ} (hu1 : u ≠ 1) :
    (u : OnePoint ℂ) ∈ (atlasKlein p D).U ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ ↔
      (((u - (lVal p).1) / (u - 1) : ℂ) : OnePoint ℂ) ∈
        D.U ⟨((lVal p).1 : OnePoint ℂ), by simp⟩ := by
  rw [atlasKlein, ringAtlasCongr_U, pullbackAtlas_U]
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  simp only [mem_preimage, mobiusDiffeomorph_apply, kleinZeroW_smul_coe, hu1', ↓reduceIte]
  exact iff_of_eq (congrArg (fun q ↦ (((u - (lVal p).1) / (u - 1) : ℂ) : OnePoint ℂ) ∈ D.U q)
    (Subtype.ext (by simp)))

private lemma klein_inv_apply {z w : ℂ} (hz1 : z ≠ 1) (hw1 : w ≠ 1) :
    (((z - w) / (z - 1) - w) / ((z - w) / (z - 1) - 1)) = z := by
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hw1' : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hden : (z - w) / (z - 1) - 1 = (1 - w) / (z - 1) := by field_simp [hz1']; ring
  rw [hden]; field_simp [hz1', hw1']; ring

private lemma fourPole_eventually_affineChart_mem_compact
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1)) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ ∧
      ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) 1,
        affineChart ((D n).φ
          ⟨((0 : ℂ) : OnePoint ℂ), zero_mem_fourPoleSet (lVal (pSeq n)).1⟩ w) ∈ K := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ev⟩ := fourPole_eventually_nbhd_zero
    (fun n ↦ paramOneSub (pSeq n)) (paramOneSub pStar) (tendsto_paramOneSub hpLim)
    (fun n ↦ atlasOneSub (pSeq n) (D n)) (atlasOneSub pStar DStar)
  obtain ⟨δ_inf, hδ_inf_pos, hδ_inf_ev⟩ := fourPole_eventually_nbhd_zero
    (fun n ↦ paramInv (pSeq n)) (paramInv pStar) (tendsto_paramInv hpLim)
    (fun n ↦ atlasInv (pSeq n) (D n)) (atlasInv pStar DStar)
  obtain ⟨δ_w0, hδ_w0_pos, hδ_w0_ev⟩ := fourPole_eventually_nbhd_zero
    pSeq pStar hpLim (fun n ↦ atlasKlein (pSeq n) (D n)) (atlasKlein pStar DStar)
  have h1_dist : 0 < dist (lVal pStar).1 1 := dist_pos.mpr (lVal_fst_ne_one pStar)
  let fKlein : ℂ × ℂ → ℂ := fun x ↦ (x.1 - x.2) / (x.1 - 1)
  have hfKlein_cont : ContinuousAt fKlein ((lVal pStar).1, (lVal pStar).1) :=
    (continuousAt_fst.sub continuousAt_snd).div
      (continuousAt_fst.sub continuousAt_const) (sub_ne_zero.mpr (lVal_fst_ne_one pStar))
  have hfKlein_0 : fKlein ((lVal pStar).1, (lVal pStar).1) = 0 := by simp [fKlein]
  obtain ⟨δ_w1, hδ_w1_pos, hδ_w1⟩ := Metric.continuousAt_iff.mp hfKlein_cont
    (min δ_w0 (1 / 2)) (lt_min hδ_w0_pos (by norm_num))
  set δ_w : ℝ := min δ_w1 (dist (lVal pStar).1 1 / 2)
  have hδ_w_pos : 0 < δ_w := lt_min hδ_w1_pos (by positivity)
  have hw_lim : Tendsto (fun n ↦ (lVal (pSeq n)).1) atTop (𝓝 (lVal pStar).1) :=
    (continuous_fst.comp continuous_lVal).tendsto pStar |>.comp hpLim
  let K : Set ℂ := closedBall (0 : ℂ) δ_inf⁻¹ \ (ball (1 : ℂ) δ₁ ∪ ball (lVal pStar).1 δ_w)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 δ_inf⁻¹).diff (isOpen_ball.union isOpen_ball)
  have hK_sub : K ⊆ ({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ := fun z hz ↦ by
    rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h1 ↦ hz.2 (Or.inl (h1 ▸ mem_ball_self hδ₁_pos)),
      fun hw ↦ hz.2 (Or.inr (hw ▸ mem_ball_self hδ_w_pos))⟩
  refine ⟨K, hK_comp, hK_sub, ?_⟩
  filter_upwards [hδ₁_ev, hδ_inf_ev, hδ_w0_ev,
    hw_lim.eventually (ball_mem_nhds (lVal pStar).1 hδ_w_pos)] with n h1 hinf hw0 hwn w hw
  let p0 : fourPoleSet (lVal (pSeq n)).1 :=
    ⟨((0 : ℂ) : OnePoint ℂ), zero_mem_fourPoleSet (lVal (pSeq n)).1⟩
  let pinf : fourPoleSet (lVal (pSeq n)).1 :=
    ⟨∞, infty_mem_fourPoleSet (lVal (pSeq n)).1⟩
  have hφ_mem : (D n).φ p0 w ∈ (D n).U p0 := (D n).mapsTo_φ p0 hw
  have hφ_ne_inf : (D n).φ p0 w ≠ ∞ := fun hinf_eq ↦ by
    have hne : p0 ≠ pinf := fun h ↦ OnePoint.coe_ne_infty 0 (congrArg Subtype.val h)
    have hinf_mem : (D n).φ p0 w ∈ (D n).U pinf := hinf_eq ▸ ((D n).isOpen_mem pinf).2
    exact Set.disjoint_left.mp ((D n).pairwise_disjoint hne) hφ_mem hinf_mem
  obtain ⟨z, hz_coe⟩ : ∃ z : ℂ, (z : OnePoint ℂ) = (D n).φ p0 w := by
    cases h : (D n).φ p0 w with
    | infty => exact (hφ_ne_inf h).elim
    | coe z => exact ⟨z, rfl⟩
  rw [← hz_coe, OnePoint.affineChart_coe]
  have hz_U0 : (z : OnePoint ℂ) ∈ (D n).U p0 := hz_coe.symm ▸ hφ_mem
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hgt
    have hz_ne0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hzinv_ball : z⁻¹ ∈ ball (0 : ℂ) δ_inf := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ hδ_inf_pos hz_pos).mp hgt
    have hz_Uinf : (z : OnePoint ℂ) ∈ (D n).U pinf := by
      have h := (mem_U_atlasInv_zero (D n) (inv_ne_zero hz_ne0)).mp (hinf z⁻¹ hzinv_ball)
      rwa [inv_inv] at h
    have hne : p0 ≠ pinf := fun h ↦ OnePoint.coe_ne_infty 0 (congrArg Subtype.val h)
    exact Set.disjoint_left.mp ((D n).pairwise_disjoint hne) hz_U0 hz_Uinf
  · rintro (hz1 | hzw)
    · have h1z_ball : 1 - z ∈ ball (0 : ℂ) δ₁ := by
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz1
        exact hz1
      let p1 : fourPoleSet (lVal (pSeq n)).1 :=
        ⟨((1 : ℂ) : OnePoint ℂ), one_mem_fourPoleSet (lVal (pSeq n)).1⟩
      have hz_U1 : (z : OnePoint ℂ) ∈ (D n).U p1 := by
        have h := (mem_U_atlasOneSub_zero (D n) (1 - z)).mp (h1 (1 - z) h1z_ball)
        rwa [sub_sub_cancel] at h
      have hne : p0 ≠ p1 := fun h ↦ zero_ne_one (OnePoint.coe_injective (congrArg Subtype.val h))
      exact Set.disjoint_left.mp ((D n).pairwise_disjoint hne) hz_U0 hz_U1
    · have hdist_pair : dist (z, (lVal (pSeq n)).1) ((lVal pStar).1, (lVal pStar).1) < δ_w1 := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le hzw (min_le_left _ _)) (lt_of_lt_of_le hwn (min_le_left _ _))
      have hu_dist : dist (fKlein (z, (lVal (pSeq n)).1)) 0 < min δ_w0 (1 / 2) := by
        simpa [hfKlein_0] using hδ_w1 hdist_pair
      let u : ℂ := fKlein (z, (lVal (pSeq n)).1)
      have hu_ball : u ∈ ball (0 : ℂ) δ_w0 := lt_of_lt_of_le hu_dist (min_le_left _ _)
      have hu_ne1 : u ≠ 1 := by
        intro h1eq
        have : dist u 0 < 1 / 2 := lt_of_lt_of_le hu_dist (min_le_right _ _)
        rw [h1eq, dist_zero_right, norm_one] at this; linarith
      have hz_ne1 : z ≠ 1 := by
        intro h1eq
        have hlt : dist z (lVal pStar).1 < dist (lVal pStar).1 1 / 2 :=
          lt_of_lt_of_le hzw (min_le_right _ _)
        rw [h1eq, dist_comm] at hlt; linarith
      let pw : fourPoleSet (lVal (pSeq n)).1 :=
        ⟨((lVal (pSeq n)).1 : OnePoint ℂ), self_mem_fourPoleSet (lVal (pSeq n)).1⟩
      have hz_Uw : (z : OnePoint ℂ) ∈ (D n).U pw := by
        have h := (mem_U_atlasKlein_zero (D n) hu_ne1).mp (hw0 u hu_ball)
        rwa [klein_inv_apply hz_ne1 (lVal_fst_ne_one (pSeq n))] at h
      have hne : p0 ≠ pw :=
        fun h ↦ (lVal_fst_ne_zero (pSeq n)).symm (OnePoint.coe_injective (congrArg Subtype.val h))
      exact Set.disjoint_left.mp ((D n).pairwise_disjoint hne) hz_U0 hz_Uw

private lemma fourPole_tendsto_norm_cSeq_one
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1)) :
    Tendsto (fun n ↦ ‖(fourPoleConvergence pSeq pStar hpLim D DStar).cSeq n‖) atTop (𝓝 1) :=
  (fourPoleConvergence pSeq pStar hpLim D DStar).tendsto_norm_cSeq_one
    (fourPole_eventually_affineChart_mem_compact pSeq pStar hpLim D DStar)

private lemma four_mul_sq_div_one_add_sq_mono_unit {r t : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (ht1 : t ≤ 1) : 4 * r ^ 2 / (1 + r ^ 2) ^ 2 ≤ 4 * t ^ 2 / (1 + t ^ 2) ^ 2 := by
  have hd1 : 0 < (1 + r ^ 2) ^ 2 := by positivity
  have hd2 : 0 < (1 + t ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hr1 : r ≤ 1 := hrt.trans ht1
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have h1 : 0 ≤ t ^ 2 - r ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - r ^ 2 * t ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg t]
  have hid : 4 * t ^ 2 * (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (1 + t ^ 2) ^ 2 =
      4 * (t ^ 2 - r ^ 2) * (1 - r ^ 2 * t ^ 2) := by ring
  nlinarith

private lemma strebelDensityOf_atlasOneSub (p' : LegendreFourSimpleZeroStrebel)
    (D' : RingAtlas (fourPoleQuadDiff (lVal p').1 (lVal p').2) (fourPoleSet (lVal p').1)) (z : ℂ) :
    strebelDensityOf (atlasOneSub p' D') (1 - z) = strebelDensityOf D' z := by
  rw [atlasOneSub, strebelDensityOf_ringAtlasCongr,
    strebelDensityOf_pullbackAtlas (fourPole_card p') D' mobOneSub (by simp [mobOneSub])]
  have hdet : ((mobOneSub : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
    rw [Matrix.det_fin_two]; simp [mobOneSub]
  rw [hdet]; simp [mobOneSub]

private lemma strebelDensityOf_atlasInv (p' : LegendreFourSimpleZeroStrebel)
    (D' : RingAtlas (fourPoleQuadDiff (lVal p').1 (lVal p').2) (fourPoleSet (lVal p').1))
    {z : ℂ} (hz0 : z ≠ 0) :
    strebelDensityOf (atlasInv p' D') z⁻¹ = strebelDensityOf D' z * ‖z ^ 2‖ ^ 2 := by
  have hden : mobInv 1 0 * z⁻¹ + mobInv 1 1 ≠ 0 := by simp [mobInv, hz0]
  rw [atlasInv, strebelDensityOf_ringAtlasCongr,
    strebelDensityOf_pullbackAtlas (fourPole_card p') D' mobInv hden]
  have hdet : ((mobInv : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
    rw [Matrix.det_fin_two]; simp [mobInv]
  rw [hdet]; simp [mobInv]

private lemma strebelDensityOf_atlasKlein (p' : LegendreFourSimpleZeroStrebel)
    (D' : RingAtlas (fourPoleQuadDiff (lVal p').1 (lVal p').2) (fourPoleSet (lVal p').1))
    {z : ℂ} (hz1' : z - 1 ≠ 0) :
    strebelDensityOf (atlasKlein p' D') ((z - (lVal p').1) / (z - 1)) =
      strebelDensityOf D' z * ‖(z - 1) ^ 2 / ((lVal p').1 - 1)‖ ^ 2 := by
  have hw1' : (lVal p').1 - 1 ≠ 0 := sub_ne_zero.mpr (lVal_fst_ne_one p')
  have h1w : 1 - (lVal p').1 ≠ 0 := sub_ne_zero.mpr (lVal_fst_ne_one p').symm
  have hden_eq : kleinZeroW (lVal p').1 (lVal_fst_ne_one p') 1 0 *
      ((z - (lVal p').1) / (z - 1)) +
      kleinZeroW (lVal p').1 (lVal_fst_ne_one p') 1 1 = (1 - (lVal p').1) / (z - 1) := by
    simp only [kleinZeroW, mkGL2_val, Matrix.of_apply, one_mul]
    field_simp [hz1']; ring
  have hden_ne : kleinZeroW (lVal p').1 (lVal_fst_ne_one p') 1 0 *
      ((z - (lVal p').1) / (z - 1)) +
      kleinZeroW (lVal p').1 (lVal_fst_ne_one p') 1 1 ≠ 0 := hden_eq ▸ div_ne_zero h1w hz1'
  have hnum_eq : kleinZeroW (lVal p').1 (lVal_fst_ne_one p') 0 0 *
      ((z - (lVal p').1) / (z - 1)) +
      kleinZeroW (lVal p').1 (lVal_fst_ne_one p') 0 1 = z * (1 - (lVal p').1) / (z - 1) := by
    simp only [kleinZeroW, mkGL2_val, Matrix.of_apply, one_mul]
    field_simp [hz1']; ring
  have hdet : ((kleinZeroW (lVal p').1 (lVal_fst_ne_one p') : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ).det = (lVal p').1 - 1 := by
    rw [Matrix.det_fin_two]; simp [kleinZeroW]; ring
  rw [atlasKlein, strebelDensityOf_ringAtlasCongr,
    strebelDensityOf_pullbackAtlas (fourPole_card p') D'
      (kleinZeroW (lVal p').1 (lVal_fst_ne_one p')) hden_ne,
    hnum_eq, hden_eq, hdet]
  have harg : z * (1 - (lVal p').1) / (z - 1) / ((1 - (lVal p').1) / (z - 1)) = z := by
    field_simp [hz1', h1w]
  have hfac : ‖((lVal p').1 - 1) / ((1 - (lVal p').1) / (z - 1)) ^ 2‖ =
      ‖(z - 1) ^ 2 / ((lVal p').1 - 1)‖ := by
    have heq : ((lVal p').1 - 1) / ((1 - (lVal p').1) / (z - 1)) ^ 2 =
        (z - 1) ^ 2 / ((lVal p').1 - 1) := by field_simp [hz1', h1w, hw1']; ring
    rw [heq]
  rw [harg, hfac]

private lemma fourPole_tendsto_strebelDensity_of_mem_one
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1))
    {z : ℂ} (hzp : (z : OnePoint ℂ) ∈ DStar.U ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩) :
    Tendsto (fun n ↦ strebelDensityOf (D n) z) atTop (𝓝 (strebelDensityOf DStar z)) := by
  let C1 := fourPoleConvergence (fun n ↦ paramOneSub (pSeq n)) (paramOneSub pStar)
    (tendsto_paramOneSub hpLim)
    (fun n ↦ atlasOneSub (pSeq n) (D n)) (atlasOneSub pStar DStar)
  have hc1 := fourPole_tendsto_norm_cSeq_one (fun n ↦ paramOneSub (pSeq n)) (paramOneSub pStar)
    (tendsto_paramOneSub hpLim)
    (fun n ↦ atlasOneSub (pSeq n) (D n)) (atlasOneSub pStar DStar)
  have h1z_mem : ((1 - z : ℂ) : OnePoint ℂ) ∈ C1.atlasStar.U C1.zeroPoleStar :=
    (mem_U_atlasOneSub_zero DStar (1 - z)).mpr (by rwa [sub_sub_cancel])
  have hlim := C1.tendsto_strebelDensity_of_mem hc1 h1z_mem tendsto_const_nhds
  have hstar_eq : strebelDensityOf C1.atlasStar (1 - z) = strebelDensityOf DStar z :=
    strebelDensityOf_atlasOneSub pStar DStar z
  rw [hstar_eq] at hlim
  exact hlim.congr fun n ↦ strebelDensityOf_atlasOneSub (pSeq n) (D n) z

private lemma fourPole_tendsto_strebelDensity_of_mem_w
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1))
    {z : ℂ} (hzp : (z : OnePoint ℂ) ∈ DStar.U ⟨((lVal pStar).1 : OnePoint ℂ), by simp⟩) :
    Tendsto (fun n ↦ strebelDensityOf (D n) z) atTop (𝓝 (strebelDensityOf DStar z)) := by
  let Cw := fourPoleConvergence pSeq pStar hpLim
    (fun n ↦ atlasKlein (pSeq n) (D n)) (atlasKlein pStar DStar)
  have hcw := fourPole_tendsto_norm_cSeq_one pSeq pStar hpLim
    (fun n ↦ atlasKlein (pSeq n) (D n)) (atlasKlein pStar DStar)
  have hw_lim : Tendsto (fun n ↦ (lVal (pSeq n)).1) atTop (𝓝 (lVal pStar).1) :=
    (continuous_fst.comp continuous_lVal).tendsto pStar |>.comp hpLim
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by
    have hne : (⟨((lVal pStar).1 : OnePoint ℂ), by simp⟩ : fourPoleSet (lVal pStar).1) ≠
        ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ :=
      fun h ↦ lVal_fst_ne_one pStar (OnePoint.coe_injective (congrArg Subtype.val h))
    have hmem1 : (z : OnePoint ℂ) ∈ DStar.U ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ := by
      rw [h1]; exact (DStar.isOpen_mem ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩).2
    exact Set.disjoint_left.mp (DStar.pairwise_disjoint hne) hzp hmem1
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
  let zSeq : ℕ → ℂ := fun n ↦ (z - (lVal (pSeq n)).1) / (z - 1)
  let zStar : ℂ := (z - (lVal pStar).1) / (z - 1)
  have hzSeq_lim : Tendsto zSeq atTop (𝓝 zStar) :=
    (tendsto_const_nhds.sub hw_lim).div_const (z - 1)
  have hzStar_ne1 : zStar ≠ 1 := fun h1 ↦ lVal_fst_ne_one pStar <| by
    have h := (div_eq_one_iff_eq hz1').mp h1; linear_combination -h
  have hzStar_mem : (zStar : OnePoint ℂ) ∈ Cw.atlasStar.U Cw.zeroPoleStar :=
    (mem_U_atlasKlein_zero DStar hzStar_ne1).mpr
      (by rw [klein_inv_apply hz_ne1 (lVal_fst_ne_one pStar)]; exact hzp)
  have hlim := Cw.tendsto_strebelDensity_of_mem hcw hzStar_mem hzSeq_lim
  have hfac_lim : Tendsto (fun n ↦ ‖(z - 1) ^ 2 / ((lVal (pSeq n)).1 - 1)‖ ^ 2) atTop
      (𝓝 (‖(z - 1) ^ 2 / ((lVal pStar).1 - 1)‖ ^ 2)) :=
    ((tendsto_const_nhds.div (hw_lim.sub tendsto_const_nhds)
      (sub_ne_zero.mpr (lVal_fst_ne_one pStar))).norm).pow 2
  have hfac_pos : 0 < ‖(z - 1) ^ 2 / ((lVal pStar).1 - 1)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero (pow_ne_zero 2 hz1')
      (sub_ne_zero.mpr (lVal_fst_ne_one pStar))))
  have hdiv := hlim.div hfac_lim hfac_pos.ne'
  have hmul_eq : ∀ n, strebelDensityOf (Cw.atlas n) (zSeq n) /
      ‖(z - 1) ^ 2 / ((lVal (pSeq n)).1 - 1)‖ ^ 2 = strebelDensityOf (D n) z := fun n ↦ by
    have hne : ‖(z - 1) ^ 2 / ((lVal (pSeq n)).1 - 1)‖ ^ 2 ≠ 0 :=
      (sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero (pow_ne_zero 2 hz1')
        (sub_ne_zero.mpr (lVal_fst_ne_one (pSeq n)))))).ne'
    change strebelDensityOf (atlasKlein (pSeq n) (D n)) ((z - (lVal (pSeq n)).1) / (z - 1)) /
      _ = _
    rw [strebelDensityOf_atlasKlein (pSeq n) (D n) hz1', mul_div_cancel_right₀ _ hne]
  have hstar_eq : strebelDensityOf Cw.atlasStar zStar /
      ‖(z - 1) ^ 2 / ((lVal pStar).1 - 1)‖ ^ 2 = strebelDensityOf DStar z := by
    change strebelDensityOf (atlasKlein pStar DStar) ((z - (lVal pStar).1) / (z - 1)) / _ = _
    rw [strebelDensityOf_atlasKlein pStar DStar hz1', mul_div_cancel_right₀ _ hfac_pos.ne']
  rw [hstar_eq] at hdiv
  exact hdiv.congr hmul_eq

private lemma fourPole_tendsto_strebelDensity_of_mem_infty
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1))
    {z : ℂ} (hzp : (z : OnePoint ℂ) ∈ DStar.U ⟨∞, by simp⟩) :
    Tendsto (fun n ↦ strebelDensityOf (D n) z) atTop (𝓝 (strebelDensityOf DStar z)) := by
  let Cinf := fourPoleConvergence (fun n ↦ paramInv (pSeq n)) (paramInv pStar)
    (tendsto_paramInv hpLim)
    (fun n ↦ atlasInv (pSeq n) (D n)) (atlasInv pStar DStar)
  have hcinf := fourPole_tendsto_norm_cSeq_one (fun n ↦ paramInv (pSeq n)) (paramInv pStar)
    (tendsto_paramInv hpLim)
    (fun n ↦ atlasInv (pSeq n) (D n)) (atlasInv pStar DStar)
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hne : (⟨∞, by simp⟩ : fourPoleSet (lVal pStar).1) ≠
        ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ :=
      fun h ↦ OnePoint.infty_ne_coe 0 (congrArg Subtype.val h)
    have hmem0 : (z : OnePoint ℂ) ∈ DStar.U ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ := by
      rw [h0]; exact (DStar.isOpen_mem ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩).2
    exact Set.disjoint_left.mp (DStar.pairwise_disjoint hne) hzp hmem0
  have hzinv_mem : ((z⁻¹ : ℂ) : OnePoint ℂ) ∈ Cinf.atlasStar.U Cinf.zeroPoleStar :=
    (mem_U_atlasInv_zero DStar (inv_ne_zero hz0)).mpr (by rwa [inv_inv])
  have hlim := Cinf.tendsto_strebelDensity_of_mem hcinf hzinv_mem tendsto_const_nhds
  have hz4_ne : ‖z ^ 2‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (pow_ne_zero 2 hz0))).ne'
  have hdiv := hlim.div_const (‖z ^ 2‖ ^ 2)
  have hmul_eq : ∀ n, strebelDensityOf (Cinf.atlas n) z⁻¹ / ‖z ^ 2‖ ^ 2 =
      strebelDensityOf (D n) z := fun n ↦ by
    change strebelDensityOf (atlasInv (pSeq n) (D n)) z⁻¹ / _ = _
    rw [strebelDensityOf_atlasInv (pSeq n) (D n) hz0, mul_div_cancel_right₀ _ hz4_ne]
  have hstar_eq : strebelDensityOf Cinf.atlasStar z⁻¹ / ‖z ^ 2‖ ^ 2 =
      strebelDensityOf DStar z := by
    change strebelDensityOf (atlasInv pStar DStar) z⁻¹ / _ = _
    rw [strebelDensityOf_atlasInv pStar DStar hz0, mul_div_cancel_right₀ _ hz4_ne]
  rw [hstar_eq] at hdiv
  exact hdiv.congr hmul_eq

private lemma strebelDensity_sandwich_close {L Ln ε R₁ d : ℝ} (hL_pos : 0 < L)
    (hR₁_rat : 1 - ε / (2 * L) < 4 * R₁ ^ 2 / (1 + R₁ ^ 2) ^ 2)
    (hε : 0 < ε) (hLn_close : |Ln - L| < min (ε / 4) (L / 2))
    (hlower : (4 * R₁ ^ 2 / (1 + R₁ ^ 2) ^ 2) * Ln ≤ d) (hupper : d ≤ Ln) :
    dist d L < ε := by
  have hLn_pos : 0 < Ln := by
    have := (abs_lt.mp hLn_close).1
    have := min_le_right (ε / 4) (L / 2)
    linarith
  have hLn_ub : Ln < L + ε / 4 := by
    have := (abs_lt.mp hLn_close).2
    have := min_le_left (ε / 4) (L / 2)
    linarith
  have hLn_lb : L - ε / 4 < Ln := by
    have := (abs_lt.mp hLn_close).1
    have := min_le_left (ε / 4) (L / 2)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : (1 - ε / (2 * L)) * Ln < (4 * R₁ ^ 2 / (1 + R₁ ^ 2) ^ 2) * Ln :=
      mul_lt_mul_of_pos_right hR₁_rat hLn_pos
    have h3 : L - ε < (1 - ε / (2 * L)) * Ln := by
      have hdiff : (1 - ε / (2 * L)) * Ln - (L - ε) =
          (Ln - (L - ε / 2)) + (ε / (2 * L)) * (L - Ln) := by
        field_simp [hL_pos.ne']; ring
      have h4 : |L - Ln| < L / 2 := by
        rw [abs_sub_comm]; exact lt_of_lt_of_le hLn_close (min_le_right _ _)
      have h5 : -(L / 2) < L - Ln := (abs_lt.mp h4).1
      have h6 : (ε / (2 * L)) * (-(L / 2)) = -(ε / 4) := by field_simp [hL_pos.ne']; ring
      have h7 : (ε / (2 * L)) * (-(L / 2)) < (ε / (2 * L)) * (L - Ln) :=
        mul_lt_mul_of_pos_left h5 (by positivity)
      linarith
    linarith
  · linarith

private lemma fourPole_tendsto_strebelDensity_of_notMem
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1))
    {z : ℂ} (hmem : ∀ p : fourPoleSet (lVal pStar).1, (z : OnePoint ℂ) ∉ DStar.U p) :
    Tendsto (fun n ↦ strebelDensityOf (D n) z) atTop (𝓝 (strebelDensityOf DStar z)) := by
  have hw_lim : Tendsto (fun n ↦ (lVal (pSeq n)).1) atTop (𝓝 (lVal pStar).1) :=
    (continuous_fst.comp continuous_lVal).tendsto pStar |>.comp hpLim
  have hz_notP : (z : OnePoint ℂ) ∉ fourPoleSet (lVal pStar).1 := fun hp ↦
    hmem ⟨_, hp⟩ (DStar.isOpen_mem ⟨_, hp⟩).2
  have hz0 : z ≠ 0 := fun h ↦ hz_notP (by simp [h])
  have hz1 : z ≠ 1 := fun h ↦ hz_notP (by simp [h])
  have hzw : z ≠ (lVal pStar).1 := fun h ↦ hz_notP (by simp [h])
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzn_notP : ∀ᶠ n in atTop, (z : OnePoint ℂ) ∉ fourPoleSet (lVal (pSeq n)).1 := by
    filter_upwards [hw_lim.eventually (isOpen_ne.mem_nhds hzw.symm)] with n hn
    rw [mem_fourPoleSet]; push Not
    exact ⟨fun h ↦ hz0 (OnePoint.coe_injective h), fun h ↦ hz1 (OnePoint.coe_injective h),
      fun h ↦ hn (OnePoint.coe_injective h).symm, OnePoint.coe_ne_infty z⟩
  have hcoeff_lim : Tendsto
      (fun n ↦ 4 * Real.pi ^ 2 *
        ‖(fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2).coeff affineChart z‖)
      atTop (𝓝 (4 * Real.pi ^ 2 *
        ‖(fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2).coeff affineChart z‖)) := by
    have hsub_dom : ({z} : Set ℂ) ⊆ ({(1 : ℂ), (lVal pStar).1} : Set ℂ)ᶜ := fun u hu ↦ by
      rw [mem_singleton_iff.mp hu, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hz1, hzw⟩
    have hF_lim : Tendsto (fun n ↦ fourPoleFactor (lVal (pSeq n)).1 (lVal (pSeq n)).2 z) atTop
        (𝓝 (fourPoleFactor (lVal pStar).1 (lVal pStar).2 z)) :=
      (fourPole_unifFactor pSeq pStar hpLim {z} isCompact_singleton hsub_dom).tendsto_at
        (mem_singleton z)
    have hdiv := hF_lim.div_const (z ^ 2)
    have hstar_div : fourPoleFactor (lVal pStar).1 (lVal pStar).2 z / z ^ 2 =
        (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2).coeff affineChart z := by
      rw [← fourPoleFactor_eq _ _ _ hz_notP, mul_div_cancel_left₀ _ (pow_ne_zero 2 hz0)]
    rw [hstar_div] at hdiv
    have hq_lim : Tendsto
        (fun n ↦ (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2).coeff affineChart z)
        atTop (𝓝 ((fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2).coeff affineChart z)) := by
      refine hdiv.congr' ?_
      filter_upwards [hzn_notP] with n hn
      rw [← fourPoleFactor_eq _ _ _ hn, mul_div_cancel_left₀ _ (pow_ne_zero 2 hz0)]
    exact tendsto_const_nhds.mul hq_lim.norm
  have hdens_nn : ∀ n, 0 ≤ strebelDensityOf (D n) z := fun n ↦ by
    by_cases h : ∃ p : fourPoleSet (lVal (pSeq n)).1, (z : OnePoint ℂ) ∈ (D n).U p
    · obtain ⟨p, hzp⟩ := h
      rw [strebelDensityOf_of_mem (D n) hzp]
      exact mul_nonneg (roundSphereDensity_pos _).le (sq_nonneg _)
    · push Not at h
      rw [strebelDensityOf_of_notMem (D n) h]; positivity
  rw [strebelDensityOf_of_notMem DStar hmem]
  set L : ℝ := 4 * Real.pi ^ 2 *
    ‖(fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2).coeff affineChart z‖
  by_cases hL0 : L = 0
  · rw [hL0] at hcoeff_lim ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcoeff_lim
      (Eventually.of_forall hdens_nn) ?_
    filter_upwards [hzn_notP] with n hn
    exact strebelDensityOf_le_four_pi_sq (D n) hn
  · have hL_pos : 0 < L := lt_of_le_of_ne (by positivity) (Ne.symm hL0)
    let C0 := fourPoleConvergence pSeq pStar hpLim D DStar
    let C1 := fourPoleConvergence (fun n ↦ paramOneSub (pSeq n)) (paramOneSub pStar)
      (tendsto_paramOneSub hpLim)
      (fun n ↦ atlasOneSub (pSeq n) (D n)) (atlasOneSub pStar DStar)
    let Cinf := fourPoleConvergence (fun n ↦ paramInv (pSeq n)) (paramInv pStar)
      (tendsto_paramInv hpLim)
      (fun n ↦ atlasInv (pSeq n) (D n)) (atlasInv pStar DStar)
    let Cw := fourPoleConvergence pSeq pStar hpLim
      (fun n ↦ atlasKlein (pSeq n) (D n)) (atlasKlein pStar DStar)
    have hc0 := fourPole_tendsto_norm_cSeq_one pSeq pStar hpLim D DStar
    have hc1 := fourPole_tendsto_norm_cSeq_one (fun n ↦ paramOneSub (pSeq n)) (paramOneSub pStar)
      (tendsto_paramOneSub hpLim)
      (fun n ↦ atlasOneSub (pSeq n) (D n)) (atlasOneSub pStar DStar)
    have hcinf := fourPole_tendsto_norm_cSeq_one (fun n ↦ paramInv (pSeq n)) (paramInv pStar)
      (tendsto_paramInv hpLim)
      (fun n ↦ atlasInv (pSeq n) (D n)) (atlasInv pStar DStar)
    have hcw := fourPole_tendsto_norm_cSeq_one pSeq pStar hpLim
      (fun n ↦ atlasKlein (pSeq n) (D n)) (atlasKlein pStar DStar)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hratio_lim : Tendsto (fun r : ℝ ↦ 4 * r ^ 2 / (1 + r ^ 2) ^ 2) (𝓝[<] 1) (𝓝 1) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ 4 * r ^ 2 / (1 + r ^ 2) ^ 2) 1 :=
        (continuousAt_const.mul (continuousAt_id.pow 2)).div
          ((continuousAt_const.add (continuousAt_id.pow 2)).pow 2) (by norm_num)
      convert hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      norm_num
    have hratio_ev : ∀ᶠ r : ℝ in 𝓝[<] 1, 1 - ε / (2 * L) < 4 * r ^ 2 / (1 + r ^ 2) ^ 2 ∧
        0 < r ∧ r < 1 := by
      filter_upwards [hratio_lim.eventually
          (Ioi_mem_nhds (sub_lt_self (1 : ℝ) (by positivity : 0 < ε / (2 * L)))),
        nhdsWithin_le_nhds (Ioi_mem_nhds one_pos), self_mem_nhdsWithin] with r h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨R₁, hR₁_rat, hR₁0, hR₁1⟩ := hratio_ev.exists
    have h0_ge := C0.eventually_norm_ψ_ge_of_notMem hc0 (hmem ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩)
      tendsto_const_nhds hR₁0 hR₁1
    have h1_not : ((1 - z : ℂ) : OnePoint ℂ) ∉ C1.atlasStar.U C1.zeroPoleStar := fun hm ↦ by
      have h := (mem_U_atlasOneSub_zero DStar (1 - z)).mp hm
      rw [sub_sub_cancel] at h
      exact hmem ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ h
    have h1_ge := C1.eventually_norm_ψ_ge_of_notMem hc1 h1_not tendsto_const_nhds hR₁0 hR₁1
    have hinf_not : ((z⁻¹ : ℂ) : OnePoint ℂ) ∉ Cinf.atlasStar.U Cinf.zeroPoleStar := fun hm ↦ by
      have h := (mem_U_atlasInv_zero DStar (inv_ne_zero hz0)).mp hm
      rw [inv_inv] at h
      exact hmem ⟨∞, by simp⟩ h
    have hinf_ge := Cinf.eventually_norm_ψ_ge_of_notMem hcinf hinf_not tendsto_const_nhds hR₁0 hR₁1
    let zSeq : ℕ → ℂ := fun n ↦ (z - (lVal (pSeq n)).1) / (z - 1)
    let zStar : ℂ := (z - (lVal pStar).1) / (z - 1)
    have hzSeq_lim : Tendsto zSeq atTop (𝓝 zStar) :=
      (tendsto_const_nhds.sub hw_lim).div_const (z - 1)
    have hzStar_ne1 : zStar ≠ 1 := fun h1 ↦ lVal_fst_ne_one pStar <| by
      have h := (div_eq_one_iff_eq hz1').mp h1; linear_combination -h
    have hw_not : (zStar : OnePoint ℂ) ∉ Cw.atlasStar.U Cw.zeroPoleStar := fun hm ↦ by
      have h := (mem_U_atlasKlein_zero DStar hzStar_ne1).mp hm
      rw [klein_inv_apply hz1 (lVal_fst_ne_one pStar)] at h
      exact hmem ⟨((lVal pStar).1 : OnePoint ℂ), by simp⟩ h
    have hw_ge := Cw.eventually_norm_ψ_ge_of_notMem hcw hw_not hzSeq_lim hR₁0 hR₁1
    have hcoeff_close : ∀ᶠ n in atTop,
        |4 * Real.pi ^ 2 *
          ‖(fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2).coeff affineChart z‖ - L| <
            min (ε / 4) (L / 2) := by
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hcoeff_lim
        (min (ε / 4) (L / 2)) (lt_min (by positivity) (by positivity)))] with n hn
      simpa [Real.dist_eq] using hn
    have hzSeq_ne1 : ∀ᶠ n in atTop, zSeq n ≠ 1 :=
      hzSeq_lim.eventually (isOpen_ne.mem_nhds hzStar_ne1)
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hzn_notP, h0_ge, h1_ge, hinf_ge, hw_ge, hcoeff_close, hzSeq_ne1] with
      n hnotP hg0 hg1 hginf hgw hcl hzsn1
    set Ln : ℝ := 4 * Real.pi ^ 2 *
      ‖(fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2).coeff affineChart z‖
    have hupper : strebelDensityOf (D n) z ≤ Ln := strebelDensityOf_le_four_pi_sq (D n) hnotP
    have hLn_pos : 0 < Ln := by
      have := (abs_lt.mp hcl).1; have := min_le_right (ε / 4) (L / 2); linarith
    have hlower : (4 * R₁ ^ 2 / (1 + R₁ ^ 2) ^ 2) * Ln ≤ strebelDensityOf (D n) z := by
      by_cases hmn : ∃ p : fourPoleSet (lVal (pSeq n)).1, (z : OnePoint ℂ) ∈ (D n).U p
      · obtain ⟨p, hzp⟩ := hmn
        have hz_ne_p : (z : OnePoint ℂ) ≠ p.1 := fun heq ↦ hnotP (heq ▸ p.2)
        rw [strebelDensityOf_of_mem (D n) hzp,
          (D n).roundSphereDensity_pullback_eq p hzp hz_ne_p]
        have hnorm_lt : ‖(D n).ψ p (z : OnePoint ℂ)‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using (D n).mapsTo_ψ p hzp
        have hnorm_ge : R₁ ≤ ‖(D n).ψ p (z : OnePoint ℂ)‖ := by
          rcases (mem_fourPoleSet (lVal (pSeq n)).1 p.1).mp p.2 with hp0 | hp1 | hpw | hpinf
          · have hp_eq : p = C0.zeroPole n := Subtype.ext hp0
            rw [hp_eq]; exact hg0 (hp_eq ▸ hzp)
          · have hp_eq : p = ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ := Subtype.ext hp1
            have hmem1 : ((1 - z : ℂ) : OnePoint ℂ) ∈ (C1.atlas n).U (C1.zeroPole n) :=
              (mem_U_atlasOneSub_zero (D n) (1 - z)).mpr
                (by rw [sub_sub_cancel]; exact hp_eq ▸ hzp)
            have hge := hg1 hmem1
            have hψ_eq : (C1.atlas n).ψ (C1.zeroPole n) ((1 - z : ℂ) : OnePoint ℂ) =
                (D n).ψ p (z : OnePoint ℂ) := by
              change (atlasOneSub (pSeq n) (D n)).ψ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩
                ((1 - z : ℂ) : OnePoint ℂ) = _
              rw [atlasOneSub, ringAtlasCongr_ψ, pullbackAtlas_ψ]
              simp only [Function.comp_apply, mobiusDiffeomorph_apply,
                mobOneSub_smul_coe, sub_sub_cancel]
              congr 1; apply Subtype.ext; rw [hp1]; simp
            rwa [← hψ_eq]
          · have hp_eq : p = ⟨((lVal (pSeq n)).1 : OnePoint ℂ), by simp⟩ := Subtype.ext hpw
            have hmemw : (zSeq n : OnePoint ℂ) ∈ (Cw.atlas n).U (Cw.zeroPole n) :=
              (mem_U_atlasKlein_zero (D n) hzsn1).mpr
                (by rw [klein_inv_apply hz1 (lVal_fst_ne_one (pSeq n))]; exact hp_eq ▸ hzp)
            have hge := hgw hmemw
            have hψ_eq : (Cw.atlas n).ψ (Cw.zeroPole n) (zSeq n : OnePoint ℂ) =
                (D n).ψ p (z : OnePoint ℂ) := by
              change (atlasKlein (pSeq n) (D n)).ψ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩
                (zSeq n : OnePoint ℂ) = _
              rw [atlasKlein, ringAtlasCongr_ψ, pullbackAtlas_ψ]
              have hzsn1' : zSeq n - 1 ≠ 0 := sub_ne_zero.mpr hzsn1
              simp only [Function.comp_apply, mobiusDiffeomorph_apply,
                kleinZeroW_smul_coe, hzsn1', ↓reduceIte]
              rw [klein_inv_apply hz1 (lVal_fst_ne_one (pSeq n))]
              congr 1; apply Subtype.ext; rw [hpw]; simp
            rwa [← hψ_eq]
          · have hp_eq : p = ⟨∞, by simp⟩ := Subtype.ext hpinf
            have hmemi : ((z⁻¹ : ℂ) : OnePoint ℂ) ∈ (Cinf.atlas n).U (Cinf.zeroPole n) :=
              (mem_U_atlasInv_zero (D n) (inv_ne_zero hz0)).mpr
                (by rw [inv_inv]; exact hp_eq ▸ hzp)
            have hge := hginf hmemi
            have hψ_eq : (Cinf.atlas n).ψ (Cinf.zeroPole n) ((z⁻¹ : ℂ) : OnePoint ℂ) =
                (D n).ψ p (z : OnePoint ℂ) := by
              change (atlasInv (pSeq n) (D n)).ψ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩
                ((z⁻¹ : ℂ) : OnePoint ℂ) = _
              rw [atlasInv, ringAtlasCongr_ψ, pullbackAtlas_ψ]
              simp only [Function.comp_apply, mobiusDiffeomorph_apply,
                mobInv_smul_coe, inv_ne_zero hz0, ↓reduceIte, inv_inv]
              congr 1; apply Subtype.ext; rw [hpinf]
            rwa [← hψ_eq]
        rw [mul_comm (4 * Real.pi ^ 2 * _)]
        exact mul_le_mul_of_nonneg_right
          (four_mul_sq_div_one_add_sq_mono_unit hR₁0.le hnorm_ge hnorm_lt.le) hLn_pos.le
      · push Not at hmn
        rw [strebelDensityOf_of_notMem (D n) hmn]
        have hle1 : 4 * R₁ ^ 2 / (1 + R₁ ^ 2) ^ 2 ≤ 1 :=
          RingAtlas.four_mul_sq_div_one_add_sq_le_one R₁
        nlinarith
    exact strebelDensity_sandwich_close hL_pos hR₁_rat hε hcl hlower hupper

private lemma fourPole_tendsto_strebelDensity
    (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel)
    (hpLim : Tendsto pSeq atTop (𝓝 pStar))
    (D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1))
    (DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1))
    (z : ℂ) :
    Tendsto (fun n ↦ strebelDensityOf (D n) z) atTop (𝓝 (strebelDensityOf DStar z)) := by
  by_cases hmem : ∃ p : fourPoleSet (lVal pStar).1, (z : OnePoint ℂ) ∈ DStar.U p
  · obtain ⟨p, hzp⟩ := hmem
    rcases (mem_fourPoleSet (lVal pStar).1 p.1).mp p.2 with hp0 | hp1 | hpw | hpinf
    · let C0 := fourPoleConvergence pSeq pStar hpLim D DStar
      have hc0 := fourPole_tendsto_norm_cSeq_one pSeq pStar hpLim D DStar
      have hp_eq : p = C0.zeroPoleStar := Subtype.ext hp0
      exact C0.tendsto_strebelDensity_of_mem hc0 (hp_eq ▸ hzp) tendsto_const_nhds
    · have hp_eq : p = ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ := Subtype.ext hp1
      exact fourPole_tendsto_strebelDensity_of_mem_one pSeq pStar hpLim D DStar (hp_eq ▸ hzp)
    · have hp_eq : p = ⟨((lVal pStar).1 : OnePoint ℂ), by simp⟩ := Subtype.ext hpw
      exact fourPole_tendsto_strebelDensity_of_mem_w pSeq pStar hpLim D DStar (hp_eq ▸ hzp)
    · have hp_eq : p = ⟨∞, by simp⟩ := Subtype.ext hpinf
      exact fourPole_tendsto_strebelDensity_of_mem_infty pSeq pStar hpLim D DStar (hp_eq ▸ hzp)
  · push Not at hmem
    exact fourPole_tendsto_strebelDensity_of_notMem pSeq pStar hpLim D DStar hmem

/-! ### 4. The Moduli Map `strebelModuliMap` and Its Continuity -/

private lemma continuous_of_seqContinuous_legendre {X : Type*} [TopologicalSpace X]
    {f : LegendreFourSimpleZeroStrebel → X}
    (hf : ∀ (pSeq : ℕ → LegendreFourSimpleZeroStrebel) (pStar : LegendreFourSimpleZeroStrebel),
      Tendsto pSeq atTop (𝓝 pStar) → Tendsto (fun n ↦ f (pSeq n)) atTop (𝓝 (f pStar))) :
    Continuous f :=
  SeqContinuous.continuous fun _ _ h ↦ hf _ _ h

/-- The canonical Song–Cheng–Li–Xu moduli map `StrebelFourSimpleZeroModuli → FourThreePiModuli`,
sending the Möbius class of a unit-circumference four-simple-zero Strebel differential to the Möbius
class of its associated `(3π, 3π, 3π, 3π)` cone spherical metric. -/
@[expose] def strebelModuliMap : StrebelFourSimpleZeroModuli → FourThreePiModuli :=
  Quotient.lift
    (fun p : LegendreFourSimpleZeroStrebel ↦
      FourThreePiModuli.mk (strebelConeMetric ⟨fourPoleQuadDiff p.w p.μ, p.isUnitFourSimpleZero⟩))
    (fun p₁ p₂ ⟨g, hg⟩ ↦ by
      rw [FourThreePiModuli.mk_eq_mk]
      let q₁ : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} :=
        ⟨fourPoleQuadDiff (lVal p₁).1 (lVal p₁).2, lVal_isUnit p₁⟩
      let q₂ : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} :=
        ⟨fourPoleQuadDiff (lVal p₂).1 (lVal p₂).2, lVal_isUnit p₂⟩
      have hq_eq : q₂ = ⟨q₁.1.pullback (mobiusDiffeomorph g),
          q₁.2.pullback_mobiusDiffeomorph g⟩ := Subtype.ext hg
      refine ⟨g, ?_⟩
      change (strebelConeMetric q₂).1 = (strebelConeMetric q₁).1.pullback g
      rw [hq_eq, strebelConeMetric_pullback, FourThreePiConeMetric.val_pullback])

/-- Evaluation of `strebelModuliMap` on a Legendre class `StrebelFourSimpleZeroModuli.mk p`. -/
@[simp] theorem strebelModuliMap_mk (p : LegendreFourSimpleZeroStrebel) :
    strebelModuliMap (StrebelFourSimpleZeroModuli.mk p) =
      FourThreePiModuli.mk
        (strebelConeMetric ⟨fourPoleQuadDiff p.w p.μ, p.isUnitFourSimpleZero⟩) := rfl

/-- Evaluation of `strebelModuliMap` on `StrebelFourSimpleZeroModuli.ofQuadDiff q`. -/
@[simp] theorem strebelModuliMap_ofQuadDiff
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    strebelModuliMap (StrebelFourSimpleZeroModuli.ofQuadDiff q) =
      FourThreePiModuli.mk (strebelConeMetric q) := by
  rw [StrebelFourSimpleZeroModuli.ofQuadDiff_def, strebelModuliMap_mk, FourThreePiModuli.mk_eq_mk]
  obtain ⟨g, hg⟩ := Classical.choose_spec (exists_legendre_of_isUnitFourSimpleZeroStrebel q.2)
  set p := Classical.choose (exists_legendre_of_isUnitFourSimpleZeroStrebel q.2)
  let qp : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} :=
    ⟨fourPoleQuadDiff (lVal p).1 (lVal p).2, lVal_isUnit p⟩
  have hq_eq : qp = ⟨q.1.pullback (mobiusDiffeomorph g), q.2.pullback_mobiusDiffeomorph g⟩ :=
    Subtype.ext hg
  refine ⟨g⁻¹, ?_⟩
  change (strebelConeMetric q).1 = (strebelConeMetric qp).1.pullback g⁻¹
  rw [hq_eq, strebelConeMetric_pullback, FourThreePiConeMetric.val_pullback,
    ConeSphericalMetric.pullback_mul, mul_inv_cancel, ConeSphericalMetric.pullback_one]

/-- Continuity of the Song–Cheng–Li–Xu moduli map `strebelModuliMap`. -/
theorem continuous_strebelModuliMap : Continuous strebelModuliMap := by
  refine continuous_quot_lift _ ?_
  refine continuous_quot_mk.comp ?_
  refine continuous_of_seqContinuous_legendre fun pSeq pStar hpLim ↦ ?_
  rw [tendsto_subtype_rng, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro z
  let D : ∀ n, RingAtlas (fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2)
      (fourPoleSet (lVal (pSeq n)).1) := fun n ↦
    RingAtlas.ofIsStrebelOn (fourPole_isStrebelOn (pSeq n))
  let DStar : RingAtlas (fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2)
      (fourPoleSet (lVal pStar).1) :=
    RingAtlas.ofIsStrebelOn (fourPole_isStrebelOn pStar)
  have hlim := fourPole_tendsto_strebelDensity pSeq pStar hpLim D DStar z
  have heq_n : ∀ n, (strebelConeMetric ⟨fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2,
      lVal_isUnit (pSeq n)⟩).1.density z = strebelDensityOf (D n) z := fun n ↦
    congrFun (strebelConeMetric_density_eq ⟨fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2,
      lVal_isUnit (pSeq n)⟩ (fourPole_isStrebelOn (pSeq n)) (D n)) z
  have heq_star : (strebelConeMetric ⟨fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2,
      lVal_isUnit pStar⟩).1.density z = strebelDensityOf DStar z :=
    congrFun (strebelConeMetric_density_eq ⟨fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2,
      lVal_isUnit pStar⟩ (fourPole_isStrebelOn pStar) DStar) z
  change Tendsto (fun n ↦ (strebelConeMetric ⟨fourPoleQuadDiff (lVal (pSeq n)).1 (lVal (pSeq n)).2,
      lVal_isUnit (pSeq n)⟩).1.density z / roundSphereDensity z) atTop
    (𝓝 ((strebelConeMetric ⟨fourPoleQuadDiff (lVal pStar).1 (lVal pStar).2,
      lVal_isUnit pStar⟩).1.density z / roundSphereDensity z))
  simp only [heq_n, heq_star]
  exact hlim.div_const (roundSphereDensity z)

end TauCeti.RiemannSurface
