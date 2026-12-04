module

public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.ArithmeticSurfaceZariski
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.ToricRoofVolume
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.PositiveIntersectionProduct
public import TauCeti.Geometry.Toric.Delzant.Hirzebruch
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Arithmetic Zariski Decomposition, Positive Intersection Products, and Toric Roof Calculus

This unifying entry module bridges the three pillars of arithmetic positive intersection theory:
Moriwaki's arithmetic Zariski decomposition on arithmetic surfaces, Chen's positive arithmetic
intersection products and first-variation differentiability of the arithmetic volume, and the
Burgos Gil--Philippon--Sombra convex-analytic toric roof calculus.

## Main declarations

1. **Surface Zariski ↔ Positive Intersection Bridge** (`PaperLib.AlgebraicGeometry.Arakelov`):
   - `ArithIntersectionCone.surfacePairing`, `ArithIntersectionCone.surfacePairing_isSymm`,
     `ArithIntersectionCone.toArithSurfaceCone`,
     `ArithIntersectionCone.arakelovVol_eq_arakelovSurfaceVol`,
     `ArithIntersectionCone.posDegNef_eq_mixedPair_of_zariskiDecomp`,
     `ArithIntersectionCone.arakelovVol_eq_selfInter_of_zariskiDecomp`,
     `ArithIntersectionCone.hasDerivAt_arakelovVol_of_zariskiDecomp`.
2. **Toric Roof Calculus ↔ Chen First-Variation Differentiability**:
   - `toricRoofVol`, `toricPosDeg`, `toricRoofVol_eq_toricArakelovVol`,
     `hasDerivAt_toricRoofVol`, `hasDerivAt_toricRoofVol_of_bundle`.
3. **Model 1 — Non-Nef Big Bundle on $\mathbb{P}^1_{\mathbb{Z}}$ with Concave Green-Function
   Kink**:
   - `p1KinkNefPotential`, `p1KinkBump`, `p1KinkPotential`, `p1KinkAuxPotential`,
     `p1KinkPotential_add_aux`, `p1KinkNefBundle`, `p1KinkBundle`, `p1KinkAuxBundle`,
     `strictConcaveOn_p1KinkBump`, `not_isSemipositive_p1KinkBundle`,
     `isSemipositive_p1KinkNefBundle`, `isSemipositive_p1KinkAuxBundle`,
     `isSemipositiveEnvelope_p1KinkMetric`, `p1KinkBundle_globalRoof_eq`,
     `p1KinkAuxBundle_globalRoof`, `p1KinkBundle_toricArakelovVol`,
     `p1KinkAuxBundle_toricArithHeight`, `p1Kink_toricMixedInter`,
     `p1KinkCurvPairing`, `p1KinkNegSelfInter`, `p1KinkSelfInter`.
4. **Model 2 — Complete 2D Toric Roof Computation on $\mathbb{P}^2_{\mathbb{Z}}$**:
   - `p2Simplex`, `isCompact_p2Simplex`, `convex_p2Simplex`, `nonempty_p2Simplex`,
     `p2StandardPotential`, `p2StandardBundle`, `p2StandardBundle_globalRoof`,
     `p2StandardBundle_toricRoofVol_line`, `p2StandardBundle_toricArakelovVol`,
     `p2StandardBundle_toricPosDeg`, `p2StandardBundle_hasDerivAt_toricRoofVol`.
5. **Model 3 — Complete 2D Toric Roof Computation on the Hirzebruch Surface $\mathbb{F}_1$**:
   - `hirzebruchF1Polytope`, `strongDualOfVec`, `mem_hirzebruchF1Polytope_iff_delzantPolyhedron`,
     `isDelzant_hirzebruchF1Polytope`, `hirzebruchF1Potential`, `hirzebruchF1NonNefBundle`,
     `hirzebruchF1NonNefBundle_globalRoof`, `hirzebruchF1NonNefBundle_toricRoofVol_line`,
     `hirzebruchF1NonNefBundle_toricArakelovVol`, `hirzebruchF1NonNefBundle_toricPosDeg`,
     `hirzebruchF1NonNefBundle_hasDerivAt_toricRoofVol`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix

namespace PaperLib.AlgebraicGeometry.Arakelov

/-! ### Part 1: Moriwaki Arithmetic Surface Zariski Decomposition ↔ Chen Positive Intersection -/

section SurfaceZariskiBridge

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [AddCommGroup E] [Module ℝ E] in
private theorem vecCons_fin2_update_zero (a b c : E) :
    Function.update ![a, b] (0 : Fin 2) c = ![c, b] := by ext i; fin_cases i <;> simp

omit [AddCommGroup E] [Module ℝ E] in
private theorem vecCons_fin2_update_one (a b c : E) :
    Function.update ![a, b] (1 : Fin 2) c = ![a, c] := by ext i; fin_cases i <;> simp

/-- The bilinear intersection form `(x, y) ↦ S.inter ![x, y]` associated with a 2-dimensional
arithmetic intersection cone system `S : ArithIntersectionCone 2 E`. -/
def ArithIntersectionCone.surfacePairing (S : ArithIntersectionCone 2 E) :
    LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y ↦ S.inter ![x, y])
    (fun a b y ↦ by
      rw [← vecCons_fin2_update_zero a y (a + b), S.inter.map_update_add,
        vecCons_fin2_update_zero, vecCons_fin2_update_zero])
    (fun c a y ↦ by
      rw [← vecCons_fin2_update_zero a y (c • a), S.inter.map_update_smul,
        RingHom.id_apply, vecCons_fin2_update_zero])
    (fun x a b ↦ by
      rw [← vecCons_fin2_update_one x a (a + b), S.inter.map_update_add,
        vecCons_fin2_update_one, vecCons_fin2_update_one])
    (fun c x a ↦ by
      rw [← vecCons_fin2_update_one x a (c • a), S.inter.map_update_smul,
        RingHom.id_apply, vecCons_fin2_update_one])

/-- Evaluation formula for `ArithIntersectionCone.surfacePairing`. -/
@[simp]
theorem ArithIntersectionCone.surfacePairing_apply (S : ArithIntersectionCone 2 E) (x y : E) :
    S.surfacePairing x y = S.inter ![x, y] := by rfl

/-- Symmetry of the surface bilinear pairing induced by an `ArithIntersectionCone 2 E`. -/
theorem ArithIntersectionCone.surfacePairing_isSymm (S : ArithIntersectionCone 2 E) :
    S.surfacePairing.IsSymm := by
  refine ⟨fun x y ↦ ?_⟩; simp only [surfacePairing_apply]
  have hcomp : ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x, y] := by ext i; fin_cases i <;> simp
  rw [← hcomp, S.inter_symm]

/-- Self-intersection in dimension `2` agrees with the diagonal of `surfacePairing`. -/
theorem ArithIntersectionCone.selfInter_eq_surfacePairing (S : ArithIntersectionCone 2 E) (x : E) :
    S.selfInter x = S.surfacePairing x x := by
  rw [selfInter_apply, surfacePairing_apply]; congr 1; ext i; fin_cases i <;> rfl

/-- The mixed pairing `mixedPair x y` in dimension `2` agrees with `surfacePairing x y`. -/
theorem ArithIntersectionCone.mixedPair_eq_surfacePairing (S : ArithIntersectionCone 2 E)
    (x y : E) : S.mixedPair x y = S.surfacePairing x y := by
  rw [mixedPair_apply, S.surfacePairing_isSymm.eq x y, surfacePairing_apply]; congr 1
  have h0 : (⟨0, S.hd⟩ : Fin 2) = 0 := rfl
  ext i; fin_cases i <;> simp [h0]

/-- Promote a 2-dimensional `ArithIntersectionCone 2 E` with a salient effective cone to an
`ArithSurfaceCone S.surfacePairing`. -/
def ArithIntersectionCone.toArithSurfaceCone (S : ArithIntersectionCone 2 E)
    (hSal : ∀ x ∈ S.effCone, -x ∈ S.effCone → x = 0) :
    ArithSurfaceCone S.surfacePairing where
  effCone := S.effCone
  eff_antisymm := hSal
  nefCone := S.nefCone
  pairing_nef_eff_nonneg {P N} hP hN := by
    have hmono := S.inter_mono_slot ![P, 0] 1 N
      (fun j hj ↦ by fin_cases j <;> [simpa using hP; exact absurd rfl hj]) (by simpa using hN)
    rw [vecCons_fin2_update_one] at hmono
    have hzero : S.inter ![P, 0] = 0 := by rw [← S.surfacePairing_apply P 0, map_zero]
    rw [surfacePairing_apply]; linarith
  pairing_nef_self_nonneg {P} hP := by
    rw [surfacePairing_apply]
    exact S.inter_nef_nonneg ![P, P] fun i ↦ by fin_cases i <;> simpa using hP

/-- The effective cone of `S.toArithSurfaceCone hSal` is `S.effCone`. -/
@[simp]
theorem ArithIntersectionCone.toArithSurfaceCone_effCone (S : ArithIntersectionCone 2 E)
    (hSal : ∀ x ∈ S.effCone, -x ∈ S.effCone → x = 0) :
    (S.toArithSurfaceCone hSal).effCone = S.effCone := by rfl

/-- The nef cone of `S.toArithSurfaceCone hSal` is `S.nefCone`. -/
@[simp]
theorem ArithIntersectionCone.toArithSurfaceCone_nefCone (S : ArithIntersectionCone 2 E)
    (hSal : ∀ x ∈ S.effCone, -x ∈ S.effCone → x = 0) :
    (S.toArithSurfaceCone hSal).nefCone = S.nefCone := by rfl

/-- Exact equality of Chen's arithmetic volume `arakelovVol` and Moriwaki's arithmetic surface
volume `arakelovSurfaceVol`. -/
theorem ArithIntersectionCone.arakelovVol_eq_arakelovSurfaceVol (S : ArithIntersectionCone 2 E)
    (hSal : ∀ x ∈ S.effCone, -x ∈ S.effCone → x = 0) (L : E) :
    S.arakelovVol L = (S.toArithSurfaceCone hSal).arakelovSurfaceVol L := by
  rw [S.arakelovVol_eq_sSup, ArithSurfaceCone.arakelovSurfaceVol_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, toArithSurfaceCone_nefCone, ArithSurfaceCone.effLe_iff,
    toArithSurfaceCone_effCone, effLe_iff, selfInter_eq_surfacePairing]

/-- If `L = P + N` is a Moriwaki arithmetic Zariski decomposition, then the arithmetic volume of
`L` equals the self-intersection of its positive part `P`. -/
theorem ArithIntersectionCone.arakelovVol_eq_selfInter_of_zariskiDecomp
    (S : ArithIntersectionCone 2 E) (hSal : ∀ x ∈ S.effCone, -x ∈ S.effCone → x = 0)
    {L P N : E} (hD : (S.toArithSurfaceCone hSal).IsArithZariskiDecomp L P N) :
    S.arakelovVol L = S.selfInter P := by
  rw [S.arakelovVol_eq_arakelovSurfaceVol hSal,
    ArithSurfaceCone.arakelovSurfaceVol_eq_pairing_self_of_decomp S.surfacePairing_isSymm hD,
    S.selfInter_eq_surfacePairing]

/-- If `L = P + N` is a Moriwaki arithmetic Zariski decomposition and `M` is nef, then Chen's
positive intersection pairing `⟨L⟩ · M` equals the ordinary intersection `P · M`. -/
theorem ArithIntersectionCone.posDegNef_eq_mixedPair_of_zariskiDecomp
    (S : ArithIntersectionCone 2 E) (hSal : ∀ x ∈ S.effCone, -x ∈ S.effCone → x = 0)
    {L P N M : E} (hD : (S.toArithSurfaceCone hSal).IsArithZariskiDecomp L P N)
    (hM : M ∈ S.nefCone) :
    S.posDegNef L M = S.mixedPair P M := by
  have hP_nef : P ∈ S.nefCone := hD.nef_pos
  have hPL : S.EffLe P L := by
    simpa only [ArithSurfaceCone.effLe_iff, toArithSurfaceCone_effCone, effLe_iff] using
      hD.effLe_pos
  apply le_antisymm
  · rw [S.posDegNef_eq_sSup ((S.hasNefMinorant_iff L).mpr ⟨P, hP_nef, hPL⟩) hM]
    refine csSup_le ⟨_, P, hP_nef, hPL, rfl⟩ ?_; rintro _ ⟨Q, hQ, hQL, rfl⟩
    have hQP : S.EffLe Q P := by
      simpa only [ArithSurfaceCone.effLe_iff, toArithSurfaceCone_effCone, effLe_iff] using
        hD.maximal Q hQ (by
          simpa only [ArithSurfaceCone.effLe_iff, toArithSurfaceCone_effCone, effLe_iff] using hQL)
    exact S.mixedPair_mono_left hQ hP_nef hQP hM
  · exact S.mixedPair_le_posDegNef hP_nef hPL hM

/-- **Unifying Surface Zariski--Chen Differentiability Theorem**: under the Yuan--Siu inequality,
if a big divisor `L` admits a Moriwaki arithmetic Zariski decomposition `L = P + N`, then for
every direction `M : E`, the positive intersection product `⟨L⟩ · M` equals `⟨P, M⟩` and
`t ↦ vol̂(L + t • M)` is differentiable at `0` with derivative `2 ⟨P, M⟩`. -/
theorem ArithIntersectionCone.hasDerivAt_arakelovVol_of_zariskiDecomp
    (S : ArithIntersectionCone 2 E) (hSal : ∀ x ∈ S.effCone, -x ∈ S.effCone → x = 0)
    (hSiu : S.HasYuanSiu) {L P N : E} (hL : S.IsBig L)
    (hD : (S.toArithSurfaceCone hSal).IsArithZariskiDecomp L P N) (M : E) :
    S.posDeg L M = S.surfacePairing P M ∧
      HasDerivAt (fun t : ℝ ↦ S.arakelovVol (L + t • M)) (2 * S.surfacePairing P M) 0 := by
  have hposDeg : S.posDeg L M = S.surfacePairing P M := by
    rcases S.exists_nef_sub M with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
    rw [S.posDeg_sub_of_nef ((S.isBig_iff L).mp hL).1 hM₁ hM₂,
      S.posDegNef_eq_mixedPair_of_zariskiDecomp hSal hD hM₁,
      S.posDegNef_eq_mixedPair_of_zariskiDecomp hSal hD hM₂,
      S.mixedPair_eq_surfacePairing P M₁, S.mixedPair_eq_surfacePairing P M₂, map_sub]
  exact ⟨hposDeg, by simpa only [Nat.cast_ofNat, hposDeg] using S.hasDerivAt_arakelovVol hSiu hL M⟩

private theorem blownUpSurfaceCone_surfacePairing_eq :
    blownUpSurfaceCone.surfacePairing = blowupPairing :=
  LinearMap.ext₂ fun _ _ ↦ by
    rw [ArithIntersectionCone.surfacePairing_apply, blownUpSurfaceCone_inter,
      blownUpSurfaceInter_apply, blowupPairing_apply]; rfl

private theorem blownUpSurfaceCone_salient :
    ∀ x ∈ blownUpSurfaceCone.effCone, -x ∈ blownUpSurfaceCone.effCone → x = 0 := by
  rintro ⟨r, h, v⟩ hpos hneg
  rw [blownUpSurfaceCone_effCone, mem_blownUpSurfaceEffCone] at hpos hneg
  simp only [Prod.neg_mk] at hneg
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
    linarith [hpos.1, hpos.2.1, hpos.2.2, hneg.1, hneg.2.1, hneg.2.2]

private theorem blownUpSurfaceCone_isBig_witness :
    blownUpSurfaceCone.IsBig ((2 : ℝ), (2 : ℝ), (1 : ℝ)) := by
  rw [ArithIntersectionCone.isBig_iff, ArithIntersectionCone.hasNefMinorant_iff]
  refine ⟨⟨(2, 2, 0), by rw [blownUpSurfaceCone_nefCone, mem_blownUpSurfaceNefCone]; norm_num,
    by rw [ArithIntersectionCone.effLe_iff, blownUpSurfaceCone_effCone, mem_blownUpSurfaceEffCone]
       simp only [Prod.mk_sub_mk]; norm_num⟩, ?_⟩
  rintro ⟨r, h, v⟩ hM; rw [blownUpSurfaceCone_nefCone, mem_blownUpSurfaceNefCone] at hM
  refine ⟨max 1 (max r h), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  rw [ArithIntersectionCone.effLe_iff, blownUpSurfaceCone_effCone, mem_blownUpSurfaceEffCone]
  have hc1 : (1 : ℝ) ≤ max 1 (max r h) := le_max_left _ _
  have hcr : r ≤ max 1 (max r h) := le_trans (le_max_left r h) (le_max_right _ _)
  have hch : h ≤ max 1 (max r h) := le_trans (le_max_right r h) (le_max_right _ _)
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
  exact ⟨by linarith, by linarith, by linarith [hM.2.2.1]⟩

/-- Concrete unification witness on the blown-up arithmetic surface `blownUpSurfaceCone`:
for `L = (2, 2, 1)` with nontrivial Zariski decomposition `P = (2, 2, 0)` and `N = (0, 0, 1) ≠ 0`,
we have `vol̂(L) = 8`, `⟨L⟩ · M = ⟨P, M⟩`, and
`d/dt|_{t=0} vol̂(L + t • M) = 2 ⟨P, M⟩` for every direction `M : ℝ × ℝ × ℝ`. -/
private theorem blownUpSurfaceCone_pos_zariski_deriv_witness (M : ℝ × ℝ × ℝ) :
    blownUpSurfaceCone.arakelovVol (2, 2, 1) = 8 ∧
      blownUpSurfaceCone.posDeg (2, 2, 1) M = blowupPairing (2, 2, 0) M ∧
      HasDerivAt (fun t : ℝ ↦ blownUpSurfaceCone.arakelovVol ((2, 2, 1) + t • M))
        (2 * blowupPairing (2, 2, 0) M) 0 := by
  have hLeff : ((2 : ℝ), (2 : ℝ), (1 : ℝ)) ∈ blowupArithSurfaceCone.effCone := by
    simp only [blowupArithSurfaceCone_effCone, mem_blowupEffCone]; norm_num
  have hpos : blowupZariskiPos (2, 2, 1) = (2, 2, 0) := by
    simp only [blowupZariskiPos_apply]; ext <;> dsimp only <;> norm_num
  have hneg : blowupZariskiNeg (2, 2, 1) = (0, 0, 1) := by
    rw [blowupZariskiNeg_apply, hpos]; simp only [Prod.mk_sub_mk]; ext <;> dsimp only <;> norm_num
  have hD_orig : blowupArithSurfaceCone.IsArithZariskiDecomp (2, 2, 1) (2, 2, 0) (0, 0, 1) := by
    simpa only [hpos, hneg] using blowup_isArithZariskiDecomp hLeff
  have hnef : ∀ x, x ∈ (blownUpSurfaceCone.toArithSurfaceCone blownUpSurfaceCone_salient).nefCone ↔
      x ∈ blowupArithSurfaceCone.nefCone := fun x ↦ by
    rw [ArithIntersectionCone.toArithSurfaceCone_nefCone, blownUpSurfaceCone_nefCone,
      mem_blownUpSurfaceNefCone, blowupArithSurfaceCone_nefCone, mem_blowupNefCone]
  have heff : ∀ x, x ∈ (blownUpSurfaceCone.toArithSurfaceCone blownUpSurfaceCone_salient).effCone ↔
      x ∈ blowupArithSurfaceCone.effCone := fun x ↦ by
    rw [ArithIntersectionCone.toArithSurfaceCone_effCone, blownUpSurfaceCone_effCone,
      mem_blownUpSurfaceEffCone, blowupArithSurfaceCone_effCone, mem_blowupEffCone]
  have hD : (blownUpSurfaceCone.toArithSurfaceCone blownUpSurfaceCone_salient).IsArithZariskiDecomp
      (2, 2, 1) (2, 2, 0) (0, 0, 1) :=
    ⟨hD_orig.add_eq, (hnef _).mpr hD_orig.nef_pos, (heff _).mpr hD_orig.eff_neg,
      by rw [blownUpSurfaceCone_surfacePairing_eq]; exact hD_orig.orth, fun Q hQ hQL ↦ by
        rw [ArithSurfaceCone.effLe_iff] at hQL ⊢
        exact (heff _).mpr ((ArithSurfaceCone.effLe_iff _ _ _).mp (hD_orig.maximal Q
          ((hnef Q).mp hQ) ((ArithSurfaceCone.effLe_iff _ _ _).mpr ((heff _).mp hQL))))⟩
  have hvol : blownUpSurfaceCone.arakelovVol (2, 2, 1) = 8 := by
    rw [blownUpSurfaceCone.arakelovVol_eq_selfInter_of_zariskiDecomp blownUpSurfaceCone_salient hD,
      blownUpSurfaceCone.selfInter_eq_surfacePairing, blownUpSurfaceCone_surfacePairing_eq,
      blowupPairing_apply]; norm_num
  have hbrid := blownUpSurfaceCone.hasDerivAt_arakelovVol_of_zariskiDecomp
    blownUpSurfaceCone_salient hasYuanSiu_blownUpSurfaceCone blownUpSurfaceCone_isBig_witness hD M
  rw [blownUpSurfaceCone_surfacePairing_eq] at hbrid; exact ⟨hvol, hbrid.1, hbrid.2⟩

end SurfaceZariskiBridge

/-! ### Part 2: General Toric Roof Calculus ↔ Chen First-Variation Differentiability -/

section ToricRoofCalculus

/-- The toric roof volume `(n + 1)! ∫_Δ max(ϑ(u), 0) du` of a roof function `ϑ` on `Δ ⊆ ℝⁿ`. -/
noncomputable def toricRoofVol (n : ℕ) (Δ : Set (Fin n → ℝ)) (ϑ : (Fin n → ℝ) → ℝ) : ℝ :=
  ((n + 1).factorial : ℝ) * ∫ u in Δ, max (ϑ u) 0

/-- Definitional equation for `toricRoofVol`. -/
theorem toricRoofVol_def (n : ℕ) (Δ : Set (Fin n → ℝ)) (ϑ : (Fin n → ℝ) → ℝ) :
    toricRoofVol n Δ ϑ = ((n + 1).factorial : ℝ) * ∫ u in Δ, max (ϑ u) 0 := by rfl

/-- The toric positive intersection pairing `n! ∫_{Δ ∩ {ϑ > 0}} η(u) du` of a roof function `ϑ`
with a perturbation `η` on `Δ ⊆ ℝⁿ`. -/
noncomputable def toricPosDeg (n : ℕ) (Δ : Set (Fin n → ℝ)) (ϑ η : (Fin n → ℝ) → ℝ) : ℝ :=
  (n.factorial : ℝ) * ∫ u in Δ ∩ {u | 0 < ϑ u}, η u

/-- Definitional equation for `toricPosDeg`. -/
theorem toricPosDeg_def (n : ℕ) (Δ : Set (Fin n → ℝ)) (ϑ η : (Fin n → ℝ) → ℝ) :
    toricPosDeg n Δ ϑ η = (n.factorial : ℝ) * ∫ u in Δ ∩ {u | 0 < ϑ u}, η u := by rfl

/-- Exact agreement between `toricRoofVol` and `AdelicToricLineBundle.toricArakelovVol`. -/
theorem toricRoofVol_eq_toricArakelovVol {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) :
    toricRoofVol n L.polytope L.globalRoof = L.toricArakelovVol := by rfl

private theorem abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]; rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self]; exact ⟨neg_nonpos.mpr (abs_nonneg _),
    abs_nonneg _⟩
  · rw [max_eq_right ha, max_eq_left hb, zero_sub]
    constructor <;> linarith [neg_le_abs (a - b), le_abs_self (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, sub_zero]
    constructor <;> linarith [neg_le_abs (a - b), le_abs_self (a - b)]
  · rw [max_eq_left ha, max_eq_left hb]; exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩

private theorem tendsto_posPart_diffQuot {a b : ℝ} (ha : a ≠ 0) :
    Tendsto (fun t : ℝ ↦ (max (a + t * b) 0 - max a 0) / t) (𝓝[≠] 0)
      (𝓝 (if 0 < a then b else 0)) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
    have hδ : 0 < (-a) / (|b| + 1) := div_pos (neg_pos.mpr hneg) (by positivity)
    have hopen : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < (-a) / (|b| + 1) :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hδ))
    refine tendsto_const_nhds.congr' (hopen.mono fun t ht ↦ ?_)
    have htb : |t * b| < -a := by
      rw [abs_mul]; calc |t| * |b| ≤ |t| * (|b| + 1) := by gcongr; linarith
        _ < ((-a) / (|b| + 1)) * (|b| + 1) := mul_lt_mul_of_pos_right ht (by positivity)
        _ = -a := div_mul_cancel₀ _ (by positivity)
    dsimp only; rw [max_eq_right (by linarith [(abs_lt.mp htb).2]), max_eq_right hneg.le,
      sub_self, zero_div]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    have hδ : 0 < a / (|b| + 1) := div_pos hpos (by positivity)
    have hopen : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < a / (|b| + 1) :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hδ))
    refine tendsto_const_nhds.congr'
      ((Filter.Eventually.and self_mem_nhdsWithin hopen).mono fun t ⟨ht0, ht⟩ ↦ ?_)
    have htb : |t * b| < a := by
      rw [abs_mul]; calc |t| * |b| ≤ |t| * (|b| + 1) := by gcongr; linarith
        _ < (a / (|b| + 1)) * (|b| + 1) := mul_lt_mul_of_pos_right ht (by positivity)
        _ = a := div_mul_cancel₀ _ (by positivity)
    dsimp only; rw [max_eq_left (by linarith [(abs_lt.mp htb).1]), max_eq_left hpos.le,
      add_sub_cancel_left, mul_div_cancel_left₀ b ht0]

/-- **Toric First-Variation Differentiability Theorem (Chen's Formula in Toric Roof Calculus)**:
if `Δ ⊆ ℝⁿ` is measurable, `ϑ` is a.e. strongly measurable on `Δ` with integrable positive part
`max (ϑ ·) 0` and measure-zero vanishing locus `volume (Δ ∩ {ϑ = 0}) = 0`, and `η` is integrable
on `Δ`, then `t ↦ toricRoofVol n Δ (ϑ + t • η)` is differentiable at `0` with derivative
`(n + 1) * toricPosDeg n Δ ϑ η`. -/
theorem hasDerivAt_toricRoofVol {n : ℕ} {Δ : Set (Fin n → ℝ)} {ϑ η : (Fin n → ℝ) → ℝ}
    (hΔ : MeasurableSet Δ) (hϑ : AEStronglyMeasurable ϑ (volume.restrict Δ))
    (hϑ_pos : IntegrableOn (fun u ↦ max (ϑ u) 0) Δ volume)
    (hη : IntegrableOn η Δ volume) (hzero : volume (Δ ∩ {u | ϑ u = 0}) = 0) :
    HasDerivAt (fun t : ℝ ↦ toricRoofVol n Δ (fun u ↦ ϑ u + t * η u))
      ((n + 1 : ℝ) * toricPosDeg n Δ ϑ η) 0 := by
  let μ : Measure (Fin n → ℝ) := volume.restrict Δ
  let F : ℝ → (Fin n → ℝ) → ℝ := fun t u ↦ (max (ϑ u + t * η u) 0 - max (ϑ u) 0) / t
  let g : (Fin n → ℝ) → ℝ := fun u ↦ if 0 < ϑ u then η u else 0
  have hF_meas : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.of_forall fun t ↦ by
      rw [show F t = fun u ↦ (max (ϑ u + t * η u) 0 - max (ϑ u) 0) * t⁻¹ by
        ext u; simp [F, div_eq_mul_inv]]
      exact (((hϑ.add (hη.aestronglyMeasurable.const_mul t)).sup aestronglyMeasurable_const).sub
        (hϑ.sup aestronglyMeasurable_const)).mul_const t⁻¹
  have h_bound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ u ∂μ, ‖F t u‖ ≤ ‖η u‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht0
    refine Filter.Eventually.of_forall fun u ↦ ?_
    simp only [F, Real.norm_eq_abs, abs_div]
    have hlip := abs_max_zero_sub_max_zero_le (ϑ u + t * η u) (ϑ u)
    rw [add_sub_cancel_left, abs_mul] at hlip
    calc |max (ϑ u + t * η u) 0 - max (ϑ u) 0| / |t|
        ≤ (|t| * |η u|) / |t| := div_le_div_of_nonneg_right hlip (abs_nonneg t)
      _ = |η u| := mul_div_cancel_left₀ _ (abs_ne_zero.mpr ht0)
  have h_ae_ne : ∀ᵐ u ∂μ, ϑ u ≠ 0 := by
    rw [ae_iff, Measure.restrict_apply' hΔ]; simpa [Set.inter_comm] using hzero
  have htend_int : Tendsto (fun t : ℝ ↦ ∫ u, F t u ∂μ) (𝓝[≠] 0) (𝓝 (∫ u, g u ∂μ)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖η u‖)
      hF_meas h_bound hη.norm (h_ae_ne.mono fun u hu ↦ tendsto_posPart_diffQuot hu)
  let ϑ₀ : (Fin n → ℝ) → ℝ := hϑ.mk ϑ
  have hϑ_ae : ϑ =ᵐ[μ] ϑ₀ := hϑ.ae_eq_mk
  have hpos₀_meas : MeasurableSet {u | 0 < ϑ₀ u} :=
    measurableSet_Ioi.preimage hϑ.stronglyMeasurable_mk.measurable
  have hdiff_null : volume ({u | ϑ u ≠ ϑ₀ u} ∩ Δ) = 0 := by
    have h := hϑ_ae; rwa [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hΔ] at h
  have hset_ae : (Δ ∩ {u | 0 < ϑ u} : Set (Fin n → ℝ)) =ᵐ[volume] Δ ∩ {u | 0 < ϑ₀ u} := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun u hu ↦ ?_) hdiff_null,
      measure_mono_null (fun u hu ↦ ?_) hdiff_null⟩
    · exact ⟨fun heq ↦ hu.2 ⟨hu.1.1, by change 0 < ϑ₀ u; rw [← heq]; exact hu.1.2⟩, hu.1.1⟩
    · exact ⟨fun heq ↦ hu.2 ⟨hu.1.1, by change 0 < ϑ u; rw [heq]; exact hu.1.2⟩, hu.1.1⟩
  have hg_int : ∫ u, g u ∂μ = ∫ u in Δ ∩ {u | 0 < ϑ u}, η u := by
    have hgae : g =ᵐ[μ] Set.indicator {u | 0 < ϑ₀ u} η :=
      hϑ_ae.mono fun u hu ↦ by simp [g, Set.indicator, hu]
    rw [integral_congr_ae hgae, MeasureTheory.integral_indicator hpos₀_meas,
      Measure.restrict_restrict hpos₀_meas, Set.inter_comm,
      MeasureTheory.setIntegral_congr_set hset_ae.symm]
  have hInt_pert : ∀ t : ℝ, Integrable (fun u ↦ max (ϑ u + t * η u) 0) μ := fun t ↦ by
    have hdiff_int : Integrable (fun u ↦ max (ϑ u + t * η u) 0 - max (ϑ u) 0) μ :=
      Integrable.mono' (hη.norm.const_mul |t|)
        (((hϑ.add (hη.aestronglyMeasurable.const_mul t)).sup aestronglyMeasurable_const).sub
          (hϑ.sup aestronglyMeasurable_const))
        (Filter.Eventually.of_forall fun u ↦ by
          simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_mul] using
            abs_max_zero_sub_max_zero_le (ϑ u + t * η u) (ϑ u))
    convert hdiff_int.add hϑ_pos using 1; ext u; simp
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      t⁻¹ * (toricRoofVol n Δ (fun u ↦ ϑ u + t * η u) - toricRoofVol n Δ ϑ) =
        ((n + 1).factorial : ℝ) * ∫ u, F t u ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht0
    simp only [toricRoofVol_def, F]; rw [integral_div, integral_sub (hInt_pert t) hϑ_pos]
    change t⁻¹ * (((n + 1).factorial : ℝ) * (∫ u, max (ϑ u + t * η u) 0 ∂μ) -
        ((n + 1).factorial : ℝ) * (∫ u, max (ϑ u) 0 ∂μ)) =
      ((n + 1).factorial : ℝ) * ((∫ u, max (ϑ u + t * η u) 0 ∂μ - ∫ u, max (ϑ u) 0 ∂μ) / t)
    field_simp [ht0]
  rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [zero_add, zero_mul, add_zero, smul_eq_mul]
  rw [show (n + 1 : ℝ) * toricPosDeg n Δ ϑ η = ((n + 1).factorial : ℝ) * ∫ u, g u ∂μ by
    rw [hg_int, toricPosDeg_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring]
  exact (htend_int.const_mul ((n + 1).factorial : ℝ)).congr' (hslope_eq.mono fun _ h ↦ h.symm)

/-- Specialization of `hasDerivAt_toricRoofVol` to any adelic toric line bundle `L`. -/
theorem hasDerivAt_toricRoofVol_of_bundle {n : ℕ} {Place : Type*}
    (L : AdelicToricLineBundle n Place) {η : (Fin n → ℝ) → ℝ}
    (hϑ : AEStronglyMeasurable L.globalRoof (volume.restrict L.polytope))
    (hη : IntegrableOn η L.polytope volume)
    (hzero : volume (L.polytope ∩ {u | L.globalRoof u = 0}) = 0) :
    HasDerivAt (fun t : ℝ ↦ toricRoofVol n L.polytope (fun u ↦ L.globalRoof u + t * η u))
      ((n + 1 : ℝ) * toricPosDeg n L.polytope L.globalRoof η) 0 := by
  obtain ⟨M, hM⟩ := L.globalRoof_bounded
  refine hasDerivAt_toricRoofVol L.isCompact_polytope.measurableSet hϑ ?_ hη hzero
  refine Integrable.mono' (integrableOn_const (C := max M 0)
    (hs := L.isCompact_polytope.measure_lt_top.ne)) (hϑ.sup aestronglyMeasurable_const) ?_
  filter_upwards [ae_restrict_mem L.isCompact_polytope.measurableSet] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le_max_right 0 ((le_abs_self _).trans (hM u hu))

end ToricRoofCalculus

/-! ### Shared Polynomial and 2D Lebesgue Fubini Helpers -/

section IntegrationHelpers

private theorem integral_poly2 (a b c₀ c₁ c₂ : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume a b :=
    (continuous_id.intervalIntegrable a b).const_mul c₁
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume a b :=
    ((continuous_pow 2).intervalIntegrable a b).const_mul c₂
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    show ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 from integral_id, integral_pow]
  simp only [smul_eq_mul]; ring

private theorem setIntegral_fin2_region {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg : ∀ y ∈ Set.Icc a b, g₁ y ≤ g₂ y)
    {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    ∫ u in {u : Fin 2 → ℝ | a ≤ u 1 ∧ u 1 ≤ b ∧ g₁ (u 1) ≤ u 0 ∧ u 0 ≤ g₂ (u 1)}, f u =
      ∫ y in a..b, ∫ x in (g₁ y)..(g₂ y), f ![x, y] := by
  let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 ≤ b ∧ g₁ p.2 ≤ p.1 ∧ p.1 ≤ g₂ p.2}
  let S : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | a ≤ u 1 ∧ u 1 ≤ b ∧ g₁ (u 1) ≤ u 0 ∧ u 0 ≤ g₂ (u 1)}
  have hR_closed : IsClosed R :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le (hg₁.comp continuous_snd) continuous_fst).inter
          (isClosed_le continuous_fst (hg₂.comp continuous_snd))))
  have hR_compact : IsCompact R := by
    obtain ⟨m₁, -, hm₁⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hg₁.continuousOn
    obtain ⟨m₂, -, hm₂⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hg₂.continuousOn
    refine Metric.isCompact_of_isClosed_isBounded hR_closed
      ((isCompact_Icc.prod isCompact_Icc (s := Set.Icc (g₁ m₁) (g₂ m₂))
        (t := Set.Icc a b)).isBounded.subset fun ⟨x, y⟩ ⟨hy1, hy2, hx1, hx2⟩ ↦
        ⟨⟨(hm₁ ⟨hy1, hy2⟩).trans hx1, hx2.trans (hm₂ ⟨hy1, hy2⟩)⟩, ⟨hy1, hy2⟩⟩)
  let φ : ℝ × ℝ → ℝ := fun p ↦ f ![p.1, p.2]
  have hφ_cont : Continuous φ :=
    hf.comp (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hpre : ∫ u in S, f u = ∫ p in R, φ p := by
    have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding φ R
    rw [← hmp, show (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' R = S by ext u; rfl]
    refine setIntegral_congr_fun (MeasurableEquiv.finTwoArrow.measurable hR_closed.measurableSet)
      fun u _ ↦ ?_; change f u = f ![u 0, u 1]; congr 1; ext i; fin_cases i <;> rfl
  have hind_int : Integrable (R.indicator φ) (volume.prod volume) :=
    (hφ_cont.continuousOn.integrableOn_compact hR_compact).integrable_indicator
      hR_closed.measurableSet
  rw [hpre, ← MeasureTheory.integral_indicator hR_closed.measurableSet,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_symm _ hind_int]
  have houter : ∫ y : ℝ, (∫ x : ℝ, R.indicator φ (x, y)) =
      ∫ y in Set.Icc a b, ∫ x in (g₁ y)..(g₂ y), f ![x, y] := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    by_cases hy : y ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le (hg y hy),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
      by_cases hx : x ∈ Set.Icc (g₁ y) (g₂ y)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (⟨hy.1, hy.2, hx.1, hx.2⟩ : (x, y) ∈ R)]
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (fun h : (x, y) ∈ R ↦ hx ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [Set.indicator_of_notMem hy]
      simp [fun x ↦ Set.indicator_of_notMem (fun h : (x, y) ∈ R ↦ hy ⟨h.1, h.2.1⟩) φ]
  rw [houter, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private def mkUnitBundle {n : ℕ} {Δ : Set (Fin n → ℝ)} (hc : IsCompact Δ) (hconv : Convex ℝ Δ)
    (hne : Δ.Nonempty) (m : ToricLocalMetric Δ) : AdelicToricLineBundle n Unit where
  polytope := Δ
  isCompact_polytope := hc
  convex_polytope := hconv
  nonempty_polytope := hne
  weight := fun _ ↦ 1
  weight_pos := fun _ ↦ zero_lt_one
  activePlaces := {()}
  localMetric := fun _ ↦ m
  canonical_outside v hv := (hv (Finset.mem_singleton.mpr (Subsingleton.elim v ()))).elim

end IntegrationHelpers

/-! ### Part 3: Witness 1 — Non-Nef Big Line Bundle on `ℙ¹_ℤ` with Concave Green-Function Kink -/

section P1KinkWitness

open scoped Pointwise

/-- Piecewise-affine concave nef potential on `ℝ` associated to `intervalPolytope 2`
($\mathcal{O}_{\mathbb{P}^1_{\mathbb{Z}}}(2)$): `ψ_P(t) = min(2t + 1, t, 1) - 2`. -/
def p1KinkNefPotential (x : Fin 1 → ℝ) : ℝ := min (2 * x 0 + 1) (min (x 0) 1) - 2

/-- Definitional evaluation formula for `p1KinkNefPotential`. -/
@[simp]
theorem p1KinkNefPotential_apply (x : Fin 1 → ℝ) :
    p1KinkNefPotential x = min (2 * x 0 + 1) (min (x 0) 1) - 2 := by rfl

/-- Strictly concave Archimedean Green-function bump supported on `[-1, 1]`:
`η(t) = (1/2) max(0, 1 - t²)`. -/
noncomputable def p1KinkBump (x : Fin 1 → ℝ) : ℝ := (1 / 2 : ℝ) * max 0 (1 - (x 0) ^ 2)

/-- Definitional evaluation formula for `p1KinkBump`. -/
@[simp]
theorem p1KinkBump_apply (x : Fin 1 → ℝ) :
    p1KinkBump x = (1 / 2 : ℝ) * max 0 (1 - (x 0) ^ 2) := by rfl

/-- Non-semipositive local potential `ψ_L = ψ_P - η` obtained by subtracting the strictly concave
Green-function kink from `p1KinkNefPotential`. -/
noncomputable def p1KinkPotential (x : Fin 1 → ℝ) : ℝ := p1KinkNefPotential x - p1KinkBump x

/-- Definitional evaluation formula for `p1KinkPotential`. -/
@[simp]
theorem p1KinkPotential_apply (x : Fin 1 → ℝ) :
    p1KinkPotential x = p1KinkNefPotential x - p1KinkBump x := by rfl

/-- Globally $C^1$-concave auxiliary potential `ψ_Q = ψ_P + η`, realizing $\overline{L}$ as the
difference $2\overline{P} - \overline{Q}$ of two arithmetically semipositive bundles. -/
noncomputable def p1KinkAuxPotential (x : Fin 1 → ℝ) : ℝ := p1KinkNefPotential x + p1KinkBump x

/-- Definitional evaluation formula for `p1KinkAuxPotential`. -/
@[simp]
theorem p1KinkAuxPotential_apply (x : Fin 1 → ℝ) :
    p1KinkAuxPotential x = p1KinkNefPotential x + p1KinkBump x := by rfl

/-- Exact pointwise decomposition $\psi_{\overline{L}} + \psi_{\overline{Q}} =
2\psi_{\overline{P}}$, encoding $\overline{L} = 2\overline{P} - \overline{Q}$ and
$\overline{N} = \overline{L} - \overline{P} = \overline{P} - \overline{Q}$. -/
theorem p1KinkPotential_add_aux (x : Fin 1 → ℝ) :
    p1KinkPotential x + p1KinkAuxPotential x = 2 * p1KinkNefPotential x := by
  simp only [p1KinkPotential_apply, p1KinkAuxPotential_apply]; ring

private theorem isCompact_interval (a : ℝ) : IsCompact (intervalPolytope a) :=
  (Homeomorph.funUnique (Fin 1) ℝ).isClosedEmbedding.isCompact_preimage isCompact_Icc

private theorem convex_interval (a : ℝ) : Convex ℝ (intervalPolytope a) :=
  fun _ hu _ hv _ _ hc hd hcd ↦ convex_Icc 0 a hu hv hc hd hcd

private theorem nonempty_interval {a : ℝ} (ha : 0 ≤ a) : (intervalPolytope a).Nonempty :=
  ⟨0, ⟨le_rfl, ha⟩⟩

private theorem intervalPolytope_two_add_two :
    intervalPolytope 2 + intervalPolytope 2 = intervalPolytope 4 := by
  ext u; rw [Set.mem_add]
  refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨by rw [← h, Pi.add_apply]; linarith [ha.1, hb.1],
      by rw [← h, Pi.add_apply]; linarith [ha.2, hb.2]⟩,
    fun hu ↦ ⟨fun _ ↦ u 0 / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun _ ↦ u 0 / 2,
      ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ext i; rw [Fin.eq_zero i]; simp⟩⟩

private theorem polytopeSupportFn_interval2 (x : Fin 1 → ℝ) :
    polytopeSupportFn (intervalPolytope 2) x = min 0 (2 * x 0) := by
  apply le_antisymm
  · have h0 := polytopeSupportFn_le (isCompact_interval 2) x (u := 0) ⟨le_rfl, by norm_num⟩
    have h2 := polytopeSupportFn_le (isCompact_interval 2) x (u := fun _ ↦ 2) ⟨by norm_num, le_rfl⟩
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.zero_apply, zero_mul] at h0 h2
    exact le_min h0 h2
  · obtain ⟨u, hu, hux⟩ := exists_polytopeSupportFn_eq (isCompact_interval 2)
      (nonempty_interval (by norm_num)) x
    rw [← hux]; simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rcases le_total 0 (x 0) with hx | hx
    · rw [min_eq_left (by linarith)]; exact mul_nonneg hu.1 hx
    · rw [min_eq_right (by linarith)]; nlinarith [hu.1, hu.2]

private theorem p1KinkBump_bounds (x : Fin 1 → ℝ) : 0 ≤ p1KinkBump x ∧ p1KinkBump x ≤ 1 / 2 := by
  rw [p1KinkBump_apply]
  exact ⟨mul_nonneg (by norm_num) (le_max_left _ _), by
    have : max 0 (1 - (x 0) ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg (x 0)])
    linarith⟩

private theorem p1KinkNefPotential_cases (x : Fin 1 → ℝ) :
    (x 0 ≤ -1 → p1KinkNefPotential x = 2 * x 0 - 1) ∧
    (-1 ≤ x 0 → x 0 ≤ 1 → p1KinkNefPotential x = x 0 - 2) ∧
    (1 ≤ x 0 → p1KinkNefPotential x = -1) := by
  refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h ↦ ?_⟩ <;> simp only [p1KinkNefPotential_apply]
  · rw [min_eq_left (le_min (by linarith) (by linarith))]; ring
  · rw [min_eq_left h2, min_eq_right (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]; norm_num

private theorem p1KinkAuxPotential_cases (x : Fin 1 → ℝ) :
    (x 0 ≤ -1 → p1KinkAuxPotential x = 2 * x 0 - 1) ∧
    (-1 ≤ x 0 → x 0 ≤ 1 → p1KinkAuxPotential x = -(x 0) ^ 2 / 2 + x 0 - 3 / 2) ∧
    (1 ≤ x 0 → p1KinkAuxPotential x = -1) := by
  have hc := p1KinkNefPotential_cases x
  refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [p1KinkAuxPotential_apply, p1KinkBump_apply]
  · rw [hc.1 h, max_eq_left (by nlinarith)]; ring
  · rw [hc.2.1 h1 h2, max_eq_right (by nlinarith)]; ring
  · rw [hc.2.2 h, max_eq_left (by nlinarith)]; ring

private theorem p1KinkNefPotential_bounded :
    ∃ C : ℝ, ∀ x : Fin 1 → ℝ,
      |p1KinkNefPotential x - polytopeSupportFn (intervalPolytope 2) x| ≤ C := by
  refine ⟨2, fun x ↦ ?_⟩
  rw [polytopeSupportFn_interval2, abs_le]; have hc := p1KinkNefPotential_cases x
  rcases le_total (x 0) (-1) with h1 | h1
  · rw [hc.1 h1, min_eq_right (by linarith)]; constructor <;> linarith
  · rcases le_total (x 0) 1 with h2 | h2
    · rw [hc.2.1 h1 h2]
      rcases le_total (x 0) 0 with h0 | h0
      · rw [min_eq_right (by linarith)]; constructor <;> linarith
      · rw [min_eq_left (by linarith)]; constructor <;> linarith
    · rw [hc.2.2 h2, min_eq_left (by linarith)]; constructor <;> linarith

private theorem p1KinkPotential_bounded_shift (s : ℝ) (hs : |s| = 1) :
    ∃ C : ℝ, ∀ x : Fin 1 → ℝ,
      |(p1KinkNefPotential x + s * p1KinkBump x) - polytopeSupportFn (intervalPolytope 2) x| ≤
        C := by
  obtain ⟨C, hC⟩ := p1KinkNefPotential_bounded; refine ⟨C + 1 / 2, fun x ↦ ?_⟩
  obtain ⟨hb0, hb1⟩ := p1KinkBump_bounds x
  have htri := abs_add_le (p1KinkNefPotential x - polytopeSupportFn (intervalPolytope 2) x)
    (s * p1KinkBump x)
  rw [show p1KinkNefPotential x + s * p1KinkBump x - polytopeSupportFn (intervalPolytope 2) x =
    (p1KinkNefPotential x - polytopeSupportFn (intervalPolytope 2) x) + s * p1KinkBump x by ring]
  rw [abs_mul, hs, one_mul, abs_of_nonneg hb0] at htri; linarith [hC x]

/-- Local nef toric metric on `intervalPolytope 2` with potential `p1KinkNefPotential`. -/
def p1KinkNefMetric : ToricLocalMetric (intervalPolytope 2) :=
  ⟨p1KinkNefPotential, p1KinkNefPotential_bounded⟩

/-- Non-semipositive local toric metric on `intervalPolytope 2` with potential `p1KinkPotential`. -/
noncomputable def p1KinkMetric : ToricLocalMetric (intervalPolytope 2) :=
  ⟨p1KinkPotential, by simpa [p1KinkPotential_apply, sub_eq_add_neg] using
    p1KinkPotential_bounded_shift (-1) (by norm_num)⟩

/-- Globally concave auxiliary local toric metric on `intervalPolytope 2` with potential
`p1KinkAuxPotential`. -/
noncomputable def p1KinkAuxMetric : ToricLocalMetric (intervalPolytope 2) :=
  ⟨p1KinkAuxPotential, by simpa [p1KinkAuxPotential_apply] using
    p1KinkPotential_bounded_shift 1 (by norm_num)⟩

/-- The nef adelic toric line bundle $\overline{P}$ on $\mathbb{P}^1_{\mathbb{Z}}$ associated
with `p1KinkNefMetric`. -/
def p1KinkNefBundle : AdelicToricLineBundle 1 Unit :=
  mkUnitBundle (isCompact_interval 2) (convex_interval 2) (nonempty_interval (by norm_num))
    p1KinkNefMetric

/-- The non-nef big adelic toric line bundle $\overline{L}$ on $\mathbb{P}^1_{\mathbb{Z}}$
obtained from `p1KinkNefBundle` by introducing the strictly concave Green-function kink. -/
noncomputable def p1KinkBundle : AdelicToricLineBundle 1 Unit :=
  mkUnitBundle (isCompact_interval 2) (convex_interval 2) (nonempty_interval (by norm_num))
    p1KinkMetric

/-- The arithmetically semipositive auxiliary adelic toric line bundle $\overline{Q}$ on
$\mathbb{P}^1_{\mathbb{Z}}$ associated with `p1KinkAuxMetric`, satisfying
$\overline{L} + \overline{Q} = 2\overline{P}$. -/
noncomputable def p1KinkAuxBundle : AdelicToricLineBundle 1 Unit :=
  mkUnitBundle (isCompact_interval 2) (convex_interval 2) (nonempty_interval (by norm_num))
    p1KinkAuxMetric

/-- The Green-function kink profile `t ↦ (1/2) (1 - t²)` is strictly concave on `[-1, 1]` and
attains `1 / 2` at `0`. -/
theorem strictConcaveOn_p1KinkBump :
    StrictConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (fun t ↦ (1 / 2 : ℝ) * (1 - t ^ 2)) ∧
      p1KinkBump ![0] = 1 / 2 := by
  refine ⟨⟨convex_Icc (-1) 1, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩, by simp⟩
  simp only [smul_eq_mul]
  have hdiff : (1 / 2 : ℝ) * (1 - (a * x + b * y) ^ 2) -
      (a * ((1 / 2 : ℝ) * (1 - x ^ 2)) + b * ((1 / 2 : ℝ) * (1 - y ^ 2))) =
      (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by rw [show b = 1 - a by linarith]; ring
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  linarith [show 0 < (1 / 2 : ℝ) * a * b * (x - y) ^ 2 by positivity]

/-- The bundle `p1KinkBundle` fails arithmetic semipositivity. -/
theorem not_isSemipositive_p1KinkBundle : ¬ p1KinkBundle.IsSemipositive := by
  intro hsem
  have hconc : ConcaveOn ℝ Set.univ p1KinkPotential :=
    (ToricLocalMetric.isSemipositive_iff _).mp
      ((AdelicToricLineBundle.isSemipositive_iff _).mp hsem ())
  have hmid := hconc.2 (Set.mem_univ ![-1]) (Set.mem_univ ![1])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (![-1] : Fin 1 → ℝ) + (1 / 2 : ℝ) • (![1] : Fin 1 → ℝ) = ![0] by
    ext i; fin_cases i; norm_num] at hmid
  simp only [p1KinkPotential_apply, p1KinkNefPotential_apply, p1KinkBump_apply,
    Matrix.cons_val_zero, smul_eq_mul] at hmid; norm_num at hmid

/-- The bundle `p1KinkNefBundle` is arithmetically semipositive. -/
theorem isSemipositive_p1KinkNefBundle : p1KinkNefBundle.IsSemipositive := by
  rw [AdelicToricLineBundle.isSemipositive_iff]; intro _; rw [ToricLocalMetric.isSemipositive_iff]
  change ConcaveOn ℝ Set.univ p1KinkNefPotential
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [p1KinkNefPotential_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hmin : a * min (2 * x 0 + 1) (min (x 0) 1) + b * min (2 * y 0 + 1) (min (y 0) 1) ≤
      min (2 * (a * x 0 + b * y 0) + 1) (min (a * x 0 + b * y 0) 1) :=
    le_min (by nlinarith [min_le_left (2 * x 0 + 1) (min (x 0) 1),
        min_le_left (2 * y 0 + 1) (min (y 0) 1)])
      (le_min (by nlinarith [le_trans (min_le_right (2 * x 0 + 1) (min (x 0) 1)) (min_le_left _ _),
          le_trans (min_le_right (2 * y 0 + 1) (min (y 0) 1)) (min_le_left _ _)])
        (by nlinarith [le_trans (min_le_right (2 * x 0 + 1) (min (x 0) 1)) (min_le_right _ _),
          le_trans (min_le_right (2 * y 0 + 1) (min (y 0) 1)) (min_le_right _ _)]))
  linarith

private theorem p1KinkAuxPotential_le_affine (x : Fin 1 → ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    p1KinkAuxPotential x ≤ u * x 0 - (3 / 2 - (u - 1) ^ 2 / 2) := by
  have hc := p1KinkAuxPotential_cases x
  rcases le_total (x 0) (-1) with h1 | h1
  · rw [hc.1 h1]; nlinarith [sq_nonneg (u - 2)]
  · rcases le_total (x 0) 1 with h2 | h2
    · rw [hc.2.1 h1 h2]; nlinarith [sq_nonneg (x 0 + u - 1)]
    · rw [hc.2.2 h2]; nlinarith [sq_nonneg u]

/-- The auxiliary bundle `p1KinkAuxBundle` is arithmetically semipositive. -/
theorem isSemipositive_p1KinkAuxBundle : p1KinkAuxBundle.IsSemipositive := by
  rw [AdelicToricLineBundle.isSemipositive_iff]; intro _; rw [ToricLocalMetric.isSemipositive_iff]
  change ConcaveOn ℝ Set.univ p1KinkAuxPotential
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : Fin 1 → ℝ := a • x + b • y
  have hzeq : ∃ u ∈ Set.Icc (0 : ℝ) 2,
      p1KinkAuxPotential z = u * z 0 - (3 / 2 - (u - 1) ^ 2 / 2) := by
    have hc := p1KinkAuxPotential_cases z
    rcases le_total (z 0) (-1) with h1 | h1
    · exact ⟨2, ⟨by norm_num, le_rfl⟩, by rw [hc.1 h1]; ring⟩
    · rcases le_total (z 0) 1 with h2 | h2
      · exact ⟨1 - z 0, ⟨by linarith, by linarith⟩, by rw [hc.2.1 h1 h2]; ring⟩
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, by rw [hc.2.2 h2]; ring⟩
  obtain ⟨u, ⟨hu0, hu2⟩, hzu⟩ := hzeq
  have hx := p1KinkAuxPotential_le_affine x hu0 hu2
  have hy := p1KinkAuxPotential_le_affine y hu0 hu2
  have hz0 : z 0 = a * x 0 + b * y 0 := by simp [z, smul_eq_mul]
  simp only [smul_eq_mul]; rw [hzu, hz0]; nlinarith

/-- `p1KinkNefMetric` is the exact semipositive (concave) envelope (metric Zariski positive part)
of `p1KinkMetric`. -/
theorem isSemipositiveEnvelope_p1KinkMetric :
    p1KinkMetric.IsSemipositiveEnvelope p1KinkNefMetric := by
  rw [ToricLocalMetric.isSemipositiveEnvelope_iff]
  refine ⟨(AdelicToricLineBundle.isSemipositive_iff _).mp isSemipositive_p1KinkNefBundle (),
    fun x ↦ by
      change p1KinkPotential x ≤ p1KinkNefPotential x
      rw [p1KinkPotential_apply]; linarith [(p1KinkBump_bounds x).1], ?_⟩
  intro h hh hmaj x; set t := x 0
  by_cases ht : |t| < 1
  · obtain ⟨ht_gt, ht_lt⟩ := abs_lt.mp ht
    set a : ℝ := (1 - t) / 2; set b : ℝ := (1 + t) / 2
    have hconv := hh.2 (Set.mem_univ ![-1]) (Set.mem_univ ![1])
      (by dsimp only [a]; linarith) (by dsimp only [b]; linarith) (by ring : a + b = 1)
    rw [show a • (![-1] : Fin 1 → ℝ) + b • (![1] : Fin 1 → ℝ) = x by
      ext i; fin_cases i; simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul, a, b, t]; ring] at hconv
    have hneg1 : (-3 : ℝ) ≤ h ![-1] := by
      have := hmaj ![-1]; change p1KinkPotential ![-1] ≤ h ![-1] at this
      simp only [p1KinkPotential_apply, p1KinkNefPotential_apply, p1KinkBump_apply,
        Matrix.cons_val_zero] at this; norm_num at this; exact this
    have hpos1 : (-1 : ℝ) ≤ h ![1] := by
      have := hmaj ![1]; change p1KinkPotential ![1] ≤ h ![1] at this
      simp only [p1KinkPotential_apply, p1KinkNefPotential_apply, p1KinkBump_apply,
        Matrix.cons_val_zero] at this; norm_num at this; exact this
    change p1KinkNefPotential x ≤ h x
    rw [(p1KinkNefPotential_cases x).2.1 ht_gt.le ht_lt.le]; simp only [smul_eq_mul] at hconv
    have hlin : a * (-3) + b * (-1) = x 0 - 2 := by simp only [a, b, t]; ring
    nlinarith [show 0 ≤ a by dsimp only [a]; linarith, show 0 ≤ b by dsimp only [b]; linarith]
  · push Not at ht; change p1KinkNefPotential x ≤ h x
    rw [show p1KinkNefPotential x = p1KinkPotential x by
      rw [p1KinkPotential_apply, p1KinkBump_apply, max_eq_left
        (by nlinarith [abs_nonneg t, sq_abs t] : 1 - t ^ 2 ≤ 0), mul_zero, sub_zero]]
    exact hmaj x

private theorem dotProduct_fin1 (u x : Fin 1 → ℝ) : u ⬝ᵥ x = u 0 * x 0 := by
  simp [dotProduct, Finset.univ_unique, Fin.default_eq_zero]

/-- Both `p1KinkBundle` and its semipositive envelope `p1KinkNefBundle` share the exact global
roof `ϑ(u) = 2 - |u 0 - 1|` on `intervalPolytope 2`. -/
theorem p1KinkBundle_globalRoof_eq {u : Fin 1 → ℝ} (hu : u ∈ intervalPolytope 2) :
    p1KinkBundle.globalRoof u = 2 - |u 0 - 1| ∧
      p1KinkNefBundle.globalRoof u = 2 - |u 0 - 1| := by
  have hnef_roof : p1KinkNefMetric.localRoof u = 2 - |u 0 - 1| := by
    set s := u 0; have hs0 : 0 ≤ s := hu.1; have hs2 : s ≤ 2 := hu.2; apply le_antisymm
    · rcases le_total s 1 with hs1 | hs1
      · have hle := p1KinkNefMetric.localRoof_le (isCompact_interval 2) hu ![1]
        rw [dotProduct_fin1, show p1KinkNefMetric.potential ![1] = -1 by
          change p1KinkNefPotential ![1] = -1; simp; norm_num] at hle
        rw [abs_of_nonpos (sub_nonpos.mpr hs1)]; simp only [Matrix.cons_val_zero] at hle; linarith
      · have hle := p1KinkNefMetric.localRoof_le (isCompact_interval 2) hu ![-1]
        rw [dotProduct_fin1, show p1KinkNefMetric.potential ![-1] = -3 by
          change p1KinkNefPotential ![-1] = -3; simp; norm_num] at hle
        rw [abs_of_nonneg (sub_nonneg.mpr hs1)]; simp only [Matrix.cons_val_zero] at hle; linarith
    · rw [ToricLocalMetric.localRoof_def]; refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩; dsimp only; rw [dotProduct_fin1]
      change 2 - |s - 1| ≤ s * x 0 - p1KinkNefPotential x; rw [p1KinkNefPotential_apply]
      have h1 := min_le_left (2 * x 0 + 1) (min (x 0) 1)
      have h2 := le_trans (min_le_right (2 * x 0 + 1) (min (x 0) 1)) (min_le_left _ _)
      have h3 := le_trans (min_le_right (2 * x 0 + 1) (min (x 0) 1)) (min_le_right _ _)
      rcases le_total s 1 with hs1 | hs1
      · rw [abs_of_nonpos (sub_nonpos.mpr hs1)]; nlinarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hs1)]; nlinarith
  have hsame := ToricLocalMetric.localRoof_eq_of_isConcaveEnvelope
    (m₁ := p1KinkMetric) (m₂ := p1KinkNefMetric) (isCompact_interval 2)
    isSemipositiveEnvelope_p1KinkMetric hu
  exact ⟨by rw [AdelicToricLineBundle.globalRoof_def]; simp [p1KinkBundle, mkUnitBundle,
      hsame, hnef_roof],
    by rw [AdelicToricLineBundle.globalRoof_def]; simp [p1KinkNefBundle, mkUnitBundle,
      hnef_roof]⟩

/-- Exact global roof of the auxiliary bundle `p1KinkAuxBundle` on `intervalPolytope 2`:
`ϑ_Q(u) = 3 / 2 - (u 0 - 1) ^ 2 / 2`. -/
theorem p1KinkAuxBundle_globalRoof {u : Fin 1 → ℝ} (hu : u ∈ intervalPolytope 2) :
    p1KinkAuxBundle.globalRoof u = 3 / 2 - (u 0 - 1) ^ 2 / 2 := by
  rw [AdelicToricLineBundle.globalRoof_def]
  simp only [p1KinkAuxBundle, mkUnitBundle, Finset.sum_singleton, one_mul]; apply le_antisymm
  · have hle := p1KinkAuxMetric.localRoof_le (isCompact_interval 2) hu ![1 - u 0]
    have hpot : p1KinkAuxMetric.potential ![1 - u 0] =
        -(1 - u 0) ^ 2 / 2 + (1 - u 0) - 3 / 2 :=
      (p1KinkAuxPotential_cases ![1 - u 0]).2.1 (by simp; linarith [hu.2])
        (by simp; linarith [hu.1])
    rw [dotProduct_fin1, hpot] at hle; simp only [Matrix.cons_val_zero] at hle; linarith
  · rw [ToricLocalMetric.localRoof_def]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; dsimp only; rw [dotProduct_fin1]
    change 3 / 2 - (u 0 - 1) ^ 2 / 2 ≤ u 0 * x 0 - p1KinkAuxPotential x
    linarith [p1KinkAuxPotential_le_affine x hu.1 hu.2]

private theorem setIntegral_interval {a : ℝ} (ha : 0 ≤ a) (f : (Fin 1 → ℝ) → ℝ) :
    ∫ u in intervalPolytope a, f u = ∫ t in (0 : ℝ)..a, f (fun _ ↦ t) := by
  have hpre := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun t : ℝ ↦ f (fun _ ↦ t)) (Set.Icc (0 : ℝ) a)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha] at hpre
  rw [← hpre]; refine setIntegral_congr_fun (isCompact_interval a).measurableSet fun u _ ↦ ?_
  change f u = f (fun _ ↦ u 0); congr 1; ext i; rw [Fin.eq_zero i]

private theorem integral_roof_p1Kink : ∫ t in (0 : ℝ)..2, (2 - |t - 1|) = 3 := by
  have hcont : Continuous (fun t : ℝ ↦ 2 - |t - 1|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2),
    intervalIntegral.integral_congr (a := 0) (b := 1) (g := fun t ↦ 1 + 1 * t + 0 * t ^ 2)
      fun t ht ↦ by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
                    rw [abs_of_nonpos (by linarith [ht.2])]; ring,
    intervalIntegral.integral_congr (a := 1) (b := 2) (g := fun t ↦ 3 + (-1) * t + 0 * t ^ 2)
      fun t ht ↦ by rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
                    rw [abs_of_nonneg (by linarith [ht.1])]; ring,
    integral_poly2, integral_poly2]; norm_num

/-- Both `p1KinkBundle.toricArakelovVol` and `p1KinkNefBundle.toricArithHeight` equal `6`. -/
theorem p1KinkBundle_toricArakelovVol :
    p1KinkBundle.toricArakelovVol = 6 ∧ p1KinkNefBundle.toricArithHeight = 6 := by
  have hht : p1KinkNefBundle.toricArithHeight = 6 := by
    change ((1 + 1).factorial : ℝ) * ∫ u in intervalPolytope 2, p1KinkNefBundle.globalRoof u = 6
    rw [setIntegral_congr_fun (isCompact_interval 2).measurableSet fun u hu ↦
        (p1KinkBundle_globalRoof_eq hu).2,
      setIntegral_interval (by norm_num), integral_roof_p1Kink]; norm_num
  have hvol_nef : p1KinkNefBundle.toricArakelovVol = 6 := by
    rw [p1KinkNefBundle.toricArakelovVol_eq_toricArithHeight_of_nonneg fun u hu ↦ ?_, hht]
    rw [(p1KinkBundle_globalRoof_eq hu).2]
    have h1 : |u 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩; linarith
  exact ⟨by rw [AdelicToricLineBundle.toricArakelovVol_eq_of_concaveEnvelope p1KinkBundle
    p1KinkNefBundle rfl rfl fun _ ↦ isSemipositiveEnvelope_p1KinkMetric, hvol_nef], hht⟩

/-- The arithmetic height `p1KinkAuxBundle.toricArithHeight` equals `16 / 3`. -/
theorem p1KinkAuxBundle_toricArithHeight : p1KinkAuxBundle.toricArithHeight = 16 / 3 := by
  change ((1 + 1).factorial : ℝ) * ∫ u in intervalPolytope 2, p1KinkAuxBundle.globalRoof u = 16 / 3
  rw [setIntegral_congr_fun (isCompact_interval 2).measurableSet fun u hu ↦
      p1KinkAuxBundle_globalRoof hu, setIntegral_interval (by norm_num),
    intervalIntegral.integral_congr (g := fun t ↦ 1 + 1 * t + (-(1 / 2 : ℝ)) * t ^ 2)
      fun t _ ↦ by ring, integral_poly2]; norm_num

private noncomputable def p1KinkAddRoofVal (s : ℝ) : ℝ :=
  if s ≤ 1 then s + 2 else if s ≤ 3 then 7 / 2 - (s - 2) ^ 2 / 2 else 6 - s

private theorem p1KinkAdd_globalRoof {u : Fin 1 → ℝ} (hu : u ∈ intervalPolytope 4) :
    (p1KinkNefBundle.add p1KinkAuxBundle).globalRoof u = p1KinkAddRoofVal (u 0) := by
  have hu' : u ∈ (p1KinkNefBundle.add p1KinkAuxBundle).polytope := by
    change u ∈ intervalPolytope 2 + intervalPolytope 2; rwa [intervalPolytope_two_add_two]
  have hpot_eq : ∀ x, ((p1KinkNefBundle.add p1KinkAuxBundle).localMetric ()).potential x =
      p1KinkNefPotential x + p1KinkAuxPotential x := fun x ↦
    ToricLocalMetric.add_potential _ _ _ _ p1KinkNefMetric p1KinkAuxMetric x
  rw [AdelicToricLineBundle.globalRoof_def]
  have hact : (p1KinkNefBundle.add p1KinkAuxBundle).activePlaces = {()} := by
    change ({()} : Finset Unit) ∪ {()} = {()}; simp
  dsimp only; rw [hact, Finset.sum_singleton,
    show (p1KinkNefBundle.add p1KinkAuxBundle).weight () = 1 from rfl, one_mul]
  set s := u 0; have hs0 : 0 ≤ s := hu.1; have hs4 : s ≤ 4 := hu.2; apply le_antisymm
  · have hle_at := fun x ↦ ((p1KinkNefBundle.add p1KinkAuxBundle).localMetric ()).localRoof_le
      (p1KinkNefBundle.add p1KinkAuxBundle).isCompact_polytope hu' x
    simp only [p1KinkAddRoofVal]; split_ifs with h1 h3
    · have hle := hle_at ![1]; rw [dotProduct_fin1, hpot_eq,
        (p1KinkNefPotential_cases ![1]).2.2 (by simp),
        (p1KinkAuxPotential_cases ![1]).2.2 (by simp)] at hle
      simp only [Matrix.cons_val_zero] at hle; linarith
    · push Not at h1; have hle := hle_at ![2 - s]; rw [dotProduct_fin1, hpot_eq,
        (p1KinkNefPotential_cases ![2 - s]).2.1 (by simp; linarith) (by simp; linarith),
        (p1KinkAuxPotential_cases ![2 - s]).2.1 (by simp; linarith) (by simp; linarith)] at hle
      simp only [Matrix.cons_val_zero] at hle; linarith
    · push Not at h3; have hle := hle_at ![-1]; rw [dotProduct_fin1, hpot_eq,
        (p1KinkNefPotential_cases ![-1]).1 (by simp),
        (p1KinkAuxPotential_cases ![-1]).1 (by simp)] at hle
      simp only [Matrix.cons_val_zero] at hle; linarith
  · rw [ToricLocalMetric.localRoof_def]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; dsimp only; rw [dotProduct_fin1, hpot_eq]; simp only [p1KinkAddRoofVal]
    have hnc := p1KinkNefPotential_cases x; have hac := p1KinkAuxPotential_cases x
    rcases le_total (x 0) (-1) with hx1 | hx1
    · rw [hnc.1 hx1, hac.1 hx1]; split_ifs <;> nlinarith [sq_nonneg (s - 3)]
    · rcases le_total (x 0) 1 with hx2 | hx2
      · rw [hnc.2.1 hx1 hx2, hac.2.1 hx1 hx2]
        split_ifs <;> nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 0 + s - 2), sq_nonneg (x 0 + 1)]
      · rw [hnc.2.2 hx2, hac.2.2 hx2]; split_ifs <;> nlinarith [sq_nonneg (s - 1)]

private theorem p1KinkAdd_toricArithHeight :
    (p1KinkNefBundle.add p1KinkAuxBundle).toricArithHeight = 70 / 3 := by
  change ((1 + 1).factorial : ℝ) * ∫ u in intervalPolytope 2 + intervalPolytope 2,
    (p1KinkNefBundle.add p1KinkAuxBundle).globalRoof u = 70 / 3
  rw [intervalPolytope_two_add_two,
    setIntegral_congr_fun (isCompact_interval 4).measurableSet fun u hu ↦ p1KinkAdd_globalRoof hu,
    setIntegral_interval (by norm_num)]
  have hcont : Continuous p1KinkAddRoofVal :=
    Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
      continuous_const fun t ht ↦ by rw [ht]; norm_num) continuous_id continuous_const fun t ht ↦ by
      rw [ht]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 1)
      (hcont.intervalIntegrable 1 4),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 1 3)
      (hcont.intervalIntegrable 3 4),
    intervalIntegral.integral_congr (a := 0) (b := 1) (g := fun t ↦ 2 + 1 * t + 0 * t ^ 2)
      fun t ht ↦ by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
                    simp only [p1KinkAddRoofVal, ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim]; ring,
    intervalIntegral.integral_congr (a := 1) (b := 3)
      (g := fun t ↦ 3 / 2 + 2 * t + (-(1 / 2 : ℝ)) * t ^ 2) fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at ht
        simp only [p1KinkAddRoofVal]; split_ifs with h1 h3
        · rw [le_antisymm h1 ht.1]; ring
        · ring
        · exact (h3 ht.2).elim,
    intervalIntegral.integral_congr (a := 3) (b := 4) (g := fun t ↦ 6 + (-1) * t + 0 * t ^ 2)
      fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
        simp only [p1KinkAddRoofVal]; split_ifs with h1 h3
        · linarith [ht.1]
        · rw [le_antisymm h3 ht.1]; norm_num
        · ring,
    integral_poly2, integral_poly2, integral_poly2]; norm_num

/-- Exact mixed arithmetic intersection $\langle \overline{P}, \overline{Q} \rangle = 6$
computed directly via `toricMixedInter`. -/
theorem p1Kink_toricMixedInter :
    toricMixedInter ![p1KinkNefBundle, p1KinkAuxBundle] = 6 := by
  have h := toricMixedInter_fin2 p1KinkNefBundle p1KinkAuxBundle rfl
  rw [p1KinkAdd_toricArithHeight, p1KinkBundle_toricArakelovVol.2,
    p1KinkAuxBundle_toricArithHeight] at h; linarith

/-- Curvature pairing $\overline{P} \cdot \overline{N} = \overline{P} \cdot (\overline{P} -
\overline{Q}) = \overline{P}^2 - \langle \overline{P}, \overline{Q} \rangle$ computed directly
from `toricArithHeight` and `toricMixedInter`. -/
noncomputable def p1KinkCurvPairing : ℝ :=
  p1KinkNefBundle.toricArithHeight - toricMixedInter ![p1KinkNefBundle, p1KinkAuxBundle]

/-- Negative-part arithmetic self-intersection $\overline{N}^2 = (\overline{P} - \overline{Q})^2 =
\overline{P}^2 - 2\langle \overline{P}, \overline{Q} \rangle + \overline{Q}^2$ computed directly
from `toricArithHeight` and `toricMixedInter`. -/
noncomputable def p1KinkNegSelfInter : ℝ :=
  p1KinkNefBundle.toricArithHeight - 2 * toricMixedInter ![p1KinkNefBundle, p1KinkAuxBundle] +
    p1KinkAuxBundle.toricArithHeight

/-- Arithmetic self-intersection $\overline{L}^2 = (2\overline{P} - \overline{Q})^2 =
4\overline{P}^2 - 4\langle \overline{P}, \overline{Q} \rangle + \overline{Q}^2$ computed directly
from `toricArithHeight` and `toricMixedInter`. -/
noncomputable def p1KinkSelfInter : ℝ :=
  4 * p1KinkNefBundle.toricArithHeight - 4 * toricMixedInter ![p1KinkNefBundle, p1KinkAuxBundle] +
    p1KinkAuxBundle.toricArithHeight

/-- **Mandatory Witness 1**: complete arithmetic Zariski decomposition and strict
self-intersection drop for the non-nef big bundle `p1KinkBundle` on $\mathbb{P}^1_{\mathbb{Z}}$
with a strictly concave Archimedean Green-function kink, with every intersection number computed
genuinely via `toricArithHeight` and `toricMixedInter` using $\overline{L} = 2\overline{P} -
\overline{Q}$. -/
private theorem p1_kink_zariski_witness :
    ¬ p1KinkBundle.IsSemipositive ∧
    p1KinkNefBundle.IsSemipositive ∧
    p1KinkAuxBundle.IsSemipositive ∧
    p1KinkMetric.IsSemipositiveEnvelope p1KinkNefMetric ∧
    (∀ x, p1KinkPotential x + p1KinkAuxPotential x = 2 * p1KinkNefPotential x) ∧
    p1KinkBump ![0] = 1 / 2 ∧
    p1KinkAuxBundle.toricArithHeight = 16 / 3 ∧
    toricMixedInter ![p1KinkNefBundle, p1KinkAuxBundle] = 6 ∧
    p1KinkCurvPairing = 0 ∧
    p1KinkNegSelfInter = -(2 / 3 : ℝ) ∧
    p1KinkSelfInter = 16 / 3 ∧
    (p1KinkBundle.toricArakelovVol = 6 ∧ p1KinkNefBundle.toricArithHeight = 6) ∧
    p1KinkSelfInter = p1KinkNefBundle.toricArithHeight + p1KinkNegSelfInter ∧
    p1KinkSelfInter < p1KinkBundle.toricArakelovVol ∧
    p1KinkSelfInter + p1KinkNegSelfInter < p1KinkBundle.toricArakelovVol ∧
    p1KinkBundle.toricArakelovVol = p1KinkSelfInter - p1KinkNegSelfInter := by
  have hvol := p1KinkBundle_toricArakelovVol; have haux := p1KinkAuxBundle_toricArithHeight
  have hmix := p1Kink_toricMixedInter
  have hcurv : p1KinkCurvPairing = 0 := by rw [p1KinkCurvPairing, hvol.2, hmix]; norm_num
  have hneg : p1KinkNegSelfInter = -(2 / 3 : ℝ) := by
    rw [p1KinkNegSelfInter, hvol.2, hmix, haux]; norm_num
  have hself : p1KinkSelfInter = 16 / 3 := by rw [p1KinkSelfInter, hvol.2, hmix, haux]; norm_num
  refine ⟨not_isSemipositive_p1KinkBundle, isSemipositive_p1KinkNefBundle,
    isSemipositive_p1KinkAuxBundle, isSemipositiveEnvelope_p1KinkMetric, p1KinkPotential_add_aux,
    strictConcaveOn_p1KinkBump.2, haux, hmix, hcurv, hneg, hself, hvol,
    ?_, ?_, ?_, ?_⟩ <;> linarith

end P1KinkWitness

/-! ### Part 4: Witness 2 — Complete 2D Toric Roof Computation on `ℙ²_ℤ` -/

section P2Witness

/-- The 2-dimensional standard simplex `Δ_a = {(u₀, u₁) | 0 ≤ u₀, 0 ≤ u₁, u₀ + u₁ ≤ a}`
associated to $\mathcal{O}_{\mathbb{P}^2_{\mathbb{Z}}}(a)$. -/
def p2Simplex (a : ℝ) : Set (Fin 2 → ℝ) := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ a}

/-- Membership characterization for `p2Simplex`. -/
@[simp]
theorem mem_p2Simplex {a : ℝ} {u : Fin 2 → ℝ} :
    u ∈ p2Simplex a ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ a := Iff.rfl

/-- `p2Simplex a` is compact for every `a : ℝ`. -/
theorem isCompact_p2Simplex (a : ℝ) : IsCompact (p2Simplex a) := by
  have hclosed : IsClosed (p2Simplex a) :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin 2 → ℝ) (max a 0)) hclosed
    fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right a 0)]
  intro i; rw [Real.norm_eq_abs]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [abs_of_nonneg hu.1]; linarith [hu.2.1, hu.2.2, le_max_left a 0]
  · rw [abs_of_nonneg hu.2.1]; linarith [hu.1, hu.2.2, le_max_left a 0]

/-- `p2Simplex a` is convex for every `a : ℝ`. -/
theorem convex_p2Simplex (a : ℝ) : Convex ℝ (p2Simplex a) := fun _ hu _ hv _ _ _ _ _ ↦ by
  simp only [mem_p2Simplex, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- `p2Simplex a` is nonempty whenever `0 ≤ a`. -/
theorem nonempty_p2Simplex {a : ℝ} (ha : 0 ≤ a) : (p2Simplex a).Nonempty :=
  ⟨0, by simp [p2Simplex, ha]⟩

/-- Local potential `ψ(x) = min(-2, x₀ - 1, x₁ - 1)` on `ℝ²` inducing the exact global roof
`ϑ(u) = 2 - u₀ - u₁` on `p2Simplex 1`. -/
def p2StandardPotential (x : Fin 2 → ℝ) : ℝ := min (-2 : ℝ) (min (x 0 - 1) (x 1 - 1))

/-- Evaluation formula for `p2StandardPotential`. -/
@[simp]
theorem p2StandardPotential_apply (x : Fin 2 → ℝ) :
    p2StandardPotential x = min (-2 : ℝ) (min (x 0 - 1) (x 1 - 1)) := by rfl

private theorem polytopeSupportFn_p2Simplex_one (x : Fin 2 → ℝ) :
    polytopeSupportFn (p2Simplex 1) x = min 0 (min (x 0) (x 1)) := by
  apply le_antisymm
  · have h0 := polytopeSupportFn_le (isCompact_p2Simplex 1) x (u := ![0, 0]) (by simp [p2Simplex])
    have h1 := polytopeSupportFn_le (isCompact_p2Simplex 1) x (u := ![1, 0]) (by simp [p2Simplex])
    have h2 := polytopeSupportFn_le (isCompact_p2Simplex 1) x (u := ![0, 1]) (by simp [p2Simplex])
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, add_zero, zero_add] at h0 h1 h2
    exact le_min h0 (le_min h1 h2)
  · obtain ⟨u, hu, hux⟩ := exists_polytopeSupportFn_eq (isCompact_p2Simplex 1)
      (nonempty_p2Simplex zero_le_one) x
    rw [← hux, dotProduct, Fin.sum_univ_two]
    nlinarith [hu.1, hu.2.1, hu.2.2, min_le_left (0 : ℝ) (min (x 0) (x 1)),
      le_trans (min_le_right (0 : ℝ) (min (x 0) (x 1))) (min_le_left _ _),
      le_trans (min_le_right (0 : ℝ) (min (x 0) (x 1))) (min_le_right _ _)]

private theorem p2StandardPotential_bounded :
    ∃ C : ℝ, ∀ x : Fin 2 → ℝ,
      |p2StandardPotential x - polytopeSupportFn (p2Simplex 1) x| ≤ C := by
  refine ⟨2, fun x ↦ ?_⟩; rw [p2StandardPotential_apply, polytopeSupportFn_p2Simplex_one, abs_le]
  set m := min 0 (min (x 0) (x 1)); set p := min (-2 : ℝ) (min (x 0 - 1) (x 1 - 1))
  have hm0 : m ≤ 0 := min_le_left _ _; have hp0 : p ≤ -2 := min_le_left _ _
  have hm1 : m ≤ x 0 := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ x 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hp1 : p ≤ x 0 - 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hp2 : p ≤ x 1 - 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hlo : m - 2 ≤ p := le_min (by linarith) (le_min (by linarith) (by linarith))
  have hhi : p + 1 ≤ m := le_min (by linarith) (le_min (by linarith) (by linarith))
  constructor <;> linarith

/-- Local toric metric on `p2Simplex 1` with potential `p2StandardPotential`. -/
def p2StandardMetric : ToricLocalMetric (p2Simplex 1) :=
  ⟨p2StandardPotential, p2StandardPotential_bounded⟩

/-- Canonical 2D adelic toric line bundle on $\mathbb{P}^2_{\mathbb{Z}}$ over `p2Simplex 1`
with exact global roof `ϑ(u) = 2 - u₀ - u₁`. -/
def p2StandardBundle : AdelicToricLineBundle 2 Unit :=
  mkUnitBundle (isCompact_p2Simplex 1) (convex_p2Simplex 1) (nonempty_p2Simplex zero_le_one)
    p2StandardMetric

/-- Exact global roof formula on `p2Simplex 1`: `p2StandardBundle.globalRoof u = 2 - u 0 - u 1`. -/
theorem p2StandardBundle_globalRoof {u : Fin 2 → ℝ} (hu : u ∈ p2Simplex 1) :
    p2StandardBundle.globalRoof u = 2 - u 0 - u 1 := by
  rw [AdelicToricLineBundle.globalRoof_def]
  simp only [p2StandardBundle, mkUnitBundle, Finset.sum_singleton, one_mul]; apply le_antisymm
  · have hle := p2StandardMetric.localRoof_le (isCompact_p2Simplex 1) hu ![-1, -1]
    rw [show u ⬝ᵥ (![-1, -1] : Fin 2 → ℝ) = -u 0 - u 1 by simp [dotProduct, Fin.sum_univ_two]; ring,
      show p2StandardMetric.potential ![-1, -1] = -2 by
        change p2StandardPotential ![-1, -1] = -2; simp; norm_num] at hle; linarith
  · rw [ToricLocalMetric.localRoof_def]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; dsimp only; rw [dotProduct, Fin.sum_univ_two]
    change 2 - u 0 - u 1 ≤ u 0 * x 0 + u 1 * x 1 - p2StandardPotential x
    rw [p2StandardPotential_apply]
    nlinarith [hu.1, hu.2.1, hu.2.2, min_le_left (-2 : ℝ) (min (x 0 - 1) (x 1 - 1)),
      le_trans (min_le_right (-2 : ℝ) (min (x 0 - 1) (x 1 - 1))) (min_le_left _ _),
      le_trans (min_le_right (-2 : ℝ) (min (x 0 - 1) (x 1 - 1))) (min_le_right _ _)]

private theorem p2Simplex_one_eq_region :
    p2Simplex 1 = {u : Fin 2 → ℝ | 0 ≤ u 1 ∧ u 1 ≤ 1 ∧ 0 ≤ u 0 ∧ u 0 ≤ 1 - u 1} := by
  ext u; simp only [mem_p2Simplex, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h0, h1, _⟩ ↦ ⟨h1, by linarith, h0, by linarith⟩,
    fun ⟨h1, _, h0, _⟩ ↦ ⟨h0, h1, by linarith⟩⟩

private theorem integral_p2Simplex_roof : ∫ u in p2Simplex 1, (2 - u 0 - u 1) = 2 / 3 := by
  rw [p2Simplex_one_eq_region, setIntegral_fin2_region (by norm_num : (0 : ℝ) ≤ 1)
    continuous_const (by fun_prop) (fun y hy ↦ by linarith [hy.2]) (by fun_prop)]
  simp_rw [show ∀ y : ℝ, ∫ x in (0 : ℝ)..(1 - y),
      (2 - (![x, y] : Fin 2 → ℝ) 0 - (![x, y] : Fin 2 → ℝ) 1) =
      (3 / 2 : ℝ) + (-2) * y + (1 / 2 : ℝ) * y ^ 2 from fun y ↦ by
    rw [intervalIntegral.integral_congr (g := fun x ↦ (2 - y) + (-1) * x + 0 * x ^ 2)
      fun x _ ↦ by simp; ring, integral_poly2]; ring]
  rw [integral_poly2]; norm_num

private theorem integral_p2Simplex_eta : ∫ u in p2Simplex 1, ((1 : ℝ) + u 0) = 2 / 3 := by
  rw [p2Simplex_one_eq_region, setIntegral_fin2_region (by norm_num : (0 : ℝ) ≤ 1)
    continuous_const (by fun_prop) (fun y hy ↦ by linarith [hy.2]) (by fun_prop)]
  simp_rw [show ∀ y : ℝ, ∫ x in (0 : ℝ)..(1 - y), ((1 : ℝ) + (![x, y] : Fin 2 → ℝ) 0) =
      (3 / 2 : ℝ) + (-2) * y + (1 / 2 : ℝ) * y ^ 2 from fun y ↦ by
    rw [intervalIntegral.integral_congr (g := fun x ↦ 1 + 1 * x + 0 * x ^ 2) fun x _ ↦ by simp,
      integral_poly2]; ring]
  rw [integral_poly2]; norm_num

/-- Exact affine variation of the 2D toric roof volume on $\mathbb{P}^2_{\mathbb{Z}}$ for
`|t| < 1 / 2`: `toricRoofVol 2 (p2Simplex 1) (ϑ + t • (1 + u₀)) = 4 + 4 * t`. -/
theorem p2StandardBundle_toricRoofVol_line {t : ℝ} (ht : |t| < 1 / 2) :
    toricRoofVol 2 (p2Simplex 1) (fun u ↦ p2StandardBundle.globalRoof u + t * (1 + u 0)) =
      4 + 4 * t := by
  rw [toricRoofVol_def, setIntegral_congr_fun (isCompact_p2Simplex 1).measurableSet
      (g := fun u ↦ (2 - u 0 - u 1) + t * (1 + u 0)) fun u hu ↦ by
      rw [p2StandardBundle_globalRoof hu]; obtain ⟨_, _⟩ := abs_lt.mp ht
      exact max_eq_left (by nlinarith [hu.1, hu.2.1, hu.2.2]),
    integral_add ((by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ 2 - u 0 - u 1).continuousOn
      |>.integrableOn_compact (isCompact_p2Simplex 1))
      ((by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ t * (1 + u 0)).continuousOn
      |>.integrableOn_compact (isCompact_p2Simplex 1)),
    integral_const_mul, integral_p2Simplex_roof, integral_p2Simplex_eta]
  norm_num; ring

/-- The arithmetic volume of `p2StandardBundle` on $\mathbb{P}^2_{\mathbb{Z}}$ is `4`. -/
theorem p2StandardBundle_toricArakelovVol : p2StandardBundle.toricArakelovVol = 4 := by
  have h := p2StandardBundle_toricRoofVol_line (t := 0) (by norm_num)
  rw [show (fun u ↦ p2StandardBundle.globalRoof u + (0 : ℝ) * (1 + u 0)) =
      p2StandardBundle.globalRoof by ext u; ring] at h
  change toricRoofVol 2 p2StandardBundle.polytope p2StandardBundle.globalRoof = 4 + 4 * 0 at h
  rw [toricRoofVol_eq_toricArakelovVol] at h; linarith

/-- The positive intersection pairing `toricPosDeg` of `p2StandardBundle.globalRoof` with
`u ↦ 1 + u 0` on `p2Simplex 1` equals `4 / 3`. -/
theorem p2StandardBundle_toricPosDeg :
    toricPosDeg 2 (p2Simplex 1) p2StandardBundle.globalRoof (fun u ↦ 1 + u 0) = 4 / 3 := by
  rw [toricPosDeg_def, show p2Simplex 1 ∩ {u | 0 < p2StandardBundle.globalRoof u} = p2Simplex 1 by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hu; rw [p2StandardBundle_globalRoof hu]; linarith [hu.2.2], integral_p2Simplex_eta]
  norm_num

/-- **Mandatory Witness 2**: exact verification of Chen's directional-derivative formula on
$\mathbb{P}^2_{\mathbb{Z}}$ with derivative `3 * (4 / 3) = 4`. -/
theorem p2StandardBundle_hasDerivAt_toricRoofVol :
    HasDerivAt
      (fun t : ℝ ↦
        toricRoofVol 2 (p2Simplex 1) (fun u ↦ p2StandardBundle.globalRoof u + t * (1 + u 0)))
      (3 * toricPosDeg 2 (p2Simplex 1) p2StandardBundle.globalRoof (fun u ↦ 1 + u 0)) 0 ∧
    (3 : ℝ) * toricPosDeg 2 (p2Simplex 1) p2StandardBundle.globalRoof (fun u ↦ 1 + u 0) = 4 := by
  have hval : (3 : ℝ) * toricPosDeg 2 (p2Simplex 1) p2StandardBundle.globalRoof (fun u ↦ 1 + u 0) =
      4 := by rw [p2StandardBundle_toricPosDeg]; norm_num
  refine ⟨?_, hval⟩; rw [hval]
  refine (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)).const_add (4 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (4 : ℝ) + 4 * t) 4 0).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
    (by norm_num : |(0 : ℝ)| < 1 / 2)] with t ht
  exact p2StandardBundle_toricRoofVol_line ht

end P2Witness

/-! ### Part 5: Witness 3 — Complete 2D Toric Roof Computation on the Hirzebruch Surface `𝔽₁` -/

section HirzebruchF1Witness

/-- The trapezoid Newton polytope `{(u₀, u₁) | 0 ≤ u₁ ≤ d ∧ 0 ≤ u₀ ≤ c + u₁}` of the divisor
`c D₁ + d D₄` on the Hirzebruch surface $\mathbb{F}_1$. -/
def hirzebruchF1Polytope (c d : ℝ) : Set (Fin 2 → ℝ) :=
  {u | 0 ≤ u 1 ∧ u 1 ≤ d ∧ 0 ≤ u 0 ∧ u 0 ≤ c + u 1}

/-- Membership characterization for `hirzebruchF1Polytope`. -/
@[simp]
theorem mem_hirzebruchF1Polytope {c d : ℝ} {u : Fin 2 → ℝ} :
    u ∈ hirzebruchF1Polytope c d ↔ 0 ≤ u 1 ∧ u 1 ≤ d ∧ 0 ≤ u 0 ∧ u 0 ≤ c + u 1 := Iff.rfl

/-- `hirzebruchF1Polytope c d` is compact. -/
theorem isCompact_hirzebruchF1Polytope (c d : ℝ) : IsCompact (hirzebruchF1Polytope c d) := by
  have hclosed : IsClosed (hirzebruchF1Polytope c d) :=
    (isClosed_le continuous_const (continuous_apply 1)).inter
      ((isClosed_le (continuous_apply 1) continuous_const).inter
        ((isClosed_le continuous_const (continuous_apply 0)).inter
          (isClosed_le (continuous_apply 0) (continuous_const.add (continuous_apply 1)))))
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : Fin 2 → ℝ) (max (max d (c + d)) 0)) hclosed fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ 0)]
  intro i; rw [Real.norm_eq_abs]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [abs_of_nonneg hu.2.2.1]
    exact (by linarith [hu.2.1, hu.2.2.2] : u 0 ≤ c + d).trans
      ((le_max_right d (c + d)).trans (le_max_left _ 0))
  · rw [abs_of_nonneg hu.1]; exact hu.2.1.trans ((le_max_left d (c + d)).trans (le_max_left _ 0))

/-- `hirzebruchF1Polytope c d` is convex. -/
theorem convex_hirzebruchF1Polytope (c d : ℝ) : Convex ℝ (hirzebruchF1Polytope c d) :=
  fun _ hu _ hv _ _ _ _ _ ↦ by
    simp only [mem_hirzebruchF1Polytope, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `hirzebruchF1Polytope c d` is nonempty whenever `0 ≤ c` and `0 ≤ d`. -/
theorem nonempty_hirzebruchF1Polytope {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (hirzebruchF1Polytope c d).Nonempty := ⟨0, by simp [hirzebruchF1Polytope, hc, hd]⟩

/-- Construct a continuous dual functional `StrongDual ℝ (Fin n → ℝ)` from its coordinate vector
`v` via the standard dot product `x ↦ v ⬝ᵥ x`. -/
def strongDualOfVec {n : ℕ} (v : Fin n → ℝ) : StrongDual ℝ (Fin n → ℝ) :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) i
@[simp] theorem strongDualOfVec_apply {n : ℕ} (v x : Fin n → ℝ) :
    strongDualOfVec v x = v ⬝ᵥ x := by simp [strongDualOfVec, dotProduct]
/-- Coordinate evaluation of `strongDualOfVec` on standard basis vectors. -/
theorem strongDualOfVec_single {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    strongDualOfVec v (Pi.single i 1) = v i := by simp [strongDualOfVec_apply, dotProduct_single]
/-- **Exact Delzant Hirzebruch Polytope Bridge**: under the unimodular reflection
`(u₀, u₁) ↦ (u₀, d - u₁)`, `hirzebruchF1Polytope c d` coincides with `TauCeti`'s canonical
Delzant facet polyhedron of the Hirzebruch surface $\mathbb{F}_1$ with parameters `(c + d, d)`. -/
theorem mem_hirzebruchF1Polytope_iff_delzantPolyhedron (c d : ℝ) (u : Fin 2 → ℝ) :
    u ∈ hirzebruchF1Polytope c d ↔
      strongDualOfVec ![u 0, d - u 1] ∈
        TauCeti.Toric.facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2))
          (TauCeti.Toric.hirzebruchNormal 1) (TauCeti.Toric.hirzebruchSupport (c + d) d) := by
  rw [TauCeti.Toric.mem_facetPolyhedron_hirzebruch_iff, mem_hirzebruchF1Polytope]
  simp only [strongDualOfVec_single, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
    one_mul]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, h1, by linarith⟩⟩
/-- For `c > 0` and `d > 0`, the bridged Hirzebruch surface $\mathbb{F}_1$ facet polyhedron
satisfies `TauCeti.Toric.IsDelzant`. -/
theorem isDelzant_hirzebruchF1Polytope {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    TauCeti.Toric.IsDelzant ((Int.castAddHom ℝ).compLeft (Fin 2))
      (TauCeti.Toric.hirzebruchNormal 1) (TauCeti.Toric.hirzebruchSupport (c + d) d) :=
  TauCeti.Toric.isDelzant_hirzebruch hd (by linarith) (by simp; linarith)

/-- Translated support-function potential on `hirzebruchF1Polytope 1 1` inducing the exact global
roof `ϑ(u) = 1 / 2 - u 1`. -/
noncomputable def hirzebruchF1Potential (x : Fin 2 → ℝ) : ℝ :=
  polytopeSupportFn (hirzebruchF1Polytope 1 1) ![x 0, x 1 + 1] - (1 / 2 : ℝ)

/-- Evaluation formula for `hirzebruchF1Potential`. -/
@[simp]
theorem hirzebruchF1Potential_apply (x : Fin 2 → ℝ) :
    hirzebruchF1Potential x =
      polytopeSupportFn (hirzebruchF1Polytope 1 1) ![x 0, x 1 + 1] - (1 / 2 : ℝ) := by rfl

private theorem hirzebruchF1Potential_bounded :
    ∃ C : ℝ, ∀ x : Fin 2 → ℝ,
      |hirzebruchF1Potential x - polytopeSupportFn (hirzebruchF1Polytope 1 1) x| ≤ C := by
  have hc := isCompact_hirzebruchF1Polytope 1 1
  have hne := nonempty_hirzebruchF1Polytope zero_le_one zero_le_one
  refine ⟨1 / 2, fun x ↦ ?_⟩; rw [hirzebruchF1Potential_apply, abs_le]
  obtain ⟨u, hu, hux⟩ := exists_polytopeSupportFn_eq hc hne x
  obtain ⟨v, hv, hvx⟩ := exists_polytopeSupportFn_eq hc hne ![x 0, x 1 + 1]
  have h1 := polytopeSupportFn_le hc ![x 0, x 1 + 1] hu
  have h2 := polytopeSupportFn_le hc x hv
  have hd1 : u ⬝ᵥ (![x 0, x 1 + 1] : Fin 2 → ℝ) = u ⬝ᵥ x + u 1 := by
    simp [dotProduct, Fin.sum_univ_two]; ring
  have hd2 : v ⬝ᵥ (![x 0, x 1 + 1] : Fin 2 → ℝ) = v ⬝ᵥ x + v 1 := by
    simp [dotProduct, Fin.sum_univ_two]; ring
  constructor <;> linarith [hu.2.1, hv.1]

/-- Local toric metric on `hirzebruchF1Polytope 1 1` with potential `hirzebruchF1Potential`. -/
noncomputable def hirzebruchF1Metric : ToricLocalMetric (hirzebruchF1Polytope 1 1) :=
  ⟨hirzebruchF1Potential, hirzebruchF1Potential_bounded⟩

/-- Non-nef big adelic toric line bundle on the Hirzebruch surface $\mathbb{F}_1$ over
`hirzebruchF1Polytope 1 1` with global roof `ϑ(u) = 1 / 2 - u 1`. -/
noncomputable def hirzebruchF1NonNefBundle : AdelicToricLineBundle 2 Unit :=
  mkUnitBundle (isCompact_hirzebruchF1Polytope 1 1) (convex_hirzebruchF1Polytope 1 1)
    (nonempty_hirzebruchF1Polytope zero_le_one zero_le_one) hirzebruchF1Metric

/-- Exact global roof on `hirzebruchF1Polytope 1 1`:
`hirzebruchF1NonNefBundle.globalRoof u = 1 / 2 - u 1`. -/
theorem hirzebruchF1NonNefBundle_globalRoof {u : Fin 2 → ℝ} (hu : u ∈ hirzebruchF1Polytope 1 1) :
    hirzebruchF1NonNefBundle.globalRoof u = 1 / 2 - u 1 := by
  rw [AdelicToricLineBundle.globalRoof_def]
  simp only [hirzebruchF1NonNefBundle, mkUnitBundle, Finset.sum_singleton,
    one_mul]; apply le_antisymm
  · have hle := hirzebruchF1Metric.localRoof_le (isCompact_hirzebruchF1Polytope 1 1) hu ![0, -1]
    have hpot : hirzebruchF1Metric.potential ![0, -1] = -(1 / 2 : ℝ) := by
      change hirzebruchF1Potential ![0, -1] = -(1 / 2 : ℝ)
      rw [hirzebruchF1Potential_apply,
        show (![(![0, -1] : Fin 2 → ℝ) 0, (![0, -1] : Fin 2 → ℝ) 1 + 1] : Fin 2 → ℝ) = 0 by
          ext i; fin_cases i <;> simp, polytopeSupportFn_zero]; ring
    rw [show u ⬝ᵥ (![0, -1] : Fin 2 → ℝ) = -u 1 by simp [dotProduct, Fin.sum_univ_two],
      hpot] at hle; linarith
  · rw [ToricLocalMetric.localRoof_def]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; dsimp only
    change 1 / 2 - u 1 ≤ u ⬝ᵥ x - hirzebruchF1Potential x; rw [hirzebruchF1Potential_apply]
    have hle := polytopeSupportFn_le (isCompact_hirzebruchF1Polytope 1 1) ![x 0, x 1 + 1] hu
    have hdot : u ⬝ᵥ (![x 0, x 1 + 1] : Fin 2 → ℝ) = u ⬝ᵥ x + u 1 := by
      simp [dotProduct, Fin.sum_univ_two]; ring
    linarith

private theorem integral_hirzebruchF1_max {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ u in hirzebruchF1Polytope 1 1, max (a - u 1) 0 = a ^ 2 / 2 + a ^ 3 / 6 := by
  rw [hirzebruchF1Polytope, setIntegral_fin2_region (by norm_num : (0 : ℝ) ≤ 1)
    continuous_const (by fun_prop) (fun y hy ↦ by linarith [hy.1]) (by fun_prop)]
  simp_rw [show ∀ y : ℝ, ∫ x in (0 : ℝ)..(1 + y), max (a - (![x, y] : Fin 2 → ℝ) 1) 0 =
      (1 + y) * max (a - y) 0 from fun y ↦ by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ max (a - y) 0) fun _ _ ↦ by simp,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]]
  have hcont : Continuous (fun y : ℝ ↦ (1 + y) * max (a - y) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a 1),
    intervalIntegral.integral_congr (a := 0) (b := a)
      (g := fun y ↦ a + (a - 1) * y + (-1) * y ^ 2) fun y hy ↦ by
      rw [Set.uIcc_of_le ha0] at hy; rw [max_eq_left (by linarith [hy.2])]; ring,
    intervalIntegral.integral_congr (a := a) (b := 1) (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
      rw [Set.uIcc_of_le ha1] at hy; rw [max_eq_right (by linarith [hy.1]), mul_zero],
    intervalIntegral.integral_zero, add_zero, integral_poly2]; ring

/-- Exact cubic variation of the 2D toric roof volume on the Hirzebruch surface $\mathbb{F}_1$ for
`|t| < 1 / 2`: `toricRoofVol 2 Δ (ϑ + t) = 3 * (1 / 2 + t) ^ 2 + (1 / 2 + t) ^ 3`. -/
theorem hirzebruchF1NonNefBundle_toricRoofVol_line {t : ℝ} (ht : |t| < 1 / 2) :
    toricRoofVol 2 (hirzebruchF1Polytope 1 1)
        (fun u ↦ hirzebruchF1NonNefBundle.globalRoof u + t) =
      3 * (1 / 2 + t) ^ 2 + (1 / 2 + t) ^ 3 := by
  obtain ⟨_, _⟩ := abs_lt.mp ht
  rw [toricRoofVol_def, setIntegral_congr_fun (isCompact_hirzebruchF1Polytope 1 1).measurableSet
      (g := fun u ↦ max ((1 / 2 + t) - u 1) 0) fun u hu ↦ by
      rw [hirzebruchF1NonNefBundle_globalRoof hu]; congr 1; ring,
    integral_hirzebruchF1_max (by linarith) (by linarith)]
  norm_num; ring

/-- The arithmetic volume of `hirzebruchF1NonNefBundle` on $\mathbb{F}_1$ equals `7 / 8`. -/
theorem hirzebruchF1NonNefBundle_toricArakelovVol :
    hirzebruchF1NonNefBundle.toricArakelovVol = 7 / 8 := by
  have h := hirzebruchF1NonNefBundle_toricRoofVol_line (t := 0) (by norm_num)
  rw [show (fun u ↦ hirzebruchF1NonNefBundle.globalRoof u + (0 : ℝ)) =
      hirzebruchF1NonNefBundle.globalRoof by ext u; ring] at h
  change toricRoofVol 2 hirzebruchF1NonNefBundle.polytope hirzebruchF1NonNefBundle.globalRoof =
    3 * (1 / 2 + 0) ^ 2 + (1 / 2 + 0) ^ 3 at h
  rw [toricRoofVol_eq_toricArakelovVol] at h; linarith

private theorem volume_hirzebruchF1_slice_eq_zero (c : ℝ) :
    volume {u : Fin 2 → ℝ | u 1 = c} = 0 := by
  rw [show {u : Fin 2 → ℝ | u 1 = c} =
      (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' (Set.univ ×ˢ ({c} : Set ℝ)) by
      ext u; simp [MeasurableEquiv.finTwoArrow],
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).measure_preimage
      ((MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet),
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The positive intersection pairing `toricPosDeg` of `hirzebruchF1NonNefBundle.globalRoof` with
the constant perturbation `1` equals `5 / 4`. -/
theorem hirzebruchF1NonNefBundle_toricPosDeg :
    toricPosDeg 2 (hirzebruchF1Polytope 1 1) hirzebruchF1NonNefBundle.globalRoof (fun _ ↦ 1) =
      5 / 4 := by
  rw [toricPosDeg_def]
  let S_closed : Set (Fin 2 → ℝ) :=
    {u : Fin 2 → ℝ | 0 ≤ u 1 ∧ u 1 ≤ 1 / 2 ∧ 0 ≤ u 0 ∧ u 0 ≤ 1 + u 1}
  have hae : (hirzebruchF1Polytope 1 1 ∩ {u | 0 < hirzebruchF1NonNefBundle.globalRoof u} :
      Set (Fin 2 → ℝ)) =ᵐ[volume] S_closed := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by
      rw [show (hirzebruchF1Polytope 1 1 ∩ {u | 0 < hirzebruchF1NonNefBundle.globalRoof u}) \
          S_closed = ∅ by
        ext u; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]; rintro ⟨hu, hpos⟩
        rw [hirzebruchF1NonNefBundle_globalRoof hu] at hpos
        exact ⟨hu.1, by linarith, hu.2.2.1, hu.2.2.2⟩, measure_empty],
      measure_mono_null (fun u ⟨huS, hnot⟩ ↦ by
        by_contra hne; apply hnot
        have huP : u ∈ hirzebruchF1Polytope 1 1 :=
          ⟨huS.1, by linarith [huS.2.1], huS.2.2.1, huS.2.2.2⟩
        refine ⟨huP, ?_⟩; change 0 < hirzebruchF1NonNefBundle.globalRoof u
        rw [hirzebruchF1NonNefBundle_globalRoof huP]
        linarith [lt_of_le_of_ne huS.2.1 hne]) (volume_hirzebruchF1_slice_eq_zero (1 / 2))⟩
  rw [MeasureTheory.setIntegral_congr_set hae,
    setIntegral_fin2_region (by norm_num : (0 : ℝ) ≤ 1 / 2) continuous_const (by fun_prop)
      (fun y hy ↦ by linarith [hy.1]) continuous_const]
  simp_rw [show ∀ y : ℝ, ∫ _ in (0 : ℝ)..(1 + y), (1 : ℝ) = 1 + 1 * y + 0 * y ^ 2 from fun y ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
  rw [integral_poly2]; norm_num

/-- **Mandatory Witness 3 (Derivative Identity)**: Chen's directional-derivative formula holds for
the non-nef big bundle `hirzebruchF1NonNefBundle` on $\mathbb{F}_1$ with derivative
`3 * (5 / 4) = 15 / 4`, verified via `hasDerivAt_toricRoofVol`. -/
theorem hirzebruchF1NonNefBundle_hasDerivAt_toricRoofVol :
    HasDerivAt
      (fun t : ℝ ↦
        toricRoofVol 2 (hirzebruchF1Polytope 1 1)
          (fun u ↦ hirzebruchF1NonNefBundle.globalRoof u + t))
      (3 * toricPosDeg 2 (hirzebruchF1Polytope 1 1)
        hirzebruchF1NonNefBundle.globalRoof (fun _ ↦ 1)) 0 ∧
    (3 : ℝ) * toricPosDeg 2 (hirzebruchF1Polytope 1 1)
      hirzebruchF1NonNefBundle.globalRoof (fun _ ↦ 1) = 15 / 4 := by
  have hval : (3 : ℝ) * toricPosDeg 2 (hirzebruchF1Polytope 1 1)
      hirzebruchF1NonNefBundle.globalRoof (fun _ ↦ 1) = 15 / 4 := by
    rw [hirzebruchF1NonNefBundle_toricPosDeg]; norm_num
  have hϑ_meas : AEStronglyMeasurable hirzebruchF1NonNefBundle.globalRoof
      (volume.restrict (hirzebruchF1Polytope 1 1)) :=
    ((by fun_prop : Continuous (fun u : Fin 2 → ℝ ↦ (1 / 2 : ℝ) - u 1)).aestronglyMeasurable
      (μ := volume.restrict (hirzebruchF1Polytope 1 1))).congr
      (by filter_upwards [ae_restrict_mem (isCompact_hirzebruchF1Polytope 1 1).measurableSet]
            with u hu; exact (hirzebruchF1NonNefBundle_globalRoof hu).symm)
  have hzero : volume (hirzebruchF1Polytope 1 1 ∩
      {u | hirzebruchF1NonNefBundle.globalRoof u = 0}) = 0 :=
    measure_mono_null (fun u ⟨hu, h0⟩ ↦ by
      simp only [Set.mem_ofPred_eq] at h0 ⊢
      rw [hirzebruchF1NonNefBundle_globalRoof hu] at h0; linarith)
      (volume_hirzebruchF1_slice_eq_zero (1 / 2))
  have hderiv := hasDerivAt_toricRoofVol_of_bundle hirzebruchF1NonNefBundle hϑ_meas
    (integrableOn_const (C := (1 : ℝ))
      (hs := (isCompact_hirzebruchF1Polytope 1 1).measure_lt_top.ne)) hzero
  refine ⟨?_, hval⟩
  convert hderiv using 1
  · ext t; simp only [mul_one]; rfl
  · norm_num; rfl

/-- Complete summary witness on the Hirzebruch surface $\mathbb{F}_1$:
`hirzebruchF1NonNefBundle` is arithmetically big (`vol̂ = 7 / 8 > 0`) and non-nef
(`ϑ(0, 1) = -1 / 2 < 0`), with positive intersection derivative `3 * toricPosDeg = 15 / 4`,
strictly smaller than the naive full-polytope integral `6 * vol(Δ) = 9`. -/
private theorem hirzebruchF1_nonNef_big_witness :
    hirzebruchF1NonNefBundle.toricArakelovVol = 7 / 8 ∧
    0 < hirzebruchF1NonNefBundle.toricArakelovVol ∧
    hirzebruchF1NonNefBundle.globalRoof ![0, 1] = -(1 / 2 : ℝ) ∧
    hirzebruchF1NonNefBundle.globalRoof ![0, 1] < 0 ∧
    toricPosDeg 2 (hirzebruchF1Polytope 1 1)
      hirzebruchF1NonNefBundle.globalRoof (fun _ ↦ 1) = 5 / 4 ∧
    (6 : ℝ) * ∫ _ in hirzebruchF1Polytope 1 1, (1 : ℝ) = 9 ∧
    (3 : ℝ) * toricPosDeg 2 (hirzebruchF1Polytope 1 1)
      hirzebruchF1NonNefBundle.globalRoof (fun _ ↦ 1) <
      (6 : ℝ) * ∫ _ in hirzebruchF1Polytope 1 1, (1 : ℝ) := by
  have hvol := hirzebruchF1NonNefBundle_toricArakelovVol
  have hneg : hirzebruchF1NonNefBundle.globalRoof ![0, 1] = -(1 / 2 : ℝ) := by
    rw [hirzebruchF1NonNefBundle_globalRoof (by simp [hirzebruchF1Polytope])]; norm_num
  have hdeg := hirzebruchF1NonNefBundle_toricPosDeg
  have hfull : (6 : ℝ) * ∫ _ in hirzebruchF1Polytope 1 1, (1 : ℝ) = 9 := by
    rw [hirzebruchF1Polytope, setIntegral_fin2_region (by norm_num : (0 : ℝ) ≤ 1)
      continuous_const (by fun_prop) (fun y hy ↦ by linarith [hy.1]) continuous_const]
    simp_rw [show ∀ y : ℝ, ∫ _ in (0 : ℝ)..(1 + y), (1 : ℝ) = 1 + 1 * y + 0 * y ^ 2 from fun y ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    rw [integral_poly2]; norm_num
  refine ⟨hvol, by linarith, hneg, by linarith, hdeg, hfull, by rw [hdeg, hfull]; norm_num⟩

end HirzebruchF1Witness

end PaperLib.AlgebraicGeometry.Arakelov
