module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.LowGenusSeries01

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.LowGenusLocal

/-!
# Low-Genus Rooted Orientable Map Generating Series: Genus `2`

This module completes the standard-axiom proof of the Tutte–Arquès–Bender–Canfield generating
series identities for rooted orientable maps in genera `0`, `1`, and `2`:

1. Extracts `[h^2]` and `[h^3]` from the toroidal 2-marked Tutte equation `tutte_eq_1_2` using the
   local `h`-expansion relations in
   `PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.LowGenusLocal`, establishing the exact
   cleared identity for `mapSeries2 1 tutteX tutteYStar tutteYStar`.
2. Evaluates `tutte_eq_2_1` at `y = y*`, proving
   `PaperLib.RootedMap.rootedOrientableMapSeries_two_eq_genusTwoMapSeries` and the combined
   standard-axiom theorem
   `PaperLib.RootedMap.tutte_arques_canfield_rootedOrientableMapSeries_proof`.

## References

* E. R. Canfield, "Calculating the number of rooted maps on a surface," *Congressus Numerantium*
  **76** (1990), 21–34.
* E. A. Bender and E. R. Canfield, "The number of rooted maps on an orientable surface,"
  *Journal of Combinatorial Theory, Series B* **53** (1991), no. 2, 293–299.
-/

public section

namespace PaperLib.RootedMap

open Finset
open scoped PowerSeries

/-! ### 1. Toroidal Two-Marked Diagonal `M_1^{(2)}(x(t); y*, y*)` -/

section ToroidalTwoMarked

private lemma mapSeries2_one_ystar_P_eq :
    let s0 := tutteSigma (tutteYStar (A := ℚ))
    let b0 := mapSeries2 0 (tutteX (A := ℚ)) tutteYStar tutteYStar
    let b1 := hCoeff 1 (mapSeries2 0 tutteX yStarH yStarL)
    let m0 := mapSeries1 1 (tutteX (A := ℚ)) tutteYStar
    let m1 := hCoeff 1 (mapSeries1 1 tutteX yStarH)
    let m2 := hCoeff 2 (mapSeries1 1 tutteX yStarH)
    let m3 := hCoeff 3 (mapSeries1 1 tutteX yStarH)
    let d0 := mapSeries3 0 (tutteX (A := ℚ)) tutteYStar tutteYStar tutteYStar
    let d1 := hCoeff 1 (mapSeries3 0 tutteX yStarH yStarL yStarH)
    let P0 : ℚ⟦X⟧ := tutteYStar ^ 2 * (2 * b0 * m0 + d0) +
      tutteYStar ^ 2 * (m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2)
    let P1 : ℚ⟦X⟧ := 2 * tutteYStar * (2 * b0 * m0 + d0) +
      tutteYStar ^ 2 * (2 * b0 * m1 + 2 * b1 * m0 + d1) +
      tutteYStar * (m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2) +
      tutteYStar ^ 2 * (m1 + 2 * tutteYStar * m2 + tutteYStar ^ 2 * m3)
    s0 * mapSeries2 1 (tutteX (A := ℚ)) tutteYStar tutteYStar =
      tutteX * (tutteYStar * (tutteYStar - 1) * P1 + P0) := by
  intro s0 b0 b1 m0 m1 m2 m3 d0 d1 P0 P1
  have he : ∀ q : ℚ, PowerSeries.C (algebraMap ℚ ℚ q) = qC q := fun _ ↦ rfl
  have hsig := sigma_hCoeff_relations
  have hb := b_hCoeff_relations
  have hm := m_hCoeff_relations
  have hc := c_hCoeff_relations
  have hy : tutteF1 * (tutteYStar (A := ℚ)) = 1 := tutteF1_mul_tutteYStar
  have h12 := tutte_eq_1_2 (A := Polynomial ℚ) constantCoeff_tutteX yStarH yStarL
  change tutteL yStarH * mapSeries2 1 tutteX yStarH yStarL = _ at h12
  rw [tutteL_eq yStarH] at h12
  have hsp := sq_sub_mul_splitSeries (fun n m ↦ (qC (c1 1 n m) : (Polynomial ℚ)⟦X⟧))
    constantCoeff_tutteX yStarH yStarL
  change (yStarH - yStarL) ^ 2 * splitSeries (fun n m ↦ qC (c1 1 n m)) tutteX yStarH yStarL =
    yStarH * yStarL *
      (yStarH ^ 2 * mapSeries1 1 tutteX yStarH -
        (2 * yStarH - yStarL) * yStarL * mapSeries1 1 tutteX yStarL -
        (yStarH - yStarL) * yStarL *
          eulerSeries (fun n m ↦ qC (c1 1 n m)) tutteX yStarL) at hsp
  have hdiff_y : yStarH - yStarL = hVar := by ring
  rw [hdiff_y] at hsp
  have h1_sub : 1 - tutteF1 * yStarH = -liftQ tutteF1 * hVar := by
    have hyl : tutteF1 * yStarL = 1 := by rw [← liftQ_tutteF1, ← map_mul, hy, map_one]
    rw [liftQ_tutteF1]
    linear_combination -hyl
  have hlift_qC : ∀ q : ℚ, (qC q : (Polynomial ℚ)⟦X⟧) = liftQ (qC q) := fun q ↦ by
    rw [qC_def, qC_def, liftQ_def, PowerSeries.map_C]
    rfl
  have hm11L : mapSeries1 1 tutteX yStarL = liftQ m0 := by
    dsimp only [m0]
    simp_rw [mapSeries1_def]
    refine PowerSeries.ext fun N ↦ ?_
    rw [PowerSeries.coeff_map, coeff_evalAtX, coeff_evalAtX, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpoly : poly1 (A := Polynomial ℚ) 1 n yStarL =
        liftQ (poly1 (A := ℚ) 1 n tutteYStar) := by
      simp_rw [poly1_def]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
      rw [map_mul, map_pow, hlift_qC]
    rw [hpoly, ← liftQ_tutteX, ← map_pow, ← map_mul, PowerSeries.coeff_map]
  have heulL : eulerSeries (fun n m ↦ (qC (c1 1 n m) : (Polynomial ℚ)⟦X⟧)) tutteX yStarL =
      liftQ (tutteYStar * m1) := by
    rw [← eulerSeries_one_ystar]
    simp_rw [eulerSeries_def]
    refine PowerSeries.ext fun N ↦ ?_
    rw [PowerSeries.coeff_map, coeff_evalAtX, coeff_evalAtX, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsum : (∑ m ∈ Finset.range (2 * n + 1),
        (qC (c1 1 n m) : (Polynomial ℚ)⟦X⟧) * ((m : (Polynomial ℚ)⟦X⟧) * yStarL ^ m)) =
        liftQ (∑ m ∈ Finset.range (2 * n + 1),
          (qC (c1 1 n m) : ℚ⟦X⟧) * ((m : ℚ⟦X⟧) * tutteYStar ^ m)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_natCast, hlift_qC]
    rw [hsum, ← liftQ_tutteX, ← map_pow, ← map_mul, PowerSeries.coeff_map]
  have hm12_1L : mapSeries2 1 tutteX 1 yStarL = liftQ (mapSeries2 1 tutteX 1 tutteYStar) := by
    simp_rw [mapSeries2_def]
    refine PowerSeries.ext fun N ↦ ?_
    rw [PowerSeries.coeff_map, coeff_evalAtX, coeff_evalAtX, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpoly : poly2 (A := Polynomial ℚ) 1 n 1 yStarL =
        liftQ (poly2 (A := ℚ) 1 n 1 tutteYStar) := by
      simp_rw [poly2_def]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_one, hlift_qC]
    rw [hpoly, ← liftQ_tutteX, ← map_pow, ← map_mul, PowerSeries.coeff_map]
  set B12 := mapSeries2 1 (tutteX (A := ℚ)) 1 tutteYStar
  set J : (Polynomial ℚ)⟦X⟧ :=
    yStarH ^ 2 * mapSeries1 1 tutteX yStarH -
      (2 * yStarH - yStarL) * yStarL * liftQ m0 -
      hVar * yStarL * liftQ (tutteYStar * m1)
  set K : (Polynomial ℚ)⟦X⟧ :=
    liftQ tutteX * (liftQ (tutteYStar - 1) + hVar) *
      (hVar ^ 2 * yStarH ^ 2 *
        (2 * mapSeries2 0 tutteX yStarH yStarL * mapSeries1 1 tutteX yStarH +
          mapSeries3 0 tutteX yStarH yStarL yStarH) +
        yStarH * yStarL * J)
  have h12_h2 : -(hVar ^ 3 * (liftQ tutteF1 * tutteSigma yStarH *
      mapSeries2 1 tutteX yStarH yStarL)) =
      hVar ^ 2 * (liftQ (tutteX * tutteYStar * B12) + hVar * liftQ (tutteX * B12)) - K := by
    have hmul := congrArg (fun z : (Polynomial ℚ)⟦X⟧ ↦ hVar ^ 2 * z) h12
    rw [h1_sub] at hmul
    rw [hm11L, heulL] at hsp
    rw [hm12_1L] at hmul
    have hlhs : hVar ^ 2 * (-liftQ tutteF1 * hVar * tutteSigma yStarH *
        mapSeries2 1 tutteX yStarH yStarL) =
        -(hVar ^ 3 * (liftQ tutteF1 * tutteSigma yStarH *
          mapSeries2 1 tutteX yStarH yStarL)) := by ring
    have hrhs : hVar ^ 2 * (tutteX * yStarH * liftQ B12 -
        tutteX * (yStarH - 1) *
          (yStarH ^ 2 * (2 * mapSeries2 0 tutteX yStarH yStarL * mapSeries1 1 tutteX yStarH +
              mapSeries3 0 tutteX yStarH yStarL yStarH) +
            splitSeries (fun n m ↦ qC (c1 1 n m)) tutteX yStarH yStarL)) =
        hVar ^ 2 * (liftQ (tutteX * tutteYStar * B12) + hVar * liftQ (tutteX * B12)) - K := by
      have hlift1 : liftQ (tutteX * tutteYStar * B12) = tutteX * yStarL * liftQ B12 := by
        rw [map_mul, map_mul, liftQ_tutteX]
      have hlift2 : liftQ (tutteX * B12) = tutteX * liftQ B12 := by
        rw [map_mul, liftQ_tutteX]
      have hlift3 : liftQ (tutteYStar - 1) + hVar = yStarH - 1 := by
        rw [map_sub, map_one]
        change liftQ tutteYStar - 1 + hVar = liftQ tutteYStar + hVar - 1
        ring
      have hyH_eq : yStarH = yStarL + hVar := rfl
      calc
        _ = hVar ^ 2 * (tutteX * yStarH * liftQ B12) -
            tutteX * (yStarH - 1) *
              (hVar ^ 2 * yStarH ^ 2 *
                (2 * mapSeries2 0 tutteX yStarH yStarL * mapSeries1 1 tutteX yStarH +
                  mapSeries3 0 tutteX yStarH yStarL yStarH) +
                hVar ^ 2 * splitSeries (fun n m ↦ qC (c1 1 n m)) tutteX yStarH yStarL) := by ring
        _ = hVar ^ 2 * (tutteX * yStarH * liftQ B12) -
            tutteX * (yStarH - 1) *
              (hVar ^ 2 * yStarH ^ 2 *
                (2 * mapSeries2 0 tutteX yStarH yStarL * mapSeries1 1 tutteX yStarH +
                  mapSeries3 0 tutteX yStarH yStarL yStarH) +
                yStarH * yStarL * J) := by rw [hsp]
        _ = _ := by
            dsimp only [K]
            rw [hlift1, hlift2, liftQ_tutteX, hlift3]
            linear_combination hVar ^ 2 * tutteX * liftQ B12 * hyH_eq
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hK2 : tutteX * tutteYStar * B12 = hCoeff 2 K := by
    have h2 := congrArg (hCoeff 2) h12_h2
    rw [hCoeff_neg, pow_succ', mul_assoc, hCoeff_hVar_mul_succ, sq, mul_assoc,
      hCoeff_hVar_mul_succ, hCoeff_hVar_mul_zero, neg_zero, hCoeff_sub,
      mul_assoc, hCoeff_hVar_mul_succ, hCoeff_hVar_mul_succ,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero] at h2
    exact sub_eq_zero.mp h2.symm
  have hK3 : -(tutteF1 * s0 * mapSeries2 1 tutteX tutteYStar tutteYStar) =
      tutteX * B12 - hCoeff 3 K := by
    have h3 := congrArg (hCoeff 3) h12_h2
    have hm12_0 : hCoeff 0 (mapSeries2 1 tutteX yStarH yStarL) =
        mapSeries2 1 tutteX tutteYStar tutteYStar := by
      rw [hCoeff_zero_eq_evalPoly, evalPoly_mapSeries2 _ he _ constantCoeff_tutteX, evalPoly_tutteX,
        evalPoly_zero_yStarH, evalPoly_zero_yStarL]
    rw [hCoeff_neg, pow_succ', mul_assoc, hCoeff_hVar_mul_succ, sq, mul_assoc,
      hCoeff_hVar_mul_succ, hCoeff_hVar_mul_succ, hCoeff_mul_zero, hCoeff_mul_zero,
      hCoeff_liftQ_zero, hsig.1, hm12_0, hCoeff_sub,
      mul_assoc hVar, hCoeff_hVar_mul_succ, hCoeff_hVar_mul_succ,
      hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ, hCoeff_liftQ_zero] at h3
    exact h3
  have hM12_K : s0 * mapSeries2 1 tutteX tutteYStar tutteYStar =
      tutteYStar * hCoeff 3 K - hCoeff 2 K := by
    linear_combination
      -tutteYStar * hK3 - hK2
      - s0 * mapSeries2 1 tutteX tutteYStar tutteYStar * hy
  have hy2 : yStarH ^ 2 = liftQ (tutteYStar ^ 2) + hVar * (liftQ (2 * tutteYStar) + hVar) := by
    simp only [yStarH_def, map_mul, map_pow, map_ofNat]; ring
  have hlin : (2 * yStarH - yStarL) * yStarL * liftQ m0 =
      liftQ (tutteYStar ^ 2 * m0) + hVar * liftQ (2 * tutteYStar * m0) := by
    simp only [yStarH_def, yStarL_def, map_mul, map_pow, map_ofNat]; ring
  have h3J : hVar * yStarL * liftQ (tutteYStar * m1) = hVar * liftQ (tutteYStar ^ 2 * m1) := by
    simp only [yStarL_def, map_mul, map_pow]; ring
  have hJ0 : hCoeff 0 J = 0 := by
    dsimp only [J]
    rw [hCoeff_sub, hCoeff_sub, hy2, hlin, h3J, hCoeff_mul_zero, hCoeff_add, hCoeff_liftQ_zero,
      hCoeff_hVar_mul_zero, add_zero, hm.1, hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero,
      add_zero, hCoeff_hVar_mul_zero]
    ring
  have hJ1 : hCoeff 1 J = 0 := by
    dsimp only [J]
    rw [hCoeff_sub, hCoeff_sub, hy2, hlin, h3J, hCoeff_mul_one, hCoeff_add, hCoeff_liftQ_zero,
      hCoeff_hVar_mul_zero, add_zero, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_zero, add_zero, hm.1, hCoeff_add,
      hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ, hCoeff_liftQ_zero,
      hCoeff_hVar_mul_succ, hCoeff_liftQ_zero]
    ring
  have hJ2 : hCoeff 2 J = m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2 := by
    dsimp only [J]
    rw [hCoeff_sub, hCoeff_sub, hy2, hlin, h3J, hCoeff_mul_two, hCoeff_add, hCoeff_liftQ_zero,
      hCoeff_hVar_mul_zero, add_zero, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_zero, add_zero, hCoeff_add, hCoeff_liftQ_succ,
      zero_add, hCoeff_hVar_mul_succ, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_one,
      hm.1, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ, hCoeff_liftQ_succ,
      hCoeff_hVar_mul_succ, hCoeff_liftQ_succ]
    ring
  have hJ3 : hCoeff 3 J = m1 + 2 * tutteYStar * m2 + tutteYStar ^ 2 * m3 := by
    dsimp only [J]
    rw [hCoeff_sub, hCoeff_sub, hy2, hlin, h3J, hCoeff_mul_three, hCoeff_add, hCoeff_liftQ_zero,
      hCoeff_hVar_mul_zero, add_zero, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_zero, add_zero, hCoeff_add, hCoeff_liftQ_succ,
      zero_add, hCoeff_hVar_mul_succ, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_one,
      hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ, hCoeff_add, hCoeff_liftQ_succ,
      zero_add, hCoeff_hVar_ge_two, hm.1, hCoeff_add, hCoeff_liftQ_succ, zero_add,
      hCoeff_hVar_mul_succ, hCoeff_liftQ_succ, hCoeff_hVar_mul_succ, hCoeff_liftQ_succ]
    ring
  set QK : (Polynomial ℚ)⟦X⟧ :=
    hVar ^ 2 * yStarH ^ 2 *
      (2 * mapSeries2 0 tutteX yStarH yStarL * mapSeries1 1 tutteX yStarH +
        mapSeries3 0 tutteX yStarH yStarL yStarH) +
      yStarH * yStarL * J
  have hyHL : yStarH * yStarL = liftQ (tutteYStar ^ 2) + hVar * liftQ tutteYStar := by
    simp only [yStarH_def, yStarL_def, map_pow]; ring
  have hQK2 : hCoeff 2 QK = P0 := by
    have hleft : hCoeff 2 (hVar ^ 2 * (yStarH ^ 2 *
        (2 * mapSeries2 0 tutteX yStarH yStarL * mapSeries1 1 tutteX yStarH +
          mapSeries3 0 tutteX yStarH yStarL yStarH))) =
        tutteYStar ^ 2 * (2 * b0 * m0 + d0) := by
      rw [sq, mul_assoc, hCoeff_hVar_mul_succ, hCoeff_hVar_mul_succ, hCoeff_mul_zero,
        sq, hCoeff_mul_zero, hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_zero, add_zero,
        hCoeff_add, hCoeff_mul_zero, hCoeff_mul_zero,
        show hCoeff 0 (2 : (Polynomial ℚ)⟦X⟧) = 2 by
          rw [show (2 : (Polynomial ℚ)⟦X⟧) = liftQ 2 by rw [map_ofNat], hCoeff_liftQ_zero],
        hb.1, hm.1, hc.1]
      ring
    have hright : hCoeff 2 (yStarH * yStarL * J) =
        tutteYStar ^ 2 * (m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2) := by
      rw [hyHL, hCoeff_mul_two, hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero,
        hJ2, hJ1, hJ0, mul_zero, mul_zero, add_zero, add_zero]
    dsimp only [QK]
    rw [hCoeff_add, mul_assoc (hVar ^ 2), hleft, hright]
  have hQK3 : hCoeff 3 QK = P1 := by
    have hleft : hCoeff 3 (hVar ^ 2 * (yStarH ^ 2 *
        (2 * mapSeries2 0 tutteX yStarH yStarL * mapSeries1 1 tutteX yStarH +
          mapSeries3 0 tutteX yStarH yStarL yStarH))) =
        2 * tutteYStar * (2 * b0 * m0 + d0) +
          tutteYStar ^ 2 * (2 * b0 * m1 + 2 * b1 * m0 + d1) := by
      have hy2_0 : hCoeff 0 (yStarH ^ 2) = tutteYStar ^ 2 := by
        rw [hy2, hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
      have hy2_1 : hCoeff 1 (yStarH ^ 2) = 2 * tutteYStar := by
        rw [hy2, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
          hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_zero, add_zero]
      have h2bm0 : hCoeff 0 (2 * mapSeries2 0 tutteX yStarH yStarL *
          mapSeries1 1 tutteX yStarH) = 2 * b0 * m0 := by
        rw [hCoeff_mul_zero, show (2 : (Polynomial ℚ)⟦X⟧) = liftQ 2 by rw [map_ofNat],
          hCoeff_liftQ_mul, hb.1, hm.1]
      have h2bm1 : hCoeff 1 (2 * mapSeries2 0 tutteX yStarH yStarL *
          mapSeries1 1 tutteX yStarH) = 2 * b0 * m1 + 2 * b1 * m0 := by
        rw [hCoeff_mul_one, show (2 : (Polynomial ℚ)⟦X⟧) = liftQ 2 by rw [map_ofNat],
          hCoeff_liftQ_mul, hCoeff_liftQ_mul, hb.1, hm.1]
      rw [sq, mul_assoc, hCoeff_hVar_mul_succ, hCoeff_hVar_mul_succ, hCoeff_mul_one,
        hy2_0, hy2_1, hCoeff_add, hCoeff_add, h2bm1, h2bm0, hc.1]
      ring
    have hright : hCoeff 3 (yStarH * yStarL * J) =
        tutteYStar * (m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2) +
          tutteYStar ^ 2 * (m1 + 2 * tutteYStar * m2 + tutteYStar ^ 2 * m3) := by
      rw [hyHL, hCoeff_mul_three, hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero,
        hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ, hCoeff_liftQ_zero,
        hJ3, hJ2, hJ1, hJ0, mul_zero, mul_zero, add_zero, add_zero]
      ring
    dsimp only [QK, P1]
    rw [hCoeff_add, mul_assoc (hVar ^ 2), hleft, hright]
    ring
  have hQK1 : hCoeff 1 QK = 0 := by
    dsimp only [QK]
    rw [hCoeff_add, mul_assoc (hVar ^ 2), sq, mul_assoc, hCoeff_hVar_mul_succ,
      hCoeff_hVar_mul_zero, zero_add, hCoeff_mul_one, hJ1, hJ0, mul_zero, mul_zero, add_zero]
  have hQK0 : hCoeff 0 QK = 0 := by
    dsimp only [QK]
    rw [hCoeff_add, mul_assoc (hVar ^ 2), sq, mul_assoc, hCoeff_hVar_mul_zero, zero_add,
      hCoeff_mul_zero, hJ0, mul_zero]
  have hK2_val : hCoeff 2 K = tutteX * (tutteYStar - 1) * P0 := by
    dsimp only [K]
    rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_two, hCoeff_add, hCoeff_liftQ_zero,
      hCoeff_hVar_zero, add_zero, hQK2, hQK1, hQK0, mul_zero, mul_zero, add_zero, add_zero]
    ring
  have hK3_val : hCoeff 3 K = tutteX * ((tutteYStar - 1) * P1 + P0) := by
    have hlin0 : hCoeff 0 (liftQ (tutteYStar - 1) + hVar) = tutteYStar - 1 := by
      rw [hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_zero, add_zero]
    have hlin1 : hCoeff 1 (liftQ (tutteYStar - 1) + hVar) = 1 := by
      rw [hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_one]
    dsimp only [K]
    rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_three, hlin0, hlin1, hQK3, hQK2, hQK1, hQK0]
    ring
  rw [hM12_K, hK2_val, hK3_val]
  ring

private lemma mapSeries2_one_ystar_poly (t : ℚ⟦X⟧) :
    let F1 := 1 - t
    let F2 := 1 - 2 * t
    let F3 := 1 - 3 * t
    let R := 1 - 6 * t
    let x := t * F3
    let qm1 := 4 * t ^ 2 - 37 * t ^ 3 + 134 * t ^ 4 - 231 * t ^ 5 + 178 * t ^ 6 - 48 * t ^ 7
    let qm2 := 6 * t ^ 2 - 30 * t ^ 3 - 91 * t ^ 4 + 1019 * t ^ 5 - 3011 * t ^ 6 +
      4103 * t ^ 7 - 2656 * t ^ 8 + 660 * t ^ 9
    let qm3 := 4 * t ^ 2 + 59 * t ^ 3 - 1061 * t ^ 4 + 5590 * t ^ 5 - 12331 * t ^ 6 +
      3085 * t ^ 7 + 41711 * t ^ 8 - 92494 * t ^ 9 + 91345 * t ^ 10 - 44704 * t ^ 11 +
      8796 * t ^ 12
    let qc0 := 6 * t ^ 2 - 50 * t ^ 3 + 142 * t ^ 4 - 158 * t ^ 5 + 60 * t ^ 6
    let qc1 := 16 * t ^ 2 - 128 * t ^ 3 + 36 * t ^ 4 + 2776 * t ^ 5 - 12208 * t ^ 6 +
      24216 * t ^ 7 - 25460 * t ^ 8 + 13776 * t ^ 9 - 3024 * t ^ 10
    let qJ2 := F1 ^ 2 * (F2 ^ 3 * R ^ 3 * (t ^ 2 * F3)) + 2 * F1 * (F2 * R ^ 2 * qm1) +
      F2 * R * qm2
    let qJ3 := F1 ^ 2 * (F2 * R ^ 2 * qm1) + 2 * F1 * (F2 * R * qm2) + qm3
    let qP0 := F1 ^ 2 * (2 * F2 ^ 2 * R * (t ^ 3 * F1 ^ 2 * F3) + F2 ^ 2 * R * qc0) + qJ2
    let qP1 := 2 * F1 ^ 3 * (2 * F2 ^ 2 * R * (t ^ 3 * F1 ^ 2 * F3) + F2 ^ 2 * R * qc0) +
      F1 ^ 2 * (2 * t * F1 ^ 2 * qm1 + 2 * F2 ^ 2 * (t ^ 3 * F1 ^ 3 * (1 + 4 * t) * F3) + qc1) +
      F1 * qJ2 + qJ3
    x * (t * qP1 + F1 ^ 2 * qP0) =
      F1 ^ 4 * (21 * t ^ 3 - 379 * t ^ 4 + 3041 * t ^ 5 - 14194 * t ^ 6 + 41987 * t ^ 7 -
        79699 * t ^ 8 + 93083 * t ^ 9 - 59808 * t ^ 10 + 15948 * t ^ 11) := by
  dsimp only
  ring

private lemma mapSeries2_one_ystar_comb
    (t x F1 F2 R s0 yStar M12 P0 P1 qP0 qP1 : ℚ⟦X⟧)
    (hM12_P : s0 * M12 = x * (yStar * (yStar - 1) * P1 + P0))
    (hs0_sq : F1 ^ 2 * s0 ^ 2 = F2 * R)
    (hy_sub : F1 ^ 2 * (yStar * (yStar - 1)) = t)
    (hP0_num : F1 ^ 4 * F2 ^ 3 * R ^ 6 * (P0 * s0) = qP0)
    (hP1_num : F1 ^ 4 * F2 ^ 3 * R ^ 6 * (P1 * s0) = qP1) :
    F1 ^ 4 * (F2 ^ 4 * R ^ 7 * M12) = x * (t * qP1 + F1 ^ 2 * qP0) := by
  linear_combination
    F1 ^ 6 * F2 ^ 3 * R ^ 6 * s0 * hM12_P
    - F1 ^ 4 * F2 ^ 3 * R ^ 6 * M12 * hs0_sq
    + x * F1 ^ 4 * F2 ^ 3 * R ^ 6 * (P1 * s0) * hy_sub
    + x * t * hP1_num
    + x * F1 ^ 2 * hP0_num

/-- Exact cleared-denominator value of the toroidal 2-marked diagonal `M_1^{(2)}(x(t); y*, y*)`. -/
theorem mapSeries2_one_ystar_ystar :
    tutteF2 ^ 4 * tutteR ^ 7 * mapSeries2 1 (tutteX (A := ℚ)) tutteYStar tutteYStar =
      21 * PowerSeries.X ^ 3 - 379 * PowerSeries.X ^ 4 + 3041 * PowerSeries.X ^ 5 -
        14194 * PowerSeries.X ^ 6 + 41987 * PowerSeries.X ^ 7 - 79699 * PowerSeries.X ^ 8 +
        93083 * PowerSeries.X ^ 9 - 59808 * PowerSeries.X ^ 10 + 15948 * PowerSeries.X ^ 11 := by
  have hsig := sigma_hCoeff_relations
  have hb := b_hCoeff_relations
  have hm := m_hCoeff_relations
  have hc := c_hCoeff_relations
  have hM12_P := mapSeries2_one_ystar_P_eq
  set s0 := tutteSigma (tutteYStar (A := ℚ))
  set b0 := mapSeries2 0 (tutteX (A := ℚ)) tutteYStar tutteYStar
  set b1 := hCoeff 1 (mapSeries2 0 tutteX yStarH yStarL)
  set m0 := mapSeries1 1 (tutteX (A := ℚ)) tutteYStar
  set m1 := hCoeff 1 (mapSeries1 1 tutteX yStarH)
  set m2 := hCoeff 2 (mapSeries1 1 tutteX yStarH)
  set m3 := hCoeff 3 (mapSeries1 1 tutteX yStarH)
  set d0 := mapSeries3 0 (tutteX (A := ℚ)) tutteYStar tutteYStar tutteYStar
  set d1 := hCoeff 1 (mapSeries3 0 tutteX yStarH yStarL yStarH)
  set P0 : ℚ⟦X⟧ := tutteYStar ^ 2 * (2 * b0 * m0 + d0) +
    tutteYStar ^ 2 * (m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2)
  set P1 : ℚ⟦X⟧ := 2 * tutteYStar * (2 * b0 * m0 + d0) +
    tutteYStar ^ 2 * (2 * b0 * m1 + 2 * b1 * m0 + d1) +
    tutteYStar * (m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2) +
    tutteYStar ^ 2 * (m1 + 2 * tutteYStar * m2 + tutteYStar ^ 2 * m3)
  have hy : tutteF1 * (tutteYStar (A := ℚ)) = 1 := tutteF1_mul_tutteYStar
  have hm0_s := hm.2.1
  have hm1_s := hm.2.2.1
  have hm2_s := hm.2.2.2.1
  have hm3_s := hm.2.2.2.2
  have hb0_s := hb.2.1
  have hb1_s := hb.2.2
  have hc0_s := hc.2.1
  have hc1_s := hc.2.2
  have hs0_sq := hsig.2.1
  set t : ℚ⟦X⟧ := PowerSeries.X
  set qm1 : ℚ⟦X⟧ := 4 * t ^ 2 - 37 * t ^ 3 + 134 * t ^ 4 - 231 * t ^ 5 + 178 * t ^ 6 - 48 * t ^ 7
  set qm2 : ℚ⟦X⟧ := 6 * t ^ 2 - 30 * t ^ 3 - 91 * t ^ 4 + 1019 * t ^ 5 - 3011 * t ^ 6 +
    4103 * t ^ 7 - 2656 * t ^ 8 + 660 * t ^ 9
  set qm3 : ℚ⟦X⟧ := 4 * t ^ 2 + 59 * t ^ 3 - 1061 * t ^ 4 + 5590 * t ^ 5 - 12331 * t ^ 6 +
    3085 * t ^ 7 + 41711 * t ^ 8 - 92494 * t ^ 9 + 91345 * t ^ 10 - 44704 * t ^ 11 +
    8796 * t ^ 12
  set qc0 : ℚ⟦X⟧ := 6 * t ^ 2 - 50 * t ^ 3 + 142 * t ^ 4 - 158 * t ^ 5 + 60 * t ^ 6
  set qc1 : ℚ⟦X⟧ := 16 * t ^ 2 - 128 * t ^ 3 + 36 * t ^ 4 + 2776 * t ^ 5 - 12208 * t ^ 6 +
    24216 * t ^ 7 - 25460 * t ^ 8 + 13776 * t ^ 9 - 3024 * t ^ 10
  have hb0m0 : tutteF2 * tutteR ^ 5 * (b0 * m0 * s0) = t ^ 3 * tutteF1 ^ 2 * tutteF3 := by
    linear_combination tutteR ^ 3 * m0 * s0 * hb0_s + t * tutteF1 ^ 2 * hm0_s
  have hb0m1 : tutteF2 ^ 3 * tutteR ^ 6 * (b0 * m1 * s0) = t * tutteF1 ^ 2 * qm1 := by
    linear_combination tutteF2 ^ 2 * tutteR ^ 4 * m1 * s0 * hb0_s + t * tutteF1 ^ 2 * hm1_s
  have hb1m0 : tutteF2 * tutteR ^ 6 * (b1 * m0 * s0) =
      t ^ 3 * tutteF1 ^ 3 * (1 + 4 * t) * tutteF3 := by
    linear_combination tutteR ^ 3 * m0 * s0 * hb1_s + t * tutteF1 ^ 3 * (1 + 4 * t) * hm0_s
  set qJ2 : ℚ⟦X⟧ := tutteF1 ^ 2 * (tutteF2 ^ 3 * tutteR ^ 3 * (t ^ 2 * tutteF3)) +
    2 * tutteF1 * (tutteF2 * tutteR ^ 2 * qm1) + tutteF2 * tutteR * qm2
  set qJ3 : ℚ⟦X⟧ := tutteF1 ^ 2 * (tutteF2 * tutteR ^ 2 * qm1) +
    2 * tutteF1 * (tutteF2 * tutteR * qm2) + qm3
  have hJ2_num : tutteF1 ^ 2 * tutteF2 ^ 3 * tutteR ^ 6 *
      ((m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2) * s0) = qJ2 := by
    linear_combination
      tutteF1 ^ 2 * tutteF2 ^ 3 * tutteR ^ 3 * hm0_s
      + 2 * tutteF1 * tutteF2 * tutteR ^ 2 * hm1_s
      + tutteF2 * tutteR * hm2_s
      + 2 * tutteF1 * tutteF2 ^ 3 * tutteR ^ 6 * m1 * s0 * hy
      + tutteF2 ^ 3 * tutteR ^ 6 * m2 * s0 * (tutteF1 * tutteYStar + 1) * hy
  have hJ3_num : tutteF1 ^ 2 * tutteF2 ^ 3 * tutteR ^ 6 *
      ((m1 + 2 * tutteYStar * m2 + tutteYStar ^ 2 * m3) * s0) = qJ3 := by
    linear_combination
      tutteF1 ^ 2 * tutteF2 * tutteR ^ 2 * hm1_s
      + 2 * tutteF1 * tutteF2 * tutteR * hm2_s
      + hm3_s
      + 2 * tutteF1 * tutteF2 ^ 3 * tutteR ^ 6 * m2 * s0 * hy
      + tutteF2 ^ 3 * tutteR ^ 6 * m3 * s0 * (tutteF1 * tutteYStar + 1) * hy
  set qP0 : ℚ⟦X⟧ := tutteF1 ^ 2 * (2 * tutteF2 ^ 2 * tutteR * (t ^ 3 * tutteF1 ^ 2 * tutteF3) +
    tutteF2 ^ 2 * tutteR * qc0) + qJ2
  set qP1 : ℚ⟦X⟧ := 2 * tutteF1 ^ 3 * (2 * tutteF2 ^ 2 * tutteR * (t ^ 3 * tutteF1 ^ 2 * tutteF3) +
    tutteF2 ^ 2 * tutteR * qc0) +
    tutteF1 ^ 2 * (2 * t * tutteF1 ^ 2 * qm1 +
      2 * tutteF2 ^ 2 * (t ^ 3 * tutteF1 ^ 3 * (1 + 4 * t) * tutteF3) + qc1) +
    tutteF1 * qJ2 + qJ3
  have hP0_num : tutteF1 ^ 4 * tutteF2 ^ 3 * tutteR ^ 6 * (P0 * s0) = qP0 := by
    dsimp only [P0]
    linear_combination
      2 * tutteF1 ^ 2 * tutteF2 ^ 2 * tutteR * hb0m0
      + tutteF1 ^ 2 * tutteF2 ^ 2 * tutteR * hc0_s
      + hJ2_num
      + tutteF1 ^ 2 * tutteF2 ^ 3 * tutteR ^ 6 * (2 * b0 * m0 + d0) * s0 *
          (tutteF1 * tutteYStar + 1) * hy
      + tutteF1 ^ 2 * tutteF2 ^ 3 * tutteR ^ 6 *
          (m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2) * s0 * (tutteF1 * tutteYStar + 1) * hy
  have hP1_num : tutteF1 ^ 4 * tutteF2 ^ 3 * tutteR ^ 6 * (P1 * s0) = qP1 := by
    dsimp only [P1]
    linear_combination
      4 * tutteF1 ^ 3 * tutteF2 ^ 2 * tutteR * hb0m0
      + 2 * tutteF1 ^ 3 * tutteF2 ^ 2 * tutteR * hc0_s
      + 2 * tutteF1 ^ 2 * hb0m1
      + 2 * tutteF1 ^ 2 * tutteF2 ^ 2 * hb1m0
      + tutteF1 ^ 2 * hc1_s
      + tutteF1 * hJ2_num
      + hJ3_num
      + 2 * tutteF1 ^ 3 * tutteF2 ^ 3 * tutteR ^ 6 * (2 * b0 * m0 + d0) * s0 * hy
      + tutteF1 ^ 2 * tutteF2 ^ 3 * tutteR ^ 6 * (2 * b0 * m1 + 2 * b1 * m0 + d1) * s0 *
          (tutteF1 * tutteYStar + 1) * hy
      + tutteF1 ^ 3 * tutteF2 ^ 3 * tutteR ^ 6 *
          (m0 + 2 * tutteYStar * m1 + tutteYStar ^ 2 * m2) * s0 * hy
      + tutteF1 ^ 2 * tutteF2 ^ 3 * tutteR ^ 6 *
          (m1 + 2 * tutteYStar * m2 + tutteYStar ^ 2 * m3) * s0 * (tutteF1 * tutteYStar + 1) * hy
  have hy_sub : tutteF1 ^ 2 * (tutteYStar * (tutteYStar - 1)) = t := by
    linear_combination (tutteF1 * tutteYStar + 1 - tutteF1) * hy
  have huF1_4 : IsUnit (tutteF1 ^ 4 : ℚ⟦X⟧) := isUnit_tutteF1_Q.pow 4
  apply huF1_4.mul_left_cancel
  have hcomb : tutteF1 ^ 4 *
      (tutteF2 ^ 4 * tutteR ^ 7 * mapSeries2 1 (tutteX (A := ℚ)) tutteYStar tutteYStar) =
      tutteX * (t * qP1 + tutteF1 ^ 2 * qP0) :=
    mapSeries2_one_ystar_comb t tutteX tutteF1 tutteF2 tutteR s0 tutteYStar
      (mapSeries2 1 (tutteX (A := ℚ)) tutteYStar tutteYStar) P0 P1 qP0 qP1
      hM12_P hs0_sq hy_sub hP0_num hP1_num
  exact hcomb.trans (mapSeries2_one_ystar_poly t)

end ToroidalTwoMarked

/-! ### 2. Step 6: Genus-`2` Generating Series `G_2` and Combined Low-Genus Theorem -/

section Step6GenusTwo

/-- Cleared `t`-parametrized genus-`2` generating-series identity. -/
theorem tutteR_pow_mul_mapSeries1_two_one :
    tutteR ^ 7 * tutteF2 ^ 4 * mapSeries1 2 (tutteX (A := ℚ)) 1 =
      PowerSeries.X ^ 4 * tutteF3 ^ 2 *
        (21 - 210 * PowerSeries.X + 885 * PowerSeries.X ^ 2 -
          1908 * PowerSeries.X ^ 3 + 1764 * PowerSeries.X ^ 4) := by
  have h21 := tutte_eq_2_1 (A := ℚ) constantCoeff_tutteX (tutteYStar (A := ℚ))
  change tutteL tutteYStar * mapSeries1 2 tutteX tutteYStar = _ at h21
  rw [tutteL_eq, tutteF1_mul_tutteYStar, sub_self, zero_mul, zero_mul] at h21
  have hsig := sigma_hCoeff_relations
  have hm := m_hCoeff_relations
  have hm12 := mapSeries2_one_ystar_ystar
  have hy : tutteF1 * (tutteYStar (A := ℚ)) = 1 := tutteF1_mul_tutteYStar
  have hm0_sq : tutteF2 * tutteR ^ 7 * (mapSeries1 1 (tutteX (A := ℚ)) tutteYStar) ^ 2 =
      PowerSeries.X ^ 4 * tutteF1 ^ 2 * tutteF3 ^ 2 := by
    set m0 := mapSeries1 1 (tutteX (A := ℚ)) tutteYStar
    set s0 := tutteSigma (tutteYStar (A := ℚ))
    linear_combination
      tutteF1 ^ 2 * (tutteR ^ 3 * m0 * s0 + PowerSeries.X ^ 2 * tutteF3) * hm.2.1
      - tutteR ^ 6 * m0 ^ 2 * hsig.2.1
  have hy_sub : tutteF1 ^ 2 * ((tutteYStar (A := ℚ)) * (tutteYStar - 1)) = PowerSeries.X := by
    linear_combination (tutteF1 * (tutteYStar (A := ℚ)) + 1 - tutteF1) * hy
  have hmul : tutteX * tutteYStar * tutteF1 ^ 2 *
      (tutteR ^ 7 * tutteF2 ^ 4 * mapSeries1 2 (tutteX (A := ℚ)) 1 -
        PowerSeries.X ^ 4 * tutteF3 ^ 2 *
          (21 - 210 * PowerSeries.X + 885 * PowerSeries.X ^ 2 -
            1908 * PowerSeries.X ^ 3 + 1764 * PowerSeries.X ^ 4)) = 0 := by
    set m0 := mapSeries1 1 (tutteX (A := ℚ)) tutteYStar
    set M12 := mapSeries2 1 (tutteX (A := ℚ)) tutteYStar tutteYStar
    linear_combination
      -tutteF1 ^ 2 * tutteF2 ^ 4 * tutteR ^ 7 * h21
      + tutteX * tutteYStar * tutteF2 ^ 4 * tutteR ^ 7 * (m0 ^ 2 + M12) * hy_sub
      + tutteX * tutteYStar * PowerSeries.X * tutteF2 ^ 3 * hm0_sq
      + tutteX * tutteYStar * PowerSeries.X * hm12
  have hu : IsUnit (tutteF3 * tutteYStar * tutteF1 ^ 2 : ℚ⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      simp only [map_mul, map_pow, constantCoeff_tutteF3, constantCoeff_tutteYStar,
        constantCoeff_tutteF1, one_pow, one_mul]
      exact isUnit_one)
  have hX : PowerSeries.X *
      (tutteR ^ 7 * tutteF2 ^ 4 * mapSeries1 2 (tutteX (A := ℚ)) 1 -
        PowerSeries.X ^ 4 * tutteF3 ^ 2 *
          (21 - 210 * PowerSeries.X + 885 * PowerSeries.X ^ 2 -
            1908 * PowerSeries.X ^ 3 + 1764 * PowerSeries.X ^ 4)) = 0 := by
    apply hu.mul_left_cancel
    rw [mul_zero]
    calc
      tutteF3 * tutteYStar * tutteF1 ^ 2 * (PowerSeries.X * _)
        = tutteX * tutteYStar * tutteF1 ^ 2 * _ := by ring
      _ = 0 := hmul
  ext N
  have hc := congrArg (PowerSeries.coeff (N + 1)) hX
  rw [PowerSeries.coeff_succ_X_mul, map_zero, map_sub] at hc
  exact sub_eq_zero.mp hc

/-- **Canfield–Bender–Canfield genus-`2` generating-series theorem (standard axioms)**:
`rootedOrientableMapSeries 2 = genusTwoMapSeries`. -/
theorem rootedOrientableMapSeries_two_eq_genusTwoMapSeries :
    rootedOrientableMapSeries 2 = genusTwoMapSeries :=
  eq_genusTwoMapSeries_of_tutteR_pow_mul tutteR_pow_mul_mapSeries1_two_one

/-- **Complete standard-axiom proof of the Tutte–Arquès–Bender–Canfield low-genus generating
series theorem** in genera `0`, `1`, and `2`. -/
theorem tutte_arques_canfield_rootedOrientableMapSeries_proof :
    rootedOrientableMapSeries 0 = planarMapSeries ∧
      rootedOrientableMapSeries 1 = toroidalMapSeries ∧
      rootedOrientableMapSeries 2 = genusTwoMapSeries :=
  ⟨rootedOrientableMapSeries_zero_eq_planarMapSeries,
    rootedOrientableMapSeries_one_eq_toroidalMapSeries,
    rootedOrientableMapSeries_two_eq_genusTwoMapSeries⟩

end Step6GenusTwo

end PaperLib.RootedMap
