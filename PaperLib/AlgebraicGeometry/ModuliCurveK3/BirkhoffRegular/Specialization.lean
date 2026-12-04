module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Gluing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Jacobian
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Presentation
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerLimit.QuadricMatrix
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerLimit.TowerLift

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacobian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Field Specialization of the Smooth Birkhoff Family

Using Hilbert's Nullstellensatz, this module specializes the formal Laurent-series Birkhoff
deformation family `exists_birkhoffPowerSeries_jac_unit` from `K = FractionRing (PowerSeries k)`
down to an algebraically closed field `k` of characteristic zero while preserving unit Jacobian
ideals on both Birkhoff charts and a nonvanishing maximal minor of the universal quadric
multiplication matrix `birkhoffQuadMat`.

## Main declarations

* `AlgebraicGeometry.exists_birkhoff_over_field`: existence of Birkhoff structure constants over an
  algebraically closed field `k` of characteristic zero (`3 ≤ r`, `1 ≤ s`) with unit Jacobian
  ideals on both charts and a nonvanishing maximal minor of `birkhoffQuadMat`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

universe u

namespace AlgebraicGeometry

section Specialization

/-- **Specialization of the smooth Birkhoff family to `k`**: over any algebraically closed field
`k` of characteristic zero with `3 ≤ r` and `1 ≤ s`, there exist Birkhoff structure constants `c`
over `k[X]` such that `1` lies in both chart Jacobian ideals (`birkhoffJacIdeal`) and the universal
quadric multiplication matrix `birkhoffQuadMat` has a nonvanishing maximal minor of size
`min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)`. -/
theorem exists_birkhoff_over_field {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {r s : ℕ} (hr3 : 3 ≤ r) (hs : 1 ≤ s) :
    ∃ (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → k[X])
      (hc : IsBirkhoffConst r s c)
      (rows : Fin (min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)) →
        Sym2 (Fin (r + 1)))
      (cols : Fin (min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)) →
        BirkhoffSec2Idx r s),
      (1 : BirkhoffAlg (Nat.le_of_succ_le hr3) c hc) ∈
        birkhoffJacIdeal (Nat.le_of_succ_le hr3) hc ∧
      (1 : BirkhoffAlg (Nat.le_of_succ_le hr3) (birkhoffRevConst c) hc.rev) ∈
        birkhoffJacIdeal (Nat.le_of_succ_le hr3) hc.rev ∧
      ((birkhoffQuadMat (Nat.le_of_succ_le hr3) hc).submatrix rows cols).det ≠ 0 := by
  classical
  have hr : 2 ≤ r := Nat.le_of_succ_le hr3
  obtain ⟨C⟩ := PaperLib.AlgebraicGeometry.exists_rationalComb (k := k) hr3 hs
  obtain ⟨cPS, hcPS, rows, cols, hjac0K, hjac1K, hdetPS⟩ :=
    exists_birkhoffPowerSeries_jac_unit hr C
  let R := PowerSeries k
  let K := FractionRing R
  let _ : Field K := inferInstanceAs (Field (FractionRing (PowerSeries k)))
  let ι : R →+* K := algebraMap R K
  let _ : Algebra k K := (ι.comp PowerSeries.C).toAlgebra
  let cK := birkhoffMapConst ι cPS
  have hcK : IsBirkhoffConst r s cK := IsBirkhoffConst.map ι hcPS
  let A₀K := BirkhoffAlg hr cK hcK
  let A₁K := BirkhoffAlg hr (birkhoffRevConst cK) hcK.rev
  let dK : K := ((birkhoffQuadMat hr hcK).submatrix rows cols).det
  have hdK_ne : dK ≠ 0 := by
    have hmap : dK = ι (((birkhoffQuadMat hr hcPS).submatrix rows cols).det) := by
      dsimp only [dK]
      rw [← birkhoffQuadMat_map ι hr hcPS, Matrix.submatrix_map]
      exact (RingHom.map_det ι _).symm
    rw [hmap]
    have hne_ps : ((birkhoffQuadMat hr hcPS).submatrix rows cols).det ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hdetPS
      exact hdetPS rfl
    simpa only [map_zero] using (IsFractionRing.injective R K).ne_iff.mpr hne_ps
  -- Extract finite witness combinations for `1 ∈ birkhoffJacIdeal` on both charts.
  let JacIdx := (Fin (khoslaDegree r s - 1) → NonzeroIdx r s × NonzeroIdx r s) ×
    (Fin (khoslaDegree r s - 1) → Fin (khoslaDegree r s))
  obtain ⟨w0, hw0⟩ := (Ideal.mem_span_range_iff_exists_fun (R := A₀K)).mp hjac0K
  obtain ⟨w1, hw1⟩ := (Ideal.mem_span_range_iff_exists_fun (R := A₁K)).mp hjac1K
  -- Collect a finite `Finset K` containing all coefficients of `cK`, `w0`, `w1`, and `dK⁻¹`.
  let d := khoslaDegree r s
  let S_c : Finset K :=
    (Finset.univ : Finset (Fin d × Fin d × Fin d × Fin 7)).image
      fun t ↦ (cK t.1 t.2.1 t.2.2.1).coeff t.2.2.2.val
  let N0 : ℕ := Finset.univ.sup fun p : JacIdx × Fin d ↦ ((w0 p.1).coord p.2).natDegree + 1
  let N1 : ℕ := Finset.univ.sup fun p : JacIdx × Fin d ↦ ((w1 p.1).coord p.2).natDegree + 1
  let S_w0 : Finset K :=
    (Finset.univ : Finset (JacIdx × Fin d × Fin N0)).image
      fun t ↦ ((w0 t.1).coord t.2.1).coeff t.2.2.val
  let S_w1 : Finset K :=
    (Finset.univ : Finset (JacIdx × Fin d × Fin N1)).image
      fun t ↦ ((w1 t.1).coord t.2.1).coeff t.2.2.val
  let S : Finset K := S_c ∪ S_w0 ∪ S_w1 ∪ {dK⁻¹}
  let B : Subalgebra k K := Algebra.adjoin k (S : Set K)
  -- Helper lifting a polynomial over `K` whose coefficients lie in `B` to `B[X]`.
  have hlift_poly : ∀ (p : K[X]), (∀ n, p.coeff n ∈ B) →
      ∃ q : B[X], q.map B.val.toRingHom = p := fun p hp ↦ by
    refine ⟨∑ n ∈ Finset.range (p.natDegree + 1),
      Polynomial.monomial n (⟨p.coeff n, hp n⟩ : B), ?_⟩
    ext m
    rw [Polynomial.coeff_map, polynomial_finset_sum_coeff]
    by_cases hm : m ≤ p.natDegree
    · rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm; simp [Polynomial.coeff_monomial, hnm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have h0 : ∑ n ∈ Finset.range (p.natDegree + 1),
          (Polynomial.monomial n (⟨p.coeff n, hp n⟩ : B)).coeff m = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hnm : n ≠ m := by have := Finset.mem_range.mp hn; omega
          simp [Polynomial.coeff_monomial, hnm]
      rw [h0, map_zero]
  have hcK_mem : ∀ i j l n, (cK i j l).coeff n ∈ B := fun i j l n ↦ by
    by_cases hn : n < 7
    · refine Algebra.subset_adjoin ?_
      simp only [S, Finset.mem_coe, Finset.mem_union, S_c, Finset.mem_image, Finset.mem_univ,
        true_and]
      left; left; left
      exact ⟨(i, j, l, ⟨n, hn⟩), rfl⟩
    · have hdeg : (cK i j l).natDegree ≤ 6 := by
        by_cases hlt : birkhoffWeight r s i + birkhoffWeight r s j < birkhoffWeight r s l
        · rw [(hcK.1 i j l).1 hlt]; simp
        · have h1 := (hcK.1 i j l).2 (by omega)
          have hwi := birkhoffWeight_le_three i
          have hwj := birkhoffWeight_le_three j
          omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact B.zero_mem
  have hcB_ex : ∀ i j l, ∃ q : B[X], q.map B.val.toRingHom = cK i j l :=
    fun i j l ↦ hlift_poly (cK i j l) (hcK_mem i j l)
  choose cB hcB_map using fun i j l ↦ hcB_ex i j l
  have hBval_inj : Function.Injective B.val.toRingHom := Subtype.val_injective
  have hcB_map_eq : birkhoffMapConst B.val.toRingHom cB = cK := by
    funext i j l; exact hcB_map i j l
  have hcB : IsBirkhoffConst r s cB := by
    have hpinj := Polynomial.map_injective B.val.toRingHom hBval_inj
    refine ⟨fun i j l ↦ ⟨fun hlt ↦ hpinj ?_, fun hle ↦ ?_⟩, fun i j l hi0 ↦ hpinj ?_,
      fun i j l ↦ hpinj ?_, fun i j u v ↦ hpinj ?_⟩
    · rw [hcB_map, Polynomial.map_zero]; exact (hcK.1 i j l).1 hlt
    · rw [← Polynomial.natDegree_map_eq_of_injective hBval_inj, hcB_map]
      exact (hcK.1 i j l).2 hle
    · rw [hcB_map, hcK.2.1 i j l hi0]; split_ifs <;> simp
    · rw [hcB_map, hcB_map]; exact hcK.2.2.1 i j l
    · simp only [Polynomial.map_sum, Polynomial.map_mul, hcB_map]
      exact hcK.2.2.2 i j u v
  -- Lift `w0` and `w1` to `BirkhoffAlg` over `B`.
  have hw0_mem : ∀ q l n, ((w0 q).coord l).coeff n ∈ B := fun q l n ↦ by
    by_cases hn : n < N0
    · refine Algebra.subset_adjoin ?_
      simp only [S, Finset.mem_coe, Finset.mem_union, S_w0, Finset.mem_image, Finset.mem_univ,
        true_and]
      left; left; right
      exact ⟨(q, l, ⟨n, hn⟩), rfl⟩
    · have hle : ((w0 q).coord l).natDegree + 1 ≤ N0 :=
        Finset.le_sup (f := fun p : JacIdx × Fin d ↦ ((w0 p.1).coord p.2).natDegree + 1)
          (Finset.mem_univ (q, l))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact B.zero_mem
  have hw1_mem : ∀ q l n, ((w1 q).coord l).coeff n ∈ B := fun q l n ↦ by
    by_cases hn : n < N1
    · refine Algebra.subset_adjoin ?_
      simp only [S, Finset.mem_coe, Finset.mem_union, S_w1, Finset.mem_image, Finset.mem_univ,
        true_and]
      left; right
      exact ⟨(q, l, ⟨n, hn⟩), rfl⟩
    · have hle : ((w1 q).coord l).natDegree + 1 ≤ N1 :=
        Finset.le_sup (f := fun p : JacIdx × Fin d ↦ ((w1 p.1).coord p.2).natDegree + 1)
          (Finset.mem_univ (q, l))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact B.zero_mem
  choose w0B_c hw0B_c using fun q l ↦ hlift_poly ((w0 q).coord l) (hw0_mem q l)
  choose w1B_c hw1B_c using fun q l ↦ hlift_poly ((w1 q).coord l) (hw1_mem q l)
  let A₀B := BirkhoffAlg hr cB hcB
  let A₁B := BirkhoffAlg hr (birkhoffRevConst cB) hcB.rev
  let w0B : JacIdx → A₀B := fun q ↦ ⟨w0B_c q⟩
  let w1B : JacIdx → A₁B := fun q ↦ ⟨w1B_c q⟩
  -- Helper lifting `1 ∈ birkhoffJacIdeal` from `K` to `B` via the injective inclusion `B ↪ K`.
  have hlift_jac : ∀
      (cR : Fin d → Fin d → Fin d → B[X]) (hcR : IsBirkhoffConst r s cR)
      (cS : Fin d → Fin d → Fin d → K[X]) (hcS : IsBirkhoffConst r s cS)
      (hc_eq : birkhoffMapConst B.val.toRingHom cR = cS)
      (wR : JacIdx → BirkhoffAlg hr cR hcR) (wS : JacIdx → BirkhoffAlg hr cS hcS),
      (∀ q l, ((wR q).coord l).map B.val.toRingHom = (wS q).coord l) →
      (∑ q : JacIdx, wS q * ((birkhoffJacMatrix hr hcS).submatrix q.1 q.2).det = 1) →
      (1 : BirkhoffAlg hr cR hcR) ∈ birkhoffJacIdeal hr hcR :=
    fun cR hcR cS hcS hc_eq wR wS hw_map hw_sum ↦ by
      change (1 : BirkhoffAlg hr cR hcR) ∈ Ideal.span (Set.range _)
      rw [Ideal.mem_span_range_iff_exists_fun]
      refine ⟨wR, BirkhoffAlg.ext fun l ↦ ?_⟩
      apply Polynomial.map_injective B.val.toRingHom hBval_inj
      let eB : BirkhoffAlg hr (birkhoffMapConst B.val.toRingHom cR) (hcR.map B.val.toRingHom) ≃+*
          BirkhoffAlg hr cS hcS :=
        { toFun := fun x ↦ ⟨x.coord⟩
          invFun := fun x ↦ ⟨x.coord⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun x y ↦ BirkhoffAlg.ext fun m ↦ by
            change (x * y).coord m = _
            simp only [BirkhoffAlg.mul_coord, hc_eq]
          map_add' := fun _ _ ↦ rfl }
      let emb : BirkhoffAlg hr cR hcR →+* BirkhoffAlg hr cS hcS :=
        eB.toRingHom.comp (birkhoffAlgMap hr hcR B.val.toRingHom)
      have hemb_coord : ∀ x m, (emb x).coord m = (x.coord m).map B.val.toRingHom :=
        fun _ _ ↦ rfl
      have hc_entry : ∀ i j m, (cR i j m).map B.val.toRingHom = cS i j m := fun i j m ↦
        congrFun (congrFun (congrFun hc_eq i) j) m
      have hemb_sum : emb (∑ q : JacIdx, wR q *
          ((birkhoffJacMatrix hr hcR).submatrix q.1 q.2).det) = 1 := by
        rw [map_sum]
        trans ∑ q : JacIdx, wS q * ((birkhoffJacMatrix hr hcS).submatrix q.1 q.2).det
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [map_mul]
          congr 1
          · exact BirkhoffAlg.ext fun m ↦ hw_map q m
          · rw [RingHom.map_det]
            congr 1
            ext a b
            simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
              birkhoffJacMatrix_apply]
            have hcomm : ∀ f : MvPolynomial (Fin d) B,
                emb (birkhoffPres hr hcR f) =
                  birkhoffPres hr hcS (MvPolynomial.map B.val.toRingHom f) := fun f ↦ by
              induction f using MvPolynomial.induction_on with
              | C x =>
                refine BirkhoffAlg.ext fun m ↦ ?_
                rw [hemb_coord, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
                  ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
                  BirkhoffAlg.algebraMap_base_coord, BirkhoffAlg.algebraMap_base_coord]
                split_ifs <;> simp
              | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
              | mul_X f₁ m h₁ =>
                rw [map_mul, map_mul, map_mul, map_mul, h₁, MvPolynomial.map_X]
                congr 1
                by_cases hm : m.val = 0
                · have hm0 : m = ⟨0, khoslaDegree_pos hr⟩ := Fin.ext hm
                  subst hm0
                  rw [birkhoffPres_X_zero, birkhoffPres_X_zero]
                  change eB (birkhoffAlgMap hr hcR B.val.toRingHom (birkhoffT hr hcR)) = _
                  rw [birkhoffAlgMap_birkhoffT]
                  exact BirkhoffAlg.ext fun _ ↦ rfl
                · rw [birkhoffPres_X_nonzero ⟨m, hm⟩, birkhoffPres_X_nonzero ⟨m, hm⟩]
                  change eB (birkhoffAlgMap hr hcR B.val.toRingHom (birkhoffGen hr hcR m)) = _
                  rw [birkhoffAlgMap_birkhoffGen]
                  exact BirkhoffAlg.ext fun _ ↦ rfl
            rw [hcomm, ← MvPolynomial.pderiv_map]
            congr 2
            let i0 : Fin d := ⟨0, khoslaDegree_pos hr⟩
            have haev : ∀ p : B[X],
                MvPolynomial.map B.val.toRingHom
                  (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin d) B) p) =
                Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin d) K)
                  (p.map B.val.toRingHom) := fun p ↦ by
              induction p using Polynomial.induction_on' with
              | add p₁ p₂ h₁ h₂ =>
                rw [map_add, map_add, Polynomial.map_add, map_add, h₁, h₂]
              | monomial n x =>
                simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
                  Polynomial.map_monomial, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
            change MvPolynomial.map B.val.toRingHom
              (MvPolynomial.X (q.1 a).1.1 * MvPolynomial.X (q.1 a).2.1 -
                Polynomial.aeval (MvPolynomial.X i0) (cR (q.1 a).1.1 (q.1 a).2.1 i0) -
                ∑ m : NonzeroIdx r s, Polynomial.aeval (MvPolynomial.X i0)
                  (cR (q.1 a).1.1 (q.1 a).2.1 m.1) * MvPolynomial.X m.1) =
              MvPolynomial.X (q.1 a).1.1 * MvPolynomial.X (q.1 a).2.1 -
                Polynomial.aeval (MvPolynomial.X i0) (cS (q.1 a).1.1 (q.1 a).2.1 i0) -
                ∑ m : NonzeroIdx r s, Polynomial.aeval (MvPolynomial.X i0)
                  (cS (q.1 a).1.1 (q.1 a).2.1 m.1) * MvPolynomial.X m.1
            simp only [map_sub, map_mul, map_sum, MvPolynomial.map_X, haev, hc_entry]
        · exact hw_sum
      have h1 := congrArg (fun z : BirkhoffAlg hr cS hcS ↦ z.coord l) hemb_sum
      rw [hemb_coord] at h1
      rw [h1, BirkhoffAlg.one_coord, BirkhoffAlg.one_coord]
      split_ifs <;> simp
  have hjac0B : (1 : A₀B) ∈ birkhoffJacIdeal hr hcB :=
    hlift_jac cB hcB cK hcK hcB_map_eq w0B w0 hw0B_c hw0
  have hjac1B : (1 : A₁B) ∈ birkhoffJacIdeal hr hcB.rev :=
    hlift_jac (birkhoffRevConst cB) hcB.rev (birkhoffRevConst cK) hcK.rev
      (by rw [← birkhoffRevConst_map, hcB_map_eq]) w1B w1 hw1B_c hw1
  -- Show `det ((birkhoffQuadMat hr hcB).submatrix rows cols)` is a unit in `B`.
  have hdB_unit : IsUnit ((birkhoffQuadMat hr hcB).submatrix rows cols).det := by
    have hinv_mem : dK⁻¹ ∈ B := by
      refine Algebra.subset_adjoin ?_
      simp [S]
    refine IsUnit.of_mul_eq_one ⟨dK⁻¹, hinv_mem⟩ ?_
    apply hBval_inj
    rw [map_mul, map_one, RingHom.map_det]
    change (((birkhoffQuadMat hr hcB).submatrix rows cols).map B.val.toRingHom).det * dK⁻¹ = 1
    rw [← Matrix.submatrix_map, birkhoffQuadMat_map B.val.toRingHom hr hcB]
    have hdet_eq :
        ((birkhoffQuadMat hr (hcB.map B.val.toRingHom)).submatrix rows cols).det = dK := by
      dsimp only [dK]
      congr 2
      ext q p
      induction q using Sym2.ind with
      | _ a b =>
        simp only [birkhoffQuadMat_mk]
        congr 2
        have hmul_eq : ∀ u v, (birkhoffSec1 hr _ (hcB.map B.val.toRingHom) u *
            birkhoffSec1 hr _ (hcB.map B.val.toRingHom) v).coord p.1.1 =
            (birkhoffSec1 hr _ hcK u * birkhoffSec1 hr _ hcK v).coord p.1.1 := fun u v ↦ by
          simp only [BirkhoffAlg.mul_coord, hcB_map_eq]
          rfl
        exact hmul_eq a b
    rw [hdet_eq]
    exact mul_inv_cancel₀ hdK_ne
  -- Apply Hilbert's Nullstellensatz to obtain a ring homomorphism `ψ : B →+* k`.
  let φ : MvPolynomial S k →ₐ[k] K := MvPolynomial.aeval Subtype.val
  have hφ_range : φ.range = B := by
    dsimp only [φ, B]
    rw [MvPolynomial.aeval_range]
    congr 1
    ext x
    simp
  have hker_ne_top : RingHom.ker φ.toRingHom ≠ ⊤ := fun htop ↦ by
    have h1 : φ 1 = 0 := by
      change (1 : MvPolynomial S k) ∈ RingHom.ker φ.toRingHom
      rw [htop]
      exact Submodule.mem_top
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨𝔪, h𝔪_max, hker_le⟩ := Ideal.exists_le_maximal _ hker_ne_top
  obtain ⟨pt, hpt⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k h𝔪_max
  have hev_ker : ∀ f ∈ RingHom.ker φ.toRingHom, MvPolynomial.eval pt f = 0 := fun f hf ↦ by
    have hmem : f ∈ MvPolynomial.vanishingIdeal k {pt} := hpt ▸ hker_le hf
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at hmem
  let φB : MvPolynomial S k →+* B :=
    φ.toRingHom.codRestrict B.toSubring fun f ↦ hφ_range ▸ ⟨f, rfl⟩
  have hφB_surj : Function.Surjective φB := fun ⟨y, hy⟩ ↦ by
    rw [← hφ_range] at hy
    obtain ⟨f, rfl⟩ := hy
    exact ⟨f, rfl⟩
  have hker_φB : RingHom.ker φB = RingHom.ker φ.toRingHom := by
    ext f
    simp only [RingHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    rfl
  let ψ : B →+* k := (Ideal.Quotient.lift (RingHom.ker φB) (MvPolynomial.eval pt)
    (fun f hf ↦ hev_ker f (hker_φB ▸ hf))).comp
    (RingHom.quotientKerEquivOfSurjective hφB_surj).symm.toRingHom
  -- Push `cB`, `hjac0B`, `hjac1B`, and `hdB_unit` along `ψ : B →+* k`.
  refine ⟨birkhoffMapConst ψ cB, hcB.map ψ, rows, cols, ?_, ?_, ?_⟩
  · rw [← map_birkhoffJacIdeal_algMap (hc := hcB) ψ]
    rw [← map_one (birkhoffAlgMap hr hcB ψ)]
    exact Ideal.mem_map_of_mem _ hjac0B
  · have hrev_ψ : birkhoffRevConst (birkhoffMapConst ψ cB) =
        birkhoffMapConst ψ (birkhoffRevConst cB) := birkhoffRevConst_map ψ cB
    let eCast : BirkhoffAlg hr (birkhoffMapConst ψ (birkhoffRevConst cB)) (hcB.rev.map ψ) ≃+*
        BirkhoffAlg hr (birkhoffRevConst (birkhoffMapConst ψ cB)) (hcB.map ψ).rev :=
      { toFun := fun x ↦ ⟨x.coord⟩
        invFun := fun x ↦ ⟨x.coord⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun x y ↦ BirkhoffAlg.ext fun m ↦ by
          change (x * y).coord m = _
          simp only [BirkhoffAlg.mul_coord, hrev_ψ]
        map_add' := fun _ _ ↦ rfl }
    have h1_map : (1 : BirkhoffAlg hr (birkhoffMapConst ψ (birkhoffRevConst cB))
        (hcB.rev.map ψ)) ∈ birkhoffJacIdeal hr (hcB.rev.map ψ) := by
      rw [← map_birkhoffJacIdeal_algMap (hc := hcB.rev) ψ]
      rw [← map_one (birkhoffAlgMap hr hcB.rev ψ)]
      exact Ideal.mem_map_of_mem _ hjac1B
    have hcast_jac : Ideal.map eCast.toRingHom (birkhoffJacIdeal hr (hcB.rev.map ψ)) =
        birkhoffJacIdeal hr (hcB.map ψ).rev := by
      have hsub : ∀ {c₁ c₂ : Fin d → Fin d → Fin d → k[X]} (heq : c₁ = c₂)
          (hc₁ : IsBirkhoffConst r s c₁) (hc₂ : IsBirkhoffConst r s c₂)
          (e : BirkhoffAlg hr c₁ hc₁ ≃+* BirkhoffAlg hr c₂ hc₂),
          (∀ x l, (e x).coord l = x.coord l) →
          Ideal.map e.toRingHom (birkhoffJacIdeal hr hc₁) = birkhoffJacIdeal hr hc₂ := by
        intro c₁ c₂ heq hc₁ hc₂ e he
        subst heq
        have heid : e = RingEquiv.refl _ :=
          RingEquiv.ext fun x ↦ BirkhoffAlg.ext fun l ↦ he x l
        rw [heid]
        exact Ideal.map_id _
      exact hsub hrev_ψ.symm _ _ eCast fun _ _ ↦ rfl
    rw [← hcast_jac, ← map_one eCast.toRingHom]
    exact Ideal.mem_map_of_mem _ h1_map
  · rw [← birkhoffQuadMat_map ψ hr hcB, Matrix.submatrix_map]
    change (ψ.mapMatrix ((birkhoffQuadMat hr hcB).submatrix rows cols)).det ≠ 0
    rw [← RingHom.map_det]
    exact (hdB_unit.map ψ).ne_zero

end Specialization

end AlgebraicGeometry
