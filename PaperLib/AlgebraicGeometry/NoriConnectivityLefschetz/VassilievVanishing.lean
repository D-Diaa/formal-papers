/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.CompactifyVanishing
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.VassilievStrata

/-!
# Rational Dimension Bounds and Stratum Cohomology Vanishing

This module establishes rational `CoveredByDiff` real-dimension bounds for the Veronese simplices
`veroneseSimplex` and sheared zero-section loci `vassilievZeroH` / `vassilievZeroV`, and deduces
vanishing of neighborhood cohomology on every inner bad stratum `(vassilievBad, vassilievLocus)`
and on the Carathéodory tail `(vassilievHull, vassilievLocus R)`.

## Main declarations

* `PaperLib.AlgebraicGeometry.coveredByDiff_veroneseSimplex`: real dimension bound for
  `veroneseSimplex`.
* `PaperLib.AlgebraicGeometry.coveredByDiff_vassilievZeroH`: real dimension bound for
  `vassilievZeroH`.
* `PaperLib.AlgebraicGeometry.coveredByDiff_vassilievZeroV`: real dimension bound for
  `vassilievZeroV`.
* `PaperLib.AlgebraicGeometry.isZero_nbhdCohomology_vassilievBadH`,
  `PaperLib.AlgebraicGeometry.isZero_nbhdCohomology_vassilievBadV`: neighborhood cohomology
  vanishing on inner bad strata `(vassilievBad k, vassilievLocus k)`.
* `PaperLib.AlgebraicGeometry.isZero_nbhdCohomology_vassilievTailH`,
  `PaperLib.AlgebraicGeometry.isZero_nbhdCohomology_vassilievTailV`: neighborhood cohomology
  vanishing on the Carathéodory tail `(vassilievHull, vassilievLocus R)`.
-/

public section

noncomputable section

open CategoryTheory Limits Topology AlgebraicGeometry
open scoped Matrix

namespace PaperLib.AlgebraicGeometry

/-! ### Section 4: Rational Dimension Bounds and Stratum Cohomology Vanishing -/

section RationalDimensionBounds

/-- Private `CommRing` wrapper for complex polynomials `(Re, Im)` over real variables `σ`,
enabling direct `MvPolynomial.map` extraction of `canonicalOrderTwoPoly` coefficients. -/
private structure CPolyRing (σ : Type) where
  re : MvPolynomial σ ℝ
  im : MvPolynomial σ ℝ

private lemma CPolyRing.ext {σ : Type} {a b : CPolyRing σ}
    (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨h1, h2⟩

private instance {σ : Type} : Zero (CPolyRing σ) := ⟨⟨0, 0⟩⟩

private instance {σ : Type} : One (CPolyRing σ) := ⟨⟨1, 0⟩⟩

private instance {σ : Type} : Add (CPolyRing σ) := ⟨fun a b ↦ ⟨a.re + b.re, a.im + b.im⟩⟩

private instance {σ : Type} : Neg (CPolyRing σ) := ⟨fun a ↦ ⟨-a.re, -a.im⟩⟩

private instance {σ : Type} : Sub (CPolyRing σ) := ⟨fun a b ↦ ⟨a.re - b.re, a.im - b.im⟩⟩

private instance {σ : Type} : Mul (CPolyRing σ) :=
  ⟨fun a b ↦ ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

private instance {σ : Type} : NatCast (CPolyRing σ) := ⟨fun n ↦ ⟨n, 0⟩⟩

private instance {σ : Type} : IntCast (CPolyRing σ) := ⟨fun n ↦ ⟨n, 0⟩⟩

private instance {σ : Type} : SMul ℕ (CPolyRing σ) := ⟨fun n a ↦ ⟨n • a.re, n • a.im⟩⟩

private instance {σ : Type} : SMul ℤ (CPolyRing σ) := ⟨fun n a ↦ ⟨n • a.re, n • a.im⟩⟩

private instance {σ : Type} : Pow (CPolyRing σ) ℕ := ⟨fun a n ↦ npowRec n a⟩

private instance {σ : Type} : CommRing (CPolyRing σ) where
  add_assoc a b c := CPolyRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := CPolyRing.ext (zero_add _) (zero_add _)
  add_zero a := CPolyRing.ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero a := CPolyRing.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := CPolyRing.ext (succ_nsmul _ _) (succ_nsmul _ _)
  add_comm a b := CPolyRing.ext (add_comm _ _) (add_comm _ _)
  zsmul := (· • ·)
  zsmul_zero' a := CPolyRing.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := CPolyRing.ext
    (by
      change (Int.ofNat n.succ) • a.re = (Int.ofNat n) • a.re + a.re
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
    (by
      change (Int.ofNat n.succ) • a.im = (Int.ofNat n) • a.im + a.im
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := CPolyRing.ext
    (by
      change (Int.negSucc n) • a.re = -((↑(n + 1) : ℤ) • a.re)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
    (by
      change (Int.negSucc n) • a.im = -((↑(n + 1) : ℤ) • a.im)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := CPolyRing.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := CPolyRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := CPolyRing.ext
    (by
      change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
      ring)
    (by
      change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
      ring)
  one_mul a := CPolyRing.ext (by change 1 * a.re - 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := CPolyRing.ext (by change a.re * 1 - a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  left_distrib a b c := CPolyRing.ext
    (by
      change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
      ring)
    (by
      change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
      ring)
  right_distrib a b c := CPolyRing.ext
    (by
      change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
        (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im)
      ring)
    (by
      change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
        (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re)
      ring)
  zero_mul a := CPolyRing.ext (by change 0 * a.re - 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := CPolyRing.ext (by change a.re * 0 - a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  mul_comm a b := CPolyRing.ext
    (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  natCast_zero := CPolyRing.ext Nat.cast_zero rfl
  natCast_succ n := CPolyRing.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := CPolyRing.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := CPolyRing.ext (Int.cast_negSucc n) neg_zero.symm

private def cpolyRingEval {σ : Type} (u : σ → ℝ) : CPolyRing σ →+* ℂ where
  toFun p := ⟨MvPolynomial.aeval u p.re, MvPolynomial.aeval u p.im⟩
  map_one' := by
    apply Complex.ext
    · change MvPolynomial.aeval u (1 : MvPolynomial σ ℝ) = 1; simp
    · change MvPolynomial.aeval u (0 : MvPolynomial σ ℝ) = 0; simp
  map_mul' a b := by
    apply Complex.ext
    · change MvPolynomial.aeval u (a.re * b.re - a.im * b.im) = _
      simp [Complex.mul_re]
    · change MvPolynomial.aeval u (a.re * b.im + a.im * b.re) = _
      simp [Complex.mul_im]
  map_zero' := by
    apply Complex.ext
    · change MvPolynomial.aeval u (0 : MvPolynomial σ ℝ) = 0; simp
    · change MvPolynomial.aeval u (0 : MvPolynomial σ ℝ) = 0; simp
  map_add' a b := by
    apply Complex.ext
    · change MvPolynomial.aeval u (a.re + b.re) = _; simp
    · change MvPolynomial.aeval u (a.im + b.im) = _; simp

/-- Shared real-rational Veronese barycenter polynomials on `PIdx`. -/
private def veroneseBaryRat {PIdx : Type} {N M k' : ℕ}
    (zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx)
    (wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ) :
    (VeroneseIdx N M → MvPolynomial PIdx ℝ) × MvPolynomial PIdx ℝ :=
  let D : Fin (k' + 1) → MvPolynomial PIdx ℝ := fun a ↦
    (∑ i : Fin (N + 1), ((zPoly a i).1 ^ 2 + (zPoly a i).2 ^ 2)) ^ M
  let yDen : MvPolynomial PIdx ℝ := ∏ a : Fin (k' + 1), D a
  let yNum : VeroneseIdx N M → MvPolynomial PIdx ℝ := fun ⟨α, β, b⟩ ↦
    ∑ a : Fin (k' + 1),
      let ent := cpolyMul (cpolyMonom (zPoly a) α) (cpolyConj (cpolyMonom (zPoly a) β))
      wPoly a * (if b = 0 then ent.1 else ent.2) *
        ∏ c ∈ Finset.univ.erase a, D c
  (yNum, yDen)

private lemma veroneseBaryRat_spec {PIdx : Type} {N M k' : ℕ}
    (zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx)
    (wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ)
    (u : PIdx → ℝ)
    (hz : ∀ a : Fin (k' + 1), (fun i ↦ cpolyEval u (zPoly a i)) ≠ 0) :
    MvPolynomial.aeval u (veroneseBaryRat (M := M) zPoly wPoly).2 ≠ 0 ∧
    ∀ idx : VeroneseIdx N M,
      (∑ a : Fin (k' + 1), MvPolynomial.aeval u (wPoly a) •
        hermitianVeroneseVec N M (fun i ↦ cpolyEval u (zPoly a i))) idx =
      MvPolynomial.aeval u ((veroneseBaryRat (M := M) zPoly wPoly).1 idx) /
        MvPolynomial.aeval u (veroneseBaryRat (M := M) zPoly wPoly).2 := by
  let zVal : Fin (k' + 1) → Fin (N + 1) → ℂ := fun a i ↦ cpolyEval u (zPoly a i)
  have hDval : ∀ a : Fin (k' + 1),
      MvPolynomial.aeval u ((∑ i : Fin (N + 1), ((zPoly a i).1 ^ 2 + (zPoly a i).2 ^ 2)) ^ M) =
        vecNormSq (zVal a) ^ M := fun a ↦ by simp [vecNormSq_eq_sum, zVal]
  have hDpos : ∀ a : Fin (k' + 1), 0 < vecNormSq (zVal a) ^ M := fun a ↦
    pow_pos (vecNormSq_pos (hz a)) M
  have hDen_val : MvPolynomial.aeval u (veroneseBaryRat (M := M) zPoly wPoly).2 =
      ∏ a : Fin (k' + 1), vecNormSq (zVal a) ^ M := by
    simp [veroneseBaryRat, map_prod, hDval]
  have hDen_ne : MvPolynomial.aeval u (veroneseBaryRat (M := M) zPoly wPoly).2 ≠ 0 := by
    rw [hDen_val]; exact Finset.prod_ne_zero_iff.2 fun a _ ↦ (hDpos a).ne'
  refine ⟨hDen_ne, fun ⟨α, β, b⟩ ↦ ?_⟩
  rw [hDen_val]
  simp only [veroneseBaryRat, map_sum, map_mul, map_prod, hDval, Finset.sum_div,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hprod_split : ∏ c : Fin (k' + 1), vecNormSq (zVal c) ^ M =
      vecNormSq (zVal a) ^ M * ∏ c ∈ Finset.univ.erase a, vecNormSq (zVal c) ^ M :=
    (Finset.mul_prod_erase Finset.univ (fun c ↦ vecNormSq (zVal c) ^ M) (Finset.mem_univ a)).symm
  have herase_ne : ∏ c ∈ Finset.univ.erase a, vecNormSq (zVal c) ^ M ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c _ ↦ (hDpos c).ne'
  have hent_eval : cpolyEval u
      (cpolyMul (cpolyMonom (zPoly a) α) (cpolyConj (cpolyMonom (zPoly a) β))) =
      (∏ i : Fin (N + 1), zVal a i ^ α.1 i) *
        starRingEnd ℂ (∏ i : Fin (N + 1), zVal a i ^ β.1 i) := by
    simp [zVal, MvPolynomial.eval_monomial, Finsupp.prod_fintype, map_prod, map_pow]
  have hpart : MvPolynomial.aeval u
      (if b = 0 then (cpolyMul (cpolyMonom (zPoly a) α) (cpolyConj (cpolyMonom (zPoly a) β))).1
        else (cpolyMul (cpolyMonom (zPoly a) α) (cpolyConj (cpolyMonom (zPoly a) β))).2) /
      vecNormSq (zVal a) ^ M = hermitianVeroneseVec N M (zVal a) (α, β, b) := by
    fin_cases b
    · dsimp only
      simp only [Fin.zero_eta, ite_true, hermitianVeroneseVec_apply_zero, ← cpolyEval_re u,
        hent_eval, veroneseEntry_eq, Complex.div_ofReal_re]
    · dsimp only
      simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        hermitianVeroneseVec_apply_one, ← cpolyEval_im u, hent_eval, veroneseEntry_eq,
        Complex.div_ofReal_im]
  rw [hprod_split, mul_div_mul_right _ _ herase_ne, mul_div_assoc, hpart]

/-- Helper: every point of `(ℙ^N_ℂ)^{an}` lies in some standard affine chart. -/
private lemma exists_chart_projPoint {N : ℕ} (p : (projectiveSpace ℂ N).Analytification ℂ) :
    ∃ (i : Fin (N + 1)) (a : Fin N → ℂ), projectiveSpaceChartEmbedding ℂ N i a = p := by
  have hmem : p ∈ ⋃ i : Fin (N + 1), Set.range (projectiveSpaceChartEmbedding ℂ N i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding ℂ N]; exact Set.mem_univ p
  obtain ⟨i, a, ha⟩ := Set.mem_iUnion.1 hmem
  exact ⟨i, a, ha⟩

/-- Real dimension bound for `veroneseSimplex N M s`: `CoveredByDiff _ (2 * N * s + (s - 1))`. -/
theorem coveredByDiff_veroneseSimplex (N M s : ℕ) :
    CoveredByDiff (veroneseSimplex N M s) (2 * N * s + (s - 1)) := by
  cases s with
  | zero => rw [veroneseSimplex_zero]; exact coveredByDiff_empty _ _
  | succ k' =>
    let PIdx := (Fin (k' + 1) × Fin N × Fin 2) ⊕ Fin k'
    let eP : Fin (Fintype.card PIdx) ≃ PIdx := (Fintype.equivFin PIdx).symm
    let eVer : (Fin (Fintype.card (VeroneseIdx N M)) → ℝ) ≃L[ℝ] VerAmb N M :=
      (LinearEquiv.funCongrLeft ℝ ℝ
        (Fintype.equivFin (VeroneseIdx N M))).toContinuousLinearEquiv.trans
          (WithLp.linearEquiv 2 ℝ (VeroneseIdx N M → ℝ)).symm.toContinuousLinearEquiv
    have hcardP : Fintype.card PIdx = 2 * N * (k' + 1) + k' := by
      simp only [PIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    let T (ι : Fin (k' + 1) → Fin (N + 1)) : Set (VerAmb N M) :=
      let zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx := fun a i ↦
        Fin.succAboveCases (i := ι a) cpolyOne
          (fun r ↦ (MvPolynomial.X (Sum.inl (a, r, 0)), MvPolynomial.X (Sum.inl (a, r, 1)))) i
      let wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ :=
        Fin.cons (1 - ∑ m : Fin k', MvPolynomial.X (Sum.inr m))
          (fun m ↦ MvPolynomial.X (Sum.inr m))
      let rat := veroneseBaryRat (M := M) zPoly wPoly
      let P : Fin (Fintype.card (VeroneseIdx N M)) → MvPolynomial (Fin (Fintype.card PIdx)) ℝ :=
        fun j ↦ MvPolynomial.rename eP.symm (rat.1 ((Fintype.equivFin (VeroneseIdx N M)).symm j))
      let Q : MvPolynomial (Fin (Fintype.card PIdx)) ℝ := MvPolynomial.rename eP.symm rat.2
      closure ((fun u : Fin (Fintype.card PIdx) → ℝ ↦
        eVer (fun j ↦ MvPolynomial.aeval u (P j) / MvPolynomial.aeval u Q)) ''
        { u | MvPolynomial.aeval u Q ≠ 0 })
    have hTcov : ∀ ι : Fin (k' + 1) → Fin (N + 1),
        CoveredByDiff (T ι) (2 * N * (k' + 1) + k') := fun ι ↦ by
      rw [← hcardP]
      exact coveredByDiff_closure_real_rational_image_equiv eVer _ _
    have hsub : veroneseSimplex N M (k' + 1) ⊆ ⋃ ι, T ι := by
      intro y hy
      obtain ⟨p, w, _, hwsum, rfl⟩ := mem_veroneseSimplex_iff.1 hy
      choose ι a ha using fun m : Fin (k' + 1) ↦ exists_chart_projPoint (p m)
      refine Set.mem_iUnion.2 ⟨ι, subset_closure ?_⟩
      let u0 : PIdx → ℝ := fun
        | Sum.inl (m, r, b) => if b = 0 then (a m r).re else (a m r).im
        | Sum.inr m => w m.succ
      let u : Fin (Fintype.card PIdx) → ℝ := u0 ∘ eP
      let zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx := fun m i ↦
        Fin.succAboveCases (i := ι m) cpolyOne
          (fun r ↦ (MvPolynomial.X (Sum.inl (m, r, 0)), MvPolynomial.X (Sum.inl (m, r, 1)))) i
      let wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ :=
        Fin.cons (1 - ∑ m : Fin k', MvPolynomial.X (Sum.inr m))
          (fun m ↦ MvPolynomial.X (Sum.inr m))
      have hz_eval : ∀ m i, cpolyEval u0 (zPoly m i) =
          Fin.insertNth (α := fun _ ↦ ℂ) (ι m) (1 : ℂ) (a m) i := fun m i ↦ by
        refine Fin.succAboveCases (i := ι m) ?_ (fun r ↦ ?_) i
        · simp [zPoly]
        · apply Complex.ext <;> simp [zPoly, u0]
      have hw_eval : ∀ m, MvPolynomial.aeval u0 (wPoly m) = w m :=
        Fin.cases (by
          simp only [wPoly, Fin.cons_zero, map_sub, map_one, map_sum, MvPolynomial.aeval_X, u0]
          rw [Fin.sum_univ_succ] at hwsum; linarith) fun m ↦ by simp [wPoly, u0]
      have hrat := veroneseBaryRat_spec (M := M) zPoly wPoly u0 fun m ↦ by
        rw [show (fun i ↦ cpolyEval u0 (zPoly m i)) =
            Fin.insertNth (α := fun _ ↦ ℂ) (ι m) (1 : ℂ) (a m) from funext (hz_eval m)]
        exact insertNth_one_ne_zero (ι m) (a m)
      have haeval_ren : ∀ f : MvPolynomial PIdx ℝ,
          MvPolynomial.aeval u (MvPolynomial.rename eP.symm f) = MvPolynomial.aeval u0 f :=
        fun f ↦ by rw [MvPolynomial.aeval_rename]; congr 1; ext x; simp [u]
      refine ⟨u, ?_, ?_⟩
      · change MvPolynomial.aeval u (MvPolynomial.rename eP.symm _) ≠ 0
        rw [haeval_ren]; exact hrat.1
      ext idx
      have heVer : ∀ g : Fin (Fintype.card (VeroneseIdx N M)) → ℝ,
          eVer g idx = g (Fintype.equivFin (VeroneseIdx N M) idx) := fun _ ↦ rfl
      rw [heVer]
      dsimp only
      rw [Equiv.symm_apply_apply, haeval_ren, haeval_ren, ← hrat.2 idx]
      refine congrArg (fun v : VerAmb N M ↦ v idx) (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [hw_eval m, show (fun i ↦ cpolyEval u0 (zPoly m i)) =
          Fin.insertNth (α := fun _ ↦ ℂ) (ι m) (1 : ℂ) (a m) from funext (hz_eval m),
        ← veroneseEmbed_projPointOfVec (insertNth_one_ne_zero (ι m) (a m)),
        projPointOfVec_insertNth, ha m]
    simpa only [Nat.add_sub_cancel] using (CoveredByDiff.iUnion hTcov).mono hsub

/-- Real dimension bound for `vassilievZeroH N d M s`: `CoveredByDiff _ (2 * N * s + (s - 1))`. -/
theorem coveredByDiff_vassilievZeroH (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (M s : ℕ) :
    CoveredByDiff (vassilievZeroH N d M s) (2 * N * s + (s - 1)) := by
  let L : VerAmb N M →L[ℝ] RestHyp N d × VerAmb N M := ContinuousLinearMap.inr ℝ (RestHyp N d) _
  have himg : vassilievZeroH N d M s = L '' veroneseSimplex N M s := by
    ext ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨hx, hy⟩ := mem_vassilievZeroH_iff.1 h
      exact ⟨y, hy, Prod.ext hx.symm rfl⟩
    · rintro ⟨y', hy', hEq⟩
      have hx : (0 : RestHyp N d) = x := congrArg Prod.fst hEq
      have hy : y' = y := congrArg Prod.snd hEq
      exact mem_vassilievZeroH_iff.2 ⟨hx.symm, hy ▸ hy'⟩
  rw [himg]
  exact (coveredByDiff_veroneseSimplex N M s).image_continuousLinearMap L

/-- Real dimension bound for `vassilievZeroV N d M s`: for `2 * s ≤ M + 1`,
`CoveredByDiff (vassilievZeroV N d M s) (2 * h + 2 * N * s + (s - 1))`. -/
theorem coveredByDiff_vassilievZeroV {N h M s : ℕ} {d : Fin h → ℕ}
    (hs : 2 * s ≤ M + 1) :
    CoveredByDiff (vassilievZeroV N d M s) (2 * h + 2 * N * s + (s - 1)) := by
  cases s with
  | zero =>
    rw [vassilievZeroV_zero]
    exact coveredByDiff_empty _ _
  | succ k' =>
    classical
    let PIdx := (Fin h × Fin 2) ⊕ (Fin (k' + 1) × Fin N × Fin 2) ⊕ Fin k'
    let AIdx := (Fin h × Fin 2) ⊕ (RestMonomIdx N d × Fin 2) ⊕ VeroneseIdx N M
    let eP : Fin (Fintype.card PIdx) ≃ PIdx := (Fintype.equivFin PIdx).symm
    let eA : AIdx ≃ Fin (Fintype.card AIdx) := Fintype.equivFin AIdx
    let eAmb : (Fin (Fintype.card AIdx) → ℝ) ≃L[ℝ] ((BaseFib h × RestHyp N d) × VerAmb N M) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun f ↦
            ((fun j ↦ ⟨f (eA (Sum.inl (j, 0))), f (eA (Sum.inl (j, 1)))⟩,
              fun r ↦ ⟨f (eA (Sum.inr (Sum.inl (r, 0)))), f (eA (Sum.inr (Sum.inl (r, 1))))⟩),
             WithLp.toLp 2 fun idx ↦ f (eA (Sum.inr (Sum.inr idx))))
          invFun := fun q k ↦ match eA.symm k with
            | Sum.inl (j, b) => if b = 0 then (q.1.1 j).re else (q.1.1 j).im
            | Sum.inr (Sum.inl (r, b)) => if b = 0 then (q.1.2 r).re else (q.1.2 r).im
            | Sum.inr (Sum.inr idx) => q.2 idx
          map_add' := fun f g ↦ by
            apply Prod.ext
            · apply Prod.ext <;> ext _ <;> apply Complex.ext <;> simp
            · ext idx; rfl
          map_smul' := fun c f ↦ by
            apply Prod.ext
            · apply Prod.ext <;> ext _ <;> apply Complex.ext <;> simp
            · ext idx; rfl
          left_inv := fun f ↦ by
            ext k
            dsimp only
            rcases h : eA.symm k with ⟨j, b⟩ | ⟨r, b⟩ | idx
            · fin_cases b
              · exact congrArg f (eA.symm_apply_eq.1 h).symm
              · exact congrArg f (eA.symm_apply_eq.1 h).symm
            · fin_cases b
              · exact congrArg f (eA.symm_apply_eq.1 h).symm
              · exact congrArg f (eA.symm_apply_eq.1 h).symm
            · exact congrArg f (eA.symm_apply_eq.1 h).symm
          right_inv := fun ⟨⟨a, x⟩, y⟩ ↦ by
            apply Prod.ext
            · apply Prod.ext <;> ext _ <;> apply Complex.ext <;> simp
            · ext idx; simp }
    have heAmb_a : ∀ f j, (eAmb f).1.1 j =
        ⟨f (eA (Sum.inl (j, 0))), f (eA (Sum.inl (j, 1)))⟩ := fun _ _ ↦ rfl
    have heAmb_x : ∀ f r, (eAmb f).1.2 r =
        ⟨f (eA (Sum.inr (Sum.inl (r, 0)))), f (eA (Sum.inr (Sum.inl (r, 1))))⟩ := fun _ _ ↦ rfl
    have heAmb_y : ∀ f idx, (eAmb f).2 idx = f (eA (Sum.inr (Sum.inr idx))) := fun _ _ ↦ rfl
    have hcardP : Fintype.card PIdx = 2 * h + 2 * N * (k' + 1) + k' := by
      simp only [PIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    let mkR : MvPolynomial PIdx ℝ → CPolyRing PIdx := fun p ↦ ⟨p, 0⟩
    let mkC : CPoly PIdx → CPolyRing PIdx := fun p ↦ ⟨p.1, p.2⟩
    let T (ι : Fin (k' + 1) → Fin (N + 1)) : Set ((BaseFib h × RestHyp N d) × VerAmb N M) :=
      let aPoly : Fin h → CPolyRing PIdx := fun j ↦
        ⟨MvPolynomial.X (Sum.inl (j, 0)), MvPolynomial.X (Sum.inl (j, 1))⟩
      let zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx := fun m i ↦
        Fin.succAboveCases (i := ι m) cpolyOne
          (fun r ↦ (MvPolynomial.X (Sum.inr (Sum.inl (m, r, 0))),
            MvPolynomial.X (Sum.inr (Sum.inl (m, r, 1))))) i
      let wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ :=
        Fin.cons (1 - ∑ m : Fin k', MvPolynomial.X (Sum.inr (Sum.inr m)))
          (fun m ↦ MvPolynomial.X (Sum.inr (Sum.inr m)))
      let tailPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ := fun m ↦
        ∑ r : Fin N, ((zPoly m r.succ).1 ^ 2 + (zPoly m r.succ).2 ^ 2)
      let Dtail2 : MvPolynomial PIdx ℝ := (∏ m : Fin (k' + 1), tailPoly m) ^ 2
      let Lpoly : Fin (k' + 1) → MvPolynomial (Fin (N + 1)) (CPolyRing PIdx) := fun m ↦
        MvPolynomial.C (mkR (tailPoly m)) * MvPolynomial.X 0 -
          MvPolynomial.C (mkC (zPoly m 0)) *
            ∑ r : Fin N, MvPolynomial.C (mkC (cpolyConj (zPoly m r.succ))) * MvPolynomial.X r.succ
      let P2 (D : ℕ) : MvPolynomial (Fin (N + 1)) (CPolyRing PIdx) :=
        MvPolynomial.X 0 ^ (D - 2 * (k' + 1)) * (∏ m : Fin (k' + 1), Lpoly m) ^ 2
      let rat := veroneseBaryRat (M := M) zPoly wPoly
      let Q0 : MvPolynomial PIdx ℝ := rat.2 * Dtail2
      let P0 : AIdx → MvPolynomial PIdx ℝ := fun
        | Sum.inl (j, b) => (if b = 0 then (aPoly j).re else (aPoly j).im) * Q0
        | Sum.inr (Sum.inl (r, b)) =>
            let prodC := aPoly r.1.1 * (P2 (d r.1.1)).coeff r.1.2.1
            (if b = 0 then prodC.re else prodC.im) * rat.2
        | Sum.inr (Sum.inr idx) => rat.1 idx * Dtail2
      let P : Fin (Fintype.card AIdx) → MvPolynomial (Fin (Fintype.card PIdx)) ℝ :=
        fun k ↦ MvPolynomial.rename eP.symm (P0 (eA.symm k))
      let Q : MvPolynomial (Fin (Fintype.card PIdx)) ℝ := MvPolynomial.rename eP.symm Q0
      closure ((fun u : Fin (Fintype.card PIdx) → ℝ ↦
        eAmb (fun k ↦ MvPolynomial.aeval u (P k) / MvPolynomial.aeval u Q)) ''
        { u | MvPolynomial.aeval u Q ≠ 0 })
    have hTcov : ∀ ι : Fin (k' + 1) → Fin (N + 1),
        CoveredByDiff (T ι) (2 * h + 2 * N * (k' + 1) + k') := fun ι ↦ by
      rw [← hcardP]
      exact coveredByDiff_closure_real_rational_image_equiv eAmb _ _
    have hsub_raw : vassilievZeroRawV N d M (k' + 1) ⊆ ⋃ ι, T ι := by
      rintro ⟨⟨a, x⟩, y⟩ hraw
      obtain ⟨hyU, hx⟩ := mem_vassilievZeroRawV_iff.1 hraw
      dsimp only at hyU hx
      obtain ⟨p, w, hw0, hwsum, hy_eq⟩ := mem_veroneseSimplex_iff.1 hyU.1
      obtain ⟨_, hpinj, hne_base⟩ := veroneseSimplex_sdiff_rep_props hyU.2 hw0 hwsum hy_eq
      choose ι c hc using fun m : Fin (k' + 1) ↦ exists_chart_projPoint (p m)
      refine Set.mem_iUnion.2 ⟨ι, subset_closure ?_⟩
      let u0 : PIdx → ℝ := fun
        | Sum.inl (j, b) => if b = 0 then (a j).re else (a j).im
        | Sum.inr (Sum.inl (m, r, b)) => if b = 0 then (c m r).re else (c m r).im
        | Sum.inr (Sum.inr m) => w m.succ
      let u : Fin (Fintype.card PIdx) → ℝ := u0 ∘ eP
      let zVec : Fin (k' + 1) → Fin (N + 1) → ℂ :=
        fun m ↦ Fin.insertNth (α := fun _ ↦ ℂ) (ι m) (1 : ℂ) (c m)
      have hzVec_ne : ∀ m, zVec m ≠ 0 := fun m ↦ insertNth_one_ne_zero (ι m) (c m)
      have hzVec_p : ∀ m, projPointOfVec (zVec m) (hzVec_ne m) = p m := fun m ↦ by
        simp [zVec, projPointOfVec_insertNth, hc m]
      let aPoly : Fin h → CPolyRing PIdx := fun j ↦
        ⟨MvPolynomial.X (Sum.inl (j, 0)), MvPolynomial.X (Sum.inl (j, 1))⟩
      let zPoly : Fin (k' + 1) → Fin (N + 1) → CPoly PIdx := fun m i ↦
        Fin.succAboveCases (i := ι m) cpolyOne
          (fun r ↦ (MvPolynomial.X (Sum.inr (Sum.inl (m, r, 0))),
            MvPolynomial.X (Sum.inr (Sum.inl (m, r, 1))))) i
      let wPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ :=
        Fin.cons (1 - ∑ m : Fin k', MvPolynomial.X (Sum.inr (Sum.inr m)))
          (fun m ↦ MvPolynomial.X (Sum.inr (Sum.inr m)))
      let tailPoly : Fin (k' + 1) → MvPolynomial PIdx ℝ := fun m ↦
        ∑ r : Fin N, ((zPoly m r.succ).1 ^ 2 + (zPoly m r.succ).2 ^ 2)
      let Dtail2 : MvPolynomial PIdx ℝ := (∏ m : Fin (k' + 1), tailPoly m) ^ 2
      let Lpoly : Fin (k' + 1) → MvPolynomial (Fin (N + 1)) (CPolyRing PIdx) := fun m ↦
        MvPolynomial.C (mkR (tailPoly m)) * MvPolynomial.X 0 -
          MvPolynomial.C (mkC (zPoly m 0)) *
            ∑ r : Fin N, MvPolynomial.C (mkC (cpolyConj (zPoly m r.succ))) * MvPolynomial.X r.succ
      let P2 (D : ℕ) : MvPolynomial (Fin (N + 1)) (CPolyRing PIdx) :=
        MvPolynomial.X 0 ^ (D - 2 * (k' + 1)) * (∏ m : Fin (k' + 1), Lpoly m) ^ 2
      let rat := veroneseBaryRat (M := M) zPoly wPoly
      have ha_eval : ∀ j, cpolyRingEval u0 (aPoly j) = a j := fun j ↦ by
        apply Complex.ext <;> simp [cpolyRingEval, aPoly, u0]
      have hz_eval : ∀ m i, cpolyEval u0 (zPoly m i) = zVec m i := fun m i ↦ by
        refine Fin.succAboveCases (i := ι m) ?_ (fun r ↦ ?_) i
        · simp [zPoly, zVec]
        · apply Complex.ext <;> simp [zPoly, zVec, u0]
      have hw_eval : ∀ m, MvPolynomial.aeval u0 (wPoly m) = w m :=
        Fin.cases (by
          simp only [wPoly, Fin.cons_zero, map_sub, map_one, map_sum, MvPolynomial.aeval_X, u0]
          rw [Fin.sum_univ_succ] at hwsum; linarith) fun m ↦ by simp [wPoly, u0]
      have htail_val : ∀ m, MvPolynomial.aeval u0 (tailPoly m) =
          ∑ r : Fin N, Complex.normSq (zVec m r.succ) := fun m ↦ by
        simp only [tailPoly, map_sum, map_add, map_pow]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Complex.normSq_apply, ← cpolyEval_re u0 (zPoly m r.succ),
          ← cpolyEval_im u0 (zPoly m r.succ), hz_eval m r.succ]; ring
      have htail_pos : ∀ m, 0 < MvPolynomial.aeval u0 (tailPoly m) := fun m ↦ by
        rw [htail_val m]
        by_contra hle
        have h0 : ∑ r : Fin N, Complex.normSq (zVec m r.succ) = 0 :=
          le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
        have htail0 : ∀ r : Fin N, zVec m r.succ = 0 := fun r ↦
          Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
            (fun _ _ ↦ Complex.normSq_nonneg _)).1 h0 r (Finset.mem_univ r))
        have hz0 : zVec m 0 ≠ 0 := fun hzero ↦
          hzVec_ne m (funext (Fin.cases hzero htail0))
        apply hne_base m
        rw [← hzVec_p m, basePoint_eq_projPointOfVec,
          projPointOfVec_eq_iff (hzVec_ne m) (baseVec_ne_zero N)]
        refine ⟨zVec m 0, hz0, funext (Fin.cases (by simp [baseVec_zero])
          fun r ↦ by simp [baseVec_succ_eq_zero, htail0 r])⟩
      have hDtail2_ne : MvPolynomial.aeval u0 Dtail2 ≠ 0 := by
        simp only [Dtail2, map_pow, map_prod]
        exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.2 fun m _ ↦ (htail_pos m).ne')
      have hrat := veroneseBaryRat_spec (M := M) zPoly wPoly u0 fun m ↦ by
        rw [show (fun i ↦ cpolyEval u0 (zPoly m i)) = zVec m from funext (hz_eval m)]
        exact hzVec_ne m
      have hLmap : ∀ m, MvPolynomial.map (cpolyRingEval u0) (Lpoly m) =
          MvPolynomial.C ((MvPolynomial.aeval u0 (tailPoly m) : ℝ) : ℂ) *
            baseLinearForm (p m) := fun m ↦ by
        rw [← hzVec_p m, baseLinearForm_projPointOfVec (hzVec_ne m)]
        have htm_ne : ((MvPolynomial.aeval u0 (tailPoly m) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (htail_pos m).ne'
        have htm_eq : MvPolynomial.aeval u0 (tailPoly m) =
            ∑ r : Fin N, Complex.normSq (zVec m r.succ) := htail_val m
        simp only [Lpoly, baseLinearFormVec_eq, map_sub, map_mul, map_sum, MvPolynomial.map_C,
          MvPolynomial.map_X, mul_sub]
        refine congrArg₂ (· - ·) ?_ ?_
        · have h1 : cpolyRingEval u0 (mkR (tailPoly m)) =
              ((MvPolynomial.aeval u0 (tailPoly m) : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [cpolyRingEval, mkR]
          rw [h1]
        · rw [← mul_assoc, ← map_mul]
          have hdiv : ((MvPolynomial.aeval u0 (tailPoly m) : ℝ) : ℂ) *
              (zVec m 0 / ((∑ r : Fin N, Complex.normSq (zVec m r.succ) : ℝ) : ℂ)) =
              zVec m 0 := by
            rw [← htm_eq, mul_div_cancel₀ _ htm_ne]
          have hc0 : cpolyRingEval u0 (mkC (zPoly m 0)) = zVec m 0 := by
            rw [← hz_eval m 0]; apply Complex.ext <;> simp [cpolyRingEval, mkC]
          have hsum_eq : ∑ r : Fin N,
                MvPolynomial.C (cpolyRingEval u0 (mkC (cpolyConj (zPoly m r.succ)))) *
                  MvPolynomial.X r.succ =
              ∑ r : Fin N, MvPolynomial.C (starRingEnd ℂ (zVec m r.succ)) *
                MvPolynomial.X r.succ :=
            Finset.sum_congr rfl fun r _ ↦ by
              congr 2
              rw [← hz_eval m r.succ, ← cpolyEval_conj u0]
              apply Complex.ext
              · change MvPolynomial.aeval u0 (cpolyConj (zPoly m r.succ)).1 =
                  (cpolyEval u0 (cpolyConj (zPoly m r.succ))).re
                rw [cpolyEval_re]
              · change MvPolynomial.aeval u0 (cpolyConj (zPoly m r.succ)).2 =
                  (cpolyEval u0 (cpolyConj (zPoly m r.succ))).im
                rw [cpolyEval_im]
          rw [hc0, hsum_eq, hdiv]
      have hP2map : ∀ D, MvPolynomial.map (cpolyRingEval u0) (P2 D) =
          MvPolynomial.C ((MvPolynomial.aeval u0 Dtail2 : ℝ) : ℂ) *
            canonicalOrderTwoPoly D (simplexVertices N M (k' + 1) y) := fun D ↦ by
        have hv_eq := simplexVertices_eq_image hs hyU hw0 hwsum hy_eq
        have hcard := card_simplexVertices hs hyU
        have hprod_S : ∏ q ∈ simplexVertices N M (k' + 1) y, baseLinearForm q =
            ∏ m : Fin (k' + 1), baseLinearForm (p m) := by
          rw [hv_eq, Finset.prod_image (g := p) (fun i _ j _ h ↦ hpinj h)]
        dsimp only [P2]
        rw [canonicalOrderTwoPoly_eq, hcard, hprod_S, map_mul, map_pow, MvPolynomial.map_X,
          map_pow, map_prod]
        simp only [hLmap, Finset.prod_mul_distrib, mul_pow, ← map_prod, ← map_pow]
        have hD : (∏ m : Fin (k' + 1), ((MvPolynomial.aeval u0 (tailPoly m) : ℝ) : ℂ)) ^ 2 =
            ((MvPolynomial.aeval u0 Dtail2 : ℝ) : ℂ) := by
          simp [Dtail2, map_pow, map_prod]
        rw [hD]; ring
      have haeval_ren : ∀ f : MvPolynomial PIdx ℝ,
          MvPolynomial.aeval u (MvPolynomial.rename eP.symm f) = MvPolynomial.aeval u0 f :=
        fun f ↦ by rw [MvPolynomial.aeval_rename]; congr 1; ext idx; simp [u]
      have hQ0_ne : MvPolynomial.aeval u0 (rat.2 * Dtail2) ≠ 0 := by
        rw [map_mul]; exact mul_ne_zero hrat.1 hDtail2_ne
      refine ⟨u, ?_, ?_⟩
      · change MvPolynomial.aeval u (MvPolynomial.rename eP.symm (rat.2 * Dtail2)) ≠ 0
        rw [haeval_ren]; exact hQ0_ne
      apply Prod.ext
      · apply Prod.ext
        · ext j
          rw [heAmb_a]
          apply Complex.ext
          · dsimp only
            rw [Equiv.symm_apply_apply]
            change MvPolynomial.aeval u (MvPolynomial.rename eP.symm
                (MvPolynomial.X (Sum.inl (j, 0)) * (rat.2 * Dtail2))) /
              MvPolynomial.aeval u (MvPolynomial.rename eP.symm (rat.2 * Dtail2)) = (a j).re
            rw [haeval_ren, haeval_ren, map_mul, mul_div_cancel_right₀ _ hQ0_ne,
              MvPolynomial.aeval_X]
            simp [u0]
          · dsimp only
            rw [Equiv.symm_apply_apply]
            change MvPolynomial.aeval u (MvPolynomial.rename eP.symm
                (MvPolynomial.X (Sum.inl (j, 1)) * (rat.2 * Dtail2))) /
              MvPolynomial.aeval u (MvPolynomial.rename eP.symm (rat.2 * Dtail2)) = (a j).im
            rw [haeval_ren, haeval_ren, map_mul, mul_div_cancel_right₀ _ hQ0_ne,
              MvPolynomial.aeval_X]
            simp [u0]
        · ext r
          have hcoeff_eq : cpolyRingEval u0 (aPoly r.1.1 * (P2 (d r.1.1)).coeff r.1.2.1) =
              ((MvPolynomial.aeval u0 Dtail2 : ℝ) : ℂ) * x r := by
            rw [map_mul, ha_eval, ← MvPolynomial.coeff_map, hP2map, MvPolynomial.coeff_C_mul,
              hx, orderTwoShear_apply]
            ring
          rw [heAmb_x]
          apply Complex.ext
          · dsimp only
            rw [Equiv.symm_apply_apply]
            change (MvPolynomial.aeval u (MvPolynomial.rename eP.symm
                ((aPoly r.1.1 * (P2 (d r.1.1)).coeff r.1.2.1).re * rat.2)) /
              MvPolynomial.aeval u (MvPolynomial.rename eP.symm (rat.2 * Dtail2))) = (x r).re
            rw [haeval_ren, haeval_ren, map_mul, map_mul, mul_comm (MvPolynomial.aeval u0 rat.2),
              mul_div_mul_right _ _ hrat.1]
            have hre : MvPolynomial.aeval u0 (aPoly r.1.1 * (P2 (d r.1.1)).coeff r.1.2.1).re =
                MvPolynomial.aeval u0 Dtail2 * (x r).re := by
              simpa [cpolyRingEval, Complex.re_ofReal_mul] using congrArg Complex.re hcoeff_eq
            rw [hre, mul_div_cancel_left₀ _ hDtail2_ne]
          · dsimp only
            rw [Equiv.symm_apply_apply]
            change (MvPolynomial.aeval u (MvPolynomial.rename eP.symm
                ((aPoly r.1.1 * (P2 (d r.1.1)).coeff r.1.2.1).im * rat.2)) /
              MvPolynomial.aeval u (MvPolynomial.rename eP.symm (rat.2 * Dtail2))) = (x r).im
            rw [haeval_ren, haeval_ren, map_mul, map_mul, mul_comm (MvPolynomial.aeval u0 rat.2),
              mul_div_mul_right _ _ hrat.1]
            have him : MvPolynomial.aeval u0 (aPoly r.1.1 * (P2 (d r.1.1)).coeff r.1.2.1).im =
                MvPolynomial.aeval u0 Dtail2 * (x r).im := by
              simpa [cpolyRingEval, Complex.im_ofReal_mul] using congrArg Complex.im hcoeff_eq
            rw [him, mul_div_cancel_left₀ _ hDtail2_ne]
      · ext idx
        rw [heAmb_y]
        dsimp only
        rw [Equiv.symm_apply_apply]
        change MvPolynomial.aeval u (MvPolynomial.rename eP.symm (rat.1 idx * Dtail2)) /
          MvPolynomial.aeval u (MvPolynomial.rename eP.symm (rat.2 * Dtail2)) = y idx
        rw [haeval_ren, haeval_ren, map_mul, map_mul, mul_div_mul_right _ _ hDtail2_ne,
          ← hrat.2 idx, hy_eq]
        refine congrArg (fun v : VerAmb N M ↦ v idx) (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [hw_eval m, show (fun i ↦ cpolyEval u0 (zPoly m i)) = zVec m from funext (hz_eval m),
          ← veroneseEmbed_projPointOfVec (hzVec_ne m), hzVec_p m]
    have hcl_T : IsClosed (⋃ ι, T ι) := isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
    have hsub : vassilievZeroV N d M (k' + 1) ⊆ ⋃ ι, T ι := by
      rw [vassilievZeroV_eq_closure]
      exact closure_minimal hsub_raw hcl_T
    simpa only [Nat.add_sub_cancel] using (CoveredByDiff.iUnion hTcov).mono hsub

/-- Vanishing of neighborhood cohomology on inner bad strata `(vassilievBadH k, vassilievLocusH k)`
for `1 ≤ h < N`, `2 * (k + 1) ≤ M + 1`, `∀ j, 2 * (k + 1) ≤ d j`,
`2 * N * (k + 1) + k + 2 * (N - h) + 3 ≤ dim_H`, and `dim_H - 2(N - h) - 1 ≤ p ≤ dim_H`. -/
theorem isZero_nbhdCohomology_vassilievBadH {N h M k p : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h < N) (hs : 2 * (k + 1) ≤ M + 1) (hd : ∀ j, 2 * (k + 1) ≤ d j)
    (hdim : 2 * N * (k + 1) + k + 2 * (N - h) + 3 ≤ Module.finrank ℝ (RestHyp N d))
    (hplo : Module.finrank ℝ (RestHyp N d) - 2 * (N - h) - 1 ≤ p)
    (hphi : p ≤ Module.finrank ℝ (RestHyp N d)) :
    IsZero (nbhdCohomology
      (TopCat.of (SphereComp (RestHyp N d) ×
        ↥(Metric.closedBall (0 : VerAmb N M) 2)))
      (prodClosedCompactify (RestHyp N d) (VerAmb N M) 2
        (vassilievBadH N d M k))
      (prodClosedCompactify (RestHyp N d) (VerAmb N M) 2
        (vassilievLocusH N d M k)) p) := by
  let K := 2 * (N - h)
  let dimH := Module.finrank ℝ (RestHyp N d)
  have hDE2 : 2 ≤ Module.finrank ℝ (VerAmb N M) := by
    have h1 := le_finrank_VerAmb (N := N) (M := M) (by omega)
    have h2 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
    omega
  have hAb : ∀ q ∈ vassilievBadH N d M k, ‖q.2‖ ≤ 1 := fun q hq ↦
    norm_snd_le_one_of_mem_vassilievLocus (q := sliceVeroneseMap N d M q)
      (vassilievBadSlice_subset_vassilievLocus_succ hh hq)
  have hcovInA := coveredByDiff_closure_singHullHInA (N := N) (d := d) (M := M) (k := k + 1)
    hh (le_of_lt hN) (Nat.succ_pos k) hd
  have hcovZ := coveredByDiff_vassilievZeroH N d M (k + 1)
  have hdiff : vassilievBadH N d M k \ vassilievLocusH N d M k ⊆
      singHullHInA N d M (k + 1) ∪ vassilievZeroH N d M (k + 1) := by
    rintro ⟨x, y⟩ ⟨hbad, hnot⟩
    rcases mem_vassilievBadSlice_iff.1 hbad with hmid | hzero
    · have hsub := (vassilievMid_sdiff_subset hs ⟨hmid, hnot⟩).2
      change ((tupleSplitHomeo N d (tupleOfSplit (0, x))).2, y) ∈
        singHullHInA N d M (k + 1) at hsub
      rw [tupleSplitHomeo_tupleOfSplit] at hsub
      exact Or.inl hsub
    · exact Or.inr hzero
  have hclosedBad : IsClosed (vassilievBadH N d M k) :=
    (isClosed_vassilievBadSlice N d M k).preimage (continuous_sliceVeroneseMap N d M)
  have hclosedZero : IsClosed (vassilievZeroH N d M (k + 1)) :=
    (isClosed_vassilievZeroSlice N d M (k + 1)).preimage (continuous_sliceVeroneseMap N d M)
  cases k with
  | zero =>
    have h0_eq : vassilievLocusH N d M 0 = ∅ := by
      change sliceVeroneseMap N d M ⁻¹' vassilievLocus N d M 0 = ∅
      rw [vassilievLocus_zero, Set.preimage_empty]
    have hL0 : prodClosedCompactify (RestHyp N d) (VerAmb N M) 2 (vassilievLocusH N d M 0) =
        {sphereInfty (RestHyp N d)} ×ˢ
          (Set.univ : Set ↥(Metric.closedBall (0 : VerAmb N M) 2)) := by
      ext ⟨q, y⟩
      simp [mem_prodClosedCompactify, h0_eq]
    rw [hL0]
    have hbad_sub : vassilievBadH N d M 0 ⊆
        closure (singHullHInA N d M 1) ∪ vassilievZeroH N d M 1 := by
      intro q hq
      have h1 := hdiff ⟨hq, by rw [h0_eq]; exact id⟩
      exact h1.imp (fun h ↦ subset_closure h) id
    have hcovA : CoveredByDiff (vassilievBadH N d M 0) (dimH - K - 2) := by
      have h1 : CoveredByDiff (closure (singHullHInA N d M 1)) (dimH - K - 2) :=
        hcovInA.mono_dim (by omega)
      have h2 : CoveredByDiff (vassilievZeroH N d M 1) (dimH - K - 2) :=
        hcovZ.mono_dim (by dsimp only [K, dimH] at *; omega)
      exact (h1.union h2).mono hbad_sub
    exact isZero_nbhdCohomology_prodClosedCompactify_of_coveredByDiff
      zero_lt_one one_lt_two hclosedBad hAb hcovA (by dsimp only [K, dimH] at *; omega)
      (by dsimp only [dimH] at *; omega)
  | succ k' =>
    have hcovS : CoveredByDiff
        (closure (singHullHInA N d M (k' + 2) ∪ vassilievZeroH N d M (k' + 2)))
        (dimH - K - 3) := by
      rw [closure_union, hclosedZero.closure_eq]
      exact (hcovInA.mono_dim (by omega)).union
        (hcovZ.mono_dim (by dsimp only [K, dimH] at *; omega))
    have hclosedLocus : IsClosed (vassilievLocusH N d M (k' + 1)) :=
      (isClosed_vassilievLocus N d M (k' + 1)).preimage (continuous_sliceVeroneseMap N d M)
    exact isZero_nbhdCohomology_prodClosedCompactify_diff_of_coveredByDiff
      zero_lt_one one_lt_two hclosedBad hclosedLocus
      (Set.preimage_mono (vassilievLocus_subset_vassilievBadSlice N d M (k' + 1)))
      hAb hdiff hcovS (by dsimp only [K, dimH] at *; omega) (by dsimp only [dimH] at *; omega)

/-- Vanishing of neighborhood cohomology on inner bad strata `(vassilievBadV k, vassilievLocusV k)`
for `1 ≤ h < N`, `2 * (k + 1) ≤ M + 1`, `∀ j, 2 * (k + 1) ≤ d j`,
`2 * N * (k + 1) + k + 2 * (N - h) + 3 ≤ dim_H`, and `dim_H - 2(N - h) - 1 ≤ p ≤ dim_H`
(at degree `r_F + p`). -/
theorem isZero_nbhdCohomology_vassilievBadV {N h M k p : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h < N) (hs : 2 * (k + 1) ≤ M + 1) (hd : ∀ j, 2 * (k + 1) ≤ d j)
    (hdim : 2 * N * (k + 1) + k + 2 * (N - h) + 3 ≤ Module.finrank ℝ (RestHyp N d))
    (hplo : Module.finrank ℝ (RestHyp N d) - 2 * (N - h) - 1 ≤ p)
    (hphi : p ≤ Module.finrank ℝ (RestHyp N d)) :
    IsZero (nbhdCohomology
      (TopCat.of (SphereComp (BaseFib h × RestHyp N d) ×
        ↥(Metric.closedBall (0 : VerAmb N M) 2)))
      (prodClosedCompactify (BaseFib h × RestHyp N d) (VerAmb N M) 2
        (vassilievBadV N d M k))
      (prodClosedCompactify (BaseFib h × RestHyp N d) (VerAmb N M) 2
        (vassilievLocusV N d M k))
      (Module.finrank ℝ (BaseFib h) + p)) := by
  let K := 2 * (N - h)
  let dimH := Module.finrank ℝ (RestHyp N d)
  let rF := Module.finrank ℝ (BaseFib h)
  have hrF : rF = 2 * h := finrank_BaseFib h
  have hDE2 : 2 ≤ Module.finrank ℝ (VerAmb N M) := by
    have h1 := le_finrank_VerAmb (N := N) (M := M) (by omega)
    have h2 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
    omega
  have hAb : ∀ q ∈ vassilievBadV N d M k, ‖q.2‖ ≤ 1 := fun q hq ↦
    norm_snd_le_one_of_mem_vassilievLocus (q := splitVeroneseMap N d M q)
      (vassilievBadV_subset_vassilievLocusV_succ hh hs hd hq)
  let emb : RestHyp N d × VerAmb N M →L[ℝ] (BaseFib h × RestHyp N d) × VerAmb N M :=
    (ContinuousLinearMap.inr ℝ (BaseFib h) (RestHyp N d)).prodMap (ContinuousLinearMap.id ℝ _)
  have hcovInA : CoveredByDiff (closure (emb '' singHullHInA N d M (k + 1)))
      (rF + dimH - K - 3) := by
    have h1 := (coveredByDiff_closure_singHullHInA (N := N) (d := d) (M := M) (k := k + 1)
      hh (le_of_lt hN) (Nat.succ_pos k) hd).image_continuousLinearMap emb
    have hcl_emb : closure (emb '' singHullHInA N d M (k + 1)) ⊆
        emb '' closure (singHullHInA N d M (k + 1)) := by
      have hemb_cl : IsClosed (emb '' closure (singHullHInA N d M (k + 1))) := by
        have hpre : emb '' closure (singHullHInA N d M (k + 1)) =
            { q : (BaseFib h × RestHyp N d) × VerAmb N M |
              q.1.1 = 0 ∧ (q.1.2, q.2) ∈ closure (singHullHInA N d M (k + 1)) } := by
          ext ⟨⟨a, x⟩, y⟩
          constructor
          · rintro ⟨⟨x', y'⟩, hmem, hEq⟩
            have ha : 0 = a :=
              congrArg (fun q : (BaseFib h × RestHyp N d) × VerAmb N M ↦ q.1.1) hEq
            have hx : x' = x :=
              congrArg (fun q : (BaseFib h × RestHyp N d) × VerAmb N M ↦ q.1.2) hEq
            have hy : y' = y := congrArg Prod.snd hEq
            exact ⟨ha.symm, hx ▸ hy ▸ hmem⟩
          · rintro ⟨ha, hmem⟩
            exact ⟨(x, y), hmem, by subst ha; rfl⟩
        rw [hpre]
        exact (isClosed_eq (continuous_fst.comp continuous_fst) continuous_const).inter
          (isClosed_closure.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      exact closure_minimal (Set.image_mono subset_closure) hemb_cl
    exact (h1.mono hcl_emb).mono_dim (by dsimp only [rF, dimH, K] at *; omega)
  have hcovZ : CoveredByDiff (vassilievZeroV N d M (k + 1)) (rF + dimH - K - 3) :=
    (coveredByDiff_vassilievZeroV (d := d) hs).mono_dim
      (by dsimp only [K, dimH] at *; omega)
  have hdiff : vassilievBadV N d M k \ vassilievLocusV N d M k ⊆
      emb '' singHullHInA N d M (k + 1) ∪ vassilievZeroV N d M (k + 1) := by
    rintro ⟨⟨a, x⟩, y⟩ ⟨hbad, hnot⟩
    rcases mem_vassilievBadV_iff.1 hbad with hmid | hzero
    · obtain ⟨hbase, hsing⟩ := vassilievMid_sdiff_subset hs ⟨hmid, hnot⟩
      have ha : a = 0 := by
        have h0 := (tupleSplitHomeo_fst_eq_zero_iff (tupleOfSplit (a, x))).2 hbase
        rw [tupleSplitHomeo_tupleOfSplit] at h0
        exact h0
      have hx : (x, y) ∈ singHullHInA N d M (k + 1) := by
        change ((tupleSplitHomeo N d (tupleOfSplit (a, x))).2, y) ∈
          singHullHInA N d M (k + 1) at hsing
        rwa [tupleSplitHomeo_tupleOfSplit] at hsing
      exact Or.inl ⟨(x, y), hx, by subst ha; rfl⟩
    · exact Or.inr hzero
  have hcovS : CoveredByDiff
      (closure (emb '' singHullHInA N d M (k + 1) ∪ vassilievZeroV N d M (k + 1)))
      (rF + dimH - K - 3) := by
    rw [closure_union, (isClosed_vassilievZeroV N d M (k + 1)).closure_eq]
    exact hcovInA.union hcovZ
  have hfinV : Module.finrank ℝ (BaseFib h × RestHyp N d) = rF + dimH := Module.finrank_prod
  have hclosedLocus : IsClosed (vassilievLocusV N d M k) :=
    (isClosed_vassilievLocus N d M k).preimage (continuous_splitVeroneseMap N d M)
  exact isZero_nbhdCohomology_prodClosedCompactify_diff_of_coveredByDiff
    zero_lt_one one_lt_two (isClosed_vassilievBadV N d M k) hclosedLocus
    (vassilievLocusV_subset_vassilievBadV N d M k) hAb hdiff hcovS
    (by dsimp only [rF, dimH, K] at *; omega) (by rw [hfinV]; omega)

/-- Vanishing of neighborhood cohomology on the Carathéodory tail
`(vassilievHullH, vassilievLocusH R)` for `1 ≤ h < N`, `2 * (N - h) + 2 ≤ R`,
`∀ j, 2 * (dim_ℝ (VerAmb N M) + 2) ≤ d j`, `2 * (N - h) + 4 ≤ dim_H`, and
`dim_H - 2(N - h) - 1 ≤ p ≤ dim_H`. -/
theorem isZero_nbhdCohomology_vassilievTailH {N h M R p : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h < N) (hR : 2 * (N - h) + 2 ≤ R)
    (hd : ∀ j, 2 * (Module.finrank ℝ (VerAmb N M) + 2) ≤ d j)
    (hdim : 2 * (N - h) + 4 ≤ Module.finrank ℝ (RestHyp N d))
    (hplo : Module.finrank ℝ (RestHyp N d) - 2 * (N - h) - 1 ≤ p)
    (hphi : p ≤ Module.finrank ℝ (RestHyp N d)) :
    IsZero (nbhdCohomology
      (TopCat.of (SphereComp (RestHyp N d) ×
        ↥(Metric.closedBall (0 : VerAmb N M) 2)))
      (prodClosedCompactify (RestHyp N d) (VerAmb N M) 2
        (vassilievHullH N d M))
      (prodClosedCompactify (RestHyp N d) (VerAmb N M) 2
        (vassilievLocusH N d M R)) p) := by
  let K := 2 * (N - h)
  let dimH := Module.finrank ℝ (RestHyp N d)
  let D_E := Module.finrank ℝ (VerAmb N M)
  have hDE2 : 2 ≤ D_E := by
    have h1 := le_finrank_VerAmb (N := N) (M := M) (by omega)
    have h2 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
    dsimp only [D_E]; omega
  let I := Finset.Icc (R + 1) (D_E + 1)
  let S : Set (RestHyp N d × VerAmb N M) :=
    ⋃ s : ↥I, (singHullHOut N d M s.1 ∪ singHullHInA N d M s.1)
  have hdiff : vassilievHullH N d M \ vassilievLocusH N d M R ⊆ S := by
    rintro ⟨x, y⟩ ⟨hhull, hnot⟩
    obtain ⟨t, _, ht_le, p, w, hpinj, hsing, hwpos, hwsum, hy⟩ :=
      exists_caratheodory_of_mem_vassilievHull hhull
    have ht_gt : R < t := by
      by_contra hle
      exact hnot (Set.preimage_mono (vassilievLocus_mono (Nat.le_of_not_lt hle))
        (mem_vassilievLocus_iff.2 ⟨p, w, hsing, fun a ↦ (hwpos a).le, hwsum, hy⟩))
    refine Set.mem_iUnion.2 ⟨⟨t, Finset.mem_Icc.2 ⟨by omega, ht_le⟩⟩, ?_⟩
    by_cases hbase : ∃ a₀, p a₀ = basePoint N
    · exact Or.inr (mem_singHullHInA_iff.2 ⟨p, w, hpinj, hbase, hsing,
        fun a ↦ (hwpos a).le, hwsum, hy⟩)
    · push Not at hbase
      exact Or.inl (mem_singHullHOut_iff.2 ⟨p, w, hpinj, hbase, hsing,
        fun a ↦ (hwpos a).le, hwsum, hy⟩)
  have hcov_cl : CoveredByDiff (closure S) (dimH - K - 4) := by
    have hcl_sub : closure S ⊆
        ⋃ s : ↥I, (closure (singHullHOut N d M s.1) ∪ closure (singHullHInA N d M s.1)) :=
      closure_minimal (Set.iUnion_mono fun _ ↦ Set.union_subset_union subset_closure subset_closure)
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure.union isClosed_closure)
    refine (CoveredByDiff.iUnion fun s : ↥I ↦ ?_).mono hcl_sub
    have hs_mem := Finset.mem_Icc.1 s.2
    have hds : ∀ j, 2 * (s.1 + 1) ≤ d j := fun j ↦
      (Nat.mul_le_mul_left 2 (by omega : s.1 + 1 ≤ D_E + 2)).trans (hd j)
    have hOut : CoveredByDiff (closure (singHullHOut N d M s.1)) (dimH - K - 4) :=
      (coveredByDiff_closure_singHullHOut (N := N) (d := d) (M := M) (k := s.1)
        hh (by omega) hds).mono_dim (by dsimp only [dimH, K] at *; omega)
    have hIn : CoveredByDiff (closure (singHullHInA N d M s.1)) (dimH - K - 4) :=
      (coveredByDiff_closure_singHullHInA (N := N) (d := d) (M := M) (k := s.1)
        hh (le_of_lt hN) (by omega) fun j ↦ by have := hds j; omega).mono_dim
          (by dsimp only [dimH, K] at *; omega)
    exact hOut.union hIn
  have hclosedHull : IsClosed (vassilievHullH N d M) :=
    (isClosed_vassilievHull N d M).preimage (continuous_sliceVeroneseMap N d M)
  have hclosedLocus : IsClosed (vassilievLocusH N d M R) :=
    (isClosed_vassilievLocus N d M R).preimage (continuous_sliceVeroneseMap N d M)
  exact isZero_nbhdCohomology_prodClosedCompactify_diff_of_coveredByDiff
    zero_lt_one one_lt_two hclosedHull hclosedLocus
    (Set.preimage_mono (vassilievLocus_subset_vassilievHull N d M R))
    (fun q hq ↦ norm_snd_le_one_of_mem_vassilievHull (q := sliceVeroneseMap N d M q) hq)
    hdiff hcov_cl
    (by dsimp only [dimH, K] at *; omega) (by dsimp only [D_E, dimH] at *; omega)

/-- Vanishing of neighborhood cohomology on the Carathéodory tail
`(vassilievHullV, vassilievLocusV R)` for `1 ≤ h < N`, `2 * (N - h) + 2 ≤ R`,
`∀ j, 2 * (dim_ℝ (VerAmb N M) + 2) ≤ d j`, `2 * (N - h) + 4 ≤ dim_H`, and
`dim_H - 2(N - h) - 1 ≤ p ≤ dim_H` (at degree `r_F + p`). -/
theorem isZero_nbhdCohomology_vassilievTailV {N h M R p : ℕ} {d : Fin h → ℕ}
    (hh : 1 ≤ h) (hN : h < N) (hR : 2 * (N - h) + 2 ≤ R)
    (hd : ∀ j, 2 * (Module.finrank ℝ (VerAmb N M) + 2) ≤ d j)
    (hdim : 2 * (N - h) + 4 ≤ Module.finrank ℝ (RestHyp N d))
    (hplo : Module.finrank ℝ (RestHyp N d) - 2 * (N - h) - 1 ≤ p)
    (hphi : p ≤ Module.finrank ℝ (RestHyp N d)) :
    IsZero (nbhdCohomology
      (TopCat.of (SphereComp (BaseFib h × RestHyp N d) ×
        ↥(Metric.closedBall (0 : VerAmb N M) 2)))
      (prodClosedCompactify (BaseFib h × RestHyp N d) (VerAmb N M) 2
        (vassilievHullV N d M))
      (prodClosedCompactify (BaseFib h × RestHyp N d) (VerAmb N M) 2
        (vassilievLocusV N d M R))
      (Module.finrank ℝ (BaseFib h) + p)) := by
  let K := 2 * (N - h)
  let dimH := Module.finrank ℝ (RestHyp N d)
  let rF := Module.finrank ℝ (BaseFib h)
  let D_E := Module.finrank ℝ (VerAmb N M)
  have hDE2 : 2 ≤ D_E := by
    have h1 := le_finrank_VerAmb (N := N) (M := M) (by omega)
    have h2 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
    dsimp only [D_E]; omega
  have hfinV : Module.finrank ℝ (BaseFib h × RestHyp N d) = rF + dimH := Module.finrank_prod
  let I := Finset.Icc (R + 1) (D_E + 1)
  let S : Set ((BaseFib h × RestHyp N d) × VerAmb N M) := ⋃ s : ↥I, singHullV N d M s.1
  have hdiff : vassilievHullV N d M \ vassilievLocusV N d M R ⊆ S := by
    rintro q ⟨hhull, hnot⟩
    obtain ⟨t, _, ht_le, p, w, hpinj, hsing, hwpos, hwsum, hy⟩ :=
      exists_caratheodory_of_mem_vassilievHull hhull
    have ht_gt : R < t := by
      by_contra hle
      exact hnot (Set.preimage_mono (vassilievLocus_mono (Nat.le_of_not_lt hle))
        (mem_vassilievLocus_iff.2 ⟨p, w, hsing, fun a ↦ (hwpos a).le, hwsum, hy⟩))
    exact Set.mem_iUnion.2 ⟨⟨t, Finset.mem_Icc.2 ⟨by omega, ht_le⟩⟩,
      mem_singHullV_iff.2 ⟨p, w, hpinj, hsing, fun a ↦ (hwpos a).le, hwsum, hy⟩⟩
  have hcov_cl : CoveredByDiff (closure S) (rF + dimH - K - 4) := by
    have hcl_sub : closure S ⊆ ⋃ s : ↥I, closure (singHullV N d M s.1) :=
      closure_minimal (Set.iUnion_mono fun _ ↦ subset_closure)
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    refine (CoveredByDiff.iUnion fun s : ↥I ↦ ?_).mono hcl_sub
    have hs_mem := Finset.mem_Icc.1 s.2
    have hds : ∀ j, 2 * s.1 ≤ d j := fun j ↦
      (Nat.mul_le_mul_left 2 (by omega : s.1 ≤ D_E + 2)).trans (hd j)
    have hV := coveredByDiff_closure_singHullV (N := N) (d := d) (M := M) (k := s.1)
      hh (by omega) hds
    rw [hfinV] at hV
    exact hV.mono_dim (by dsimp only [K] at *; omega)
  have hclosedHull : IsClosed (vassilievHullV N d M) :=
    (isClosed_vassilievHull N d M).preimage (continuous_splitVeroneseMap N d M)
  have hclosedLocus : IsClosed (vassilievLocusV N d M R) :=
    (isClosed_vassilievLocus N d M R).preimage (continuous_splitVeroneseMap N d M)
  exact isZero_nbhdCohomology_prodClosedCompactify_diff_of_coveredByDiff
    zero_lt_one one_lt_two hclosedHull hclosedLocus
    (Set.preimage_mono (vassilievLocus_subset_vassilievHull N d M R))
    (fun q hq ↦ norm_snd_le_one_of_mem_vassilievHull (q := splitVeroneseMap N d M q) hq)
    hdiff hcov_cl
    (by dsimp only [rF, dimH, K] at *; omega) (by rw [hfinV]; dsimp only [D_E] at *; omega)

end RationalDimensionBounds

end PaperLib.AlgebraicGeometry

end
