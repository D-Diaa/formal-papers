/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelStandard

/-!
# Wall-Crossing, Bott–Samelson, and Soergel Bimodules

For a root pairing `P : RootPairing ι F M N` over a field `F` of characteristic zero with base
`b : P.Base`, this file constructs:

* the Frobenius right tensor functor `frobTensorRight P B i` (`B ⊗_R B_i`) and elementary
  wall-crossing bimodule `wallBimodule P i` (`B_i`),
* the quadratic isomorphism `B_i ⊗_R B_i ≅ B_i(1) ⊕ B_i(-1)`,
* the Frobenius biadjunction `(B ⊗_R B_i ⟶ C) ≃ₗ[F] (B ⟶ C ⊗_R B_i)`,
* the two exact standard/costandard sequences for `R_w ⊗_R B_i`,
* Bott–Samelson bimodules `bottSamelson P b l` and the Karoubi-closed category of Soergel
  bimodules `IsSoergelBimodule P b`, together with tensor closure, finite-dimensional pieces,
  left-finiteness, finite-dimensional degree-0 `Hom` spaces, and bounded-below gradings.
-/

@[expose] public section

namespace SoergelBimodule

open CategoryTheory RootPairing TauCeti

universe uι uF uM uN

variable {ι : Type uι} {F : Type uF} {M : Type uM} {N : Type uN}
  [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

section WallCrossing

variable [CharZero F] (P : RootPairing ι F M N)

private theorem demazureOp_one (i : ι) :
    (demazureOp P i).demazure (1 : soergelRing F N) = 0 :=
  demazureOp_eq_zero_of_mem_invariants P i (invariantsSubalgebra P i).one_mem

private theorem demazureOp_algebraMap (i : ι) (c : F) :
    (demazureOp P i).demazure (algebraMap F (soergelRing F N) c) = 0 :=
  demazureOp_eq_zero_of_mem_invariants P i ((invariantsSubalgebra P i).algebraMap_mem c)

omit [CharZero F] in
private theorem halfCoroot_pow_two_mem_invariants (i : ι) :
    halfCoroot P i ^ 2 ∈ invariantsSubalgebra P i := by
  rw [sq]; exact halfCoroot_sq_mem_invariants P i

private theorem demazureOp_mul_right_decomp (i : ι) (r s : soergelRing F N) :
    (demazureOp P i).demazure (r * s) =
      (demazureOp P i).demazure (r * halfCoroot P i) * (demazureOp P i).demazure s +
        (demazureOp P i).demazure r * (demazureOp P i).demazure (s * halfCoroot P i) := by
  have hr := frobenius_decomp P i r
  have h1 := demazureOp_mul_of_mem_invariants P i
    (demazureOp_mem_invariants P i (r * halfCoroot P i)) s
  have h2 := demazureOp_mul_of_mem_invariants P i
    (demazureOp_mem_invariants P i r) (halfCoroot P i * s)
  conv_lhs => rw [hr, add_mul, map_add, mul_assoc, h1, h2]
  rw [mul_comm (halfCoroot P i) s]

private theorem demazureOp_mul_halfCoroot_decomp (i : ι) (r s : soergelRing F N) :
    (demazureOp P i).demazure (r * s * halfCoroot P i) =
      (demazureOp P i).demazure (r * halfCoroot P i) *
          (demazureOp P i).demazure (s * halfCoroot P i) +
        (demazureOp P i).demazure r * (halfCoroot P i ^ 2 * (demazureOp P i).demazure s) := by
  have hr := frobenius_decomp P i r
  have h1 := demazureOp_mul_of_mem_invariants P i
    (demazureOp_mem_invariants P i (r * halfCoroot P i)) (s * halfCoroot P i)
  have h2 := demazureOp_mul_of_mem_invariants P i
    (demazureOp_mem_invariants P i r) (halfCoroot P i ^ 2 * s)
  have h3 := demazureOp_mul_of_mem_invariants P i (halfCoroot_sq_mem_invariants P i) s
  conv_lhs =>
    rw [hr, add_mul, add_mul, map_add, mul_assoc, h1]
    rw [show (demazureOp P i).demazure r * halfCoroot P i * s * halfCoroot P i =
      (demazureOp P i).demazure r * (halfCoroot P i ^ 2 * s) by ring]
    rw [h2, sq, h3, ← sq]

/-- Frobenius right tensor functor `B ⊗_R B_i`, realized explicitly on `B × B` with grading
`B(1) × B(-1)` via the Frobenius basis `{1, Λ_i}` of `R` over `R^{s_i}`. -/
noncomputable def frobTensorRight (B : GradedRBimodule F N) (i : ι) : GradedRBimodule F N where
  carrier := B × B
  leftModule :=
    let _ := B.leftModule
    Prod.instModule
  rightModule :=
    { smul r x :=
        (B.rsmul x.1 ((demazureOp P i).demazure (r * halfCoroot P i)) +
            B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure r),
          B.rsmul x.1 ((demazureOp P i).demazure r) +
            B.rsmul x.2 ((demazureOp P i).demazure (r * halfCoroot P i)))
      one_smul x := Prod.ext
        (by change B.rsmul x.1 ((demazureOp P i).demazure (1 * halfCoroot P i)) +
                B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure 1) = x.1
            rw [one_mul, demazureOp_halfCoroot, demazureOp_one, mul_zero,
              B.rsmul_one, B.rsmul_zero, add_zero])
        (by change B.rsmul x.1 ((demazureOp P i).demazure 1) +
                B.rsmul x.2 ((demazureOp P i).demazure (1 * halfCoroot P i)) = x.2
            rw [one_mul, demazureOp_halfCoroot, demazureOp_one,
              B.rsmul_zero, B.rsmul_one, zero_add])
      mul_smul r s x := Prod.ext
        (by
          change B.rsmul x.1 ((demazureOp P i).demazure (r * s * halfCoroot P i)) +
              B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure (r * s)) =
            B.rsmul (B.rsmul x.1 ((demazureOp P i).demazure (s * halfCoroot P i)) +
                B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure s))
              ((demazureOp P i).demazure (r * halfCoroot P i)) +
              B.rsmul (B.rsmul x.1 ((demazureOp P i).demazure s) +
                B.rsmul x.2 ((demazureOp P i).demazure (s * halfCoroot P i)))
              (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)
          rw [demazureOp_mul_halfCoroot_decomp P i r s, demazureOp_mul_right_decomp P i r s,
            mul_add, B.rsmul_add, B.rsmul_add, B.add_rsmul, B.add_rsmul,
            ← B.rsmul_mul, ← B.rsmul_mul, ← B.rsmul_mul, ← B.rsmul_mul]
          rw [mul_comm ((demazureOp P i).demazure (s * halfCoroot P i))
              ((demazureOp P i).demazure (r * halfCoroot P i)),
            show (demazureOp P i).demazure s * (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) =
              (demazureOp P i).demazure r * (halfCoroot P i ^ 2 * (demazureOp P i).demazure s) by
              ring,
            show halfCoroot P i ^ 2 * (demazureOp P i).demazure s *
                (demazureOp P i).demazure (r * halfCoroot P i) =
              halfCoroot P i ^ 2 * ((demazureOp P i).demazure (r * halfCoroot P i) *
                (demazureOp P i).demazure s) by ring,
            show (demazureOp P i).demazure (s * halfCoroot P i) *
                (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) =
              halfCoroot P i ^ 2 * ((demazureOp P i).demazure r *
                (demazureOp P i).demazure (s * halfCoroot P i)) by ring]
          abel)
        (by
          change B.rsmul x.1 ((demazureOp P i).demazure (r * s)) +
              B.rsmul x.2 ((demazureOp P i).demazure (r * s * halfCoroot P i)) =
            B.rsmul (B.rsmul x.1 ((demazureOp P i).demazure (s * halfCoroot P i)) +
                B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure s))
              ((demazureOp P i).demazure r) +
              B.rsmul (B.rsmul x.1 ((demazureOp P i).demazure s) +
                B.rsmul x.2 ((demazureOp P i).demazure (s * halfCoroot P i)))
              ((demazureOp P i).demazure (r * halfCoroot P i))
          rw [demazureOp_mul_halfCoroot_decomp P i r s, demazureOp_mul_right_decomp P i r s,
            B.rsmul_add, B.rsmul_add, B.add_rsmul, B.add_rsmul,
            ← B.rsmul_mul, ← B.rsmul_mul, ← B.rsmul_mul, ← B.rsmul_mul]
          rw [mul_comm ((demazureOp P i).demazure (s * halfCoroot P i))
              ((demazureOp P i).demazure r),
            mul_comm ((demazureOp P i).demazure s) ((demazureOp P i).demazure (r * halfCoroot P i)),
            mul_comm ((demazureOp P i).demazure (s * halfCoroot P i))
              ((demazureOp P i).demazure (r * halfCoroot P i)),
            show halfCoroot P i ^ 2 * (demazureOp P i).demazure s * (demazureOp P i).demazure r =
              (demazureOp P i).demazure r * (halfCoroot P i ^ 2 * (demazureOp P i).demazure s) by
              ring]
          abel)
      smul_zero _ := Prod.ext
        (by change B.rsmul 0 _ + B.rsmul 0 _ = 0; simp [B.rsmul_zero_left])
        (by change B.rsmul 0 _ + B.rsmul 0 _ = 0; simp [B.rsmul_zero_left])
      smul_add _ x y := Prod.ext
        (by change B.rsmul (x.1 + y.1) _ + B.rsmul (x.2 + y.2) _ =
              (B.rsmul x.1 _ + B.rsmul x.2 _) + (B.rsmul y.1 _ + B.rsmul y.2 _)
            rw [B.rsmul_add, B.rsmul_add]; abel)
        (by change B.rsmul (x.1 + y.1) _ + B.rsmul (x.2 + y.2) _ =
              (B.rsmul x.1 _ + B.rsmul x.2 _) + (B.rsmul y.1 _ + B.rsmul y.2 _)
            rw [B.rsmul_add, B.rsmul_add]; abel)
      add_smul r s x := Prod.ext
        (by change B.rsmul x.1 ((demazureOp P i).demazure ((r + s) * halfCoroot P i)) +
                B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure (r + s)) =
              (B.rsmul x.1 ((demazureOp P i).demazure (r * halfCoroot P i)) +
                B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)) +
              (B.rsmul x.1 ((demazureOp P i).demazure (s * halfCoroot P i)) +
                B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure s))
            rw [add_mul, map_add, map_add, mul_add, B.add_rsmul, B.add_rsmul]; abel)
        (by change B.rsmul x.1 ((demazureOp P i).demazure (r + s)) +
                B.rsmul x.2 ((demazureOp P i).demazure ((r + s) * halfCoroot P i)) =
              (B.rsmul x.1 ((demazureOp P i).demazure r) +
                B.rsmul x.2 ((demazureOp P i).demazure (r * halfCoroot P i))) +
              (B.rsmul x.1 ((demazureOp P i).demazure s) +
                B.rsmul x.2 ((demazureOp P i).demazure (s * halfCoroot P i)))
            rw [add_mul, map_add, map_add, B.add_rsmul, B.add_rsmul]; abel)
      zero_smul x := Prod.ext
        (by change B.rsmul x.1 ((demazureOp P i).demazure (0 * halfCoroot P i)) +
                B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure 0) = 0
            rw [zero_mul, map_zero, mul_zero, B.rsmul_zero, B.rsmul_zero, add_zero])
        (by change B.rsmul x.1 ((demazureOp P i).demazure 0) +
                B.rsmul x.2 ((demazureOp P i).demazure (0 * halfCoroot P i)) = 0
            rw [zero_mul, map_zero, B.rsmul_zero, B.rsmul_zero, add_zero]) }
  lsmul_rsmul r _ x := Prod.ext
    (by change B.lsmul r (B.rsmul x.1 _ + B.rsmul x.2 _) =
          B.rsmul (B.lsmul r x.1) _ + B.rsmul (B.lsmul r x.2) _
        rw [B.lsmul_add, B.lsmul_rsmul_comm, B.lsmul_rsmul_comm])
    (by change B.lsmul r (B.rsmul x.1 _ + B.rsmul x.2 _) =
          B.rsmul (B.lsmul r x.1) _ + B.rsmul (B.lsmul r x.2) _
        rw [B.lsmul_add, B.lsmul_rsmul_comm, B.lsmul_rsmul_comm])
  lsmul_algebraMap c x := Prod.ext (B.lsmul_algebraMap c x.1) (B.lsmul_algebraMap c x.2)
  rsmul_algebraMap c x := by
    have h0 := demazureOp_algebraMap P i c
    have h1 : (demazureOp P i).demazure (algebraMap F (soergelRing F N) c * halfCoroot P i) =
        algebraMap F (soergelRing F N) c := by
      rw [← Algebra.smul_def, demazureOp_smul, demazureOp_halfCoroot, Algebra.smul_def, mul_one]
    refine Prod.ext ?_ ?_
    · change B.rsmul x.1 ((demazureOp P i).demazure (algebraMap F (soergelRing F N) c *
          halfCoroot P i)) + B.rsmul x.2 (halfCoroot P i ^ 2 *
          (demazureOp P i).demazure (algebraMap F (soergelRing F N) c)) = c • x.1
      rw [h0, h1, mul_zero, B.rsmul_zero, add_zero]; exact B.rsmul_algebraMap c x.1
    · change B.rsmul x.1 ((demazureOp P i).demazure (algebraMap F (soergelRing F N) c)) +
          B.rsmul x.2 ((demazureOp P i).demazure (algebraMap F (soergelRing F N) c *
            halfCoroot P i)) = c • x.2
      rw [h0, h1, B.rsmul_zero, zero_add]; exact B.rsmul_algebraMap c x.2
  grading := (B.grading.shift 1).prod (B.grading.shift (-1))
  lsmul_mem {p q _ _} hr hx := by
    rw [TauCeti.InternalGrading.prod_piece] at hx ⊢
    rcases hx with ⟨hx1, hx2⟩
    simp only [TauCeti.InternalGrading.shift_piece] at hx1 hx2 ⊢
    exact ⟨by have h := B.lsmul_mem hr hx1; rwa [show p + (q + 1) = p + q + 1 by omega] at h,
      by have h := B.lsmul_mem hr hx2; rwa [show p + (q + -1) = p + q + -1 by omega] at h⟩
  rsmul_mem {p q r _} hr hx := by
    rw [TauCeti.InternalGrading.prod_piece] at hx ⊢
    rcases hx with ⟨hx1, hx2⟩
    simp only [TauCeti.InternalGrading.shift_piece] at hx1 hx2 ⊢
    have hΛ := halfCoroot_mem_soergelGrading_two P i
    have hΛ2 : halfCoroot P i ^ 2 ∈ soergelGrading F N 4 := by
      rw [sq]; exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) hΛ hΛ
    have hdr := demazureOp_mem_soergelGrading P i hr
    have hdrΛ : (demazureOp P i).demazure (r * halfCoroot P i) ∈ soergelGrading F N p := by
      have h := demazureOp_mem_soergelGrading P i
        (SetLike.GradedMul.mul_mem (A := soergelGrading F N) hr hΛ)
      rwa [add_sub_cancel_right] at h
    have hΛ2dr : halfCoroot P i ^ 2 * (demazureOp P i).demazure r ∈ soergelGrading F N (p + 2) := by
      have h := SetLike.GradedMul.mul_mem (A := soergelGrading F N) hΛ2 hdr
      rwa [show 4 + (p - 2) = p + 2 by omega] at h
    refine ⟨Submodule.add_mem _ ?_ ?_, Submodule.add_mem _ ?_ ?_⟩
    · have h := B.rsmul_mem hdrΛ hx1; rwa [show q + 1 + p = q + p + 1 by omega] at h
    · have h := B.rsmul_mem hΛ2dr hx2; rwa [show q + -1 + (p + 2) = q + p + 1 by omega] at h
    · have h := B.rsmul_mem hdr hx1; rwa [show q + 1 + (p - 2) = q + p + -1 by omega] at h
    · have h := B.rsmul_mem hdrΛ hx2; rwa [show q + -1 + p = q + p + -1 by omega] at h

/-- The elementary wall-crossing Soergel bimodule `B_i = R ⊗_{R^{s_i}} R(1)`. -/
noncomputable def wallBimodule (i : ι) : GradedRBimodule F N :=
  frobTensorRight P (regularBimodule F N) i

/-- Membership characterization for homogeneous pieces of `frobTensorRight P B i`. -/
theorem frob_piece_iff (B : GradedRBimodule F N) (i : ι) (k : ℤ)
    (x : frobTensorRight P B i) :
    x ∈ (frobTensorRight P B i).piece k ↔ x.1 ∈ B.piece (k + 1) ∧ x.2 ∈ B.piece (k + -1) := by
  change x ∈ ((B.grading.shift 1).prod (B.grading.shift (-1))).piece k ↔ _
  rw [TauCeti.InternalGrading.prod_piece]
  simp only [TauCeti.InternalGrading.shift_piece]
  exact Iff.rfl

/-- Right multiplication by an `s_i`-invariant element acts diagonally on
`frobTensorRight P B i`. -/
theorem frob_rsmul_inv (B : GradedRBimodule F N) (i : ι) (x : frobTensorRight P B i)
    {z : soergelRing F N} (hz : z ∈ invariantsSubalgebra P i) :
    (frobTensorRight P B i).rsmul x z = (B.rsmul x.1 z, B.rsmul x.2 z) := by
  have h0 : (demazureOp P i).demazure z = 0 := demazureOp_eq_zero_of_mem_invariants P i hz
  have h1 : (demazureOp P i).demazure (z * halfCoroot P i) = z := by
    rw [demazureOp_mul_of_mem_invariants P i hz, demazureOp_halfCoroot, mul_one]
  exact Prod.ext
    (by change B.rsmul x.1 ((demazureOp P i).demazure (z * halfCoroot P i)) +
            B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure z) = B.rsmul x.1 z
        rw [h0, h1, mul_zero, B.rsmul_zero, add_zero])
    (by change B.rsmul x.1 ((demazureOp P i).demazure z) +
            B.rsmul x.2 ((demazureOp P i).demazure (z * halfCoroot P i)) = B.rsmul x.2 z
        rw [h0, h1, B.rsmul_zero, zero_add])

/-- Canonical isomorphism `B ⊗_R B_i ≅ frobTensorRight P B i`. -/
noncomputable def tensorWallRightIso (B : GradedRBimodule F N) (i : ι) :
    tensorBimodule B (wallBimodule P i) ≅ frobTensorRight P B i := by
  let e10 : wallBimodule P i := ((1 : soergelRing F N), (0 : soergelRing F N))
  let e01 : wallBimodule P i := ((0 : soergelRing F N), (1 : soergelRing F N))
  let fwd : tensorBimodule B (wallBimodule P i) ⟶ frobTensorRight P B i :=
    tensorLift
      { toFun b :=
          { toFun p :=
              let p1 : soergelRing F N := p.1; let p2 : soergelRing F N := p.2
              (B.rsmul b p1, B.rsmul b p2)
            map_add' p₁ p₂ := Prod.ext (B.add_rsmul b p₁.1 p₂.1) (B.add_rsmul b p₁.2 p₂.2)
            map_smul' c p := Prod.ext (B.rsmul_smul b c p.1) (B.rsmul_smul b c p.2) }
        map_add' b₁ b₂ := LinearMap.ext fun p ↦
          Prod.ext (B.rsmul_add b₁ b₂ p.1) (B.rsmul_add b₁ b₂ p.2)
        map_smul' c b := LinearMap.ext fun p ↦
          Prod.ext (B.rsmul_smul_left c b p.1) (B.rsmul_smul_left c b p.2) }
      (fun b r p ↦ Prod.ext (B.rsmul_mul b r p.1).symm (B.rsmul_mul b r p.2).symm)
      (fun r b p ↦ Prod.ext (B.lsmul_rsmul_comm r p.1 b).symm (B.lsmul_rsmul_comm r p.2 b).symm)
      (fun b p r ↦ Prod.ext
        (by let p1 : soergelRing F N := p.1; let p2 : soergelRing F N := p.2
            have ha : B.rsmul b ((demazureOp P i).demazure (r * halfCoroot P i) * p1 +
                (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) * p2) =
              B.rsmul (B.rsmul b p1) ((demazureOp P i).demazure (r * halfCoroot P i)) +
                B.rsmul (B.rsmul b p2) (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) := by
              rw [B.add_rsmul, ← B.rsmul_mul, ← B.rsmul_mul, mul_comm p1, mul_comm p2]
            exact ha)
        (by let p1 : soergelRing F N := p.1; let p2 : soergelRing F N := p.2
            have ha : B.rsmul b ((demazureOp P i).demazure r * p1 +
                (demazureOp P i).demazure (r * halfCoroot P i) * p2) =
              B.rsmul (B.rsmul b p1) ((demazureOp P i).demazure r) +
                B.rsmul (B.rsmul b p2) ((demazureOp P i).demazure (r * halfCoroot P i)) := by
              rw [B.add_rsmul, ← B.rsmul_mul, ← B.rsmul_mul, mul_comm p1, mul_comm p2]
            exact ha))
      (fun {k l b p} hb hp ↦ by
        have ⟨hp1, hp2⟩ := (frob_piece_iff P (regularBimodule F N) i l p).mp hp
        change (p.1 : soergelRing F N) ∈ (soergelInternalGrading F N).piece (l + 1) at hp1
        change (p.2 : soergelRing F N) ∈ (soergelInternalGrading F N).piece (l + -1) at hp2
        rw [soergelInternalGrading_piece] at hp1 hp2
        exact (frob_piece_iff P B i (k + l) _).mpr
          ⟨by have h := B.rsmul_mem hp1 hb; rwa [show k + (l + 1) = k + l + 1 by omega] at h,
           by have h := B.rsmul_mem hp2 hb; rwa [show k + (l + -1) = k + l + -1 by omega] at h⟩)
  let bwd : frobTensorRight P B i ⟶ tensorBimodule B (wallBimodule P i) :=
    { toLinearMap :=
        { toFun x := tmul B (wallBimodule P i) x.1 e10 + tmul B (wallBimodule P i) x.2 e01
          map_add' x y := by
            change tmul B (wallBimodule P i) (x.1 + y.1) e10 +
                tmul B (wallBimodule P i) (x.2 + y.2) e01 =
              (tmul B (wallBimodule P i) x.1 e10 + tmul B (wallBimodule P i) x.2 e01) +
              (tmul B (wallBimodule P i) y.1 e10 + tmul B (wallBimodule P i) y.2 e01)
            rw [tmul_add_left, tmul_add_left]; abel
          map_smul' c x := by
            change tmul B (wallBimodule P i) (c • x.1) e10 +
                tmul B (wallBimodule P i) (c • x.2) e01 =
              c • (tmul B (wallBimodule P i) x.1 e10 + tmul B (wallBimodule P i) x.2 e01)
            rw [tmul_smul_left, tmul_smul_left, smul_add] }
      map_lsmul' r x := by
        change tmul B (wallBimodule P i) (B.lsmul r x.1) e10 +
            tmul B (wallBimodule P i) (B.lsmul r x.2) e01 =
          (tensorBimodule B (wallBimodule P i)).lsmul r
            (tmul B (wallBimodule P i) x.1 e10 + tmul B (wallBimodule P i) x.2 e01)
        rw [(tensorBimodule B _).lsmul_add]; rfl
      map_rsmul' x r := by
        have h1 : (wallBimodule P i).rsmul e10 r =
            (wallBimodule P i).lsmul ((demazureOp P i).demazure (r * halfCoroot P i)) e10 +
              (wallBimodule P i).lsmul ((demazureOp P i).demazure r) e01 :=
          Prod.ext
            (by have ha : (demazureOp P i).demazure (r * halfCoroot P i) * (1 : soergelRing F N) +
                    (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) * (0 : soergelRing F N) =
                  (demazureOp P i).demazure (r * halfCoroot P i) * (1 : soergelRing F N) +
                    (demazureOp P i).demazure r * (0 : soergelRing F N) := by ring
                exact ha)
            (by have ha : (demazureOp P i).demazure r * (1 : soergelRing F N) +
                    (demazureOp P i).demazure (r * halfCoroot P i) * (0 : soergelRing F N) =
                  (demazureOp P i).demazure (r * halfCoroot P i) * (0 : soergelRing F N) +
                    (demazureOp P i).demazure r * (1 : soergelRing F N) := by ring
                exact ha)
        have h2 : (wallBimodule P i).rsmul e01 r =
            (wallBimodule P i).lsmul (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) e10 +
              (wallBimodule P i).lsmul ((demazureOp P i).demazure (r * halfCoroot P i)) e01 :=
          Prod.ext
            (by have ha : (demazureOp P i).demazure (r * halfCoroot P i) * (0 : soergelRing F N) +
                    (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) * (1 : soergelRing F N) =
                  (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) * (1 : soergelRing F N) +
                    (demazureOp P i).demazure (r * halfCoroot P i) * (0 : soergelRing F N) := by
                  ring
                exact ha)
            (by have ha : (demazureOp P i).demazure r * (0 : soergelRing F N) +
                    (demazureOp P i).demazure (r * halfCoroot P i) * (1 : soergelRing F N) =
                  (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) * (0 : soergelRing F N) +
                    (demazureOp P i).demazure (r * halfCoroot P i) * (1 : soergelRing F N) := by
                  ring
                exact ha)
        change tmul B (wallBimodule P i)
              (B.rsmul x.1 ((demazureOp P i).demazure (r * halfCoroot P i)) +
                B.rsmul x.2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)) e10 +
            tmul B (wallBimodule P i)
              (B.rsmul x.1 ((demazureOp P i).demazure r) +
                B.rsmul x.2 ((demazureOp P i).demazure (r * halfCoroot P i))) e01 =
          (tensorBimodule B (wallBimodule P i)).rsmul
            (tmul B (wallBimodule P i) x.1 e10 + tmul B (wallBimodule P i) x.2 e01) r
        rw [(tensorBimodule B _).rsmul_add, rsmul_tmul, rsmul_tmul, h1, h2,
          tmul_add_right, tmul_add_right, tmul_add_left, tmul_add_left,
          ← tmul_rsmul, ← tmul_rsmul, ← tmul_rsmul, ← tmul_rsmul]
        abel
      map_piece' {k x} hx := by
        rw [frob_piece_iff] at hx
        have h1 : (1 : soergelRing F N) ∈ (regularBimodule F N).piece 0 := by
          change (1 : soergelRing F N) ∈ (soergelInternalGrading F N).piece 0
          rw [soergelInternalGrading_piece]; simpa using algebraMap_mem_soergelGrading_zero F N 1
        have h10 : e10 ∈ (wallBimodule P i).piece (-1) :=
          (frob_piece_iff P (regularBimodule F N) i (-1) e10).mpr
            ⟨by rwa [neg_add_cancel], Submodule.zero_mem _⟩
        have h01 : e01 ∈ (wallBimodule P i).piece 1 :=
          (frob_piece_iff P (regularBimodule F N) i 1 e01).mpr
            ⟨Submodule.zero_mem _, by rwa [add_neg_cancel]⟩
        refine Submodule.add_mem _ ?_ ?_
        · have h := tmul_mem_piece B (wallBimodule P i) hx.1 h10
          rwa [show k + 1 + -1 = k by omega] at h
        · have h := tmul_mem_piece B (wallBimodule P i) hx.2 h01
          rwa [show k + -1 + 1 = k by omega] at h }
  refine
    { hom := fwd, inv := bwd
      hom_inv_id := tensorBimodule_hom_ext fun b p ↦ by
        let p1 : soergelRing F N := p.1; let p2 : soergelRing F N := p.2
        change tmul B (wallBimodule P i) (B.rsmul b p1) e10 +
            tmul B (wallBimodule P i) (B.rsmul b p2) e01 = tmul B (wallBimodule P i) b p
        rw [tmul_rsmul, tmul_rsmul, ← tmul_add_right]
        congr 1
        exact Prod.ext (by change p1 * 1 + p2 * 0 = p1; ring)
          (by change p1 * 0 + p2 * 1 = p2; ring)
      inv_hom_id := GradedRBimoduleHom.hom_ext fun x ↦ by
        change fwd (tmul B (wallBimodule P i) x.1 e10 + tmul B (wallBimodule P i) x.2 e01) = x
        rw [fwd.map_add]
        exact Prod.ext
          (by change B.rsmul x.1 1 + B.rsmul x.2 0 = x.1
              rw [B.rsmul_one, B.rsmul_zero, add_zero])
          (by change B.rsmul x.1 0 + B.rsmul x.2 1 = x.2
              rw [B.rsmul_zero, B.rsmul_one, zero_add]) }

/-- **Quadratic wall-crossing isomorphism**: `B_i ⊗_R B_i ≅ B_i(1) ⊕ B_i(-1)`. -/
noncomputable def wallBimoduleTensorSelfIso (i : ι) :
    tensorBimodule (wallBimodule P i) (wallBimodule P i) ≅
      prodBimodule ((wallBimodule P i).shift 1) ((wallBimodule P i).shift (-1)) := by
  refine (tensorWallRightIso P (wallBimodule P i) i).trans ?_
  have hr_inv : ∀ (z : soergelRing F N), z ∈ invariantsSubalgebra P i →
      ∀ (p : wallBimodule P i), (wallBimodule P i).rsmul p z = (wallBimodule P i).lsmul z p :=
    fun _ hz p ↦ frob_rsmul_inv P (regularBimodule F N) i p hz
  have hswap : ∀ {k : ℤ} {x : frobTensorRight P (wallBimodule P i) i},
      x ∈ (frobTensorRight P (wallBimodule P i) i).piece k →
      (((x.1.1, x.2.1), (x.1.2, x.2.2)) : frobTensorRight P (wallBimodule P i) i) ∈
        (frobTensorRight P (wallBimodule P i) i).piece k := by
    intro k x hx
    have ⟨hx1, hx2⟩ := (frob_piece_iff P (wallBimodule P i) i k x).mp hx
    have ⟨hx11, hx12⟩ := (frob_piece_iff P (regularBimodule F N) i (k + 1) x.1).mp hx1
    have ⟨hx21, hx22⟩ := (frob_piece_iff P (regularBimodule F N) i (k + -1) x.2).mp hx2
    exact (frob_piece_iff P (wallBimodule P i) i k _).mpr
      ⟨(frob_piece_iff P (regularBimodule F N) i (k + 1) _).mpr
        ⟨hx11, by rwa [show k + 1 + -1 = k + -1 + 1 by omega]⟩,
       (frob_piece_iff P (regularBimodule F N) i (k + -1) _).mpr
        ⟨by rwa [show k + -1 + 1 = k + 1 + -1 by omega], hx22⟩⟩
  have hpair : ∀ (u v : wallBimodule P i) (r : soergelRing F N),
      ((wallBimodule P i).rsmul u ((demazureOp P i).demazure (r * halfCoroot P i)) +
          (wallBimodule P i).rsmul v (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) =
        (wallBimodule P i).lsmul ((demazureOp P i).demazure (r * halfCoroot P i)) u +
          (wallBimodule P i).lsmul (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) v) ∧
      ((wallBimodule P i).rsmul u ((demazureOp P i).demazure r) +
          (wallBimodule P i).rsmul v ((demazureOp P i).demazure (r * halfCoroot P i)) =
        (wallBimodule P i).lsmul ((demazureOp P i).demazure r) u +
          (wallBimodule P i).lsmul ((demazureOp P i).demazure (r * halfCoroot P i)) v) := by
    intro u v r
    have hsq : halfCoroot P i ^ 2 ∈ invariantsSubalgebra P i := by
      rw [sq]; exact halfCoroot_sq_mem_invariants P i
    have h1 := hr_inv _ (demazureOp_mem_invariants P i (r * halfCoroot P i))
    have h2 := hr_inv _ (demazureOp_mem_invariants P i r)
    have h3 := hr_inv _ ((invariantsSubalgebra P i).mul_mem hsq (demazureOp_mem_invariants P i r))
    exact ⟨by rw [h1 u, h3 v], by rw [h2 u, h1 v]⟩
  refine
    { hom :=
        { toLinearMap := { toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
                           map_add' _ _ := rfl, map_smul' _ _ := rfl }
          map_lsmul' _ _ := rfl
          map_rsmul' x r := by
            obtain ⟨ha, hb⟩ := hpair x.1 x.2 r
            have hsw : ∀ (u₁ u₂ v₁ v₂ : (wallBimodule P i).carrier),
                u₁ = u₂ → v₁ = v₂ →
                (((u₁.1, v₁.1), (u₁.2, v₁.2)) :
                  (prodBimodule ((wallBimodule P i).shift 1)
                    ((wallBimodule P i).shift (-1))).carrier) =
                ((u₂.1, v₂.1), (u₂.2, v₂.2)) := by
              rintro _ _ _ _ rfl rfl; rfl
            exact hsw _ _ _ _ ha hb
          map_piece' hx := hswap hx }
      inv :=
        { toLinearMap := { toFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
                           map_add' _ _ := rfl, map_smul' _ _ := rfl }
          map_lsmul' _ _ := rfl
          map_rsmul' y r := by
            obtain ⟨ha, hb⟩ := hpair (y.1.1, y.2.1) (y.1.2, y.2.2) r
            exact Prod.ext ha.symm hb.symm
          map_piece' hy := hswap hy }
      hom_inv_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl
      inv_hom_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl }

/-- **Frobenius biadjunction** for right wall-crossing:
`(frobTensorRight P B i ⟶ C) ≃ₗ[F] (B ⟶ frobTensorRight P C i)`. -/
noncomputable def frobAdjRightEquiv (B C : GradedRBimodule F N) (i : ι) :
    (frobTensorRight P B i ⟶ C) ≃ₗ[F] (B ⟶ frobTensorRight P C i) where
  toFun f :=
    { toLinearMap :=
        { toFun b := (f (B.rsmul b (halfCoroot P i), (0 : B)), f (b, (0 : B)))
          map_add' b₁ b₂ := Prod.ext
            (by have h := f.toLinearMap.map_add (B.rsmul b₁ (halfCoroot P i), (0 : B))
                  (B.rsmul b₂ (halfCoroot P i), (0 : B))
                change f (B.rsmul b₁ (halfCoroot P i) + B.rsmul b₂ (halfCoroot P i), (0 : B) + 0)
                  = _ at h
                rw [add_zero, ← B.rsmul_add] at h; exact h)
            (by have h := f.toLinearMap.map_add (b₁, (0 : B)) (b₂, (0 : B))
                change f (b₁ + b₂, (0 : B) + 0) = _ at h; rwa [add_zero] at h)
          map_smul' c b := Prod.ext
            (by have h := f.toLinearMap.map_smul c (B.rsmul b (halfCoroot P i), (0 : B))
                change f (c • B.rsmul b (halfCoroot P i), c • (0 : B)) = _ at h
                rw [smul_zero, ← B.rsmul_smul_left] at h; exact h)
            (by have h := f.toLinearMap.map_smul c (b, (0 : B))
                change f (c • b, c • (0 : B)) = _ at h; rwa [smul_zero] at h) }
      map_lsmul' r b := Prod.ext
        (by have h := f.map_lsmul' r (B.rsmul b (halfCoroot P i), (0 : B))
            change f (B.lsmul r (B.rsmul b (halfCoroot P i)), B.lsmul r (0 : B)) =
              C.lsmul r (f (B.rsmul b (halfCoroot P i), (0 : B))) at h
            rw [B.lsmul_zero_right, B.lsmul_rsmul_comm] at h; exact h)
        (by have h := f.map_lsmul' r (b, (0 : B))
            change f (B.lsmul r b, B.lsmul r (0 : B)) = C.lsmul r (f (b, (0 : B))) at h
            rwa [B.lsmul_zero_right] at h)
      map_rsmul' b r := by
        have hr := frobenius_decomp P i r
        have hinv : ∀ (x : B) (z : soergelRing F N), z ∈ invariantsSubalgebra P i →
            (frobTensorRight P B i).rsmul (x, (0 : B)) z = (B.rsmul x z, (0 : B)) := fun x z hz ↦ by
          rw [frob_rsmul_inv P B i (x, (0 : B)) hz, B.rsmul_zero_left]
        have h1 : (B.rsmul (B.rsmul b r) (halfCoroot P i), (0 : B)) =
            (frobTensorRight P B i).rsmul (B.rsmul b (halfCoroot P i), (0 : B))
              ((demazureOp P i).demazure (r * halfCoroot P i)) +
            (frobTensorRight P B i).rsmul (b, (0 : B))
              (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) := by
          rw [hinv _ _ (demazureOp_mem_invariants P i (r * halfCoroot P i)),
            hinv _ _ ((invariantsSubalgebra P i).mul_mem (halfCoroot_pow_two_mem_invariants P i)
              (demazureOp_mem_invariants P i r))]
          refine Prod.ext ?_ (by change (0 : B) = (0 : B) + 0; rw [add_zero])
          change B.rsmul (B.rsmul b r) (halfCoroot P i) =
            B.rsmul (B.rsmul b (halfCoroot P i)) ((demazureOp P i).demazure (r * halfCoroot P i)) +
              B.rsmul b (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)
          rw [← B.rsmul_mul, ← B.rsmul_mul, ← B.add_rsmul]
          congr 1; conv_lhs => rw [hr]
          ring
        have h2 : (B.rsmul b r, (0 : B)) =
            (frobTensorRight P B i).rsmul (b, (0 : B))
              ((demazureOp P i).demazure (r * halfCoroot P i)) +
            (frobTensorRight P B i).rsmul (B.rsmul b (halfCoroot P i), (0 : B))
              ((demazureOp P i).demazure r) := by
          rw [hinv _ _ (demazureOp_mem_invariants P i (r * halfCoroot P i)),
            hinv _ _ (demazureOp_mem_invariants P i r)]
          refine Prod.ext ?_ (by change (0 : B) = (0 : B) + 0; rw [add_zero])
          change B.rsmul b r =
            B.rsmul b ((demazureOp P i).demazure (r * halfCoroot P i)) +
              B.rsmul (B.rsmul b (halfCoroot P i)) ((demazureOp P i).demazure r)
          rw [← B.rsmul_mul, ← B.add_rsmul]
          congr 1; conv_lhs => rw [hr]
          ring
        have hmap : ∀ (u : B × B) (s : soergelRing F N),
            f.toLinearMap ((frobTensorRight P B i).rsmul u s) = C.rsmul (f u) s :=
          fun u s ↦ f.map_rsmul' u s
        exact Prod.ext
          (by have hf := congrArg f.toLinearMap h1
              rw [f.toLinearMap.map_add, hmap, hmap] at hf; exact hf)
          (by have hf := congrArg f.toLinearMap h2
              rw [f.toLinearMap.map_add, hmap, hmap, add_comm] at hf; exact hf)
      map_piece' {k b} hb := by
        rw [frob_piece_iff]
        refine ⟨f.map_piece ((frob_piece_iff P B i (k + 1) _).mpr ⟨?_, Submodule.zero_mem _⟩),
          f.map_piece ((frob_piece_iff P B i (k + -1) _).mpr
            ⟨by rwa [show k + -1 + 1 = k by omega], Submodule.zero_mem _⟩)⟩
        have h := B.rsmul_mem (halfCoroot_mem_soergelGrading_two P i) hb
        rwa [show k + 2 = k + 1 + 1 by omega] at h }
  invFun g :=
    { toLinearMap :=
        { toFun x := (g x.1).2 + C.rsmul (g x.2).2 (halfCoroot P i)
          map_add' x y := by
            change (g (x.1 + y.1)).2 + C.rsmul (g (x.2 + y.2)).2 (halfCoroot P i) = _
            rw [g.map_add, g.map_add]
            change ((g x.1).2 + (g y.1).2) +
              C.rsmul ((g x.2).2 + (g y.2).2) (halfCoroot P i) = _
            rw [C.rsmul_add]; abel
          map_smul' c x := by
            change (g (c • x.1)).2 + C.rsmul (g (c • x.2)).2 (halfCoroot P i) = _
            rw [g.map_smul, g.map_smul]
            change c • (g x.1).2 + C.rsmul (c • (g x.2).2) (halfCoroot P i) = _
            rw [C.rsmul_smul_left, smul_add]; rfl }
      map_lsmul' r x := by
        change (g (B.lsmul r x.1)).2 + C.rsmul (g (B.lsmul r x.2)).2 (halfCoroot P i) =
          C.lsmul r ((g x.1).2 + C.rsmul (g x.2).2 (halfCoroot P i))
        rw [g.map_lsmul, g.map_lsmul, C.lsmul_add, C.lsmul_rsmul_comm]; rfl
      map_rsmul' x r := by
        have hinv : ∀ (b : B) (z : soergelRing F N), z ∈ invariantsSubalgebra P i →
            (g (B.rsmul b z)).2 = C.rsmul (g b).2 z := fun b z hz ↦ by
          have hg := congrArg Prod.snd (g.map_rsmul b z)
          rwa [frob_rsmul_inv P C i (g b) hz] at hg
        let x1 : B := x.1; let x2 : B := x.2
        change (g (B.rsmul x1 ((demazureOp P i).demazure (r * halfCoroot P i)) +
              B.rsmul x2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure r))).2 +
            C.rsmul (g (B.rsmul x1 ((demazureOp P i).demazure r) +
              B.rsmul x2 ((demazureOp P i).demazure (r * halfCoroot P i)))).2 (halfCoroot P i) =
          C.rsmul ((g x1).2 + C.rsmul (g x2).2 (halfCoroot P i)) r
        rw [g.map_add, g.map_add]
        change ((g (B.rsmul x1 ((demazureOp P i).demazure (r * halfCoroot P i)))).2 +
            (g (B.rsmul x2 (halfCoroot P i ^ 2 * (demazureOp P i).demazure r))).2) +
          C.rsmul ((g (B.rsmul x1 ((demazureOp P i).demazure r))).2 +
            (g (B.rsmul x2 ((demazureOp P i).demazure (r * halfCoroot P i)))).2)
            (halfCoroot P i) = _
        rw [C.rsmul_add, C.rsmul_add,
          hinv x1 _ (demazureOp_mem_invariants P i (r * halfCoroot P i)),
          hinv x2 _ ((invariantsSubalgebra P i).mul_mem (halfCoroot_pow_two_mem_invariants P i)
            (demazureOp_mem_invariants P i r)),
          hinv x1 _ (demazureOp_mem_invariants P i r),
          hinv x2 _ (demazureOp_mem_invariants P i (r * halfCoroot P i))]
        simp only [← C.rsmul_mul]
        have hr := frobenius_decomp P i r
        conv_rhs => rw [hr, C.add_rsmul, mul_add, C.add_rsmul]
        rw [show halfCoroot P i ^ 2 * (demazureOp P i).demazure r =
              halfCoroot P i * ((demazureOp P i).demazure r * halfCoroot P i) by ring,
            show (demazureOp P i).demazure (r * halfCoroot P i) * halfCoroot P i =
              halfCoroot P i * (demazureOp P i).demazure (r * halfCoroot P i) by ring]
        abel
      map_piece' {k x} hx := by
        rw [frob_piece_iff] at hx
        have hg1 := (frob_piece_iff P C i (k + 1) (g x.1)).mp (g.map_piece hx.1)
        have hg2 := (frob_piece_iff P C i (k + -1) (g x.2)).mp (g.map_piece hx.2)
        refine Submodule.add_mem _ ?_ ?_
        · have h := hg1.2; rwa [show k + 1 + -1 = k by omega] at h
        · have h := C.rsmul_mem (halfCoroot_mem_soergelGrading_two P i) hg2.2
          rwa [show k + -1 + -1 + 2 = k by omega] at h }
  map_add' _ _ := GradedRBimoduleHom.hom_ext fun _ ↦ rfl
  map_smul' _ _ := GradedRBimoduleHom.hom_ext fun _ ↦ rfl
  left_inv f := GradedRBimoduleHom.hom_ext fun x ↦ by
    let x1 : B := x.1; let x2 : B := x.2
    let u : frobTensorRight P B i := (x1, (0 : B))
    let v : frobTensorRight P B i := ((0 : B), x2)
    have hΛ : (frobTensorRight P B i).rsmul (x2, (0 : B)) (halfCoroot P i) = v := by
      have h0 : (demazureOp P i).demazure (halfCoroot P i * halfCoroot P i) = 0 := by
        rw [← sq]
        exact demazureOp_eq_zero_of_mem_invariants P i (halfCoroot_pow_two_mem_invariants P i)
      exact Prod.ext
        (by change B.rsmul x2 ((demazureOp P i).demazure (halfCoroot P i * halfCoroot P i)) +
                B.rsmul 0 (halfCoroot P i ^ 2 * (demazureOp P i).demazure (halfCoroot P i)) = 0
            rw [h0, B.rsmul_zero, B.rsmul_zero_left, add_zero])
        (by change B.rsmul x2 ((demazureOp P i).demazure (halfCoroot P i)) +
                B.rsmul 0 ((demazureOp P i).demazure (halfCoroot P i * halfCoroot P i)) = x2
            rw [demazureOp_halfCoroot, B.rsmul_one, B.rsmul_zero_left, add_zero])
    have hrsmul : f.toLinearMap ((frobTensorRight P B i).rsmul (x2, (0 : B)) (halfCoroot P i)) =
        C.rsmul (f.toLinearMap (x2, (0 : B))) (halfCoroot P i) :=
      f.map_rsmul' (x2, (0 : B)) (halfCoroot P i)
    have hsum : u + v = x := Prod.ext (add_zero x1) (zero_add x2)
    change f.toLinearMap u + C.rsmul (f.toLinearMap (x2, (0 : B))) (halfCoroot P i) =
      f.toLinearMap x
    rw [← hrsmul, hΛ]
    exact (f.toLinearMap.map_add u v).symm.trans (congrArg f.toLinearMap hsum)
  right_inv g := GradedRBimoduleHom.hom_ext fun b ↦ by
    have h0 : (demazureOp P i).demazure (halfCoroot P i * halfCoroot P i) = 0 := by
      rw [← sq]
      exact demazureOp_eq_zero_of_mem_invariants P i (halfCoroot_pow_two_mem_invariants P i)
    have hgΛ := congrArg Prod.snd (g.map_rsmul' b (halfCoroot P i))
    have hgΛ' : (g (B.rsmul b (halfCoroot P i))).2 = (g b).1 := by
      change (g (B.rsmul b (halfCoroot P i))).2 =
        C.rsmul (g b).1 ((demazureOp P i).demazure (halfCoroot P i)) +
          C.rsmul (g b).2 ((demazureOp P i).demazure (halfCoroot P i * halfCoroot P i)) at hgΛ
      rwa [demazureOp_halfCoroot, h0, C.rsmul_one, C.rsmul_zero, add_zero] at hgΛ
    have hg0 : (g 0).2 = (0 : C) := congrArg Prod.snd g.toLinearMap.map_zero
    change (((g (B.rsmul b (halfCoroot P i))).2 + C.rsmul (g 0).2 (halfCoroot P i),
      (g b).2 + C.rsmul (g 0).2 (halfCoroot P i)) : C × C) = ((g b).1, (g b).2)
    exact Prod.ext
      (by dsimp only; rw [hg0, C.rsmul_zero_left, add_zero, hgΛ'])
      (by dsimp only; rw [hg0, C.rsmul_zero_left, add_zero])

/-- Degree-0 Frobenius biadjunction via `tensorBimodule`:
`(tensorBimodule B (wallBimodule P i) ⟶ C) ≃ₗ[F] (B ⟶ tensorBimodule C (wallBimodule P i))`. -/
noncomputable def tensorWallRightAdjEquiv (B C : GradedRBimodule F N) (i : ι) :
    (tensorBimodule B (wallBimodule P i) ⟶ C) ≃ₗ[F]
      (B ⟶ tensorBimodule C (wallBimodule P i)) :=
  let eB := tensorWallRightIso P B i
  let eC := tensorWallRightIso P C i
  { toFun f := frobAdjRightEquiv P B C i (eB.inv ≫ f) ≫ eC.inv
    invFun g := eB.hom ≫ (frobAdjRightEquiv P B C i).symm (g ≫ eC.hom)
    map_add' _ _ := by simp [Preadditive.comp_add, Preadditive.add_comp]
    map_smul' _ _ := by simp [Linear.comp_smul, Linear.smul_comp]
    left_inv f := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, LinearEquiv.symm_apply_apply,
        Iso.hom_inv_id_assoc]
    right_inv g := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, LinearEquiv.apply_symm_apply,
        Iso.hom_inv_id, Category.comp_id] }

/-! ### Standard and Costandard Exact Sequences for `R_w ⊗_R B_i` -/

/-- Standard bimodule `R_w` is `soergelRing F N` with regular left action and `w`-twisted right
action. -/
private theorem weyl_decomp (w : P.weylGroup) (i : ι) (r : soergelRing F N) :
    weylAlgEquiv P w r = weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i)) +
      weylAlgEquiv P w ((demazureOp P i).demazure r) * weylAlgEquiv P w (halfCoroot P i) := by
  conv_lhs => rw [frobenius_decomp P i r]
  rw [map_add (weylAlgEquiv P w), map_mul (weylAlgEquiv P w)]

private theorem weyl_refl_decomp (w : P.weylGroup) (i : ι) (r : soergelRing F N) :
    weylAlgEquiv P (w * RootPairing.weylGroup.ofIdx P i) r =
      weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i)) -
        weylAlgEquiv P w ((demazureOp P i).demazure r) * weylAlgEquiv P w (halfCoroot P i) := by
  have hsr : weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) r =
      (demazureOp P i).demazure (r * halfCoroot P i) -
        (demazureOp P i).demazure r * halfCoroot P i := by
    have h1 :=
      (mem_invariantsSubalgebra P i _).mp (demazureOp_mem_invariants P i (r * halfCoroot P i))
    have h2 := (mem_invariantsSubalgebra P i _).mp (demazureOp_mem_invariants P i r)
    conv_lhs => rw [frobenius_decomp P i r]
    rw [map_add (weylAlgEquiv P _), map_mul (weylAlgEquiv P _), h1, h2,
      weylAlgEquiv_ofIdx_halfCoroot]; ring
  rw [weylAlgEquiv_mul, hsr, map_sub (weylAlgEquiv P w), map_mul (weylAlgEquiv P w)]

omit [CharZero F] in
private theorem mul_weyl_halfCoroot_mem (w : P.weylGroup) (i : ι) {k : ℤ} {x : soergelRing F N}
    (hx : x ∈ soergelGrading F N (k + -1)) :
    x * weylAlgEquiv P w (halfCoroot P i) ∈ soergelGrading F N (k + 1) := by
  have h := SetLike.GradedMul.mul_mem (A := soergelGrading F N) hx
    (weylAlgEquiv_mem_soergelGrading P w (halfCoroot_mem_soergelGrading_two P i))
  rwa [show k + -1 + 2 = k + 1 by omega] at h

/-- Surjection `R_w ⊗_R B_i ⟶ R_w(1)` sending `(a, b) ↦ a + b * w(Λ_i)` (with kernel
`R_{w s_i}(-1)`). -/
noncomputable def standardWallProjId (w : P.weylGroup) (i : ι) :
    frobTensorRight P (standardBimodule P w) i ⟶ (standardBimodule P w).shift 1 where
  toLinearMap :=
    { toFun x :=
        let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
        x1 + x2 * weylAlgEquiv P w (halfCoroot P i)
      map_add' x y := by
        let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
        let y1 : soergelRing F N := y.1; let y2 : soergelRing F N := y.2
        change (x1 + y1) + (x2 + y2) * _ = (x1 + x2 * _) + (y1 + y2 * _); ring
      map_smul' c x := by
        let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
        change (c • x1) + (c • x2) * _ = c • (x1 + x2 * _); rw [smul_add, smul_mul_assoc] }
  map_lsmul' r x := by
    let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
    change r * x1 + r * x2 * _ = r * (x1 + x2 * _); ring
  map_rsmul' x r := by
    let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
    change (x1 * weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i)) +
          x2 * weylAlgEquiv P w (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)) +
        (x1 * weylAlgEquiv P w ((demazureOp P i).demazure r) +
          x2 * weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i))) *
          weylAlgEquiv P w (halfCoroot P i) =
      (x1 + x2 * weylAlgEquiv P w (halfCoroot P i)) * weylAlgEquiv P w r
    rw [weyl_decomp P w i r, map_mul (weylAlgEquiv P w), sq, map_mul (weylAlgEquiv P w)]; ring
  map_piece' {k x} hx := by
    let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
    rw [frob_piece_iff] at hx
    have hx1 : x1 ∈ soergelGrading F N (k + 1) := by
      have h := hx.1; change x1 ∈ (soergelInternalGrading F N).piece (k + 1) at h
      rwa [soergelInternalGrading_piece] at h
    have hx2 : x2 ∈ soergelGrading F N (k + -1) := by
      have h := hx.2; change x2 ∈ (soergelInternalGrading F N).piece (k + -1) at h
      rwa [soergelInternalGrading_piece] at h
    rw [GradedRBimodule.shift_piece]
    change x1 + x2 * weylAlgEquiv P w (halfCoroot P i) ∈ (soergelInternalGrading F N).piece (k + 1)
    rw [soergelInternalGrading_piece]
    exact Submodule.add_mem _ hx1 (mul_weyl_halfCoroot_mem P w i hx2)

/-- Evaluation formula for `standardWallProjId`. -/
theorem standardWallProjId_apply (w : P.weylGroup) (i : ι) (a b : soergelRing F N) :
    standardWallProjId P w i ((a, b) : frobTensorRight P (standardBimodule P w) i) =
      (a + b * weylAlgEquiv P w (halfCoroot P i) : soergelRing F N) := rfl

/-- Injection `R_{w s_i}(-1) ⟶ R_w ⊗_R B_i` sending `b ↦ (-b * w(Λ_i), b)`, whose image is
the kernel of `standardWallProjId P w i`. -/
noncomputable def standardWallInclRefl (w : P.weylGroup) (i : ι) :
    (standardBimodule P (w * RootPairing.weylGroup.ofIdx P i)).shift (-1) ⟶
      frobTensorRight P (standardBimodule P w) i where
  toLinearMap :=
    { toFun b :=
        let b' : soergelRing F N := b
        (-b' * weylAlgEquiv P w (halfCoroot P i), b')
      map_add' a b := by
        let a' : soergelRing F N := a; let b' : soergelRing F N := b
        exact Prod.ext (by change -(a' + b') * _ = -a' * _ + -b' * _; ring) rfl
      map_smul' c b := by
        let b' : soergelRing F N := b
        exact Prod.ext (by change -(c • b') * _ = c • (-b' * _); rw [← smul_neg, smul_mul_assoc])
          rfl }
  map_lsmul' r b := by
    let b' : soergelRing F N := b
    exact Prod.ext (by change -(r * b') * _ = r * (-b' * _); ring) rfl
  map_rsmul' b r := by
    let b' : soergelRing F N := b
    refine Prod.ext ?_ ?_
    · change -(b' * weylAlgEquiv P (w * RootPairing.weylGroup.ofIdx P i) r) *
          weylAlgEquiv P w (halfCoroot P i) =
        (-b' * weylAlgEquiv P w (halfCoroot P i)) *
          weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i)) +
        b' * weylAlgEquiv P w (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)
      rw [weyl_refl_decomp P w i r, map_mul (weylAlgEquiv P w), sq, map_mul (weylAlgEquiv P w)]
      ring
    · change b' * weylAlgEquiv P (w * RootPairing.weylGroup.ofIdx P i) r =
        (-b' * weylAlgEquiv P w (halfCoroot P i)) *
          weylAlgEquiv P w ((demazureOp P i).demazure r) +
        b' * weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i))
      rw [weyl_refl_decomp P w i r]; ring
  map_piece' {k b} hb := by
    let b' : soergelRing F N := b
    rw [GradedRBimodule.shift_piece] at hb
    change b' ∈ (soergelInternalGrading F N).piece (k + -1) at hb
    rw [frob_piece_iff]; refine ⟨?_, hb⟩
    rw [soergelInternalGrading_piece] at hb
    change -b' * weylAlgEquiv P w (halfCoroot P i) ∈ (soergelInternalGrading F N).piece (k + 1)
    rw [soergelInternalGrading_piece]
    exact mul_weyl_halfCoroot_mem P w i ((soergelGrading F N (k + -1)).neg_mem hb)

/-- Evaluation formula for `standardWallInclRefl`. -/
theorem standardWallInclRefl_apply (w : P.weylGroup) (i : ι) (b : soergelRing F N) :
    standardWallInclRefl P w i b =
      ((-b * weylAlgEquiv P w (halfCoroot P i), b) :
        frobTensorRight P (standardBimodule P w) i) := rfl

/-- `standardWallProjId P w i : R_w ⊗_R B_i ⟶ R_w(1)` is surjective. -/
theorem standardWallProjId_surjective (w : P.weylGroup) (i : ι) :
    Function.Surjective (standardWallProjId P w i) := fun a ↦ by
  let a' : soergelRing F N := a
  exact ⟨(a', (0 : soergelRing F N)), by change a' + 0 * _ = a'; ring⟩

/-- `standardWallInclRefl P w i : R_{w s_i}(-1) ⟶ R_w ⊗_R B_i` is injective. -/
theorem standardWallInclRefl_injective (w : P.weylGroup) (i : ι) :
    Function.Injective (standardWallInclRefl P w i) := fun _ _ h ↦ congrArg Prod.snd h

/-- Exactness at the middle term of `0 → R_{w s_i}(-1) → R_w ⊗_R B_i → R_w(1) → 0`. -/
theorem standardWall_exact_id (w : P.weylGroup) (i : ι)
    (x : frobTensorRight P (standardBimodule P w) i) :
    standardWallProjId P w i x = 0 ↔ x ∈ Set.range (standardWallInclRefl P w i) := by
  let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
  constructor
  · intro hx; refine ⟨x2, Prod.ext ?_ rfl⟩
    change -x2 * weylAlgEquiv P w (halfCoroot P i) = x1
    change x1 + x2 * weylAlgEquiv P w (halfCoroot P i) = 0 at hx; linear_combination -hx
  · rintro ⟨b, rfl⟩
    let b' : soergelRing F N := b
    change (-b' * weylAlgEquiv P w (halfCoroot P i)) + b' * weylAlgEquiv P w (halfCoroot P i) = 0
    ring

/-- Surjection `R_w ⊗_R B_i ⟶ R_{w s_i}(1)` sending `(a, b) ↦ a - b * w(Λ_i)` (with kernel
`R_w(-1)`). -/
noncomputable def standardWallProjRefl (w : P.weylGroup) (i : ι) :
    frobTensorRight P (standardBimodule P w) i ⟶
      (standardBimodule P (w * RootPairing.weylGroup.ofIdx P i)).shift 1 where
  toLinearMap :=
    { toFun x :=
        let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
        x1 - x2 * weylAlgEquiv P w (halfCoroot P i)
      map_add' x y := by
        let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
        let y1 : soergelRing F N := y.1; let y2 : soergelRing F N := y.2
        change (x1 + y1) - (x2 + y2) * _ = (x1 - x2 * _) + (y1 - y2 * _); ring
      map_smul' c x := by
        let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
        change (c • x1) - (c • x2) * _ = c • (x1 - x2 * _); rw [smul_sub, smul_mul_assoc] }
  map_lsmul' r x := by
    let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
    change r * x1 - r * x2 * _ = r * (x1 - x2 * _); ring
  map_rsmul' x r := by
    let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
    change (x1 * weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i)) +
          x2 * weylAlgEquiv P w (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)) -
        (x1 * weylAlgEquiv P w ((demazureOp P i).demazure r) +
          x2 * weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i))) *
          weylAlgEquiv P w (halfCoroot P i) =
      (x1 - x2 * weylAlgEquiv P w (halfCoroot P i)) *
        weylAlgEquiv P (w * RootPairing.weylGroup.ofIdx P i) r
    rw [weyl_refl_decomp P w i r, map_mul (weylAlgEquiv P w), sq, map_mul (weylAlgEquiv P w)]; ring
  map_piece' {k x} hx := by
    let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
    rw [frob_piece_iff] at hx
    have hx1 : x1 ∈ soergelGrading F N (k + 1) := by
      have h := hx.1; change x1 ∈ (soergelInternalGrading F N).piece (k + 1) at h
      rwa [soergelInternalGrading_piece] at h
    have hx2 : x2 ∈ soergelGrading F N (k + -1) := by
      have h := hx.2; change x2 ∈ (soergelInternalGrading F N).piece (k + -1) at h
      rwa [soergelInternalGrading_piece] at h
    rw [GradedRBimodule.shift_piece]
    change x1 - x2 * weylAlgEquiv P w (halfCoroot P i) ∈ (soergelInternalGrading F N).piece (k + 1)
    rw [soergelInternalGrading_piece]
    exact Submodule.sub_mem _ hx1 (mul_weyl_halfCoroot_mem P w i hx2)

/-- Evaluation formula for `standardWallProjRefl`. -/
theorem standardWallProjRefl_apply (w : P.weylGroup) (i : ι) (a b : soergelRing F N) :
    standardWallProjRefl P w i ((a, b) : frobTensorRight P (standardBimodule P w) i) =
      (a - b * weylAlgEquiv P w (halfCoroot P i) : soergelRing F N) := rfl

/-- Injection `R_w(-1) ⟶ R_w ⊗_R B_i` sending `b ↦ (b * w(Λ_i), b)`, whose image is the kernel
of `standardWallProjRefl P w i`. -/
noncomputable def standardWallInclId (w : P.weylGroup) (i : ι) :
    (standardBimodule P w).shift (-1) ⟶ frobTensorRight P (standardBimodule P w) i where
  toLinearMap :=
    { toFun b :=
        let b' : soergelRing F N := b
        (b' * weylAlgEquiv P w (halfCoroot P i), b')
      map_add' a b := by
        let a' : soergelRing F N := a; let b' : soergelRing F N := b
        exact Prod.ext (add_mul a' b' _) rfl
      map_smul' c b := by
        let b' : soergelRing F N := b
        exact Prod.ext (smul_mul_assoc c b' _) rfl }
  map_lsmul' r b := by
    let b' : soergelRing F N := b
    exact Prod.ext (by change r * b' * _ = r * (b' * _); ring) rfl
  map_rsmul' b r := by
    let b' : soergelRing F N := b
    refine Prod.ext ?_ ?_
    · change b' * weylAlgEquiv P w r * weylAlgEquiv P w (halfCoroot P i) =
        b' * weylAlgEquiv P w (halfCoroot P i) *
          weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i)) +
        b' * weylAlgEquiv P w (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)
      rw [weyl_decomp P w i r, map_mul (weylAlgEquiv P w), sq, map_mul (weylAlgEquiv P w)]; ring
    · change b' * weylAlgEquiv P w r =
        b' * weylAlgEquiv P w (halfCoroot P i) * weylAlgEquiv P w ((demazureOp P i).demazure r) +
        b' * weylAlgEquiv P w ((demazureOp P i).demazure (r * halfCoroot P i))
      rw [weyl_decomp P w i r]; ring
  map_piece' {k b} hb := by
    let b' : soergelRing F N := b
    rw [GradedRBimodule.shift_piece] at hb
    change b' ∈ (soergelInternalGrading F N).piece (k + -1) at hb
    rw [frob_piece_iff]; refine ⟨?_, hb⟩
    rw [soergelInternalGrading_piece] at hb
    change b' * weylAlgEquiv P w (halfCoroot P i) ∈ (soergelInternalGrading F N).piece (k + 1)
    rw [soergelInternalGrading_piece]
    exact mul_weyl_halfCoroot_mem P w i hb

/-- Evaluation formula for `standardWallInclId`. -/
theorem standardWallInclId_apply (w : P.weylGroup) (i : ι) (b : soergelRing F N) :
    standardWallInclId P w i b =
      ((b * weylAlgEquiv P w (halfCoroot P i), b) :
        frobTensorRight P (standardBimodule P w) i) := rfl

/-- `standardWallProjRefl P w i : R_w ⊗_R B_i ⟶ R_{w s_i}(1)` is surjective. -/
theorem standardWallProjRefl_surjective (w : P.weylGroup) (i : ι) :
    Function.Surjective (standardWallProjRefl P w i) := fun a ↦ by
  let a' : soergelRing F N := a
  exact ⟨(a', (0 : soergelRing F N)), by change a' - 0 * _ = a'; ring⟩

/-- `standardWallInclId P w i : R_w(-1) ⟶ R_w ⊗_R B_i` is injective. -/
theorem standardWallInclId_injective (w : P.weylGroup) (i : ι) :
    Function.Injective (standardWallInclId P w i) := fun _ _ h ↦ congrArg Prod.snd h

/-- Exactness at the middle term of `0 → R_w(-1) → R_w ⊗_R B_i → R_{w s_i}(1) → 0`. -/
theorem standardWall_exact_refl (w : P.weylGroup) (i : ι)
    (x : frobTensorRight P (standardBimodule P w) i) :
    standardWallProjRefl P w i x = 0 ↔ x ∈ Set.range (standardWallInclId P w i) := by
  let x1 : soergelRing F N := x.1; let x2 : soergelRing F N := x.2
  constructor
  · intro hx; refine ⟨x2, Prod.ext ?_ rfl⟩
    change x2 * weylAlgEquiv P w (halfCoroot P i) = x1
    change x1 - x2 * weylAlgEquiv P w (halfCoroot P i) = 0 at hx; linear_combination -hx
  · rintro ⟨b, rfl⟩
    let b' : soergelRing F N := b
    change b' * weylAlgEquiv P w (halfCoroot P i) - b' * weylAlgEquiv P w (halfCoroot P i) = 0
    ring

/-! ### Bott–Samelson Bimodules and the Category `SBim` -/

/-- The Bott–Samelson bimodule `BS(i₁, …, i_k) = B_{i₁} ⊗_R ⋯ ⊗_R B_{i_k}` associated to a
word of simple root indices `l : List b.support`. -/
noncomputable def bottSamelson (b : P.Base) : List b.support → GradedRBimodule F N
  | [] => regularBimodule F N
  | i :: l => tensorBimodule (bottSamelson b l) (wallBimodule P i.1)

@[simp] theorem bottSamelson_nil (b : P.Base) :
    bottSamelson P b [] = regularBimodule F N := rfl

@[simp] theorem bottSamelson_cons (b : P.Base) (i : b.support) (l : List b.support) :
    bottSamelson P b (i :: l) =
      tensorBimodule (bottSamelson P b l) (wallBimodule P i.1) := rfl

/-- Concatenation of Bott–Samelson bimodules: `BS(l₁) ⊗_R BS(l₂) ≅ BS(l₂ ++ l₁)`. -/
noncomputable def bottSamelsonAppendIso (b : P.Base) (l₁ l₂ : List b.support) :
    tensorBimodule (bottSamelson P b l₁) (bottSamelson P b l₂) ≅
      bottSamelson P b (l₂ ++ l₁) := by
  induction l₂ with
  | nil => exact tensorRightUnitor (bottSamelson P b l₁)
  | cons i l ih =>
    exact (tensorAssoc (bottSamelson P b l₁) (bottSamelson P b l) (wallBimodule P i.1)).symm.trans
      (tensorIso ih (Iso.refl (wallBimodule P i.1)))

/-- Predicate characterizing **Soergel bimodules**: the smallest full subcategory of
`GradedRBimodule F N` containing all Bott–Samelson bimodules and closed under grading shifts,
finite direct sums, and direct summands (Karoubi closure). -/
inductive IsSoergelBimodule (b : P.Base) : GradedRBimodule F N → Prop
  | bottSamelson (l : List b.support) : IsSoergelBimodule b (bottSamelson P b l)
  | shift {B : GradedRBimodule F N} (hB : IsSoergelBimodule b B) (n : ℤ) :
      IsSoergelBimodule b (B.shift n)
  | zero : IsSoergelBimodule b (zeroBimodule F N)
  | prod {B C : GradedRBimodule F N}
      (hB : IsSoergelBimodule b B) (hC : IsSoergelBimodule b C) :
      IsSoergelBimodule b (prodBimodule B C)
  | summand {B C : GradedRBimodule F N} (hB : IsSoergelBimodule b B)
      (i : C ⟶ B) (p : B ⟶ C) (hip : i ≫ p = 𝟙 C) :
      IsSoergelBimodule b C

end WallCrossing

section SoergelProps

variable {P : RootPairing ι F M N} [CharZero F]

/-- Every Soergel bimodule is closed under isomorphism. -/
theorem IsSoergelBimodule.of_iso {b : P.Base} {B C : GradedRBimodule F N}
    (hB : IsSoergelBimodule P b B) (e : C ≅ B) : IsSoergelBimodule P b C :=
  IsSoergelBimodule.summand hB e.hom e.inv e.hom_inv_id

/-- The regular bimodule `R` is a Soergel bimodule. -/
theorem IsSoergelBimodule.regular (P : RootPairing ι F M N) (b : P.Base) :
    IsSoergelBimodule P b (regularBimodule F N) := IsSoergelBimodule.bottSamelson []

/-- Every elementary wall-crossing bimodule `B_i` (for simple `i`) is a Soergel bimodule. -/
theorem IsSoergelBimodule.wall (P : RootPairing ι F M N) (b : P.Base) (i : b.support) :
    IsSoergelBimodule P b (wallBimodule P i.1) :=
  (IsSoergelBimodule.bottSamelson [i]).of_iso (tensorLeftUnitor (wallBimodule P i.1)).symm

/-- Soergel bimodules are closed under graded tensor product `B ⊗_R C`. -/
theorem IsSoergelBimodule.tensor {b : P.Base} {B C : GradedRBimodule F N}
    (hB : IsSoergelBimodule P b B) (hC : IsSoergelBimodule P b C) :
    IsSoergelBimodule P b (tensorBimodule B C) := by
  induction hB generalizing C with
  | bottSamelson l₁ =>
    induction hC with
    | bottSamelson l₂ =>
      exact (IsSoergelBimodule.bottSamelson (l₂ ++ l₁)).of_iso (bottSamelsonAppendIso P b l₁ l₂)
    | shift _ n ih => exact (ih.shift n).of_iso (tensorShiftRightIso _ _ n)
    | zero =>
      refine IsSoergelBimodule.summand IsSoergelBimodule.zero 0 0
        (tensorBimodule_hom_ext fun _ c ↦ ?_)
      rcases c with ⟨⟩
      change (0 : tensorBimodule _ (zeroBimodule F N) ⟶ _) _ = tmul _ _ _ 0
      rw [tmul_zero_right]; rfl
    | prod _ _ ih₁ ih₂ => exact (ih₁.prod ih₂).of_iso (tensorProdRightIso _ _ _)
    | summand _ i p hip ih =>
      exact IsSoergelBimodule.summand ih (tensorMap (𝟙 _) i) (tensorMap (𝟙 _) p)
        (by rw [← tensorMap_comp, Category.id_comp, hip, tensorMap_id])
  | shift _ n ih => exact ((ih hC).shift n).of_iso (tensorShiftLeftIso _ _ n)
  | zero =>
    refine IsSoergelBimodule.summand IsSoergelBimodule.zero 0 0
      (tensorBimodule_hom_ext fun x _ ↦ ?_)
    rcases x with ⟨⟩
    change (0 : tensorBimodule (zeroBimodule F N) _ ⟶ _) _ = tmul _ _ 0 _
    rw [tmul_zero_left]; rfl
  | prod _ _ ih₁ ih₂ => exact ((ih₁ hC).prod (ih₂ hC)).of_iso (tensorProdLeftIso _ _ _)
  | summand _ i p hip ih =>
    exact IsSoergelBimodule.summand (ih hC) (tensorMap i (𝟙 _)) (tensorMap p (𝟙 _))
      (by rw [← tensorMap_comp, Category.id_comp, hip, tensorMap_id])

/-- Every Soergel bimodule has finite-dimensional homogeneous pieces over `F`. -/
theorem IsSoergelBimodule.finiteDimensional_piece [FiniteDimensional F N] {b : P.Base}
    {B : GradedRBimodule F N} (hB : IsSoergelBimodule P b B) (k : ℤ) :
    FiniteDimensional F (B.piece k) := by
  induction hB generalizing k with
  | bottSamelson l =>
    induction l generalizing k with
    | nil =>
      change FiniteDimensional F ((soergelInternalGrading F N).piece k)
      rw [soergelInternalGrading_piece]; exact finiteDimensional_soergelGrading F N k
    | cons i l ih =>
      let e := tensorWallRightIso P (SoergelBimodule.bottSamelson P b l) i.1
      let eF : (tensorBimodule (SoergelBimodule.bottSamelson P b l)
            (wallBimodule P i.1)).piece k ≃ₗ[F]
          (frobTensorRight P (SoergelBimodule.bottSamelson P b l) i.1).piece k :=
        { toFun x := ⟨e.hom x.1, e.hom.map_piece x.2⟩
          invFun y := ⟨e.inv y.1, e.inv.map_piece y.2⟩
          map_add' _ _ := Subtype.ext (e.hom.toLinearMap.map_add _ _)
          map_smul' _ _ := Subtype.ext (e.hom.toLinearMap.map_smul _ _)
          left_inv x := Subtype.ext (congrArg (fun f : GradedRBimoduleHom _ _ ↦ f x.1) e.hom_inv_id)
          right_inv y :=
            Subtype.ext (congrArg (fun f : GradedRBimoduleHom _ _ ↦ f y.1) e.inv_hom_id) }
      let eP : (frobTensorRight P (SoergelBimodule.bottSamelson P b l) i.1).piece k ≃ₗ[F]
          (SoergelBimodule.bottSamelson P b l).piece (k + 1) ×
            (SoergelBimodule.bottSamelson P b l).piece (k - 1) :=
        { toFun x :=
            have hx : x.1.1 ∈ (SoergelBimodule.bottSamelson P b l).piece (k + 1) ∧
                x.1.2 ∈ (SoergelBimodule.bottSamelson P b l).piece (k + -1) :=
              (frob_piece_iff P (SoergelBimodule.bottSamelson P b l) i.1 k x.1).mp x.2
            (⟨x.1.1, hx.1⟩, ⟨x.1.2, by rw [sub_eq_add_neg]; exact hx.2⟩)
          invFun y := ⟨(y.1.1, y.2.1),
            (frob_piece_iff P (SoergelBimodule.bottSamelson P b l) i.1 k _).mpr
              ⟨y.1.2, by rw [← sub_eq_add_neg]; exact y.2.2⟩⟩
          map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
      have _ := ih (k + 1); have _ := ih (k - 1)
      exact Module.Finite.equiv (eF.trans eP).symm
  | shift _ n ih => rw [GradedRBimodule.shift_piece]; exact ih (k + n)
  | zero => change FiniteDimensional F (⊥ : Submodule F PUnit); infer_instance
  | prod _ _ ih₁ ih₂ =>
    rename_i B C _ _
    let eP : (prodBimodule B C).piece k ≃ₗ[F] B.piece k × C.piece k :=
      { toFun x :=
          have hx : x.1.1 ∈ B.piece k ∧ x.1.2 ∈ C.piece k := by
            have h := x.2; change x.1 ∈ (B.grading.prod C.grading).piece k at h
            rwa [TauCeti.InternalGrading.prod_piece] at h
          (⟨x.1.1, hx.1⟩, ⟨x.1.2, hx.2⟩)
        invFun y := ⟨(y.1.1, y.2.1), by
          change (y.1.1, y.2.1) ∈ (B.grading.prod C.grading).piece k
          rw [TauCeti.InternalGrading.prod_piece]; exact ⟨y.1.2, y.2.2⟩⟩
        map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
    have _ := ih₁ k; have _ := ih₂ k
    exact Module.Finite.equiv eP.symm
  | summand _ i p hip ih =>
    rename_i B C _
    let iK : C.piece k →ₗ[F] B.piece k :=
      { toFun x := ⟨i x.1, i.map_piece x.2⟩
        map_add' _ _ := Subtype.ext (i.toLinearMap.map_add _ _)
        map_smul' _ _ := Subtype.ext (i.toLinearMap.map_smul _ _) }
    have hinj : Function.Injective iK := fun x y hxy ↦ Subtype.ext <| by
      have h1 : i x.1 = i y.1 := congrArg Subtype.val hxy
      have hx : p (i x.1) = x.1 := congrArg (fun f : C ⟶ C ↦ f x.1) hip
      have hy : p (i y.1) = y.1 := congrArg (fun f : C ⟶ C ↦ f y.1) hip
      rw [← hx, ← hy, h1]
    have _ := ih k
    exact Module.Finite.of_injective iK hinj

private theorem module_finite_prod {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (hA : Module.Finite R A) (hB : Module.Finite R B) :
    Module.Finite R (A × B) := by
  classical
  obtain ⟨sA, hsA⟩ := hA.fg_top; obtain ⟨sB, hsB⟩ := hB.fg_top
  refine ⟨⟨sA.image (LinearMap.inl R A B) ∪ sB.image (LinearMap.inr R A B), ?_⟩⟩
  rw [Finset.coe_union, Submodule.span_union, Finset.coe_image, Finset.coe_image,
    ← Submodule.map_span, ← Submodule.map_span, hsA, hsB, eq_top_iff]
  rintro ⟨a, b⟩ _
  have ha : (a, (0 : B)) ∈ Submodule.map (LinearMap.inl R A B) ⊤ := ⟨a, trivial, rfl⟩
  have hb : ((0 : A), b) ∈ Submodule.map (LinearMap.inr R A B) ⊤ := ⟨b, trivial, rfl⟩
  simpa using Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)

private theorem module_finite_equiv {R A B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (hA : Module.Finite R A) (e : A ≃ₗ[R] B) :
    Module.Finite R B := by
  classical
  obtain ⟨s, hs⟩ := hA.fg_top
  refine ⟨⟨s.image e, ?_⟩⟩
  rw [Finset.coe_image]; change Submodule.span R (e.toLinearMap '' (s : Set A)) = ⊤
  rw [← Submodule.map_span, hs, Submodule.map_top, LinearEquiv.range]

/-- Every Soergel bimodule is finitely generated as a left `R`-module. -/
theorem IsSoergelBimodule.leftFinite {b : P.Base} {B : GradedRBimodule F N}
    (hB : IsSoergelBimodule P b B) : Module.Finite (soergelRing F N) (LeftMod B) := by
  induction hB with
  | bottSamelson l =>
    induction l with
    | nil => change Module.Finite (soergelRing F N) (soergelRing F N); infer_instance
    | cons i l ih =>
      let e := tensorWallRightIso P (SoergelBimodule.bottSamelson P b l) i.1
      let eL : LeftMod (tensorBimodule (SoergelBimodule.bottSamelson P b l)
            (wallBimodule P i.1)) ≃ₗ[soergelRing F N]
          LeftMod (SoergelBimodule.bottSamelson P b l) ×
            LeftMod (SoergelBimodule.bottSamelson P b l) :=
        { toFun x := e.hom x, invFun y := e.inv y
          map_add' _ _ := e.hom.toLinearMap.map_add _ _, map_smul' r x := e.hom.map_lsmul' r x
          left_inv x := congrArg (fun f : GradedRBimoduleHom _ _ ↦ f x) e.hom_inv_id
          right_inv y := congrArg (fun f : GradedRBimoduleHom _ _ ↦ f y) e.inv_hom_id }
      exact module_finite_equiv (module_finite_prod ih ih) eL.symm
  | shift _ _ ih => exact ih
  | zero =>
    change Module.Finite (soergelRing F N) PUnit
    exact Module.Finite.of_surjective (0 : soergelRing F N →ₗ[soergelRing F N] PUnit)
      (fun x ↦ ⟨0, Subsingleton.elim _ x⟩)
  | prod _ _ ih₁ ih₂ =>
    rename_i B C _ _
    exact module_finite_equiv (module_finite_prod ih₁ ih₂)
      (LinearEquiv.refl (soergelRing F N) (LeftMod B × LeftMod C)).symm
  | summand _ i p hip ih =>
    rename_i B C _
    have _ : Module.Finite (soergelRing F N) (LeftMod B) := ih
    let pL : LeftMod B →ₗ[soergelRing F N] LeftMod C :=
      { toFun := p, map_add' := p.toLinearMap.map_add, map_smul' r x := p.map_lsmul' r x }
    exact Module.Finite.of_surjective pL fun y ↦ ⟨i y, congrArg (fun f : C ⟶ C ↦ f y) hip⟩

/-- Degree-0 morphism spaces between any two Soergel bimodules are finite-dimensional over `F`. -/
theorem IsSoergelBimodule.finiteDimensional_hom [FiniteDimensional F N] {b : P.Base}
    {B C : GradedRBimodule F N} (hB : IsSoergelBimodule P b B) (hC : IsSoergelBimodule P b C) :
    FiniteDimensional F (B ⟶ C) := by
  have _ := hB.leftFinite
  exact finiteDimensional_hom_of_leftFinite (fun k ↦ hC.finiteDimensional_piece k)

/-- Every Soergel bimodule has bounded-below grading: `∃ d₀, ∀ k < d₀, B.piece k = ⊥`. -/
theorem IsSoergelBimodule.bounded_below {b : P.Base} {B : GradedRBimodule F N}
    (hB : IsSoergelBimodule P b B) : ∃ d₀ : ℤ, ∀ k < d₀, B.piece k = ⊥ := by
  induction hB with
  | bottSamelson l =>
    induction l with
    | nil =>
      refine ⟨0, fun k hk ↦ ?_⟩
      change (soergelInternalGrading F N).piece k = ⊥
      rw [soergelInternalGrading_piece]; exact soergelGrading_eq_bot_of_neg F N hk
    | cons i l ih =>
      obtain ⟨d₀, hd₀⟩ := ih
      refine ⟨d₀ - 1, fun k hk ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
      let e := tensorWallRightIso P (SoergelBimodule.bottSamelson P b l) i.1
      have he := (frob_piece_iff P (SoergelBimodule.bottSamelson P b l) i.1 k (e.hom x)).mp
        (e.hom.map_piece hx)
      have h1 : (e.hom x).1 = 0 := by
        have h : (e.hom x).1 ∈ (SoergelBimodule.bottSamelson P b l).piece (k + 1) := he.1
        rw [hd₀ (k + 1) (by omega), Submodule.mem_bot] at h; exact h
      have h2 : (e.hom x).2 = 0 := by
        have h : (e.hom x).2 ∈ (SoergelBimodule.bottSamelson P b l).piece (k + -1) := he.2
        rw [hd₀ (k + -1) (by omega), Submodule.mem_bot] at h; exact h
      have he0 : e.hom.toLinearMap x = 0 := Prod.ext h1 h2
      have hx' : e.inv.toLinearMap (e.hom.toLinearMap x) = x :=
        congrArg (fun f : GradedRBimoduleHom _ _ ↦ f x) e.hom_inv_id
      rw [← hx', he0, e.inv.toLinearMap.map_zero]; rfl
  | shift _ n ih =>
    obtain ⟨d₀, hd₀⟩ := ih
    exact ⟨d₀ - n, fun k hk ↦ by rw [GradedRBimodule.shift_piece]; exact hd₀ (k + n) (by omega)⟩
  | zero => exact ⟨0, fun _ _ ↦ rfl⟩
  | prod _ _ ih₁ ih₂ =>
    rename_i B C _ _
    obtain ⟨d₁, hd₁⟩ := ih₁; obtain ⟨d₂, hd₂⟩ := ih₂
    refine ⟨min d₁ d₂, fun k hk ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    let x' : B × C := x
    change x' ∈ (B.grading.prod C.grading).piece k at hx
    rw [TauCeti.InternalGrading.prod_piece] at hx
    have h1' : x'.1 ∈ B.piece k := hx.1; have h2' : x'.2 ∈ C.piece k := hx.2
    rw [hd₁ k (lt_of_lt_of_le hk (min_le_left _ _)), Submodule.mem_bot] at h1'
    rw [hd₂ k (lt_of_lt_of_le hk (min_le_right _ _)), Submodule.mem_bot] at h2'
    exact Prod.ext h1' h2'
  | summand _ i p hip ih =>
    rename_i B C _
    obtain ⟨d₀, hd₀⟩ := ih
    refine ⟨d₀, fun k hk ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    have hi : i.toLinearMap x ∈ B.piece k := i.map_piece hx
    rw [hd₀ k hk, Submodule.mem_bot] at hi
    have hx' : p.toLinearMap (i.toLinearMap x) = x := congrArg (fun f : C ⟶ C ↦ f x) hip
    rw [← hx', hi, p.toLinearMap.map_zero]

end SoergelProps
end SoergelBimodule
