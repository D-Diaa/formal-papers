module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.TautologicalKhosla
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.QuadricRankBridge

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BiquadraticQuadricRank.Tower

/-!
# $V_4$-Eigenspace Riemann--Roch Decomposition and Maximal Quadric Rank for $r = 2$

Constructs the $k(t)$-basis $\{1, x_1, x_2, x_1 x_2\}$ and the $V_4$-action $(\sigma_1, \sigma_2)$
on the biquadratic Kummer function field $F_2 = k(t)(\sqrt{P_1/P_0}, \sqrt{P_2/P_0})$, decomposes
the Riemann--Roch spaces $L(nD)$ for $D = (x_1)_\infty$ into four eigenspaces over $k(t)$, proves
$\ell(D) = 3$, $\ell(2D) = s + 5$, and linear independence of the six products
$\{1, P_1/P_0, P_2/P_0, x_1, x_2, x_1 x_2\}$ in $L(2D)$, and concludes the $r = 2$, arbitrary
$s \ge 1$ Khosla--Farkas maximal quadric rank theorem.

## Main declarations

* `AlgebraicGeometry.khoslaFarkas_maximalQuadricRank_r_eq_two`
-/

public section

open Polynomial
open PaperLib.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry
open scoped PaperLib.AlgebraicGeometry.Curves

section BiquadRiemannRoch

variable (k : Type u) [Field k] [CharZero k]

private noncomputable def biquadBasis (s : ℕ) :
    Module.Basis (Fin 2 × Fin 2) (RatFunc k) (BiquadF2 k s) :=
  let h1 : biquadPoly1 k s ≠ 0 := (biquadPoly1_irreducible k s).ne_zero
  let h2 : biquadPoly2 k s ≠ 0 := (biquadPoly2_irreducible k s).ne_zero
  let b1 : Module.Basis (Fin 2) (RatFunc k) (BiquadF1 k s) :=
    ((AdjoinRoot.powerBasis h1).basis).reindex
      (finCongr (by rw [AdjoinRoot.powerBasis_dim, biquadPoly1_def, natDegree_X_pow_sub_C]))
  let b2 : Module.Basis (Fin 2) (BiquadF1 k s) (BiquadF2 k s) :=
    ((AdjoinRoot.powerBasis h2).basis).reindex
      (finCongr (by rw [AdjoinRoot.powerBasis_dim, biquadPoly2_def, natDegree_X_pow_sub_C]))
  b1.smulTower b2

private theorem biquadBasis_apply (s : ℕ) :
    biquadBasis k s (0, 0) = 1 ∧
    biquadBasis k s (1, 0) = biquadX1' k s ∧
    biquadBasis k s (0, 1) = biquadX2 k s ∧
    biquadBasis k s (1, 1) = biquadX1' k s * biquadX2 k s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [biquadBasis, biquadX1'_def, biquadX1_def, biquadX2_def, AdjoinRoot.powerBasis_gen,
      Algebra.smul_def]

private noncomputable def biquadTau1 (s : ℕ) : BiquadF1 k s →ₐ[RatFunc k] BiquadF1 k s :=
  AdjoinRoot.liftAlgHom (biquadPoly1 k s) (Algebra.ofId (RatFunc k) (BiquadF1 k s))
    (-biquadX1 k s) (by
      simp only [biquadPoly1_def, eval₂_sub, eval₂_X_pow, eval₂_C, AlgHom.coe_toRingHom,
        Algebra.ofId_apply, neg_sq, biquadX1_sq, sub_self])

private theorem biquadTau1_x1 (s : ℕ) : biquadTau1 k s (biquadX1 k s) = -biquadX1 k s := by
  conv_lhs => rw [biquadX1_def]
  simp [biquadTau1]

private theorem biquadTau1_invol (s : ℕ) (a : BiquadF1 k s) :
    biquadTau1 k s (biquadTau1 k s a) = a := by
  refine AdjoinRoot.induction_on (biquadPoly1 k s) a fun q ↦ ?_
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 => simp only [map_add] at h1 h2 ⊢; rw [h1, h2]
  | monomial m c =>
    have hmk : AdjoinRoot.mk (biquadPoly1 k s) (monomial m c) =
        algebraMap (RatFunc k) (BiquadF1 k s) c * biquadX1 k s ^ m := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        ← biquadX1_def]
      rfl
    rw [hmk]
    simp only [map_mul, map_pow, map_neg, AlgHom.commutes, biquadTau1_x1, neg_neg]

private noncomputable def biquadSigma1Ring (s : ℕ) : BiquadF2 k s →+* BiquadF2 k s :=
  AdjoinRoot.lift ((algebraMap (BiquadF1 k s) (BiquadF2 k s)).comp (biquadTau1 k s).toRingHom)
    (biquadX2 k s) (by
      have hu2 : biquadTau1 k s (biquadRad2InF1 k s) = biquadRad2InF1 k s := by
        rw [biquadRad2InF1_def]
        exact (biquadTau1 k s).commutes (biquadRad2 k s)
      simp only [biquadPoly2_def, eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hu2, biquadX2_sq, sub_self])

private theorem biquadSigma1Ring_comm (s : ℕ) (a : RatFunc k) :
    biquadSigma1Ring k s (algebraMap (RatFunc k) (BiquadF2 k s) a) =
      algebraMap (RatFunc k) (BiquadF2 k s) a := by
  rw [IsScalarTower.algebraMap_apply (RatFunc k) (BiquadF1 k s) (BiquadF2 k s)]
  change biquadSigma1Ring k s (AdjoinRoot.of (biquadPoly2 k s) _) = _
  rw [biquadSigma1Ring, AdjoinRoot.lift_of]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    (biquadTau1 k s).commutes]

private theorem biquadSigma1Ring_x1 (s : ℕ) :
    biquadSigma1Ring k s (biquadX1' k s) = -biquadX1' k s := by
  rw [biquadX1'_def]
  change biquadSigma1Ring k s (AdjoinRoot.of (biquadPoly2 k s) (biquadX1 k s)) = _
  rw [biquadSigma1Ring, AdjoinRoot.lift_of]
  simp [biquadTau1_x1]

private theorem biquadSigma1Ring_x2 (s : ℕ) :
    biquadSigma1Ring k s (biquadX2 k s) = biquadX2 k s := by
  conv_lhs => rw [biquadX2_def]
  exact AdjoinRoot.lift_root _

private theorem biquadSigma1Ring_invol (s : ℕ) (z : BiquadF2 k s) :
    biquadSigma1Ring k s (biquadSigma1Ring k s z) = z := by
  refine AdjoinRoot.induction_on (biquadPoly2 k s) z fun p ↦ ?_
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
  | monomial n a =>
    have hmk : AdjoinRoot.mk (biquadPoly2 k s) (monomial n a) =
        algebraMap (BiquadF1 k s) (BiquadF2 k s) a * biquadX2 k s ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        ← biquadX2_def]
      rfl
    rw [hmk]
    simp only [map_mul, map_pow, biquadSigma1Ring_x2]
    congr 1
    have hstep : ∀ y : BiquadF1 k s,
        biquadSigma1Ring k s (algebraMap (BiquadF1 k s) (BiquadF2 k s) y) =
          algebraMap (BiquadF1 k s) (BiquadF2 k s) (biquadTau1 k s y) := fun y ↦ by
      change biquadSigma1Ring k s (AdjoinRoot.of (biquadPoly2 k s) y) = _
      rw [biquadSigma1Ring, AdjoinRoot.lift_of]
      rfl
    rw [hstep, hstep, biquadTau1_invol]

private noncomputable def biquadSigma1 (s : ℕ) : BiquadF2 k s ≃ₐ[k] BiquadF2 k s :=
  let h : BiquadF2 k s →ₐ[k] BiquadF2 k s :=
    { toRingHom := biquadSigma1Ring k s
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k (RatFunc k) (BiquadF2 k s)]
        exact biquadSigma1Ring_comm k s (algebraMap k (RatFunc k) c) }
  AlgEquiv.ofAlgHom h h (AlgHom.ext (biquadSigma1Ring_invol k s))
    (AlgHom.ext (biquadSigma1Ring_invol k s))

private noncomputable def biquadSigma2Hom (s : ℕ) :
    BiquadF2 k s →ₐ[BiquadF1 k s] BiquadF2 k s :=
  AdjoinRoot.liftAlgHom (biquadPoly2 k s) (Algebra.ofId (BiquadF1 k s) (BiquadF2 k s))
    (-biquadX2 k s) (by
      simp only [biquadPoly2_def, eval₂_sub, eval₂_X_pow, eval₂_C, AlgHom.coe_toRingHom,
        Algebra.ofId_apply, neg_sq, biquadX2_sq, sub_self])

private theorem biquadSigma2Hom_x1 (s : ℕ) :
    biquadSigma2Hom k s (biquadX1' k s) = biquadX1' k s := by
  rw [biquadX1'_def]
  exact (biquadSigma2Hom k s).commutes (biquadX1 k s)

private theorem biquadSigma2Hom_x2 (s : ℕ) :
    biquadSigma2Hom k s (biquadX2 k s) = -biquadX2 k s := by
  conv_lhs => rw [biquadX2_def]
  simp [biquadSigma2Hom]

private theorem biquadSigma2Hom_comm (s : ℕ) (a : RatFunc k) :
    biquadSigma2Hom k s (algebraMap (RatFunc k) (BiquadF2 k s) a) =
      algebraMap (RatFunc k) (BiquadF2 k s) a := by
  rw [IsScalarTower.algebraMap_apply (RatFunc k) (BiquadF1 k s) (BiquadF2 k s)]
  exact (biquadSigma2Hom k s).commutes (algebraMap (RatFunc k) (BiquadF1 k s) a)

private theorem biquadSigma2Hom_invol (s : ℕ) (z : BiquadF2 k s) :
    biquadSigma2Hom k s (biquadSigma2Hom k s z) = z := by
  refine AdjoinRoot.induction_on (biquadPoly2 k s) z fun p ↦ ?_
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
  | monomial n a =>
    have hmk : AdjoinRoot.mk (biquadPoly2 k s) (monomial n a) =
        algebraMap (BiquadF1 k s) (BiquadF2 k s) a * biquadX2 k s ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        ← biquadX2_def]
      rfl
    rw [hmk]
    simp only [map_mul, map_pow, map_neg, (biquadSigma2Hom k s).commutes, biquadSigma2Hom_x2,
      neg_neg]

private noncomputable def biquadSigma2 (s : ℕ) : BiquadF2 k s ≃ₐ[k] BiquadF2 k s :=
  AlgEquiv.ofAlgHom ((biquadSigma2Hom k s).restrictScalars k)
    ((biquadSigma2Hom k s).restrictScalars k)
    (AlgHom.ext (biquadSigma2Hom_invol k s))
    (AlgHom.ext (biquadSigma2Hom_invol k s))

private theorem biquad_preserves_riemannRochSpace {s : ℕ}
    (σ : BiquadF2 k s ≃ₐ[k] BiquadF2 k s)
    (hσx : σ (biquadX1' k s) = biquadX1' k s ∨ σ (biquadX1' k s) = -biquadX1' k s)
    (n : ℕ) {z : BiquadF2 k s} (hz : z ∈ TauCeti.riemannRochSpace (n • biquadD k s)) :
    σ z ∈ TauCeti.riemannRochSpace (n • biquadD k s) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hσz0 : σ z ≠ 0 := (_root_.map_ne_zero σ).mpr hz0
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hz0] at hz
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hσz0]
  intro P'
  have hcomm : ∀ c : k, σ.toRingEquiv (algebraMap k (BiquadF2 k s) c) =
      algebraMap k (BiquadF2 k s) (RingEquiv.refl k c) := fun c ↦ by simp [σ.commutes]
  let π := TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) σ.toRingEquiv hcomm
  let Q' : TauCeti.Place k (BiquadF2 k s) := π.symm P'
  have hQ' : π Q' = P' := π.apply_symm_apply P'
  have hord_eq : ∀ w : BiquadF2 k s, P'.ord (σ w) = Q'.ord w := fun w ↦ by
    rw [← hQ']
    dsimp only [π]
    rw [TauCeti.Place.ord_equivOfRingEquiv]
    change Q'.ord (σ.symm (σ w)) = Q'.ord w
    simp
  have hord_x1 : P'.ord (biquadX1' k s) = Q'.ord (biquadX1' k s) := by
    rcases hσx with h | h
    · conv_lhs => rw [← h]
      exact hord_eq (biquadX1' k s)
    · conv_lhs => rw [← neg_neg (biquadX1' k s), ← h]
      rw [P'.ord_neg]
      exact hord_eq (biquadX1' k s)
  have hD_eq : (biquadD k s).coeff P' = (biquadD k s).coeff Q' := by
    rw [biquadD_coeff, biquadD_coeff, hord_x1]
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul, hD_eq, hord_eq]
  simpa [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul] using hz Q'

private theorem biquad_mem_riemannRochSpace_iff (s n : ℕ) (z : BiquadF2 k s) :
    z ∈ TauCeti.riemannRochSpace (n • biquadD k s) ↔
      algebraMap (RatFunc k) (BiquadF2 k s) ((biquadBasis k s).repr z (0, 0)) ∈
        TauCeti.riemannRochSpace (n • biquadD k s) ∧
      algebraMap (RatFunc k) (BiquadF2 k s) ((biquadBasis k s).repr z (1, 0)) * biquadX1' k s ∈
        TauCeti.riemannRochSpace (n • biquadD k s) ∧
      algebraMap (RatFunc k) (BiquadF2 k s) ((biquadBasis k s).repr z (0, 1)) * biquadX2 k s ∈
        TauCeti.riemannRochSpace (n • biquadD k s) ∧
      algebraMap (RatFunc k) (BiquadF2 k s) ((biquadBasis k s).repr z (1, 1)) *
          (biquadX1' k s * biquadX2 k s) ∈
        TauCeti.riemannRochSpace (n • biquadD k s) := by
  obtain ⟨hb00, hb10, hb01, hb11⟩ := biquadBasis_apply k s
  set a00 := algebraMap (RatFunc k) (BiquadF2 k s) ((biquadBasis k s).repr z (0, 0))
  set a10 := algebraMap (RatFunc k) (BiquadF2 k s) ((biquadBasis k s).repr z (1, 0)) * biquadX1' k s
  set a01 := algebraMap (RatFunc k) (BiquadF2 k s) ((biquadBasis k s).repr z (0, 1)) * biquadX2 k s
  set a11 := algebraMap (RatFunc k) (BiquadF2 k s) ((biquadBasis k s).repr z (1, 1)) *
    (biquadX1' k s * biquadX2 k s)
  have hz_eq : z = a00 + a10 + a01 + a11 := by
    have h := ((biquadBasis k s).sum_repr z).symm
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_two, hb00, hb10, hb01, hb11, Algebra.smul_def, mul_one] at h
    linear_combination h
  have h1z : biquadSigma1 k s z = a00 - a10 + a01 - a11 := by
    conv_lhs => rw [hz_eq]
    simp only [map_add, a00, a10, a01, a11, map_mul, biquadSigma1]
    change biquadSigma1Ring k s (algebraMap (RatFunc k) (BiquadF2 k s) _) +
      biquadSigma1Ring k s (algebraMap (RatFunc k) (BiquadF2 k s) _) *
        biquadSigma1Ring k s (biquadX1' k s) +
      biquadSigma1Ring k s (algebraMap (RatFunc k) (BiquadF2 k s) _) *
        biquadSigma1Ring k s (biquadX2 k s) +
      biquadSigma1Ring k s (algebraMap (RatFunc k) (BiquadF2 k s) _) *
        (biquadSigma1Ring k s (biquadX1' k s) * biquadSigma1Ring k s (biquadX2 k s)) = _
    rw [biquadSigma1Ring_comm, biquadSigma1Ring_comm, biquadSigma1Ring_comm, biquadSigma1Ring_comm,
      biquadSigma1Ring_x1, biquadSigma1Ring_x2]
    ring
  have h2z : biquadSigma2 k s z = a00 + a10 - a01 - a11 := by
    conv_lhs => rw [hz_eq]
    simp only [map_add, a00, a10, a01, a11, map_mul, biquadSigma2]
    change biquadSigma2Hom k s (algebraMap (RatFunc k) (BiquadF2 k s) _) +
      biquadSigma2Hom k s (algebraMap (RatFunc k) (BiquadF2 k s) _) *
        biquadSigma2Hom k s (biquadX1' k s) +
      biquadSigma2Hom k s (algebraMap (RatFunc k) (BiquadF2 k s) _) *
        biquadSigma2Hom k s (biquadX2 k s) +
      biquadSigma2Hom k s (algebraMap (RatFunc k) (BiquadF2 k s) _) *
        (biquadSigma2Hom k s (biquadX1' k s) * biquadSigma2Hom k s (biquadX2 k s)) = _
    rw [biquadSigma2Hom_comm, biquadSigma2Hom_comm, biquadSigma2Hom_comm, biquadSigma2Hom_comm,
      biquadSigma2Hom_x1, biquadSigma2Hom_x2]
    ring
  have h12z : biquadSigma1 k s (biquadSigma2 k s z) = a00 - a10 - a01 + a11 := by
    rw [h2z]
    simp only [map_sub, map_add, a00, a10, a01, a11, map_mul, biquadSigma1]
    change biquadSigma1Ring k s (algebraMap (RatFunc k) (BiquadF2 k s) _) +
      biquadSigma1Ring k s (algebraMap (RatFunc k) (BiquadF2 k s) _) *
        biquadSigma1Ring k s (biquadX1' k s) -
      biquadSigma1Ring k s (algebraMap (RatFunc k) (BiquadF2 k s) _) *
        biquadSigma1Ring k s (biquadX2 k s) -
      biquadSigma1Ring k s (algebraMap (RatFunc k) (BiquadF2 k s) _) *
        (biquadSigma1Ring k s (biquadX1' k s) * biquadSigma1Ring k s (biquadX2 k s)) = _
    rw [biquadSigma1Ring_comm, biquadSigma1Ring_comm, biquadSigma1Ring_comm, biquadSigma1Ring_comm,
      biquadSigma1Ring_x1, biquadSigma1Ring_x2]
    ring
  constructor
  · intro hz
    have h1m := biquad_preserves_riemannRochSpace k (biquadSigma1 k s)
      (Or.inr (biquadSigma1Ring_x1 k s)) n hz
    have h2m := biquad_preserves_riemannRochSpace k (biquadSigma2 k s)
      (Or.inl (biquadSigma2Hom_x1 k s)) n hz
    have h12m := biquad_preserves_riemannRochSpace k (biquadSigma1 k s)
      (Or.inr (biquadSigma1Ring_x1 k s)) n h2m
    have hscale : ∀ w : BiquadF2 k s, 4 * w ∈ TauCeti.riemannRochSpace (n • biquadD k s) →
        w ∈ TauCeti.riemannRochSpace (n • biquadD k s) := fun w hw ↦ by
      have h4k : (4 : k) ≠ 0 := by norm_num
      have hw' : (4 : k) • w ∈ TauCeti.riemannRochSpace (n • biquadD k s) := by
        rwa [Algebra.smul_def, map_ofNat]
      have := (TauCeti.riemannRochSpace (n • biquadD k s)).smul_mem (4 : k)⁻¹ hw'
      rwa [inv_smul_smul₀ h4k] at this
    refine ⟨hscale a00 ?_, hscale a10 ?_, hscale a01 ?_, hscale a11 ?_⟩
    · have : 4 * a00 = z + biquadSigma1 k s z + biquadSigma2 k s z +
          biquadSigma1 k s (biquadSigma2 k s z) := by rw [h12z, h2z, h1z, hz_eq]; ring
      rw [this]; exact add_mem (add_mem (add_mem hz h1m) h2m) h12m
    · have : 4 * a10 = z - biquadSigma1 k s z + biquadSigma2 k s z -
          biquadSigma1 k s (biquadSigma2 k s z) := by rw [h12z, h2z, h1z, hz_eq]; ring
      rw [this]; exact sub_mem (add_mem (sub_mem hz h1m) h2m) h12m
    · have : 4 * a01 = z + biquadSigma1 k s z - biquadSigma2 k s z -
          biquadSigma1 k s (biquadSigma2 k s z) := by rw [h12z, h2z, h1z, hz_eq]; ring
      rw [this]; exact sub_mem (sub_mem (add_mem hz h1m) h2m) h12m
    · have : 4 * a11 = z - biquadSigma1 k s z - biquadSigma2 k s z +
          biquadSigma1 k s (biquadSigma2 k s z) := by rw [h12z, h2z, h1z, hz_eq]; ring
      rw [this]; exact add_mem (sub_mem (sub_mem hz h1m) h2m) h12m
  · rintro ⟨h00, h10, h01, h11⟩
    rw [hz_eq]
    exact add_mem (add_mem (add_mem h00 h10) h01) h11

/-- Unified eigenspace criterion for `a * (x1'^i * x2^j) ∈ L(n • D)` with `i, j ∈ {0, 1}`. -/
private theorem biquad_monomial_mem_iff {s n i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (c : ℤ)
    (hc : ∀ m : ℤ, -(n : ℤ) ≤ 2 * m - ((i + j : ℕ) : ℤ) ↔ -c ≤ m) (a : RatFunc k) :
    algebraMap (RatFunc k) (BiquadF2 k s) a * (biquadX1' k s ^ i * biquadX2 k s ^ j) ∈
        TauCeti.riemannRochSpace (n • biquadD k s) ↔
      a ∈ TauCeti.riemannRochSpace (c • biquadZeroDiv k s 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hy : biquadX1' k s ^ i * biquadX2 k s ^ j ≠ 0 :=
    mul_ne_zero (pow_ne_zero i (biquadX1'_ne_zero k s)) (pow_ne_zero j (biquadX2_ne_zero k s))
  have hay :
      algebraMap (RatFunc k) (BiquadF2 k s) a * (biquadX1' k s ^ i * biquadX2 k s ^ j) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr ha) hy
  have hcond : ∀ (P' : TauCeti.Place k (BiquadF2 k s)) (m : ℤ),
      -((n : ℤ) * (biquadD k s).coeff P') ≤
          (P'.ramificationIdx (RatFunc k) : ℤ) * m +
            P'.ord (biquadX1' k s ^ i * biquadX2 k s ^ j) ↔
        -(c • biquadZeroDiv k s 0).coeff (P'.restrict k (RatFunc k)) ≤ m := by
    intro P' m
    rw [P'.ord_mul (pow_ne_zero i (biquadX1'_ne_zero k s)) (pow_ne_zero j (biquadX2_ne_zero k s)),
      P'.ord_pow, P'.ord_pow, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    obtain ⟨h0, h1, h2, hother⟩ := biquadF2_local_invariants k P'
    by_cases c0 : P'.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 0).support
    · obtain ⟨hr, hx1, hx2, hDc⟩ := h0 c0
      rw [hr, hx1, hx2, hDc, biquadZeroDiv_coeff_of_mem k c0]
      have hcm := hc m
      push_cast at hcm
      constructor <;> intro h <;> omega
    · rw [not_not.mp (TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff.not.mp c0)]
      by_cases c1 : P'.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 1).support
      · obtain ⟨hr, hx1, hx2, hDc⟩ := h1 c1
        rw [hr, hx1, hx2, hDc]; simp; omega
      · by_cases c2 : P'.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 2).support
        · obtain ⟨hr, hx1, hx2, hDc⟩ := h2 c2
          rw [hr, hx1, hx2, hDc]; simp; omega
        · obtain ⟨hr, hx1, hx2, hDc⟩ := hother c0 c1 c2
          rw [hr, hx1, hx2, hDc]; simp
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hay,
    TauCeti.mem_riemannRochSpace_iff_neg_le_ord ha]
  constructor
  · intro h P
    obtain ⟨P', rfl⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
      (k' := k) (F' := BiquadF2 k s) (TauCeti.IsFunctionField.ratFunc k)
      (biquadF2_isFunctionField k s) P
    have hP' := h P'
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul,
      P'.ord_mul ((_root_.map_ne_zero _).mpr ha) hy,
      TauCeti.Place.ord_algebraMap_restrict k (RatFunc k) P'] at hP'
    exact (hcond P' ((P'.restrict k (RatFunc k)).ord a)).mp hP'
  · intro h P'
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul,
      P'.ord_mul ((_root_.map_ne_zero _).mpr ha) hy,
      TauCeti.Place.ord_algebraMap_restrict k (RatFunc k) P']
    exact (hcond P' ((P'.restrict k (RatFunc k)).ord a)).mpr (h (P'.restrict k (RatFunc k)))

private theorem biquad_dim_eq_sum {s n : ℕ} {E00 E10 E01 E11 : TauCeti.Divisor k (RatFunc k)}
    (h00 : ∀ a : RatFunc k, algebraMap (RatFunc k) (BiquadF2 k s) a ∈
      TauCeti.riemannRochSpace (n • biquadD k s) ↔ a ∈ TauCeti.riemannRochSpace E00)
    (h10 : ∀ a : RatFunc k, algebraMap (RatFunc k) (BiquadF2 k s) a * biquadX1' k s ∈
      TauCeti.riemannRochSpace (n • biquadD k s) ↔ a ∈ TauCeti.riemannRochSpace E10)
    (h01 : ∀ a : RatFunc k, algebraMap (RatFunc k) (BiquadF2 k s) a * biquadX2 k s ∈
      TauCeti.riemannRochSpace (n • biquadD k s) ↔ a ∈ TauCeti.riemannRochSpace E01)
    (h11 : ∀ a : RatFunc k,
      algebraMap (RatFunc k) (BiquadF2 k s) a * (biquadX1' k s * biquadX2 k s) ∈
        TauCeti.riemannRochSpace (n • biquadD k s) ↔ a ∈ TauCeti.riemannRochSpace E11) :
    TauCeti.Divisor.dim (n • biquadD k s) =
      TauCeti.Divisor.dim E00 + TauCeti.Divisor.dim E10 +
        TauCeti.Divisor.dim E01 + TauCeti.Divisor.dim E11 := by
  have hK := TauCeti.IsFunctionField.ratFunc k
  let _ := TauCeti.finiteDimensional_riemannRochSpace hK E00
  let _ := TauCeti.finiteDimensional_riemannRochSpace hK E10
  let _ := TauCeti.finiteDimensional_riemannRochSpace hK E01
  let _ := TauCeti.finiteDimensional_riemannRochSpace hK E11
  obtain ⟨hb00, hb10, hb01, hb11⟩ := biquadBasis_apply k s
  let b := biquadBasis k s
  let e : TauCeti.riemannRochSpace (n • biquadD k s) ≃ₗ[k]
      (TauCeti.riemannRochSpace E00 × TauCeti.riemannRochSpace E10) ×
      (TauCeti.riemannRochSpace E01 × TauCeti.riemannRochSpace E11) :=
    { toFun := fun z ↦
        let hz := (biquad_mem_riemannRochSpace_iff k s n z.1).mp z.2
        ((⟨b.repr z.1 (0, 0), (h00 _).mp hz.1⟩,
          ⟨b.repr z.1 (1, 0), (h10 _).mp hz.2.1⟩),
         (⟨b.repr z.1 (0, 1), (h01 _).mp hz.2.2.1⟩,
          ⟨b.repr z.1 (1, 1), (h11 _).mp hz.2.2.2⟩))
      invFun := fun p ↦
        ⟨algebraMap (RatFunc k) (BiquadF2 k s) p.1.1.1 +
          algebraMap (RatFunc k) (BiquadF2 k s) p.1.2.1 * biquadX1' k s +
          algebraMap (RatFunc k) (BiquadF2 k s) p.2.1.1 * biquadX2 k s +
          algebraMap (RatFunc k) (BiquadF2 k s) p.2.2.1 * (biquadX1' k s * biquadX2 k s),
          add_mem (add_mem (add_mem ((h00 _).mpr p.1.1.2) ((h10 _).mpr p.1.2.2))
            ((h01 _).mpr p.2.1.2)) ((h11 _).mpr p.2.2.2)⟩
      map_add' := fun _ _ ↦ by ext <;> simp [map_add]
      map_smul' := fun c z ↦ by
        have hsmul : ∀ idx, b.repr (c • z.1) idx = c • b.repr z.1 idx := fun idx ↦ by
          have : c • z.1 = (algebraMap k (RatFunc k) c) • z.1 := by
            rw [Algebra.smul_def, Algebra.smul_def,
              IsScalarTower.algebraMap_apply k (RatFunc k) (BiquadF2 k s)]
          rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def]
        ext <;> simp [hsmul]
      left_inv := fun z ↦ by
        ext
        have h := b.sum_repr z.1
        rw [Fintype.sum_prod_type] at h
        simp only [Fin.sum_univ_two, b, hb00, hb10, hb01, hb11, Algebra.smul_def, mul_one] at h
        linear_combination h
      right_inv := fun p ↦ by
        have hrep : ∀ idx,
            b.repr (algebraMap (RatFunc k) (BiquadF2 k s) p.1.1.1 +
              algebraMap (RatFunc k) (BiquadF2 k s) p.1.2.1 * biquadX1' k s +
              algebraMap (RatFunc k) (BiquadF2 k s) p.2.1.1 * biquadX2 k s +
              algebraMap (RatFunc k) (BiquadF2 k s) p.2.2.1 * (biquadX1' k s * biquadX2 k s)) idx =
            match idx with
            | (0, 0) => p.1.1.1
            | (1, 0) => p.1.2.1
            | (0, 1) => p.2.1.1
            | (1, 1) => p.2.2.1 := by
          intro idx
          have heq : algebraMap (RatFunc k) (BiquadF2 k s) p.1.1.1 +
              algebraMap (RatFunc k) (BiquadF2 k s) p.1.2.1 * biquadX1' k s +
              algebraMap (RatFunc k) (BiquadF2 k s) p.2.1.1 * biquadX2 k s +
              algebraMap (RatFunc k) (BiquadF2 k s) p.2.2.1 * (biquadX1' k s * biquadX2 k s) =
              p.1.1.1 • b (0, 0) + p.1.2.1 • b (1, 0) +
              p.2.1.1 • b (0, 1) + p.2.2.1 • b (1, 1) := by
            simp [b, hb00, hb10, hb01, hb11, Algebra.smul_def]
          rw [heq]
          simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
            Finsupp.smul_apply, smul_eq_mul]
          rcases idx with ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> simp
        ext
        · exact hrep (0, 0)
        · exact hrep (1, 0)
        · exact hrep (0, 1)
        · exact hrep (1, 1) }
  rw [TauCeti.Divisor.dim_def, e.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod]
  simp only [← TauCeti.Divisor.dim_def]
  ring

private theorem biquadD_dim (s : ℕ) : TauCeti.Divisor.dim (biquadD k s) = 2 + 1 := by
  have h00 : ∀ a, algebraMap (RatFunc k) (BiquadF2 k s) a ∈
      TauCeti.riemannRochSpace (1 • biquadD k s) ↔
      a ∈ TauCeti.riemannRochSpace (0 : TauCeti.Divisor k (RatFunc k)) := fun a ↦ by
    simpa using biquad_monomial_mem_iff k (s := s) (n := 1) (i := 0) (j := 0)
      (by omega) (by omega) 0 (fun m ↦ by omega) a
  have h10 : ∀ a, algebraMap (RatFunc k) (BiquadF2 k s) a * biquadX1' k s ∈
      TauCeti.riemannRochSpace (1 • biquadD k s) ↔
      a ∈ TauCeti.riemannRochSpace (0 : TauCeti.Divisor k (RatFunc k)) := fun a ↦ by
    simpa using biquad_monomial_mem_iff k (s := s) (n := 1) (i := 1) (j := 0)
      (by omega) (by omega) 0 (fun m ↦ by omega) a
  have h01 : ∀ a, algebraMap (RatFunc k) (BiquadF2 k s) a * biquadX2 k s ∈
      TauCeti.riemannRochSpace (1 • biquadD k s) ↔
      a ∈ TauCeti.riemannRochSpace (0 : TauCeti.Divisor k (RatFunc k)) := fun a ↦ by
    simpa using biquad_monomial_mem_iff k (s := s) (n := 1) (i := 0) (j := 1)
      (by omega) (by omega) 0 (fun m ↦ by omega) a
  have h11 : ∀ a, algebraMap (RatFunc k) (BiquadF2 k s) a * (biquadX1' k s * biquadX2 k s) ∈
      TauCeti.riemannRochSpace (1 • biquadD k s) ↔
      a ∈ TauCeti.riemannRochSpace (-biquadZeroDiv k s 0) := fun a ↦ by
    simpa using biquad_monomial_mem_iff k (s := s) (n := 1) (i := 1) (j := 1)
      (by omega) (by omega) (-1) (fun m ↦ by omega) a
  have hdim0 : TauCeti.Divisor.dim (0 : TauCeti.Divisor k (RatFunc k)) = 1 := by
    rw [TauCeti.Divisor.dim_ratFunc, map_zero]; norm_num
  have hdimN : TauCeti.Divisor.dim (-biquadZeroDiv k s 0) = 0 := by
    rw [TauCeti.Divisor.dim_ratFunc, map_neg, biquadZeroDiv_degree]; omega
  rw [← one_nsmul (biquadD k s), biquad_dim_eq_sum k h00 h10 h01 h11, hdim0, hdimN]

private theorem biquadD_two_dim (s : ℕ) :
    TauCeti.Divisor.dim (biquadD k s + biquadD k s) =
      2 * khoslaDegree 2 s + 1 - khoslaGenus 2 s := by
  have h00 : ∀ a, algebraMap (RatFunc k) (BiquadF2 k s) a ∈
      TauCeti.riemannRochSpace (2 • biquadD k s) ↔
      a ∈ TauCeti.riemannRochSpace (biquadZeroDiv k s 0) := fun a ↦ by
    simpa using biquad_monomial_mem_iff k (s := s) (n := 2) (i := 0) (j := 0)
      (by omega) (by omega) 1 (fun m ↦ by omega) a
  have h10 : ∀ a, algebraMap (RatFunc k) (BiquadF2 k s) a * biquadX1' k s ∈
      TauCeti.riemannRochSpace (2 • biquadD k s) ↔
      a ∈ TauCeti.riemannRochSpace (0 : TauCeti.Divisor k (RatFunc k)) := fun a ↦ by
    simpa using biquad_monomial_mem_iff k (s := s) (n := 2) (i := 1) (j := 0)
      (by omega) (by omega) 0 (fun m ↦ by omega) a
  have h01 : ∀ a, algebraMap (RatFunc k) (BiquadF2 k s) a * biquadX2 k s ∈
      TauCeti.riemannRochSpace (2 • biquadD k s) ↔
      a ∈ TauCeti.riemannRochSpace (0 : TauCeti.Divisor k (RatFunc k)) := fun a ↦ by
    simpa using biquad_monomial_mem_iff k (s := s) (n := 2) (i := 0) (j := 1)
      (by omega) (by omega) 0 (fun m ↦ by omega) a
  have h11 : ∀ a, algebraMap (RatFunc k) (BiquadF2 k s) a * (biquadX1' k s * biquadX2 k s) ∈
      TauCeti.riemannRochSpace (2 • biquadD k s) ↔
      a ∈ TauCeti.riemannRochSpace (0 : TauCeti.Divisor k (RatFunc k)) := fun a ↦ by
    simpa using biquad_monomial_mem_iff k (s := s) (n := 2) (i := 1) (j := 1)
      (by omega) (by omega) 0 (fun m ↦ by omega) a
  have hdim0 : TauCeti.Divisor.dim (0 : TauCeti.Divisor k (RatFunc k)) = 1 := by
    rw [TauCeti.Divisor.dim_ratFunc, map_zero]; norm_num
  have hdimZ0 : TauCeti.Divisor.dim (biquadZeroDiv k s 0) = s + 2 := by
    rw [TauCeti.Divisor.dim_ratFunc, biquadZeroDiv_degree]; omega
  rw [← two_nsmul (biquadD k s), biquad_dim_eq_sum k h00 h10 h01 h11, hdimZ0, hdim0,
    khoslaDegree_def, khoslaGenus_def]
  omega

private theorem biquadD_quadric_rank {s : ℕ} (hs : 1 ≤ s) :
    min ((2 + 2).choose 2) (2 * khoslaDegree 2 s + 1 - khoslaGenus 2 s) ≤
      Module.finrank k (riemannRochMulSpan (TauCeti.riemannRochSpace (biquadD k s))) := by
  have hone0 :
      (1 : RatFunc k) ∈ TauCeti.riemannRochSpace (0 : TauCeti.Divisor k (RatFunc k)) := by
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord one_ne_zero]; intro P; simp
  have h1_mem : (1 : BiquadF2 k s) ∈ TauCeti.riemannRochSpace (biquadD k s) := by
    have h := biquad_monomial_mem_iff k (s := s) (n := 1) (i := 0) (j := 0)
      (by omega) (by omega) 0 (fun m ↦ by omega) 1
    simp only [map_one, pow_zero, mul_one, one_nsmul, zero_smul] at h
    exact h.mpr hone0
  have hx1_mem : biquadX1' k s ∈ TauCeti.riemannRochSpace (biquadD k s) := by
    have h := biquad_monomial_mem_iff k (s := s) (n := 1) (i := 1) (j := 0)
      (by omega) (by omega) 0 (fun m ↦ by omega) 1
    simp only [map_one, one_mul, pow_one, pow_zero, mul_one, one_nsmul, zero_smul] at h
    exact h.mpr hone0
  have hx2_mem : biquadX2 k s ∈ TauCeti.riemannRochSpace (biquadD k s) := by
    have h := biquad_monomial_mem_iff k (s := s) (n := 1) (i := 0) (j := 1)
      (by omega) (by omega) 0 (fun m ↦ by omega) 1
    simp only [map_one, one_mul, pow_one, pow_zero, one_nsmul, zero_smul] at h
    exact h.mpr hone0
  let v : Fin 6 → BiquadF2 k s :=
    ![1, algebraMap (RatFunc k) (BiquadF2 k s) (biquadRad1 k s),
      algebraMap (RatFunc k) (BiquadF2 k s) (biquadRad2 k s),
      biquadX1' k s, biquadX2 k s, biquadX1' k s * biquadX2 k s]
  have hv_mem :
      ∀ i : Fin 6, v i ∈ riemannRochMulSpan (TauCeti.riemannRochSpace (biquadD k s)) := by
    intro i; rw [riemannRochMulSpan_def]
    fin_cases i
    · exact Submodule.subset_span ⟨1, h1_mem, 1, h1_mem, (mul_one 1).symm⟩
    · exact Submodule.subset_span ⟨biquadX1' k s, hx1_mem, biquadX1' k s, hx1_mem,
        by rw [← sq, biquadX1'_sq]; rfl⟩
    · exact Submodule.subset_span ⟨biquadX2 k s, hx2_mem, biquadX2 k s, hx2_mem,
        by rw [← sq, biquadX2_sq_rat]; rfl⟩
    · exact Submodule.subset_span ⟨1, h1_mem, biquadX1' k s, hx1_mem, (one_mul _).symm⟩
    · exact Submodule.subset_span ⟨1, h1_mem, biquadX2 k s, hx2_mem, (one_mul _).symm⟩
    · exact Submodule.subset_span ⟨biquadX1' k s, hx1_mem, biquadX2 k s, hx2_mem, rfl⟩
  have hv_li : LinearIndependent k v := by
    obtain ⟨hb00, hb10, hb01, hb11⟩ := biquadBasis_apply k s
    let b := biquadBasis k s
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : (c 0 • (1 : BiquadF2 k s) +
        c 1 • algebraMap (RatFunc k) (BiquadF2 k s) (biquadRad1 k s) +
        c 2 • algebraMap (RatFunc k) (BiquadF2 k s) (biquadRad2 k s)) +
        c 3 • biquadX1' k s + c 4 • biquadX2 k s +
        c 5 • (biquadX1' k s * biquadX2 k s) = 0 := by
      simpa [Fin.sum_univ_six, v, add_assoc] using hc
    have hcomb :
        (algebraMap k (RatFunc k) (c 0) + algebraMap k (RatFunc k) (c 1) * biquadRad1 k s +
          algebraMap k (RatFunc k) (c 2) * biquadRad2 k s) • b (0, 0) +
        (algebraMap k (RatFunc k) (c 3)) • b (1, 0) +
        (algebraMap k (RatFunc k) (c 4)) • b (0, 1) +
        (algebraMap k (RatFunc k) (c 5)) • b (1, 1) = 0 := by
      simp only [b, hb00, hb10, hb01, hb11, Algebra.smul_def, mul_one, map_add, map_mul,
        ← IsScalarTower.algebraMap_apply k (RatFunc k) (BiquadF2 k s)]
      simpa [Algebra.smul_def] using hsum
    have hcoord := fun idx ↦ congrArg (fun z ↦ b.repr z idx) hcomb
    have h00 : algebraMap k (RatFunc k) (c 0) + algebraMap k (RatFunc k) (c 1) * biquadRad1 k s +
        algebraMap k (RatFunc k) (c 2) * biquadRad2 k s = 0 := by
      simpa [map_add, map_smul] using hcoord (0, 0)
    have hc3 : c 3 = 0 := (algebraMap k (RatFunc k)).injective (by
      simpa [map_add, map_smul] using hcoord (1, 0))
    have hc4 : c 4 = 0 := (algebraMap k (RatFunc k)).injective (by
      simpa [map_add, map_smul] using hcoord (0, 1))
    have hc5 : c 5 = 0 := (algebraMap k (RatFunc k)).injective (by
      simpa [map_add, map_smul] using hcoord (1, 1))
    have hpoly_rat : algebraMap k[X] (RatFunc k) (c 0 • biquadPoly k s 0 +
        c 1 • biquadPoly k s 1 + c 2 • biquadPoly k s 2) = 0 := by
      have hp0_ne := biquadRat_ne_zero k s 0
      have hmul := congrArg (· * biquadRat k s 0) h00
      simp only [zero_mul, add_mul, biquadRad1_def, biquadRad2_def, mul_div_assoc',
        div_mul_cancel₀ _ hp0_ne] at hmul
      simp only [map_add, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k)]
      simpa [biquadRat_def] using hmul
    have hpoly :
        c 0 • biquadPoly k s 0 + c 1 • biquadPoly k s 1 + c 2 • biquadPoly k s 2 = 0 :=
      (IsFractionRing.injective k[X] (RatFunc k)) (by simpa using hpoly_rat)
    have hli_poly := (Fintype.linearIndependent_iff.mp (biquadPoly_linearIndependent k hs))
      ![c 0, c 1, c 2] (by simpa [Fin.sum_univ_three, add_assoc] using hpoly)
    have hc0 : c 0 = 0 := hli_poly 0
    have hc1 : c 1 = 0 := hli_poly 1
    have hc2 : c 2 = 0 := hli_poly 2
    intro i; fin_cases i <;> assumption
  let _ := TauCeti.finiteDimensional_riemannRochSpace (biquadF2_isFunctionField k s)
    (biquadD k s + biquadD k s)
  have hspan_le : riemannRochMulSpan (TauCeti.riemannRochSpace (biquadD k s)) ≤
      TauCeti.riemannRochSpace (biquadD k s + biquadD k s) := by
    rw [riemannRochMulSpan_def, Submodule.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact TauCeti.mul_mem_riemannRochSpace_add hf hg
  have _ : FiniteDimensional k (riemannRochMulSpan (TauCeti.riemannRochSpace (biquadD k s))) :=
    Submodule.finiteDimensional_of_le hspan_le
  let w : Fin 6 → riemannRochMulSpan (TauCeti.riemannRochSpace (biquadD k s)) :=
    fun i ↦ ⟨v i, hv_mem i⟩
  have hw_li : LinearIndependent k w :=
    LinearIndependent.of_comp (riemannRochMulSpan _).subtype hv_li
  have h6 :
      6 ≤ Module.finrank k (riemannRochMulSpan (TauCeti.riemannRochSpace (biquadD k s))) := by
    simpa using hw_li.fintype_card_le_finrank
  have hmin : min ((2 + 2).choose 2) (2 * khoslaDegree 2 s + 1 - khoslaGenus 2 s) = 6 := by
    rw [khoslaDegree_def, khoslaGenus_def]
    have hch : (2 + 2).choose 2 = 6 := by decide
    rw [hch]; omega
  omega

end BiquadRiemannRoch

section BiquadMain

/-- **Khosla--Farkas maximal quadric rank at $r = 2$**: for every algebraically closed field `k`
of characteristic zero and every `s ≥ 1`, there exist a regular proper curve `C` of genus `3s`
and a divisor `D` of degree `2(s + 1)` with `ℓ(D) = 3`, `ℓ(2D) = s + 5`, and quadratic
multiplication rank `6 = min ((2 + 2).choose 2) (s + 5)`. -/
theorem khoslaFarkas_maximalQuadricRank_r_eq_two
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
        (D : TauCeti.Divisor k C.toScheme.functionField),
      C.toScheme.genus k = khoslaGenus 2 s ∧
      TauCeti.Divisor.degree D = (khoslaDegree 2 s : ℤ) ∧
      TauCeti.Divisor.dim D = 2 + 1 ∧
      TauCeti.Divisor.dim (D + D) = 2 * khoslaDegree 2 s + 1 - khoslaGenus 2 s ∧
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
        min ((2 + 2).choose 2) (2 * khoslaDegree 2 s + 1 - khoslaGenus 2 s) :=
  exists_regularProperCurve_of_functionField (biquadF2_isFunctionField k s) (biquadD k s)
    (biquadF2_genus k s) (biquadD_degree k s) (biquadD_dim k s) (biquadD_two_dim k s)
    (biquadD_quadric_rank k hs)

end BiquadMain

end AlgebraicGeometry
