module

public import PaperLib.Geometry.PseudoRiemannian.ConformalBase

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Liouville Conformal Classification, Ultrahyperbolic Invariance, and Inversion Witnesses

Koszul/Schouten conformal PDEs, Liouville's conformal classification theorem in $\mathbb{R}^{2,2}$
via the Dirac-projective cone embedding (`exists_isOPlusMinus33_dpcCone`), the global affine
pseudo-similarity corollary (`exists_affine_sim_of_isPseudoConformalOn_univ`), conformal invariance
of the 4D ultrahyperbolic Laplacian with weight $|\lambda|^{1/2}$
(`ultrahyperbolicLaplacian_conformal_weight`), and inversion/sharpness witnesses.

## Main declarations

- `PseudoEuclidean.conformal_koszul_sndFDeriv`, `PseudoEuclidean.conformal_hessian_scale`,
  `PseudoEuclidean.conformal_fderiv_mu_eq_zero`,
  `PseudoEuclidean.conformal_recip_factor_quadratic`,
  `PseudoEuclidean.exists_isOPlusMinus33_dpcCone`,
  `PseudoEuclidean.exists_affine_sim_of_isPseudoConformalOn_univ`
- `PseudoEuclidean.ultrahyperbolicLaplacian_sqrt_abs_eq_zero`,
  `PseudoEuclidean.ultrahyperbolicLaplacian_conformal_weight`,
  `PseudoEuclidean.ultrahyperbolicLaplacian_conformal_weight_eq_zero`
- `PseudoEuclidean.e42Inversion`, `PseudoEuclidean.contDiffOn_e42Inversion`,
  `PseudoEuclidean.isPseudoConformalOn_e42Inversion`,
  `PseudoEuclidean.not_exists_affine_e42Inversion`,
  `PseudoEuclidean.exists_ultrahyperbolicLaplacian_abs_weight_ne`
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix

namespace PseudoEuclidean

section Liouville

private noncomputable def christoffelVec {m : ℕ} (ε : Fin m → ℝ) (g a b : Fin m → ℝ) : Fin m → ℝ :=
  signedInner ε a b • g - signedInner ε g a • b - signedInner ε g b • a

private lemma christoffelVec_add_left {m : ℕ} (ε : Fin m → ℝ) (g₁ g₂ a b : Fin m → ℝ) :
    christoffelVec ε (g₁ + g₂) a b = christoffelVec ε g₁ a b + christoffelVec ε g₂ a b := by
  simp only [christoffelVec, signedInner_add_left, smul_add, add_smul]; abel

private lemma christoffelVec_smul_left {m : ℕ} (ε : Fin m → ℝ) (c : ℝ) (g a b : Fin m → ℝ) :
    christoffelVec ε (c • g) a b = c • christoffelVec ε g a b := by
  simp only [christoffelVec, signedInner_smul_left, smul_sub, smul_smul]
  rw [mul_comm (signedInner ε a b) c]

/-- Koszul identity for the second derivative of a `C²` pseudo-conformal map `f` on open `U`:
`ρ x • D²f(x)(u, w) = -(Dρ(x) w) • Df(x) u - (Dρ(x) u) • Df(x) w + ⟨u, w⟩_ε • Df(x)(∇_ε ρ(x))`. -/
theorem conformal_koszul_sndFDeriv {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hfC : ContDiffOn ℝ 2 f U) (hU : IsOpen U) (hf : IsPseudoConformalOn ε f U lam)
    {x : Fin m → ℝ} (hx : x ∈ U) (u w : Fin m → ℝ) :
    (Real.sqrt |lam x|)⁻¹ • fderiv ℝ (fderiv ℝ f) x u w =
      -(fderiv ℝ (fun y ↦ (Real.sqrt |lam y|)⁻¹) x w) • fderiv ℝ f x u -
        (fderiv ℝ (fun y ↦ (Real.sqrt |lam y|)⁻¹) x u) • fderiv ℝ f x w +
        signedInner ε u w • fderiv ℝ f x (pseudoGrad ε (fun y ↦ (Real.sqrt |lam y|)⁻¹) x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Subsingleton.elim u 0, Subsingleton.elim w 0]
  let ρ : (Fin m → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam hm hε hfC hU
  have hρx := (hρC.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hfx := hfC.contDiffAt (hU.mem_nhds hx)
  have hρpos : 0 < ρ x := inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hx)))
  have hs : ∀ a b, fderiv ℝ (fderiv ℝ f) x a b = fderiv ℝ (fderiv ℝ f) x b a :=
    (hfx.isSymmSndFDerivAt (by simp)).eq
  have hderiv : ∀ a b c : Fin m → ℝ,
      2 * ρ x * fderiv ℝ ρ x c * signedInner ε (fderiv ℝ f x a) (fderiv ℝ f x b) +
        ρ x ^ 2 * (signedInner ε (fderiv ℝ (fderiv ℝ f) x c a) (fderiv ℝ f x b) +
          signedInner ε (fderiv ℝ f x a) (fderiv ℝ (fderiv ℝ f) x c b)) = 0 := by
    intro a b c
    have hdρ2 : HasFDerivAt (fun y ↦ ρ y ^ 2) ((2 * ρ x) • fderiv ℝ ρ x) x :=
      (hρx.hasFDerivAt.pow 2).congr_fderiv
        (by ext v; dsimp only [ρ]; simp [nsmul_eq_mul, two_mul])
    have hprod := hdρ2.mul (hasFDerivAt_signedInner ε (hfx.hasFDerivAt_fderiv_apply le_rfl a)
      (hfx.hasFDerivAt_fderiv_apply le_rfl b))
    have hc : HasFDerivAt (fun y ↦ ρ y ^ 2 * signedInner ε (fderiv ℝ f y a) (fderiv ℝ f y b))
        (0 : (Fin m → ℝ) →L[ℝ] ℝ) x := by
      refine (hasFDerivAt_const (ρ x ^ 2 * lam x * signedInner ε a b) x).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx, hf.sign_lam_eventuallyEq hm hε hfC hU hx] with y hy hsy
      rw [hf.signedInner_fderiv hy a b, ← mul_assoc, hsy, mul_assoc]
    have hu := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L c) (hprod.unique hc)
    simp only [add_apply, smul_apply, smul_eq_mul, signedInnerPairCLM_apply,
      ContinuousLinearMap.flip_apply, zero_apply] at hu; linarith
  set X := ρ x • fderiv ℝ (fderiv ℝ f) x u w -
    (-(fderiv ℝ ρ x w) • fderiv ℝ f x u - (fderiv ℝ ρ x u) • fderiv ℝ f x w +
      signedInner ε u w • fderiv ℝ f x (pseudoGrad ε ρ x))
  refine sub_eq_zero.mp (eq_zero_of_forall_signedInner hε fun v ↦ ?_)
  obtain ⟨z, rfl⟩ := hf.surjective_fderiv hε hx v
  have Eu := hderiv w z u; have Ev := hderiv u z w; have Ez := hderiv u w z
  rw [hs w u] at Ev; rw [hs z u, hs z w] at Ez
  rw [signedInner_comm ε (fderiv ℝ (fderiv ℝ f) x u z) (fderiv ℝ f x w)] at Ez
  have hpg : fderiv ℝ ρ x z * signedInner ε (fderiv ℝ f x u) (fderiv ℝ f x w) =
      signedInner ε u w * signedInner ε (fderiv ℝ f x (pseudoGrad ε ρ x)) (fderiv ℝ f x z) := by
    rw [hf.signedInner_fderiv hx u w, hf.signedInner_fderiv hx (pseudoGrad ε ρ x) z,
      signedInner_pseudoGrad_left hε ρ x z]; ring
  have hrew : signedInner ε X (fderiv ℝ f x z) =
      ρ x * signedInner ε (fderiv ℝ (fderiv ℝ f) x u w) (fderiv ℝ f x z) +
        fderiv ℝ ρ x w * signedInner ε (fderiv ℝ f x u) (fderiv ℝ f x z) +
        fderiv ℝ ρ x u * signedInner ε (fderiv ℝ f x w) (fderiv ℝ f x z) -
        signedInner ε u w * signedInner ε (fderiv ℝ f x (pseudoGrad ε ρ x)) (fderiv ℝ f x z) := by
    simp only [X, signedInner_sub_left, signedInner_add_left, signedInner_smul_left]; ring
  have h2ρ : 2 * ρ x * signedInner ε X (fderiv ℝ f x z) = 0 := by
    rw [hrew]; linear_combination Eu + Ev - Ez + 2 * ρ x * hpg
  exact (mul_eq_zero.mp h2ρ).resolve_left (by positivity)

private lemma hasFDerivAt_christoffelVec {m : ℕ} (ε : Fin m → ℝ)
    {g : (Fin m → ℝ) → (Fin m → ℝ)} {G : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {x : Fin m → ℝ} (hg : HasFDerivAt g G x) (u v : Fin m → ℝ) :
    HasFDerivAt (fun y ↦ christoffelVec ε (g y) u v)
      (ContinuousLinearMap.mk
        { toFun := fun w ↦ christoffelVec ε (G w) u v
          map_add' := fun _ _ ↦ by rw [map_add, christoffelVec_add_left]
          map_smul' := fun _ _ ↦ by rw [map_smul, christoffelVec_smul_left, RingHom.id_apply] }
        (by change Continuous (fun w ↦ christoffelVec ε (G w) u v)
            simp only [christoffelVec, signedInner_apply]; fun_prop)) x := by
  have h1 := hg.const_smul (signedInner ε u v)
  have h2 := (hasFDerivAt_signedInner ε hg (hasFDerivAt_const u x)).smul_const v
  have h3 := (hasFDerivAt_signedInner ε hg (hasFDerivAt_const v x)).smul_const u
  refine ((h1.sub h2).sub h3).congr_fderiv ?_; ext w i
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, signedInnerPairCLM_apply,
    zero_apply, signedInner_zero_right, add_zero, christoffelVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]

private lemma signedInner_christoffelVec_sub {m : ℕ} (ε : Fin m → ℝ)
    (G : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (g u v w z : Fin m → ℝ) (p : ℝ)
    (hG : signedInner ε (G w) u = signedInner ε (G u) w) :
    signedInner ε ((christoffelVec ε g w (christoffelVec ε g u v) +
        p • christoffelVec ε (G w) u v - signedInner ε g w • christoffelVec ε g u v) -
      (christoffelVec ε g u (christoffelVec ε g w v) +
        p • christoffelVec ε (G u) w v - signedInner ε g u • christoffelVec ε g w v)) z =
      signedInner ε u v *
          (p * signedInner ε (G w) z - (signedNormSq ε g / 2) * signedInner ε w z) -
        signedInner ε w v *
          (p * signedInner ε (G u) z - (signedNormSq ε g / 2) * signedInner ε u z) -
        (p * signedInner ε (G w) v - (signedNormSq ε g / 2) * signedInner ε w v) *
          signedInner ε u z +
        (p * signedInner ε (G u) v - (signedNormSq ε g / 2) * signedInner ε u v) *
          signedInner ε w z := by
  simp only [christoffelVec, signedInner_sub_left, signedInner_add_left, signedInner_sub_right,
    signedInner_smul_left, signedInner_smul_right, signedNormSq_def,
    signedInner_comm ε w u, signedInner_comm ε w v, signedInner_comm ε w z,
    signedInner_comm ε u v, signedInner_comm ε u z, signedInner_comm ε v z,
    signedInner_comm ε g w, signedInner_comm ε g u, signedInner_comm ε g v,
    signedInner_comm ε g z, hG]; ring

private lemma conformal_christoffel_comm {m : ℕ} (hm : 0 < m) {ε : Fin m → ℝ}
    (hε : IsCausalSignVec ε) {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)}
    {lam : (Fin m → ℝ) → ℝ} (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U)
    (hf : IsPseudoConformalOn ε f U lam) {x : Fin m → ℝ} (hx : x ∈ U) (w u v : Fin m → ℝ) :
    let ρ : (Fin m → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
    let g := pseudoGrad ε ρ; let G := fderiv ℝ g x
    christoffelVec ε (g x) w (christoffelVec ε (g x) u v) +
        ρ x • christoffelVec ε (G w) u v - signedInner ε (g x) w • christoffelVec ε (g x) u v =
      christoffelVec ε (g x) u (christoffelVec ε (g x) w v) +
        ρ x • christoffelVec ε (G u) w v - signedInner ε (g x) u • christoffelVec ε (g x) w v := by
  intro ρ g G
  have hfx := hfC.contDiffAt (hU.mem_nhds hx)
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam hm hε hfC hU
  have hgC := contDiffOn_pseudoGrad ε hρC hU
  have hρx := ((hρC.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hgx := ((hgC.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : ∀ y ∈ U, ∀ a b, ρ y • fderiv ℝ (fderiv ℝ f) y a b =
      fderiv ℝ f y (christoffelVec ε (g y) a b) := fun y hy a b ↦ by
    have hk := conformal_koszul_sndFDeriv hε (hfC.of_le (by norm_num)) hU hf hy a b
    rw [hk, christoffelVec, map_sub, map_sub, map_smul, map_smul, map_smul,
      signedInner_pseudoGrad_left hε ρ y a, signedInner_pseudoGrad_left hε ρ y b]
    simp only [neg_smul]; abel
  have hD : ∀ w₀ u₀ v₀, (ρ x * ρ x) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x w₀ u₀ v₀ =
      fderiv ℝ f x (christoffelVec ε (g x) w₀ (christoffelVec ε (g x) u₀ v₀) +
        ρ x • christoffelVec ε (G w₀) u₀ v₀ -
        signedInner ε (g x) w₀ • christoffelVec ε (g x) u₀ v₀) := by
    intro w₀ u₀ v₀
    have hΦ := (hρx.smul (((hfx.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl
      |>.clm_apply (hasFDerivAt_const u₀ x)).clm_apply (hasFDerivAt_const v₀ x))).sub
      ((hfx.hasFDerivAt_fderiv (by norm_num)).clm_apply (hasFDerivAt_christoffelVec ε hgx u₀ v₀))
    have hc : HasFDerivAt (fun y ↦ ρ y • fderiv ℝ (fderiv ℝ f) y u₀ v₀ -
        fderiv ℝ f y (christoffelVec ε (g y) u₀ v₀)) (0 : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) x :=
      (hasFDerivAt_const (0 : Fin m → ℝ) x).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ sub_eq_zero.mpr (h2 y hy u₀ v₀))
    have huniq := congrArg (fun L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) ↦ L w₀) (hΦ.unique hc)
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.smulRight_apply, zero_apply, map_zero, zero_add] at huniq
    have h3 : fderiv ℝ ρ x w₀ • fderiv ℝ (fderiv ℝ f) x u₀ v₀ +
        ρ x • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x w₀ u₀ v₀ =
        fderiv ℝ (fderiv ℝ f) x w₀ (christoffelVec ε (g x) u₀ v₀) +
          fderiv ℝ f x (christoffelVec ε (G w₀) u₀ v₀) := by
      dsimp only [ρ, g, G] at huniq ⊢
      linear_combination (norm := module) huniq
    rw [(signedInner_pseudoGrad_left hε ρ x w₀).symm] at h3
    have h2a := h2 x hx u₀ v₀; have h2b := h2 x hx w₀ (christoffelVec ε (g x) u₀ v₀)
    simp only [map_add, map_sub, map_smul]
    linear_combination (norm := module) ρ x • h3 - signedInner ε (g x) w₀ • h2a + h2b
  have hD3 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x w u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v :=
    congrArg (fun L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) ↦ L v)
      (((hfx.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq w u)
  apply hf.injective_fderiv hε hx; rw [← hD w u v, ← hD u w v, hD3]

private lemma bilin_eq_zero_of_kulkarni_zero {m : ℕ} (hm : 3 ≤ m) {ε : Fin m → ℝ}
    (hε : IsCausalSignVec ε) (B : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ)
    (hB0 : ∀ a b c d : Fin m → ℝ,
      signedInner ε a b * B c d - signedInner ε c b * B a d -
        B c b * signedInner ε a d + B a b * signedInner ε c d = 0)
    (u w : Fin m → ℝ) : B u w = 0 := by
  have hexp : ∀ v : Fin m → ℝ, v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := fun v ↦ by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hsum1 : ∀ a b : Fin m → ℝ,
      (∑ i : Fin m, ε i * signedInner ε (Pi.single i 1) b * B a (Pi.single i 1)) = B a b := by
    intro a b; conv_rhs => rw [hexp b, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, signedInner_single_left]
    have hmul : ε i * (ε i * b i) * B a (Pi.single i 1) =
        (ε i * ε i) * (b i * B a (Pi.single i 1)) := by ring
    rw [hmul, hε.mul_self i, one_mul]
  have hsum2 : ∀ a b : Fin m → ℝ,
      (∑ i : Fin m, ε i * B (Pi.single i 1) b * signedInner ε a (Pi.single i 1)) = B a b := by
    intro a b; conv_rhs => rw [hexp a, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, signedInner_single_right]
    have hmul : ε i * B (Pi.single i 1) b * (ε i * a i) =
        (ε i * ε i) * (a i * B (Pi.single i 1) b) := by ring
    rw [hmul, hε.mul_self i, one_mul]
  let trB : ℝ := ∑ i : Fin m, ε i * B (Pi.single i 1) (Pi.single i 1)
  have hdim : (∑ i : Fin m, ε i * signedInner ε (Pi.single i 1) (Pi.single i 1)) = (m : ℝ) := by
    simp only [signedInner_pi_single, ite_true]
    trans ∑ _i : Fin m, (1 : ℝ); · exact Finset.sum_congr rfl fun i _ ↦ hε.mul_self i
    · simp
  have htrace : ∀ a b : Fin m → ℝ, ((m : ℝ) - 2) * B a b + trB * signedInner ε a b = 0 := by
    intro a b
    have hs : (∑ i : Fin m, ε i * (signedInner ε a b * B (Pi.single i 1) (Pi.single i 1) -
        signedInner ε (Pi.single i 1) b * B a (Pi.single i 1) -
        B (Pi.single i 1) b * signedInner ε a (Pi.single i 1) +
        B a b * signedInner ε (Pi.single i 1) (Pi.single i 1))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hB0 a b (Pi.single i 1) (Pi.single i 1), mul_zero]
    have hsp : (∑ i : Fin m, ε i * (signedInner ε a b * B (Pi.single i 1) (Pi.single i 1) -
        signedInner ε (Pi.single i 1) b * B a (Pi.single i 1) -
        B (Pi.single i 1) b * signedInner ε a (Pi.single i 1) +
        B a b * signedInner ε (Pi.single i 1) (Pi.single i 1))) =
        signedInner ε a b * trB -
          (∑ i : Fin m, ε i * signedInner ε (Pi.single i 1) b * B a (Pi.single i 1)) -
          (∑ i : Fin m, ε i * B (Pi.single i 1) b * signedInner ε a (Pi.single i 1)) +
          B a b * ∑ i : Fin m, ε i * signedInner ε (Pi.single i 1) (Pi.single i 1) := by
      have hs1 : ∑ i : Fin m, ε i * (signedInner ε (Pi.single i 1) b * B a (Pi.single i 1)) =
          ∑ i : Fin m, ε i * signedInner ε (Pi.single i 1) b * B a (Pi.single i 1) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have hs2 : ∑ i : Fin m, ε i * (B (Pi.single i 1) b * signedInner ε a (Pi.single i 1)) =
          ∑ i : Fin m, ε i * B (Pi.single i 1) b * signedInner ε a (Pi.single i 1) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have hs3 : ∑ i : Fin m, ε i * (signedInner ε a b * B (Pi.single i 1) (Pi.single i 1)) =
          signedInner ε a b * trB := by
        dsimp only [trB]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hs4 : ∑ i : Fin m, ε i * (B a b * signedInner ε (Pi.single i 1) (Pi.single i 1)) =
          B a b * ∑ i : Fin m, ε i * signedInner ε (Pi.single i 1) (Pi.single i 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hs1, hs2, hs3, hs4]
    rw [hs] at hsp; rw [hsum1 a b, hsum2 a b, hdim] at hsp; linarith
  have htrB0 : trB = 0 := by
    have hs : (∑ j : Fin m, ε j * (((m : ℝ) - 2) * B (Pi.single j 1) (Pi.single j 1) +
        trB * signedInner ε (Pi.single j 1) (Pi.single j 1))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [htrace (Pi.single j 1) (Pi.single j 1), mul_zero]
    have hsp : (∑ j : Fin m, ε j * (((m : ℝ) - 2) * B (Pi.single j 1) (Pi.single j 1) +
        trB * signedInner ε (Pi.single j 1) (Pi.single j 1))) =
        ((m : ℝ) - 2) * trB + trB * (m : ℝ) := by
      rw [← hdim]; simp only [mul_add, Finset.sum_add_distrib, trB, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring
    rw [hs] at hsp; have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have htr := htrace u w; rw [htrB0, zero_mul, add_zero] at htr
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact (mul_eq_zero.mp htr).resolve_left (by linarith)

/-- Schouten/Hessian equation for `ρ x = (√|lam x|)⁻¹` when `3 ≤ m`:
`D²ρ(x)(u, w) = μ(x) ⟨u, w⟩_ε` where `2 ρ(x) μ(x) = ⟨∇_ε ρ(x), ∇_ε ρ(x)⟩_ε`. -/
theorem conformal_hessian_scale {m : ℕ} (hm : 3 ≤ m) {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U) (hf : IsPseudoConformalOn ε f U lam)
    {x : Fin m → ℝ} (hx : x ∈ U) (u w : Fin m → ℝ) :
    let ρ : (Fin m → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
    let μ : (Fin m → ℝ) → ℝ := fun y ↦ signedNormSq ε (pseudoGrad ε ρ y) / (2 * ρ y)
    fderiv ℝ (fderiv ℝ ρ) x u w = μ x * signedInner ε u w ∧
      2 * ρ x * μ x = signedNormSq ε (pseudoGrad ε ρ x) := by
  intro ρ μ
  have hm0 : 0 < m := by omega
  have hρpos : 0 < ρ x := inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hx)))
  refine ⟨?_, mul_div_cancel₀ _ (by positivity)⟩
  have hρat := (hf.contDiffOn_inv_sqrt_abs_lam hm0 hε hfC hU).contDiffAt (hU.mem_nhds hx)
  let g := pseudoGrad ε ρ; let G := fderiv ℝ g x
  have hGs : ∀ a b, signedInner ε (G a) b = signedInner ε (G b) a := fun a b ↦ by
    rw [signedInner_fderiv_pseudoGrad hε hρat, signedInner_fderiv_pseudoGrad hε hρat]
    exact (hρat.isSymmSndFDerivAt (by simp)).eq a b
  let B : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ :=
    ρ x • fderiv ℝ (fderiv ℝ ρ) x - (signedNormSq ε (g x) / 2) •
      (∑ i : Fin m, ε i • ((ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)))
  have hBval : ∀ a b, B a b = ρ x * fderiv ℝ (fderiv ℝ ρ) x a b -
      (signedNormSq ε (g x) / 2) * signedInner ε a b := fun a b ↦ by
    simp [B, signedInner_apply, mul_assoc]
  have hB0 : ∀ a b c d : Fin m → ℝ,
      signedInner ε a b * B c d - signedInner ε c b * B a d -
        B c b * signedInner ε a d + B a b * signedInner ε c d = 0 := fun a b c d ↦ by
    have hpair := congrArg (fun q ↦ signedInner ε q d)
      (sub_eq_zero.mpr (conformal_christoffel_comm hm0 hε hfC hU hf hx c a b))
    rw [signedInner_zero_left, signedInner_christoffelVec_sub ε G (g x) a b c d (ρ x) (hGs c a)]
      at hpair
    have hBeq : ∀ p q, B p q = ρ x * signedInner ε (G p) q -
        (signedNormSq ε (g x) / 2) * signedInner ε p q := fun p q ↦ by
      rw [hBval p q, signedInner_fderiv_pseudoGrad hε hρat]
    rw [hBeq c d, hBeq a d, hBeq c b, hBeq a b]; exact hpair
  have hBuw := bilin_eq_zero_of_kulkarni_zero hm hε B hB0 u w
  rw [hBval u w, sub_eq_zero] at hBuw
  have hρne : ρ x ≠ 0 := hρpos.ne'
  rw [← mul_right_inj' hρne]
  calc
    ρ x * fderiv ℝ (fderiv ℝ ρ) x u w = signedNormSq ε (g x) / 2 * signedInner ε u w := hBuw
    _ = ρ x * (μ x * signedInner ε u w) := by dsimp only [μ, g]; field_simp [hρne]

/-- In dimension `3 ≤ m`, the Hessian eigenvalue `μ` of `ρ` has vanishing derivative on `U`. -/
theorem conformal_fderiv_mu_eq_zero {m : ℕ} (hm : 3 ≤ m) {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U) (hf : IsPseudoConformalOn ε f U lam)
    {x : Fin m → ℝ} (hx : x ∈ U) :
    fderiv ℝ (fun y ↦ signedNormSq ε (pseudoGrad ε (fun z ↦ (Real.sqrt |lam z|)⁻¹) y) /
      (2 * (Real.sqrt |lam y|)⁻¹)) x = 0 := by
  have hm0 : 0 < m := by omega
  let ρ : (Fin m → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
  let g := pseudoGrad ε ρ; let μ : (Fin m → ℝ) → ℝ := fun y ↦ signedNormSq ε (g y) / (2 * ρ y)
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam hm0 hε hfC hU
  have hgC := contDiffOn_pseudoGrad ε hρC hU
  have hρpos : ∀ y ∈ U, 0 < ρ y := fun y hy ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hy)))
  have hρat := hρC.contDiffAt (hU.mem_nhds hx)
  have hμC : ContDiffOn ℝ 1 μ U :=
    (contDiffOn_signedInner ε hgC hgC).div
      (contDiffOn_const.mul (hρC.of_le (by norm_num)))
      fun y hy ↦ mul_ne_zero two_ne_zero (hρpos y hy).ne'
  have hμdiff : DifferentiableAt ℝ μ x :=
    (hμC.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hLHS : HasFDerivAt (fun y ↦ 2 * ρ y * μ y)
      ((2 * μ x) • fderiv ℝ ρ x + (2 * ρ x) • fderiv ℝ μ x) x := by
    refine (((hρat.differentiableAt (by norm_num)).hasFDerivAt.const_mul (2 : ℝ)).mul
      hμdiff.hasFDerivAt).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hRHS := hasFDerivAt_signedNormSq ε
    ((hgC.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hev : (fun y ↦ 2 * ρ y * μ y) =ᶠ[𝓝 x] (fun y ↦ signedNormSq ε (g y)) :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy ↦
      mul_div_cancel₀ _ (by have := hρpos y hy; positivity)
  have huniq := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
  ext v
  have hv := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L v) huniq
  simp only [add_apply, smul_apply, smul_eq_mul, signedInnerPairCLM_apply] at hv
  rw [fderiv_pseudoGrad_eq_smul_of_hessian hε hρat
      (fun u w ↦ (conformal_hessian_scale hm hε hfC hU hf hx u w).1) v,
    signedInner_smul_left, signedInner_smul_right, signedInner_pseudoGrad_left hε ρ x v,
    signedInner_pseudoGrad_right hε ρ x v] at hv
  exact (mul_eq_zero.mp (by linarith : 2 * ρ x * fderiv ℝ μ x v = 0)).resolve_left
    (by have := hρpos x hx; positivity)

/-- Quadratic form of the reciprocal conformal factor on preconnected open `U` (`3 ≤ m`):
`ρ(x) = (c/2) ⟨x, x⟩_ε + ⟨a, x⟩_ε + b` with `⟨a, a⟩_ε = 2 b c`. -/
theorem conformal_recip_factor_quadratic {m : ℕ} (hm : 3 ≤ m) {ε : Fin m → ℝ}
    (hε : IsCausalSignVec ε) {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)}
    {lam : (Fin m → ℝ) → ℝ} (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U)
    (hUp : IsPreconnected U) (hf : IsPseudoConformalOn ε f U lam) :
    ∃ (c b : ℝ) (a : Fin m → ℝ), signedNormSq ε a = 2 * b * c ∧
      ∀ x ∈ U, (Real.sqrt |lam x|)⁻¹ = (c / 2) * signedNormSq ε x + signedInner ε a x + b := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, 0, by simp, fun _ hx ↦ absurd hx (Set.notMem_empty _)⟩
  have hm0 : 0 < m := by omega
  let ρ : (Fin m → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
  let g := pseudoGrad ε ρ; let μ : (Fin m → ℝ) → ℝ := fun y ↦ signedNormSq ε (g y) / (2 * ρ y)
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam hm0 hε hfC hU
  have hgC := contDiffOn_pseudoGrad ε hρC hU
  have hρpos : ∀ y ∈ U, 0 < ρ y := fun y hy ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hy)))
  have hμdiff : DifferentiableOn ℝ μ U :=
    ((contDiffOn_signedInner ε hgC hgC).div
      (contDiffOn_const.mul (hρC.of_le (by norm_num)))
      fun y hy ↦ mul_ne_zero two_ne_zero (hρpos y hy).ne').differentiableOn one_ne_zero
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_fderiv_eq_zero hUp hμdiff
    fun y hy ↦ conformal_fderiv_mu_eq_zero hm hε hfC hU hf hy
  have hgderiv : Set.EqOn (fderiv ℝ g) (fderiv ℝ fun y : Fin m → ℝ ↦ c • y) U := fun y hy ↦ by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hμy : signedNormSq ε (pseudoGrad ε (fun z ↦ (Real.sqrt |lam z|)⁻¹) y) /
        (2 * (Real.sqrt |lam y|)⁻¹) = c := hc y hy
    rw [fderiv_pseudoGrad_eq_smul_of_hessian hε (hρC.contDiffAt (hU.mem_nhds hy))
      (fun u w ↦ (conformal_hessian_scale hm hε hfC hU hf hy u w).1) v]
    dsimp only
    rw [hμy, show (fun y : Fin m → ℝ ↦ c • y) = c • id from rfl,
      ((hasFDerivAt_id y).const_smul c).fderiv]
    rfl
  obtain ⟨a, ha⟩ := hU.exists_eq_add_of_fderiv_eq hUp (hgC.differentiableOn one_ne_zero)
    ((differentiable_id.const_smul c).differentiableOn) hgderiv
  let q : (Fin m → ℝ) → ℝ := fun y ↦ (c / 2) * signedNormSq ε y + signedInner ε a y
  have hq : ∀ y, HasFDerivAt q (signedInnerPairCLM ε 0 (c • y + a)
      (ContinuousLinearMap.id ℝ (Fin m → ℝ)) 0) y := fun y ↦ by
    refine (((hasFDerivAt_signedNormSq ε (hasFDerivAt_id y)).const_mul (c / 2)).add
      (hasFDerivAt_signedInner ε (hasFDerivAt_const a y) (hasFDerivAt_id y))).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, signedInnerPairCLM_apply,
      ContinuousLinearMap.id_apply, zero_apply, signedInner_zero_left, add_zero,
      signedInner_zero_right, zero_add, signedInner_add_right, signedInner_smul_right,
      signedInner_comm ε v y, signedInner_comm ε v a, id_eq]
    ring
  have hρq : Set.EqOn (fderiv ℝ ρ) (fderiv ℝ q) U := fun y hy ↦ by
    ext v
    have hay : g y = c • y + a := ha hy
    rw [(hq y).fderiv, signedInnerPairCLM_apply, ContinuousLinearMap.id_apply, zero_apply,
      signedInner_zero_left, add_zero, signedInner_comm ε v (c • y + a), ← hay,
      signedInner_pseudoGrad_left hε ρ y v]
  obtain ⟨b, hb⟩ := hU.exists_eq_add_of_fderiv_eq hUp (hρC.differentiableOn (by norm_num))
    (fun y _ ↦ (hq y).differentiableAt.differentiableWithinAt) hρq
  refine ⟨c, b, a, ?_, fun y hy ↦ hb hy⟩
  have h0 := (conformal_hessian_scale hm hε hfC hU hf hx₀ 0 0).2
  change 2 * ρ x₀ * μ x₀ = signedNormSq ε (g x₀) at h0
  have hx₀' : ρ x₀ = q x₀ + b := hb hx₀
  have hgx₀ : g x₀ = c • x₀ + a := ha hx₀
  have hLHS : 2 * ρ x₀ * μ x₀ =
      c ^ 2 * signedNormSq ε x₀ + 2 * c * signedInner ε a x₀ + 2 * b * c := by
    rw [hc x₀ hx₀, hx₀']; simp only [q]; ring
  have hRHS : signedNormSq ε (g x₀) =
      c ^ 2 * signedNormSq ε x₀ + 2 * c * signedInner ε a x₀ + signedNormSq ε a := by
    rw [hgx₀, signedNormSq_add, signedNormSq_smul, signedInner_smul_left,
      signedInner_comm ε x₀ a]; ring
  linarith

private lemma fderiv_dpcLift_apply {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {U : Set (Fin 4 → ℝ)}
    {lam : (Fin 4 → ℝ) → ℝ} (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U)
    (hf : IsPseudoConformalOn e42Sign f U lam) {y : Fin 4 → ℝ} (hy : y ∈ U) (u : Fin 4 → ℝ) :
    let ρ : (Fin 4 → ℝ) → ℝ := fun z ↦ (Real.sqrt |lam z|)⁻¹
    fderiv ℝ (fun z ↦ ρ z • dpcCone (f z)) y u =
      fderiv ℝ ρ y u • dpcCone (f y) + ρ y • fderiv ℝ dpcCone (f y) (fderiv ℝ f y u) := by
  intro ρ
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam (by decide) isCausalSignVec_e42Sign hfC hU
  have hρy := ((hρC.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hcomp := ((contDiff_dpcCone (n := 1)).contDiffAt (x := f y)
    |>.differentiableAt one_ne_zero).hasFDerivAt.comp y (hf.differentiableAt hy).hasFDerivAt
  have hsm := (hρy.smul hcomp).fderiv
  dsimp only [ρ] at hsm ⊢
  change fderiv ℝ (fun z ↦ (Real.sqrt |lam z|)⁻¹ • dpcCone (f z)) y = _ at hsm
  simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, Function.comp_apply, smul_eq_mul, add_comm] using
    congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] (Fin 6 → ℝ) ↦ L u) hsm

private lemma conformal_dpcCone_second_deriv {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {U : Set (Fin 4 → ℝ)} {lam : (Fin 4 → ℝ) → ℝ} (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U)
    (hUp : IsPreconnected U) (hf : IsPseudoConformalOn e42Sign f U lam) (s : ℝ)
    (hs : ∀ y ∈ U, (Real.sqrt |lam y|)⁻¹ ^ 2 * lam y = s) :
    ∃ W : Fin 6 → ℝ, ∀ y ∈ U, ∀ u w : Fin 4 → ℝ,
      fderiv ℝ (fderiv ℝ fun z ↦ (Real.sqrt |lam z|)⁻¹ • dpcCone (f z)) y u w =
        e42Inner u w • W := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨_, _⟩
  · exact ⟨0, fun _ hy ↦ absurd hy (Set.notMem_empty _)⟩
  let ρ : (Fin 4 → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
  let g := pseudoGrad e42Sign ρ; let Y : (Fin 4 → ℝ) → (Fin 6 → ℝ) := fun y ↦ ρ y • dpcCone (f y)
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam (by decide) isCausalSignVec_e42Sign hfC hU
  have hgC := contDiffOn_pseudoGrad e42Sign hρC hU
  have hρpos : ∀ y ∈ U, 0 < ρ y := fun y hy ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hy)))
  let μ : (Fin 4 → ℝ) → ℝ := fun y ↦ signedNormSq e42Sign (g y) / (2 * ρ y)
  have hμdiff : DifferentiableOn ℝ μ U :=
    ((contDiffOn_signedInner e42Sign hgC hgC).div
      (contDiffOn_const.mul (hρC.of_le (by norm_num)))
      fun y hy ↦ mul_ne_zero two_ne_zero (hρpos y hy).ne').differentiableOn one_ne_zero
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_fderiv_eq_zero hUp hμdiff fun y hy ↦
    conformal_fderiv_mu_eq_zero (by decide) isCausalSignVec_e42Sign hfC hU hf hy
  have hYC : ContDiffOn ℝ 2 Y U :=
    hρC.smul (contDiff_dpcCone.contDiffOn.comp (hfC.of_le (by norm_num)) (Set.mapsTo_univ _ _))
  let e_inf : Fin 6 → ℝ := ![-1, 0, 0, 0, 0, 1]
  let Z : (Fin 4 → ℝ) → (Fin 6 → ℝ) := fun y ↦
    c • dpcCone (f y) + fderiv ℝ dpcCone (f y) (fderiv ℝ f y (g y)) + (s * (ρ y)⁻¹) • e_inf
  have hZ_hess : ∀ y ∈ U, ∀ u w : Fin 4 → ℝ, fderiv ℝ (fderiv ℝ Y) y u w = e42Inner u w • Z y := by
    intro y hy u w
    have hYat := hYC.contDiffAt (hU.mem_nhds hy); have hfat := hfC.contDiffAt (hU.mem_nhds hy)
    have hρat := hρC.contDiffAt (hU.mem_nhds hy)
    have hfdpcat : ContDiffAt ℝ 2 dpcCone (f y) := contDiff_dpcCone.contDiffAt
    have hfdiff := hfat.differentiableAt (by norm_num)
    have hρdiff := hρat.differentiableAt (by norm_num)
    have hDρat := hρat.hasFDerivAt_fderiv_apply le_rfl u
    have hdcat := (hfdpcat.differentiableAt (by norm_num)).hasFDerivAt.comp y hfdiff.hasFDerivAt
    have hDdc_f :=
      ((hfdpcat.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp
        y hfdiff.hasFDerivAt
    have hDfu := hfat.hasFDerivAt_fderiv_apply (by norm_num) u
    have hev : (fun z ↦ fderiv ℝ Y z u) =ᶠ[𝓝 y]
        fun z ↦ fderiv ℝ ρ z u • dpcCone (f z) + ρ z • fderiv ℝ dpcCone (f z) (fderiv ℝ f z u) :=
      eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ fderiv_dpcLift_apply hfC hU hf hz u
    have hRHS : HasFDerivAt
        (fun z ↦ fderiv ℝ ρ z u • dpcCone (f z) + ρ z • fderiv ℝ dpcCone (f z) (fderiv ℝ f z u))
        _ y :=
      (hDρat.smul hdcat).add (hρdiff.hasFDerivAt.smul (hDdc_f.clm_apply hDfu))
    rw [(hYat.isSymmSndFDerivAt (by simp)).eq u w,
      ← TauCeti.fderiv_clm_apply_const_apply (hYat.hasFDerivAt_fderiv le_rfl).differentiableAt,
      hev.fderiv_eq, hRHS.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]
    have hhes := (conformal_hessian_scale (by decide) isCausalSignVec_e42Sign hfC hU hf hy w u).1
    change fderiv ℝ (fderiv ℝ ρ) y w u = μ y * e42Inner w u at hhes; rw [hc y hy] at hhes
    have hdc2 : fderiv ℝ (fderiv ℝ dpcCone) (f y) (fderiv ℝ f y w) (fderiv ℝ f y u) =
        (lam y * e42Inner w u) • e_inf := by
      rw [fderiv_fderiv_dpcCone_apply, e42Inner_def, hf.signedInner_fderiv hy w u, ← e42Inner_def]
    have hkos := conformal_koszul_sndFDeriv isCausalSignVec_e42Sign (hfC.of_le (by norm_num))
      hU hf hy w u
    have hslam : ρ y * lam y = s * (ρ y)⁻¹ := by
      have hρne := (hρpos y hy).ne'
      calc ρ y * lam y = (ρ y ^ 2 * lam y) * (ρ y)⁻¹ := by field_simp [hρne]
        _ = s * (ρ y)⁻¹ := by rw [hs y hy]
    have hlin : ρ y • fderiv ℝ dpcCone (f y) (fderiv ℝ (fderiv ℝ f) y w u) =
        fderiv ℝ dpcCone (f y) (ρ y • fderiv ℝ (fderiv ℝ f) y w u) := (map_smul _ _ _).symm
    dsimp only [ρ] at hlin hslam
    rw [hhes, hdc2, smul_add, smul_smul ((Real.sqrt |lam y|)⁻¹),
      ← mul_assoc ((Real.sqrt |lam y|)⁻¹), hslam, hlin, hkos, map_add, map_sub,
      map_smul, map_smul, map_smul, neg_smul]
    simp only [Z, ρ, g, smul_add, e42Inner_def, signedInner_comm e42Sign w u]
    rw [← e42Inner_def]
    module
  have hZ_fderiv : ∀ y ∈ U, HasFDerivAt Z 0 y := fun y hy ↦ by
    have hfat := hfC.contDiffAt (hU.mem_nhds hy); have hρat := hρC.contDiffAt (hU.mem_nhds hy)
    have hgat := hgC.contDiffAt (hU.mem_nhds hy)
    have hfdiff := hfat.differentiableAt (by norm_num)
    have hρdiff := hρat.differentiableAt (by norm_num)
    have h1 := (((contDiff_dpcCone (n := 1)).contDiffAt (x := f y)
      |>.differentiableAt one_ne_zero).hasFDerivAt.comp y hfdiff.hasFDerivAt).const_smul c
    have hDdc := (((contDiff_dpcCone (n := 2)).contDiffAt (x := f y)
      |>.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp y
        hfdiff.hasFDerivAt
    have hDfg := ((hfat.hasFDerivAt_fderiv (by norm_num)).differentiableAt.hasFDerivAt).clm_apply
      (hgat.differentiableAt one_ne_zero).hasFDerivAt
    have h3 := (((hasDerivAt_inv (hρpos y hy).ne').comp_hasFDerivAt y
      hρdiff.hasFDerivAt).const_mul s).smul_const e_inf
    refine ((h1.add (hDdc.clm_apply hDfg)).add h3).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hlamy : lam y = s * (ρ y ^ 2)⁻¹ := by
      have hρne := (hρpos y hy).ne'
      calc lam y = (ρ y ^ 2 * lam y) * (ρ y ^ 2)⁻¹ := by field_simp [hρne]
        _ = s * (ρ y ^ 2)⁻¹ := by rw [hs y hy]
    have hgv : fderiv ℝ g y v = c • v := by
      have hμy : signedNormSq e42Sign (pseudoGrad e42Sign (fun z ↦ (Real.sqrt |lam z|)⁻¹) y) /
          (2 * (Real.sqrt |lam y|)⁻¹) = c := hc y hy
      rw [fderiv_pseudoGrad_eq_smul_of_hessian isCausalSignVec_e42Sign hρat
        (fun u w ↦ (conformal_hessian_scale (by decide) isCausalSignVec_e42Sign
          hfC hU hf hy u w).1) v]
      dsimp only; rw [hμy]
    have hD2fg : fderiv ℝ (fderiv ℝ f) y v (g y) = (-2 * c) • fderiv ℝ f y v := by
      have hkos := conformal_koszul_sndFDeriv isCausalSignVec_e42Sign (hfC.of_le (by norm_num))
        hU hf hy v (g y)
      have h2 := (conformal_hessian_scale (by decide) isCausalSignVec_e42Sign
        hfC hU hf hy 0 0).2
      change 2 * ρ y * μ y = signedNormSq e42Sign (g y) at h2; rw [hc y hy] at h2
      have hDρg : fderiv ℝ ρ y (g y) = 2 * c * ρ y := by
        rw [← signedInner_pseudoGrad_left isCausalSignVec_e42Sign ρ y (g y), ← signedNormSq_def,
          ← h2]; ring
      rw [hDρg, (signedInner_pseudoGrad_right isCausalSignVec_e42Sign ρ y v).symm] at hkos
      have hρne := (hρpos y hy).ne'
      have hsimp : ρ y • fderiv ℝ (fderiv ℝ f) y v (g y) = (ρ y * (-2 * c)) • fderiv ℝ f y v := by
        rw [hkos]; simp only [sub_eq_add_neg]; module
      rw [← inv_smul_smul₀ hρne (fderiv ℝ (fderiv ℝ f) y v (g y)), hsimp, smul_smul]
      congr 1; field_simp [hρne]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
      zero_apply, smul_eq_mul]
    rw [fderiv_fderiv_dpcCone_apply, e42Inner_def, hf.signedInner_fderiv hy v (g y)]
    dsimp only [g]
    rw [signedInner_pseudoGrad_right isCausalSignVec_e42Sign ρ y v, hgv, hD2fg,
      map_add, map_smul, map_smul, map_smul]
    dsimp only [ρ, e_inf]
    rw [show s * (-(ρ y ^ 2)⁻¹ * fderiv ℝ (fun y ↦ (Real.sqrt |lam y|)⁻¹) y v) =
      -(lam y * fderiv ℝ (fun y ↦ (Real.sqrt |lam y|)⁻¹) y v) from by
        change s * (-(ρ y ^ 2)⁻¹ * fderiv ℝ ρ y v) = -(lam y * fderiv ℝ ρ y v)
        rw [hlamy]; ring]
    module
  obtain ⟨W, hW⟩ := hU.exists_is_const_of_fderiv_eq_zero hUp
    (fun y hy ↦ (hZ_fderiv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hZ_fderiv y hy).fderiv)
  exact ⟨W, fun y hy u w ↦ by rw [hZ_hess y hy u w, hW y hy]⟩

private lemma dpcCone_span_decomp (x₀ : Fin 4 → ℝ) (z : Fin 6 → ℝ) :
    let α := z 0 + z 5
    let u : Fin 4 → ℝ := fun i ↦ z ⟨i.1 + 1, by omega⟩ - α * x₀ i
    let β := z 5 - α * ((1 + e42NormSq x₀) / 2) - e42Inner x₀ u
    z = α • dpcCone x₀ + fderiv ℝ dpcCone x₀ u + β • ![-1, 0, 0, 0, 0, 1] := by
  intro α u β; rw [dpcCone_def, fderiv_dpcCone_apply]
  have hc5 : ∀ a₀ a₁ a₂ a₃ a₄ a₅ : ℝ, (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → ℝ) 5 = a₅ :=
    fun _ _ _ _ _ _ ↦ rfl
  ext i; fin_cases i
  · simp only [α, u, β, e42NormSq_apply, e42Inner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Matrix.cons_val_zero]; ring
  · simp [α, u]
  · simp [α, u]
  · simp [α, u]
  · simp [α, u]
  · simp only [α, u, β, e42NormSq_apply, e42Inner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.reduceFinMk, hc5]; ring

private noncomputable def dpcQuadHessCLM (W : Fin 6 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] ((Fin 4 → ℝ) →L[ℝ] (Fin 6 → ℝ)) :=
  ContinuousLinearMap.mk
    { toFun := fun y ↦ (∑ i : Fin 4, (e42Sign i * y i) • ContinuousLinearMap.proj i).smulRight W
      map_add' := fun a b ↦ by
        ext u j; simp only [ContinuousLinearMap.smulRight_apply, add_apply, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, Pi.add_apply, smul_eq_mul, Pi.smul_apply]
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r a ↦ by
        ext u j; simp only [ContinuousLinearMap.smulRight_apply, smul_apply, sum_apply,
          ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
    (by change Continuous (fun y : Fin 4 → ℝ ↦
          (∑ i : Fin 4, (e42Sign i * y i) • ContinuousLinearMap.proj i).smulRight W)
        refine continuous_clm_apply.mpr fun u ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]; fun_prop)

private lemma dpcQuadHessCLM_apply (W : Fin 6 → ℝ) (y u : Fin 4 → ℝ) :
    dpcQuadHessCLM W y u = e42Inner y u • W := by
  simp only [dpcQuadHessCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.smulRight_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, e42Inner_def, signedInner_apply]

private lemma e33Inner_frame_combo (q₀ q₂ : Fin 6 → ℝ) (q₁ : (Fin 4 → ℝ) → (Fin 6 → ℝ)) (s : ℝ)
    (h00 : e33Inner q₀ q₀ = 0) (h01 : ∀ u, e33Inner q₀ (q₁ u) = 0)
    (h11 : ∀ u v, e33Inner (q₁ u) (q₁ v) = s * e42Inner u v) (h02 : e33Inner q₀ q₂ = -s)
    (h12 : ∀ u, e33Inner (q₁ u) q₂ = 0) (h22 : e33Inner q₂ q₂ = 0)
    (α₁ β₁ α₂ β₂ : ℝ) (u₁ u₂ : Fin 4 → ℝ) :
    e33Inner (α₁ • q₀ + q₁ u₁ + β₁ • q₂) (α₂ • q₀ + q₁ u₂ + β₂ • q₂) =
      s * (e42Inner u₁ u₂ - α₁ * β₂ - β₁ * α₂) := by
  rw [e33Inner_def]
  simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
    signedInner_smul_right, ← e33Inner_def, h00, h01, h11, h02, h12, h22,
    signedInner_comm e33Sign (q₁ _) q₀, signedInner_comm e33Sign q₂ q₀,
    signedInner_comm e33Sign q₂ (q₁ _)]; ring

private lemma dpcCone_o33_of_frames {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {U : Set (Fin 4 → ℝ)}
    {lam : (Fin 4 → ℝ) → ℝ} (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U)
    (hf : IsPseudoConformalOn e42Sign f U lam) {x₀ : Fin 4 → ℝ} (hx₀ : x₀ ∈ U) (s : ℝ)
    (hs : ∀ y ∈ U, (Real.sqrt |lam y|)⁻¹ ^ 2 * lam y = s) (W : Fin 6 → ℝ)
    (hW : ∀ y ∈ U, ∀ u w : Fin 4 → ℝ,
      fderiv ℝ (fderiv ℝ fun z ↦ (Real.sqrt |lam z|)⁻¹ • dpcCone (f z)) y u w = e42Inner u w • W)
    (Λ : Matrix (Fin 6) (Fin 6) ℝ)
    (hY0 : (Real.sqrt |lam x₀|)⁻¹ • dpcCone (f x₀) = Λ.mulVec (dpcCone x₀))
    (hDY0 : ∀ u, fderiv ℝ (fun z ↦ (Real.sqrt |lam z|)⁻¹ • dpcCone (f z)) x₀ u =
      Λ.mulVec (fderiv ℝ dpcCone x₀ u))
    (hW0 : W = Λ.mulVec ![-1, 0, 0, 0, 0, 1]) :
    ∀ a b : Fin 6 → ℝ, e33Inner (Λ.mulVec a) (Λ.mulVec b) = s * e33Inner a b := by
  let ρ : (Fin 4 → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
  let Y : (Fin 4 → ℝ) → (Fin 6 → ℝ) := fun y ↦ ρ y • dpcCone (f y)
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam (by decide) isCausalSignVec_e42Sign hfC hU
  have hYC : ContDiffOn ℝ 2 Y U :=
    hρC.smul (contDiff_dpcCone.contDiffOn.comp (hfC.of_le (by norm_num)) (Set.mapsTo_univ _ _))
  have hY_self : ∀ y ∈ U, e33Inner (Y y) (Y y) = 0 := fun y _ ↦ by
    rw [e33Inner_def, ← signedNormSq_def, ← e33NormSq_def, show Y y = ρ y • dpcCone (f y) from rfl,
      e33NormSq_def, signedNormSq_smul, ← e33NormSq_def, e33NormSq_dpcCone, mul_zero]
  have hY_DY : ∀ y ∈ U, ∀ u, e33Inner (Y y) (fderiv ℝ Y y u) = 0 := fun y hy u ↦ by
    dsimp only [Y]
    rw [fderiv_dpcLift_apply hfC hU hf hy u, e33Inner_def, signedInner_add_right]
    simp only [signedInner_smul_left, signedInner_smul_right, ← signedNormSq_def,
      ← e33NormSq_def, ← e33Inner_def, e33NormSq_dpcCone, e33Inner_dpcCone_fderiv, mul_zero,
      add_zero]
  have hDY_DY : ∀ y ∈ U, ∀ u v, e33Inner (fderiv ℝ Y y u) (fderiv ℝ Y y v) = s * e42Inner u v :=
    fun y hy u v ↦ by
      dsimp only [Y]
      rw [fderiv_dpcLift_apply hfC hU hf hy u, fderiv_dpcLift_apply hfC hU hf hy v, e33Inner_def]
      simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
        signedInner_smul_right,
        signedInner_comm e33Sign (fderiv ℝ dpcCone (f y) _) (dpcCone (f y)),
        ← signedNormSq_def, ← e33NormSq_def, e33NormSq_dpcCone]
      simp only [← e33Inner_def, e33Inner_dpcCone_fderiv, e33Inner_fderiv_dpcCone, mul_zero,
        add_zero, zero_add]
      rw [e42Inner_def, hf.signedInner_fderiv hy u v, ← e42Inner_def]
      calc (Real.sqrt |lam y|)⁻¹ * ((Real.sqrt |lam y|)⁻¹ * (lam y * e42Inner u v)) =
            ((Real.sqrt |lam y|)⁻¹ ^ 2 * lam y) * e42Inner u v := by ring
        _ = s * e42Inner u v := by rw [hs y hy]
  have hYW : ∀ y ∈ U, e33Inner (Y y) W = -s := fun y hy ↦ by
    have hev0 : (fun z ↦ e33Inner (Y z) (fderiv ℝ Y z (Pi.single 0 1))) =ᶠ[𝓝 y] 0 :=
      eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hY_DY z hz (Pi.single 0 1)
    simp_rw [e33Inner_def] at hev0
    have hDYd := ((hYC.contDiffAt (hU.mem_nhds hy)).hasFDerivAt_fderiv le_rfl).differentiableAt
    have hpr := hasFDerivAt_signedInner e33Sign
      ((hYC.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      (hDYd.clm_apply (differentiableAt_const (Pi.single (0 : Fin 4) (1 : ℝ)))).hasFDerivAt
    have h0 := congrArg (fun M : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ M (Pi.single 0 1))
      (hpr.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev0))
    simp only [signedInnerPairCLM_apply, zero_apply, ← e33Inner_def] at h0
    have hY2 : fderiv ℝ (fun z ↦ fderiv ℝ Y z (Pi.single 0 1)) y (Pi.single 0 1) = W := by
      rw [TauCeti.fderiv_clm_apply_const_apply hDYd, hW y hy]
      simp
    rw [hY2, hDY_DY y hy] at h0
    have h1 : e42Inner (Pi.single 0 1) (Pi.single 0 1) = 1 := by
      rw [e42Inner_def, signedInner_pi_single]; simp
    rw [h1, mul_one] at h0; linarith
  have hDYW : ∀ y ∈ U, ∀ u, e33Inner (fderiv ℝ Y y u) W = 0 := fun y hy u ↦ by
    have hevW : (fun z ↦ e33Inner (Y z) W) =ᶠ[𝓝 y] fun _ ↦ -s :=
      eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hYW z hz
    simp_rw [e33Inner_def] at hevW
    have hpr := hasFDerivAt_signedInner e33Sign
      ((hYC.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      (hasFDerivAt_const W y)
    have h0 := congrArg (fun M : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ M u)
      (hpr.unique ((hasFDerivAt_const (-s : ℝ) y).congr_of_eventuallyEq hevW))
    simp only [signedInnerPairCLM_apply, zero_apply, signedInner_zero_right, add_zero,
      ← e33Inner_def] at h0
    exact h0
  have hWW : e33Inner W W = 0 := by
    have hevDW : (fun z ↦ e33Inner (fderiv ℝ Y z (Pi.single 0 1)) W) =ᶠ[𝓝 x₀] 0 :=
      eventually_of_mem (hU.mem_nhds hx₀) fun z hz ↦ hDYW z hz (Pi.single 0 1)
    simp_rw [e33Inner_def] at hevDW
    have hDYd := ((hYC.contDiffAt (hU.mem_nhds hx₀)).hasFDerivAt_fderiv le_rfl).differentiableAt
    have hpr := hasFDerivAt_signedInner e33Sign
      (hDYd.clm_apply (differentiableAt_const (Pi.single (0 : Fin 4) (1 : ℝ)))).hasFDerivAt
      (hasFDerivAt_const W x₀)
    have hY2 : fderiv ℝ (fun z ↦ fderiv ℝ Y z (Pi.single 0 1)) x₀ (Pi.single 0 1) = W := by
      rw [TauCeti.fderiv_clm_apply_const_apply hDYd, hW x₀ hx₀]
      simp
    have h0 := congrArg (fun M : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ M (Pi.single 0 1))
      (hpr.unique ((hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq hevDW))
    simp only [signedInnerPairCLM_apply, zero_apply, signedInner_zero_right, add_zero,
      ← e33Inner_def, hY2] at h0
    exact h0
  intro a b
  let α₁ := a 0 + a 5; let u₁ : Fin 4 → ℝ := fun i ↦ a ⟨i.1 + 1, by omega⟩ - α₁ * x₀ i
  let β₁ := a 5 - α₁ * ((1 + e42NormSq x₀) / 2) - e42Inner x₀ u₁
  let α₂ := b 0 + b 5; let u₂ : Fin 4 → ℝ := fun i ↦ b ⟨i.1 + 1, by omega⟩ - α₂ * x₀ i
  let β₂ := b 5 - α₂ * ((1 + e42NormSq x₀) / 2) - e42Inner x₀ u₂
  have ha := dpcCone_span_decomp x₀ a; have hb := dpcCone_span_decomp x₀ b
  have hLa : Λ.mulVec a = α₁ • Y x₀ + fderiv ℝ Y x₀ u₁ + β₁ • W := by
    conv_lhs => rw [ha]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← hY0, ← hDY0 u₁, ← hW0]
  have hLb : Λ.mulVec b = α₂ • Y x₀ + fderiv ℝ Y x₀ u₂ + β₂ • W := by
    conv_lhs => rw [hb]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← hY0, ← hDY0 u₂, ← hW0]
  have hL := e33Inner_frame_combo (Y x₀) W (fderiv ℝ Y x₀) s (hY_self x₀ hx₀) (hY_DY x₀ hx₀)
    (hDY_DY x₀ hx₀) (hYW x₀ hx₀) (hDYW x₀ hx₀) hWW α₁ β₁ α₂ β₂ u₁ u₂
  have h00' : e33Inner (dpcCone x₀) (dpcCone x₀) = 0 := by
    rw [e33Inner_def, ← signedNormSq_def, ← e33NormSq_def, e33NormSq_dpcCone]
  have hpe : e33Inner (dpcCone x₀) ![-1, 0, 0, 0, 0, 1] = -(1 : ℝ) := by
    rw [e33Inner_apply]; simp [dpcCone_zero, dpcCone_five]; ring
  have heee : e33Inner ![-1, 0, 0, 0, 0, 1] ![-1, 0, 0, 0, 0, 1] = 0 := by rw [e33Inner_apply]; simp
  have hde : ∀ u, e33Inner (fderiv ℝ dpcCone x₀ u) ![-1, 0, 0, 0, 0, 1] = 0 := fun u ↦ by
    rw [fderiv_dpcCone_apply, e33Inner_apply]; simp
  have hR := e33Inner_frame_combo (dpcCone x₀) ![-1, 0, 0, 0, 0, 1] (fderiv ℝ dpcCone x₀) 1 h00'
    (e33Inner_dpcCone_fderiv x₀) (fun u v ↦ by rw [e33Inner_fderiv_dpcCone, one_mul]) hpe hde heee
    α₁ β₁ α₂ β₂ u₁ u₂
  rw [hLa, hLb, hL]; conv_rhs => rw [ha, hb, hR, one_mul]

/-- **Liouville's conformal classification theorem in `ℝ^{2,2}`**: every `C³` pseudo-conformal map
`f` on an open preconnected set `U ⊆ ℝ^{2,2}` lifts via `dpcCone` to a matrix `Λ ∈ O±(3, 3)`:
`(√|lam x|)⁻¹ • dpcCone (f x) = Λ.mulVec (dpcCone x)`. -/
theorem exists_isOPlusMinus33_dpcCone
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {U : Set (Fin 4 → ℝ)} {lam : (Fin 4 → ℝ) → ℝ}
    (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U) (hUp : IsPreconnected U)
    (hf : IsPseudoConformalOn e42Sign f U lam) :
    ∃ Λ : Matrix (Fin 6) (Fin 6) ℝ, IsOPlusMinus33 Λ ∧
      ∀ x ∈ U, (Real.sqrt |lam x|)⁻¹ • dpcCone (f x) = Λ.mulVec (dpcCone x) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, isOPlusMinus33_one, fun _ hx ↦ absurd hx (Set.notMem_empty _)⟩
  obtain ⟨s, hs_pm_fn, hs⟩ := conformal_const_sign_on (by decide) isCausalSignVec_e42Sign hfC hU
    hUp hf
  have hs_pm := hs_pm_fn ⟨x₀, hx₀⟩
  obtain ⟨W, hW⟩ := conformal_dpcCone_second_deriv hfC hU hUp hf s hs
  let ρ : (Fin 4 → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
  let Y : (Fin 4 → ℝ) → (Fin 6 → ℝ) := fun y ↦ ρ y • dpcCone (f y)
  let Q_W : (Fin 4 → ℝ) → (Fin 6 → ℝ) := fun y ↦ (e42NormSq y / 2) • W
  let L_Q := dpcQuadHessCLM W
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam (by decide) isCausalSignVec_e42Sign hfC hU
  have hYC : ContDiffOn ℝ 2 Y U :=
    hρC.smul (contDiff_dpcCone.contDiffOn.comp (hfC.of_le (by norm_num)) (Set.mapsTo_univ _ _))
  have hQ_deriv : ∀ y, fderiv ℝ Q_W y = L_Q y := fun y ↦ by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hQ : HasFDerivAt e42NormSq (signedInnerPairCLM e42Sign y y
        (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))) y :=
      hasFDerivAt_signedNormSq e42Sign (hasFDerivAt_id y)
    have hQW := ((hQ.mul_const (2 : ℝ)⁻¹).smul_const W).fderiv
    rw [show (fun z ↦ (e42NormSq z * (2 : ℝ)⁻¹) • W) = Q_W from
      funext fun z ↦ by simp [Q_W, div_eq_mul_inv]] at hQW
    rw [hQW, dpcQuadHessCLM_apply]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, signedInnerPairCLM_apply,
      ContinuousLinearMap.id_apply, e42Inner_def, signedInner_comm e42Sign y u, smul_eq_mul]
    congr 1; ring
  have hYL_deriv : Set.EqOn (fderiv ℝ fun y ↦ fderiv ℝ Y y - L_Q y) 0 U := fun y hy ↦ by
    rw [fderiv_fun_sub
        ((hYC.contDiffAt (hU.mem_nhds hy)).hasFDerivAt_fderiv le_rfl).differentiableAt
        L_Q.differentiableAt, L_Q.fderiv]
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [sub_apply, Pi.zero_apply, zero_apply]
    dsimp only [L_Q]; rw [hW y hy u w, dpcQuadHessCLM_apply, sub_self]
  obtain ⟨L, hL⟩ := hU.exists_is_const_of_fderiv_eq_zero hUp
    (fun y hy ↦ (((hYC.contDiffAt (hU.mem_nhds hy)).hasFDerivAt_fderiv
      le_rfl).differentiableAt.sub L_Q.differentiableAt).differentiableWithinAt)
    hYL_deriv
  have hQdiff : ∀ y, DifferentiableAt ℝ Q_W y := fun y ↦
    (((contDiff_signedNormSq (n := 1) e42Sign).contDiffAt (x := y)
      |>.div_const 2).differentiableAt one_ne_zero).smul_const W
  have hY_fderiv : Set.EqOn (fderiv ℝ Y) (fderiv ℝ fun y ↦ Q_W y + L y) U := fun y hy ↦ by
    rw [fderiv_fun_add (hQdiff y) L.differentiableAt, L.fderiv, hQ_deriv y]
    exact eq_add_of_sub_eq' (hL y hy)
  obtain ⟨V₀, hV₀⟩ := hU.exists_eq_add_of_fderiv_eq hUp (hYC.differentiableOn (by norm_num))
    (fun y _ ↦ ((hQdiff y).add L.differentiableAt).differentiableWithinAt) hY_fderiv
  let T : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun z ↦ (z 0 + z 5) • V₀ + L (fun i : Fin 4 ↦ z ⟨i.1 + 1, by omega⟩) +
        ((z 5 - z 0) / 2) • W
      map_add' := fun a b ↦ by
        have hm : (fun i : Fin 4 ↦ (a + b) ⟨i.1 + 1, by omega⟩) =
            (fun i ↦ a ⟨i.1 + 1, by omega⟩) + (fun i ↦ b ⟨i.1 + 1, by omega⟩) := rfl
        rw [hm, map_add]; simp only [Pi.add_apply]; module
      map_smul' := fun r a ↦ by
        have hm : (fun i : Fin 4 ↦ (r • a) ⟨i.1 + 1, by omega⟩) =
            r • (fun i ↦ a ⟨i.1 + 1, by omega⟩) := rfl
        rw [hm, map_smul]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  let Λ : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦ T (Pi.single j 1) i
  have hΛmul : ∀ z : Fin 6 → ℝ, Λ.mulVec z = T z := fun z ↦ by
    classical
    have hz : z = ∑ j : Fin 6, z j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hz, map_sum]
    ext i; simp only [Λ, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hY_eq : ∀ x ∈ U, Y x = Λ.mulVec (dpcCone x) := fun x hx ↦ by
    rw [hΛmul]
    have hm : (fun i : Fin 4 ↦ dpcCone x ⟨i.1 + 1, by omega⟩) = x := by
      ext i; fin_cases i <;> simp
    have hT : T (dpcCone x) = V₀ + L x + Q_W x := by
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, dpcCone_zero_add_five,
        dpcCone_five_sub_zero, one_smul, hm]; rfl
    rw [hT]; simpa [Q_W, add_assoc, add_comm, add_left_comm] using hV₀ hx
  have hDY0 : ∀ u, fderiv ℝ Y x₀ u = Λ.mulVec (fderiv ℝ dpcCone x₀ u) := fun u ↦ by
    have h1 := congrArg (fun M : (Fin 4 → ℝ) →L[ℝ] (Fin 6 → ℝ) ↦ M u) (hY_fderiv hx₀)
    rw [fderiv_fun_add (hQdiff x₀) L.differentiableAt, L.fderiv, hQ_deriv x₀] at h1
    dsimp only [L_Q] at h1; rw [add_apply, dpcQuadHessCLM_apply] at h1
    rw [hΛmul, fderiv_dpcCone_apply]
    have hm : (fun i : Fin 4 ↦ (![-e42Inner x₀ u, u 0, u 1, u 2, u 3, e42Inner x₀ u] :
        Fin 6 → ℝ) ⟨i.1 + 1, by omega⟩) = u := by ext i; fin_cases i <;> simp
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val, hm]
    rw [h1]; simp only [sub_neg_eq_add]
    have h2 : (e42Inner x₀ u + e42Inner x₀ u) / 2 = e42Inner x₀ u := by ring
    rw [h2]; module
  have hW0 : W = Λ.mulVec ![-1, 0, 0, 0, 0, 1] := by
    have hm : (fun i : Fin 4 ↦ (![-1, 0, 0, 0, 0, 1] : Fin 6 → ℝ) ⟨i.1 + 1, by omega⟩) = 0 := by
      ext i; fin_cases i <;> simp
    rw [hΛmul]; simp only [T, LinearMap.coe_mk, AddHom.coe_mk]; rw [hm]; simp
  have h_e33 := dpcCone_o33_of_frames hfC hU hf hx₀ s hs W hW Λ (hY_eq x₀ hx₀) hDY0 hW0
  refine ⟨Λ, ?_, hY_eq⟩
  rw [isOPlusMinus33_iff_e33Inner]
  rcases hs_pm with hs1 | hs1 <;> rw [hs1] at h_e33
  · left; simpa using h_e33
  · right; simpa using h_e33

/-- **Global Liouville corollary**: every `C³` pseudo-conformal map on all of `ℝ^{2,2}` is an
affine pseudo-similarity `f x = R.mulVec x + v₀` with constant conformal factor `c ≠ 0` and
`Rᵀ * diagonal e42Sign * R = c • diagonal e42Sign`. -/
theorem exists_affine_sim_of_isPseudoConformalOn_univ
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {lam : (Fin 4 → ℝ) → ℝ}
    (hfC : ContDiffOn ℝ 3 f Set.univ) (hf : IsPseudoConformalOn e42Sign f Set.univ lam) :
    ∃ (c : ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) (v₀ : Fin 4 → ℝ),
      c ≠ 0 ∧ (∀ x, lam x = c) ∧ (∀ x, f x = R.mulVec x + v₀) ∧
        Rᵀ * Matrix.diagonal e42Sign * R = c • Matrix.diagonal e42Sign := by
  obtain ⟨c0, b, a, ha2bc, hρ⟩ := conformal_recip_factor_quadratic (by decide)
    isCausalSignVec_e42Sign hfC isOpen_univ isPreconnected_univ hf
  have hρpos : ∀ x : Fin 4 → ℝ, 0 < (Real.sqrt |lam x|)⁻¹ := fun x ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero (Set.mem_univ x))))
  have hc0 : c0 = 0 := by
    by_contra hne
    have hzero := hρ (-(c0⁻¹ • a)) (Set.mem_univ _)
    rw [signedNormSq_neg, signedNormSq_smul, signedInner_neg_right, signedInner_smul_right,
      ← signedNormSq_def, ha2bc] at hzero
    have hval : (c0 / 2) * (c0⁻¹ ^ 2 * (2 * b * c0)) + -(c0⁻¹ * (2 * b * c0)) + b = 0 := by
      field_simp [hne]; ring
    linarith [hρpos (-(c0⁻¹ • a))]
  have ha0 : a = 0 := by
    by_contra hne
    have hnex : ¬ ∀ w : Fin 4 → ℝ, signedInner e42Sign a w = 0 := fun hw ↦
      hne (eq_zero_of_forall_signedInner isCausalSignVec_e42Sign hw)
    push Not at hnex; obtain ⟨w, hw⟩ := hnex
    have hzero := hρ ((-(b / signedInner e42Sign a w)) • w) (Set.mem_univ _)
    rw [hc0, zero_div, zero_mul, zero_add, signedInner_smul_right] at hzero
    have hval : -(b / signedInner e42Sign a w) * signedInner e42Sign a w + b = 0 := by
      field_simp [hw]; ring
    linarith [hρpos ((-(b / signedInner e42Sign a w)) • w)]
  have hb : ∀ x : Fin 4 → ℝ, (Real.sqrt |lam x|)⁻¹ = b := fun x ↦ by
    have h := hρ x (Set.mem_univ x); rw [hc0, ha0, signedInner_zero_left] at h; linarith
  have hbpos : 0 < b := by rw [← hb 0]; exact hρpos 0
  have hD2 : ∀ x : Fin 4 → ℝ, fderiv ℝ (fderiv ℝ f) x = 0 := fun x ↦ by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    have hkos := conformal_koszul_sndFDeriv isCausalSignVec_e42Sign (hfC.of_le (by norm_num))
      isOpen_univ hf (Set.mem_univ x) u w
    rw [hb x, show (fun y : Fin 4 → ℝ ↦ (Real.sqrt |lam y|)⁻¹) = fun _ ↦ b from funext hb] at hkos
    have hpg0 : pseudoGrad e42Sign (fun _ : Fin 4 → ℝ ↦ b) x = 0 := by
      ext i; simp [pseudoGrad_apply, fderiv_const_apply]
    have hkos' : b • fderiv ℝ (fderiv ℝ f) x u w = 0 := by
      simpa [fderiv_const_apply, hpg0] using hkos
    exact (smul_eq_zero.mp hkos').resolve_left hbpos.ne'
  obtain ⟨L, hL⟩ := isOpen_univ.exists_is_const_of_fderiv_eq_zero isPreconnected_univ
    ((hfC.fderiv_of_isOpen isOpen_univ (by norm_num)).differentiableOn one_ne_zero)
    fun x _ ↦ hD2 x
  obtain ⟨v₀, hv₀⟩ := isOpen_univ.exists_eq_add_of_fderiv_eq isPreconnected_univ
    (hfC.differentiableOn (by norm_num)) L.differentiable.differentiableOn
    fun x _ ↦ by rw [hL x (Set.mem_univ x), L.fderiv]
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ L (Pi.single j 1) i
  have hRmul : ∀ x : Fin 4 → ℝ, R.mulVec x = L x := fun x ↦ by
    classical
    have hx : x = ∑ j : Fin 4, x j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    ext i; simp only [R, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨s, _, hs⟩ := conformal_const_sign_on (by decide) isCausalSignVec_e42Sign hfC isOpen_univ
    isPreconnected_univ hf
  have hsne : s ≠ 0 := by
    have hs0 := hs 0 (Set.mem_univ 0); rw [← hs0, hb 0]
    exact mul_ne_zero (pow_ne_zero 2 hbpos.ne') (hf.lam_ne_zero (Set.mem_univ 0))
  let c : ℝ := s * (b ^ 2)⁻¹
  refine ⟨c, R, v₀, mul_ne_zero hsne (inv_ne_zero (pow_ne_zero 2 hbpos.ne')), ?_, ?_, ?_⟩
  · intro x; have hsx := hs x (Set.mem_univ x); rw [hb x] at hsx
    calc lam x = (b ^ 2 * lam x) * (b ^ 2)⁻¹ := by field_simp [hbpos.ne']
      _ = c := by rw [hsx]
  · intro x; rw [hRmul x]; exact hv₀ (Set.mem_univ x)
  · rw [transpose_mul_diagonal_mul_eq_smul_iff]; intro u v
    rw [hRmul u, hRmul v, ← hL 0 (Set.mem_univ 0)]
    have hs0 := hs 0 (Set.mem_univ 0); rw [hb 0] at hs0
    have hc0' : lam 0 = c := by
      calc lam 0 = (b ^ 2 * lam 0) * (b ^ 2)⁻¹ := by field_simp [hbpos.ne']
        _ = c := by rw [hs0]
    simpa [hc0'] using hf.signedInner_fderiv (Set.mem_univ 0) u v

end Liouville

section UltrahyperbolicInvariance

/-- Harmonicity of `√|lam|` under the 4D ultrahyperbolic Laplacian: `□_{2,2}(√|lam|)(x) = 0`. -/
theorem ultrahyperbolicLaplacian_sqrt_abs_eq_zero
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {U : Set (Fin 4 → ℝ)} {lam : (Fin 4 → ℝ) → ℝ}
    (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U)
    (hf : IsPseudoConformalOn e42Sign f U lam) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    ultrahyperbolicLaplacian (fun y ↦ Real.sqrt |lam y|) x = 0 := by
  let ρ : (Fin 4 → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
  let φ : (Fin 4 → ℝ) → ℝ := fun y ↦ Real.sqrt |lam y|
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam (by decide) isCausalSignVec_e42Sign hfC hU
  have hρat := hρC.contDiffAt (hU.mem_nhds hx)
  have hρpos : ∀ y ∈ U, 0 < ρ y := fun y hy ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hy)))
  have hev : fderiv ℝ φ =ᶠ[𝓝 x] fun y ↦ -(ρ y ^ 2)⁻¹ • fderiv ℝ ρ y :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
      have hinv := (hasDerivAt_inv (hρpos y hy).ne').comp_hasFDerivAt y
        ((hρC.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      rw [Function.comp_def, show (fun z ↦ (ρ z)⁻¹) = φ from funext fun z ↦ inv_inv _] at hinv
      exact hinv.fderiv
  have hd2 : ∀ i : Fin 4, fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1) =
      2 * (ρ x)⁻¹ ^ 3 * fderiv ℝ ρ x (Pi.single i 1) ^ 2 -
        (ρ x)⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ ρ) x (Pi.single i 1) (Pi.single i 1) := fun i ↦ by
    have h1 : HasFDerivAt (fun y ↦ -(ρ y ^ 2)⁻¹) ((2 * (ρ x)⁻¹ ^ 3) • fderiv ℝ ρ x) x := by
      have hsq : HasFDerivAt (fun y ↦ ρ y ^ 2) ((2 * ρ x) • fderiv ℝ ρ x) x :=
        ((hρat.differentiableAt (by norm_num)).hasFDerivAt.pow 2).congr_fderiv (by
          ext v; dsimp only [ρ]; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]; ring)
      have hi := ((hasDerivAt_inv (pow_ne_zero 2 (hρpos x hx).ne')).comp_hasFDerivAt x hsq).neg
      refine hi.congr_fderiv ?_; ext v; simp only [neg_apply, smul_apply, smul_eq_mul]
      have hρne := (hρpos x hx).ne'; field_simp [hρne]
    rw [hev.fderiv_eq, show (fun y ↦ -(ρ y ^ 2)⁻¹ • fderiv ℝ ρ y) =
      ((fun y ↦ -(ρ y ^ 2)⁻¹) • fderiv ℝ ρ) from rfl,
      (h1.smul (hρat.hasFDerivAt_fderiv le_rfl)).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  rw [ultrahyperbolicLaplacian_def, pseudoEuclLaplacian_apply]
  dsimp only [φ] at hd2
  simp_rw [hd2, mul_sub, Finset.sum_sub_distrib]
  have hhes := conformal_hessian_scale (by decide) isCausalSignVec_e42Sign hfC hU hf hx
  let μ := signedNormSq e42Sign (pseudoGrad e42Sign ρ x) / (2 * ρ x)
  have hS1 : (∑ i : Fin 4, e42Sign i * (2 * (ρ x)⁻¹ ^ 3 * fderiv ℝ ρ x (Pi.single i 1) ^ 2)) =
      2 * (ρ x)⁻¹ ^ 3 * signedNormSq e42Sign (pseudoGrad e42Sign ρ x) := by
    rw [signedNormSq_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pseudoGrad_apply, mul_pow,
      show e42Sign i * (e42Sign i ^ 2 * fderiv ℝ ρ x (Pi.single i 1) ^ 2) =
          e42Sign i * fderiv ℝ ρ x (Pi.single i 1) ^ 2 from by
        rw [isCausalSignVec_e42Sign.sq_eq_one i, one_mul]]; ring
  have hS2 : (∑ i : Fin 4, e42Sign i *
      ((ρ x)⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ ρ) x (Pi.single i 1) (Pi.single i 1))) =
      (ρ x)⁻¹ ^ 2 * (4 * μ) := by
    have hterm : ∀ i : Fin 4, e42Sign i *
        ((ρ x)⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ ρ) x (Pi.single i 1) (Pi.single i 1)) =
        (ρ x)⁻¹ ^ 2 * μ := fun i ↦ by
      rw [(hhes (Pi.single i 1) (Pi.single i 1)).1, signedInner_pi_single]; simp only [ite_true]
      have hmul : e42Sign i * ((ρ x)⁻¹ ^ 2 * (μ * e42Sign i)) =
          (e42Sign i * e42Sign i) * ((ρ x)⁻¹ ^ 2 * μ) := by ring
      rw [hmul, isCausalSignVec_e42Sign.mul_self i, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [hS1, hS2]
  have h2 := (hhes (Pi.single 0 1) (Pi.single 0 1)).2
  change 2 * ρ x * μ = signedNormSq e42Sign (pseudoGrad e42Sign ρ x) at h2
  have hρne := (hρpos x hx).ne'; rw [← h2]
  calc 2 * (ρ x)⁻¹ ^ 3 * (2 * ρ x * μ) - (ρ x)⁻¹ ^ 2 * (4 * μ)
      = 4 * (ρ x)⁻¹ ^ 2 * μ * ((ρ x)⁻¹ * ρ x - 1) := by ring
    _ = 0 := by rw [inv_mul_cancel₀ hρne, sub_self, mul_zero]

private lemma sum_e42Sign_bilin_fderiv (B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)
    (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ u v, e42Inner (L u) (L v) = c * e42Inner u v) :
    ∑ i : Fin 4, e42Sign i * B (L (Pi.single i 1)) (L (Pi.single i 1)) =
      c * ∑ a : Fin 4, e42Sign a * B (Pi.single a 1) (Pi.single a 1) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a j ↦ L (Pi.single j 1) a
  have hM : Mᵀ * Matrix.diagonal e42Sign * M = c • Matrix.diagonal e42Sign := by
    rw [transpose_mul_diagonal_mul_eq_smul_iff]; intro u v
    have hMv : ∀ w : Fin 4 → ℝ, M.mulVec w = L w := fun w ↦ by
      classical
      have hw : w = ∑ j : Fin 4, w j • Pi.single j (1 : ℝ) := by
        ext a; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw, map_sum]
      ext a; simp [M, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hMv u, hMv v, ← e42Inner_def, ← e42Inner_def, hL u v]
  have hD2 : Matrix.diagonal e42Sign * Matrix.diagonal e42Sign = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact isCausalSignVec_e42Sign.mul_self i
    · rfl
  have hleft : (c⁻¹ • (Matrix.diagonal e42Sign * Mᵀ * Matrix.diagonal e42Sign)) * M = 1 := by
    calc (c⁻¹ • (Matrix.diagonal e42Sign * Mᵀ * Matrix.diagonal e42Sign)) * M
        = c⁻¹ • (Matrix.diagonal e42Sign * (Mᵀ * Matrix.diagonal e42Sign * M)) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (c⁻¹ * c) • (Matrix.diagonal e42Sign * Matrix.diagonal e42Sign) := by
          rw [hM, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ hc, one_smul, hD2]
  have hright : M * (c⁻¹ • (Matrix.diagonal e42Sign * Mᵀ * Matrix.diagonal e42Sign)) = 1 := by
    have hdet : IsUnit M.det := Matrix.isUnit_det_of_left_inverse hleft
    rw [← Matrix.inv_eq_left_inv hleft]; exact Matrix.mul_nonsing_inv M hdet
  have hMR : M * Matrix.diagonal e42Sign * Mᵀ = c • Matrix.diagonal e42Sign := by
    have h2 := congrArg (· * (c • Matrix.diagonal e42Sign)) hright
    rw [Matrix.one_mul] at h2
    calc M * Matrix.diagonal e42Sign * Mᵀ
        = (M * Matrix.diagonal e42Sign * Mᵀ) *
            (Matrix.diagonal e42Sign * Matrix.diagonal e42Sign) := by rw [hD2, Matrix.mul_one]
      _ = M * (c⁻¹ • (Matrix.diagonal e42Sign * Mᵀ * Matrix.diagonal e42Sign)) *
            (c • Matrix.diagonal e42Sign) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
            Matrix.mul_assoc]
      _ = c • Matrix.diagonal e42Sign := h2
  have hcol : ∀ a b : Fin 4, (∑ j : Fin 4, e42Sign j * M a j * M b j) =
      if a = b then c * e42Sign a else 0 := fun a b ↦ by
    have h := congrFun (congrFun hMR a) b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul] at h
    have hL : (∑ x : Fin 4, (∑ x_1 : Fin 4, M a x_1 * if x_1 = x then e42Sign x_1 else 0) * M b x) =
        ∑ j : Fin 4, e42Sign j * M a j * M b j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp only [ite_true]; ring
    rw [hL] at h; simpa [eq_comm] using h
  have hBsum : ∀ j : Fin 4, B (L (Pi.single j 1)) (L (Pi.single j 1)) =
      ∑ a : Fin 4, ∑ b : Fin 4, M a j * M b j * B (Pi.single a 1) (Pi.single b 1) := fun j ↦ by
    have hLj : L (Pi.single j 1) = ∑ a : Fin 4, M a j • Pi.single a (1 : ℝ) := by
      ext a; simp [M, Finset.sum_apply, Pi.single_apply]
    rw [hLj, map_sum]; simp_rw [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hBsum, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single a]
  · simp_rw [show ∀ y, e42Sign y * (M a y * M a y * B (Pi.single a 1) (Pi.single a 1)) =
      (e42Sign y * M a y * M a y) * B (Pi.single a 1) (Pi.single a 1) from fun y ↦ by ring,
      ← Finset.sum_mul, hcol a a]; simp; ring
  · intro b _ hba
    have hc0 := hcol a b; simp only [Ne.symm hba, ↓reduceIte] at hc0
    simp_rw [show ∀ y, e42Sign y * (M a y * M b y * B (Pi.single a 1) (Pi.single b 1)) =
      (e42Sign y * M a y * M b y) * B (Pi.single a 1) (Pi.single b 1) from fun y ↦ by ring,
      ← Finset.sum_mul, hc0, zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Conformal invariance of the 4D ultrahyperbolic Laplacian**: for any `C³` pseudo-conformal map
`f` on an open set `U ⊆ ℝ^{2,2}` and any `C²` test function `u` at `f x`,
`□_{2,2}(√|lam| · (u ∘ f))(x) = sgn(lam x) * √|lam x|^3 * □_{2,2} u(f x)`. -/
theorem ultrahyperbolicLaplacian_conformal_weight
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {U : Set (Fin 4 → ℝ)} {lam : (Fin 4 → ℝ) → ℝ}
    (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U)
    (hf : IsPseudoConformalOn e42Sign f U lam) {u : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hx : x ∈ U) (hu : ContDiffAt ℝ 2 u (f x)) :
    ultrahyperbolicLaplacian (fun y ↦ Real.sqrt |lam y| * u (f y)) x =
      (if 0 < lam x then (1 : ℝ) else -1) * Real.sqrt |lam x| ^ 3 *
        ultrahyperbolicLaplacian u (f x) := by
  let φ : (Fin 4 → ℝ) → ℝ := fun y ↦ Real.sqrt |lam y|
  let ρ : (Fin 4 → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹
  let g := pseudoGrad e42Sign ρ
  have hφC := hf.contDiffOn_sqrt_abs_lam (by decide) isCausalSignVec_e42Sign hfC hU
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam (by decide) isCausalSignVec_e42Sign hfC hU
  have hφat := hφC.contDiffAt (hU.mem_nhds hx); have hfat := hfC.contDiffAt (hU.mem_nhds hx)
  have huf : ContDiffAt ℝ 2 (u ∘ f) x := hu.comp x (hfat.of_le (by norm_num))
  have hmul : ∀ i : Fin 4, fderiv ℝ (fderiv ℝ (fun y ↦ Real.sqrt |lam y| * u (f y))) x
      (Pi.single i 1) (Pi.single i 1) =
        φ x * fderiv ℝ (fderiv ℝ (u ∘ f)) x (Pi.single i 1) (Pi.single i 1) +
        u (f x) * fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1) +
        2 * fderiv ℝ φ x (Pi.single i 1) * fderiv ℝ (u ∘ f) x (Pi.single i 1) := fun i ↦ by
    have hm := TauCeti.fderiv_fderiv_mul_apply hφat huf (Pi.single i 1) (Pi.single i 1)
    change fderiv ℝ (fderiv ℝ (fun y ↦ Real.sqrt |lam y| * u (f y))) x (Pi.single i 1)
      (Pi.single i 1) = _ at hm
    simp only [Function.comp_apply] at hm; rw [hm]; dsimp only [φ]; ring
  rw [ultrahyperbolicLaplacian_def, pseudoEuclLaplacian_apply]
  simp_rw [hmul, mul_add, Finset.sum_add_distrib]
  have hzero : (∑ i : Fin 4, e42Sign i * (u (f x) * fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1)
      (Pi.single i 1))) = 0 := by
    have h0 := ultrahyperbolicLaplacian_sqrt_abs_eq_zero hfC hU hf hx
    rw [ultrahyperbolicLaplacian_def, pseudoEuclLaplacian_apply] at h0
    trans u (f x) * ∑ i : Fin 4, e42Sign i * fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1)
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · rw [h0, mul_zero]
  rw [hzero, add_zero]
  have hcomp : ∀ i : Fin 4, fderiv ℝ (fderiv ℝ (u ∘ f)) x (Pi.single i 1) (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ u) (f x) (fderiv ℝ f x (Pi.single i 1)) (fderiv ℝ f x (Pi.single i 1)) +
        fderiv ℝ u (f x) (fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)) := fun i ↦
    TauCeti.fderiv_fderiv_comp_apply hu (hfat.of_le (by norm_num)) (Pi.single i 1) (Pi.single i 1)
  have hsum_comp : (∑ i : Fin 4, e42Sign i * (φ x *
      fderiv ℝ (fderiv ℝ (u ∘ f)) x (Pi.single i 1) (Pi.single i 1))) =
      φ x * (lam x * ultrahyperbolicLaplacian u (f x)) +
        φ x * fderiv ℝ u (f x) (∑ i : Fin 4, e42Sign i •
          fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)) := by
    simp_rw [hcomp, mul_add, Finset.sum_add_distrib]; congr 1
    · simp_rw [mul_left_comm (e42Sign _) (φ x)]; rw [← Finset.mul_sum]
      rw [sum_e42Sign_bilin_fderiv (fderiv ℝ (fderiv ℝ u) (f x)) (fderiv ℝ f x)
        (hf.lam_ne_zero hx)
        (fun v w ↦ by rw [e42Inner_def, e42Inner_def, hf.signedInner_fderiv hx])]
      rw [ultrahyperbolicLaplacian_def, pseudoEuclLaplacian_apply]
    · rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]; ring
  have hDφ : ∀ i : Fin 4, fderiv ℝ φ x (Pi.single i 1) = -φ x ^ 2 * fderiv ℝ ρ x (Pi.single i 1) :=
    fun i ↦ by
      have hρpos : 0 < ρ x := inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hx)))
      have hinv := (hasDerivAt_inv hρpos.ne').comp_hasFDerivAt x
        ((hρC.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
      rw [Function.comp_def, show (fun z ↦ (ρ z)⁻¹) = φ from funext fun z ↦ inv_inv _] at hinv
      have h1 := congrArg (fun M : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ M (Pi.single i 1)) hinv.fderiv
      simp only [smul_apply, smul_eq_mul] at h1
      rw [h1, show (ρ x ^ 2)⁻¹ = φ x ^ 2 from by simp [φ, ρ]]
  have hD2sum : φ x • (∑ i : Fin 4, e42Sign i •
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)) =
      φ x ^ 2 • ((-2 : ℝ) • ∑ i : Fin 4, (e42Sign i * fderiv ℝ ρ x (Pi.single i 1)) •
          fderiv ℝ f x (Pi.single i 1) + 4 • fderiv ℝ f x (g x)) := by
    rw [Finset.smul_sum]
    have hterm : ∀ i : Fin 4, φ x • (e42Sign i •
        fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)) =
        φ x ^ 2 • ((-2 * (e42Sign i * fderiv ℝ ρ x (Pi.single i 1))) •
          fderiv ℝ f x (Pi.single i 1) + fderiv ℝ f x (g x)) := fun i ↦ by
      have hkos := conformal_koszul_sndFDeriv isCausalSignVec_e42Sign (hfC.of_le (by norm_num))
        hU hf hx (Pi.single i 1) (Pi.single i 1)
      change ρ x • fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1) = _ at hkos
      rw [signedInner_pi_single] at hkos; simp only [ite_true] at hkos
      have hsm := congrArg (fun v : Fin 4 → ℝ ↦ φ x ^ 2 • v) hkos
      have hφpos : 0 < φ x := Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hx))
      have hφ2ρ : φ x ^ 2 * ρ x = φ x := by
        change φ x ^ 2 * (φ x)⁻¹ = φ x; field_simp [hφpos.ne']
      rw [smul_smul, hφ2ρ] at hsm
      dsimp only [ρ, g] at hsm ⊢
      rw [smul_comm, hsm, smul_comm (e42Sign i) (φ x ^ 2)]; congr 1
      simp only [smul_add, smul_sub, smul_smul]
      have h1 : e42Sign i * e42Sign i = 1 := isCausalSignVec_e42Sign.mul_self i
      rw [h1]; module
    simp_rw [hterm]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
    congr 1; simp_rw [← smul_smul (-2 : ℝ), ← Finset.smul_sum]
  have hgexp : g x = ∑ i : Fin 4, (e42Sign i * fderiv ℝ ρ x (Pi.single i 1)) • Pi.single i 1 := by
    ext j; simp [g, pseudoGrad_apply, Finset.sum_apply, Pi.single_apply]
  have hcancel : φ x * fderiv ℝ u (f x) (∑ i : Fin 4, e42Sign i •
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)) +
      ∑ i : Fin 4, e42Sign i * (2 * fderiv ℝ φ x (Pi.single i 1) *
        fderiv ℝ (u ∘ f) x (Pi.single i 1)) = 0 := by
    have hL : φ x * fderiv ℝ u (f x) (∑ i : Fin 4, e42Sign i •
        fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)) =
        fderiv ℝ u (f x) (φ x • ∑ i : Fin 4, e42Sign i •
          fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)) := by
      rw [map_smul, smul_eq_mul]
    have hg_val : fderiv ℝ u (f x) (fderiv ℝ f x (g x)) =
        ∑ i : Fin 4, (e42Sign i * fderiv ℝ ρ x (Pi.single i 1)) *
          fderiv ℝ u (f x) (fderiv ℝ f x (Pi.single i 1)) := by
      conv_lhs => rw [hgexp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, map_smul, smul_eq_mul]
    have huf_val : ∀ i : Fin 4, fderiv ℝ (u ∘ f) x (Pi.single i 1) =
        fderiv ℝ u (f x) (fderiv ℝ f x (Pi.single i 1)) := fun i ↦ by
      rw [fderiv_comp x (hu.differentiableAt (by norm_num)) (hf.differentiableAt hx),
        ContinuousLinearMap.comp_apply]
    rw [hL, hD2sum, map_smul, map_add, map_smul, map_nsmul, map_sum]
    simp_rw [map_smul, smul_eq_mul, hDφ, huf_val]
    rw [hg_val, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum (a := (4 : ℝ)),
      Finset.mul_sum (a := (-2 : ℝ)), ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; ring
  rw [hsum_comp, add_assoc, hcancel, add_zero]
  have hlam : φ x * lam x = (if 0 < lam x then (1 : ℝ) else -1) * Real.sqrt |lam x| ^ 3 := by
    rcases lt_or_gt_of_ne (hf.lam_ne_zero hx) with hneg | hpos
    · simp only [not_lt.mpr hneg.le, ↓reduceIte]
      have hsq : Real.sqrt |lam x| ^ 2 = -lam x := by
        rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg hneg]
      calc φ x * lam x = Real.sqrt |lam x| * (-(Real.sqrt |lam x| ^ 2)) := by rw [hsq]; ring
        _ = -1 * Real.sqrt |lam x| ^ 3 := by ring
    · simp only [hpos, ↓reduceIte]
      have hsq : Real.sqrt |lam x| ^ 2 = lam x := by
        rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hpos]
      calc φ x * lam x = Real.sqrt |lam x| * Real.sqrt |lam x| ^ 2 := by rw [hsq]
        _ = 1 * Real.sqrt |lam x| ^ 3 := by ring
  rw [← mul_assoc, hlam]

/-- Ultrahyperbolic harmonicity is preserved under conformal pullbacks weighted by `√|lam|`:
`□_{2,2}(√|lam| · (u ∘ f))(x) = 0 ↔ □_{2,2} u(f x) = 0`. -/
theorem ultrahyperbolicLaplacian_conformal_weight_eq_zero
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {U : Set (Fin 4 → ℝ)} {lam : (Fin 4 → ℝ) → ℝ}
    (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U)
    (hf : IsPseudoConformalOn e42Sign f U lam) {u : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hx : x ∈ U) (hu : ContDiffAt ℝ 2 u (f x)) :
    ultrahyperbolicLaplacian (fun y ↦ Real.sqrt |lam y| * u (f y)) x = 0 ↔
      ultrahyperbolicLaplacian u (f x) = 0 := by
  rw [ultrahyperbolicLaplacian_conformal_weight hfC hU hf hx hu]
  have hsgn : (if 0 < lam x then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hsq : Real.sqrt |lam x| ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hx))).ne'
  rw [mul_eq_zero, or_iff_right (mul_ne_zero hsgn hsq)]

end UltrahyperbolicInvariance

section Witnesses

/-- Ultrahyperbolic inversion `x ↦ (e42NormSq x)⁻¹ • x` on `Fin 4 → ℝ`. -/
noncomputable def e42Inversion (x : Fin 4 → ℝ) : Fin 4 → ℝ := (e42NormSq x)⁻¹ • x

/-- Definitional unfolding of `PseudoEuclidean.e42Inversion`. -/
theorem e42Inversion_def (x : Fin 4 → ℝ) : e42Inversion x = (e42NormSq x)⁻¹ • x := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.e42Inversion`. -/
@[simp, grind =] theorem e42Inversion_apply (x : Fin 4 → ℝ) (i : Fin 4) :
    e42Inversion x i = (e42NormSq x)⁻¹ * x i := rfl

/-- Smoothness (`C³`) of `e42Inversion` away from the null cone `{x | ‖x‖² ≠ 0}`. -/
theorem contDiffOn_e42Inversion :
    ContDiffOn ℝ 3 e42Inversion {x : Fin 4 → ℝ | e42NormSq x ≠ 0} :=
  ((contDiff_signedNormSq e42Sign).contDiffOn.inv fun _ hx ↦ hx).smul contDiffOn_id

/-- Local non-affine conformal witness: `e42Inversion` is pseudo-conformal on
`{x | e42NormSq x ≠ 0}` with conformal factor `x ↦ (e42NormSq x)⁻¹ ^ 2`. -/
theorem isPseudoConformalOn_e42Inversion :
    IsPseudoConformalOn e42Sign e42Inversion {x : Fin 4 → ℝ | e42NormSq x ≠ 0}
      (fun x ↦ (e42NormSq x)⁻¹ ^ 2) := by
  intro x hx
  have hQ : HasFDerivAt e42NormSq (signedInnerPairCLM e42Sign x x
      (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))) x :=
    hasFDerivAt_signedNormSq e42Sign (hasFDerivAt_id x)
  have hinv : HasFDerivAt e42Inversion (((e42NormSq x)⁻¹ • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) +
      ((-(e42NormSq x ^ 2)⁻¹) • signedInnerPairCLM e42Sign x x
        (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))
        (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))).smulRight x) x :=
    ((hasDerivAt_inv hx).comp_hasFDerivAt x hQ).smul (hasFDerivAt_id x)
  have hfd : ∀ v, fderiv ℝ e42Inversion x v =
      (e42NormSq x)⁻¹ • v - (2 * (e42NormSq x)⁻¹ ^ 2 * e42Inner x v) • x := fun v ↦ by
    rw [hinv.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, signedInnerPairCLM_apply, e42Inner_def,
      signedInner_comm e42Sign v x, smul_eq_mul]
    rw [← smul_smul]; module
  refine ⟨hinv.differentiableAt, pow_ne_zero 2 (inv_ne_zero hx), fun v w ↦ ?_⟩
  rw [hfd v, hfd w]
  simp only [signedInner_sub_left, signedInner_sub_right, signedInner_smul_left,
    signedInner_smul_right, ← e42Inner_def, ← signedNormSq_def, ← e42NormSq_def,
    signedInner_comm e42Sign v x]
  have heq : e42NormSq x * (e42NormSq x)⁻¹ = 1 := mul_inv_cancel₀ hx
  ring_nf
  have h0 : (e42NormSq x)⁻¹ ^ 4 * e42NormSq x = (e42NormSq x)⁻¹ ^ 3 := by
    calc (e42NormSq x)⁻¹ ^ 4 * e42NormSq x
        = (e42NormSq x)⁻¹ ^ 3 * (e42NormSq x * (e42NormSq x)⁻¹) := by ring
      _ = (e42NormSq x)⁻¹ ^ 3 := by rw [heq, mul_one]
  linear_combination 4 * (e42Inner x v * e42Inner x w) * h0

/-- Non-affinity witness: `e42Inversion` is not the restriction of any affine map
`x ↦ R.mulVec x + v₀` on `{x | e42NormSq x ≠ 0}`. -/
theorem not_exists_affine_e42Inversion :
    ¬ ∃ (R : Matrix (Fin 4) (Fin 4) ℝ) (v₀ : Fin 4 → ℝ),
      ∀ x ∈ {x : Fin 4 → ℝ | e42NormSq x ≠ 0}, e42Inversion x = R.mulVec x + v₀ := by
  rintro ⟨R, v₀, h⟩
  have h1 := congrFun (h ![1, 0, 0, 0] (by simp [e42NormSq_apply])) 0
  have hm1 := congrFun (h ![-1, 0, 0, 0] (by simp [e42NormSq_apply])) 0
  have h2 := congrFun (h ![2, 0, 0, 0] (by simp [e42NormSq_apply])) 0
  have hR1 : R.mulVec (![-1, 0, 0, 0] : Fin 4 → ℝ) = -(R.mulVec (![1, 0, 0, 0] : Fin 4 → ℝ)) := by
    rw [show (![-1, 0, 0, 0] : Fin 4 → ℝ) = (-1 : ℝ) • (![1, 0, 0, 0] : Fin 4 → ℝ) from by
      ext i; fin_cases i <;> simp, Matrix.mulVec_smul]; simp
  have hR2 : R.mulVec (![2, 0, 0, 0] : Fin 4 → ℝ) =
      (2 : ℝ) • (R.mulVec (![1, 0, 0, 0] : Fin 4 → ℝ)) := by
    rw [show (![2, 0, 0, 0] : Fin 4 → ℝ) = (2 : ℝ) • (![1, 0, 0, 0] : Fin 4 → ℝ) from by
      ext i; fin_cases i <;> simp, Matrix.mulVec_smul]
  rw [hR1] at hm1; rw [hR2] at h2
  simp only [e42Inversion_apply, e42NormSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1 hm1 h2
  norm_num at h1 hm1 h2; linarith

/-- Sharpness witness: replacing the conformal weight `|λ|^{1/2}` by `|λ|` fails conformal
invariance of `□_{2,2}` on `e42Inversion` at `x₀ = ![1, 0, 0, 0]`
(`□_{2,2}(|λ| · 1)(x₀) = 8 ≠ 0`). -/
theorem exists_ultrahyperbolicLaplacian_abs_weight_ne :
    let x₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
    let u : (Fin 4 → ℝ) → ℝ := fun _ ↦ 1
    let lam : (Fin 4 → ℝ) → ℝ := fun y ↦ (e42NormSq y)⁻¹ ^ 2
    ultrahyperbolicLaplacian (fun y ↦ |lam y| * u (e42Inversion y)) x₀ = 8 ∧
      ultrahyperbolicLaplacian (fun y ↦ |lam y| * u (e42Inversion y)) x₀ ≠
        (if 0 < lam x₀ then (1 : ℝ) else -1) * |lam x₀| ^ 3 *
          ultrahyperbolicLaplacian u (e42Inversion x₀) := by
  intro x₀ u lam
  have hfn : (fun y ↦ |lam y| * u (e42Inversion y)) = fun y ↦ (e42NormSq y)⁻¹ ^ 2 := by
    ext y; simp [lam, u]
  have hQopen : IsOpen {y : Fin 4 → ℝ | e42NormSq y ≠ 0} :=
    isOpen_ne.preimage (contDiff_signedNormSq (n := 0) e42Sign).continuous
  have hC2 : ContDiffAt ℝ 2 (fun y ↦ (e42NormSq y)⁻¹ ^ 2) x₀ :=
    (((contDiff_signedNormSq e42Sign).contDiffOn.inv fun _ hy ↦ hy).pow 2).contDiffAt
      (hQopen.mem_nhds (by simp [x₀, e42NormSq_apply]))
  have h_quad : ∀ s : ℝ, s = 1 ∨ s = -1 →
      iteratedDeriv 2 (fun t : ℝ ↦ (1 + s * t ^ 2)⁻¹ ^ 2) 0 = -4 * s := by
    intro s hs
    have hopen : IsOpen {t : ℝ | 1 + s * t ^ 2 ≠ 0} := isOpen_ne.preimage (by fun_prop)
    have hev : deriv (fun t : ℝ ↦ (1 + s * t ^ 2)⁻¹ ^ 2) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ -4 * s * t / (1 + s * t ^ 2) ^ 3 := by
      filter_upwards [hopen.mem_nhds (by norm_num : (1 + s * (0 : ℝ) ^ 2) ≠ 0)] with t ht
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 + s * r ^ 2) (0 + s * (↑2 * t ^ (2 - 1))) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_pow 2 t).const_mul s)
      have h2 := ((hasDerivAt_inv ht).comp t h1).pow 2
      rw [show (fun t ↦ (1 + s * t ^ 2)⁻¹ ^ 2) =
        (((fun y : ℝ ↦ y⁻¹) ∘ fun r ↦ 1 + s * r ^ 2) ^ 2) from rfl, h2.deriv]
      simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [ht]; ring
    have hnum : HasDerivAt (fun t : ℝ ↦ -4 * s * t) (-4 * s) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-4 * s)
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + s * t ^ 2) ^ 3) 0 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 + s * r ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
          ((hasDerivAt_pow 2 (0 : ℝ)).const_mul s)
      simpa using h1.fun_pow 3
    have hdiv := hnum.fun_div hden (by norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hdiv.deriv]; norm_num
  have h0 : iteratedDeriv 2
      (fun t : ℝ ↦ (e42NormSq (Function.update x₀ 0 t))⁻¹ ^ 2) (x₀ 0) = 20 := by
    have hfn0 : (fun t : ℝ ↦ (e42NormSq (Function.update x₀ 0 t))⁻¹ ^ 2) =
        fun t ↦ (t ^ 2)⁻¹ ^ 2 := by ext t; simp [x₀, e42NormSq_apply, Function.update]
    have hev0 : deriv (fun t : ℝ ↦ (t ^ 2)⁻¹ ^ 2) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ -4 * t ^ (-5 : ℤ) := by
      filter_upwards [eventually_ne_nhds one_ne_zero] with t ht
      have heq : (fun r : ℝ ↦ (r ^ 2)⁻¹ ^ 2) =ᶠ[𝓝 t] fun r ↦ r ^ (-4 : ℤ) := by
        filter_upwards [eventually_ne_nhds ht] with r _
        rw [inv_pow, ← pow_mul, zpow_neg]; norm_num
      rw [heq.deriv_eq, (hasDerivAt_zpow (-4) t (Or.inl ht)).deriv]; norm_num
    rw [hfn0, show x₀ 0 = 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev0.deriv_eq,
      ((hasDerivAt_zpow (-5) (1 : ℝ) (Or.inl one_ne_zero)).const_mul (-4 : ℝ)).deriv]
    norm_num
  have h1 : iteratedDeriv 2
      (fun t : ℝ ↦ (e42NormSq (Function.update x₀ 1 t))⁻¹ ^ 2) (x₀ 1) = -4 := by
    have hfn1 : (fun t : ℝ ↦ (e42NormSq (Function.update x₀ 1 t))⁻¹ ^ 2) =
        fun t ↦ (1 + 1 * t ^ 2)⁻¹ ^ 2 := by ext t; simp [x₀, e42NormSq_apply, Function.update]
    rw [hfn1, show x₀ 1 = 0 from rfl, h_quad 1 (Or.inl rfl)]; norm_num
  have h2 : iteratedDeriv 2
      (fun t : ℝ ↦ (e42NormSq (Function.update x₀ 2 t))⁻¹ ^ 2) (x₀ 2) = 4 := by
    have hfn2 : (fun t : ℝ ↦ (e42NormSq (Function.update x₀ 2 t))⁻¹ ^ 2) =
        fun t ↦ (1 + (-1) * t ^ 2)⁻¹ ^ 2 := by
      ext t; simp [x₀, e42NormSq_apply, Function.update]; ring
    rw [hfn2, show x₀ 2 = 0 from rfl, h_quad (-1) (Or.inr rfl)]; norm_num
  have h3 : iteratedDeriv 2
      (fun t : ℝ ↦ (e42NormSq (Function.update x₀ 3 t))⁻¹ ^ 2) (x₀ 3) = 4 := by
    have hfn3 : (fun t : ℝ ↦ (e42NormSq (Function.update x₀ 3 t))⁻¹ ^ 2) =
        fun t ↦ (1 + (-1) * t ^ 2)⁻¹ ^ 2 := by
      ext t; simp [x₀, e42NormSq_apply, Function.update]; ring
    rw [hfn3, show x₀ 3 = 0 from rfl, h_quad (-1) (Or.inr rfl)]; norm_num
  have hval : ultrahyperbolicLaplacian (fun y ↦ |lam y| * u (e42Inversion y)) x₀ = 8 := by
    rw [hfn, ultrahyperbolicLaplacian_def,
      pseudoEuclLaplacian_eq_sum_iteratedDeriv_two e42Sign hC2, Fin.sum_univ_four, e42Sign_zero,
      e42Sign_one, e42Sign_two, e42Sign_three, h0, h1, h2, h3]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, show ultrahyperbolicLaplacian u (e42Inversion x₀) = 0 from
    pseudoEuclLaplacian_const e42Sign 1 _, mul_zero]; norm_num

end Witnesses

end PseudoEuclidean
