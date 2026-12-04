module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator

import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation

/-!
# Fricke and Atkin–Lehner Biholomorphic Involutions on Modular Curves

This module constructs and establishes the algebraic and geometric properties of the Fricke and
Atkin–Lehner biholomorphic involutions on the compactified congruence modular curves
$X_0(N) := ((\Gamma_0(N)).\mathrm{map}\;\mathrm{sl2zToPSL2R}).\mathrm{CompactifiedQuotient}$ and
$X_1(N) := ((\Gamma_1(N)).\mathrm{map}\;\mathrm{sl2zToPSL2R}).\mathrm{CompactifiedQuotient}$.

Projecting the positive-determinant Fricke matrix $W_N = \begin{psmallmatrix} 0 & -1 \\ N & 0
\end{psmallmatrix} \in \mathrm{GL}_2^+(\mathbb{R})$ to $w_N \in \mathrm{PSL}_2(\mathbb{R})$ yields
an order-$2$ element normalizing the effective images of both $\Gamma_0(N)$ and $\Gamma_1(N)$,
descending to involutive biholomorphisms $W_N^{(0)}$ on $X_0(N)$ and $W_N^{(1)}$ on $X_1(N)$ that
commute with $X_1(N) \to X_0(N)$ and exchange the cusps $\infty$ and $0$ (making $W_N^{(0)}$
non-trivial for all $N \ge 2$). More generally, for every exact divisor $Q \parallel N$, any
Atkin–Lehner matrix $M$ of determinant $Q$ projects to $w_Q \in \mathrm{PSL}_2(\mathbb{R})$
normalizing $\overline{\Gamma_0(N)}$ with $w_Q^2 \in \overline{\Gamma_0(N)}$, inducing a
matrix-choice-independent involutive biholomorphism $W_Q^{(0)}$ on $X_0(N)$ satisfying
$W_1^{(0)} = \mathrm{id}$, $W_N^{(0)} = \text{Fricke}$, and $W_Q^{(0)} \circ W_R^{(0)} =
W_{Q R}^{(0)}$ for coprime exact divisors $Q, R \parallel N$.

## Main declarations

* `ModularCurve.AtkinLehner.frickePSL2R`, `ModularCurve.AtkinLehner.frickeBiholomorphGamma0`, and
  `ModularCurve.AtkinLehner.frickeBiholomorphGamma1`: projective Fricke involution
  $w_N \in \mathrm{PSL}_2(\mathbb{R})$ and the induced involutive biholomorphisms
  $W_N^{(0)} : X_0(N) \xrightarrow{\sim} X_0(N)$ and
  $W_N^{(1)} : X_1(N) \xrightarrow{\sim} X_1(N)$, together with covering compatibility
  `ModularCurve.AtkinLehner.compactifiedQuotientMap_frickeBiholomorphGamma1`, cusp exchange
  `ModularCurve.AtkinLehner.frickeBiholomorphGamma0_cusp_infty`, and non-triviality
  `ModularCurve.AtkinLehner.frickeBiholomorphGamma0_ne_refl` for $N \ge 2$.
* `ModularCurve.AtkinLehner.atkinLehnerPSL2R`,
  `ModularCurve.AtkinLehner.atkinLehnerBiholomorphOfMatrix`, and
  `ModularCurve.AtkinLehner.atkinLehnerBiholomorphGamma0`: projective Atkin–Lehner elements
  $w_Q \in \mathrm{PSL}_2(\mathbb{R})$, matrix-choice-independent biholomorphisms
  $W_Q^{(0)} : X_0(N) \xrightarrow{\sim} X_0(N)$ for exact divisors $Q \parallel N$, involutivity,
  specializations at $Q = 1$ and $Q = N$, and coprime multiplicativity
  `ModularCurve.AtkinLehner.atkinLehnerBiholomorphGamma0_trans_of_coprime` and
  `ModularCurve.AtkinLehner.atkinLehnerBiholomorphGamma0_comp_of_coprime`.
-/

public noncomputable section

open CongruenceSubgroup Function Matrix Matrix.SpecialLinearGroup MulAction Set Subgroup
  Subgroup.CompactifiedQuotient TauCeti TauCeti.Subgroup.CuspDatum UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Pointwise TauCeti.ExactDivisor

namespace ModularCurve.AtkinLehner

private theorem compactifiedQuotientConj_congr {Γ Γ' : Subgroup PSL(2, ℝ)} {g₁ g₂ : PSL(2, ℝ)}
    (hg : g₁ = g₂) (h₁ : ConjAct.toConjAct g₁ • Γ = Γ') (h₂ : ConjAct.toConjAct g₂ • Γ = Γ') :
    compactifiedQuotientConj h₁ = compactifiedQuotientConj h₂ := by subst hg; rfl

private theorem conjBiholomorph_eq_of_mul_inv_mem {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {g₁ g₂ : PSL(2, ℝ)} (h₁ : ConjAct.toConjAct g₁ • Γ = Γ) (h₂ : ConjAct.toConjAct g₂ • Γ = Γ)
    (hmem : g₂ * g₁⁻¹ ∈ Γ) :
    conjBiholomorph h₁ = conjBiholomorph h₂ := by
  refine Diffeomorph.ext fun x ↦ ?_
  rw [coe_conjBiholomorph, coe_conjBiholomorph]
  have hnorm : ConjAct.toConjAct (g₂ * g₁⁻¹) • Γ = Γ := by
    have h₁' := h₁.symm; conv_lhs => rw [h₁']
    rw [map_mul, map_inv, mul_smul, inv_smul_smul, h₂]
  have hcomp := compactifiedQuotientConj_comp h₁ hnorm
  rw [compactifiedQuotientConj_of_mem hmem hnorm] at hcomp
  have hfg : compactifiedQuotientConj h₁ x =
      compactifiedQuotientConj (by rw [map_mul, mul_smul, h₁, hnorm]) x := by
    simpa using congrFun hcomp x
  exact hfg.trans (congrFun (compactifiedQuotientConj_congr (by group) _ h₂) x)

private theorem mapGL_mem_glPos (γ : SL(2, ℤ)) : mapGL ℝ γ ∈ Matrix.GLPos (Fin 2) ℝ := by
  rw [Matrix.mem_glpos, Matrix.GeneralLinearGroup.val_det_apply, mapGL_coe_matrix,
    ((Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ)) γ).prop]
  exact zero_lt_one

private theorem glPosToPSL2R_mapGL (γ : SL(2, ℤ)) :
    glPosToPSL2R ⟨mapGL ℝ γ, mapGL_mem_glPos γ⟩ = sl2zToPSL2R γ :=
  eq_of_smul_eq_smul (α := ℍ) fun τ ↦ by rw [glPosToPSL2R_smul, sl2zToPSL2R_smul]; rfl

/-- Projective image $w_N \in \mathrm{PSL}_2(\mathbb{R})$ of the Fricke matrix $W_N \in
\mathrm{GL}_2^+(\mathbb{R})$. -/
def frickePSL2R (N : ℕ) [NeZero N] : PSL(2, ℝ) :=
  glPosToPSL2R ⟨frickeGL ℝ N, (Matrix.mem_glpos _).mpr val_det_frickeGL_pos⟩

/-- Unfolded definition of `ModularCurve.AtkinLehner.frickePSL2R`. -/
theorem frickePSL2R_def (N : ℕ) [NeZero N] :
    frickePSL2R N =
      glPosToPSL2R ⟨frickeGL ℝ N, (Matrix.mem_glpos _).mpr val_det_frickeGL_pos⟩ := by rfl

/-- `frickePSL2R N` acts on $\mathbb{H}$ as `frickeGL ℝ N` ($\tau \mapsto -1 / (N\tau)$). -/
theorem frickePSL2R_smul (N : ℕ) [NeZero N] (τ : ℍ) :
    frickePSL2R N • τ = frickeGL ℝ N • τ := glPosToPSL2R_smul _ τ

/-- In $\mathrm{PSL}_2(\mathbb{R})$, $w_N^2 = 1$. -/
@[simp]
theorem frickePSL2R_sq (N : ℕ) [NeZero N] : frickePSL2R N ^ 2 = 1 := by
  refine eq_of_smul_eq_smul (α := ℍ) fun τ ↦ ?_
  rw [sq, mul_smul, frickePSL2R_smul, frickePSL2R_smul, ← mul_smul, ← sq, frickeGL_sq, one_smul]
  have h1 : (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (-(N : ℝ)) (neg_ne_zero.mpr (NeZero.ne _))) : GL (Fin 2) ℝ) • τ =
      (1 : GL (Fin 2) ℝ) • τ := by
    refine smul_eq_smul_of_coe_eq_smul (c := -(N : ℝ)) ?_ τ
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  rw [h1, one_smul]

/-- In $\mathrm{PSL}_2(\mathbb{R})$, $w_N^{-1} = w_N$. -/
@[simp]
theorem frickePSL2R_inv (N : ℕ) [NeZero N] : (frickePSL2R N)⁻¹ = frickePSL2R N :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using frickePSL2R_sq N)

private theorem frickePSL2R_mul_sl2zToPSL2R {N : ℕ} [NeZero N] (σ : ↥(Gamma0 N)) :
    frickePSL2R N * sl2zToPSL2R (σ : SL(2, ℤ)) =
      sl2zToPSL2R (frickeConjSL σ) * frickePSL2R N := by
  let w : GL(2, ℝ)⁺ := ⟨frickeGL ℝ N, (Matrix.mem_glpos _).mpr val_det_frickeGL_pos⟩
  have hpsl := congrArg glPosToPSL2R (Subtype.ext (frickeGL_mul_mapGL ℝ σ) :
    w * ⟨mapGL ℝ (σ : SL(2, ℤ)), mapGL_mem_glPos _⟩ =
      ⟨mapGL ℝ (frickeConjSL σ), mapGL_mem_glPos _⟩ * w)
  rwa [map_mul, map_mul, glPosToPSL2R_mapGL, glPosToPSL2R_mapGL] at hpsl

private theorem conjAct_frickePSL2R_smul_map_of_preserved {N : ℕ} [NeZero N]
    {H : Subgroup SL(2, ℤ)} (hH0 : H ≤ Gamma0 N)
    (hpres : ∀ (σ : SL(2, ℤ)) (hσ : σ ∈ H), frickeConjSL ⟨σ, hH0 hσ⟩ ∈ H) :
    ConjAct.toConjAct (frickePSL2R N) • H.map sl2zToPSL2R = H.map sl2zToPSL2R := by
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.mem_map]
  refine ⟨fun ⟨σ, hσ, hσy⟩ ↦ ⟨frickeConjSL ⟨σ, hH0 hσ⟩, hpres σ hσ, ?_⟩,
    fun ⟨σ, hσ, hy⟩ ↦ ⟨frickeConjSL ⟨σ, hH0 hσ⟩, hpres σ hσ, ?_⟩⟩
  · have h1 := frickePSL2R_mul_sl2zToPSL2R ⟨σ, hH0 hσ⟩; dsimp only at h1
    calc sl2zToPSL2R (frickeConjSL ⟨σ, hH0 hσ⟩)
        = (sl2zToPSL2R (frickeConjSL ⟨σ, hH0 hσ⟩) * frickePSL2R N) * (frickePSL2R N)⁻¹ := by group
      _ = frickePSL2R N * ((frickePSL2R N)⁻¹ * y * frickePSL2R N) * (frickePSL2R N)⁻¹ := by
          rw [← h1, hσy, mul_assoc]
      _ = (frickePSL2R N ^ 2) * y * (frickePSL2R N ^ 2) := by
          rw [frickePSL2R_inv]; simp [sq, mul_assoc]
      _ = y := by rw [frickePSL2R_sq, one_mul, mul_one]
  · subst hy
    have h1 := frickePSL2R_mul_sl2zToPSL2R ⟨σ, hH0 hσ⟩; dsimp only at h1
    rw [frickePSL2R_inv, h1, mul_assoc, ← sq, frickePSL2R_sq, mul_one]

/-- Conjugation by `frickePSL2R N` normalizes the effective image of $\Gamma_0(N)$. -/
theorem conjAct_frickePSL2R_smul_map_Gamma0 (N : ℕ) [NeZero N] :
    ConjAct.toConjAct (frickePSL2R N) • (Gamma0 N).map sl2zToPSL2R =
      (Gamma0 N).map sl2zToPSL2R :=
  conjAct_frickePSL2R_smul_map_of_preserved le_rfl fun σ hσ ↦ frickeConjSL_mem_Gamma0 ⟨σ, hσ⟩

/-- Conjugation by `frickePSL2R N` normalizes the effective image of $\Gamma_1(N)$. -/
theorem conjAct_frickePSL2R_smul_map_Gamma1 (N : ℕ) [NeZero N] :
    ConjAct.toConjAct (frickePSL2R N) • (Gamma1 N).map sl2zToPSL2R =
      (Gamma1 N).map sl2zToPSL2R :=
  conjAct_frickePSL2R_smul_map_of_preserved (Gamma1_in_Gamma0 N) frickeConjSL_mem_Gamma1

/-- The Fricke biholomorphic involution $W_N^{(0)} : X_0(N) \xrightarrow{\sim} X_0(N)$. -/
def frickeBiholomorphGamma0 (N : ℕ) [NeZero N] :
    ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient :=
  conjBiholomorph (conjAct_frickePSL2R_smul_map_Gamma0 N)

/-- Unfolded `conjBiholomorph` definition of
`ModularCurve.AtkinLehner.frickeBiholomorphGamma0`. -/
theorem frickeBiholomorphGamma0_def (N : ℕ) [NeZero N] :
    frickeBiholomorphGamma0 N = conjBiholomorph (conjAct_frickePSL2R_smul_map_Gamma0 N) := by rfl

/-- Composing `frickeBiholomorphGamma0 N` with itself gives the identity biholomorphism of
$X_0(N)$. -/
@[simp]
theorem frickeBiholomorphGamma0_trans_self (N : ℕ) [NeZero N] :
    (frickeBiholomorphGamma0 N).trans (frickeBiholomorphGamma0 N) =
      Diffeomorph.refl 𝓘(ℂ) ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient ∞ := by
  rw [frickeBiholomorphGamma0_def, conjBiholomorph_trans]
  have h1 : ConjAct.toConjAct (1 : PSL(2, ℝ)) • (Gamma0 N).map sl2zToPSL2R =
      (Gamma0 N).map sl2zToPSL2R := one_smul _ _
  rw [conjBiholomorph_eq_of_mul_inv_mem _ h1, conjBiholomorph_one]
  rw [one_mul, ← sq, frickePSL2R_sq, inv_one]; exact one_mem _

/-- The inverse biholomorphism `(frickeBiholomorphGamma0 N).symm` equals
`frickeBiholomorphGamma0 N`. -/
@[simp]
theorem frickeBiholomorphGamma0_symm (N : ℕ) [NeZero N] :
    (frickeBiholomorphGamma0 N).symm = frickeBiholomorphGamma0 N :=
  Diffeomorph.ext fun x ↦ (frickeBiholomorphGamma0 N).symm_apply_eq.mpr
    (DFunLike.congr_fun (frickeBiholomorphGamma0_trans_self N) x).symm

/-- `frickeBiholomorphGamma0 N` is an involution on $X_0(N)$. -/
theorem frickeBiholomorphGamma0_involutive (N : ℕ) [NeZero N] :
    Function.Involutive (frickeBiholomorphGamma0 N) :=
  DFunLike.congr_fun (frickeBiholomorphGamma0_trans_self N)

/-- The Fricke biholomorphic involution $W_N^{(1)} : X_1(N) \xrightarrow{\sim} X_1(N)$. -/
def frickeBiholomorphGamma1 (N : ℕ) [NeZero N] :
    ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  conjBiholomorph (conjAct_frickePSL2R_smul_map_Gamma1 N)

/-- Unfolded `conjBiholomorph` definition of
`ModularCurve.AtkinLehner.frickeBiholomorphGamma1`. -/
theorem frickeBiholomorphGamma1_def (N : ℕ) [NeZero N] :
    frickeBiholomorphGamma1 N = conjBiholomorph (conjAct_frickePSL2R_smul_map_Gamma1 N) := by rfl

/-- Composing `frickeBiholomorphGamma1 N` with itself gives the identity biholomorphism of
$X_1(N)$. -/
@[simp]
theorem frickeBiholomorphGamma1_trans_self (N : ℕ) [NeZero N] :
    (frickeBiholomorphGamma1 N).trans (frickeBiholomorphGamma1 N) =
      Diffeomorph.refl 𝓘(ℂ) ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient ∞ := by
  rw [frickeBiholomorphGamma1_def, conjBiholomorph_trans]
  have h1 : ConjAct.toConjAct (1 : PSL(2, ℝ)) • (Gamma1 N).map sl2zToPSL2R =
      (Gamma1 N).map sl2zToPSL2R := one_smul _ _
  rw [conjBiholomorph_eq_of_mul_inv_mem _ h1, conjBiholomorph_one]
  rw [one_mul, ← sq, frickePSL2R_sq, inv_one]; exact one_mem _

/-- The inverse biholomorphism `(frickeBiholomorphGamma1 N).symm` equals
`frickeBiholomorphGamma1 N`. -/
@[simp]
theorem frickeBiholomorphGamma1_symm (N : ℕ) [NeZero N] :
    (frickeBiholomorphGamma1 N).symm = frickeBiholomorphGamma1 N :=
  Diffeomorph.ext fun x ↦ (frickeBiholomorphGamma1 N).symm_apply_eq.mpr
    (DFunLike.congr_fun (frickeBiholomorphGamma1_trans_self N) x).symm

/-- `frickeBiholomorphGamma1 N` is an involution on $X_1(N)$. -/
theorem frickeBiholomorphGamma1_involutive (N : ℕ) [NeZero N] :
    Function.Involutive (frickeBiholomorphGamma1 N) :=
  DFunLike.congr_fun (frickeBiholomorphGamma1_trans_self N)

/-- The Fricke involutions on $X_1(N)$ and $X_0(N)$ commute with $X_1(N) \to X_0(N)$. -/
theorem compactifiedQuotientMap_frickeBiholomorphGamma1 (N : ℕ) [NeZero N]
    (x : ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient) :
    compactifiedQuotientMap (Subgroup.map_mono (Gamma1_in_Gamma0 N))
        (frickeBiholomorphGamma1 N x) =
      frickeBiholomorphGamma0 N
        (compactifiedQuotientMap (Subgroup.map_mono (Gamma1_in_Gamma0 N)) x) := by
  rw [frickeBiholomorphGamma1_def, frickeBiholomorphGamma0_def, coe_conjBiholomorph,
    coe_conjBiholomorph]
  exact compactifiedQuotientMap_compactifiedQuotientConj _ _ _ _ x

/-- On $X_0(N)$, the Fricke involution maps $[1 \cdot \infty]$ to $[S \cdot \infty]$. -/
theorem frickeBiholomorphGamma0_cusp_infty (N : ℕ) [NeZero N] :
    frickeBiholomorphGamma0 N (.ofCusp ((Gamma0 N).cuspOrbitOfSL2Z 1)) =
      .ofCusp ((Gamma0 N).cuspOrbitOfSL2Z ModularGroup.S) := by
  have hsmul : frickePSL2R N • (OnePoint.infty : OnePoint ℝ) =
      sl2zToPSL2R ModularGroup.S • (OnePoint.infty : OnePoint ℝ) := by
    have hsqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
    rw [frickePSL2R_def, glPosToPSL2R_apply, OnePoint.pslMk_smul, sl2zToPSL2R_apply,
      OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    simp [glPosToSL2R_coe_matrix, Matrix.GeneralLinearGroup.val_det_apply, coe_frickeGL,
      ModularGroup.coe_S, hsqrt, NeZero.ne N]
  rw [frickeBiholomorphGamma0_def, coe_conjBiholomorph, compactifiedQuotientConj_ofCusp]
  congr 1; apply Subtype.ext
  have h1 : (Gamma0 N).cuspOrbitOfSL2Z 1 =
      ((Gamma0 N).map sl2zToPSL2R).cuspOrbitMk
        ⟨sl2zToPSL2R 1 • OnePoint.infty,
          mem_cuspPoints.mpr ((Gamma0 N).isCuspPoint_map_sl2zToPSL2R_smul_infty 1)⟩ :=
    Subtype.ext (by rw [cuspOrbitOfSL2Z_val, cuspOrbitMk_val])
  rw [h1, cuspOrbitConjEquiv_cuspOrbitMk, cuspOrbitMk_val, cuspOrbitOfSL2Z_val]
  simp [hsmul]

/-- For every level $N \ge 2$, `frickeBiholomorphGamma0 N` is non-trivial on $X_0(N)$. -/
theorem frickeBiholomorphGamma0_ne_refl {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    frickeBiholomorphGamma0 N ≠
      Diffeomorph.refl 𝓘(ℂ) ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient ∞ := by
  intro heq
  have hcusp := DFunLike.congr_fun heq (.ofCusp ((Gamma0 N).cuspOrbitOfSL2Z 1))
  rw [frickeBiholomorphGamma0_cusp_infty, Diffeomorph.coe_refl, id_eq] at hcusp
  have hlbl := congrArg (fun x ↦ (x.1 : ℕ))
    ((gamma0CuspLabel_eq_iff _ _).mpr (CompactifiedQuotient.ofCusp.inj hcusp))
  have hS0 : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by simp [ModularGroup.coe_S]
  have h10 : ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := rfl
  rw [coe_gamma0CuspLabel_fst, coe_gamma0CuspLabel_fst, hS0, h10, Int.gcd_one_left,
    Int.gcd_zero_left, Int.natAbs_natCast] at hlbl
  omega

/-- Projective image $w_Q \in \mathrm{PSL}_2(\mathbb{R})$ of an Atkin–Lehner matrix $M$. -/
def atkinLehnerPSL2R {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hQ : 0 < Q)
    (h : IsAtkinLehnerMatrix N Q M) : PSL(2, ℝ) :=
  glPosToPSL2R ⟨atkinLehnerGL hQ h, (Matrix.mem_glpos _).mpr
    (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_atkinLehnerGL_pos hQ h)⟩

/-- Unfolded definition of `ModularCurve.AtkinLehner.atkinLehnerPSL2R`. -/
theorem atkinLehnerPSL2R_def {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hQ : 0 < Q)
    (h : IsAtkinLehnerMatrix N Q M) :
    atkinLehnerPSL2R hQ h = glPosToPSL2R ⟨atkinLehnerGL hQ h, (Matrix.mem_glpos _).mpr
      (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_atkinLehnerGL_pos hQ h)⟩ := by
  rfl

/-- `atkinLehnerPSL2R` acts on $\mathbb{H}$ as `atkinLehnerGL`. -/
theorem atkinLehnerPSL2R_smul {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hQ : 0 < Q)
    (h : IsAtkinLehnerMatrix N Q M) (τ : ℍ) :
    atkinLehnerPSL2R hQ h • τ = atkinLehnerGL hQ h • τ := glPosToPSL2R_smul _ τ

/-- Conjugation by `atkinLehnerPSL2R hQ h` normalizes the effective image of $\Gamma_0(N)$. -/
theorem conjAct_atkinLehnerPSL2R_smul_map_Gamma0 {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) :
    ConjAct.toConjAct (atkinLehnerPSL2R hQ h) • (Gamma0 N).map sl2zToPSL2R =
      (Gamma0 N).map sl2zToPSL2R := by
  let w : GL(2, ℝ)⁺ := ⟨atkinLehnerGL hQ h, (Matrix.mem_glpos _).mpr
    (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_atkinLehnerGL_pos hQ h)⟩
  have hw : glPosToPSL2R w = atkinLehnerPSL2R hQ h := rfl
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, hτ, hτy⟩
    obtain ⟨δ, hδ, hmul⟩ := exists_mem_Gamma0_atkinLehnerGL_mul_mapGL hQ hQN h hτ
    have hpsl := congrArg glPosToPSL2R
      (Subtype.ext hmul : w * ⟨mapGL ℝ τ, mapGL_mem_glPos τ⟩ = ⟨mapGL ℝ δ, mapGL_mem_glPos δ⟩ * w)
    rw [map_mul, map_mul, glPosToPSL2R_mapGL, glPosToPSL2R_mapGL, hw] at hpsl
    refine ⟨δ, hδ, ?_⟩
    have hy : y = atkinLehnerPSL2R hQ h * sl2zToPSL2R τ * (atkinLehnerPSL2R hQ h)⁻¹ := by
      calc y = atkinLehnerPSL2R hQ h *
            ((atkinLehnerPSL2R hQ h)⁻¹ * y * atkinLehnerPSL2R hQ h) *
            (atkinLehnerPSL2R hQ h)⁻¹ := by group
        _ = atkinLehnerPSL2R hQ h * sl2zToPSL2R τ * (atkinLehnerPSL2R hQ h)⁻¹ := by rw [← hτy]
    rw [hy, hpsl]; group
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨δ, hδ, hmul⟩ := exists_mem_Gamma0_mapGL_mul_atkinLehnerGL hQ hQN h hσ
    have hpsl := congrArg glPosToPSL2R
      (Subtype.ext hmul : ⟨mapGL ℝ σ, mapGL_mem_glPos σ⟩ * w = w * ⟨mapGL ℝ δ, mapGL_mem_glPos δ⟩)
    rw [map_mul, map_mul, glPosToPSL2R_mapGL, glPosToPSL2R_mapGL, hw] at hpsl
    refine ⟨δ, hδ, ?_⟩
    calc sl2zToPSL2R δ
        = (atkinLehnerPSL2R hQ h)⁻¹ * (atkinLehnerPSL2R hQ h * sl2zToPSL2R δ) := by group
      _ = (atkinLehnerPSL2R hQ h)⁻¹ * (sl2zToPSL2R σ * atkinLehnerPSL2R hQ h) := by rw [← hpsl]
      _ = (atkinLehnerPSL2R hQ h)⁻¹ * sl2zToPSL2R σ * atkinLehnerPSL2R hQ h := by group

/-- The square of `atkinLehnerPSL2R` lies in the effective image of $\Gamma_0(N)$. -/
theorem atkinLehnerPSL2R_sq_mem_Gamma0 {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (_hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) :
    atkinLehnerPSL2R hQ h ^ 2 ∈ (Gamma0 N).map sl2zToPSL2R := by
  obtain ⟨γ, hγ, hsq⟩ := h.exists_mem_Gamma0_mul_self
  refine ⟨γ, hγ, eq_of_smul_eq_smul (α := ℍ) fun τ ↦ ?_⟩
  rw [sl2zToPSL2R_smul, sq, mul_smul, atkinLehnerPSL2R_smul, atkinLehnerPSL2R_smul, ← mul_smul]
  change (mapGL ℝ γ : GL (Fin 2) ℝ) • τ = (atkinLehnerGL hQ h * atkinLehnerGL hQ h) • τ
  symm
  refine smul_eq_smul_of_coe_eq_smul (c := (Q : ℝ)) ?_ τ
  have hsqR : M.map ((↑) : ℤ → ℝ) * M.map ((↑) : ℤ → ℝ) =
      (Q : ℝ) • ((γ : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)) := by
    rw [← Matrix.map_mul_intCast, hsq]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  simpa [Matrix.GeneralLinearGroup.coe_mul, coe_atkinLehnerGL, mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, algebraMap_int_eq,
    Int.coe_castRingHom] using hsqR

/-- Any two Atkin–Lehner matrices for $Q \mid N$ differ on the left in $\overline{\Gamma_0(N)}$. -/
theorem atkinLehnerPSL2R_mul_inv_mem_Gamma0 {N Q : ℕ} {M M' : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) (h' : IsAtkinLehnerMatrix N Q M') :
    atkinLehnerPSL2R hQ h' * (atkinLehnerPSL2R hQ h)⁻¹ ∈ (Gamma0 N).map sl2zToPSL2R := by
  obtain ⟨γ, hγ, hM'⟩ := h.exists_mem_Gamma0_eq_mul_left hQ.ne' hQN h'
  refine ⟨γ, hγ, ?_⟩
  have hGL : atkinLehnerGL hQ h' = mapGL ℝ γ * atkinLehnerGL hQ h := Units.ext <| by
    simp only [Matrix.GeneralLinearGroup.coe_mul, coe_atkinLehnerGL, mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.map_apply_coe, algebraMap_int_eq,
      Int.coe_castRingHom, ← Matrix.map_mul_intCast, hM']
  let w : GL(2, ℝ)⁺ := ⟨atkinLehnerGL hQ h, (Matrix.mem_glpos _).mpr
    (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_atkinLehnerGL_pos hQ h)⟩
  let w' : GL(2, ℝ)⁺ := ⟨atkinLehnerGL hQ h', (Matrix.mem_glpos _).mpr
    (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_atkinLehnerGL_pos hQ h')⟩
  have hpsl := congrArg glPosToPSL2R (Subtype.ext hGL : w' = ⟨mapGL ℝ γ, mapGL_mem_glPos γ⟩ * w)
  rw [map_mul, glPosToPSL2R_mapGL] at hpsl
  change sl2zToPSL2R γ = glPosToPSL2R w' * (glPosToPSL2R w)⁻¹
  rw [hpsl]; group

/-- Multiplicativity of `atkinLehnerPSL2R` under matrix multiplication when $Q R \mid N$. -/
theorem atkinLehnerPSL2R_mul {N Q R : ℕ} {M M' : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (hR : 0 < R) (hQRN : Q * R ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (h' : IsAtkinLehnerMatrix N R M') :
    atkinLehnerPSL2R hQ h * atkinLehnerPSL2R hR h' =
      atkinLehnerPSL2R (Nat.mul_pos hQ hR) (h.mul hQRN h') := by
  let w : GL(2, ℝ)⁺ := ⟨atkinLehnerGL hQ h, (Matrix.mem_glpos _).mpr
    (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_atkinLehnerGL_pos hQ h)⟩
  let w' : GL(2, ℝ)⁺ := ⟨atkinLehnerGL hR h', (Matrix.mem_glpos _).mpr
    (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_atkinLehnerGL_pos hR h')⟩
  let wmul : GL(2, ℝ)⁺ := ⟨atkinLehnerGL (Nat.mul_pos hQ hR) (h.mul hQRN h'),
    (Matrix.mem_glpos _).mpr (by
      rw [Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_atkinLehnerGL_pos _ _)⟩
  have hpsl := congrArg glPosToPSL2R (Subtype.ext (atkinLehnerGL_mul hQ hR hQRN h h') :
    w * w' = wmul)
  rwa [map_mul] at hpsl

/-- Biholomorphism of $X_0(N)$ attached to an explicit Atkin–Lehner matrix $M$ for $Q \mid N$. -/
def atkinLehnerBiholomorphOfMatrix {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) :
    ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient :=
  conjBiholomorph (conjAct_atkinLehnerPSL2R_smul_map_Gamma0 hQ hQN h)

/-- Matrix-choice independence of `atkinLehnerBiholomorphOfMatrix`. -/
theorem atkinLehnerBiholomorphOfMatrix_congr {N Q : ℕ} {M M' : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) (h' : IsAtkinLehnerMatrix N Q M') :
    atkinLehnerBiholomorphOfMatrix hQ hQN h = atkinLehnerBiholomorphOfMatrix hQ hQN h' :=
  conjBiholomorph_eq_of_mul_inv_mem _ _ (atkinLehnerPSL2R_mul_inv_mem_Gamma0 hQ hQN h h')

/-- Canonical Atkin–Lehner biholomorphic involution $W_Q^{(0)} : X_0(N) \xrightarrow{\sim}
X_0(N)$ attached to an exact divisor $Q \parallel N$. -/
def atkinLehnerBiholomorphGamma0 {N Q : ℕ} (hQ : Q ∥ N) :
    ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient :=
  atkinLehnerBiholomorphOfMatrix hQ.pos hQ.dvd (isAtkinLehnerMatrix_atkinLehnerMatrix hQ)

/-- Unfolded definition of `ModularCurve.AtkinLehner.atkinLehnerBiholomorphGamma0`. -/
theorem atkinLehnerBiholomorphGamma0_def {N Q : ℕ} (hQ : Q ∥ N) :
    atkinLehnerBiholomorphGamma0 hQ =
      atkinLehnerBiholomorphOfMatrix hQ.pos hQ.dvd
        (isAtkinLehnerMatrix_atkinLehnerMatrix hQ) := by rfl

/-- Matrix-independence of `atkinLehnerBiholomorphGamma0` across any `IsAtkinLehnerMatrix N Q M`. -/
theorem atkinLehnerBiholomorphGamma0_eq_of_isAtkinLehnerMatrix {N Q : ℕ} (hQ : Q ∥ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsAtkinLehnerMatrix N Q M) :
    atkinLehnerBiholomorphGamma0 hQ = atkinLehnerBiholomorphOfMatrix hQ.pos hQ.dvd hM :=
  atkinLehnerBiholomorphOfMatrix_congr hQ.pos hQ.dvd (isAtkinLehnerMatrix_atkinLehnerMatrix hQ) hM

/-- Composing `atkinLehnerBiholomorphGamma0 hQ` with itself gives the identity biholomorphism of
$X_0(N)$. -/
@[simp]
theorem atkinLehnerBiholomorphGamma0_trans_self {N Q : ℕ} (hQ : Q ∥ N) :
    (atkinLehnerBiholomorphGamma0 hQ).trans (atkinLehnerBiholomorphGamma0 hQ) =
      Diffeomorph.refl 𝓘(ℂ) ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient ∞ := by
  rw [atkinLehnerBiholomorphGamma0_def, atkinLehnerBiholomorphOfMatrix, conjBiholomorph_trans]
  have h1 : ConjAct.toConjAct (1 : PSL(2, ℝ)) • (Gamma0 N).map sl2zToPSL2R =
      (Gamma0 N).map sl2zToPSL2R := one_smul _ _
  rw [conjBiholomorph_eq_of_mul_inv_mem _ h1, conjBiholomorph_one]
  rw [one_mul, ← sq, Subgroup.inv_mem_iff]
  exact atkinLehnerPSL2R_sq_mem_Gamma0 hQ.pos hQ.dvd (isAtkinLehnerMatrix_atkinLehnerMatrix hQ)

/-- The inverse biholomorphism `(atkinLehnerBiholomorphGamma0 hQ).symm` equals
`atkinLehnerBiholomorphGamma0 hQ`. -/
@[simp]
theorem atkinLehnerBiholomorphGamma0_symm {N Q : ℕ} (hQ : Q ∥ N) :
    (atkinLehnerBiholomorphGamma0 hQ).symm = atkinLehnerBiholomorphGamma0 hQ :=
  Diffeomorph.ext fun x ↦ (atkinLehnerBiholomorphGamma0 hQ).symm_apply_eq.mpr
    (DFunLike.congr_fun (atkinLehnerBiholomorphGamma0_trans_self hQ) x).symm

/-- `atkinLehnerBiholomorphGamma0 hQ` is involutive on $X_0(N)$. -/
theorem atkinLehnerBiholomorphGamma0_involutive {N Q : ℕ} (hQ : Q ∥ N) :
    Function.Involutive (atkinLehnerBiholomorphGamma0 hQ) :=
  DFunLike.congr_fun (atkinLehnerBiholomorphGamma0_trans_self hQ)

/-- At $Q = 1$, $W_1^{(0)}$ is the identity biholomorphism of $X_0(N)$. -/
@[simp]
theorem atkinLehnerBiholomorphGamma0_one {N : ℕ} (h1 : 1 ∥ N) :
    atkinLehnerBiholomorphGamma0 h1 =
      Diffeomorph.refl 𝓘(ℂ) ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient ∞ := by
  have hM : IsAtkinLehnerMatrix N 1 ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
    (isAtkinLehnerMatrix_one_iff_mem_Gamma0 (N := N) 1).mpr (one_mem (Gamma0 N))
  have h1norm : ConjAct.toConjAct (1 : PSL(2, ℝ)) • (Gamma0 N).map sl2zToPSL2R =
      (Gamma0 N).map sl2zToPSL2R := one_smul _ _
  rw [atkinLehnerBiholomorphGamma0_eq_of_isAtkinLehnerMatrix h1 hM, atkinLehnerBiholomorphOfMatrix,
    conjBiholomorph_eq_of_mul_inv_mem _ h1norm, conjBiholomorph_one]
  have hGL : atkinLehnerGL h1.pos hM = mapGL ℝ (1 : SL(2, ℤ)) :=
    Units.ext (by simp [coe_atkinLehnerGL])
  let w : GL(2, ℝ)⁺ := ⟨atkinLehnerGL h1.pos hM, (Matrix.mem_glpos _).mpr
    (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_atkinLehnerGL_pos h1.pos hM)⟩
  have hsub : w = ⟨mapGL ℝ (1 : SL(2, ℤ)), mapGL_mem_glPos 1⟩ := Subtype.ext hGL
  have hpsl := congrArg glPosToPSL2R hsub
  rw [glPosToPSL2R_mapGL, map_one] at hpsl
  change 1 * (glPosToPSL2R w)⁻¹ ∈ (Gamma0 N).map sl2zToPSL2R
  rw [hpsl, inv_one, mul_one]; exact one_mem _

/-- At $Q = N$ ($N \ge 1$), $W_N^{(0)}$ coincides with `frickeBiholomorphGamma0 N`. -/
theorem atkinLehnerBiholomorphGamma0_self {N : ℕ} [NeZero N] (hN : N ∥ N) :
    atkinLehnerBiholomorphGamma0 hN = frickeBiholomorphGamma0 N := by
  rw [atkinLehnerBiholomorphGamma0_eq_of_isAtkinLehnerMatrix hN isAtkinLehnerMatrix_fricke,
    atkinLehnerBiholomorphOfMatrix, frickeBiholomorphGamma0_def]
  apply conjBiholomorph_eq_of_mul_inv_mem
  let w : GL(2, ℝ)⁺ := ⟨atkinLehnerGL hN.pos (isAtkinLehnerMatrix_fricke (N := N)),
    (Matrix.mem_glpos _).mpr (by
      rw [Matrix.GeneralLinearGroup.val_det_apply]
      exact val_det_atkinLehnerGL_pos hN.pos isAtkinLehnerMatrix_fricke)⟩
  have hpsl : atkinLehnerPSL2R hN.pos isAtkinLehnerMatrix_fricke = frickePSL2R N :=
    congrArg glPosToPSL2R (Subtype.ext (atkinLehnerGL_fricke hN.pos) :
      w = ⟨frickeGL ℝ N, (Matrix.mem_glpos _).mpr val_det_frickeGL_pos⟩)
  rw [hpsl, mul_inv_cancel]; exact one_mem _

/-- Coprime multiplicativity of Atkin–Lehner biholomorphisms in `Diffeomorph.trans` order. -/
theorem atkinLehnerBiholomorphGamma0_trans_of_coprime {N Q R : ℕ} (hQ : Q ∥ N) (hR : R ∥ N)
    (hQR : Nat.Coprime Q R) :
    (atkinLehnerBiholomorphGamma0 hQ).trans (atkinLehnerBiholomorphGamma0 hR) =
      atkinLehnerBiholomorphGamma0 (hQ.mul hR hQR) := by
  have hRQ_dvd : R * Q ∣ N := mul_comm Q R ▸ (hQ.mul hR hQR).dvd
  have hMRQ : IsAtkinLehnerMatrix N (Q * R) (atkinLehnerMatrix N R * atkinLehnerMatrix N Q) :=
    mul_comm R Q ▸ (isAtkinLehnerMatrix_atkinLehnerMatrix hR).mul hRQ_dvd
      (isAtkinLehnerMatrix_atkinLehnerMatrix hQ)
  rw [atkinLehnerBiholomorphGamma0_eq_of_isAtkinLehnerMatrix (hQ.mul hR hQR) hMRQ,
    atkinLehnerBiholomorphGamma0_def hQ, atkinLehnerBiholomorphGamma0_def hR,
    atkinLehnerBiholomorphOfMatrix, atkinLehnerBiholomorphOfMatrix,
    atkinLehnerBiholomorphOfMatrix, conjBiholomorph_trans]
  apply conjBiholomorph_eq_of_mul_inv_mem
  have hmul : atkinLehnerPSL2R hR.pos (isAtkinLehnerMatrix_atkinLehnerMatrix hR) *
      atkinLehnerPSL2R hQ.pos (isAtkinLehnerMatrix_atkinLehnerMatrix hQ) =
      atkinLehnerPSL2R (hQ.mul hR hQR).pos hMRQ := by
    rw [atkinLehnerPSL2R_mul hR.pos hQ.pos hRQ_dvd
      (isAtkinLehnerMatrix_atkinLehnerMatrix hR) (isAtkinLehnerMatrix_atkinLehnerMatrix hQ)]
    exact congrArg glPosToPSL2R (Subtype.ext (Units.ext (by simp [coe_atkinLehnerGL])))
  rw [hmul, mul_inv_cancel]; exact one_mem _

private theorem atkinLehnerBiholomorphGamma0_eq_of_eq {N Q₁ Q₂ : ℕ} (h₁ : Q₁ ∥ N) (h₂ : Q₂ ∥ N)
    (h : Q₁ = Q₂) : atkinLehnerBiholomorphGamma0 h₁ = atkinLehnerBiholomorphGamma0 h₂ := by
  subst h; rfl

/-- Coprime multiplicativity of Atkin–Lehner biholomorphisms: $W_Q^{(0)} \circ W_R^{(0)} =
W_{Q R}^{(0)}$. -/
theorem atkinLehnerBiholomorphGamma0_comp_of_coprime {N Q R : ℕ} (hQ : Q ∥ N) (hR : R ∥ N)
    (hQR : Nat.Coprime Q R) :
    ⇑(atkinLehnerBiholomorphGamma0 hQ) ∘ ⇑(atkinLehnerBiholomorphGamma0 hR) =
      ⇑(atkinLehnerBiholomorphGamma0 (hQ.mul hR hQR)) := by
  have htrans := (atkinLehnerBiholomorphGamma0_trans_of_coprime hR hQ hQR.symm).trans
    (atkinLehnerBiholomorphGamma0_eq_of_eq (hR.mul hQ hQR.symm) (hQ.mul hR hQR) (mul_comm R Q))
  exact funext (DFunLike.congr_fun htrans)

end ModularCurve.AtkinLehner

end
