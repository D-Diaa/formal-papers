/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genus-$2$ Siegel Cusp Forms, Vector-Valued Slash Operators, and Petersson Inner Product

Constructs the vector-valued symmetric-power representation $\mathrm{Sym}^j(\mathbb{C}^2)$ and
weight-$(k_1, k_2)$ slash operators (specializing to scalar weight $k$ for $k_1 = k_2 = k$), the
congruence subgroup $\Gamma_0^{(2)}(N) \le \mathrm{Sp}_4(\mathbb{Z})$ and its projective quotient,
holomorphic genus-$2$ Siegel cusp forms `PetSiegelCuspSpace Γ k₁ k₂` with cuspidal Fourier
support on $\Lambda_2^{>0}$, and the genuine Hermitian Petersson inner product
$\langle F, G \rangle_D$ together with its `InnerProductSpace.Core ℂ`, fundamental-domain
independence, unitary slash isometry, and exact symplectic-involution adjoint identity.

## Main definitions

* `symPowSubmodule`, `SymPow2`, `symPowZeroEquiv`, `symPowStdInner`, `symPowMap`,
  `peterssonVecInner`: concrete $\mathrm{GL}_2(\mathbb{C})$-equivariant model of
  $\mathrm{Sym}^j(\mathbb{C}^2)$ with Hermitian metric.
* `siegelSlash`, `siegelSlashScalar`, `siegelSlashUnitary`, `peterssonIntegrand`,
  `peterssonNormSq`, `peterssonInner`: classical and unitary weight-$(k_1, k_2)$ slash operators
  and the Hermitian Petersson inner product.
* `sp4IntToGSp4Pos`, `Gamma0Siegel`, `gamma0SiegelSubgroup`, `gamma0SiegelRat`, `centerGSp4Pos`,
  `PGSp4Pos`, `projSubgroup`, `siegelExt`, `IsSiegelCuspForm`, `PetSiegelCuspSpace`,
  `petTrSiegel`, `HasCuspidalFourierExpansion`: congruence subgroups and cusp forms.
* `siegelPeterssonCore`, `siegelPeterssonNormed`, `siegelPeterssonInnerProductSpace`: genuine
  complex inner product space structure on `PetSiegelCuspSpace Γ k₁ k₂`.

## Main results

* `siegelSlash_mul`, `siegelSlashUnitary_mul`, `siegelSlash_sympInv`,
  `peterssonIntegrand_slash_slash`, `peterssonIntegrand_slashUnitary`,
  `peterssonIntegrand_slash_left_sympInv`: slash composition and Petersson density laws.
* `isSiegelCuspForm_slash`, `peterssonInner_conj_symm`, `peterssonInner_add_left`,
  `peterssonInner_smul_left`, `peterssonInner_self_pos_of_ne_zero`,
  `peterssonInner_eq_of_isFundamentalDomain`, `peterssonInner_slash_unitary`,
  `peterssonInner_slash_left_sympInv`: modularity preservation, positive-definiteness,
  fundamental-domain independence, unitary isometry, and involution adjointness.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983, Chapters I--III.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, Chapters 3--4.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Mathematics **1968**, Springer-Verlag, Berlin, 2009.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Measure Set ENNReal Filter Topology
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
open scoped MatrixGroups NNReal Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace

/-! ### 1. Symmetric Power $\mathrm{Sym}^j(\mathbb{C}^2)$ and Vector-Valued Slash Operators -/

section VectorSlash

/-- Concrete tensor-symmetric model of $\mathrm{Sym}^j(\mathbb{C}^2)$ as $\mathfrak{S}_j$-invariant
tensors in $(\mathrm{Fin}\ j \to \mathrm{Fin}\ 2) \to \mathbb{C}$. -/
@[expose]
def symPowSubmodule (j : ℕ) : Submodule ℂ ((Fin j → Fin 2) → ℂ) where
  carrier := { v | ∀ (σ : Equiv.Perm (Fin j)) (α : Fin j → Fin 2), v (α ∘ σ) = v α }
  add_mem' ha hb σ α := by simp [ha σ α, hb σ α]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv σ α := by simp [hv σ α]

/-- Vector space $\mathrm{Sym}^j(\mathbb{C}^2)$ of dimension $j + 1$. -/
abbrev SymPow2 (j : ℕ) : Type := symPowSubmodule j

/-- Canonical linear equivalence $\mathrm{Sym}^0(\mathbb{C}^2) \simeq_{\mathbb{C}} \mathbb{C}$ for
scalar-weight Siegel modular forms ($k_1 = k_2 = k$). -/
@[expose]
def symPowZeroEquiv : SymPow2 0 ≃ₗ[ℂ] ℂ where
  toFun v := v.1 Fin.elim0
  invFun c := ⟨fun _ ↦ c, fun _ _ ↦ rfl⟩
  left_inv v := by
    apply Subtype.ext; funext α
    have h : α = Fin.elim0 := funext fun x ↦ Fin.elim0 x
    rw [h]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard $\mathrm{U}(2)$-invariant Euclidean inner product on $\mathrm{Sym}^j(\mathbb{C}^2)$. -/
@[expose]
def symPowStdInner (j : ℕ) (u v : SymPow2 j) : ℂ :=
  ∑ α : Fin j → Fin 2, star (u.1 α) * v.1 α

/-- Functorial action $\mathrm{Sym}^j(M)$ of $M \in M_2(\mathbb{C})$ on
$\mathrm{Sym}^j(\mathbb{C}^2)$. -/
@[expose]
def symPowMap (j : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : SymPow2 j →ₗ[ℂ] SymPow2 j where
  toFun v := ⟨fun α ↦ ∑ β : Fin j → Fin 2, (∏ t : Fin j, M (α t) (β t)) * v.1 β,
    fun σ α ↦ by
      let e : (Fin j → Fin 2) ≃ (Fin j → Fin 2) :=
        Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))
      dsimp only
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have he : e β = β ∘ σ := by funext t; simp [e, Equiv.arrowCongr_apply]
      have hv : v.1 (e β) = v.1 β := by rw [he]; exact v.2 σ β
      have hprod :
          ∏ t : Fin j, M ((α ∘ σ) t) ((e β) t) = ∏ t : Fin j, M (α t) (β t) := by
        rw [he]
        exact Equiv.prod_comp σ (fun t ↦ M (α t) (β t))
      rw [hv, hprod]⟩
  map_add' _ _ := by
    apply Subtype.ext; funext α
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    apply Subtype.ext; funext α
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem symPowMap_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : symPowMap 0 M = LinearMap.id := by
  ext v α
  simp only [symPowMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul]
  rw [Finset.sum_eq_single α]
  · intro β _ hβα
    exact (hβα (funext fun x ↦ Fin.elim0 x)).elim
  · intro h; exact (h (Finset.mem_univ α)).elim

@[simp] theorem symPowMap_one (j : ℕ) : symPowMap j 1 = LinearMap.id := by
  ext v α
  simp only [symPowMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    have hex : ∃ t : Fin j, α t ≠ β t := by
      by_contra h; push Not at h; exact hβα (funext h).symm
    obtain ⟨t, ht⟩ := hex
    have h0 : ∏ s : Fin j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (α s) (β s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ α)).elim

theorem symPowMap_mul (j : ℕ) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    symPowMap j (M₁ * M₂) = (symPowMap j M₁).comp (symPowMap j M₂) := by
  ext v α
  simp only [symPowMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply]
  have hps : ∀ γ : Fin j → Fin 2,
      ∏ t : Fin j, ∑ k : Fin 2, M₁ (α t) k * M₂ k (γ t) =
      ∑ β : Fin j → Fin 2, ∏ t : Fin j, (M₁ (α t) (β t) * M₂ (β t) (γ t)) :=
    fun γ ↦ Fintype.prod_sum (fun t k ↦ M₁ (α t) k * M₂ k (γ t))
  simp_rw [hps, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

@[simp] theorem symPowMap_smul (j : ℕ) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symPowMap j (c • M) = c ^ j • symPowMap j M := by
  ext v α
  simp [symPowMap, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]

/-- Adjoint identity $\langle \mathrm{Sym}^j(M) u, v \rangle_0 =
\langle u, \mathrm{Sym}^j(M^{\mathsf{H}}) v \rangle_0$. -/
theorem symPowStdInner_symPowMap_left (j : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : SymPow2 j) :
    symPowStdInner j (symPowMap j M u) v = symPowStdInner j u (symPowMap j Mᴴ v) := by
  simp only [symPowStdInner, symPowMap, LinearMap.coe_mk, AddHom.coe_mk, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : star (∏ t : Fin j, M (α t) (β t)) = ∏ t : Fin j, Mᴴ (β t) (α t) := by
    rw [star_prod]; refine Finset.prod_congr rfl fun _ _ ↦ rfl
  rw [hprod]; ring

private lemma map_ofReal_mul₂ (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- Explicit upper-triangular Cholesky factor $L$ with $L^{\mathsf{T}} L = Y$ for real $2 \times 2$
positive-definite $Y$. -/
private lemma exists_cholesky_fin2 {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℝ, IsUnit L ∧ Lᵀ * L = Y := by
  obtain ⟨hsym, h00, hdet⟩ := (petPosDef2_iff Y).mp hY
  let a := Real.sqrt (Y 0 0)
  let b := Y 0 1 / a
  let d := Real.sqrt (Y.det / Y 0 0)
  have ha : 0 < a := Real.sqrt_pos.mpr h00
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hdet h00)
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; 0, d]
  refine ⟨L, (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr ?_), ?_⟩
  · simp [L, Matrix.det_fin_two, (mul_pos ha hd).ne']
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, L, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero]
    · exact Real.mul_self_sqrt h00.le
    · simp only [b]; field_simp [ha.ne']
    · simp only [b, hsym]; field_simp [ha.ne']
    · have ha2 : a * a = Y 0 0 := Real.mul_self_sqrt h00.le
      have hd2 : d * d = Y.det / Y 0 0 := Real.mul_self_sqrt (div_pos hdet h00).le
      rw [hd2]
      simp only [b, Matrix.det_fin_two, ← hsym]
      have hsq : Y 0 1 / a * (Y 0 1 / a) = Y 0 1 ^ 2 / Y 0 0 := by rw [← ha2]; field_simp [ha.ne']
      rw [hsq]; field_simp [h00.ne']; ring

/-- $Y$-weighted Hermitian inner product on $\mathrm{Sym}^j(\mathbb{C}^2)$ at
$Z \in \mathbb{H}_2$. -/
@[expose]
def peterssonVecInner (j : ℕ) (Z : SiegelUpperHalf) (u v : SymPow2 j) : ℂ :=
  symPowStdInner j u (symPowMap j (Z.imMat.map Complex.ofReal) v)

theorem peterssonVecInner_symPowZero (Z : SiegelUpperHalf) (a b : ℂ) :
    peterssonVecInner 0 Z (symPowZeroEquiv.symm a) (symPowZeroEquiv.symm b) = star a * b := by
  simp [peterssonVecInner, symPowStdInner, symPowMap_zero, symPowZeroEquiv]

theorem peterssonVecInner_conj_symm (j : ℕ) (Z : SiegelUpperHalf) (u v : SymPow2 j) :
    star (peterssonVecInner j Z u v) = peterssonVecInner j Z v u := by
  have hH : (Z.imMat.map Complex.ofReal)ᴴ = Z.imMat.map Complex.ofReal :=
    (posDef_map_ofReal Z.imMat_posDef).isHermitian.eq
  calc
    star (peterssonVecInner j Z u v)
        = symPowStdInner j (symPowMap j (Z.imMat.map Complex.ofReal) v) u := by
          simp only [peterssonVecInner, symPowStdInner, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = symPowStdInner j v (symPowMap j (Z.imMat.map Complex.ofReal)ᴴ u) :=
          symPowStdInner_symPowMap_left j _ v u
    _ = peterssonVecInner j Z v u := by rw [hH]; rfl

private lemma exists_cholesky_complex (Z : SiegelUpperHalf) :
    ∃ LC : Matrix (Fin 2) (Fin 2) ℂ, IsUnit LC ∧ Z.imMat.map Complex.ofReal = LCᴴ * LC := by
  obtain ⟨L, hLu, hLL⟩ := exists_cholesky_fin2 Z.imMat_posDef
  refine ⟨L.map Complex.ofReal, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det] at hLu ⊢
    have hdet : (L.map Complex.ofReal).det = (L.det : ℂ) := by
      change (L.map Complex.ofRealHom).det = Complex.ofRealHom L.det
      exact (RingHom.map_det Complex.ofRealHom L).symm
    rw [hdet]; exact hLu.map Complex.ofRealHom
  · have h1 : (L.map Complex.ofReal)ᴴ = Lᵀ.map Complex.ofReal := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [h1, ← map_ofReal_mul₂, hLL]

theorem peterssonVecInner_self_eq_ofReal (j : ℕ) (Z : SiegelUpperHalf) (u : SymPow2 j) :
    ∃ r : ℝ, 0 ≤ r ∧ (u ≠ 0 → 0 < r) ∧ peterssonVecInner j Z u u = (r : ℂ) := by
  obtain ⟨LC, hLi, hY⟩ := exists_cholesky_complex Z
  let w := symPowMap j LC u
  refine ⟨∑ α : Fin j → Fin 2, ‖w.1 α‖ ^ 2,
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_, ?_⟩
  · intro hu
    have hw : w ≠ 0 := by
      intro hw0; apply hu
      have h1 : symPowMap j LC⁻¹ w = u := by
        rw [← LinearMap.comp_apply, ← symPowMap_mul,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hLi), symPowMap_one]
        rfl
      rw [hw0, map_zero] at h1; exact h1.symm
    obtain ⟨α, hα⟩ : ∃ α, w.1 α ≠ 0 := by
      by_contra h; push Not at h; exact hw (Subtype.ext (funext h))
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨α, Finset.mem_univ α, sq_pos_of_pos (norm_pos_iff.mpr hα)⟩
  · have hstep : peterssonVecInner j Z u u = symPowStdInner j w w := by
      rw [peterssonVecInner, hY, symPowMap_mul, LinearMap.comp_apply,
        ← symPowStdInner_symPowMap_left]
    rw [hstep, symPowStdInner]; push_cast
    exact Finset.sum_congr rfl fun α _ ↦ by rw [star_def, Complex.conj_mul']

theorem norm_peterssonVecInner_le (j : ℕ) (Z : SiegelUpperHalf) (u v : SymPow2 j) :
    ‖peterssonVecInner j Z u v‖ ≤
      Real.sqrt (peterssonVecInner j Z u u).re * Real.sqrt (peterssonVecInner j Z v v).re := by
  obtain ⟨LC, _, hY⟩ := exists_cholesky_complex Z
  let wu : EuclideanSpace ℂ (Fin j → Fin 2) := (WithLp.equiv 2 _).symm (symPowMap j LC u).1
  let wv : EuclideanSpace ℂ (Fin j → Fin 2) := (WithLp.equiv 2 _).symm (symPowMap j LC v).1
  have hinner : ∀ a b : SymPow2 j, peterssonVecInner j Z a b =
      @inner ℂ (EuclideanSpace ℂ (Fin j → Fin 2)) _
        ((WithLp.equiv 2 _).symm (symPowMap j LC a).1)
        ((WithLp.equiv 2 _).symm (symPowMap j LC b).1) := fun a b ↦ by
    rw [peterssonVecInner, hY, symPowMap_mul, LinearMap.comp_apply,
      ← symPowStdInner_symPowMap_left, symPowStdInner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hcs := @norm_inner_le_norm ℂ (EuclideanSpace ℂ (Fin j → Fin 2)) _ _ _ wu wv
  rw [← hinner u v] at hcs
  have hnorm_eq : ∀ a : SymPow2 j,
      ‖(WithLp.equiv 2 _).symm (symPowMap j LC a).1‖ = Real.sqrt (peterssonVecInner j Z a a).re :=
    fun a ↦ by
      rw [hinner a a, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  rw [show ‖wu‖ = Real.sqrt (peterssonVecInner j Z u u).re from hnorm_eq u,
    show ‖wv‖ = Real.sqrt (peterssonVecInner j Z v v).re from hnorm_eq v] at hcs
  exact hcs

/-- Classical Andrianov vector-valued weight-$(k_1, k_2)$ slash operator on $\mathbb{H}_2$:
$(F \mid_{(k_1, k_2)} g)(Z) = \mu(g)^{k_1 + k_2 - 3} \det(C Z + D)^{-k_2}\,
\mathrm{Sym}^{k_1 - k_2}((C Z + D)^{-1})\, F(g \cdot Z)$. -/
@[expose] def siegelSlash (k₁ k₂ : ℕ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) : SymPow2 (k₁ - k₂) :=
  (((gspSimilitude g.1 : ℝ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - 3) : ℝ) : ℂ) •
    ((petAutoFactor g Z).det⁻¹ ^ k₂ •
      symPowMap (k₁ - k₂) (petAutoFactor g Z)⁻¹ (F (g • Z)))

/-- Scalar weight-$k$ slash operator $(f \mid_k g)(Z) = \mu(g)^{2k - 3} \det(C Z + D)^{-k}
f(g \cdot Z)$. -/
@[expose] def siegelSlashScalar (k : ℕ) (f : SiegelUpperHalf → ℂ) (g : GSp4Pos ℝ)
    (Z : SiegelUpperHalf) : ℂ :=
  (((gspSimilitude g.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
    (petAutoFactor g Z).det⁻¹ ^ k * f (g • Z)

/-- Scalar weight-$k$ slash agrees with vector-valued weight-$(k, k)$ slash under
`symPowZeroEquiv : SymPow2 0 ≃ₗ[ℂ] ℂ`. -/
theorem siegelSlashScalar_eq_siegelSlash (k : ℕ) (f : SiegelUpperHalf → ℂ) (g : GSp4Pos ℝ)
    (Z : SiegelUpperHalf) :
    siegelSlashScalar k f g Z =
      symPowZeroEquiv (by
        have h := siegelSlash k k (fun W ↦ Nat.sub_self k ▸ symPowZeroEquiv.symm (f W)) g Z
        exact Nat.sub_self k ▸ h) := by
  have haux : ∀ (n : ℕ) (hn : n = 0) (v : SymPow2 n),
      symPowZeroEquiv (hn ▸ v) = v.1 (hn ▸ Fin.elim0) := by rintro _ rfl _; rfl
  have hmap : ∀ (n : ℕ) (hn : n = 0) (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
      (symPowMap n M (hn ▸ symPowZeroEquiv.symm c)).1 (hn ▸ Fin.elim0) = c := by
    rintro _ rfl M c; simp [symPowMap_zero, symPowZeroEquiv]
  have h2k : (k : ℤ) + (k : ℤ) - 3 = 2 * (k : ℤ) - 3 := by ring
  rw [haux _ (Nat.sub_self k)]
  simp only [siegelSlash, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, h2k,
    siegelSlashScalar]
  rw [hmap _ (Nat.sub_self k), mul_assoc]

/-- Unitary (central-character-normalized) weight-$(k_1, k_2)$ slash operator with exponent
$\mu(g)^{(k_1 + k_2)/2}$ so the Petersson integrand transforms with exact factor $1$. -/
@[expose] def siegelSlashUnitary (k₁ k₂ : ℕ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) : SymPow2 (k₁ - k₂) :=
  (((gspSimilitude g.1 : ℝ) ^ (((k₁ : ℝ) + (k₂ : ℝ)) / 2) : ℝ) : ℂ) •
    ((petAutoFactor g Z).det⁻¹ ^ k₂ •
      symPowMap (k₁ - k₂) (petAutoFactor g Z)⁻¹ (F (g • Z)))

@[simp] theorem siegelSlash_zero (k₁ k₂ : ℕ) (g : GSp4Pos ℝ) : siegelSlash k₁ k₂ 0 g = 0 := by
  funext Z; simp [siegelSlash]

@[simp] theorem siegelSlash_one (k₁ k₂ : ℕ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂)) :
    siegelSlash k₁ k₂ F 1 = F := by
  funext Z
  have h1 : gspSimilitude (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = 1 :=
    gspSimilitude_one
  simp [siegelSlash, h1]

@[simp] theorem siegelSlashUnitary_one (k₁ k₂ : ℕ)
    (F : SiegelUpperHalf → SymPow2 (k₁ - k₂)) :
    siegelSlashUnitary k₁ k₂ F 1 = F := by
  funext Z
  have h1 : gspSimilitude (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = 1 :=
    gspSimilitude_one
  simp [siegelSlashUnitary, h1]

/-- Exact right-action composition law $(F \mid_w g_1) \mid_w g_2 = F \mid_w (g_1 g_2)$. -/
theorem siegelSlash_mul (k₁ k₂ : ℕ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (g₁ g₂ : GSp4Pos ℝ) :
    siegelSlash k₁ k₂ (siegelSlash k₁ k₂ F g₁) g₂ =
      siegelSlash k₁ k₂ F (g₁ * g₂) := by
  funext Z
  have hmul : petAutoFactor (g₁ * g₂) Z =
      petAutoFactor g₁ (g₂ • Z) * petAutoFactor g₂ Z :=
    petAutoFactor_mul g₁ g₂ Z
  simp only [siegelSlash, map_smul, ← mul_smul]
  rw [← LinearMap.comp_apply, ← symPowMap_mul,
    ← Matrix.mul_inv_rev (petAutoFactor g₁ (g₂ • Z)) (petAutoFactor g₂ Z),
    ← hmul]
  congr 1
  rw [gspSimilitude_mul, mul_zpow, hmul, Matrix.det_mul, mul_inv, mul_pow]
  push_cast; ring

/-- Right-action composition law for the unitary slash operator. -/
theorem siegelSlashUnitary_mul (k₁ k₂ : ℕ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (g₁ g₂ : GSp4Pos ℝ) :
    siegelSlashUnitary k₁ k₂ (siegelSlashUnitary k₁ k₂ F g₁) g₂ =
      siegelSlashUnitary k₁ k₂ F (g₁ * g₂) := by
  funext Z
  have hmul : petAutoFactor (g₁ * g₂) Z =
      petAutoFactor g₁ (g₂ • Z) * petAutoFactor g₂ Z :=
    petAutoFactor_mul g₁ g₂ Z
  simp only [siegelSlashUnitary, map_smul, ← mul_smul]
  rw [← LinearMap.comp_apply, ← symPowMap_mul,
    ← Matrix.mul_inv_rev (petAutoFactor g₁ (g₂ • Z)) (petAutoFactor g₂ Z),
    ← hmul]
  congr 1
  rw [gspSimilitude_mul, Real.mul_rpow g₁.2.1.le g₂.2.1.le, hmul,
    Matrix.det_mul, mul_inv, mul_pow]
  push_cast; ring

/-- Scalar-matrix slash identity: slashing by $c I_4$ multiplies by $c^{k_1 + k_2 - 6}$. -/
theorem siegelSlash_gspScalar (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (F : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (c : ℝ) (hc : 0 < c) :
    siegelSlash k₁ k₂ F (gspScalar c hc.ne') =
      (((c ^ ((k₁ : ℤ) + (k₂ : ℤ) - 6) : ℝ) : ℂ)) • F := by
  funext Z
  simp only [siegelSlash, Pi.smul_apply, gspSimilitude_gspScalar, automorphyFactor_gspScalar,
    gspScalar_smul]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hinv : ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = (c : ℂ)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcC,
      one_smul, Matrix.one_mul]
  rw [hinv, symPowMap_smul, symPowMap_one, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, smul_smul, smul_smul]
  congr 1
  have hcc : c * c = c ^ (2 : ℤ) := by norm_num [pow_two]
  rw [hcc, ← _root_.zpow_mul]
  have hexp :
      (2 : ℤ) * ((k₁ : ℤ) + (k₂ : ℤ) - 3) + (-(2 * (k₂ : ℤ))) +
        (-((k₁ - k₂ : ℕ) : ℤ)) = (k₁ : ℤ) + (k₂ : ℤ) - 6 := by omega
  have hpow1 : (((c : ℂ) ^ 2)⁻¹) ^ k₂ = ((c ^ (-(2 * (k₂ : ℤ))) : ℝ) : ℂ) := by
    rw [_root_.zpow_neg, _root_.zpow_mul, zpow_ofNat, zpow_natCast, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_pow, inv_pow]
  have hpow2 :
      (c : ℂ)⁻¹ ^ (k₁ - k₂) = ((c ^ (-((k₁ - k₂ : ℕ) : ℤ)) : ℝ) : ℂ) := by
    rw [_root_.zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
  rw [hpow1, hpow2, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← zpow_add₀ hc.ne', ← zpow_add₀ hc.ne', hexp]

theorem siegelSlash_add (k₁ k₂ : ℕ) (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (g : GSp4Pos ℝ) :
    siegelSlash k₁ k₂ (F + G) g = siegelSlash k₁ k₂ F g + siegelSlash k₁ k₂ G g := by
  funext Z; simp [siegelSlash]

theorem siegelSlash_smul (k₁ k₂ : ℕ) (c : ℂ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (g : GSp4Pos ℝ) :
    siegelSlash k₁ k₂ (c • F) g = c • siegelSlash k₁ k₂ F g := by
  funext Z
  simp only [siegelSlash, Pi.smul_apply, map_smul, smul_smul]
  congr 1; ring

/-- Involution slash identity $G \mid_w g^* = \mu(g)^{k_1 + k_2 - 6} (G \mid_w g^{-1})$. -/
theorem siegelSlash_sympInv (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (g : GSp4Pos ℝ) :
    siegelSlash k₁ k₂ G (sympInv g) =
      (((gspSimilitude g.1 ^ ((k₁ : ℤ) + (k₂ : ℤ) - 6) : ℝ) : ℂ)) •
        siegelSlash k₁ k₂ G g⁻¹ := by
  rw [sympInv_eq_scalar_mul_inv, ← siegelSlash_mul, siegelSlash_gspScalar k₁ k₂ hk G _ g.2.1,
    siegelSlash_smul]

/-- Petersson integrand $\langle F(Z), \mathrm{Sym}^{k_1 - k_2}(Y) G(Z) \rangle_0 \det(Y)^{k_2}$. -/
@[expose]
def peterssonIntegrand (k₁ k₂ : ℕ) (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (Z : SiegelUpperHalf) : ℂ :=
  ((Z.imMat.det ^ k₂ : ℝ) : ℂ) * peterssonVecInner (k₁ - k₂) Z (F Z) (G Z)

/-- Pointwise Petersson weight norm squared $\det(Y)^{k_2} \langle F(Z), F(Z) \rangle_Y$. -/
@[expose]
def peterssonNormSq (k₁ k₂ : ℕ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (Z : SiegelUpperHalf) : ℝ :=
  Z.imMat.det ^ k₂ * (peterssonVecInner (k₁ - k₂) Z (F Z) (F Z)).re

theorem peterssonIntegrand_self_eq_ofReal (k₁ k₂ : ℕ)
    (F : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (Z : SiegelUpperHalf) :
    peterssonIntegrand k₁ k₂ F F Z = (peterssonNormSq k₁ k₂ F Z : ℂ) := by
  obtain ⟨r, _, _, hr⟩ := peterssonVecInner_self_eq_ofReal (k₁ - k₂) Z (F Z)
  simp [peterssonIntegrand, peterssonNormSq, hr]

theorem peterssonNormSq_nonneg (k₁ k₂ : ℕ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (Z : SiegelUpperHalf) : 0 ≤ peterssonNormSq k₁ k₂ F Z := by
  obtain ⟨r, hr0, _, hr⟩ := peterssonVecInner_self_eq_ofReal (k₁ - k₂) Z (F Z)
  rw [peterssonNormSq, hr, Complex.ofReal_re]
  exact mul_nonneg (pow_nonneg Z.det_imMat_pos.le k₂) hr0

theorem peterssonNormSq_pos_of_ne_zero (k₁ k₂ : ℕ)
    (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (Z : SiegelUpperHalf) (hF : F Z ≠ 0) : 0 < peterssonNormSq k₁ k₂ F Z := by
  obtain ⟨r, _, hrpos, hr⟩ := peterssonVecInner_self_eq_ofReal (k₁ - k₂) Z (F Z)
  rw [peterssonNormSq, hr, Complex.ofReal_re]
  exact mul_pos (pow_pos Z.det_imMat_pos k₂) (hrpos hF)

theorem norm_peterssonIntegrand_le (k₁ k₂ : ℕ)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (Z : SiegelUpperHalf) :
    ‖peterssonIntegrand k₁ k₂ F G Z‖ ≤
      Real.sqrt (peterssonNormSq k₁ k₂ F Z) * Real.sqrt (peterssonNormSq k₁ k₂ G Z) := by
  have hdet0 : 0 ≤ Z.imMat.det ^ k₂ := pow_nonneg Z.det_imMat_pos.le k₂
  obtain ⟨rF, _, _, hrF⟩ := peterssonVecInner_self_eq_ofReal (k₁ - k₂) Z (F Z)
  obtain ⟨rG, _, _, hrG⟩ := peterssonVecInner_self_eq_ofReal (k₁ - k₂) Z (G Z)
  rw [peterssonIntegrand, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdet0]
  calc
    Z.imMat.det ^ k₂ * ‖peterssonVecInner (k₁ - k₂) Z (F Z) (G Z)‖
        ≤ Z.imMat.det ^ k₂ *
            (Real.sqrt (peterssonVecInner (k₁ - k₂) Z (F Z) (F Z)).re *
              Real.sqrt (peterssonVecInner (k₁ - k₂) Z (G Z) (G Z)).re) :=
          mul_le_mul_of_nonneg_left (norm_peterssonVecInner_le (k₁ - k₂) Z (F Z) (G Z)) hdet0
    _ = Real.sqrt (peterssonNormSq k₁ k₂ F Z) * Real.sqrt (peterssonNormSq k₁ k₂ G Z) := by
          rw [peterssonNormSq, peterssonNormSq, Real.sqrt_mul hdet0, Real.sqrt_mul hdet0]
          have hsq : Real.sqrt (Z.imMat.det ^ k₂) * Real.sqrt (Z.imMat.det ^ k₂) =
              Z.imMat.det ^ k₂ := Real.mul_self_sqrt hdet0
          rw [hrF, hrG, Complex.ofReal_re, Complex.ofReal_re]
          calc
            Z.imMat.det ^ k₂ * (Real.sqrt rF * Real.sqrt rG)
                = (Real.sqrt (Z.imMat.det ^ k₂) * Real.sqrt (Z.imMat.det ^ k₂)) *
                    (Real.sqrt rF * Real.sqrt rG) := by rw [hsq]
            _ = Real.sqrt (Z.imMat.det ^ k₂) * Real.sqrt rF *
                  (Real.sqrt (Z.imMat.det ^ k₂) * Real.sqrt rG) := by ring

/-- Exact Petersson density transformation under the classical slash operator:
$P_w(F \mid_w g, G \mid_w g)(Z) = \mu(g)^{k_1 + k_2 - 6} P_w(F, G)(g \cdot Z)$. -/
theorem peterssonIntegrand_slash_slash (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    peterssonIntegrand k₁ k₂ (siegelSlash k₁ k₂ F g) (siegelSlash k₁ k₂ G g) Z =
      ((gspSimilitude g.1 ^ ((k₁ : ℤ) + (k₂ : ℤ) - 6) : ℝ) : ℂ) *
        peterssonIntegrand k₁ k₂ F G (g • Z) := by
  set M := petAutoFactor g Z
  set μ := gspSimilitude g.1
  have hμ : 0 < μ := g.2.1
  have hdetM : M.det ≠ 0 := det_automorphyFactor_ne_zero g Z
  have hY : M⁻¹ᴴ * (Z.imMat.map Complex.ofReal) * M⁻¹ =
      (μ : ℂ)⁻¹ • ((g • Z).imMat.map Complex.ofReal) := by
    rw [imMat_gspSmul_eq g Z, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ.ne'),
      one_smul]
  have hvec : peterssonVecInner (k₁ - k₂) Z
      (symPowMap (k₁ - k₂) M⁻¹ (F (g • Z)))
      (symPowMap (k₁ - k₂) M⁻¹ (G (g • Z))) =
      (μ : ℂ)⁻¹ ^ (k₁ - k₂) *
        peterssonVecInner (k₁ - k₂) (g • Z) (F (g • Z)) (G (g • Z)) := by
    rw [peterssonVecInner, symPowStdInner_symPowMap_left, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← symPowMap_mul, ← symPowMap_mul, hY,
      symPowMap_smul, LinearMap.smul_apply, peterssonVecInner,
      symPowStdInner, symPowStdInner]
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdetY : Z.imMat.det = (‖M.det‖ ^ 2 / μ ^ 2) * (g • Z).imMat.det := by
    have hdet' : (g • Z).imMat.det = (μ ^ 2 / ‖M.det‖ ^ 2) * Z.imMat.det :=
      det_imMat_gspSmul g Z
    rw [hdet']
    have hnorm : ‖M.det‖ ≠ 0 := norm_ne_zero_iff.mpr hdetM
    field_simp [hμ.ne', hnorm]
  have hstar_det : star (M.det⁻¹ ^ k₂) * M.det⁻¹ ^ k₂ =
      (((‖M.det‖ ^ 2)⁻¹ ^ k₂ : ℝ) : ℂ) := by
    rw [star_pow, ← mul_pow, star_def, map_inv₀, ← mul_inv, Complex.conj_mul']
    push_cast; rfl
  simp only [peterssonIntegrand, siegelSlash]
  have hlin : ∀ (c₁ c₂ : ℂ) (u v : SymPow2 (k₁ - k₂)),
      peterssonVecInner (k₁ - k₂) Z (c₁ • u) (c₂ • v) =
        star c₁ * c₂ * peterssonVecInner (k₁ - k₂) Z u v := fun c₁ c₂ u v ↦ by
    simp only [peterssonVecInner, map_smul, symPowStdInner, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, star_mul']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  set s₃ : ℤ := (k₁ : ℤ) + (k₂ : ℤ) - 3
  set s₆ : ℤ := (k₁ : ℤ) + (k₂ : ℤ) - 6
  set d : ℤ := -((k₁ - k₂ : ℕ) : ℤ)
  rw [hlin, hlin, hvec, hdetY, star_def, Complex.conj_ofReal]
  have hcomb : (((‖M.det‖ ^ 2 / μ ^ 2) * (g • Z).imMat.det) ^ k₂ : ℂ) *
      (((μ ^ s₃ : ℝ) : ℂ) * ((μ ^ s₃ : ℝ) : ℂ) *
        (star (M.det⁻¹ ^ k₂) * M.det⁻¹ ^ k₂ * (μ : ℂ)⁻¹ ^ (k₁ - k₂))) =
      ((μ ^ s₆ : ℝ) : ℂ) * (((g • Z).imMat.det ^ k₂ : ℝ) : ℂ) := by
    rw [mul_pow, div_pow, hstar_det]
    have hnorm : ‖M.det‖ ≠ 0 := norm_ne_zero_iff.mpr hdetM
    have hμinv : (μ : ℂ)⁻¹ ^ (k₁ - k₂) = ((μ ^ d : ℝ) : ℂ) := by
      dsimp only [d]
      rw [_root_.zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
    rw [hμinv]; norm_cast
    have hμpow : μ ^ s₃ * μ ^ s₃ * μ ^ d / (μ ^ 2) ^ k₂ = μ ^ s₆ := by
      rw [← zpow_add₀ hμ.ne', ← zpow_add₀ hμ.ne', ← pow_mul,
        ← zpow_natCast, ← zpow_sub₀ hμ.ne']
      congr 1; dsimp only [s₃, s₆, d]; push_cast; omega
    have hcancel : (‖M.det‖ ^ 2) ^ k₂ * (‖M.det‖ ^ 2)⁻¹ ^ k₂ = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hnorm), one_pow]
    calc
      (‖M.det‖ ^ 2) ^ k₂ / (μ ^ 2) ^ k₂ * (g • Z).imMat.det ^ k₂ *
          (μ ^ s₃ * μ ^ s₃ * ((‖M.det‖ ^ 2)⁻¹ ^ k₂ * μ ^ d))
          = ((‖M.det‖ ^ 2) ^ k₂ * (‖M.det‖ ^ 2)⁻¹ ^ k₂) *
              (μ ^ s₃ * μ ^ s₃ * μ ^ d / (μ ^ 2) ^ k₂) *
              (g • Z).imMat.det ^ k₂ := by ring
      _ = μ ^ s₆ * (g • Z).imMat.det ^ k₂ := by rw [hcancel, one_mul, hμpow]
  set P := peterssonVecInner (k₁ - k₂) (g • Z) (F (g • Z)) (G (g • Z))
  calc
    (((((‖M.det‖ ^ 2 / μ ^ 2) * (g • Z).imMat.det) ^ k₂ : ℝ) : ℂ)) *
        (((μ ^ s₃ : ℝ) : ℂ) * ((μ ^ s₃ : ℝ) : ℂ) *
          (star (M.det⁻¹ ^ k₂) * M.det⁻¹ ^ k₂ * ((μ : ℂ)⁻¹ ^ (k₁ - k₂) * P)))
        = ((((‖M.det‖ ^ 2 / μ ^ 2) * (g • Z).imMat.det) ^ k₂ : ℂ) *
            (((μ ^ s₃ : ℝ) : ℂ) * ((μ ^ s₃ : ℝ) : ℂ) *
              (star (M.det⁻¹ ^ k₂) * M.det⁻¹ ^ k₂ *
                (μ : ℂ)⁻¹ ^ (k₁ - k₂)))) * P := by push_cast; ring
    _ = ((μ ^ s₆ : ℝ) : ℂ) * ((((g • Z).imMat.det ^ k₂ : ℝ) : ℂ) * P) := by
          rw [hcomb]; ring

/-- Exact Petersson density invariance (factor $1$) under the unitary slash operator. -/
theorem peterssonIntegrand_slashUnitary (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    peterssonIntegrand k₁ k₂ (siegelSlashUnitary k₁ k₂ F g)
        (siegelSlashUnitary k₁ k₂ G g) Z =
      peterssonIntegrand k₁ k₂ F G (g • Z) := by
  set μ := gspSimilitude g.1
  have hμ : 0 < μ := g.2.1
  set e : ℝ := ((k₁ : ℝ) + (k₂ : ℝ)) / 2 - ((k₁ : ℤ) + (k₂ : ℤ) - 3 : ℤ)
  have hrel : ∀ H : SiegelUpperHalf → SymPow2 (k₁ - k₂),
      siegelSlashUnitary k₁ k₂ H g Z = (((μ ^ e : ℝ) : ℂ)) • siegelSlash k₁ k₂ H g Z := fun H ↦ by
    simp only [siegelSlashUnitary, siegelSlash, smul_smul]; congr 1; rw [← mul_assoc]; congr 1
    rw [← Complex.ofReal_mul, ← Real.rpow_intCast, ← Real.rpow_add hμ]
    congr 2; dsimp only [e]; ring
  have hlin : ∀ (c : ℝ) (u v : SymPow2 (k₁ - k₂)),
      peterssonVecInner (k₁ - k₂) Z ((c : ℂ) • u) ((c : ℂ) • v) =
        ((c * c : ℝ) : ℂ) * peterssonVecInner (k₁ - k₂) Z u v := fun c u v ↦ by
    simp only [peterssonVecInner, map_smul, symPowStdInner, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, star_mul', Complex.ofReal_mul]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_def, Complex.conj_ofReal]; ring
  rw [peterssonIntegrand, hrel F, hrel G, hlin, ← mul_assoc,
    mul_comm ((Z.imMat.det ^ k₂ : ℝ) : ℂ), mul_assoc]
  change _ * peterssonIntegrand k₁ k₂ (siegelSlash k₁ k₂ F g) (siegelSlash k₁ k₂ G g) Z = _
  rw [peterssonIntegrand_slash_slash k₁ k₂ hk F G g Z, ← mul_assoc]
  have h1 : (((μ ^ e * μ ^ e : ℝ) : ℂ)) * ((μ ^ ((k₁ : ℤ) + (k₂ : ℤ) - 6) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hμ, ← Real.rpow_intCast, ← Real.rpow_add hμ]
    have hexp : e + e + ↑((k₁ : ℤ) + (k₂ : ℤ) - 6) = 0 := by dsimp only [e]; push_cast; ring
    rw [hexp, Real.rpow_zero, Complex.ofReal_one]
  rw [h1, one_mul]

/-- Exact pointwise involution adjoint identity
$P_w(F \mid_w g, G)(Z) = P_w(F, G \mid_w g^*)(g \cdot Z)$. -/
theorem peterssonIntegrand_slash_left_sympInv (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    peterssonIntegrand k₁ k₂ (siegelSlash k₁ k₂ F g) G Z =
      peterssonIntegrand k₁ k₂ F (siegelSlash k₁ k₂ G (sympInv g)) (g • Z) := by
  have hG : G = siegelSlash k₁ k₂ (siegelSlash k₁ k₂ G g⁻¹) g := by
    rw [siegelSlash_mul, inv_mul_cancel, siegelSlash_one]
  conv_lhs => rw [hG]
  rw [peterssonIntegrand_slash_slash k₁ k₂ hk F (siegelSlash k₁ k₂ G g⁻¹) g Z,
    siegelSlash_sympInv k₁ k₂ hk G g]
  simp only [peterssonIntegrand, Pi.smul_apply, peterssonVecInner, map_smul, symPowStdInner,
    Submodule.coe_smul_of_tower, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

end VectorSlash

/-! ### 2. Congruence Subgroups $\Gamma_0^{(2)}(N)$, Cusp Forms, and Petersson Inner Product -/

section CuspFormPetersson

/-- Embedding of $\mathrm{Sp}_4(\mathbb{Z})$ into $\mathrm{GSp}_4^+(R)$ for any ordered ring $R$. -/
@[expose]
def sp4IntToGSp4Pos (R : Type*) [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] :
    symplecticGroup (Fin 2) ℤ →* GSp4Pos R where
  toFun γ := ⟨(γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).map (Int.castRingHom R), by
    rw [isGSp4Pos_iff_exists]
    refine ⟨1, zero_lt_one, ?_⟩
    have hmem := SymplecticGroup.mem_iff'.mp γ.2
    rw [one_smul, ← Matrix.transpose_map, ← Matrix.map_J (Fin 2) (Int.castRingHom R),
      ← Matrix.map_mul, ← Matrix.map_mul, hmem]⟩
  map_one' := by apply Subtype.ext; ext i j; by_cases h : i = j <;> simp [h]
  map_mul' a b := by apply Subtype.ext; ext i j; simp [Matrix.mul_apply]

theorem sp4IntToGSp4Pos_val (R : Type*) [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
    (γ : symplecticGroup (Fin 2) ℤ) :
    (sp4IntToGSp4Pos R γ).1 = γ.1.map (Int.castRingHom R) := rfl

/-- Congruence subgroup $\Gamma_0^{(2)}(N) = \{\gamma \in \mathrm{Sp}_4(\mathbb{Z}) \mid
C(\gamma) \equiv 0 \pmod{N}\}$. -/
@[expose]
def Gamma0Siegel (N : ℕ) : Subgroup (symplecticGroup (Fin 2) ℤ) where
  carrier := { γ | ∀ i j : Fin 2,
    (N : ℤ) ∣ (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₁ i j }
  one_mem' i j := by
    change (N : ℤ) ∣ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₁ i j
    simp [Matrix.toBlocks₂₁]
  mul_mem' {a b} ha hb i j := by
    have hC : ((a * b : symplecticGroup (Fin 2) ℤ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₁ =
        (a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₁ *
          (b : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₁₁ +
        (a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₂ *
          (b : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₁ := by
      change ((a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) *
        (b : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)).toBlocks₂₁ = _
      conv_lhs => rw [← (a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).fromBlocks_toBlocks,
        ← (b : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).fromBlocks_toBlocks,
        Matrix.fromBlocks_multiply]
      rfl
    rw [hC, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (ha i k) _)
      (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hb k j) _)
  inv_mem' {a} ha i j := by
    have hCi : ((a⁻¹ : symplecticGroup (Fin 2) ℤ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₁ =
        -(a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₁ᵀ := by
      rw [SymplecticGroup.coe_inv]
      change (sympInvMat (a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)).toBlocks₂₁ = _
      conv_lhs =>
        rw [← (a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).fromBlocks_toBlocks,
          sympInvMat_fromBlocks]
      rfl
    rw [hCi, Matrix.neg_apply, Matrix.transpose_apply]
    exact dvd_neg.mpr (ha j i)

/-- Image of $\Gamma_0^{(2)}(N)$ inside $\mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose]
def gamma0SiegelSubgroup (N : ℕ) : Subgroup (GSp4Pos ℝ) :=
  (Gamma0Siegel N).map (sp4IntToGSp4Pos ℝ)

/-- Image of $\Gamma_0^{(2)}(N)$ inside $\mathrm{GSp}_4^+(\mathbb{Q})$. -/
@[expose]
def gamma0SiegelRat (N : ℕ) : Subgroup (GSp4Pos ℚ) :=
  (Gamma0Siegel N).map (sp4IntToGSp4Pos ℚ)

theorem gamma0SiegelSubgroup_similitude_one (N : ℕ) {γ : GSp4Pos ℝ}
    (hγ : γ ∈ gamma0SiegelSubgroup N) : gspSimilitude γ.1 = 1 := by
  obtain ⟨g, _, rfl⟩ := hγ
  refine gspSimilitude_eq_of_eq ?_
  have hmem := SymplecticGroup.mem_iff'.mp g.2
  rw [one_smul]
  change ((g : Matrix _ _ ℤ).map (Int.castRingHom ℝ))ᵀ * Matrix.J (Fin 2) ℝ *
    (g : Matrix _ _ ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin 2) ℝ
  rw [← Matrix.transpose_map, ← Matrix.map_J (Fin 2) (Int.castRingHom ℝ),
    ← Matrix.map_mul, ← Matrix.map_mul, hmem]

/-- Central subgroup of nonzero real scalar matrices in $\mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose]
def centerGSp4Pos : Subgroup (GSp4Pos ℝ) where
  carrier := { g | ∃ c : ℝ, c ≠ 0 ∧
    g.1 = c • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) }
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro a b ⟨c₁, hc₁, ha⟩ ⟨c₂, hc₂, hb⟩
    exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by simp [ha, hb, smul_smul, mul_comm]⟩
  inv_mem' := by
    rintro a ⟨c, hc, ha⟩
    have hsim : gspSimilitude a.1 = c * c := gspSimilitude_eq_of_eq (by
      rw [ha]; simp [Matrix.transpose_smul, smul_smul])
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    rw [gsp4Pos_inv_val, hsim, ha, sympInvMat_smul, sympInvMat_one, smul_smul]
    congr 1; field_simp [hc]

instance instNormalCenterGSp4Pos : centerGSp4Pos.Normal where
  conj_mem := by
    rintro g ⟨c, hc, hg⟩ h
    refine ⟨c, hc, ?_⟩
    have hh : h.1 * (h⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel h)
    calc
      (h * g * h⁻¹).1 = h.1 * (c • 1) * (h⁻¹).1 := by simp [hg]
      _ = c • (h.1 * (h⁻¹).1) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = c • 1 := by rw [hh]

/-- Projective positive-similitude symplectic group $\mathrm{PGSp}_4^+(\mathbb{R})$. -/
abbrev PGSp4Pos : Type := GSp4Pos ℝ ⧸ centerGSp4Pos

/-- Projective image of a subgroup $\Gamma \le \mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose]
def projSubgroup (Γ : Subgroup (GSp4Pos ℝ)) : Subgroup PGSp4Pos :=
  Γ.map (QuotientGroup.mk' centerGSp4Pos)

theorem countable_gamma0SiegelSubgroup (N : ℕ) : Countable (gamma0SiegelSubgroup N) := by
  have _ : Countable (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) :=
    Matrix.of.surjective.countable
  have _ : Countable (symplecticGroup (Fin 2) ℤ) := Subtype.countable
  have _ : Countable (Gamma0Siegel N) := Subtype.countable
  have hsurj : Function.Surjective
      (fun g : Gamma0Siegel N ↦
        (⟨sp4IntToGSp4Pos ℝ g.1,
          Subgroup.mem_map_of_mem _ g.2⟩ : gamma0SiegelSubgroup N)) := by
    rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
  exact hsurj.countable

theorem countable_projSubgroup {Γ : Subgroup (GSp4Pos ℝ)} [Countable Γ] :
    Countable (projSubgroup Γ) := by
  have hsurj : Function.Surjective
      (fun g : Γ ↦ (⟨QuotientGroup.mk' centerGSp4Pos g.1,
        Subgroup.mem_map_of_mem _ g.2⟩ : projSubgroup Γ)) := by
    rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
  exact hsurj.countable

instance instMulActionPGSp4Pos : MulAction PGSp4Pos SiegelUpperHalf where
  smul := Quotient.lift (fun g Z ↦ g • Z) fun g₁ g₂ h ↦ by
    funext Z
    have hmem : g₁⁻¹ * g₂ ∈ centerGSp4Pos := (QuotientGroup.leftRel_apply).mp h
    obtain ⟨c, hc, hce⟩ := hmem
    have hg₂ : g₂ = g₁ * gspScalar c hc := by
      have := congrArg (g₁ * ·) (Subtype.ext hce : g₁⁻¹ * g₂ = gspScalar c hc)
      simpa [mul_assoc] using this
    rw [hg₂, mul_smul, gspScalar_smul]
  one_smul Z := one_smul (GSp4Pos ℝ) Z
  mul_smul := by
    intro q₁ q₂ Z
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ => exact mul_smul g₁ g₂ Z

instance instMeasurableConstSMulPGSp4Pos :
    MeasurableConstSMul PGSp4Pos SiegelUpperHalf where
  measurable_const_smul q := by
    induction q using QuotientGroup.induction_on with
    | H g => exact (continuous_gspSmul g).measurable

instance instSMulInvariantMeasurePGSp4Pos :
    SMulInvariantMeasure PGSp4Pos SiegelUpperHalf siegelVolume where
  measure_preimage_smul q s hs := by
    induction q using QuotientGroup.induction_on with
    | H g => exact (measurePreserving_gspSmul g).measure_preimage hs.nullMeasurableSet

/-- Zero extension of a $\mathrm{Sym}^j(\mathbb{C}^2)$-valued function on $\mathbb{H}_2$ to
$\mathbb{C}^3$ outside `siegelDomain`. -/
@[expose]
def siegelExt {j : ℕ} (F : SiegelUpperHalf → SymPow2 j)
    (z : Fin 3 → ℂ) : (Fin j → Fin 2) → ℂ :=
  @dite _ (z ∈ siegelDomain) (Classical.propDecidable _)
    (fun h ↦ (F (ofSiegelDomain z h)).1) (fun _ ↦ 0)

theorem siegelExt_of_mem {j : ℕ} (F : SiegelUpperHalf → SymPow2 j) {z : Fin 3 → ℂ}
    (hz : z ∈ siegelDomain) : siegelExt F z = (F (ofSiegelDomain z hz)).1 := by
  simp [siegelExt, hz]

theorem siegelExt_of_not_mem {j : ℕ} (F : SiegelUpperHalf → SymPow2 j) {z : Fin 3 → ℂ}
    (hz : z ∉ siegelDomain) : siegelExt F z = 0 := by
  simp [siegelExt, hz]

/-- Holomorphic genus-$2$ Siegel cusp form predicate for weight $(k_1, k_2)$ and level $\Gamma$:
complex-differentiable on $\Omega \subset \mathbb{C}^3$, $\Gamma$-modular under `siegelSlash`,
and bounded invariant Petersson norm on $\mathbb{H}_2$. -/
@[expose]
def IsSiegelCuspForm (Γ : Subgroup (GSp4Pos ℝ)) (k₁ k₂ : ℕ)
    (F : SiegelUpperHalf → SymPow2 (k₁ - k₂)) : Prop :=
  DifferentiableOn ℂ (siegelExt F) siegelDomain ∧
    (∀ γ ∈ Γ, siegelSlash k₁ k₂ F γ = F) ∧
    ∃ B : ℝ, ∀ Z : SiegelUpperHalf, peterssonNormSq k₁ k₂ F Z ≤ B

theorem continuous_of_isSiegelCuspForm {Γ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ}
    {F : SiegelUpperHalf → SymPow2 (k₁ - k₂)} (hF : IsSiegelCuspForm Γ k₁ k₂ F) :
    Continuous F := by
  refine continuous_induced_rng.mpr ?_
  have hcontOn := hF.1.continuousOn
  have heq : Subtype.val ∘ F = siegelExt F ∘ siegelCoords := by
    funext Z
    simp only [Function.comp_apply, siegelExt_of_mem F (siegelCoords_mem_siegelDomain Z),
      ofSiegelDomain_siegelCoords]
  rw [heq]
  exact hcontOn.comp_continuous isOpenEmbedding_siegelCoords.continuous
    siegelCoords_mem_siegelDomain

/-- Slashing a holomorphic cusp form on $\Gamma$ by $g \in \mathrm{GSp}_4^+(\mathbb{R})$ produces a
holomorphic cusp form on the conjugate subgroup $g^{-1} \Gamma g$. -/
theorem isSiegelCuspForm_slash {Γ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    {F : SiegelUpperHalf → SymPow2 (k₁ - k₂)} (hF : IsSiegelCuspForm Γ k₁ k₂ F)
    (g : GSp4Pos ℝ) :
    IsSiegelCuspForm (Γ.map (MulAut.conj g⁻¹).toMonoidHom) k₁ k₂
      (siegelSlash k₁ k₂ F g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    let Z := ofSiegelDomain z hz
    have hzZ : siegelCoords Z = z := siegelCoords_ofSiegelDomain z hz
    have hActDiff : DifferentiableAt ℂ (gspCoordsAct g) z :=
      hzZ ▸ (hasFDerivAt_gspCoordsAct g Z).differentiableAt
    have hF_at : DifferentiableAt ℂ (siegelExt F) (gspCoordsAct g z) := by
      have hgZ : gspCoordsAct g z ∈ siegelDomain := by
        rw [← hzZ, gspCoordsAct_siegelCoords]; exact siegelCoords_mem_siegelDomain (g • Z)
      exact hF.1.differentiableAt (isOpen_siegelDomain.mem_nhds hgZ)
    have hcompF : DifferentiableAt ℂ (fun w ↦ siegelExt F (gspCoordsAct g w)) z :=
      hF_at.comp z hActDiff
    let Q : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun w ↦ gspBlockC g * sym2OfVec w + gspBlockD g
    have hQdiff : DifferentiableAt ℂ Q z := by
      refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
      have heq : (fun w ↦ Q w i j) =
          fun w ↦ (∑ k : Fin 2, gspBlockC g i k * sym2OfVec w k j) + gspBlockD g i j :=
        funext fun w ↦ by simp [Q, Matrix.mul_apply]
      rw [heq]
      refine (DifferentiableAt.fun_sum fun k _ ↦ ?_).add (differentiableAt_const _)
      refine (differentiableAt_const _).mul ?_
      have hcoord : ∀ idx : Fin 3, DifferentiableAt ℂ (fun w : Fin 3 → ℂ ↦ w idx) z :=
        fun idx ↦ differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℂ)) idx
      fin_cases k <;> fin_cases j
      · simpa [sym2OfVec_zero_zero] using hcoord 0
      · simpa [sym2OfVec_zero_one] using hcoord 1
      · simpa [sym2OfVec_one_zero] using hcoord 1
      · simpa [sym2OfVec_one_one] using hcoord 2
    have hQz : Q z = petAutoFactor g Z := rfl
    have hQdet : (Q z).det ≠ 0 := hQz ▸ det_automorphyFactor_ne_zero g Z
    have hQinv : DifferentiableAt ℂ (fun w ↦ (Q w)⁻¹) z :=
      differentiableAt_matrix_inv_fin2 hQdiff hQdet
    have hdetDiff : DifferentiableAt ℂ (fun w ↦ (Q w).det) z := by
      have hent : ∀ i j, DifferentiableAt ℂ (fun w ↦ Q w i j) z := fun i j ↦
        differentiableAt_pi.mp (differentiableAt_pi.mp hQdiff i) j
      have heq : (fun w ↦ (Q w).det) = fun w ↦ Q w 0 0 * Q w 1 1 - Q w 0 1 * Q w 1 0 :=
        funext fun w ↦ Matrix.det_fin_two (Q w)
      rw [heq]
      exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
    have hprodDiff : ∀ (s : Finset (Fin (k₁ - k₂)))
        (f : Fin (k₁ - k₂) → (Fin 3 → ℂ) → ℂ),
        (∀ t ∈ s, DifferentiableAt ℂ (f t) z) →
          DifferentiableAt ℂ (fun w ↦ ∏ t ∈ s, f t w) z := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp only [Finset.prod_cons]
        exact (hf a (Finset.mem_cons_self a s)).mul
          (ih fun t ht ↦ hf t (Finset.mem_cons_of_mem ht))
    have hraw : DifferentiableAt ℂ (fun (w : Fin 3 → ℂ) (α : Fin (k₁ - k₂) → Fin 2) ↦
        (((gspSimilitude g.1 : ℝ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - 3) : ℝ) : ℂ) *
          ((Q w).det⁻¹ ^ k₂ *
            ∑ β : Fin (k₁ - k₂) → Fin 2,
              (∏ t : Fin (k₁ - k₂), (Q w)⁻¹ (α t) (β t)) *
                siegelExt F (gspCoordsAct g w) β)) z := by
      refine differentiableAt_pi.mpr fun α ↦ ?_
      refine (differentiableAt_const _).mul (((hdetDiff.inv hQdet).pow k₂).mul ?_)
      refine DifferentiableAt.fun_sum fun β _ ↦ ?_
      refine (hprodDiff Finset.univ (fun t w ↦ (Q w)⁻¹ (α t) (β t)) fun t _ ↦ ?_).mul ?_
      · exact differentiableAt_pi.mp (differentiableAt_pi.mp hQinv (α t)) (β t)
      · exact differentiableAt_pi.mp hcompF β
    have hev : siegelExt (siegelSlash k₁ k₂ F g) =ᶠ[nhds z]
        (fun (w : Fin 3 → ℂ) (α : Fin (k₁ - k₂) → Fin 2) ↦
          (((gspSimilitude g.1 : ℝ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - 3) : ℝ) : ℂ) *
            ((Q w).det⁻¹ ^ k₂ *
              ∑ β : Fin (k₁ - k₂) → Fin 2,
                (∏ t : Fin (k₁ - k₂), (Q w)⁻¹ (α t) (β t)) *
                  siegelExt F (gspCoordsAct g w) β)) := by
      filter_upwards [isOpen_siegelDomain.mem_nhds hz] with w hw
      have hgw : gspCoordsAct g w = siegelCoords (g • ofSiegelDomain w hw) := by
        conv_lhs => rw [← siegelCoords_ofSiegelDomain w hw]
        exact gspCoordsAct_siegelCoords g (ofSiegelDomain w hw)
      have hgwd : gspCoordsAct g w ∈ siegelDomain :=
        hgw ▸ siegelCoords_mem_siegelDomain (g • ofSiegelDomain w hw)
      funext α
      rw [siegelExt_of_mem _ hw, siegelExt_of_mem _ hgwd]
      simp only [siegelSlash, symPowMap, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hof : ofSiegelDomain (gspCoordsAct g w) hgwd = g • ofSiegelDomain w hw := by
        rw [← ofSiegelDomain_siegelCoords (g • ofSiegelDomain w hw)]; congr 1
      rw [hof]; rfl
    exact (hraw.congr_of_eventuallyEq hev).differentiableWithinAt
  · rintro _ ⟨γ, hγ, rfl⟩
    have hconj : (MulAut.conj g⁻¹).toMonoidHom γ = g⁻¹ * γ * g := by simp
    rw [hconj, siegelSlash_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
      ← siegelSlash_mul, hF.2.1 γ hγ]
  · obtain ⟨B, hB⟩ := hF.2.2
    refine ⟨gspSimilitude g.1 ^ ((k₁ : ℤ) + (k₂ : ℤ) - 6) * max B 0, fun Z ↦ ?_⟩
    have hpt := peterssonIntegrand_slash_slash k₁ k₂ hk F F g Z
    rw [peterssonIntegrand_self_eq_ofReal, peterssonIntegrand_self_eq_ofReal,
      ← Complex.ofReal_mul] at hpt
    have hR := Complex.ofReal_injective hpt
    rw [hR]
    exact mul_le_mul_of_nonneg_left ((hB (g • Z)).trans (le_max_left _ _))
      (zpow_nonneg g.2.1.le _)

/-- Complex vector space $S_{(k_1, k_2)}(\Gamma)$ of holomorphic genus-$2$ Siegel cusp forms. -/
@[expose]
def PetSiegelCuspSpace (Γ : Subgroup (GSp4Pos ℝ)) (k₁ k₂ : ℕ) :
    Submodule ℂ (SiegelUpperHalf → SymPow2 (k₁ - k₂)) where
  carrier := { F | IsSiegelCuspForm Γ k₁ k₂ F }
  zero_mem' := ⟨by
      have heq : siegelExt (0 : SiegelUpperHalf → SymPow2 (k₁ - k₂)) = 0 := by
        funext z
        by_cases hz : z ∈ siegelDomain
        · simp [siegelExt_of_mem _ hz]
        · exact siegelExt_of_not_mem _ hz
      rw [heq]; exact differentiableOn_const _,
    fun _ _ ↦ by funext Z; simp [siegelSlash],
    ⟨0, fun Z ↦ by simp [peterssonNormSq, peterssonVecInner, symPowStdInner]⟩⟩
  add_mem' := by
    rintro F G ⟨hFd, hFm, BF, hFB⟩ ⟨hGd, hGm, BG, hGB⟩
    refine ⟨?_, fun γ hγ ↦ by rw [siegelSlash_add, hFm γ hγ, hGm γ hγ],
      ⟨2 * BF + 2 * BG, fun Z ↦ ?_⟩⟩
    · have heq : siegelExt (F + G) = fun z ↦ siegelExt F z + siegelExt G z := by
        funext z
        by_cases hz : z ∈ siegelDomain
        · simp [siegelExt_of_mem _ hz]
        · simp [siegelExt_of_not_mem _ hz]
      rw [heq]; exact hFd.add hGd
    · have hnorm : peterssonNormSq k₁ k₂ (F + G) Z ≤
          2 * peterssonNormSq k₁ k₂ F Z + 2 * peterssonNormSq k₁ k₂ G Z := by
        obtain ⟨LC, _, hY⟩ := exists_cholesky_complex Z
        have hre : ∀ H : SiegelUpperHalf → SymPow2 (k₁ - k₂),
            (peterssonVecInner (k₁ - k₂) Z (H Z) (H Z)).re =
              ∑ α : Fin (k₁ - k₂) → Fin 2,
                ‖(symPowMap (k₁ - k₂) LC (H Z)).1 α‖ ^ 2 := fun H ↦ by
          rw [peterssonVecInner, hY, symPowMap_mul, LinearMap.comp_apply,
            ← symPowStdInner_symPowMap_left, symPowStdInner, Complex.re_sum]
          exact Finset.sum_congr rfl fun α _ ↦ by
            rw [star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [peterssonNormSq, peterssonNormSq, peterssonNormSq, hre (F + G), hre F, hre G]
        have hsum : ∑ α, ‖(symPowMap (k₁ - k₂) LC ((F + G) Z)).1 α‖ ^ 2 ≤
            2 * ∑ α, ‖(symPowMap (k₁ - k₂) LC (F Z)).1 α‖ ^ 2 +
              2 * ∑ α, ‖(symPowMap (k₁ - k₂) LC (G Z)).1 α‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun α _ ↦ ?_
          simp only [Pi.add_apply, map_add, Submodule.coe_add]
          have htri := norm_add_le ((symPowMap (k₁ - k₂) LC (F Z)).1 α)
            ((symPowMap (k₁ - k₂) LC (G Z)).1 α)
          nlinarith [sq_nonneg (‖(symPowMap (k₁ - k₂) LC (F Z)).1 α‖ -
            ‖(symPowMap (k₁ - k₂) LC (G Z)).1 α‖),
            norm_nonneg ((symPowMap (k₁ - k₂) LC (F Z)).1 α),
            norm_nonneg ((symPowMap (k₁ - k₂) LC (G Z)).1 α),
            norm_nonneg ((symPowMap (k₁ - k₂) LC (F Z)).1 α +
              (symPowMap (k₁ - k₂) LC (G Z)).1 α)]
        have hdet0 : 0 ≤ Z.imMat.det ^ k₂ := pow_nonneg Z.det_imMat_pos.le k₂
        nlinarith
      linarith [hFB Z, hGB Z]
  smul_mem' := by
    rintro c F ⟨hFd, hFm, BF, hFB⟩
    refine ⟨?_, fun γ hγ ↦ by rw [siegelSlash_smul, hFm γ hγ],
      ⟨‖c‖ ^ 2 * max BF 0, fun Z ↦ ?_⟩⟩
    · have heq : siegelExt (c • F) = fun z ↦ c • siegelExt F z := by
        funext z
        by_cases hz : z ∈ siegelDomain
        · simp [siegelExt_of_mem _ hz]
        · simp [siegelExt_of_not_mem _ hz]
      rw [heq]; exact hFd.const_smul c
    · have hsc :
          peterssonNormSq k₁ k₂ (c • F) Z = ‖c‖ ^ 2 * peterssonNormSq k₁ k₂ F Z := by
        have h1 : peterssonVecInner (k₁ - k₂) Z (c • F Z) (c • F Z) =
            ((‖c‖ ^ 2 : ℝ) : ℂ) * peterssonVecInner (k₁ - k₂) Z (F Z) (F Z) := by
          simp only [peterssonVecInner, map_smul, symPowStdInner, Submodule.coe_smul_of_tower,
            Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
            rw [star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          rw [← hcc]; ring
        rw [peterssonNormSq, peterssonNormSq, Pi.smul_apply, h1, Complex.re_ofReal_mul]
        ring
      rw [hsc]
      exact mul_le_mul_of_nonneg_left ((hFB Z).trans (le_max_left _ _)) (sq_nonneg ‖c‖)

/-- Trace pairing $\mathrm{tr}(T Z) = n Z_{00} + r Z_{01} + m Z_{11}$ for
$T \in \Lambda_2^+$ and $Z \in M_2(\mathbb{C})$. -/
@[expose] def petTrSiegel (T : HalfIntSym2Pos) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (T.n : ℂ) * Z 0 0 + (T.r : ℂ) * Z 0 1 + (T.m : ℂ) * Z 1 1

/-- Strict positivity $\mathrm{tr}(T Y) > 0$ for every $T \in \Lambda_2^{>0}$ and
$Z \in \mathbb{H}_2$. -/
theorem re_siegelTrace_imMat_pos {T : HalfIntSym2Pos} (hT : T.IsPosDef) (Z : SiegelUpperHalf) :
    0 < (T.n : ℝ) * Z.imMat 0 0 + (T.r : ℝ) * Z.imMat 0 1 + (T.m : ℝ) * Z.imMat 1 1 := by
  obtain ⟨hsym, h00, hdet⟩ := (petPosDef2_iff Z.imMat).mp Z.imMat_posDef
  have hTm : (0 : ℝ) < T.m := Nat.cast_pos.mpr (HalfIntSym2Pos.pos_of_isPosDef hT).2
  have hTn : (0 : ℝ) < T.n := Nat.cast_pos.mpr (HalfIntSym2Pos.pos_of_isPosDef hT).1
  have hTdet : (T.r : ℝ) ^ 2 < 4 * (T.n : ℝ) * (T.m : ℝ) := by
    have hZ : (0 : ℤ) < 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 := hT
    have hR : (0 : ℝ) < (4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 : ℤ) := Int.cast_pos.mpr hZ
    push_cast at hR; linarith
  have h11 : 0 < Z.imMat 1 1 := Z.imMat_posDef.diag_pos (i := 1)
  have hYsq : Z.imMat 0 1 ^ 2 < Z.imMat 0 0 * Z.imMat 1 1 := by
    have := hdet; rw [Matrix.det_fin_two, ← hsym] at this; nlinarith
  have hprod : ((T.r : ℝ) * Z.imMat 0 1) ^ 2 <
      (2 * Real.sqrt ((T.n : ℝ) * Z.imMat 0 0 * ((T.m : ℝ) * Z.imMat 1 1))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (T.r : ℝ), sq_nonneg (Z.imMat 0 1)]
  have hsqrt : |((T.r : ℝ) * Z.imMat 0 1)| <
      2 * Real.sqrt ((T.n : ℝ) * Z.imMat 0 0 * ((T.m : ℝ) * Z.imMat 1 1)) := by
    have hnn : 0 ≤ 2 * Real.sqrt ((T.n : ℝ) * Z.imMat 0 0 * ((T.m : ℝ) * Z.imMat 1 1)) := by
      positivity
    nlinarith [sq_abs ((T.r : ℝ) * Z.imMat 0 1), abs_nonneg ((T.r : ℝ) * Z.imMat 0 1)]
  have hamgm : 2 * Real.sqrt ((T.n : ℝ) * Z.imMat 0 0 * ((T.m : ℝ) * Z.imMat 1 1)) ≤
      (T.n : ℝ) * Z.imMat 0 0 + (T.m : ℝ) * Z.imMat 1 1 := by
    have ha : 0 ≤ (T.n : ℝ) * Z.imMat 0 0 := by positivity
    have hb : 0 ≤ (T.m : ℝ) * Z.imMat 1 1 := by positivity
    rw [Real.sqrt_mul ha]
    nlinarith [sq_nonneg (Real.sqrt ((T.n : ℝ) * Z.imMat 0 0) -
      Real.sqrt ((T.m : ℝ) * Z.imMat 1 1)), Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [neg_abs_le ((T.r : ℝ) * Z.imMat 0 1)]

/-- Exponential decay bound $\|e^{2\pi i \mathrm{tr}(T Z)}\| < 1$ for
$T \in \Lambda_2^{>0}$ and $Z \in \mathbb{H}_2$. -/
theorem norm_exp_siegelTrace_lt_one {T : HalfIntSym2Pos} (hT : T.IsPosDef) (Z : SiegelUpperHalf) :
    ‖Complex.exp (2 * Real.pi * Complex.I * petTrSiegel T Z.1)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * petTrSiegel T Z.1).re =
      -(2 * Real.pi * ((T.n : ℝ) * Z.imMat 0 0 + (T.r : ℝ) * Z.imMat 0 1 +
        (T.m : ℝ) * Z.imMat 1 1)) := by
    simp [petTrSiegel, SiegelUpperHalf.imMat_apply]
  rw [hre]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity)
    (re_siegelTrace_imMat_pos hT Z)))

/-- Cuspidal genus-$2$ Fourier expansion predicate supported strictly on $\Lambda_2^{>0}$. -/
@[expose] def HasCuspidalFourierExpansion {j : ℕ} (F : SiegelUpperHalf → SymPow2 j)
    (a : HalfIntSym2Pos → SymPow2 j) : Prop :=
  (∀ T : HalfIntSym2Pos, ¬ T.IsPosDef → a T = 0) ∧
    ∀ Z : SiegelUpperHalf,
      HasSum (fun T : HalfIntSym2Pos ↦
        Complex.exp (2 * Real.pi * Complex.I * petTrSiegel T Z.1) • a T) (F Z)

/-- Genuine Hermitian Petersson inner product
$\langle F, G \rangle_D = \int_D P_{(k_1, k_2)}(F, G)(Z)\, d\mu(Z)$. -/
@[expose] def peterssonInner (k₁ k₂ : ℕ) (D : Set SiegelUpperHalf)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) : ℂ :=
  ∫ Z in D, peterssonIntegrand k₁ k₂ F G Z ∂siegelVolume

theorem peterssonInner_eq_integral (k₁ k₂ : ℕ) (D : Set SiegelUpperHalf)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) :
    peterssonInner k₁ k₂ D F G = ∫ Z in D, peterssonIntegrand k₁ k₂ F G Z ∂siegelVolume := rfl

theorem peterssonInner_zero_left (k₁ k₂ : ℕ) (D : Set SiegelUpperHalf)
    (G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) : peterssonInner k₁ k₂ D 0 G = 0 := by
  simp [peterssonInner, peterssonIntegrand, peterssonVecInner, symPowStdInner]

theorem peterssonNormSq_eq (k₁ k₂ : ℕ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (Z : SiegelUpperHalf) :
    peterssonNormSq k₁ k₂ F Z =
      Z.imMat.det ^ k₂ * (peterssonVecInner (k₁ - k₂) Z (F Z) (F Z)).re := rfl

theorem continuous_peterssonIntegrand {k₁ k₂ : ℕ}
    {F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)} (hF : Continuous F) (hG : Continuous G) :
    Continuous (peterssonIntegrand k₁ k₂ F G) := by
  have hent : ∀ i j : Fin 2, Continuous (fun Z : SiegelUpperHalf ↦ (Z.1 i j).im) := fun i j ↦
    Complex.continuous_im.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → SiegelUpperHalf → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun Z ↦ ∑ i ∈ s, f i Z) := by
    intro ι s f hf; induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
  have hprod : ∀ {ι : Type} (s : Finset ι) (f : ι → SiegelUpperHalf → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun Z ↦ ∏ i ∈ s, f i Z) := by
    intro ι s f hf; induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp only [Finset.prod_cons]
      exact (hf a (Finset.mem_cons_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
  have hdet : Continuous (fun Z : SiegelUpperHalf ↦ ((Z.imMat.det ^ k₂ : ℝ) : ℂ)) := by
    have heq : (fun Z : SiegelUpperHalf ↦ Z.imMat.det) =
        fun Z ↦ (Z.1 0 0).im * (Z.1 1 1).im - (Z.1 0 1).im * (Z.1 1 0).im := by
      ext Z; simp [SiegelUpperHalf.imMat_apply, Matrix.det_fin_two]
    have hdetR : Continuous (fun Z : SiegelUpperHalf ↦ Z.imMat.det) := by
      rw [heq]; exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
    exact Complex.continuous_ofReal.comp (hdetR.pow k₂)
  have hvec : Continuous (fun Z : SiegelUpperHalf ↦
      peterssonVecInner (k₁ - k₂) Z (F Z) (G Z)) := by
    simp only [peterssonVecInner, symPowStdInner, symPowMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine hsum (Finset.univ : Finset (Fin (k₁ - k₂) → Fin 2)) _ fun α _ ↦ ?_
    refine (continuous_star.comp
      ((continuous_apply α).comp (continuous_subtype_val.comp hF))).mul ?_
    refine hsum (Finset.univ : Finset (Fin (k₁ - k₂) → Fin 2)) _ fun β _ ↦ ?_
    refine (hprod (Finset.univ : Finset (Fin (k₁ - k₂))) _ fun t _ ↦ ?_).mul
      ((continuous_apply β).comp (continuous_subtype_val.comp hG))
    exact Complex.continuous_ofReal.comp (hent (α t) (β t))
  exact hdet.mul hvec

/-- Integrability of the Petersson integrand of any two Siegel cusp forms over any set of finite
symplectic volume. -/
theorem integrableOn_peterssonIntegrand {Γ₁ Γ₂ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ}
    {F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : IsSiegelCuspForm Γ₁ k₁ k₂ F) (hG : IsSiegelCuspForm Γ₂ k₁ k₂ G)
    {D : Set SiegelUpperHalf} (hD : siegelVolume D < ⊤) :
    IntegrableOn (peterssonIntegrand k₁ k₂ F G) D siegelVolume := by
  obtain ⟨BF, hFB⟩ := hF.2.2
  obtain ⟨BG, hGB⟩ := hG.2.2
  have hmeas : AEStronglyMeasurable (peterssonIntegrand k₁ k₂ F G) (siegelVolume.restrict D) :=
    (continuous_peterssonIntegrand (continuous_of_isSiegelCuspForm hF)
      (continuous_of_isSiegelCuspForm hG)).aestronglyMeasurable
  have hC : ∀ Z : SiegelUpperHalf,
      ‖peterssonIntegrand k₁ k₂ F G Z‖ ≤
        Real.sqrt (max BF 0) * Real.sqrt (max BG 0) := fun Z ↦ by
    refine (norm_peterssonIntegrand_le k₁ k₂ F G Z).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt ((hFB Z).trans (le_max_left _ _)))
      (Real.sqrt_le_sqrt ((hGB Z).trans (le_max_left _ _)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have _ : IsFiniteMeasure (siegelVolume.restrict D) := ⟨by simpa using hD⟩
  exact Integrable.of_bound hmeas (Real.sqrt (max BF 0) * Real.sqrt (max BG 0))
    (Filter.Eventually.of_forall hC)

/-- Exact conjugate-symmetry $\langle G, F \rangle_D = \overline{\langle F, G \rangle_D}$. -/
theorem peterssonInner_conj_symm (k₁ k₂ : ℕ) (D : Set SiegelUpperHalf)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) :
    star (peterssonInner k₁ k₂ D F G) = peterssonInner k₁ k₂ D G F := by
  rw [peterssonInner, peterssonInner, star_def, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun Z ↦ ?_)
  simp only [peterssonIntegrand, map_mul, Complex.conj_ofReal]
  rw [← star_def, peterssonVecInner_conj_symm]

/-- Sesquilinearity (additivity in the first slot). -/
theorem peterssonInner_add_left {Γ₁ Γ₂ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ}
    {F₁ F₂ G : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF₁ : IsSiegelCuspForm Γ₁ k₁ k₂ F₁) (hF₂ : IsSiegelCuspForm Γ₁ k₁ k₂ F₂)
    (hG : IsSiegelCuspForm Γ₂ k₁ k₂ G)
    {D : Set SiegelUpperHalf} (hD : siegelVolume D < ⊤) :
    peterssonInner k₁ k₂ D (F₁ + F₂) G =
      peterssonInner k₁ k₂ D F₁ G + peterssonInner k₁ k₂ D F₂ G := by
  have hpt : peterssonIntegrand k₁ k₂ (F₁ + F₂) G =
      peterssonIntegrand k₁ k₂ F₁ G + peterssonIntegrand k₁ k₂ F₂ G := by
    funext Z
    simp only [peterssonIntegrand, peterssonVecInner, symPowStdInner, Pi.add_apply,
      Submodule.coe_add, star_add, add_mul, Finset.sum_add_distrib, mul_add]
  rw [peterssonInner, hpt]
  exact integral_add (integrableOn_peterssonIntegrand hF₁ hG hD)
    (integrableOn_peterssonIntegrand hF₂ hG hD)

/-- Sesquilinearity (additivity in the second slot). -/
theorem peterssonInner_add_right {Γ₁ Γ₂ : Subgroup (GSp4Pos ℝ)} {k₁ k₂ : ℕ}
    {F G₁ G₂ : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : IsSiegelCuspForm Γ₁ k₁ k₂ F) (hG₁ : IsSiegelCuspForm Γ₂ k₁ k₂ G₁)
    (hG₂ : IsSiegelCuspForm Γ₂ k₁ k₂ G₂)
    {D : Set SiegelUpperHalf} (hD : siegelVolume D < ⊤) :
    peterssonInner k₁ k₂ D F (G₁ + G₂) =
      peterssonInner k₁ k₂ D F G₁ + peterssonInner k₁ k₂ D F G₂ := by
  have h := congrArg star (peterssonInner_add_left hG₁ hG₂ hF hD)
  simpa [peterssonInner_conj_symm] using h

/-- Sesquilinearity (conjugate-homogeneity in the first slot). -/
theorem peterssonInner_smul_left (k₁ k₂ : ℕ) (D : Set SiegelUpperHalf) (c : ℂ)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) :
    peterssonInner k₁ k₂ D (c • F) G = star c * peterssonInner k₁ k₂ D F G := by
  have hpt : peterssonIntegrand k₁ k₂ (c • F) G =
      fun Z ↦ star c * peterssonIntegrand k₁ k₂ F G Z := by
    funext Z
    simp only [peterssonIntegrand, peterssonVecInner, symPowStdInner, Pi.smul_apply,
      Submodule.coe_smul_of_tower, smul_eq_mul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [peterssonInner, hpt, integral_const_mul]; rfl

/-- Exact $\mathrm{GSp}_4^+(\mathbb{R})$ slash transformation of `peterssonInner`:
$\langle F \mid_w g, G \mid_w g \rangle_D =
\mu(g)^{k_1 + k_2 - 6} \langle F, G \rangle_{g \cdot D}$. -/
theorem peterssonInner_slash_slash (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) (D : Set SiegelUpperHalf)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (g : GSp4Pos ℝ) :
    peterssonInner k₁ k₂ D (siegelSlash k₁ k₂ F g) (siegelSlash k₁ k₂ G g) =
      ((gspSimilitude g.1 ^ ((k₁ : ℤ) + (k₂ : ℤ) - 6) : ℝ) : ℂ) *
        peterssonInner k₁ k₂ (g • D) F G := by
  rw [peterssonInner, peterssonInner, ← Set.image_smul,
    (measurePreserving_gspSmul g).setIntegral_image_emb (measurableEmbedding_gspSmul g)]
  simp_rw [peterssonIntegrand_slash_slash k₁ k₂ hk F G g]
  exact integral_const_mul _ _

/-- Exact unitary right-slash isometry:
$\langle F \mid^{\mathrm{u}}_w g, G \mid^{\mathrm{u}}_w g \rangle_D =
\langle F, G \rangle_{g \cdot D}$. -/
theorem peterssonInner_slash_unitary (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (D : Set SiegelUpperHalf)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (g : GSp4Pos ℝ) :
    peterssonInner k₁ k₂ D (siegelSlashUnitary k₁ k₂ F g)
        (siegelSlashUnitary k₁ k₂ G g) =
      peterssonInner k₁ k₂ (g • D) F G := by
  rw [peterssonInner, peterssonInner, ← Set.image_smul,
    (measurePreserving_gspSmul g).setIntegral_image_emb (measurableEmbedding_gspSmul g)]
  simp_rw [peterssonIntegrand_slashUnitary k₁ k₂ hk F G g]

/-- Exact symplectic-involution adjoint identity for a single slash:
$\langle F \mid_w g, G \rangle_D = \langle F, G \mid_w g^* \rangle_{g \cdot D}$. -/
theorem peterssonInner_slash_left_sympInv (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (D : Set SiegelUpperHalf)
    (F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)) (g : GSp4Pos ℝ) :
    peterssonInner k₁ k₂ D (siegelSlash k₁ k₂ F g) G =
      peterssonInner k₁ k₂ (g • D) F (siegelSlash k₁ k₂ G (sympInv g)) := by
  rw [peterssonInner, peterssonInner, ← Set.image_smul,
    (measurePreserving_gspSmul g).setIntegral_image_emb (measurableEmbedding_gspSmul g)]
  simp_rw [peterssonIntegrand_slash_left_sympInv k₁ k₂ hk F G g]

/-- Projective invariance of `peterssonIntegrand` for $\Gamma$-modular forms of similitude $1$. -/
theorem peterssonIntegrand_proj_smul_of_mem {Γ : Subgroup (GSp4Pos ℝ)}
    (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    {F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : ∀ γ ∈ Γ, siegelSlash k₁ k₂ F γ = F)
    (hG : ∀ γ ∈ Γ, siegelSlash k₁ k₂ G γ = G)
    (q : projSubgroup Γ) (Z : SiegelUpperHalf) :
    peterssonIntegrand k₁ k₂ F G (q • Z) = peterssonIntegrand k₁ k₂ F G Z := by
  obtain ⟨γ, hγ, hq⟩ := q.2
  have hact : q • Z = γ • Z := by
    change (q : PGSp4Pos) • Z = γ • Z
    rw [← hq]; rfl
  rw [hact]
  have h1 := peterssonIntegrand_slash_slash k₁ k₂ hk F G γ Z
  rw [hF γ hγ, hG γ hγ, hΓ γ hγ, _root_.one_zpow, Complex.ofReal_one, one_mul] at h1
  exact h1.symm

/-- Fundamental-domain independence of the Petersson inner product on $S_{(k_1, k_2)}(\Gamma)$. -/
theorem peterssonInner_eq_of_isFundamentalDomain {Γ : Subgroup (GSp4Pos ℝ)}
    [Countable (projSubgroup Γ)] (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) {F G : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : ∀ γ ∈ Γ, siegelSlash k₁ k₂ F γ = F)
    (hG : ∀ γ ∈ Γ, siegelSlash k₁ k₂ G γ = G)
    {D₁ D₂ : Set SiegelUpperHalf}
    (hD₁ : IsFundamentalDomain (projSubgroup Γ) D₁ siegelVolume)
    (hD₂ : IsFundamentalDomain (projSubgroup Γ) D₂ siegelVolume) :
    peterssonInner k₁ k₂ D₁ F G = peterssonInner k₁ k₂ D₂ F G :=
  hD₁.setIntegral_eq hD₂ (peterssonIntegrand_proj_smul_of_mem hΓ hk hF hG)

/-- Non-negativity of $\mathrm{Re}\langle F, F \rangle_D$ over any domain $D$. -/
theorem re_peterssonInner_self_nonneg (k₁ k₂ : ℕ) (D : Set SiegelUpperHalf)
    (F : SiegelUpperHalf → SymPow2 (k₁ - k₂)) :
    0 ≤ (peterssonInner k₁ k₂ D F F).re := by
  rw [peterssonInner]
  simp_rw [peterssonIntegrand_self_eq_ofReal, ← RCLike.ofReal_eq_complex_ofReal]
  rw [integral_ofReal, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun Z ↦ peterssonNormSq_nonneg k₁ k₂ F Z

/-- Every nonempty open subset of $\mathbb{H}_2$ has strictly positive symplectic volume. -/
theorem siegelVolume_pos_of_isOpen {U : Set SiegelUpperHalf} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < siegelVolume U := by
  rw [siegelVolume_apply_eq_lintegral]
  have hU' : IsOpen (siegelCoords '' U) := isOpenEmbedding_siegelCoords.isOpenMap U hU
  have hne' : (siegelCoords '' U).Nonempty := hne.image siegelCoords
  have hpos_vol : 0 < volume (siegelCoords '' U) := hU'.measure_pos volume hne'
  by_contra h0
  have hzero : ∫⁻ z in siegelCoords '' U,
      ENNReal.ofReal (((petIm (sym2OfVec z)).det)⁻¹ ^ 3) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hae := (lintegral_eq_zero_iff' (by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp
      ((Continuous.measurable ?_).inv.pow_const 3))
    have heq : (fun z : Fin 3 → ℂ ↦ (petIm (sym2OfVec z)).det) =
        fun z ↦ (z 0).im * (z 2).im - (z 1).im ^ 2 := by
      ext z
      simp [petIm_apply, sym2OfVec_zero_zero, sym2OfVec_zero_one, sym2OfVec_one_zero,
        sym2OfVec_one_one, Matrix.det_fin_two, pow_two]
    rw [heq]; fun_prop)).mp hzero
  have hpos_ae : ∀ᵐ z ∂(volume.restrict (siegelCoords '' U)),
      0 < ENNReal.ofReal (((petIm (sym2OfVec z)).det)⁻¹ ^ 3) := by
    rw [ae_restrict_iff' hU'.measurableSet]
    refine Filter.Eventually.of_forall ?_
    rintro _ ⟨Z, -, rfl⟩
    rw [sym2OfVec_siegelCoords Z]
    exact ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr Z.det_imMat_pos) 3)
  have hfalse : ∀ᵐ _ ∂(volume.restrict (siegelCoords '' U)), False :=
    (hae.and hpos_ae).mono fun _ ⟨h1, h2⟩ ↦ (ne_of_gt h2) h1
  rw [ae_iff] at hfalse
  exact hpos_vol.ne' (by simpa [Measure.restrict_apply_univ] using hfalse)

/-- Strict positive-definiteness of the Petersson inner product: for any nonzero holomorphic cusp
form $F \in S_{(k_1, k_2)}(\Gamma)$ over a finite-volume fundamental domain $D$ of
$\mathrm{proj}(\Gamma)$, $\mathrm{Re}\langle F, F \rangle_D > 0$. -/
theorem peterssonInner_self_pos_of_ne_zero {Γ : Subgroup (GSp4Pos ℝ)}
    [Countable (projSubgroup Γ)] (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) {F : SiegelUpperHalf → SymPow2 (k₁ - k₂)}
    (hF : IsSiegelCuspForm Γ k₁ k₂ F) (hFne : F ≠ 0)
    {D : Set SiegelUpperHalf} (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume)
    (hDfin : siegelVolume D < ⊤) :
    0 < (peterssonInner k₁ k₂ D F F).re := by
  refine lt_of_le_of_ne (re_peterssonInner_self_nonneg k₁ k₂ D F) fun h0 ↦ ?_
  have h0' : ∫ Z in D, peterssonNormSq k₁ k₂ F Z ∂siegelVolume = 0 := by
    have hre := h0.symm
    rw [peterssonInner] at hre
    simp_rw [peterssonIntegrand_self_eq_ofReal, ← RCLike.ofReal_eq_complex_ofReal] at hre
    rwa [integral_ofReal, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at hre
  have hintC := integrableOn_peterssonIntegrand hF hF hDfin
  have hnorm_eq : peterssonNormSq k₁ k₂ F = fun Z ↦ (peterssonIntegrand k₁ k₂ F F Z).re :=
    funext fun Z ↦ by rw [peterssonIntegrand_self_eq_ofReal, Complex.ofReal_re]
  have hintR : IntegrableOn (peterssonNormSq k₁ k₂ F) D siegelVolume := by
    rw [hnorm_eq]; exact Complex.reCLM.integrable_comp hintC
  have haeD : peterssonNormSq k₁ k₂ F =ᵐ[siegelVolume.restrict D] 0 :=
    (integral_eq_zero_iff_of_nonneg (peterssonNormSq_nonneg k₁ k₂ F) hintR).mp h0'
  have hinv : ∀ (q : projSubgroup Γ) (Z : SiegelUpperHalf),
      peterssonNormSq k₁ k₂ F (q • Z) = peterssonNormSq k₁ k₂ F Z := fun q Z ↦ by
    have h := peterssonIntegrand_proj_smul_of_mem hΓ hk hF.2.1 hF.2.1 q Z
    rw [peterssonIntegrand_self_eq_ofReal, peterssonIntegrand_self_eq_ofReal] at h
    exact Complex.ofReal_injective h
  have hcontN : Continuous (peterssonNormSq k₁ k₂ F) := by
    rw [hnorm_eq]
    exact Complex.continuous_re.comp
      (continuous_peterssonIntegrand (continuous_of_isSiegelCuspForm hF)
        (continuous_of_isSiegelCuspForm hF))
  have haeUniv : peterssonNormSq k₁ k₂ F =ᵐ[siegelVolume] 0 := by
    have hcov : ∀ᵐ Z ∂siegelVolume, ∃ q : projSubgroup Γ, q • Z ∈ D := hD.ae_covers
    have hSmeas : MeasurableSet { Z : SiegelUpperHalf | peterssonNormSq k₁ k₂ F Z ≠ 0 } :=
      (isClosed_eq hcontN continuous_const).isOpen_compl.measurableSet
    have h1 : ∀ᵐ Z ∂siegelVolume, Z ∈ D → peterssonNormSq k₁ k₂ F Z = 0 := by
      rw [ae_iff]
      have hset : { Z : SiegelUpperHalf | ¬(Z ∈ D → peterssonNormSq k₁ k₂ F Z = 0) } =
          { Z : SiegelUpperHalf | peterssonNormSq k₁ k₂ F Z ≠ 0 } ∩ D := by
        ext Z; simp [and_comm]
      rw [hset, ← Measure.restrict_apply hSmeas]
      rw [Filter.EventuallyEq, ae_iff] at haeD
      exact haeD
    have hstep : ∀ q : projSubgroup Γ,
        ∀ᵐ Z ∂siegelVolume,
          q • Z ∈ D → peterssonNormSq k₁ k₂ F Z = 0 := fun q ↦ by
      have hpre : MeasurePreserving (q • ·) siegelVolume siegelVolume :=
        MeasureTheory.measurePreserving_smul q siegelVolume
      exact (hpre.quasiMeasurePreserving.ae h1).mono fun Z hZ hqZ ↦ by
        rw [← hinv q Z]; exact hZ hqZ
    exact (hcov.and (ae_all_iff.mpr hstep)).mono fun _ ⟨⟨q, hqZ⟩, hall⟩ ↦ hall q hqZ
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : SiegelUpperHalf, F Z₀ ≠ 0 := by
    by_contra h; push Not at h; exact hFne (funext h)
  have hposZ₀ : 0 < peterssonNormSq k₁ k₂ F Z₀ :=
    peterssonNormSq_pos_of_ne_zero k₁ k₂ F Z₀ hZ₀
  have hUopen : IsOpen { Z : SiegelUpperHalf | 0 < peterssonNormSq k₁ k₂ F Z } :=
    isOpen_lt continuous_const hcontN
  have hUpos : 0 < siegelVolume { Z : SiegelUpperHalf | 0 < peterssonNormSq k₁ k₂ F Z } :=
    siegelVolume_pos_of_isOpen hUopen ⟨Z₀, hposZ₀⟩
  have hUzero : siegelVolume { Z : SiegelUpperHalf | 0 < peterssonNormSq k₁ k₂ F Z } = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at haeUniv
    exact measure_mono_null (fun Z (hZ : 0 < peterssonNormSq k₁ k₂ F Z) ↦ hZ.ne') haeUniv
  exact hUpos.ne' hUzero

/-- Bundled `InnerProductSpace.Core ℂ` on `PetSiegelCuspSpace Γ k₁ k₂` induced by
`peterssonInner` over any finite-volume fundamental domain $D$ of $\mathrm{proj}(\Gamma)$. -/
@[expose, instance_reducible]
def siegelPeterssonCore {Γ : Subgroup (GSp4Pos ℝ)} [Countable (projSubgroup Γ)]
    (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (D : Set SiegelUpperHalf) (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume)
    (hDfin : siegelVolume D < ⊤) :
    InnerProductSpace.Core ℂ (PetSiegelCuspSpace Γ k₁ k₂) where
  inner F G := peterssonInner k₁ k₂ D F.1 G.1
  conj_inner_symm F G := peterssonInner_conj_symm k₁ k₂ D G.1 F.1
  re_inner_nonneg F := re_peterssonInner_self_nonneg k₁ k₂ D F.1
  definite F hF := by
    by_contra hne
    have hFne : F.1 ≠ 0 := fun h ↦ hne (Subtype.ext h)
    have hpos := peterssonInner_self_pos_of_ne_zero hΓ hk F.2 hFne hD hDfin
    rw [hF] at hpos
    exact lt_irrefl 0 hpos
  add_left F₁ F₂ G := peterssonInner_add_left F₁.2 F₂.2 G.2 hDfin
  smul_left F G c := peterssonInner_smul_left k₁ k₂ D c F.1 G.1

/-- `NormedAddCommGroup` structure on `PetSiegelCuspSpace Γ k₁ k₂` induced by
`siegelPeterssonCore`. -/
@[expose, instance_reducible]
def siegelPeterssonNormed {Γ : Subgroup (GSp4Pos ℝ)} [Countable (projSubgroup Γ)]
    (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (D : Set SiegelUpperHalf) (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume)
    (hDfin : siegelVolume D < ⊤) :
    NormedAddCommGroup (PetSiegelCuspSpace Γ k₁ k₂) :=
  @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _
    (siegelPeterssonCore hΓ k₁ k₂ hk D hD hDfin)

/-- Genuine `InnerProductSpace ℂ` structure on `PetSiegelCuspSpace Γ k₁ k₂` induced by the
Petersson inner product. -/
@[expose, instance_reducible]
def siegelPeterssonInnerProductSpace {Γ : Subgroup (GSp4Pos ℝ)} [Countable (projSubgroup Γ)]
    (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁)
    (D : Set SiegelUpperHalf) (hD : IsFundamentalDomain (projSubgroup Γ) D siegelVolume)
    (hDfin : siegelVolume D < ⊤) :
    @InnerProductSpace ℂ (PetSiegelCuspSpace Γ k₁ k₂) _
      (@NormedAddCommGroup.toSeminormedAddCommGroup _
        (siegelPeterssonNormed hΓ k₁ k₂ hk D hD hDfin)) :=
  InnerProductSpace.ofCore (siegelPeterssonCore hΓ k₁ k₂ hk D hD hDfin).toCore

end CuspFormPetersson

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
