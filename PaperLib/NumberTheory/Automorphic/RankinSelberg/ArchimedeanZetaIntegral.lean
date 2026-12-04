/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicVectorHaar
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.RankinSiegelReduction
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.UnramifiedShintani

/-!
# Shared Archimedean Rankin–Selberg Quotient Carriers and Zeta Integrals

Canonical archimedean carriers, determinant norms, bottom-row invariance, and local-at-infinity
equal-rank and strict-rank Rankin–Selberg zeta integrals on
$U_m(F_\infty) \backslash \mathrm{GL}_m(F_\infty)$ (`mixedSpace F` model), shared between finite
mirabolic/Shintani unfolding and archimedean Capelli–Bernstein meromorphic continuation.

## Main declarations

- `archMixedDetNorm`, `archMixedDetNorm_pos`, `archMixedDetNorm_one`, `archMixedDetNorm_mul`,
  `archMixedDetNorm_unipotent`, `finDetNorm`, `adelicDetNorm_eq_arch_mul_fin`.
- `ArchMixedUnipQuotient`, `archBottomRow`, `archBottomRow_apply`, `archBottomRow_unipotent_mul`,
  `archLeviBlock`.
- `equalRankArchIntegrand`, `equalRankArchIntegrand_apply`, `equalRankArchZeta`,
  `equalRankArchZeta_def`, `strictRankArchIntegrand`, `strictRankArchIntegrand_apply`,
  `strictRankArchZeta`, `strictRankArchZeta_def`.

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain Matrix NumberField Set TopologicalSpace
open MeasureTheory hiding RightCosetQuotient
open Topology
open scoped BigOperators ComplexConjugate ENNReal MatrixGroups NNReal NumberField

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

/-- Archimedean determinant modulus $|\det g_\infty|_\infty =
|\det(\iota_\infty(g_\infty))|_{\mathbb{A}_F} > 0$ for
$g_\infty \in \mathrm{GL}_n(F_\infty)$. -/
@[expose] def archMixedDetNorm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) : ℝ :=
  GodementJacquet.adelicDetNorm F (SiegelDecay.embedMixedGL F n g)

/-- Definitional formula for `archMixedDetNorm`. -/
theorem archMixedDetNorm_def (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) :
    archMixedDetNorm F n g =
      GodementJacquet.adelicDetNorm F (SiegelDecay.embedMixedGL F n g) := rfl

/-- Finite-adelic determinant modulus $|\det g_{\mathrm{fin}}|_{\mathrm{fin}} =
|\det(\iota_{\mathrm{fin}}(g_{\mathrm{fin}}))|_{\mathbb{A}_F} > 0$. -/
@[expose] def finDetNorm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) : ℝ :=
  GodementJacquet.adelicDetNorm F (SiegelDecay.embedFinGL F n g)

/-- Positivity of `archMixedDetNorm F n g`. -/
theorem archMixedDetNorm_pos (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) :
    0 < archMixedDetNorm F n g :=
  GodementJacquet.adelicDetNorm_pos (SiegelDecay.embedMixedGL F n g)

/-- `archMixedDetNorm F n 1 = 1`. -/
@[simp, grind =]
theorem archMixedDetNorm_one (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    archMixedDetNorm F n 1 = 1 := by
  rw [archMixedDetNorm, map_one, GodementJacquet.adelicDetNorm_one]

/-- Multiplicativity of `archMixedDetNorm F n`. -/
theorem archMixedDetNorm_mul (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g₁ g₂ : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) :
    archMixedDetNorm F n (g₁ * g₂) =
      archMixedDetNorm F n g₁ * archMixedDetNorm F n g₂ := by
  rw [archMixedDetNorm, map_mul, GodementJacquet.adelicDetNorm_mul]
  rfl

/-- Upper unitriangular matrices in $\mathrm{GL}_n(F_\infty)$ have `archMixedDetNorm = 1`. -/
theorem archMixedDetNorm_unipotent {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {u : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup
      (NumberField.mixedEmbedding.mixedSpace F) n) :
    archMixedDetNorm F n u = 1 := by
  have hu_tri : u.val.IsUpperTriangular := fun i j hij ↦ hu.2.1 i j hij
  have hdet_u : u.val.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu_tri]
    exact Finset.prod_eq_one fun i _ ↦ (hu.1 i i rfl).trans (Matrix.one_apply_eq i)
  have hemb_det : Matrix.GeneralLinearGroup.det (SiegelDecay.embedMixedGL F n u) = 1 := by
    apply Units.ext
    change ((SiegelDecay.embedMixedGL F n u).val).det = 1
    have h1 : (SiegelDecay.adelicGLProdEquiv F n (SiegelDecay.embedMixedGL F n u)).1 = u := by
      simp
    have h2 : (SiegelDecay.adelicGLProdEquiv F n (SiegelDecay.embedMixedGL F n u)).2 = 1 := by
      simp
    refine Prod.ext ?_ ?_
    · apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
      have hm : InfiniteAdeleRing.ringEquiv_mixedSpace F
          (((SiegelDecay.embedMixedGL F n u).val).det.1) =
          ((SiegelDecay.adelicGLProdEquiv F n (SiegelDecay.embedMixedGL F n u)).1).val.det :=
        RingHom.map_det ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
          (RingHom.fst _ _)) (SiegelDecay.embedMixedGL F n u).val
      rw [hm, h1, hdet_u, Prod.fst_one, map_one]
    · have hf : ((SiegelDecay.embedMixedGL F n u).val).det.2 =
          ((SiegelDecay.adelicGLProdEquiv F n (SiegelDecay.embedMixedGL F n u)).2).val.det :=
        RingHom.map_det (RingHom.snd _ _) (SiegelDecay.embedMixedGL F n u).val
      rw [hf, h2, Units.val_one, Matrix.det_one, Prod.snd_one]
  rw [archMixedDetNorm, GodementJacquet.adelicDetNorm_def, hemb_det, map_one]
  rfl

/-- Factorization $|\det g|_{\mathbb{A}_F} = |\det g_\infty|_\infty \cdot
|\det g_{\mathrm{fin}}|_{\mathrm{fin}}$. -/
theorem adelicDetNorm_eq_arch_mul_fin (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    GodementJacquet.adelicDetNorm F g =
      archMixedDetNorm F n (SiegelDecay.adelicGLProdEquiv F n g).1 *
        finDetNorm F n (SiegelDecay.adelicGLProdEquiv F n g).2 := by
  conv_lhs => rw [SiegelDecay.eq_embedMixedGL_mul_embedFinGL g]
  exact GodementJacquet.adelicDetNorm_mul _ _

/-- Right-coset quotient $U_n(F_\infty) \backslash \mathrm{GL}_n(F_\infty)$ in the `mixedSpace F`
model. -/
abbrev ArchMixedUnipQuotient (F : Type*) [Field F] (n : ℕ) : Type _ :=
  RightCosetQuotient
    (AutomorphicForm.maxUnipotentSubgroup (NumberField.mixedEmbedding.mixedSpace F) n)

/-- Bottom row $e_n \, g_\infty \in F_\infty^n$ of $g_\infty \in \mathrm{GL}_n(F_\infty)$
($1 \le n$). -/
@[expose] def archBottomRow {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (g : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) :
    Fin n → NumberField.mixedEmbedding.mixedSpace F :=
  fun j ↦ g.val ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ j

/-- Entrywise evaluation of `archBottomRow`. -/
@[simp, grind =]
theorem archBottomRow_apply {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (g : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) (j : Fin n) :
    archBottomRow hn g j = g.val ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ j := rfl

/-- Left multiplication by $u \in U_n(F_\infty)$ fixes `archBottomRow hn g`. -/
theorem archBottomRow_unipotent_mul {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {u : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup
      (NumberField.mixedEmbedding.mixedSpace F) n)
    (g : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) :
    archBottomRow hn (u * g) = archBottomRow hn g :=
  funext fun j ↦ by
    let idx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    change (u.val * g.val) idx j = g.val idx j
    rw [Matrix.mul_apply, Finset.sum_eq_single idx]
    · rw [hu.1 idx idx rfl, Matrix.one_apply_eq, one_mul]
    · intro k _ hk
      have hlt : k < idx := lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) hk
      rw [hu.2.1 idx k hlt, zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ idx))

/-- Upper-left block embedding $\mathrm{GL}_m(F_\infty) \to^\ast \mathrm{GL}_n(F_\infty)$
($m \le n$). -/
abbrev archLeviBlock {F : Type*} [Field F] {m n : ℕ} (hm : m ≤ n) :
    GL (Fin m) (NumberField.mixedEmbedding.mixedSpace F) →*
      GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) :=
  SphericalShintani.leviBlockGL hm

/-- Definitional formula for `archLeviBlock`. -/
theorem archLeviBlock_def {F : Type*} [Field F] {m n : ℕ} (hm : m ≤ n) :
    archLeviBlock (F := F) hm = SphericalShintani.leviBlockGL hm := rfl

/-- Equal-rank ($m = n \ge 1$) archimedean Rankin–Selberg integrand on $\mathrm{GL}_n(F_\infty)$. -/
@[expose] def equalRankArchIntegrand {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    (W₁ W₂ : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) → ℂ)
    (Φ_arch : (Fin n → NumberField.mixedEmbedding.mixedSpace F) → ℂ) (s : ℂ)
    (g : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) : ℂ :=
  W₁ g * star (W₂ g) * Φ_arch (archBottomRow hn g) * ((archMixedDetNorm F n g : ℂ) ^ s)

/-- Pointwise evaluation of `equalRankArchIntegrand`. -/
@[simp, grind =]
theorem equalRankArchIntegrand_apply {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    (W₁ W₂ : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) → ℂ)
    (Φ_arch : (Fin n → NumberField.mixedEmbedding.mixedSpace F) → ℂ) (s : ℂ)
    (g : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F)) :
    equalRankArchIntegrand hn W₁ W₂ Φ_arch s g =
      W₁ g * star (W₂ g) * Φ_arch (archBottomRow hn g) * ((archMixedDetNorm F n g : ℂ) ^ s) := rfl

/-- Equal-rank ($m = n \ge 1$) archimedean Rankin–Selberg zeta integral on
$U_n(F_\infty) \backslash \mathrm{GL}_n(F_\infty)$. -/
@[expose] def equalRankArchZeta {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (ArchMixedUnipQuotient F n)]
    (μ_arch : Measure (ArchMixedUnipQuotient F n))
    (W₁ W₂ : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) → ℂ)
    (Φ_arch : (Fin n → NumberField.mixedEmbedding.mixedSpace F) → ℂ) (s : ℂ) : ℂ :=
  ∫ z, leftCosetEval
    (AutomorphicForm.maxUnipotentSubgroup (NumberField.mixedEmbedding.mixedSpace F) n)
    (equalRankArchIntegrand hn W₁ W₂ Φ_arch s) z ∂μ_arch

/-- Definitional formula for `equalRankArchZeta`. -/
theorem equalRankArchZeta_def {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (ArchMixedUnipQuotient F n)]
    (μ_arch : Measure (ArchMixedUnipQuotient F n))
    (W₁ W₂ : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) → ℂ)
    (Φ_arch : (Fin n → NumberField.mixedEmbedding.mixedSpace F) → ℂ) (s : ℂ) :
    equalRankArchZeta hn μ_arch W₁ W₂ Φ_arch s =
      ∫ z, leftCosetEval
        (AutomorphicForm.maxUnipotentSubgroup (NumberField.mixedEmbedding.mixedSpace F) n)
        (equalRankArchIntegrand hn W₁ W₂ Φ_arch s) z ∂μ_arch := rfl

/-- Strict-rank ($m < n$) archimedean Rankin–Selberg integrand on $\mathrm{GL}_m(F_\infty)$. -/
@[expose] def strictRankArchIntegrand {F : Type*} [Field F] [NumberField F] {m n : ℕ} (hm : m < n)
    (W₁ : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) → ℂ)
    (W₂ : GL (Fin m) (NumberField.mixedEmbedding.mixedSpace F) → ℂ) (s : ℂ)
    (h : GL (Fin m) (NumberField.mixedEmbedding.mixedSpace F)) : ℂ :=
  W₁ (archLeviBlock hm.le h) * star (W₂ h) *
    ((archMixedDetNorm F m h : ℂ) ^ (s - ((n - m : ℕ) : ℂ) / 2))

/-- Pointwise evaluation of `strictRankArchIntegrand`. -/
@[simp, grind =]
theorem strictRankArchIntegrand_apply {F : Type*} [Field F] [NumberField F] {m n : ℕ} (hm : m < n)
    (W₁ : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) → ℂ)
    (W₂ : GL (Fin m) (NumberField.mixedEmbedding.mixedSpace F) → ℂ) (s : ℂ)
    (h : GL (Fin m) (NumberField.mixedEmbedding.mixedSpace F)) :
    strictRankArchIntegrand hm W₁ W₂ s h =
      W₁ (archLeviBlock hm.le h) * star (W₂ h) *
        ((archMixedDetNorm F m h : ℂ) ^ (s - ((n - m : ℕ) : ℂ) / 2)) := rfl

/-- Strict-rank ($m < n$) archimedean Rankin–Selberg zeta integral on
$U_m(F_\infty) \backslash \mathrm{GL}_m(F_\infty)$. -/
@[expose] def strictRankArchZeta {F : Type*} [Field F] [NumberField F] {m n : ℕ} (hm : m < n)
    [MeasurableSpace (ArchMixedUnipQuotient F m)]
    (μ_arch : Measure (ArchMixedUnipQuotient F m))
    (W₁ : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) → ℂ)
    (W₂ : GL (Fin m) (NumberField.mixedEmbedding.mixedSpace F) → ℂ) (s : ℂ) : ℂ :=
  ∫ z, leftCosetEval
    (AutomorphicForm.maxUnipotentSubgroup (NumberField.mixedEmbedding.mixedSpace F) m)
    (strictRankArchIntegrand hm W₁ W₂ s) z ∂μ_arch

/-- Definitional formula for `strictRankArchZeta`. -/
theorem strictRankArchZeta_def {F : Type*} [Field F] [NumberField F] {m n : ℕ} (hm : m < n)
    [MeasurableSpace (ArchMixedUnipQuotient F m)]
    (μ_arch : Measure (ArchMixedUnipQuotient F m))
    (W₁ : GL (Fin n) (NumberField.mixedEmbedding.mixedSpace F) → ℂ)
    (W₂ : GL (Fin m) (NumberField.mixedEmbedding.mixedSpace F) → ℂ) (s : ℂ) :
    strictRankArchZeta hm μ_arch W₁ W₂ s =
      ∫ z, leftCosetEval
        (AutomorphicForm.maxUnipotentSubgroup (NumberField.mixedEmbedding.mixedSpace F) m)
        (strictRankArchIntegrand hm W₁ W₂ s) z ∂μ_arch := rfl

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg
end PaperLib
