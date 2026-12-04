module

public import PaperLib.NumberTheory.HermitianLattices.HyperbolicPlanes
public import PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
public import PaperLib.NumberTheory.HermitianLattices.LocalBlockExtraction
public import PaperLib.NumberTheory.HermitianLattices.LocalNormClasses
public import PaperLib.NumberTheory.HermitianLattices.ScaleNormIdeals
public import PaperLib.NumberTheory.HermitianLattices.UnimodularGram

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Jordan Component Invariants and Unramified Local Hermitian Classification

This module establishes the existence and invariant uniqueness of Jordan modular block
decompositions over involutive discrete valuation rings, together with the complete local
diagonalization and unimodular determinant-coset classification over unramified local star
extensions, following R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441--465, §§4--7) and
G. Shimura (*Arithmetic of Quadratic Forms*, Springer, 2010, §14).

## Main declarations

* `HermitianLattices.JordanComponentInvariants.ModularBlockDecomposition`,
  `HermitianLattices.JordanComponentInvariants.dualFiltration`,
  `HermitianLattices.JordanComponentInvariants.dualFiltrationDual`,
  `HermitianLattices.JordanComponentInvariants.exists_modularBlockDecomposition`,
  `HermitianLattices.JordanComponentInvariants.ModularBlockDecomposition.unique_invariants`.
* `HermitianLattices.JordanComponentInvariants.scaledDiagHermitian`,
  `HermitianLattices.JordanComponentInvariants.isModularBasis_scaledDiagHermitian`,
  `HermitianLattices.JordanComponentInvariants.exists_unramified_unimodular_diagonalization`,
  `HermitianLattices.JordanComponentInvariants.exists_unramified_dvr_diagonalization`.
* `HermitianLattices.JordanComponentInvariants.hermitianIsometric_diagHermitian_iff_congruent`,
  `JordanComponentInvariants.hermitianIsometric_unimodular_iff_sameDetModStarNorm`,
  `HermitianLattices.JordanComponentInvariants.exists_unramified_unimodular_isometric_ones`,
  `HermitianLattices.JordanComponentInvariants.exists_henselian_quadraticAlgebra_unimodular_ones`.
-/

@[expose] public section

open scoped Matrix Pointwise HermitianLattices.HyperbolicPlanes

namespace HermitianLattices.JordanComponentInvariants

open scoped PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
open PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
open UnimodularGram ScaleNormIdeals LocalNormClasses LocalBlockExtraction

/-! ### 1. General Jordan Modular Splitting and Invariant Uniqueness over Involutive DVRs -/

section JordanExistenceAndUniqueness

variable {R M M₁ M₂ ι ι₁ ι₂ : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

private lemma hermitianIsometric_of_subsingleton {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Subsingleton A] [Subsingleton B]
    (FA : A →ₗ⋆[R] A →ₗ[R] R) (FB : B →ₗ⋆[R] B →ₗ[R] R) : HermitianIsometric FA FB :=
  ⟨{ toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
     left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _
     map_add' := fun _ _ ↦ Subsingleton.elim _ _, map_smul' := fun _ _ ↦ Subsingleton.elim _ _ },
   fun x _ ↦ by
     rw [Subsingleton.elim x 0]
     simp⟩

private lemma orthSumSesq_subsingleton_right {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Subsingleton B]
    (FA : A →ₗ⋆[R] A →ₗ[R] R) (FB : B →ₗ⋆[R] B →ₗ[R] R) :
    HermitianIsometric (LinearMap.orthSumSesq FA FB) FA :=
  ⟨{ toFun := fun p ↦ p.1, invFun := fun a ↦ (a, 0)
     left_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
   fun p q ↦ by
     change FA p.1 q.1 = FA p.1 q.1 + FB p.2 q.2
     rw [Subsingleton.elim p.2 0, map_zero, LinearMap.zero_apply, add_zero]⟩

private lemma scaleIdeal_top_of_fin_pos {r : ℕ} (hr : 0 < r) {c : R}
    {B : (Fin r → R) →ₗ⋆[R] (Fin r → R) →ₗ[R] R}
    (h : IsModularBasis (Pi.basisFun R (Fin r)) c B) :
    scaleIdeal B ⊤ = Ideal.span {c} := by
  rcases r with _ | r'
  · omega
  · exact h.scaleIdeal_top

/-- A *Jordan modular block decomposition* of `(M, b, B)` with respect to `ϖ : R` decomposes `B`
into `numBlocks` summands of positive ranks `blockRank j > 0` and strictly increasing scale
exponents `scaleExp`, each `ϖ ^ (scaleExp j)`-modular
(`\label{def:jci-jordan-decomposition-filtration}`). -/
structure ModularBlockDecomposition [Fintype ι] [DecidableEq ι]
    (ϖ : R) (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) where
  /-- Number of distinct modular Jordan components. -/
  numBlocks : ℕ
  /-- Positive rank of the `j`-th modular Jordan component. -/
  blockRank : Fin numBlocks → ℕ
  /-- Uniformizer scale exponent `e_j` of the `j`-th modular Jordan component. -/
  scaleExp : Fin numBlocks → ℕ
  /-- Sesquilinear form on the `j`-th component model `Fin (blockRank j) → R`. -/
  blockForm : ∀ j : Fin numBlocks, (Fin (blockRank j) → R) →ₗ⋆[R] (Fin (blockRank j) → R) →ₗ[R] R
  /-- Every Jordan block has strictly positive rank. -/
  blockRank_pos : ∀ j : Fin numBlocks, 0 < blockRank j
  /-- Scale exponents strictly increase with the block index. -/
  strictMono_scaleExp : StrictMono scaleExp
  /-- The `j`-th block form is `ϖ ^ scaleExp j`-modular on the standard basis. -/
  isModular_blockForm : ∀ j : Fin numBlocks,
    IsModularBasis (Pi.basisFun R (Fin (blockRank j))) (ϖ ^ scaleExp j) (blockForm j)
  /-- Global Hermitian isometry between `B` and the orthogonal sum of `blockForm`. -/
  isometric_piOrthSum : HermitianIsometric B (piOrthSumSesq blockForm)

/-- Empty-rank modules admit the `0`-block `ModularBlockDecomposition`
(`\label{thm:jci-jordan-existence}`). -/
theorem nonempty_modularBlockDecomposition_of_isEmpty [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (ϖ : R) (b : Module.Basis ι R M) (B : M →ₗ⋆[R] M →ₗ[R] R) :
    Nonempty (ModularBlockDecomposition ϖ b B) := by
  let _ : Subsingleton M := b.equivFun.toEquiv.subsingleton
  exact ⟨⟨0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
    Subsingleton.strictMono _, fun j ↦ Fin.elim0 j, hermitianIsometric_of_subsingleton _ _⟩⟩

/-- Positive-rank `ϖ ^ e`-modular forms admit a `1`-block `ModularBlockDecomposition`
(`\label{thm:jci-jordan-existence}`). -/
theorem nonempty_modularBlockDecomposition_of_isModularBasis [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ϖ : R} {b : Module.Basis ι R M} {e : ℕ} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b (ϖ ^ e) B) :
    Nonempty (ModularBlockDecomposition ϖ b B) := by
  obtain ⟨B₀, hMod₀, hIso₀⟩ := exists_fin_card_isModularBasis hmod
  have hIso₁ : HermitianIsometric B₀ (piOrthSumSesq fun _ : Fin 1 ↦ B₀) :=
    ⟨{ toFun := fun v _ ↦ v, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl
       right_inv := fun f ↦ funext fun j ↦ Subsingleton.elim j 0 ▸ rfl
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }, fun _ _ ↦ by simp⟩
  exact ⟨⟨1, fun _ ↦ Fintype.card ι, fun _ ↦ e, fun _ ↦ B₀, fun _ ↦ Fintype.card_pos,
    Subsingleton.strictMono _, fun _ ↦ hMod₀, hIso₀.trans hIso₁⟩⟩

private lemma prependModularBlock [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) {n d m e₀ : ℕ} (hd : 0 < d)
    {B : (Fin n → R) →ₗ⋆[R] (Fin n → R) →ₗ[R] R}
    {B₁ : (Fin d → R) →ₗ⋆[R] (Fin d → R) →ₗ[R] R}
    {B₂ : (Fin m → R) →ₗ⋆[R] (Fin m → R) →ₗ[R] R}
    (hB₁ : IsModularBasis (Pi.basisFun R (Fin d)) (ϖ ^ e₀) B₁)
    (hs₂ : scaleIdeal B₂ ⊤ ≤ Ideal.span {ϖ ^ e₀})
    (J₂ : ModularBlockDecomposition ϖ (Pi.basisFun R (Fin m)) B₂)
    (hiso : HermitianIsometric B (LinearMap.orthSumSesq B₁ B₂)) :
    Nonempty (ModularBlockDecomposition ϖ (Pi.basisFun R (Fin n)) B) := by
  rcases J₂ with ⟨k, r₂, e₂, F₂, hr₂, hmono₂, hmod₂, hiso₂⟩
  rcases k with _ | k'
  · have hIsoB := (hiso.trans ((HermitianIsometric.refl B₁).orthSumSesq hiso₂)).trans
      (orthSumSesq_subsingleton_right B₁ _)
    have hc := @card_eq_of_linearEquiv R _ inferInstance (Fin n) (Fin d) _ _ hIsoB.choose
    simp only [Fintype.card_fin] at hc
    rcases n with _ | n'
    · omega
    · exact nonempty_modularBlockDecomposition_of_isModularBasis
        (hB₁.of_hermitianIsometric _ hIsoB.symm)
  · have hsc0 : Ideal.span {ϖ ^ e₂ 0} ≤ Ideal.span {ϖ ^ e₀} := by
      have h1 := scaleIdeal_top_of_fin_pos (hr₂ 0) (hmod₂ 0)
      have h2 : scaleIdeal (F₂ 0) ⊤ ≤ scaleIdeal (piOrthSumSesq F₂) ⊤ := by
        rw [scaleIdeal_piOrthSumSesq]
        exact le_iSup (fun j ↦ scaleIdeal (F₂ j) ⊤) 0
      obtain ⟨eqv, heqv⟩ := hiso₂
      have h3 := scaleIdeal_map_linearEquiv eqv heqv ⊤
      rw [Submodule.map_top, LinearEquiv.range] at h3
      exact h1 ▸ (h2.trans (h3.le.trans hs₂))
    have he₀ : e₀ ≤ e₂ 0 := by
      rw [Ideal.span_singleton_le_iff_mem] at hsc0
      have hmem : ϖ ^ e₂ 0 ∈ IsLocalRing.maximalIdeal R ^ e₀ := by
        rwa [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      have hv := TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp hmem
      rw [hϖ.addVal_pow] at hv
      exact Nat.cast_le.mp hv
    rcases lt_or_eq_of_le he₀ with hlt | heq
    · let rNew : Fin (k' + 2) → ℕ := Fin.cons d r₂
      let eNew : Fin (k' + 2) → ℕ := Fin.cons e₀ e₂
      let FNew : ∀ j : Fin (k' + 2), (Fin (rNew j) → R) →ₗ⋆[R] (Fin (rNew j) → R) →ₗ[R] R :=
        @Fin.cons (k' + 1) (fun j ↦ (Fin (rNew j) → R) →ₗ⋆[R] (Fin (rNew j) → R) →ₗ[R] R) B₁ F₂
      refine ⟨⟨k' + 2, rNew, eNew, FNew, fun j ↦ Fin.cases hd hr₂ j, fun i j hij ↦ ?_,
        fun j ↦ Fin.cases hB₁ hmod₂ j,
        (hiso.trans ((HermitianIsometric.refl B₁).orthSumSesq hiso₂)).trans
          (piOrthSumSesq_cons_isometric FNew)⟩⟩
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl 0 hij).elim
        | succ _ => exact lt_of_lt_of_le hlt (hmono₂.monotone (Nat.zero_le _))
      | succ _ =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hij).elim
        | succ _ => exact hmono₂ (Fin.succ_lt_succ_iff.mp hij)
    · obtain ⟨BMerge, hModM, hIsoM⟩ :=
        exists_fin_add_isModularBasis_orthSumSesq (heq ▸ hB₁) (hmod₂ 0)
      let rNew : Fin (k' + 1) → ℕ := Fin.cons (d + r₂ 0) (Fin.tail r₂)
      let FNew : ∀ j : Fin (k' + 1), (Fin (rNew j) → R) →ₗ⋆[R] (Fin (rNew j) → R) →ₗ[R] R :=
        @Fin.cons k' (fun j ↦ (Fin (rNew j) → R) →ₗ⋆[R] (Fin (rNew j) → R) →ₗ[R] R)
          BMerge (fun j ↦ F₂ j.succ)
      have hassoc : HermitianIsometric
          (LinearMap.orthSumSesq B₁ (LinearMap.orthSumSesq (F₂ 0)
            (piOrthSumSesq fun j : Fin k' ↦ F₂ j.succ)))
          (LinearMap.orthSumSesq (LinearMap.orthSumSesq B₁ (F₂ 0))
            (piOrthSumSesq fun j : Fin k' ↦ F₂ j.succ)) :=
        ⟨(LinearEquiv.prodAssoc R _ _ _).symm, fun _ _ ↦ add_assoc _ _ _⟩
      refine ⟨⟨k' + 1, rNew, e₂, FNew,
        fun j ↦ Fin.cases (Nat.add_pos_left hd _) (fun i ↦ hr₂ i.succ) j, hmono₂,
        fun j ↦ Fin.cases hModM (fun i ↦ hmod₂ i.succ) j, ?_⟩⟩
      exact (hiso.trans ((HermitianIsometric.refl B₁).orthSumSesq
        (hiso₂.trans (piOrthSumSesq_cons_isometric F₂).symm))).trans
        ((hassoc.trans (hIsoM.orthSumSesq (HermitianIsometric.refl _))).trans
          (piOrthSumSesq_cons_isometric FNew))

private lemma exists_modularBlockDecomposition_fin [IsDomain R] [IsDiscreteValuationRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) :
    ∀ (n : ℕ) (B : (Fin n → R) →ₗ⋆[R] (Fin n → R) →ₗ[R] R),
      B.IsSymm → (⊤ : Submodule R (Fin n → R)).IsNondegenerate B →
      Nonempty (ModularBlockDecomposition ϖ (Pi.basisFun R (Fin n)) B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hB hnd
    rcases n with _ | m
    · exact nonempty_modularBlockDecomposition_of_isEmpty ϖ _ _
    · obtain ⟨d, m', e₀, B₁, B₂, hd12, _, hMod₁, hSymm₂, hNd₂, hsc₂, hIso⟩ :=
        exists_dvr_minScale_orthSplit hϖ (Pi.basisFun R (Fin (m + 1))) hB hnd
      obtain ⟨J₂⟩ := ih m' (by omega) B₂ hSymm₂ hNd₂
      exact prependModularBlock hϖ (by omega) hMod₁ hsc₂ J₂ hIso

/-- **Existence of Jordan modular decompositions over involutive DVRs** (Jacobowitz 1962, §4):
every nondegenerate finite-rank Hermitian lattice `(M, b, B)` over `(R, ϖ)` admits a
`ModularBlockDecomposition` (`\label{thm:jci-jordan-existence}`). -/
theorem exists_modularBlockDecomposition [IsDomain R] [IsDiscreteValuationRing R]
    [Fintype ι] [DecidableEq ι] {ϖ : R} (hϖ : Irreducible ϖ)
    (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hB : B.IsSymm) (hnd : (⊤ : Submodule R M).IsNondegenerate B) :
    Nonempty (ModularBlockDecomposition ϖ b B) := by
  let bFin := b.reindex (Fintype.equivFin ι)
  let eqv := bFin.equivFun
  let B₀ : (Fin (Fintype.card ι) → R) →ₗ⋆[R] (Fin (Fintype.card ι) → R) →ₗ[R] R :=
    (B.comp eqv.symm.toLinearMap).compl₂ eqv.symm.toLinearMap
  have hIso : HermitianIsometric B B₀ := ⟨eqv, fun _ _ ↦ by simp [B₀, eqv]⟩
  have hB₀ : B₀.IsSymm := (HermitianIsometric.isSymm_iff hIso).mp hB
  have hG₀ : gramMatrix (Pi.basisFun R (Fin (Fintype.card ι))) B₀ = gramMatrix bFin B := by
    refine Matrix.ext fun i j ↦ ?_
    simp [gramMatrix_apply, B₀, eqv]
  have hnd₀ : (⊤ : Submodule R (Fin (Fintype.card ι) → R)).IsNondegenerate B₀ := by
    rw [isNondegenerate_top_iff_det_gramMatrix_ne_zero (Pi.basisFun R _), hG₀]
    exact (isNondegenerate_top_iff_det_gramMatrix_ne_zero bFin B).mp hnd
  obtain ⟨⟨k, r, e, F, hr, hmono, hmod, hiso⟩⟩ :=
    exists_modularBlockDecomposition_fin hϖ (Fintype.card ι) B₀ hB₀ hnd₀
  exact ⟨⟨k, r, e, F, hr, hmono, hmod, hIso.trans hiso⟩⟩

/-- The `m`-th modular dual filtration `{y : M | ∀ x : M, B x y ∈ maximalIdeal R ^ m}`
(`\label{def:jci-jordan-decomposition-filtration}`). -/
def dualFiltration [IsLocalRing R] (B : M →ₗ⋆[R] M →ₗ[R] R) (m : ℕ) : Submodule R M where
  carrier := {y : M | ∀ x : M, B x y ∈ IsLocalRing.maximalIdeal R ^ m}
  add_mem' ha hb x := map_add (B x) _ _ ▸ (IsLocalRing.maximalIdeal R ^ m).add_mem (ha x) (hb x)
  zero_mem' x := map_zero (B x) ▸ (IsLocalRing.maximalIdeal R ^ m).zero_mem
  smul_mem' r y hy x := by
    rw [map_smul, smul_eq_mul]
    exact (IsLocalRing.maximalIdeal R ^ m).mul_mem_left r (hy x)

/-- Membership in `dualFiltration B m` (`\label{def:jci-jordan-decomposition-filtration}`). -/
theorem mem_dualFiltration_iff [IsLocalRing R] {B : M →ₗ⋆[R] M →ₗ[R] R} {m : ℕ} {y : M} :
    y ∈ dualFiltration B m ↔ ∀ x : M, B x y ∈ IsLocalRing.maximalIdeal R ^ m := Iff.rfl

/-- `dualFiltration B 0 = ⊤` (`\label{def:jci-jordan-decomposition-filtration}`). -/
@[simp]
theorem dualFiltration_zero [IsLocalRing R] (B : M →ₗ⋆[R] M →ₗ[R] R) :
    dualFiltration B 0 = ⊤ := top_unique fun _ _ _ ↦ by simp

/-- The residue-field linear annihilator `{f : M →ₗ[R] ResidueField R | ∀ y ∈ dualFiltration B m,
f y = 0}`, whose dimension jumps recover the Jordan block ranks
(`\label{def:jci-jordan-decomposition-filtration}`). -/
def dualFiltrationDual [IsLocalRing R] (B : M →ₗ⋆[R] M →ₗ[R] R) (m : ℕ) :
    Submodule (IsLocalRing.ResidueField R) (M →ₗ[R] IsLocalRing.ResidueField R) where
  carrier := {f | ∀ y ∈ dualFiltration B m, f y = 0}
  add_mem' hf hg y hy := by simp [hf y hy, hg y hy]
  zero_mem' _ _ := rfl
  smul_mem' c _ hf y hy := by simp [hf y hy]

/-- Membership in `dualFiltrationDual B m` (`\label{def:jci-jordan-decomposition-filtration}`). -/
theorem mem_dualFiltrationDual_iff [IsLocalRing R] {B : M →ₗ⋆[R] M →ₗ[R] R} {m : ℕ}
    {f : M →ₗ[R] IsLocalRing.ResidueField R} :
    f ∈ dualFiltrationDual B m ↔ ∀ y ∈ dualFiltration B m, f y = 0 := Iff.rfl

/-- At `m = 0`, `dualFiltrationDual B 0 = ⊥` (`\label{def:jci-jordan-decomposition-filtration}`). -/
@[simp]
theorem dualFiltrationDual_zero [IsLocalRing R] (B : M →ₗ⋆[R] M →ₗ[R] R) :
    dualFiltrationDual B 0 = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun f hf ↦ LinearMap.ext fun y ↦ hf y (by simp)

/-- Whenever `scaleIdeal B ⊤ ≤ maximalIdeal R ^ m`, `dualFiltration B m = ⊤`
(`\label{thm:jci-jordan-uniqueness}`). -/
theorem dualFiltration_eq_top_of_scaleIdeal_le [IsLocalRing R] {B : M →ₗ⋆[R] M →ₗ[R] R} {m : ℕ}
    (hs : scaleIdeal B ⊤ ≤ IsLocalRing.maximalIdeal R ^ m) : dualFiltration B m = ⊤ :=
  top_unique fun _ _ _ ↦ hs (apply_mem_scaleIdeal B trivial trivial)

/-- Whenever `scaleIdeal B ⊤ ≤ maximalIdeal R ^ m`, `dualFiltrationDual B m = ⊥`
(`\label{thm:jci-jordan-uniqueness}`). -/
theorem dualFiltrationDual_eq_bot_of_scaleIdeal_le [IsLocalRing R] {B : M →ₗ⋆[R] M →ₗ[R] R}
    {m : ℕ} (hs : scaleIdeal B ⊤ ≤ IsLocalRing.maximalIdeal R ^ m) :
    dualFiltrationDual B m = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hf ↦ LinearMap.ext fun y ↦
    hf y (dualFiltration_eq_top_of_scaleIdeal_le hs ▸ Submodule.mem_top)

/-- For a `ϖ ^ e`-modular form `B` over `(R, ϖ)` and `m > e`,
`dualFiltration B m ≤ (maximalIdeal R) • ⊤` (`\label{thm:jci-jordan-uniqueness}`). -/
theorem dualFiltration_le_maximalIdeal_smul_of_isModularBasis [IsDomain R]
    [IsDiscreteValuationRing R] [Fintype ι] [DecidableEq ι] {ϖ : R} (hϖ : Irreducible ϖ)
    {b : Module.Basis ι R M} {e m : ℕ} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b (ϖ ^ e) B) (hem : e < m) :
    dualFiltration B m ≤ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M) := by
  rw [isModularBasis_def] at hmod
  rcases hmod with ⟨_, hc0, U, hU, hu⟩
  intro y hy
  have hmul (i : ι) : ϖ ^ e * (U *ᵥ b.equivFun y) i = B (b i) y := by
    conv_rhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Matrix.mulVec, dotProduct,
      Module.Basis.equivFun_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : B (b i) (b j) = ϖ ^ e * U i j := by
      simpa [gramMatrix_apply] using congrFun (congrFun hU i) j
    rw [hij]
    ring
  have hUy_mem (i : ι) : (U *ᵥ b.equivFun y) i ∈ IsLocalRing.maximalIdeal R := by
    have hmem : ϖ ^ e * (U *ᵥ b.equivFun y) i ∈ IsLocalRing.maximalIdeal R ^ m :=
      (hmul i).symm ▸ mem_dualFiltration_iff.mp hy (b i)
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hpow : ϖ ^ m = ϖ ^ e * (ϖ * ϖ ^ (m - e - 1)) := by
      rw [← pow_succ', ← pow_add, show e + (m - e - 1 + 1) = m by omega]
    rw [hpow, mul_assoc] at hq
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact ⟨ϖ ^ (m - e - 1) * q, by linear_combination mul_left_cancel₀ hc0 hq⟩
  have hy_coord (j : ι) : b.repr y j ∈ IsLocalRing.maximalIdeal R := by
    have hj := congrFun (by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hu,
      Matrix.one_mulVec] : b.equivFun y = U⁻¹ *ᵥ (U *ᵥ b.equivFun y)) j
    simp only [Module.Basis.equivFun_apply, Matrix.mulVec, dotProduct] at hj
    rw [hj]
    exact Submodule.sum_mem _ fun i _ ↦ (IsLocalRing.maximalIdeal R).mul_mem_left _ (hUy_mem i)
  rw [← b.sum_repr y]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul (hy_coord j) trivial

/-- Hermitian isometries preserve the residue-field dimension of `dualFiltrationDual`
(`\label{thm:jci-jordan-uniqueness}`). -/
theorem finrank_dualFiltrationDual_of_isometric [IsLocalRing R]
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (hiso : HermitianIsometric B₁ B₂) (m : ℕ) :
    Module.finrank (IsLocalRing.ResidueField R) (dualFiltrationDual B₁ m) =
      Module.finrank (IsLocalRing.ResidueField R) (dualFiltrationDual B₂ m) := by
  obtain ⟨e, he⟩ := hiso
  let φ : (M₁ →ₗ[R] IsLocalRing.ResidueField R) ≃ₗ[IsLocalRing.ResidueField R]
      (M₂ →ₗ[R] IsLocalRing.ResidueField R) :=
    { toFun := fun f ↦ f.comp e.symm.toLinearMap, invFun := fun g ↦ g.comp e.toLinearMap
      left_inv := fun f ↦ LinearMap.ext fun _ ↦ by simp
      right_inv := fun g ↦ LinearMap.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hmap : (dualFiltrationDual B₁ m).map φ.toLinearMap = dualFiltrationDual B₂ m := by
    ext g
    simp only [Submodule.mem_map]
    refine ⟨fun ⟨f, hf, hfg⟩ y₂ hy₂ ↦ ?_, fun hg ↦ ⟨g.comp e.toLinearMap, fun y₁ hy₁ ↦ ?_,
      LinearMap.ext fun _ ↦ by simp [φ]⟩⟩
    · rw [← hfg]
      refine hf (e.symm y₂) fun x₁ ↦ ?_
      have hx := hy₂ (e x₁)
      rwa [← e.apply_symm_apply y₂, he] at hx
    · refine hg (e y₁) fun x₂ ↦ ?_
      obtain ⟨x₁, rfl⟩ := e.surjective x₂
      rw [he]
      exact hy₁ x₁
  rw [← hmap]
  exact (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq

/-- Prefix-rank formula `finrank (dualFiltrationDual B m) = ∑_{scaleExp j < m} blockRank j`
(`\label{thm:jci-jordan-uniqueness}`). -/
theorem finrank_dualFiltrationDual_eq_sum [IsDomain R] [IsDiscreteValuationRing R]
    [Fintype ι] [DecidableEq ι] {ϖ : R} (hϖ : Irreducible ϖ)
    {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (J : ModularBlockDecomposition ϖ b B) (m : ℕ) :
    Module.finrank (IsLocalRing.ResidueField R) (dualFiltrationDual B m) =
      ∑ j : Fin J.numBlocks, if J.scaleExp j < m then J.blockRank j else 0 := by
  rw [finrank_dualFiltrationDual_of_isometric J.isometric_piOrthSum m]
  let S := dualFiltrationDual (piOrthSumSesq J.blockForm) m
  let Idx := {p : Σ j : Fin J.numBlocks, Fin (J.blockRank j) // J.scaleExp p.1 < m}
  let basisVec (p : Σ j : Fin J.numBlocks, Fin (J.blockRank j)) :
      ∀ j : Fin J.numBlocks, Fin (J.blockRank j) → R := Pi.single p.1 (Pi.single p.2 1)
  have hf_sum (f : (∀ j, Fin (J.blockRank j) → R) →ₗ[R] IsLocalRing.ResidueField R)
      (y : ∀ j, Fin (J.blockRank j) → R) :
      f y = ∑ j : Fin J.numBlocks, ∑ i : Fin (J.blockRank j),
        IsLocalRing.residue R (y j i) * f (basisVec ⟨j, i⟩) := by
    have hy : y = ∑ j : Fin J.numBlocks, ∑ i : Fin (J.blockRank j), y j i • basisVec ⟨j, i⟩ := by
      ext j₀ i₀
      simp only [Finset.sum_apply, Pi.smul_apply, basisVec]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Pi.single_eq_of_ne hj.symm]) (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi.symm])
        (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
      simp
    conv_lhs => rw [hy]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [LinearMap.map_smul, Algebra.smul_def]
    rfl
  let ψ : S ≃ₗ[IsLocalRing.ResidueField R] (Idx → IsLocalRing.ResidueField R) :=
    { toFun := fun f q ↦ f.1 (basisVec q.1)
      invFun := fun w ↦
        ⟨{ toFun := fun y ↦ ∑ j : Fin J.numBlocks, ∑ i : Fin (J.blockRank j),
             if hp : J.scaleExp j < m then IsLocalRing.residue R (y j i) * w ⟨⟨j, i⟩, hp⟩ else 0
           map_add' := fun y₁ y₂ ↦ by
             simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
             refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
             by_cases hp : J.scaleExp j < m
             · simp [hp, add_mul]
             · simp [hp]
           map_smul' := fun r y ↦ by
             simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
               Finset.mul_sum]
             refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
             by_cases hp : J.scaleExp j < m
             · simp [hp, mul_assoc]
             · simp [hp] },
         fun y hy ↦ by
           dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
           refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
           by_cases hp : J.scaleExp j < m
           · have hyj : y j ∈ dualFiltration (J.blockForm j) m := fun x ↦ by
               have h1 := hy (Pi.single j x)
               rw [piOrthSumSesq_apply, Finset.sum_eq_single j
                 (fun l _ hlj ↦ by simp [Pi.single_eq_of_ne hlj])
                 (fun hj ↦ (hj (Finset.mem_univ j)).elim)] at h1
               simpa using h1
             have hsmul := dualFiltration_le_maximalIdeal_smul_of_isModularBasis hϖ
               (J.isModular_blockForm j) hp hyj
             have hcoord : y j i ∈ IsLocalRing.maximalIdeal R :=
               Submodule.smul_induction_on hsmul
                 (fun _ hr v _ ↦ (IsLocalRing.maximalIdeal R).mul_mem_right (v i) hr)
                 (fun _ _ hu hv ↦ (IsLocalRing.maximalIdeal R).add_mem hu hv)
             have hres0 : IsLocalRing.residue R (y j i) = 0 :=
               Ideal.Quotient.eq_zero_iff_mem.mpr hcoord
             simp only [hp, ↓reduceDIte, hres0, zero_mul]
           · simp only [hp, ↓reduceDIte]⟩
      left_inv := fun f ↦ Subtype.ext <| LinearMap.ext fun y ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hf_sum f.1 y]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hp : J.scaleExp j < m
        · simp only [hp, ↓reduceDIte]
        · have hmem : basisVec ⟨j, i⟩ ∈ dualFiltration (piOrthSumSesq J.blockForm) m := fun x ↦ by
            rw [piOrthSumSesq_apply, Finset.sum_eq_single j]
            · have hsc : scaleIdeal (J.blockForm j) ⊤ ≤ IsLocalRing.maximalIdeal R ^ m := by
                rw [scaleIdeal_top_of_fin_pos (J.blockRank_pos j) (J.isModular_blockForm j),
                  hϖ.maximalIdeal_eq, ← Ideal.span_singleton_pow]
                exact Ideal.pow_le_pow_right (not_lt.mp hp)
              exact hsc (apply_mem_scaleIdeal (J.blockForm j) trivial trivial)
            · intro l _ hlj
              have hb0 : basisVec ⟨j, i⟩ l = 0 := Pi.single_eq_of_ne hlj _
              rw [hb0, map_zero]
            · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
          simp only [hp, ↓reduceDIte, f.2 _ hmem, mul_zero]
      right_inv := fun w ↦ funext fun ⟨⟨j₀, i₀⟩, hp₀⟩ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, basisVec]
        rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Pi.single_eq_of_ne hj]) (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
        simp [hp₀]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [ψ.finrank_eq, Module.finrank_pi, Fintype.card_subtype, Finset.card_eq_sum_ones,
    Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hp : J.scaleExp j < m
  · simp [hp]
  · simp [hp]

private lemma unique_of_prefix_sum_eq :
    ∀ {k₁ k₂ : ℕ} {r₁ : Fin k₁ → ℕ} {e₁ : Fin k₁ → ℕ} {r₂ : Fin k₂ → ℕ} {e₂ : Fin k₂ → ℕ},
      (∀ j, 0 < r₁ j) → StrictMono e₁ → (∀ j, 0 < r₂ j) → StrictMono e₂ →
      (∀ m : ℕ, (∑ j : Fin k₁, if e₁ j < m then r₁ j else 0) =
        ∑ j : Fin k₂, if e₂ j < m then r₂ j else 0) →
      ∃ h : k₁ = k₂, ∀ j : Fin k₁, e₁ j = e₂ (finCongr h j) ∧ r₁ j = r₂ (finCongr h j) := by
  intro k₁ k₂ r₁ e₁ r₂ e₂ hr₁ hm₁ hr₂ hm₂ hsum
  have hstep {k : ℕ} (r : Fin k → ℕ) (e : Fin k → ℕ) (m : ℕ) :
      (∑ j : Fin k, if e j < m + 1 then r j else 0) -
        (∑ j : Fin k, if e j < m then r j else 0) =
      ∑ j : Fin k, if e j = m then r j else 0 := by
    have hsplit : (∑ j : Fin k, if e j < m + 1 then r j else 0) =
        (∑ j : Fin k, if e j < m then r j else 0) +
          ∑ j : Fin k, if e j = m then r j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : e j < m
      · simp [h1, show e j < m + 1 by omega, show e j ≠ m by omega]
      · by_cases h3 : e j = m
        · subst h3
          simp
        · simp [h1, show ¬ e j < m + 1 by omega, h3]
    omega
  have hjump (m : ℕ) : (∑ j : Fin k₁, if e₁ j = m then r₁ j else 0) =
      ∑ j : Fin k₂, if e₂ j = m then r₂ j else 0 := by
    rw [← hstep r₁ e₁ m, ← hstep r₂ e₂ m, hsum (m + 1), hsum m]
  have hmem_range {k : ℕ} (r : Fin k → ℕ) (hr : ∀ j, 0 < r j) (e : Fin k → ℕ) (m : ℕ) :
      0 < (∑ j : Fin k, if e j = m then r j else 0) ↔ m ∈ Set.range e := by
    refine ⟨fun hpos ↦ ?_, fun ⟨j, hj⟩ ↦ lt_of_lt_of_le (hr j) ?_⟩
    · obtain ⟨j, _, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
      by_cases hej : e j = m
      · exact ⟨j, hej⟩
      · simp [hej] at hj0
    · simpa [hj] using Finset.single_le_sum
        (f := fun i : Fin k ↦ if e i = m then r i else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hrange : Set.range e₁ = Set.range e₂ := Set.ext fun m ↦ by
    rw [← hmem_range r₁ hr₁ e₁ m, ← hmem_range r₂ hr₂ e₂ m, hjump m]
  have hk : k₁ = k₂ := by
    have hc := congrArg Set.ncard hrange
    rwa [Set.ncard_range_of_injective hm₁.injective, Set.ncard_range_of_injective hm₂.injective,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at hc
  subst hk
  have he_eq : ∀ n : ℕ, ∀ j : Fin k₁, j.1 = n → e₁ j = e₂ j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j rfl
      obtain ⟨j₁, hj₁⟩ : e₁ j ∈ Set.range e₂ := hrange ▸ ⟨j, rfl⟩
      obtain ⟨j₂, hj₂⟩ : e₂ j ∈ Set.range e₁ := hrange.symm ▸ ⟨j, rfl⟩
      have hge₁ : j ≤ j₁ := by
        by_contra hlt
        exact hm₁.injective.ne (ne_of_lt (not_le.mp hlt))
          ((ih j₁.1 (not_le.mp hlt) j₁ rfl).trans hj₁)
      have hge₂ : j ≤ j₂ := by
        by_contra hlt
        exact hm₂.injective.ne (ne_of_lt (not_le.mp hlt))
          (((ih j₂.1 (not_le.mp hlt) j₂ rfl).symm).trans hj₂)
      exact le_antisymm (hj₂ ▸ hm₁.monotone hge₂) (hj₁ ▸ hm₂.monotone hge₁)
  have he_fun : e₁ = e₂ := funext fun j ↦ he_eq j.1 j rfl
  refine ⟨rfl, fun j ↦ ⟨congrFun he_fun j, ?_⟩⟩
  have hj := hjump (e₁ j)
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hm₁.injective.ne hij])
      (fun h ↦ (h (Finset.mem_univ j)).elim), he_fun,
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [hm₂.injective.ne hij])
      (fun h ↦ (h (Finset.mem_univ j)).elim)] at hj
  simpa using hj

/-- Total rank identity `|ι| = ∑ j, J.blockRank j` (`\label{thm:jci-jordan-uniqueness}`). -/
theorem ModularBlockDecomposition.card_eq_sum_blockRank [Nontrivial R] [Fintype ι] [DecidableEq ι]
    {ϖ : R} {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (J : ModularBlockDecomposition ϖ b B) :
    Fintype.card ι = ∑ j : Fin J.numBlocks, J.blockRank j := by
  let bJ := Pi.basis fun j : Fin J.numBlocks ↦ Pi.basisFun R (Fin (J.blockRank j))
  obtain ⟨e, _⟩ := J.isometric_piOrthSum
  have hc := @card_eq_of_linearEquiv R _ inferInstance ι _ _ _
    (b.equivFun.symm.trans (e.trans bJ.equivFun))
  simpa [Fintype.card_sigma] using hc

/-- Minimal scale ideal formula `scaleIdeal B ⊤ = Ideal.span {ϖ ^ J.scaleExp 0}` when
`numBlocks > 0` (`\label{thm:jci-jordan-uniqueness}`). -/
theorem ModularBlockDecomposition.scaleIdeal_top [Fintype ι] [DecidableEq ι]
    {ϖ : R} {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (J : ModularBlockDecomposition ϖ b B) (hpos : 0 < J.numBlocks) :
    scaleIdeal B ⊤ = Ideal.span {ϖ ^ J.scaleExp ⟨0, hpos⟩} := by
  obtain ⟨e, he⟩ := J.isometric_piOrthSum
  have hm := scaleIdeal_map_linearEquiv e he ⊤
  rw [Submodule.map_top, LinearEquiv.range] at hm
  rw [← hm, scaleIdeal_piOrthSumSesq]
  refine le_antisymm (iSup_le fun j ↦ ?_) ?_
  · rw [scaleIdeal_top_of_fin_pos (J.blockRank_pos j) (J.isModular_blockForm j),
      ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact Ideal.pow_le_pow_right (J.strictMono_scaleExp.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  · rw [← scaleIdeal_top_of_fin_pos (J.blockRank_pos ⟨0, hpos⟩) (J.isModular_blockForm ⟨0, hpos⟩)]
    exact le_iSup (fun j ↦ scaleIdeal (J.blockForm j) ⊤) ⟨0, hpos⟩

private lemma addVal_eq_of_sameDetModStarNorm [IsDomain R] [IsDiscreteValuationRing R] {d₁ d₂ : R}
    (h : SameDetModStarNorm R d₁ d₂) :
    IsDiscreteValuationRing.addVal R d₁ = IsDiscreteValuationRing.addVal R d₂ := by
  rw [sameDetModStarNorm_def] at h
  obtain ⟨u, rfl⟩ := h
  rw [IsDiscreteValuationRing.addVal_mul, addVal_starNorm,
    IsDiscreteValuationRing.addVal_eq_zero_of_unit u, mul_zero, zero_add]

private lemma addVal_det_piOrthSum [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) :
    ∀ (k : ℕ) (r e : Fin k → ℕ)
      (F : ∀ j : Fin k, (Fin (r j) → R) →ₗ⋆[R] (Fin (r j) → R) →ₗ[R] R),
      (∀ j : Fin k, IsModularBasis (Pi.basisFun R (Fin (r j))) (ϖ ^ e j) (F j)) →
      IsDiscreteValuationRing.addVal R
        (gramMatrix (Pi.basis fun j : Fin k ↦ Pi.basisFun R (Fin (r j)))
          (piOrthSumSesq F)).det =
        ∑ j : Fin k, ((r j * e j : ℕ) : ℕ∞) := by
  intro k
  induction k with
  | zero =>
    intro r _ F _
    rw [show gramMatrix (Pi.basis fun j : Fin 0 ↦ Pi.basisFun R (Fin (r j)))
        (piOrthSumSesq F) = 1 from Matrix.ext fun ⟨j, _⟩ ↦ Fin.elim0 j, Matrix.det_one,
      show (1 : R) = ((1 : Rˣ) : R) from rfl, IsDiscreteValuationRing.addVal_eq_zero_of_unit 1,
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ k ih =>
    intro r e F hmod
    have hsame := (piOrthSumSesq_cons_isometric F).symm.sameDetModStarNorm_det
      (Pi.basis fun j : Fin (k + 1) ↦ Pi.basisFun R (Fin (r j)))
      ((Pi.basisFun R (Fin (r 0))).prod (Pi.basis fun j : Fin k ↦ Pi.basisFun R (Fin (r j.succ))))
    rw [addVal_eq_of_sameDetModStarNorm hsame, det_gramMatrix_orthSumSesq,
      IsDiscreteValuationRing.addVal_mul,
      ih (fun j ↦ r j.succ) (fun j ↦ e j.succ) (fun j ↦ F j.succ) (fun j ↦ hmod j.succ),
      Fin.sum_univ_succ]
    obtain ⟨u, hu⟩ := (hmod 0).det_gramMatrix
    rw [hu, Fintype.card_fin, ← pow_mul, mul_comm (e 0) (r 0),
      IsDiscreteValuationRing.addVal_def' u hϖ (r 0 * e 0)]

/-- Gram determinant valuation formula for a Jordan modular block decomposition
(`\label{thm:jci-jordan-uniqueness}`). -/
theorem ModularBlockDecomposition.addVal_det_gramMatrix [IsDomain R] [IsDiscreteValuationRing R]
    [Fintype ι] [DecidableEq ι] {ϖ : R} (hϖ : Irreducible ϖ)
    {b : Module.Basis ι R M} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (J : ModularBlockDecomposition ϖ b B) :
    IsDiscreteValuationRing.addVal R (gramMatrix b B).det =
      ∑ j : Fin J.numBlocks, ((J.blockRank j * J.scaleExp j : ℕ) : ℕ∞) := by
  let bJ := Pi.basis fun j : Fin J.numBlocks ↦ Pi.basisFun R (Fin (J.blockRank j))
  rw [addVal_eq_of_sameDetModStarNorm (J.isometric_piOrthSum.sameDetModStarNorm_det b bJ)]
  exact addVal_det_piOrthSum hϖ J.numBlocks J.blockRank J.scaleExp J.blockForm J.isModular_blockForm

/-- **Uniqueness of Jordan scale exponents, block ranks, and determinant invariants** (Jacobowitz
1962, §5): isometric nondegenerate Hermitian lattices over `(R, ϖ)` have identical total rank,
scale ideal, determinant valuation, `SameDetModStarNorm` determinant class, number of Jordan
blocks, scale exponents, and modular block ranks (`\label{thm:jci-jordan-uniqueness}`). -/
theorem ModularBlockDecomposition.unique_invariants [IsDomain R] [IsDiscreteValuationRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {ϖ : R} (hϖ : Irreducible ϖ)
    {b₁ : Module.Basis ι₁ R M₁} {b₂ : Module.Basis ι₂ R M₂}
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (hiso : HermitianIsometric B₁ B₂)
    (J₁ : ModularBlockDecomposition ϖ b₁ B₁) (J₂ : ModularBlockDecomposition ϖ b₂ B₂) :
    Fintype.card ι₁ = Fintype.card ι₂ ∧
      scaleIdeal B₁ ⊤ = scaleIdeal B₂ ⊤ ∧
      IsDiscreteValuationRing.addVal R (gramMatrix b₁ B₁).det =
        IsDiscreteValuationRing.addVal R (gramMatrix b₂ B₂).det ∧
      SameDetModStarNorm R (gramMatrix b₁ B₁).det (gramMatrix b₂ B₂).det ∧
      ∃ hnum : J₁.numBlocks = J₂.numBlocks, ∀ j : Fin J₁.numBlocks,
        J₁.scaleExp j = J₂.scaleExp (finCongr hnum j) ∧
          J₁.blockRank j = J₂.blockRank (finCongr hnum j) := by
  have hsame := hiso.sameDetModStarNorm_det b₁ b₂
  obtain ⟨eqv, heqv⟩ := hiso
  have hsc := scaleIdeal_map_linearEquiv eqv heqv ⊤
  rw [Submodule.map_top, LinearEquiv.range] at hsc
  have hcard : Fintype.card ι₁ = Fintype.card ι₂ :=
    @card_eq_of_linearEquiv R _ inferInstance ι₁ ι₂ _ _
      (b₁.equivFun.symm.trans (eqv.trans b₂.equivFun))
  have hpref : ∀ m : ℕ,
      (∑ j : Fin J₁.numBlocks, if J₁.scaleExp j < m then J₁.blockRank j else 0) =
        ∑ j : Fin J₂.numBlocks, if J₂.scaleExp j < m then J₂.blockRank j else 0 := fun m ↦ by
    rw [← finrank_dualFiltrationDual_eq_sum hϖ J₁ m, ← finrank_dualFiltrationDual_eq_sum hϖ J₂ m]
    exact finrank_dualFiltrationDual_of_isometric ⟨eqv, heqv⟩ m
  exact ⟨hcard, hsc.symm, addVal_eq_of_sameDetModStarNorm hsame, hsame,
    unique_of_prefix_sum_eq J₁.blockRank_pos J₁.strictMono_scaleExp
      J₂.blockRank_pos J₂.strictMono_scaleExp hpref⟩

end JordanExistenceAndUniqueness

/-! ### 2. Unramified Local Hermitian Diagonalization and Unimodular Uniqueness -/

section UnramifiedClassification

variable {R M M₁ M₂ ι ι₁ ι₂ : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- Scaled diagonal sesquilinear form `⟨u_0 * c, ..., u_{n-1} * c⟩` on `Fin n → R`
(`\label{def:jci-scaled-diagonal-form}`). -/
def scaledDiagHermitian {n : ℕ} (c : R) (u : Fin n → R) :
    (Fin n → R) →ₗ⋆[R] (Fin n → R) →ₗ[R] R :=
  diagHermitian (fun i ↦ u i * c)

/-- Definitional formula for `scaledDiagHermitian` (`\label{def:jci-scaled-diagonal-form}`). -/
theorem scaledDiagHermitian_def {n : ℕ} (c : R) (u : Fin n → R) :
    scaledDiagHermitian c u = diagHermitian (fun i ↦ u i * c) := rfl

/-- Pointwise evaluation of `scaledDiagHermitian` (`\label{def:jci-scaled-diagonal-form}`). -/
@[simp]
theorem scaledDiagHermitian_apply {n : ℕ} (c : R) (u : Fin n → R) (x y : Fin n → R) :
    scaledDiagHermitian c u x y = ∑ i : Fin n, star (x i) * (u i * c) * y i := by
  rw [scaledDiagHermitian_def, diagHermitian_apply]

/-- At unit scale `c = 1`, `scaledDiagHermitian 1 u = diagHermitian u`
(`\label{def:jci-scaled-diagonal-form}`). -/
@[simp]
theorem scaledDiagHermitian_one {n : ℕ} (u : Fin n → R) :
    scaledDiagHermitian 1 u = diagHermitian u := by
  rw [scaledDiagHermitian_def]
  simp

/-- A scaled diagonal form `scaledDiagHermitian c (fun i ↦ u i)` of self-adjoint units is
`c`-modular whenever `c ≠ 0` and `IsSelfAdjoint c` (`\label{def:jci-scaled-diagonal-form}`). -/
theorem isModularBasis_scaledDiagHermitian {n : ℕ} {c : R} (hc0 : c ≠ 0) (hsa : IsSelfAdjoint c)
    (u : Fin n → selfAdjointUnits R) :
    IsModularBasis (Pi.basisFun R (Fin n)) c
      (scaledDiagHermitian c (fun i ↦ ((u i).1 : R))) := by
  rw [scaledDiagHermitian_def]
  exact isModularBasis_diagHermitian hc0 (fun i ↦ (u i).1.isUnit) fun i ↦
    isSelfAdjoint_iff.mpr (by rw [star_mul, (u i).2.star_eq, hsa.star_eq, mul_comm])

/-- Reindexing isometry between `Fin (Fintype.card (Fin n))` and `Fin n` for `scaledDiagHermitian`
(`\label{def:jci-scaled-diagonal-form}`). -/
theorem reindex_scaledDiag_card {n : ℕ} (c : R)
    (u : Fin (Fintype.card (Fin n)) → selfAdjointUnits R) :
    HermitianIsometric (scaledDiagHermitian c (fun i ↦ ((u i).1 : R)))
      (scaledDiagHermitian c
        (fun i : Fin n ↦ ((u (finCongr (Fintype.card_fin n).symm i)).1 : R))) :=
  ⟨LinearEquiv.funCongrLeft R R (finCongr (Fintype.card_fin n).symm), fun _ _ ↦ by
    simp only [scaledDiagHermitian_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun _ ↦ rfl⟩

/-- Nonzero scalar cancellation for `HermitianIsometric` over an integral domain
(`\label{def:jci-scaled-diagonal-form}`). -/
theorem hermitianIsometric_smul_iff [IsDomain R] {c : R} (hc0 : c ≠ 0)
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R} :
    HermitianIsometric (c • B₁) (c • B₂) ↔ HermitianIsometric B₁ B₂ := by
  rw [hermitianIsometric_def, hermitianIsometric_def]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, fun x y ↦ mul_left_cancel₀ hc0 (by simpa using he x y)⟩,
    fun ⟨e, he⟩ ↦ ⟨e, fun x y ↦ by simp [he x y]⟩⟩

/-- Under `HasUnitStarTrace R`, every unimodular Hermitian lattice over a local ring is normal
(`\label{thm:jci-unramified-diagonalization}`). -/
theorem isNormalLattice_of_unramified_unimodular [IsLocalRing R] [Fintype ι] [DecidableEq ι]
    (hR : HasUnitStarTrace R) {b : Module.Basis ι R M}
    {B : M →ₗ⋆[R] M →ₗ[R] R} (hunim : IsUnimodularBasis b B) : IsNormalLattice B ⊤ := by
  by_cases hne : Nonempty ι
  · have hsc : scaleIdeal B ⊤ = ⊤ := by
      have h1 := (isModularBasis_one_iff.mpr hunim).scaleIdeal_top
      rwa [Ideal.span_singleton_one] at h1
    obtain ⟨r₀, hr₀⟩ := hasUnitStarTrace_iff_exists_eq_one.mp hR
    have hB : B.IsSymm := (isUnimodularBasis_iff.mp hunim).1
    have h1_sc : (1 : R) ∈ scaleIdeal B ⊤ :=
      hsc.symm ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R))
    have h1_mem : (1 : R) ∈ normIdeal B ⊤ := by
      have hm := starTrace_mul_mem_normIdeal hB h1_sc r₀
      rwa [mul_one, hr₀] at hm
    rw [isNormalLattice_iff, hsc]
    exact (Ideal.eq_top_iff_one _).mpr h1_mem
  · rw [not_nonempty_iff] at hne
    let _ : Subsingleton M := b.equivFun.toEquiv.subsingleton
    rw [Subsingleton.elim (⊤ : Submodule R M) ⊥]
    exact isNormalLattice_bot B

/-- Under `HasUnitStarTrace R`, every nonempty unimodular Hermitian lattice over a local ring
admits a vector `v : M` with `IsUnit (B v v)` (`\label{thm:jci-unramified-diagonalization}`). -/
theorem exists_isUnit_diag_of_unramified_unimodular [IsLocalRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hR : HasUnitStarTrace R) {b : Module.Basis ι R M}
    {B : M →ₗ⋆[R] M →ₗ[R] R} (hunim : IsUnimodularBasis b B) : ∃ v : M, IsUnit (B v v) := by
  by_contra hno
  push Not at hno
  have hle : normIdeal B ⊤ ≤ IsLocalRing.maximalIdeal R :=
    normIdeal_le_iff.mpr fun v _ ↦ (IsLocalRing.mem_maximalIdeal _).mpr (hno v)
  have hsc : scaleIdeal B ⊤ = ⊤ := by
    have h1 := (isModularBasis_one_iff.mpr hunim).scaleIdeal_top
    rwa [Ideal.span_singleton_one] at h1
  rw [isNormalLattice_iff.mp (isNormalLattice_of_unramified_unimodular hR hunim), hsc] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hle)

/-- **Unramified local unimodular diagonalization** (Jacobowitz 1962, §6): under
`HasUnitStarTrace R`, every unimodular Hermitian lattice over a local ring `R` diagonalizes over
`selfAdjointUnits R` (`\label{thm:jci-unramified-diagonalization}`). -/
theorem exists_unramified_unimodular_diagonalization [IsLocalRing R] [Fintype ι] [DecidableEq ι]
    (hR : HasUnitStarTrace R) (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hunim : IsUnimodularBasis b B) :
    ∃ u : Fin (Fintype.card ι) → selfAdjointUnits R,
      HermitianIsometric B (diagHermitian (fun i ↦ ((u i).1 : R))) := by
  let bFin := b.reindex (Fintype.equivFin ι)
  obtain ⟨r, s, u, a, c, d, hrs, hplanes, hiso⟩ :=
    exists_unimodular_block_splitting bFin (hunim.of_basis bFin)
  have hs0 : s = 0 := by
    rcases s with _ | s'
    · rfl
    · obtain ⟨ha0, hd0, hc0, hmem0⟩ := hplanes 0
      have hunimP0 : IsUnimodularBasis (HyperbolicPlanes.stdProdBasis R)
          (HyperbolicPlanes.binaryHermitianForm (a 0) (c 0) (d 0)) := by
        rw [isUnimodularBasis_iff, gramMatrix_def,
          HyperbolicPlanes.det_toMatrix_binaryHermitianForm]
        refine ⟨HyperbolicPlanes.isSymm_binaryHermitianForm ha0 hd0 (c 0), ?_⟩
        by_contra hnc
        have ha_mem : a 0 ∈ IsLocalRing.maximalIdeal R := by simpa using hmem0 (1, 0)
        have hst : StarAlgebra.starNorm (c 0) ∈ IsLocalRing.maximalIdeal R := by
          convert (IsLocalRing.maximalIdeal R).sub_mem
            ((IsLocalRing.maximalIdeal R).mul_mem_right (d 0) ha_mem)
            ((IsLocalRing.mem_maximalIdeal _).mpr hnc) using 1
          ring
        exact ((IsLocalRing.mem_maximalIdeal _).mp hst) (isUnit_starNorm_iff.mpr hc0)
      obtain ⟨z, hz⟩ := exists_isUnit_diag_of_unramified_unimodular hR hunimP0
      exact False.elim (((IsLocalRing.mem_maximalIdeal _).mp (hmem0 z)) hz)
  subst hs0
  have hr_eq : r = Fintype.card ι := by omega
  subst hr_eq
  exact ⟨u, hiso.trans (orthSumSesq_subsingleton_right _ _)⟩

/-- Under `HasUnitStarTrace R` over a local domain, every `c`-modular lattice with self-adjoint `c`
is normal and isometric to `scaledDiagHermitian c u`
(`\label{thm:jci-unramified-diagonalization}`). -/
theorem exists_unramified_modular_scaledDiagHermitian [IsDomain R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (hR : HasUnitStarTrace R)
    (b : Module.Basis ι R M) {c : R} {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hmod : IsModularBasis b c B) (hsa : IsSelfAdjoint c) :
    IsNormalLattice B ⊤ ∧ ∃ u : Fin (Fintype.card ι) → selfAdjointUnits R,
      HermitianIsometric B (scaledDiagHermitian c (fun i ↦ ((u i).1 : R))) := by
  obtain ⟨B₀, hunim₀, rfl⟩ := hmod.exists_eq_smul_unimodular hsa
  have hc0 : c ≠ 0 := (isModularBasis_def b c (c • B₀) ▸ hmod).2.1
  have hnorm : IsNormalLattice (c • B₀) ⊤ := by
    rw [isNormalLattice_iff, normIdeal_smul_form, scaleIdeal_smul_form,
      isNormalLattice_iff.mp (isNormalLattice_of_unramified_unimodular hR hunim₀)]
  obtain ⟨u, hiso₀⟩ := exists_unramified_unimodular_diagonalization hR b hunim₀
  have hsmul_eq : c • diagHermitian (fun i ↦ ((u i).1 : R)) =
      scaledDiagHermitian c (fun i ↦ ((u i).1 : R)) := LinearMap.ext₂ fun _ _ ↦ by
    simp only [LinearMap.smul_apply, smul_eq_mul, diagHermitian_apply, scaledDiagHermitian_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hnorm, u, hsmul_eq ▸ (hermitianIsometric_smul_iff hc0).mpr hiso₀⟩

private lemma orthSum_diagHermitian_isometric {d m : ℕ} (u₁ : Fin d → R) (u₂ : Fin m → R) :
    HermitianIsometric (LinearMap.orthSumSesq (diagHermitian u₁) (diagHermitian u₂))
      (diagHermitian (Sum.elim u₁ u₂ ∘ (@finSumFinEquiv d m).symm)) := by
  refine ⟨{ toFun := fun p ↦ Sum.elim p.1 p.2 ∘ (@finSumFinEquiv d m).symm
            invFun := fun f ↦ (fun i ↦ f (finSumFinEquiv (Sum.inl i)),
              fun j ↦ f (finSumFinEquiv (Sum.inr j)))
            left_inv := fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
            right_inv := fun f ↦ funext fun x ↦ by
              obtain ⟨s, rfl⟩ := (@finSumFinEquiv d m).surjective x
              exact Sum.casesOn s (fun _ ↦ by simp) (fun _ ↦ by simp)
            map_add' := fun _ _ ↦ funext fun x ↦ by
              obtain ⟨s, rfl⟩ := (@finSumFinEquiv d m).surjective x
              exact Sum.casesOn s (fun _ ↦ by simp) (fun _ ↦ by simp)
            map_smul' := fun _ _ ↦ funext fun x ↦ by
              obtain ⟨s, rfl⟩ := (@finSumFinEquiv d m).surjective x
              exact Sum.casesOn s (fun _ ↦ by simp) (fun _ ↦ by simp) }, fun _ _ ↦ ?_⟩
  rw [diagHermitian_apply, LinearMap.orthSumSesq_apply, diagHermitian_apply, diagHermitian_apply,
    ← Equiv.sum_comp (@finSumFinEquiv d m), Fintype.sum_sum_type]
  simp

private lemma flatten_monotone_scaledDiag (ϖ : R) :
    ∀ (k : ℕ) (r e : Fin k → ℕ) (u : ∀ j : Fin k, Fin (r j) → selfAdjointUnits R) (b₀ : ℕ),
      StrictMono e → (∀ j : Fin k, b₀ ≤ e j) →
      ∃ (uF : Fin (∑ j : Fin k, r j) → selfAdjointUnits R) (eF : Fin (∑ j : Fin k, r j) → ℕ),
        Monotone eF ∧ (∀ i, b₀ ≤ eF i) ∧
        HermitianIsometric
          (piOrthSumSesq fun j : Fin k ↦ scaledDiagHermitian (ϖ ^ e j) (fun i ↦ ((u j i).1 : R)))
          (diagHermitian (fun i ↦ ((uF i).1 : R) * ϖ ^ eF i)) := by
  intro k
  induction k with
  | zero =>
    intro r _ _ _ _ _
    have h0 : ∑ j : Fin 0, r j = 0 := rfl
    rw [h0]
    exact ⟨Fin.elim0, Fin.elim0, Subsingleton.monotone _, fun i ↦ Fin.elim0 i,
      hermitianIsometric_of_subsingleton _ _⟩
  | succ k ih =>
    intro r e u b₀ hmono hb₀
    obtain ⟨uT, eT, hmonoT, hlowT, hIsoT⟩ :=
      ih (fun j ↦ r j.succ) (fun j ↦ e j.succ) (fun j ↦ u j.succ) (e 0)
        (fun a b hab ↦ hmono (Fin.succ_lt_succ_iff.mpr hab))
        (fun j ↦ hmono.monotone (Nat.zero_le _))
    let σ := @finSumFinEquiv (r 0) (∑ j : Fin k, r j.succ)
    let uSum := Sum.elim (u 0) uT ∘ σ.symm
    let eSum := Sum.elim (fun _ ↦ e 0) eT ∘ σ.symm
    have hmonoSum : Monotone eSum := fun a b hab ↦ by
      obtain ⟨sa, rfl⟩ := σ.surjective a
      obtain ⟨sb, rfl⟩ := σ.surjective b
      have hv : (σ sa).1 ≤ (σ sb).1 := hab
      simp only [eSum, Function.comp_apply, Equiv.symm_apply_apply]
      cases sa with
      | inl _ =>
        cases sb with
        | inl _ => exact le_rfl
        | inr jb => exact hlowT jb
      | inr ja =>
        cases sb with
        | inl ib =>
          have hlt := ib.2
          simp only [σ, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_natAdd,
            Fin.val_castAdd] at hv
          omega
        | inr jb =>
          simp only [σ, finSumFinEquiv_apply_right, Fin.val_natAdd] at hv
          exact hmonoT (Fin.le_iff_val_le_val.mpr (by omega))
    have hlowSum : ∀ x, b₀ ≤ eSum x := fun x ↦ by
      obtain ⟨s, rfl⟩ := σ.surjective x
      simp only [eSum, Function.comp_apply, Equiv.symm_apply_apply]
      exact Sum.casesOn s (fun _ ↦ hb₀ 0) (fun q ↦ le_trans (hb₀ 0) (hlowT q))
    have hIsoStep : HermitianIsometric
        (piOrthSumSesq fun j : Fin (k + 1) ↦
          scaledDiagHermitian (ϖ ^ e j) (fun i ↦ ((u j i).1 : R)))
        (diagHermitian (fun i ↦ ((uSum i).1 : R) * ϖ ^ eSum i)) := by
      have h1 := (piOrthSumSesq_cons_isometric
        (fun j : Fin (k + 1) ↦ scaledDiagHermitian (ϖ ^ e j) (fun i ↦ ((u j i).1 : R)))).symm
      rw [scaledDiagHermitian_def] at h1
      have h2 := ((HermitianIsometric.refl _).orthSumSesq hIsoT).trans
        (orthSum_diagHermitian_isometric (fun i ↦ ((u 0 i).1 : R) * ϖ ^ e 0)
          (fun i ↦ ((uT i).1 : R) * ϖ ^ eT i))
      have hfn : (Sum.elim (fun i ↦ ((u 0 i).1 : R) * ϖ ^ e 0)
          (fun i ↦ ((uT i).1 : R) * ϖ ^ eT i) ∘ σ.symm) =
          fun i ↦ ((uSum i).1 : R) * ϖ ^ eSum i := funext fun x ↦ by
        obtain ⟨s, rfl⟩ := σ.surjective x
        exact Sum.casesOn s (fun _ ↦ by simp [uSum, eSum]) (fun _ ↦ by simp [uSum, eSum])
      exact h1.trans (hfn ▸ h2)
    let eqv := finCongr (Fin.sum_univ_succ r)
    refine ⟨uSum ∘ eqv, eSum ∘ eqv, fun a b hab ↦ hmonoSum (by simpa [eqv] using hab),
      fun i ↦ hlowSum (eqv i), hIsoStep.trans ⟨LinearEquiv.funCongrLeft R R eqv, fun _ _ ↦ ?_⟩⟩
    simp only [diagHermitian_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl

/-- **Unramified DVR Hermitian diagonalization theorem** (Jacobowitz 1962, §6): over an involutive
DVR `(R, ϖ)` with `HasUnitStarTrace R` and self-adjoint uniformizer `ϖ`, every nondegenerate
Hermitian lattice `(M, b, B)` is normal and isometric to `diagHermitian (u_i * ϖ ^ e_i)` with
`Monotone e` (`\label{thm:jci-unramified-diagonalization}`). -/
theorem exists_unramified_dvr_diagonalization [IsDomain R] [IsDiscreteValuationRing R]
    [Fintype ι] (hR : HasUnitStarTrace R) {ϖ : R} (hϖ : Irreducible ϖ) (hsa : IsSelfAdjoint ϖ)
    (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R}
    (hB : B.IsSymm) (hnd : (⊤ : Submodule R M).IsNondegenerate B) :
    IsNormalLattice B ⊤ ∧
      ∃ (u : Fin (Fintype.card ι) → selfAdjointUnits R) (e : Fin (Fintype.card ι) → ℕ),
        Monotone e ∧ HermitianIsometric B (diagHermitian (fun i ↦ ((u i).1 : R) * ϖ ^ e i)) := by
  classical
  have hnorm : IsNormalLattice B ⊤ := by
    rw [isNormalLattice_iff_scaleIdeal_le_normIdeal,
      ← scaledTraceIdeal_eq_self_of_selfAdjoint_irreducible hR hϖ hsa (scaleIdeal B ⊤),
      scaledTraceIdeal_def, Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    simpa using starTrace_mul_mem_normIdeal hB hs 1
  obtain ⟨J⟩ := exists_modularBlockDecomposition hϖ b hB hnd
  have hblk (j : Fin J.numBlocks) : ∃ u : Fin (J.blockRank j) → selfAdjointUnits R,
      HermitianIsometric (J.blockForm j)
        (scaledDiagHermitian (ϖ ^ J.scaleExp j) (fun i ↦ ((u i).1 : R))) := by
    obtain ⟨u₀, hu₀⟩ := (exists_unramified_modular_scaledDiagHermitian hR
      (Pi.basisFun R (Fin (J.blockRank j))) (J.isModular_blockForm j)
      (hsa.pow (J.scaleExp j))).2
    exact ⟨_, hu₀.trans (reindex_scaledDiag_card _ u₀)⟩
  choose uBlk huBlk using hblk
  obtain ⟨uF, eF, hmonoF, -, hIsoF⟩ := flatten_monotone_scaledDiag ϖ J.numBlocks J.blockRank
    J.scaleExp uBlk 0 J.strictMono_scaleExp (fun _ ↦ Nat.zero_le _)
  let eqv := finCongr J.card_eq_sum_blockRank
  refine ⟨hnorm, uF ∘ eqv, eF ∘ eqv, fun a b hab ↦ hmonoF (by simpa [eqv] using hab),
    J.isometric_piOrthSum.trans ((hermitianIsometric_piOrthSumSesq huBlk).trans
      (hIsoF.trans ⟨LinearEquiv.funCongrLeft R R eqv, fun _ _ ↦ ?_⟩))⟩
  simp only [diagHermitian_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl

/-- `diagHermitian u` and `diagHermitian v` of self-adjoint units are isometric iff their diagonal
Gram matrices are `GLₙ(R)`-Hermitian congruent
(`\label{thm:jci-unramified-unimodular-uniqueness}`). -/
theorem hermitianIsometric_diagHermitian_iff_congruent {n : ℕ} (u v : Fin n → selfAdjointUnits R) :
    HermitianIsometric (diagHermitian (fun i ↦ ((u i).1 : R)))
        (diagHermitian (fun i ↦ ((v i).1 : R))) ↔
      ∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q.det ∧
        Q * Matrix.diagonal (fun i ↦ ((u i).1 : R)) * Qᴴ =
          Matrix.diagonal (fun i ↦ ((v i).1 : R)) := by
  let b := Pi.basisFun R (Fin n)
  let D₁ := diagHermitian (fun i ↦ ((u i).1 : R))
  let D₂ := diagHermitian (fun i ↦ ((v i).1 : R))
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨Q, hQdet, hQ⟩ ↦ ?_⟩
  · let b' := b.map e
    let P := b.toMatrix b'
    let P' := b'.toMatrix b
    have hPP' : P * P' = 1 := b.toMatrix_mul_toMatrix_flip b'
    have hP'P : P' * P = 1 := b'.toMatrix_mul_toMatrix_flip b
    have hQdet : IsUnit P'ᴴ.det := Matrix.det_conjTranspose P' ▸ isUnit_star.mpr
      (IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hP'P, Matrix.det_one]))
    have hG : Matrix.diagonal (fun i ↦ ((u i).1 : R)) =
        Pᴴ * Matrix.diagonal (fun i ↦ ((v i).1 : R)) * P := by
      rw [← gramMatrix_diagHermitian, ← gramMatrix_map b e he,
        gramMatrix_toMatrix b b' D₂, gramMatrix_diagHermitian]
    refine ⟨P'ᴴ, hQdet, ?_⟩
    rw [hG, Matrix.conjTranspose_conjTranspose]
    calc P'ᴴ * (Pᴴ * Matrix.diagonal (fun i ↦ ((v i).1 : R)) * P) * P'
        = (P * P')ᴴ * Matrix.diagonal (fun i ↦ ((v i).1 : R)) * (P * P') := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ ((v i).1 : R)) := by
            rw [hPP', Matrix.conjTranspose_one, one_mul, mul_one]
  · let A := Qᴴ
    have hAdet : IsUnit A.det := Matrix.det_conjTranspose Q ▸ isUnit_star.mpr hQdet
    let e : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
      LinearEquiv.ofLinearMap (Matrix.mulVecLin A) (Matrix.mulVecLin A⁻¹)
        (LinearMap.ext fun z ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet])
        (LinearMap.ext fun z ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet])
    have hrev : HermitianIsometric D₂ D₁ := ⟨e, fun x y ↦ by
      have hdot (d : Fin n → R) (p q : Fin n → R) :
          diagHermitian d p q = star p ⬝ᵥ (Matrix.diagonal d *ᵥ q) := by
        simp only [diagHermitian_apply, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdot, hdot]
      change star (A *ᵥ x) ⬝ᵥ (Matrix.diagonal _ *ᵥ (A *ᵥ y)) = _
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star x) Aᴴ, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, show Aᴴ = Q from Matrix.conjTranspose_conjTranspose Q, hQ]⟩
    exact hrev.symm

/-- **Unramified unimodular determinant-coset classification** (Jacobowitz 1962, §7): over a local
star ring with `HasUnitStarTrace R` and `HasBinaryUnitNormRep R`, two unimodular Hermitian lattices
are isometric iff they have equal rank and `SameDetModStarNorm` Gram determinants
(`\label{thm:jci-unramified-unimodular-uniqueness}`). -/
theorem hermitianIsometric_unimodular_iff_sameDetModStarNorm [IsLocalRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (hR : HasUnitStarTrace R) (hrep : HasBinaryUnitNormRep R)
    {b₁ : Module.Basis ι₁ R M₁} {b₂ : Module.Basis ι₂ R M₂}
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (hunim₁ : IsUnimodularBasis b₁ B₁) (hunim₂ : IsUnimodularBasis b₂ B₂) :
    HermitianIsometric B₁ B₂ ↔ Fintype.card ι₁ = Fintype.card ι₂ ∧
      SameDetModStarNorm R (gramMatrix b₁ B₁).det (gramMatrix b₂ B₂).det := by
  refine ⟨fun hiso ↦ ⟨@card_eq_of_linearEquiv R _ inferInstance ι₁ ι₂ _ _
      (b₁.equivFun.symm.trans (hiso.choose.trans b₂.equivFun)),
    hiso.sameDetModStarNorm_det b₁ b₂⟩, fun ⟨hcard, hsame⟩ ↦ ?_⟩
  obtain ⟨u₁, hiso₁⟩ := exists_unramified_unimodular_diagonalization hR b₁ hunim₁
  obtain ⟨u₂, hiso₂⟩ := exists_unramified_unimodular_diagonalization hR b₂ hunim₂
  let v₂ : Fin (Fintype.card ι₁) → selfAdjointUnits R := u₂ ∘ finCongr hcard
  have hiso₂' : HermitianIsometric B₂ (diagHermitian (fun i ↦ ((v₂ i).1 : R))) :=
    hiso₂.trans ⟨LinearEquiv.funCongrLeft R R (finCongr hcard), fun _ _ ↦ by
      simp only [diagHermitian_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
        v₂, Function.comp_apply]
      exact Fintype.sum_equiv (finCongr hcard) _ _ fun _ ↦ rfl⟩
  have hd₁ := hiso₁.sameDetModStarNorm_det b₁ (Pi.basisFun R (Fin (Fintype.card ι₁)))
  have hd₂ := hiso₂'.sameDetModStarNorm_det b₂ (Pi.basisFun R (Fin (Fintype.card ι₁)))
  rw [gramMatrix_diagHermitian, Matrix.det_diagonal] at hd₁ hd₂
  have hprod := hd₁.symm.trans (hsame.trans hd₂)
  rw [sameDetModStarNorm_def] at hprod
  obtain ⟨w, hw⟩ := hprod
  have hquot : (QuotientGroup.mk (∏ i, u₁ i) : selfAdjointUnits R ⧸ unitStarNormSubgroup R) =
      QuotientGroup.mk (∏ i, v₂ i) := by
    rw [QuotientGroup.eq, mem_unitStarNormSubgroup_iff]
    refine ⟨w, Subtype.ext (Units.ext ?_)⟩
    rw [coe_unitStarNormHom_apply, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv]
    have hp₁ : (((∏ i, u₁ i : selfAdjointUnits R) : Rˣ) : R) = ∏ i, ((u₁ i).1 : R) := by simp
    have hp₂ : (((∏ i, v₂ i : selfAdjointUnits R) : Rˣ) : R) = ∏ i, ((v₂ i).1 : R) := by simp
    rw [← hp₁, ← hp₂] at hw
    rw [hw]
    linear_combination -StarAlgebra.starNorm (w : R) * (∏ i, u₁ i).1.inv_mul
  have hD := (hermitianIsometric_diagHermitian_iff_congruent u₁ v₂).mpr
    ((congruent_diagonal_iff_prod_quotient_eq hrep u₁ v₂).mpr hquot)
  exact hiso₁.trans (hD.trans hiso₂'.symm)

/-- **Jacobowitz's unramified unimodular uniqueness theorem** (Jacobowitz 1962, §7): over a local
star ring with `HasUnitStarTrace R` and `IsSurjectiveUnitStarNorm R`, every unimodular Hermitian
lattice of rank `n` is isometric to `⟨1, ..., 1⟩`
(`\label{thm:jci-unramified-unimodular-uniqueness}`). -/
theorem exists_unramified_unimodular_isometric_ones [IsLocalRing R] [Fintype ι] [DecidableEq ι]
    (hR : HasUnitStarTrace R) (hsurj : IsSurjectiveUnitStarNorm R)
    (b : Module.Basis ι R M) {B : M →ₗ⋆[R] M →ₗ[R] R} (hunim : IsUnimodularBasis b B) :
    HermitianIsometric B (diagHermitian (fun _ : Fin (Fintype.card ι) ↦ (1 : R))) := by
  obtain ⟨u, hiso⟩ := exists_unramified_unimodular_diagonalization hR b hunim
  exact hiso.trans ((hermitianIsometric_diagHermitian_iff_congruent u (fun _ ↦ 1)).mpr
    (hsurj.exists_congruence_diagonal u (fun _ ↦ 1)))

/-- Under `HasUnitStarTrace R` and `IsSurjectiveUnitStarNorm R`, two unimodular Hermitian lattices
are isometric iff they have the same rank
(`\label{thm:jci-unramified-unimodular-uniqueness}`). -/
theorem hermitianIsometric_unramified_unimodular_iff_card_eq [IsLocalRing R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (hR : HasUnitStarTrace R) (hsurj : IsSurjectiveUnitStarNorm R)
    {b₁ : Module.Basis ι₁ R M₁} {b₂ : Module.Basis ι₂ R M₂}
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (hunim₁ : IsUnimodularBasis b₁ B₁) (hunim₂ : IsUnimodularBasis b₂ B₂) :
    HermitianIsometric B₁ B₂ ↔ Fintype.card ι₁ = Fintype.card ι₂ := by
  refine ⟨fun hiso ↦ @card_eq_of_linearEquiv R _ inferInstance ι₁ ι₂ _ _
    (b₁.equivFun.symm.trans (hiso.choose.trans b₂.equivFun)), fun hcard ↦ ?_⟩
  have h₁ := exists_unramified_unimodular_isometric_ones hR hsurj b₁ hunim₁
  have h₂ := exists_unramified_unimodular_isometric_ones hR hsurj b₂ hunim₂
  have hMid : HermitianIsometric (diagHermitian (fun _ : Fin (Fintype.card ι₁) ↦ (1 : R)))
      (diagHermitian (fun _ : Fin (Fintype.card ι₂) ↦ (1 : R))) :=
    ⟨LinearEquiv.funCongrLeft R R (finCongr hcard.symm), fun _ _ ↦ by
      simp only [diagHermitian_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
      exact Fintype.sum_equiv (finCongr hcard.symm) _ _ fun _ ↦ rfl⟩
  exact h₁.trans (hMid.trans h₂.symm)

private lemma isLocalRing_quadraticAlgebra_of_residue_irreducible {R₀ : Type*} [CommRing R₀]
    [IsLocalRing R₀] {a₀ b₀ : R₀}
    (hirr : ∀ r : IsLocalRing.ResidueField R₀,
      r ^ 2 ≠ IsLocalRing.residue R₀ a₀ + IsLocalRing.residue R₀ b₀ * r) :
    IsLocalRing (QuadraticAlgebra R₀ a₀ b₀) := by
  let _ : Nontrivial (QuadraticAlgebra R₀ a₀ b₀) :=
    ⟨⟨0, 1, fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.re h).symm⟩⟩
  have hnonunit (z : QuadraticAlgebra R₀ a₀ b₀) :
      ¬ IsUnit z ↔ IsLocalRing.residue R₀ z.re = 0 ∧ IsLocalRing.residue R₀ z.im = 0 := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
      ← IsLocalRing.residue_eq_zero_iff, QuadraticAlgebra.norm_def]
    simp only [map_sub, map_add, map_mul]
    refine ⟨fun h0 ↦ ?_, fun ⟨hre, him⟩ ↦ by simp [hre, him]⟩
    by_cases him0 : IsLocalRing.residue R₀ z.im = 0
    · simp only [him0, mul_zero, add_zero, sub_zero] at h0
      exact ⟨mul_self_eq_zero.mp h0, him0⟩
    · exfalso
      apply hirr (-(IsLocalRing.residue R₀ z.re) / IsLocalRing.residue R₀ z.im)
      field_simp [him0]
      linear_combination h0
  refine IsLocalRing.of_nonunits_add fun z₁ z₂ hz₁ hz₂ ↦ ?_
  rw [mem_nonunits_iff] at hz₁ hz₂ ⊢
  obtain ⟨hr₁, hi₁⟩ := (hnonunit z₁).mp hz₁
  obtain ⟨hr₂, hi₂⟩ := (hnonunit z₂).mp hz₂
  exact (hnonunit (z₁ + z₂)).mpr ⟨by simp [hr₁, hr₂], by simp [hi₁, hi₂]⟩

private lemma hasUnitStarTrace_quadraticAlgebra_of_residue_irreducible {R₀ : Type*} [CommRing R₀]
    [IsLocalRing R₀] [Finite (IsLocalRing.ResidueField R₀)] {a₀ b₀ : R₀}
    (hirr : ∀ r : IsLocalRing.ResidueField R₀,
      r ^ 2 ≠ IsLocalRing.residue R₀ a₀ + IsLocalRing.residue R₀ b₀ * r) :
    HasUnitStarTrace (QuadraticAlgebra R₀ a₀ b₀) := by
  let k := IsLocalRing.ResidueField R₀
  by_cases h2 : (2 : k) = 0
  · have hb : IsLocalRing.residue R₀ b₀ ≠ 0 := fun hb0 ↦ by
      have hchar2 : ringChar k = 2 := by
        have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
        rcases (Nat.dvd_prime Nat.prime_two).mp
          ((CharP.cast_eq_zero_iff k (ringChar k) 2).mp (by simpa using h2)) with h1 | heq
        · exact absurd h1 hp.ne_one
        · exact heq
      obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hchar2 (IsLocalRing.residue R₀ a₀)
      exact hirr r (by rw [sq, ← hr, hb0, zero_mul, add_zero])
    have hbu : IsUnit b₀ := (IsLocalRing.residue_ne_zero_iff_isUnit b₀).mp hb
    rw [hasUnitStarTrace_def]
    refine ⟨⟨0, 1⟩, ?_⟩
    have htr : StarAlgebra.starTrace (⟨0, 1⟩ : QuadraticAlgebra R₀ a₀ b₀) =
        algebraMap R₀ (QuadraticAlgebra R₀ a₀ b₀) b₀ :=
      QuadraticAlgebra.ext (by simp [StarAlgebra.starTrace_apply])
        (by simp [StarAlgebra.starTrace_apply])
    exact htr ▸ hbu.map (algebraMap R₀ _)
  · have h2r : IsLocalRing.residue R₀ 2 ≠ 0 := by rwa [map_ofNat]
    have h2u : IsUnit (2 : QuadraticAlgebra R₀ a₀ b₀) := by
      rw [← map_ofNat (algebraMap R₀ (QuadraticAlgebra R₀ a₀ b₀)) 2]
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit (2 : R₀)).mp h2r).map (algebraMap R₀ _)
    exact hasUnitStarTrace_of_isUnit_two h2u

/-- **Henselian unramified quadratic unimodular uniqueness**: over any Henselian local ring `R₀`
with finite residue field and residue-irreducible `X^2 - b₀ X - a₀`, every unimodular Hermitian
lattice over `QuadraticAlgebra R₀ a₀ b₀` is isometric to `⟨1, ..., 1⟩`
(`\label{thm:jci-unramified-unimodular-uniqueness}`). -/
theorem exists_henselian_quadraticAlgebra_unimodular_ones {R₀ N : Type*} [CommRing R₀]
    [IsLocalRing R₀] [HenselianRing R₀ (IsLocalRing.maximalIdeal R₀)]
    [Finite (IsLocalRing.ResidueField R₀)] {a₀ b₀ : R₀}
    (hirr : ∀ r : IsLocalRing.ResidueField R₀,
      r ^ 2 ≠ IsLocalRing.residue R₀ a₀ + IsLocalRing.residue R₀ b₀ * r)
    [AddCommGroup N] [Module (QuadraticAlgebra R₀ a₀ b₀) N]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (QuadraticAlgebra R₀ a₀ b₀) N)
    {B : N →ₗ⋆[QuadraticAlgebra R₀ a₀ b₀] N →ₗ[QuadraticAlgebra R₀ a₀ b₀]
      QuadraticAlgebra R₀ a₀ b₀} (hunim : IsUnimodularBasis b B) :
    HermitianIsometric B
      (diagHermitian (fun _ : Fin (Fintype.card ι) ↦ (1 : QuadraticAlgebra R₀ a₀ b₀))) := by
  let _ : IsLocalRing (QuadraticAlgebra R₀ a₀ b₀) :=
    isLocalRing_quadraticAlgebra_of_residue_irreducible hirr
  exact exists_unramified_unimodular_isometric_ones
    (hasUnitStarTrace_quadraticAlgebra_of_residue_irreducible hirr)
    (isSurjectiveUnitStarNorm_quadraticAlgebra_henselian hirr) b hunim

end UnramifiedClassification

end HermitianLattices.JordanComponentInvariants
