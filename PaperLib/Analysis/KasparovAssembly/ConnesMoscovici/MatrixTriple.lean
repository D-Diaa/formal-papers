/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.JloCocycle
public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Algebra.Module.LinearMap.Index

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.Normed.Operator.Compact.Pi

/-!
# Matrix Amplification, Raw JLO Bracket, and Eigenbasis Independence

Implements the finite-matrix reduction and eigenbasis-independence infrastructure for Part 2 of
the Connes–Moscovici local index formula:

* **Matrix amplification**: `matrixBlockOp`, `matrixSpectralRep`, `matrixDirac`,
  `matrixAmplifySpectral`, `evenMatrixAmplify`, and the amplified eigenbasis
  `matrixHilbertBasis` / `matrixEigenval`.
* **Unsmoothed (raw) JLO bracket & matrix-trace identity**: `rawHeatChain`, `rawJloBracket`,
  `rawJloCochain`, `rawTruncatedJloPairing`, and `hasMellinResidue_rawTruncatedJloPairing`,
  connecting the truncated JLO pairing on the amplified triple to `chernConnesPairing φ e`.
* **Eigenbasis independence & commutation**: `hilbertDiag_eq_of_same_dirac`,
  `heatOp_eq_of_same_dirac`, `diracHeat_eq_of_same_dirac`, and commutation/anticommutation of
  functional-calculus diagonal operators with operators commuting/anticommuting with `D`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder Matrix lp

namespace TauCeti
namespace ConnesMoscovici

section MatrixBlockOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Block-matrix continuous linear operator on `PiLp 2 (fun _ : Fin r ↦ H)` from `r × r` blocks. -/
def matrixBlockOp {r : ℕ} (F : Fin r → Fin r → H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin r ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin r ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin r ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin r, (F i j).comp (PiLp.proj 2 (fun _ : Fin r ↦ H) j)

@[simp] theorem matrixBlockOp_apply {r : ℕ} (F : Fin r → Fin r → H →L[ℂ] H)
    (x : PiLp 2 (fun _ : Fin r ↦ H)) (i : Fin r) :
    matrixBlockOp F x i = ∑ j : Fin r, F i j (x j) := by
  change (∑ j : Fin r, (F i j).comp (PiLp.proj 2 (fun _ : Fin r ↦ H) j)) x = _
  simp

theorem matrixBlockOp_mul {r : ℕ} (F G : Fin r → Fin r → H →L[ℂ] H) :
    matrixBlockOp F * matrixBlockOp G =
      matrixBlockOp fun i j ↦ ∑ k : Fin r, F i k * G k j := by
  ext x i
  simp only [mul_apply_eq_comp, matrixBlockOp_apply, sum_apply]
  trans ∑ j : Fin r, ∑ k : Fin r, F i j (G j k (x k))
  · refine Finset.sum_congr rfl fun j _ ↦ by simp [map_sum]
  · rw [Finset.sum_comm]

theorem matrixBlockOp_mul_diag [CompleteSpace H] {r : ℕ}
    (F : Fin r → Fin r → H →L[ℂ] H) (T : H →L[ℂ] H) :
    matrixBlockOp F * PiLp.diagStarAlgHom ℂ H (Fin r) T =
      matrixBlockOp fun i j ↦ F i j * T := by
  ext x i
  simp [mul_apply_eq_comp, matrixBlockOp_apply]

theorem diag_mul_matrixBlockOp [CompleteSpace H] {r : ℕ}
    (T : H →L[ℂ] H) (F : Fin r → Fin r → H →L[ℂ] H) :
    PiLp.diagStarAlgHom ℂ H (Fin r) T * matrixBlockOp F =
      matrixBlockOp fun i j ↦ T * F i j := by
  ext x i
  simp [mul_apply_eq_comp, matrixBlockOp_apply, map_sum]

theorem isCompactOperator_matrixBlockOp {r : ℕ} (F : Fin r → Fin r → H →L[ℂ] H)
    (hF : ∀ i j, IsCompactOperator ⇑(F i j)) :
    IsCompactOperator ⇑(matrixBlockOp F) :=
  (IsCompactOperator.pi fun i ↦ Submodule.sum_mem (compactOperator (RingHom.id ℂ) _ _) fun j _ ↦
    (hF i j).comp_clm (PiLp.proj 2 (fun _ : Fin r ↦ H) j)).clm_comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin r ↦ H)).symm.toContinuousLinearMap

theorem adjoint_matrixBlockOp [CompleteSpace H] {r : ℕ} (F : Fin r → Fin r → H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (matrixBlockOp F) =
      matrixBlockOp fun i j ↦ ContinuousLinearMap.adjoint (F j i) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, matrixBlockOp_apply, inner_sum, sum_inner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    ContinuousLinearMap.adjoint_inner_left (F i j) (y j) (x i)

theorem isCompactOperator_diagStarAlgHom [CompleteSpace H] {r : ℕ} {T : H →L[ℂ] H}
    (hT : IsCompactOperator ⇑T) :
    IsCompactOperator ⇑(PiLp.diagStarAlgHom ℂ H (Fin r) T) := by
  have heq : PiLp.diagStarAlgHom ℂ H (Fin r) T =
      matrixBlockOp fun i j : Fin r ↦ if i = j then T else 0 := by
    ext x i
    rw [matrixBlockOp_apply, PiLp.diagStarAlgHom_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heq]
  refine isCompactOperator_matrixBlockOp _ fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa using hT
  · simp [hij, isCompactOperator_zero]

end MatrixBlockOps

section MatrixAmplification

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Matrix amplification `π^(r) : M_r(A) →⋆ₙₐ B(PiLp 2 (Fin r ↦ H))` of a spectral triple rep. -/
def matrixSpectralRep (S : SpectralTriple A H) (r : ℕ) :
    Matrix (Fin r) (Fin r) A →⋆ₙₐ[ℂ]
      (PiLp 2 (fun _ : Fin r ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin r ↦ H)) where
  toFun X := matrixBlockOp fun i j ↦ S.rep (X i j)
  map_smul' _ _ := by ext x i; simp [Finset.smul_sum]
  map_zero' := by ext x i; simp
  map_add' _ _ := by ext x i; simp [Finset.sum_add_distrib]
  map_mul' X Y := by
    ext x i
    simp only [mul_apply_eq_comp, matrixBlockOp_apply]
    have hL : ∑ j : Fin r, S.rep ((X * Y) i j) (x j) =
        ∑ j : Fin r, ∑ k : Fin r, S.rep (X i k) (S.rep (Y k j) (x j)) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply, map_sum, map_mul, mul_apply_eq_comp]
    rw [hL, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (map_sum (S.rep (X i k)) _ _).symm
  map_star' X := by
    change matrixBlockOp (fun i j ↦ S.rep ((star X) i j)) =
      star (matrixBlockOp fun i j ↦ S.rep (X i j))
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_matrixBlockOp]
    ext x i
    simp [Matrix.star_apply, map_star, ContinuousLinearMap.star_eq_adjoint]

@[simp] theorem matrixSpectralRep_apply (S : SpectralTriple A H) (r : ℕ)
    (X : Matrix (Fin r) (Fin r) A) (x : PiLp 2 (fun _ : Fin r ↦ H)) (i : Fin r) :
    matrixSpectralRep S r X x i = ∑ j : Fin r, S.rep (X i j) (x j) :=
  matrixBlockOp_apply _ x i

omit [CompleteSpace H] in
/-- Extensionality on a Hilbert space via inner products with a Hilbert basis. -/
theorem hilbertBasis_ext {κ : Type*} (b : HilbertBasis κ ℂ H) {x y : H}
    (h : ∀ k : κ, ⟪b k, x⟫_ℂ = ⟪b k, y⟫_ℂ) : x = y :=
  b.repr.injective (lp.ext (funext fun k ↦ by simpa [HilbertBasis.repr_apply_apply] using h k))

/-- Domain of the diagonal matrix Dirac operator `D ⊗ 1_r` on `PiLp 2 (fun _ : Fin r ↦ H)`. -/
@[expose] def matrixDiracDomain (D : H →ₗ.[ℂ] H) (r : ℕ) :
    Submodule ℂ (PiLp 2 (fun _ : Fin r ↦ H)) where
  carrier := {x | ∀ i : Fin r, x i ∈ D.domain}
  zero_mem' _ := D.domain.zero_mem
  add_mem' hx hy i := D.domain.add_mem (hx i) (hy i)
  smul_mem' c _ hx i := D.domain.smul_mem c (hx i)

omit [CompleteSpace H] in
@[simp] theorem mem_matrixDiracDomain_iff (D : H →ₗ.[ℂ] H) (r : ℕ)
    {x : PiLp 2 (fun _ : Fin r ↦ H)} :
    x ∈ matrixDiracDomain D r ↔ ∀ i : Fin r, x i ∈ D.domain := Iff.rfl

/-- Diagonal matrix amplification `D ⊗ 1_r` of an unbounded partial linear operator `D`. -/
@[expose] def matrixDirac (D : H →ₗ.[ℂ] H) (r : ℕ) :
    PiLp 2 (fun _ : Fin r ↦ H) →ₗ.[ℂ] PiLp 2 (fun _ : Fin r ↦ H) where
  domain := matrixDiracDomain D r
  toFun :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin r ↦ D ⟨x.1 i, x.2 i⟩
      map_add' := fun x y ↦ by
        ext i
        exact D.map_add ⟨x.1 i, x.2 i⟩ ⟨y.1 i, y.2 i⟩
      map_smul' := fun c x ↦ by
        ext i
        exact D.map_smul c ⟨x.1 i, x.2 i⟩ }

omit [CompleteSpace H] in
@[simp] theorem matrixDirac_domain (D : H →ₗ.[ℂ] H) (r : ℕ) :
    (matrixDirac D r).domain = matrixDiracDomain D r := rfl

omit [CompleteSpace H] in
@[simp] theorem matrixDirac_apply (D : H →ₗ.[ℂ] H) (r : ℕ)
    (x : (matrixDirac D r).domain) (i : Fin r) :
    matrixDirac D r x i = D ⟨x.1 i, x.2 i⟩ := rfl

omit [CompleteSpace H] in
theorem dense_matrixDirac_domain {D : H →ₗ.[ℂ] H} (hd : Dense (D.domain : Set H)) (r : ℕ) :
    Dense ((matrixDirac D r).domain : Set (PiLp 2 (fun _ : Fin r ↦ H))) := by
  have hpi : Dense (Set.pi Set.univ (fun _ : Fin r ↦ (D.domain : Set H))) :=
    dense_pi Set.univ fun _ _ ↦ hd
  have himg := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin r ↦ H)).symm.toHomeomorph
    |>.isDenseEmbedding.dense_image.mpr hpi
  refine himg.mono ?_
  rintro _ ⟨v, hv, rfl⟩
  intro i
  exact hv i (Set.mem_univ i)

theorem isSelfAdjoint_matrixDirac {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (r : ℕ) :
    IsSelfAdjoint (matrixDirac D r) := by
  set Dr := matrixDirac D r
  have hdense : Dense (Dr.domain : Set (PiLp 2 (fun _ : Fin r ↦ H))) :=
    dense_matrixDirac_domain hD.dense_domain r
  have hsym : Dr.IsFormalAdjoint Dr := fun x y ↦ by
    simp only [PiLp.inner_apply, Dr, matrixDirac_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      hD.isFormalAdjoint ⟨x.1 i, x.2 i⟩ ⟨y.1 i, y.2 i⟩
  have hsub : ∀ y : PiLp 2 (fun _ : Fin r ↦ H),
      y ∈ (_root_.LinearPMap.adjoint Dr).domain → y ∈ Dr.domain := by
    intro y hy i
    rw [_root_.LinearPMap.mem_adjoint_domain_iff] at hy
    have hcont : Continuous ((innerₛₗ ℂ (y i)).comp D.toFun) := by
      let emb : D.domain →L[ℂ] Dr.domain :=
        LinearMap.mkContinuous
          { toFun := fun u ↦ ⟨(PiLp.single 2 i (u : H) : PiLp 2 (fun _ : Fin r ↦ H)), fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji, D.domain.zero_mem]⟩
            map_add' := fun u v ↦ Subtype.ext (by ext j; by_cases hji : j = i <;> simp [hji])
            map_smul' := fun c u ↦ Subtype.ext (by ext j; by_cases hji : j = i <;> simp [hji]) }
          1 fun u ↦ by
            rw [one_mul]
            change ‖(PiLp.single 2 i (u : H) : PiLp 2 (fun _ : Fin r ↦ H))‖ ≤ ‖(u : H)‖
            simp [PiLp.norm_single]
      have hcomp := hy.comp emb.continuous
      convert hcomp using 1
      funext u
      simp only [Function.comp_apply, LinearMap.comp_apply, LinearPMap.toFun_eq_coe,
        innerₛₗ_apply_apply, PiLp.inner_apply, Dr, matrixDirac_apply]
      rw [Finset.sum_eq_single i]
      · have hu' : (⟨(emb u).1 i, (emb u).2 i⟩ : D.domain) = u := Subtype.ext (by simp [emb])
        rw [hu']
      · intro j _ hji
        have h0 : (⟨(emb u).1 j, (emb u).2 j⟩ : D.domain) = 0 := Subtype.ext (by simp [emb, hji])
        rw [h0, D.map_zero, inner_zero_right]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hmem : y i ∈ (_root_.LinearPMap.adjoint D).domain :=
      (_root_.LinearPMap.mem_adjoint_domain_iff (T := D) (y i)).mpr hcont
    rwa [_root_.LinearPMap.isSelfAdjoint_def.mp hD] at hmem
  have hle : Dr ≤ _root_.LinearPMap.adjoint Dr :=
    _root_.LinearPMap.IsFormalAdjoint.le_adjoint (T := Dr) (S := Dr) hdense hsym
  have hdomeq : Dr.domain = (_root_.LinearPMap.adjoint Dr).domain := le_antisymm hle.1 hsub
  rw [_root_.LinearPMap.isSelfAdjoint_def]
  exact (_root_.LinearPMap.eq_of_le_of_domain_eq hle hdomeq).symm

theorem isResolventAt_matrixDirac {D : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ D.resolventSet) (r : ℕ) :
    (matrixDirac D r).IsResolventAt z (PiLp.diagStarAlgHom ℂ H (Fin r) (D.resolvent z)) := by
  have hmem : ∀ x : PiLp 2 (fun _ : Fin r ↦ H),
      PiLp.diagStarAlgHom ℂ H (Fin r) (D.resolvent z) x ∈ (matrixDirac D r).domain := fun x i ↦ by
    rw [PiLp.diagStarAlgHom_apply]
    exact D.resolvent_mem_domain hz (x i)
  refine ⟨hmem, fun x ↦ ?_, fun x ↦ ?_⟩
  · ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, matrixDirac_apply]
    have hsub : (⟨(PiLp.diagStarAlgHom ℂ H (Fin r) (D.resolvent z) x) i, hmem x i⟩ : D.domain) =
        ⟨D.resolvent z (x i), D.resolvent_mem_domain hz (x i)⟩ :=
      Subtype.ext (PiLp.diagStarAlgHom_apply _ _ _)
    rw [hsub, PiLp.diagStarAlgHom_apply]
    exact D.smul_sub_apply_resolvent hz (x i)
  · ext i
    rw [PiLp.diagStarAlgHom_apply]
    exact D.resolvent_smul_sub_apply hz ⟨x.1 i, x.2 i⟩

theorem resolvent_matrixDirac {D : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ D.resolventSet) (r : ℕ) :
    (matrixDirac D r).resolvent z = PiLp.diagStarAlgHom ℂ H (Fin r) (D.resolvent z) :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_matrixDirac hz r)

theorem hasCompactResolvent_matrixDirac {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hc : D.HasCompactResolvent) (r : ℕ) : (matrixDirac D r).HasCompactResolvent := by
  rw [(isSelfAdjoint_matrixDirac hD r).hasCompactResolvent_iff_isCompactOperator_resolvent
    (z := I) (by simp), resolvent_matrixDirac hD.I_mem_resolventSet r]
  exact isCompactOperator_diagStarAlgHom (hc.isCompactOperator_resolvent hD.I_mem_resolventSet)

theorem isOperatorLipschitz_matrixSpectralRep (S : SpectralTriple A H) (r : ℕ)
    (X : Matrix (Fin r) (Fin r) A) :
    (matrixDirac S.dirac r).IsOperatorLipschitz (matrixSpectralRep S r X) := by
  let K : PiLp 2 (fun _ : Fin r ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin r ↦ H) :=
    matrixBlockOp fun i j ↦ S.commutator (X i j)
  have hdom : ∀ x : (matrixDirac S.dirac r).domain,
      matrixSpectralRep S r X x ∈ (matrixDirac S.dirac r).domain := fun x i ↦ by
    rw [matrixSpectralRep_apply]
    exact Submodule.sum_mem _ fun j _ ↦ S.rep_mem_domain (X i j) ⟨x.1 j, x.2 j⟩
  refine ⟨hdom, ‖K‖, norm_nonneg K, fun x ↦ ?_⟩
  have heq : matrixDirac S.dirac r ⟨matrixSpectralRep S r X x, hdom x⟩ -
      matrixSpectralRep S r X (matrixDirac S.dirac r x) = K (x : PiLp 2 (fun _ : Fin r ↦ H)) := by
    ext i
    have hsum_dom : (⟨(matrixSpectralRep S r X x) i, hdom x i⟩ : S.dirac.domain) =
        ∑ j : Fin r, (⟨S.rep (X i j) (x.1 j), S.rep_mem_domain (X i j) ⟨x.1 j, x.2 j⟩⟩ :
          S.dirac.domain) := Subtype.ext (by simp [matrixSpectralRep_apply])
    have hdir : S.dirac (∑ j : Fin r,
        (⟨S.rep (X i j) (x.1 j), S.rep_mem_domain (X i j) ⟨x.1 j, x.2 j⟩⟩ : S.dirac.domain)) =
        ∑ j : Fin r, S.dirac ⟨S.rep (X i j) (x.1 j), S.rep_mem_domain (X i j) ⟨x.1 j, x.2 j⟩⟩ :=
      map_sum S.dirac.toFun _ _
    rw [PiLp.sub_apply, matrixDirac_apply, hsum_dom, hdir, matrixSpectralRep_apply]
    dsimp only [K]
    rw [matrixBlockOp_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦
      (S.apply_commutator_domain (X i j) ⟨x.1 j, x.2 j⟩).symm
  rw [heq]
  exact K.le_opNorm _

/-- Matrix amplification of a spectral triple `S` to `M_r(A)` acting on `PiLp 2 (Fin r ↦ H)`. -/
def matrixAmplifySpectral (S : SpectralTriple A H) (r : ℕ) :
    SpectralTriple (Matrix (Fin r) (Fin r) A) (PiLp 2 (fun _ : Fin r ↦ H)) where
  rep := matrixSpectralRep S r
  dirac := matrixDirac S.dirac r
  isSelfAdjoint_dirac := isSelfAdjoint_matrixDirac S.isSelfAdjoint_dirac r
  isOperatorLipschitz_rep := isOperatorLipschitz_matrixSpectralRep S r
  isCompactOperator_rep_mul_resolvent X {z} hz := by
    have hzD := S.isSelfAdjoint_dirac.mem_resolventSet_of_im_ne_zero (z := z) hz
    rw [resolvent_matrixDirac hzD r]
    change IsCompactOperator ⇑(matrixBlockOp (fun i j ↦ S.rep (X i j)) *
      PiLp.diagStarAlgHom ℂ H (Fin r) (S.dirac.resolvent z))
    rw [matrixBlockOp_mul_diag]
    exact isCompactOperator_matrixBlockOp _ fun i j ↦
      S.isCompactOperator_rep_mul_resolvent (X i j) hz

@[simp] theorem matrixAmplifySpectral_rep (S : SpectralTriple A H) (r : ℕ) :
    (matrixAmplifySpectral S r).rep = matrixSpectralRep S r := by
  rw [matrixAmplifySpectral]

@[simp] theorem matrixAmplifySpectral_dirac (S : SpectralTriple A H) (r : ℕ) :
    (matrixAmplifySpectral S r).dirac = matrixDirac S.dirac r := by
  rw [matrixAmplifySpectral]

theorem matrixAmplifySpectral_commutator (S : SpectralTriple A H) (r : ℕ)
    (X : Matrix (Fin r) (Fin r) A) :
    (matrixAmplifySpectral S r).commutator X = matrixBlockOp fun i j ↦ S.commutator (X i j) := by
  rw [SpectralTriple.commutator_def]
  refine LinearPMap.commutatorCLM_unique _ _ _ fun x ↦ ?_
  ext i
  symm
  have hdom : ∀ j : Fin r, S.rep (X i j) (x.1 j) ∈ S.dirac.domain := fun j ↦
    S.rep_mem_domain (X i j) ⟨x.1 j, x.2 j⟩
  have hmem_x : (matrixSpectralRep S r X x) i ∈ S.dirac.domain :=
    ((matrixAmplifySpectral S r).isOperatorLipschitz_rep X).map_mem_domain x i
  have hsum_dom : (⟨(matrixSpectralRep S r X x) i, hmem_x⟩ : S.dirac.domain) =
      ∑ j : Fin r, (⟨S.rep (X i j) (x.1 j), hdom j⟩ : S.dirac.domain) :=
    Subtype.ext (by simp [matrixSpectralRep_apply])
  simp only [PiLp.sub_apply, matrixAmplifySpectral_rep, matrixSpectralRep_apply,
    matrixBlockOp_apply]
  have hd1 : (matrixAmplifySpectral S r).dirac
        ⟨matrixSpectralRep S r X x,
          ((matrixAmplifySpectral S r).isOperatorLipschitz_rep X).map_mem_domain x⟩ i =
      S.dirac ⟨(matrixSpectralRep S r X x) i, hmem_x⟩ := rfl
  have hd2 : ∀ j : Fin r, (matrixAmplifySpectral S r).dirac x j = S.dirac ⟨x.1 j, x.2 j⟩ :=
    fun _ ↦ rfl
  have hdir : S.dirac (∑ j : Fin r, (⟨S.rep (X i j) (x.1 j), hdom j⟩ : S.dirac.domain)) =
      ∑ j : Fin r, S.dirac ⟨S.rep (X i j) (x.1 j), hdom j⟩ :=
    map_sum S.dirac.toFun _ _
  rw [hd1, hsum_dom, hdir, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hd2 j]
  exact (S.apply_commutator_domain (X i j) ⟨x.1 j, x.2 j⟩).symm

/-- Matrix amplification of an even spectral triple `E` to `M_r(A)` on `PiLp 2 (Fin r ↦ H)`. -/
def evenMatrixAmplify (E : EvenSpectralTriple A H) (r : ℕ) :
    EvenSpectralTriple (Matrix (Fin r) (Fin r) A) (PiLp 2 (fun _ : Fin r ↦ H)) where
  toSpectralTriple := matrixAmplifySpectral E.toSpectralTriple r
  grading := PiLp.diagStarAlgHom ℂ H (Fin r) E.grading
  isSelfAdjoint_grading := E.isSelfAdjoint_grading.map (PiLp.diagStarAlgHom ℂ H (Fin r))
  grading_mul_grading := by rw [← map_mul, E.grading_mul_grading, map_one]
  commute_grading_rep X := by
    ext x i
    simp only [matrixAmplifySpectral_rep, mul_apply_eq_comp, PiLp.diagStarAlgHom_apply,
      matrixSpectralRep_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      DFunLike.congr_fun (E.commute_grading_rep (X i j)).eq (x j)
  grading_mem_domain x i := by
    rw [PiLp.diagStarAlgHom_apply]
    exact E.grading_mem_domain ⟨x.1 i, x.2 i⟩
  dirac_grading x := by
    ext i
    have hsub : (⟨(PiLp.diagStarAlgHom ℂ H (Fin r) E.grading x) i,
        by rw [PiLp.diagStarAlgHom_apply]; exact E.grading_mem_domain ⟨x.1 i, x.2 i⟩⟩ :
          E.dirac.domain) = ⟨E.grading (x.1 i), E.grading_mem_domain ⟨x.1 i, x.2 i⟩⟩ :=
      Subtype.ext (PiLp.diagStarAlgHom_apply _ _ _)
    change E.dirac ⟨(PiLp.diagStarAlgHom ℂ H (Fin r) E.grading x) i, _⟩ =
      -(PiLp.diagStarAlgHom ℂ H (Fin r) E.grading (matrixDirac E.dirac r x)) i
    rw [hsub, PiLp.diagStarAlgHom_apply]
    exact E.dirac_grading ⟨x.1 i, x.2 i⟩

@[simp] theorem evenMatrixAmplify_toSpectralTriple (E : EvenSpectralTriple A H) (r : ℕ) :
    (evenMatrixAmplify E r).toSpectralTriple = matrixAmplifySpectral E.toSpectralTriple r := by
  rw [evenMatrixAmplify]

@[simp] theorem evenMatrixAmplify_grading (E : EvenSpectralTriple A H) (r : ℕ) :
    (evenMatrixAmplify E r).grading = PiLp.diagStarAlgHom ℂ H (Fin r) E.grading := by
  rw [evenMatrixAmplify]

omit [CompleteSpace H] in
theorem matrixHilbertBasis_orthonormal {κ : Type*} (b : HilbertBasis κ ℂ H) (r : ℕ) :
    Orthonormal ℂ (fun p : κ × Fin r ↦
      (PiLp.single 2 p.2 (b p.1) : PiLp 2 (fun _ : Fin r ↦ H))) := by
  refine ⟨fun p ↦ by simp [PiLp.norm_single, b.orthonormal.1], fun p q hpq ↦ ?_⟩
  dsimp only
  rw [PiLp.inner_apply]
  by_cases h2 : p.2 = q.2
  · have h1 : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h h2)
    rw [Finset.sum_eq_single p.2]
    · simp only [PiLp.single_apply, ite_true, h2]
      exact b.orthonormal.2 h1
    · intro j _ hjp; simp [hjp]
    · intro hp; exact absurd (Finset.mem_univ p.2) hp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjp : j = p.2
    · subst hjp; simp [h2]
    · simp [hjp]

omit [CompleteSpace H] in
theorem matrixHilbertBasis_span_orth {κ : Type*} (b : HilbertBasis κ ℂ H) (r : ℕ) :
    (Submodule.span ℂ (Set.range fun p : κ × Fin r ↦
      (PiLp.single 2 p.2 (b p.1) : PiLp 2 (fun _ : Fin r ↦ H))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext j
  refine hilbertBasis_ext b fun k ↦ ?_
  have hmem : (PiLp.single 2 j (b k) : PiLp 2 (fun _ : Fin r ↦ H)) ∈
      Submodule.span ℂ (Set.range fun p : κ × Fin r ↦
        (PiLp.single 2 p.2 (b p.1) : PiLp 2 (fun _ : Fin r ↦ H))) :=
    Submodule.subset_span ⟨(k, j), rfl⟩
  have h0 := (Submodule.mem_orthogonal _ x).mp hx _ hmem
  rw [PiLp.inner_apply, Finset.sum_eq_single j] at h0
  · simpa using h0
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Amplified orthonormal Hilbert basis `{e_j ⊗ b_k}` of `PiLp 2 (fun _ : Fin r ↦ H)`. -/
def matrixHilbertBasis {κ : Type*} (b : HilbertBasis κ ℂ H) (r : ℕ) :
    HilbertBasis (κ × Fin r) ℂ (PiLp 2 (fun _ : Fin r ↦ H)) :=
  HilbertBasis.mkOfOrthogonalEqBot (matrixHilbertBasis_orthonormal b r)
    (matrixHilbertBasis_span_orth b r)

@[simp] theorem matrixHilbertBasis_apply {κ : Type*} (b : HilbertBasis κ ℂ H) (r : ℕ)
    (p : κ × Fin r) :
    matrixHilbertBasis b r p = (PiLp.single 2 p.2 (b p.1) : PiLp 2 (fun _ : Fin r ↦ H)) := by
  simp [matrixHilbertBasis]

/-- Amplified eigenvalues `lam^(r)(k, j) = lam k`. -/
def matrixEigenval {κ : Type*} (lam : κ → ℝ) (r : ℕ) : κ × Fin r → ℝ := fun p ↦ lam p.1

@[simp] theorem matrixEigenval_apply {κ : Type*} (lam : κ → ℝ) (r : ℕ) (p : κ × Fin r) :
    matrixEigenval lam r p = lam p.1 := by
  rw [matrixEigenval]

theorem matrixHilbertBasis_eigenvector {κ : Type*} {D : H →ₗ.[ℂ] H}
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k) (r : ℕ) :
    ∀ p : κ × Fin r, ∃ hp : matrixHilbertBasis b r p ∈ (matrixDirac D r).domain,
      matrixDirac D r ⟨matrixHilbertBasis b r p, hp⟩ =
        (matrixEigenval lam r p : ℂ) • matrixHilbertBasis b r p := by
  intro ⟨k, j⟩
  obtain ⟨hk, hek⟩ := heig k
  have hp : matrixHilbertBasis b r (k, j) ∈ (matrixDirac D r).domain := fun i ↦ by
    rw [matrixHilbertBasis_apply]
    by_cases hij : i = j
    · subst hij; simpa using hk
    · simp [hij, D.domain.zero_mem]
  refine ⟨hp, ?_⟩
  ext i
  rw [matrixDirac_apply, PiLp.smul_apply, matrixEigenval_apply]
  by_cases hij : i = j
  · subst hij
    have hsub : (⟨(matrixHilbertBasis b r (k, i)) i, hp i⟩ : D.domain) = ⟨b k, hk⟩ :=
      Subtype.ext (by simp)
    rw [hsub, hek, matrixHilbertBasis_apply]; simp
  · have hsub : (⟨(matrixHilbertBasis b r (k, j)) i, hp i⟩ : D.domain) = 0 :=
      Subtype.ext (by simp [hij])
    rw [hsub, D.map_zero, matrixHilbertBasis_apply]; simp [hij]

theorem matrixEigenval_finite_zero {κ : Type*} {lam : κ → ℝ}
    (hfin : {k : κ | lam k = 0}.Finite) (r : ℕ) :
    {p : κ × Fin r | matrixEigenval lam r p = 0}.Finite :=
  (hfin.prod Set.finite_univ).subset fun _ hp ↦ ⟨by simpa [matrixEigenval_apply] using hp, trivial⟩

theorem matrixEigenval_summable {κ : Type*} {lam : κ → ℝ} {s : ℝ}
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s))) (r : ℕ) :
    Summable (fun p : κ × Fin r ↦
      if matrixEigenval lam r p = 0 then (0 : ℝ) else |matrixEigenval lam r p| ^ (-s)) := by
  have hprod : Summable (fun p : κ × Fin r ↦
      (if lam p.1 = 0 then (0 : ℝ) else |lam p.1| ^ (-s)) * (1 : ℝ)) :=
    Summable.mul_of_nonneg hsumm (hasSum_fintype _).summable
      (fun k ↦ by dsimp only; split_ifs <;> positivity) (fun _ ↦ zero_le_one)
  simpa [matrixEigenval_apply] using hprod

theorem heatOp_matrixHilbertBasis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    heatOp (matrixHilbertBasis b r) (matrixEigenval lam r) t =
      PiLp.diagStarAlgHom ℂ H (Fin r) (heatOp b lam t) := by
  refine ext_on_hilbertBasis (matrixHilbertBasis b r) fun ⟨k, j⟩ ↦ ?_
  rw [heatOp_apply_basis _ _ ht (k, j), matrixHilbertBasis_apply, matrixEigenval_apply,
    PiLp.diagStarAlgHom_apply_single, heatOp_apply_basis b lam ht k]
  ext l
  by_cases hl : l = j <;> simp [hl]

theorem isTraceClass_matrixBlockOp {r : ℕ} {F : Fin r → Fin r → H →L[ℂ] H}
    (hF : ∀ i j, IsTraceClass (F i j)) :
    IsTraceClass (matrixBlockOp F) := by
  let emb (i : Fin r) : H →L[ℂ] PiLp 2 (fun _ : Fin r ↦ H) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin r ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ (fun _ : Fin r ↦ H) i
  let proj (j : Fin r) : PiLp 2 (fun _ : Fin r ↦ H) →L[ℂ] H :=
    PiLp.proj 2 (fun _ : Fin r ↦ H) j
  have hdec : matrixBlockOp F =
      ∑ i : Fin r, ∑ j : Fin r, emb i ∘L F i j ∘L proj j := by
    ext x k
    symm
    change proj k ((∑ i : Fin r, ∑ j : Fin r, emb i ∘L F i j ∘L proj j) x) = _
    simp only [sum_apply, map_sum, ContinuousLinearMap.comp_apply, emb, proj, PiLp.proj_apply,
      matrixBlockOp_apply]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ContinuousLinearMap.single_apply]
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [ContinuousLinearMap.single_apply, Ne.symm hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hdec]
  refine isTraceClass_sum _ fun i _ ↦ isTraceClass_sum _ fun j _ ↦ ?_
  rw [isTraceClass_iff_nuclearENorm_ne_top]
  have hle := nuclearENorm_comp_comp_le (emb i) (F i j) (proj j)
  have hne : ‖emb i‖ₑ * (F i j).nuclearENorm * ‖proj j‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top eNorm_ne_top (isTraceClass_nuclearENorm_ne_top (hF i j))) eNorm_ne_top
  exact ne_top_of_le_ne_top hne hle

theorem hilbertTrace_matrixBlockOp {κ : Type*} (b : HilbertBasis κ ℂ H) (r : ℕ)
    {F : Fin r → Fin r → H →L[ℂ] H} (hF : ∀ i j, IsTraceClass (F i j)) :
    hilbertTrace (matrixBlockOp F) = ∑ i : Fin r, hilbertTrace (F i i) := by
  have htr : IsTraceClass (matrixBlockOp F) := isTraceClass_matrixBlockOp hF
  rw [← operatorTraceOn_eq_hilbertTrace htr (matrixHilbertBasis b r), operatorTraceOn_def]
  have hterm : ∀ p : κ × Fin r,
      ⟪matrixHilbertBasis b r p, matrixBlockOp F (matrixHilbertBasis b r p)⟫_ℂ =
        ⟪b p.1, F p.2 p.2 (b p.1)⟫_ℂ := fun ⟨k, j⟩ ↦ by
    rw [matrixHilbertBasis_apply, PiLp.inner_apply, Finset.sum_eq_single j]
    · simp only [PiLp.single_apply, ite_true, matrixBlockOp_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i _ hij; simp [PiLp.single_apply, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hterm]
  have hsumm := isTraceClass_summable_inner htr (matrixHilbertBasis b r)
  simp_rw [hterm] at hsumm
  rw [hsumm.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  simp_rw [tsum_fintype]
  rw [Summable.tsum_finsetSum (fun j _ ↦ isTraceClass_summable_inner (hF j j) b)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← operatorTraceOn_def, operatorTraceOn_eq_hilbertTrace (hF j j) b]

end MatrixAmplification

section RawJloBracket

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unsmoothed heat chain `X₀ e^{-u₀ D²} X₁ e^{-u₁ D²} ⋯ Xₘ e^{-uₘ D²}` requiring NO smoothness. -/
def rawHeatChain {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → (H →L[ℂ] H)) → (Fin (m + 1) → ℝ) → (H →L[ℂ] H)
  | 0, X, u => X 0 * heatOp b lam (u 0)
  | m + 1, X, u =>
      rawHeatChain b lam (fun i : Fin (m + 1) ↦ X i.castSucc) (fun i ↦ u i.castSucc) *
        (X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1))))

@[simp] theorem rawHeatChain_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (X : Fin 1 → (H →L[ℂ] H)) (u : Fin 1 → ℝ) :
    rawHeatChain b lam X u = X 0 * heatOp b lam (u 0) := by
  rw [rawHeatChain]

theorem rawHeatChain_succ {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) :
    rawHeatChain b lam X u =
      rawHeatChain b lam (fun i : Fin (m + 1) ↦ X i.castSucc) (fun i ↦ u i.castSucc) *
        (X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))) := by
  rw [rawHeatChain]

/-- Head-tail decomposition of `rawHeatChain`. -/
theorem rawHeatChain_eq_head_mul_tail {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ),
      rawHeatChain b lam X u =
        (X 0 * heatOp b lam (u 0)) *
          rawHeatChain b lam (fun i : Fin (m + 1) ↦ X i.succ) (fun i ↦ u i.succ)
  | 0, X, u => by
      rw [rawHeatChain_succ, rawHeatChain_zero, rawHeatChain_zero]; rfl
  | m + 1, X, u => by
      rw [rawHeatChain_succ, rawHeatChain_eq_head_mul_tail b lam (fun i ↦ X i.castSucc)
        (fun i ↦ u i.castSucc), rawHeatChain_succ, mul_assoc]; rfl

theorem rawHeatChain_eq_powHeatChain_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) :
    rawHeatChain b lam X u = powHeatChain b lam X 0 u := by
  induction m with
  | zero =>
      rw [rawHeatChain_zero, powHeatChain_succ, powHeatChain_zero, mul_one, Pi.zero_apply,
        powHeatFactor_zero]
  | succ m ih =>
      rw [rawHeatChain_eq_head_mul_tail, powHeatChain_succ, Pi.zero_apply, powHeatFactor_zero]
      exact congrArg _ (ih (fun i ↦ X i.succ) (fun i ↦ u i.succ))

theorem isTraceClass_rawHeatChain {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {u : Fin (m + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hsum : 0 < ∑ i, u i) :
    IsTraceClass (rawHeatChain b lam X u) := by
  induction m with
  | zero =>
      have hu0 : 0 < u 0 := by simpa using hsum
      exact isTraceClass_mul_left (X 0) (isTraceClass_heatOp b lam hfin hs hsumm hu0)
  | succ m ih =>
      rw [rawHeatChain_succ]
      rw [Fin.sum_univ_castSucc] at hsum
      by_cases hlast : 0 < u (Fin.last (m + 1))
      · exact isTraceClass_mul_left _ (isTraceClass_mul_left _
          (isTraceClass_heatOp b lam hfin hs hsumm hlast))
      · have hle : u (Fin.last (m + 1)) = 0 := le_antisymm (not_lt.mp hlast) (hu _)
        have hsum' : 0 < ∑ i : Fin (m + 1), u i.castSucc := by linarith
        exact isTraceClass_mul_right
          (ih (fun i ↦ X i.castSucc) (fun i ↦ hu i.castSucc) hsum') _

theorem norm_rawHeatChain_le {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {u : Fin (m + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ‖rawHeatChain b lam X u‖ ≤ ∏ i : Fin (m + 1), ‖X i‖ := by
  induction m with
  | zero =>
      rw [rawHeatChain_zero, Fin.prod_univ_one]
      exact (norm_mul_le _ _).trans (by
        simpa using mul_le_mul_of_nonneg_left (norm_heatOp_le_one b lam (u 0)) (norm_nonneg _))
  | succ m ih =>
      rw [rawHeatChain_succ, Fin.prod_univ_castSucc]
      have h1 := ih (fun i ↦ X i.castSucc) (fun i ↦ hu i.castSucc)
      have h2 : ‖X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))‖ ≤
          ‖X (Fin.last (m + 1))‖ :=
        (norm_mul_le _ _).trans (by
          simpa using mul_le_mul_of_nonneg_left
            (norm_heatOp_le_one b lam (u (Fin.last (m + 1)))) (norm_nonneg _))
      exact (norm_mul_le _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- Unsmoothed JLO bracket `⟨X₀, …, Xₘ⟩_t` for ANY bounded operators `X : Fin (m+1) → B(H)`. -/
def rawJloBracket {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (t : ℝ) : ℂ :=
  simplexIntegral m (fun σ ↦ hilbertTrace (rawHeatChain b lam X (fun i ↦ t * σ i))) 1

theorem rawJloBracket_def {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (t : ℝ) :
    rawJloBracket b lam X t =
      simplexIntegral m (fun σ ↦ hilbertTrace (rawHeatChain b lam X (fun i ↦ t * σ i))) 1 := by
  rw [rawJloBracket]

/-- Unsmoothed even JLO cochain for ANY even spectral triple `E` and eigenbasis `(b, lam)`. -/
def rawJloCochain {A : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A] {κ : Type*}
    (E : EvenSpectralTriple A H) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (t : ℝ)
    (q : ℕ) (a : Fin (2 * q + 1) → A) : ℂ :=
  (t : ℂ) ^ q *
    rawJloBracket b lam
      (Fin.cons (E.grading * E.rep (a 0))
        (fun i : Fin (2 * q) ↦ E.toSpectralTriple.commutator (a i.succ))) t

/-- Block-matrix expansion of `rawHeatChain` on `PiLp 2 (Fin r ↦ H)`. -/
private lemma rawHeatChain_matrixBlockOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (r : ℕ) : ∀ {m : ℕ} (F : Fin (m + 1) → Fin r → Fin r → H →L[ℂ] H)
    {u : Fin (m + 1) → ℝ}, (∀ i, 0 ≤ u i) →
    rawHeatChain (matrixHilbertBasis b r) (matrixEigenval lam r)
      (fun l ↦ matrixBlockOp (F l)) u =
    matrixBlockOp fun i j ↦
      ∑ idx : Fin m → Fin r,
        rawHeatChain b lam
          (fun l : Fin (m + 1) ↦
            F l (Fin.cases i idx l) (Fin.lastCases j idx l)) u
  | 0, F, u, hu => by
      rw [rawHeatChain_zero, heatOp_matrixHilbertBasis b lam r (hu 0), matrixBlockOp_mul_diag]
      congr 1; funext i j
      have huniq : Unique (Fin 0 → Fin r) := inferInstance
      rw [Fintype.sum_unique, rawHeatChain_zero]
      rw [show Fin.cases i default (0 : Fin 1) = i from rfl,
        show Fin.lastCases j default (0 : Fin 1) = j from rfl]
  | m + 1, F, u, hu => by
      rw [rawHeatChain_succ, heatOp_matrixHilbertBasis b lam r (hu (Fin.last (m + 1))),
        matrixBlockOp_mul_diag,
        rawHeatChain_matrixBlockOp b lam r (fun l : Fin (m + 1) ↦ F l.castSucc)
          (fun l ↦ hu l.castSucc),
        matrixBlockOp_mul]
      congr 1; funext i j
      let e : (Fin (m + 1) → Fin r) ≃ (Fin m → Fin r) × Fin r :=
        { toFun := fun idx ↦ (fun l ↦ idx l.castSucc, idx (Fin.last m))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun idx ↦ by
            ext l; refine Fin.lastCases ?_ ?_ l <;> simp [Fin.snoc]
          right_inv := fun ⟨f, a⟩ ↦
            Prod.ext (by ext l; simp [Fin.snoc]) (by simp [Fin.snoc]) }
      symm
      rw [Fintype.sum_equiv e _ (fun p : (Fin m → Fin r) × Fin r ↦
        rawHeatChain b lam (fun l ↦ F l.castSucc (Fin.cases i p.1 l) (Fin.lastCases p.2 p.1 l))
          (fun l ↦ u l.castSucc) *
          (F (Fin.last (m + 1)) p.2 j * heatOp b lam (u (Fin.last (m + 1)))))]
      · rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
      · intro idx
        rw [rawHeatChain_succ]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine congrArg (fun Y ↦ rawHeatChain b lam Y _) (funext fun l ↦ ?_)
          refine congrArg₂ (F l.castSucc) ?_ ?_
          · cases l using Fin.cases with
            | zero => simp [e]
            | succ l' => change Fin.cases i idx l'.castSucc.succ = idx l'.castSucc; simp
          · refine Fin.lastCases ?_ ?_ l
            · simp [e]
            · intro l'; simp [e]
        · refine congrArg (· * _) (congrArg₂ (F (Fin.last (m + 1))) ?_ ?_)
          · have hlast : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := by ext; simp
            rw [hlast, Fin.cases_succ]; rfl
          · simp

/-- Strong continuity of `u ↦ rawHeatChain b lam X u v` on `{u | ∀ i, 0 ≤ u i}`. -/
theorem continuousOn_rawHeatChain_apply {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (v : H),
      ContinuousOn (fun u : Fin (m + 1) → ℝ ↦ rawHeatChain b lam X u v) {u | ∀ i, 0 ≤ u i}
  | 0, X, v => by
      have hc : ContinuousOn (fun u : Fin 1 → ℝ ↦ heatOp b lam (u 0) v) {u | ∀ i, 0 ≤ u i} :=
        (continuousOn_heatOp_apply b lam v).comp (continuous_apply 0).continuousOn
          fun u hu ↦ Set.mem_Ici.mpr (hu 0)
      exact ((X 0).continuous.comp_continuousOn hc).congr fun u _ ↦ by
        simp [rawHeatChain_zero, mul_apply_eq_comp]
  | m + 1, X, v => by
      have hL_bd : ∀ u ∈ {u : Fin (m + 2) → ℝ | ∀ i, 0 ≤ u i},
          ‖rawHeatChain b lam (fun i : Fin (m + 1) ↦ X i.castSucc) (fun i ↦ u i.castSucc)‖ ≤
            ∏ i : Fin (m + 1), ‖X i.castSucc‖ := fun u hu ↦
        norm_rawHeatChain_le b lam _ (fun i ↦ hu i.castSucc)
      have hL_cont : ∀ w : H, ContinuousOn
          (fun u : Fin (m + 2) → ℝ ↦
            rawHeatChain b lam (fun i : Fin (m + 1) ↦ X i.castSucc) (fun i ↦ u i.castSucc) w)
          {u | ∀ i, 0 ≤ u i} := fun w ↦
        (continuousOn_rawHeatChain_apply b lam (fun i ↦ X i.castSucc) w).comp
          (continuous_pi fun i ↦ continuous_apply i.castSucc).continuousOn
          fun u hu i ↦ hu i.castSucc
      have hR_cont : ∀ w : H, ContinuousOn
          (fun u : Fin (m + 2) → ℝ ↦
            (X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))) w)
          {u | ∀ i, 0 ≤ u i} := fun w ↦ by
        have hc : ContinuousOn (fun u : Fin (m + 2) → ℝ ↦ heatOp b lam (u (Fin.last (m + 1))) w)
            {u | ∀ i, 0 ≤ u i} :=
          (continuousOn_heatOp_apply b lam w).comp
            (continuous_apply (Fin.last (m + 1))).continuousOn
            fun u hu ↦ Set.mem_Ici.mpr (hu (Fin.last (m + 1)))
        exact ((X (Fin.last (m + 1))).continuous.comp_continuousOn hc).congr fun u _ ↦ by
          simp [mul_apply_eq_comp]
      exact (continuousOn_mul_apply_of_strong hL_bd hL_cont hR_cont v).congr fun u _ ↦ by
        rw [rawHeatChain_succ]

/-- Factor out `heatOp b lam (u j)` from `rawHeatChain b lam X u` with uniformly bounded,
strongly continuous left and right factors on `{u | ∀ i, 0 ≤ u i}`. -/
private lemma rawHeatChain_split_at {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)),
      ∃ (L R : (Fin (m + 1) → ℝ) → (H →L[ℂ] H)) (ML MR : ℝ),
        (∀ u, rawHeatChain b lam X u = L u * heatOp b lam (u j) * R u) ∧
        (∀ u, (∀ i, 0 ≤ u i) → ‖L u‖ ≤ ML ∧ ‖R u‖ ≤ MR) ∧
        (∀ v : H, ContinuousOn (fun u ↦ L u v) {u | ∀ i, 0 ≤ u i}) ∧
        (∀ v : H, ContinuousOn (fun u ↦ R u v) {u | ∀ i, 0 ≤ u i})
  | 0, X, j => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      refine ⟨fun _ ↦ X 0, fun _ ↦ 1, ‖X 0‖, 1, fun u ↦ by simp [rawHeatChain_zero],
        fun _ _ ↦ ⟨le_rfl, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp⟩,
        fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const⟩
  | m + 1, X, j => by
      refine Fin.lastCases ?_ ?_ j
      · refine ⟨fun u ↦ rawHeatChain b lam (fun i : Fin (m + 1) ↦ X i.castSucc)
            (fun i ↦ u i.castSucc) * X (Fin.last (m + 1)),
          fun _ ↦ 1, (∏ i : Fin (m + 1), ‖X i.castSucc‖) * ‖X (Fin.last (m + 1))‖, 1,
          fun u ↦ by rw [rawHeatChain_succ, mul_one, mul_assoc],
          fun u hu ↦ ⟨(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_rawHeatChain_le b lam _ (fun i ↦ hu i.castSucc)) (norm_nonneg _)),
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp⟩,
          fun v ↦ ?_, fun _ ↦ continuousOn_const⟩
        have hc : ContinuousOn (fun u : Fin (m + 2) → ℝ ↦
              rawHeatChain b lam (fun i : Fin (m + 1) ↦ X i.castSucc) (fun i ↦ u i.castSucc)
                (X (Fin.last (m + 1)) v))
            {u | ∀ i, 0 ≤ u i} :=
          (continuousOn_rawHeatChain_apply b lam (fun i ↦ X i.castSucc)
            (X (Fin.last (m + 1)) v)).comp
            (continuous_pi fun i ↦ continuous_apply i.castSucc).continuousOn
            fun u hu i ↦ hu i.castSucc
        exact hc.congr fun u _ ↦ by simp [mul_apply_eq_comp]
      · intro j'
        obtain ⟨L', R', ML', MR', heq, hbd, hLc, hRc⟩ :=
          rawHeatChain_split_at b lam (fun i : Fin (m + 1) ↦ X i.castSucc) j'
        refine ⟨fun u ↦ L' (fun i ↦ u i.castSucc),
          fun u ↦ R' (fun i ↦ u i.castSucc) *
            (X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))),
          ML', max MR' 0 * ‖X (Fin.last (m + 1))‖,
          fun u ↦ by rw [rawHeatChain_succ, heq, mul_assoc],
          fun u hu ↦ ⟨(hbd _ fun i ↦ hu i.castSucc).1, ?_⟩,
          fun v ↦ (hLc v).comp (continuous_pi fun i ↦ continuous_apply i.castSucc).continuousOn
            (s := {u : Fin (m + 2) → ℝ | ∀ i, 0 ≤ u i}) fun u hu i ↦ hu i.castSucc,
          fun v ↦ ?_⟩
        · have hR1 : ‖R' (fun i ↦ u i.castSucc)‖ ≤ max MR' 0 :=
            (hbd _ fun i ↦ hu i.castSucc).2.trans (le_max_left MR' 0)
          have hR2 : ‖X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))‖ ≤
              ‖X (Fin.last (m + 1))‖ :=
            (norm_mul_le _ _).trans (by
              simpa using mul_le_mul_of_nonneg_left
                (norm_heatOp_le_one b lam (u (Fin.last (m + 1)))) (norm_nonneg _))
          exact (norm_mul_le _ _).trans (mul_le_mul hR1 hR2 (norm_nonneg _) (le_max_right MR' 0))
        · refine continuousOn_mul_apply_of_strong (M := MR')
            (U := {u : Fin (m + 2) → ℝ | ∀ i, 0 ≤ u i})
            (fun u hu ↦ (hbd _ fun i ↦ hu i.castSucc).2)
            (fun w ↦ (hRc w).comp
              (continuous_pi fun i ↦ continuous_apply i.castSucc).continuousOn
              (s := {u : Fin (m + 2) → ℝ | ∀ i, 0 ≤ u i}) fun u hu i ↦ hu i.castSucc)
            (fun w ↦ by
              have hc : ContinuousOn (fun u : Fin (m + 2) → ℝ ↦
                    heatOp b lam (u (Fin.last (m + 1))) w)
                  {u | ∀ i, 0 ≤ u i} :=
                (continuousOn_heatOp_apply b lam w).comp
                  (continuous_apply (Fin.last (m + 1))).continuousOn
                  fun u hu ↦ Set.mem_Ici.mpr (hu (Fin.last (m + 1)))
              exact ((X (Fin.last (m + 1))).continuous.comp_continuousOn hc).congr fun u _ ↦
                rfl) v

/-- Continuity of `u ↦ hilbertTrace (rawHeatChain b lam X u)` on `{u | (∀ i, 0 ≤ u i) ∧ 0 < ∑ u}`
with ZERO smoothness assumptions on `X`. -/
theorem continuousOn_rawHeatChainTrace {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) :
    ContinuousOn (fun u : Fin (m + 1) → ℝ ↦ hilbertTrace (rawHeatChain b lam X u))
      {u | (∀ i, 0 ≤ u i) ∧ 0 < ∑ i, u i} := by
  set S : Set (Fin (m + 1) → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ 0 < ∑ i, u i}
  intro u₀ hu₀
  have hex : ∃ j : Fin (m + 1), 0 < u₀ j := by
    by_contra hall; push Not at hall
    have hle : ∑ i : Fin (m + 1), u₀ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith [hu₀.2]
  obtain ⟨j, hj⟩ := hex
  set δ : ℝ := u₀ j / 2
  have hδ : 0 < δ := half_pos hj
  set V : Set (Fin (m + 1) → ℝ) := S ∩ {u | δ < u j}
  have hV_mem : V ∈ 𝓝[S] u₀ :=
    inter_mem_nhdsWithin S ((isOpen_lt continuous_const (continuous_apply j)).mem_nhds
      (by dsimp [δ]; linarith))
  obtain ⟨L, R, ML, MR, heq, hbd, hLc, hRc⟩ := rawHeatChain_split_at b lam X j
  have htc : IsTraceClass (heatOp b lam δ) := isTraceClass_heatOp b lam hfin hs hsumm hδ
  have hsumm_exp : Summable (fun k : κ ↦ Real.exp (-δ * lam k ^ 2)) := by
    simpa using (summable_and_tsum_abs_pow_mul_exp_neg_sq lam hfin hs hsumm 0 hδ).1
  let P : (Fin (m + 1) → ℝ) → (H →L[ℂ] H) := fun u ↦ R u * L u * heatOp b lam (u j - δ)
  have hP_eq : ∀ u ∈ V,
      hilbertTrace (rawHeatChain b lam X u) = hilbertTrace (P u * heatOp b lam δ) := by
    intro u hu
    have hδu : δ < u j := hu.2
    have hsub : 0 ≤ u j - δ := by linarith
    rw [heq u, show u j = (u j - δ) + δ by ring,
      (heatOp_mul_heatOp b lam hsub hδ.le).symm, ← mul_assoc,
      ← hilbertTrace_mul_comm (R u) (isTraceClass_mul_left _ htc)]
    simp only [P, mul_assoc]
  have hP_bd : ∀ u ∈ V, ‖P u‖ ≤ max MR 0 * max ML 0 := fun u hu ↦ by
    have h1 := (hbd u hu.1.1).1.trans (le_max_left ML 0)
    have h2 := (hbd u hu.1.1).2.trans (le_max_left MR 0)
    have h3 : ‖heatOp b lam (u j - δ)‖ ≤ 1 := norm_heatOp_le_one b lam (u j - δ)
    calc ‖R u * L u * heatOp b lam (u j - δ)‖
        ≤ ‖R u * L u‖ * ‖heatOp b lam (u j - δ)‖ := norm_mul_le _ _
      _ ≤ ‖R u * L u‖ * 1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖R u * L u‖ := mul_one _
      _ ≤ ‖R u‖ * ‖L u‖ := norm_mul_le _ _
      _ ≤ max MR 0 * max ML 0 := mul_le_mul h2 h1 (norm_nonneg _) (le_max_right MR 0)
  have hP_cont : ∀ v : H, ContinuousOn (fun u ↦ P u v) V := fun v ↦ by
    have hV_nn : V ⊆ {u | ∀ i, 0 ≤ u i} := fun u hu ↦ hu.1.1
    have hRL_cont : ∀ w : H, ContinuousOn (fun u ↦ (R u * L u) w) V := fun w ↦
      continuousOn_mul_apply_of_strong (U := V) (M := MR) (fun u hu ↦ (hbd u hu.1.1).2)
        (fun z ↦ (hRc z).mono hV_nn) (fun z ↦ (hLc z).mono hV_nn) w
    have hRL_bd : ∀ u ∈ V, ‖R u * L u‖ ≤ max MR 0 * max ML 0 := fun u hu ↦
      (norm_mul_le _ _).trans (mul_le_mul ((hbd u hu.1.1).2.trans (le_max_left MR 0))
        ((hbd u hu.1.1).1.trans (le_max_left ML 0)) (norm_nonneg _) (le_max_right MR 0))
    have hH_cont : ∀ w : H, ContinuousOn (fun u ↦ heatOp b lam (u j - δ) w) V := fun w ↦
      (continuousOn_heatOp_apply b lam w).comp
        ((continuous_apply j).sub continuous_const).continuousOn
        (s := V) fun u hu ↦ Set.mem_Ici.mpr (by have hδu : δ < u j := hu.2; linarith)
    exact continuousOn_mul_apply_of_strong hRL_bd hRL_cont hH_cont v
  have hcont_V : ContinuousOn (fun u ↦ hilbertTrace (P u * heatOp b lam δ)) V :=
    continuousOn_hilbertTrace_strong_mul_heatOp b lam hδ hsumm_exp hP_bd hP_cont
  have hcV : ContinuousOn (fun u ↦ hilbertTrace (rawHeatChain b lam X u)) V :=
    hcont_V.congr hP_eq
  have hu₀V : u₀ ∈ V := ⟨hu₀, by dsimp [δ]; linarith⟩
  exact (hcV u₀ hu₀V).mono_of_mem_nhdsWithin hV_mem

/-- On smooth operators, `hilbertTrace (rawHeatChain b lam X u)` equals
`cyclicChainTrace S b lam X 0 u` for every `u ≥ 0` with `0 < ∑ i, u i`. -/
theorem hilbertTrace_rawHeatChain_eq_cyclicChainTrace {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module ℂ A] [Star A] {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    {u : Fin (m + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (hsum : 0 < ∑ i, u i) :
    hilbertTrace (rawHeatChain b lam X u) = cyclicChainTrace S b lam X 0 u := by
  let g : ℝ → Fin (m + 1) → ℝ := fun ε i ↦ u i + ε
  have hg_cont : Continuous g := continuous_pi fun i ↦ continuous_const.add continuous_id
  have hg_maps : Set.MapsTo g (Set.Ici (0 : ℝ))
      {v : Fin (m + 1) → ℝ | (∀ i, 0 ≤ v i) ∧ 0 < ∑ i, v i} := by
    intro ε hε
    have hε0 : 0 ≤ ε := Set.mem_Ici.mp hε
    refine ⟨fun i ↦ by dsimp [g]; linarith [hu i], ?_⟩
    have hle : ∑ i : Fin (m + 1), u i ≤ ∑ i : Fin (m + 1), g ε i :=
      Finset.sum_le_sum fun i _ ↦ by dsimp [g]; linarith
    linarith
  have hc := (continuousOn_rawHeatChainTrace b lam hfin hs hsumm X).comp
    hg_cont.continuousOn hg_maps
  have htend1 : Filter.Tendsto (fun ε : ℝ ↦ hilbertTrace (rawHeatChain b lam X (g ε)))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (hilbertTrace (rawHeatChain b lam X u))) := by
    have h0 : g 0 = u := by funext i; simp [g]
    have h1 :=
      (hc 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    change Filter.Tendsto ((fun v ↦ hilbertTrace (rawHeatChain b lam X v)) ∘ g) _ _
    simpa [h0] using h1
  have htend2 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm hX 0 hu hsum
  have hev :
      (fun ε : ℝ ↦ hilbertTrace (rawHeatChain b lam X (g ε))) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
        (fun ε : ℝ ↦ hilbertTrace (powHeatChain b lam X 0 (g ε))) :=
    Filter.Eventually.of_forall fun ε ↦ by
      dsimp only; rw [rawHeatChain_eq_powHeatChain_zero b lam X]
  exact tendsto_nhds_unique (htend1.congr' hev) htend2

/-- On smooth operators, `rawJloBracket` coincides identically with `jloBracket`. -/
theorem rawJloBracket_eq_jloBracket {A : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A]
    [Star A] {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    {t : ℝ} (ht : 0 < t) :
    rawJloBracket b lam X t = jloBracket S b lam X t := by
  rw [rawJloBracket_def, jloBracket_def]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  have hsum : 0 < ∑ i : Fin (m + 1), t * σ i := by rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  exact hilbertTrace_rawHeatChain_eq_cyclicChainTrace S b lam heig hfin hs hsumm hX
    (fun i ↦ mul_nonneg ht.le (hσ'.1 i)) hsum

/-- On a regular even spectral triple, `rawJloCochain` coincides identically with `jloCochain`. -/
theorem rawJloCochain_eq_jloCochain {A : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A]
    [Star A] {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {t : ℝ} (ht : 0 < t) (q : ℕ) (a : Fin (2 * q + 1) → A) :
    rawJloCochain E b lam t q a = jloCochain E b lam t q a := by
  let X : Fin (2 * q + 1) → (H →L[ℂ] H) := Fin.cons (E.grading * E.rep (a 0))
    (fun j : Fin (2 * q) ↦ E.toSpectralTriple.commutator (a j.succ))
  have hX : ∀ i : Fin (2 * q + 1),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple) (X i) := fun i ↦ by
    cases i using Fin.cases with
    | zero =>
        change IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple)
          (E.grading * E.rep (a 0))
        exact isSmoothFor_mul (isSmoothFor_grading E b lam heig)
          (((PaperLib.SpectralTriple.isRegular_iff E.toSpectralTriple).mp hreg (a 0)).1)
    | succ j =>
        change IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple)
          (E.toSpectralTriple.commutator (a j.succ))
        exact ((PaperLib.SpectralTriple.isRegular_iff E.toSpectralTriple).mp hreg (a j.succ)).2
  rw [rawJloCochain, jloCochain_def,
    rawJloBracket_eq_jloBracket E.toSpectralTriple b lam heig hfin hs hsumm hX ht]

/-- Continuity of the simplex integrand for `rawJloBracket` on `simplexSet m 1`. -/
theorem continuousOn_rawJloBracket_integrand {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦
      hilbertTrace (rawHeatChain b lam X (fun i ↦ t * σ i))) (simplexSet m 1) :=
  (continuousOn_rawHeatChainTrace b lam hfin hs hsumm X).comp
    (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn
    fun σ hσ ↦ ⟨fun i ↦ mul_nonneg ht.le ((mem_simplexSet.mp hσ).1 i),
      by rw [← Finset.mul_sum, (mem_simplexSet.mp hσ).2, mul_one]; exact ht⟩

/-- **Matrix-trace identity for `rawJloBracket`**: the raw JLO bracket on the amplified Hilbert
space equals the cyclic matrix-trace sum of raw JLO brackets on `H`. -/
theorem rawJloBracket_matrixBlockOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (r : ℕ) {m : ℕ} (F : Fin (m + 1) → Fin r → Fin r → H →L[ℂ] H) {t : ℝ} (ht : 0 < t) :
    rawJloBracket (matrixHilbertBasis b r) (matrixEigenval lam r)
        (fun l ↦ matrixBlockOp (F l)) t =
      ∑ idx : Fin (m + 1) → Fin r,
        rawJloBracket b lam (fun l ↦ F l (idx l) (idx (l + 1))) t := by
  have hpoint : ∀ σ ∈ simplexSet m 1,
      hilbertTrace (rawHeatChain (matrixHilbertBasis b r) (matrixEigenval lam r)
        (fun l ↦ matrixBlockOp (F l)) (fun l ↦ t * σ l)) =
      ∑ idx : Fin (m + 1) → Fin r,
        hilbertTrace (rawHeatChain b lam
          (fun l ↦ F l (idx l) (idx (l + 1))) (fun l ↦ t * σ l)) := by
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    have hu : ∀ l, 0 ≤ t * σ l := fun l ↦ mul_nonneg ht.le (hσ'.1 l)
    have hsum : 0 < ∑ l, t * σ l := by rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
    rw [rawHeatChain_matrixBlockOp b lam r F hu, hilbertTrace_matrixBlockOp b r]
    · simp_rw [hilbertTrace_sum _ fun idx _ ↦
        isTraceClass_rawHeatChain b lam hfin hs hsumm _ hu hsum]
      let e : (Fin (m + 1) → Fin r) ≃ Fin r × (Fin m → Fin r) :=
        { toFun := fun idx ↦ (idx 0, fun l ↦ idx l.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun idx ↦ by ext l; cases l using Fin.cases <;> simp
          right_inv := fun ⟨i, f⟩ ↦ Prod.ext rfl (by ext l; simp) }
      rw [← Fintype.sum_prod_type', Fintype.sum_equiv e.symm _ _ fun ⟨i, f⟩ ↦ ?_]
      refine congrArg hilbertTrace (congrArg (fun Y ↦ rawHeatChain b lam Y _)
        (funext fun l ↦ congrArg₂ (F l) ?_ ?_))
      · cases l using Fin.cases <;> simp [e]
      · refine Fin.lastCases ?_ ?_ l
        · have hlast1 : (Fin.last m : Fin (m + 1)) + 1 = 0 := by ext; simp
          rw [hlast1]; simp [e]
        · intro l'
          have hadd : l'.castSucc + 1 = l'.succ := by ext; simp
          rw [hadd]; simp [e]
    · intro i j
      exact isTraceClass_sum _ fun idx _ ↦ isTraceClass_rawHeatChain b lam hfin hs hsumm _ hu hsum
  rw [rawJloBracket_def, simplexIntegral_congr zero_le_one hpoint,
    simplexIntegral_finset_sum Finset.univ zero_le_one fun idx _ ↦
      continuousOn_rawJloBracket_integrand b lam hfin hs hsumm _ ht]
  rfl

/-- Cyclic invariance of `hilbertTrace (rawHeatChain b lam X u)` under `finRotate (m + 1)`. -/
theorem rawHeatChain_hilbertTrace_finRotate {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {u : Fin (m + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hsum : 0 < ∑ i, u i) :
    hilbertTrace (rawHeatChain b lam (fun i ↦ X (finRotate (m + 1) i))
        (fun i ↦ u (finRotate (m + 1) i))) =
      hilbertTrace (rawHeatChain b lam X u) := by
  cases m with
  | zero =>
      have h0 : finRotate 1 = Equiv.refl _ := by ext i; omega
      simp [h0]
  | succ m =>
      have hrot_succ : ∀ i : Fin (m + 1), finRotate (m + 2) i.castSucc = i.succ := fun i ↦
        Fin.ext (by simp)
      have hrot_last : finRotate (m + 2) (Fin.last (m + 1)) = 0 := by simp
      rw [rawHeatChain_succ, rawHeatChain_eq_head_mul_tail b lam X u]
      have hX_eq : (fun i : Fin (m + 1) ↦ X (finRotate (m + 2) i.castSucc)) =
          fun i ↦ X i.succ := funext fun i ↦ by rw [hrot_succ]
      have hu_eq : (fun i : Fin (m + 1) ↦ u (finRotate (m + 2) i.castSucc)) =
          fun i ↦ u i.succ := funext fun i ↦ by rw [hrot_succ]
      rw [hX_eq, hu_eq, hrot_last]
      by_cases hu0 : 0 < u 0
      · exact hilbertTrace_mul_comm _
          (isTraceClass_mul_left (X 0) (isTraceClass_heatOp b lam hfin hs hsumm hu0))
      · have h0 : u 0 = 0 := le_antisymm (not_lt.mp hu0) (hu 0)
        rw [Fin.sum_univ_succ, h0, zero_add] at hsum
        exact (hilbertTrace_mul_comm (X 0 * heatOp b lam (u 0))
          (isTraceClass_rawHeatChain b lam hfin hs hsumm _ (fun i ↦ hu i.succ) hsum)).symm

/-- Cyclic invariance of `hilbertTrace (rawHeatChain b lam X u)` under powers of `finRotate`. -/
theorem rawHeatChain_hilbertTrace_finRotate_pow {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {u : Fin (m + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hsum : 0 < ∑ i, u i) (k : ℕ) :
    hilbertTrace (rawHeatChain b lam (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm _) i))
        (fun i ↦ u ((finRotate (m + 1) ^ k : Equiv.Perm _) i))) =
      hilbertTrace (rawHeatChain b lam X u) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : ∀ i : Fin (m + 1),
          (finRotate (m + 1) ^ (k + 1) : Equiv.Perm _) i =
            (finRotate (m + 1) ^ k : Equiv.Perm _) (finRotate (m + 1) i) := fun i ↦ by
        rw [pow_succ, Equiv.Perm.mul_apply]
      simp_rw [hstep]
      have hu' : ∀ i, 0 ≤ u ((finRotate (m + 1) ^ k : Equiv.Perm _) i) := fun i ↦ hu _
      have hsum' : 0 < ∑ i, u ((finRotate (m + 1) ^ k : Equiv.Perm _) i) := by
        rwa [Equiv.sum_comp (finRotate (m + 1) ^ k : Equiv.Perm _)]
      have hrot := rawHeatChain_hilbertTrace_finRotate b lam hfin hs hsumm
        (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm _) i)) hu' hsum'
      rw [hrot, ih]

/-- Cyclic invariance of `rawJloBracket` under powers of `finRotate`. -/
theorem rawJloBracket_comp_finRotate_pow {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    rawJloBracket b lam (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm _) i)) t =
      rawJloBracket b lam X t := by
  have hcont := continuousOn_rawJloBracket_integrand b lam hfin hs hsumm
    (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm _) i)) ht
  rw [rawJloBracket_def, rawJloBracket_def,
    ← simplexIntegral_comp_finRotate_pow zero_le_one k hcont]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  have hsum : 0 < ∑ i : Fin (m + 1), t * σ i := by
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  exact rawHeatChain_hilbertTrace_finRotate_pow b lam hfin hs hsumm X
    (fun i ↦ mul_nonneg ht.le (hσ'.1 i)) hsum k

/-- Multilinearity of `rawHeatChain` in slot `j` (zero). -/
theorem rawHeatChain_update_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (u : Fin (m + 1) → ℝ),
      rawHeatChain b lam (Function.update X j 0) u = 0
  | 0, X, j, u => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj; simp [rawHeatChain_zero]
  | m + 1, X, j, u => by
      rw [rawHeatChain_succ]
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro j'
        have hupd : (fun i : Fin (m + 1) ↦ Function.update X j'.castSucc 0 i.castSucc) =
            Function.update (fun i : Fin (m + 1) ↦ X i.castSucc) j' 0 := by
          ext i; by_cases hi : i = j'
          · subst hi; simp
          · simp [hi, Fin.castSucc_inj.ne.mpr hi]
        rw [hupd, rawHeatChain_update_zero b lam _ j', zero_mul]

/-- Multilinearity of `rawHeatChain` in slot `j` (addition). -/
theorem rawHeatChain_update_add {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (A₁ A₂ : H →L[ℂ] H)
      (u : Fin (m + 1) → ℝ),
      rawHeatChain b lam (Function.update X j (A₁ + A₂)) u =
        rawHeatChain b lam (Function.update X j A₁) u +
          rawHeatChain b lam (Function.update X j A₂) u
  | 0, X, j, A₁, A₂, u => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj; simp [rawHeatChain_zero, add_mul]
  | m + 1, X, j, A₁, A₂, u => by
      rw [rawHeatChain_succ, rawHeatChain_succ, rawHeatChain_succ]
      refine Fin.lastCases ?_ ?_ j
      · have hne : ∀ (B : H →L[ℂ] H),
            (fun i : Fin (m + 1) ↦ Function.update X (Fin.last (m + 1)) B i.castSucc) =
              fun i ↦ X i.castSucc := fun B ↦ funext fun i ↦
          Function.update_of_ne (Fin.castSucc_ne_last i) B X
        simp only [Function.update_self, hne, add_mul, mul_add]
      · intro j'
        have hupd : ∀ B : H →L[ℂ] H,
            (fun i : Fin (m + 1) ↦ Function.update X j'.castSucc B i.castSucc) =
              Function.update (fun i : Fin (m + 1) ↦ X i.castSucc) j' B := fun B ↦ by
          ext i; by_cases hi : i = j'
          · subst hi; simp
          · simp [hi, Fin.castSucc_inj.ne.mpr hi]
        have hlast : ∀ B : H →L[ℂ] H,
            Function.update X j'.castSucc B (Fin.last (m + 1)) = X (Fin.last (m + 1)) := fun B ↦
          Function.update_of_ne (Fin.castSucc_ne_last j').symm B X
        simp only [hupd, hlast, rawHeatChain_update_add b lam _ j' A₁ A₂, add_mul]

/-- Multilinearity of `rawHeatChain` in slot `j` (scalar multiplication). -/
theorem rawHeatChain_update_smul {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (c : ℂ) (B : H →L[ℂ] H)
      (u : Fin (m + 1) → ℝ),
      rawHeatChain b lam (Function.update X j (c • B)) u =
        c • rawHeatChain b lam (Function.update X j B) u
  | 0, X, j, c, B, u => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj; simp [rawHeatChain_zero]
  | m + 1, X, j, c, B, u => by
      rw [rawHeatChain_succ, rawHeatChain_succ]
      refine Fin.lastCases ?_ ?_ j
      · have hne : ∀ (C : H →L[ℂ] H),
            (fun i : Fin (m + 1) ↦ Function.update X (Fin.last (m + 1)) C i.castSucc) =
              fun i ↦ X i.castSucc := fun C ↦ funext fun i ↦
          Function.update_of_ne (Fin.castSucc_ne_last i) C X
        simp only [Function.update_self, hne, smul_mul_assoc, mul_smul_comm]
      · intro j'
        have hupd : ∀ C : H →L[ℂ] H,
            (fun i : Fin (m + 1) ↦ Function.update X j'.castSucc C i.castSucc) =
              Function.update (fun i : Fin (m + 1) ↦ X i.castSucc) j' C := fun C ↦ by
          ext i; by_cases hi : i = j'
          · subst hi; simp
          · simp [hi, Fin.castSucc_inj.ne.mpr hi]
        have hlast : ∀ C : H →L[ℂ] H,
            Function.update X j'.castSucc C (Fin.last (m + 1)) = X (Fin.last (m + 1)) := fun C ↦
          Function.update_of_ne (Fin.castSucc_ne_last j').symm C X
        simp only [hupd, hlast, rawHeatChain_update_smul b lam _ j' c B, smul_mul_assoc]

theorem rawJloBracket_update_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (t : ℝ) :
    rawJloBracket b lam (Function.update X j 0) t = 0 := by
  rw [rawJloBracket_def]
  simp [rawHeatChain_update_zero, simplexIntegral_zero]

theorem rawJloBracket_update_add {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (A₁ A₂ : H →L[ℂ] H)
    {t : ℝ} (ht : 0 < t) :
    rawJloBracket b lam (Function.update X j (A₁ + A₂)) t =
      rawJloBracket b lam (Function.update X j A₁) t +
        rawJloBracket b lam (Function.update X j A₂) t := by
  have hc1 := continuousOn_rawJloBracket_integrand b lam hfin hs hsumm (Function.update X j A₁) ht
  have hc2 := continuousOn_rawJloBracket_integrand b lam hfin hs hsumm (Function.update X j A₂) ht
  rw [rawJloBracket_def, rawJloBracket_def, rawJloBracket_def,
    ← simplexIntegral_add zero_le_one hc1 hc2]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  have hu : ∀ i, 0 ≤ t * σ i := fun i ↦ mul_nonneg ht.le (hσ'.1 i)
  have hsum : 0 < ∑ i, t * σ i := by rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  rw [rawHeatChain_update_add, hilbertTrace_add
    (isTraceClass_rawHeatChain b lam hfin hs hsumm _ hu hsum)
    (isTraceClass_rawHeatChain b lam hfin hs hsumm _ hu hsum)]

theorem rawJloBracket_update_smul {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (c : ℂ) (B : H →L[ℂ] H) (t : ℝ) :
    rawJloBracket b lam (Function.update X j (c • B)) t =
      c * rawJloBracket b lam (Function.update X j B) t := by
  rw [rawJloBracket_def, rawJloBracket_def, ← simplexIntegral_const_mul]
  refine simplexIntegral_congr zero_le_one fun σ _ ↦ ?_
  rw [rawHeatChain_update_smul, hilbertTrace_smul]

/-- Matrix-trace identity for `rawJloCochain` on `evenMatrixAmplify E r`. -/
theorem rawJloCochain_evenMatrixAmplify {A : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A]
    [Star A] {κ : Type*} (E : EvenSpectralTriple A H) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (r : ℕ) {t : ℝ} (ht : 0 < t) (q : ℕ) (X : Fin (2 * q + 1) → Matrix (Fin r) (Fin r) A) :
    rawJloCochain (evenMatrixAmplify E r) (matrixHilbertBasis b r) (matrixEigenval lam r) t q X =
      ∑ idx : Fin (2 * q + 1) → Fin r,
        rawJloCochain E b lam t q (fun l ↦ X l (idx l) (idx (l + 1))) := by
  let F : Fin (2 * q + 1) → Fin r → Fin r → H →L[ℂ] H :=
    Fin.cons (fun i j ↦ E.grading * E.rep (X 0 i j))
      (fun l i j ↦ E.toSpectralTriple.commutator (X l.succ i j))
  have hcons : Fin.cons ((evenMatrixAmplify E r).grading * (evenMatrixAmplify E r).rep (X 0))
      (fun i : Fin (2 * q) ↦ (evenMatrixAmplify E r).toSpectralTriple.commutator (X i.succ)) =
      fun l ↦ matrixBlockOp (F l) := by
    funext l
    cases l using Fin.cases with
    | zero =>
        simp only [Fin.cons_zero, F, evenMatrixAmplify_grading, evenMatrixAmplify_toSpectralTriple,
          matrixAmplifySpectral_rep]
        exact diag_mul_matrixBlockOp E.grading (fun i j ↦ E.rep (X 0 i j))
    | succ l' =>
        simp only [Fin.cons_succ, F, evenMatrixAmplify_toSpectralTriple]
        exact matrixAmplifySpectral_commutator E.toSpectralTriple r (X l'.succ)
  rw [rawJloCochain, hcons, rawJloBracket_matrixBlockOp b lam hfin hs hsumm r F ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [rawJloCochain]
  congr 2; funext l
  cases l using Fin.cases with
  | zero => simp [F]
  | succ l' => simp [F]

/-- Truncated JLO pairing `∑_{q = 0}^M c_q ψ_{2q}^{(t)}(ch_{2q}(e))` for a projection/matrix `e`. -/
def rawTruncatedJloPairing {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {κ : Type*}
    (E : EvenSpectralTriple A H) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (M : ℕ) (e : A)
    (t : ℝ) : ℂ :=
  rawJloCochain E b lam t 0 (fun _ ↦ e) +
    ∑ q ∈ Finset.Icc 1 M,
      ((-1 : ℂ) ^ q * (((2 * q).factorial : ℂ) / (q.factorial : ℂ))) *
        rawJloCochain E b lam t q (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e)

theorem rawTruncatedJloPairing_def {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {κ : Type*}
    (E : EvenSpectralTriple A H) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (M : ℕ) (e : A)
    (t : ℝ) :
    rawTruncatedJloPairing E b lam M e t =
      rawJloCochain E b lam t 0 (fun _ ↦ e) +
        ∑ q ∈ Finset.Icc 1 M,
          ((-1 : ℂ) ^ q * (((2 * q).factorial : ℂ) / (q.factorial : ℂ))) *
            rawJloCochain E b lam t q (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e) := by
  rw [rawTruncatedJloPairing]

/-- Mellin residue of `rawTruncatedJloPairing` on `evenMatrixAmplify E r` equals
`chernConnesPairing φ e` whenever `2 M ≥ p` and `IsConnesMoscoviciCocycle E p φ`. -/
theorem hasMellinResidue_rawTruncatedJloPairing {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {κ : Type*} (E : EvenSpectralTriple A H) {p : ℝ} {spec : Set ℂ}
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)))
    {φ : normalizedPeriodicCochains ℂ A ℂ 0} (hφ : IsConnesMoscoviciCocycle E p φ)
    {M : ℕ} (hMp : p ≤ (2 * M : ℝ)) (r : ℕ) (e : Matrix (Fin r) (Fin r) A) :
    HasMellinResidue
      (rawTruncatedJloPairing (evenMatrixAmplify E r) (matrixHilbertBasis b r)
        (matrixEigenval lam r) M e)
      (chernConnesPairing φ e) := by
  have hdisc_to :
      PaperLib.SpectralTriple.HasDiscreteDimensionSpectrum E.toSpectralTriple p spec {E.grading} :=
    (PaperLib.EvenSpectralTriple.hasDiscreteDimensionSpectrum_iff E p spec).mp hdisc
  have hdiscS :=
    (PaperLib.SpectralTriple.hasDiscreteDimensionSpectrum_iff E.toSpectralTriple p spec
      {E.grading}).mp hdisc_to
  have hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple := hdiscS.1
  have hφ_iff := (isConnesMoscoviciCocycle_iff E p φ).mp hφ
  have hφ_val : ∀ (q : ℕ) (a : Fin (2 * q + 1) → A),
      (φ (evenPeriodicDeg q) : (Fin (2 * q + 1) → A) →ₘₗ[ℂ] ℂ) a =
        cmRawValue E p q a := by
    intro q a
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [cmRawValue_zero]; exact hφ_iff.2.1 a
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      rcases le_or_gt (2 * q : ℝ) p with hle | hgt
      · rw [cmRawValue_pos_of_le E hq1 hle]; exact (hφ_iff.2.2 q hq1 hle a).2
      · rw [cmRawValue_of_gt E hq1 hgt, hφ_iff.1 q hgt]; rfl
  have hM_van : ∀ q : ℕ, M < q → φ (evenPeriodicDeg q) = 0 := fun q hq ↦
    hφ_iff.1 q (by
      have h1 : (M : ℝ) < (q : ℝ) := by exact_mod_cast hq
      linarith)
  rw [chernConnesPairing_eq_sum_Icc φ M hM_van e,
    ← matrixTraceExtend_deg_zero (φ (evenPeriodicDeg 0) : MultilinearMap (RingHom.id ℂ) _ ℂ) r
      (fun _ ↦ e)]
  have hterm_bd : ∀ (q : ℕ) (X : Fin (2 * q + 1) → Matrix (Fin r) (Fin r) A),
      HasMellinBound (fun t ↦
        ∑ idx : Fin (2 * q + 1) → Fin r,
          jloCochain E b lam t q (fun l ↦ X l (idx l) (idx (l + 1)))) := fun q X ↦
    hasMellinBound_finsetSum Finset.univ fun idx _ ↦
      hasMellinBound_jloCochain E hreg b lam heig hfin hs₀ hsumm q _
  have hterm_res : ∀ (q : ℕ) (X : Fin (2 * q + 1) → Matrix (Fin r) (Fin r) A),
      HasMellinResidue (fun t ↦
        rawJloCochain (evenMatrixAmplify E r) (matrixHilbertBasis b r) (matrixEigenval lam r)
          t q X)
        (matrixTraceExtend (φ (evenPeriodicDeg q) : MultilinearMap (RingHom.id ℂ) _ ℂ) r X) := by
    intro q X
    have hsum_res : HasMellinResidue
        (fun t ↦ ∑ idx : Fin (2 * q + 1) → Fin r,
          jloCochain E b lam t q (fun l ↦ X l (idx l) (idx (l + 1))))
        (matrixTraceExtend (φ (evenPeriodicDeg q) : MultilinearMap (RingHom.id ℂ) _ ℂ) r X) := by
      rw [matrixTraceExtend_def]
      refine hasMellinResidue_finsetSum (s := Finset.univ)
        (fun idx _ ↦ hasMellinBound_jloCochain E hreg b lam heig hfin hs₀ hsumm q _)
        (fun idx _ ↦ ?_)
      rw [hφ_val q]
      exact hasMellinResidue_jloCochain_cmRawValue E hdisc b lam heig q _
    refine hasMellinResidue_congr (fun t ht ↦ ?_) hsum_res
    have ht0 : 0 < t := (Set.mem_Ioc.mp ht).1
    rw [rawJloCochain_evenMatrixAmplify E b lam hfin hs₀ hsumm r ht0 q X]
    exact Finset.sum_congr rfl fun idx _ ↦
      (rawJloCochain_eq_jloCochain E hreg b lam heig hfin hs₀ hsumm ht0 q _).symm
  have hterm_raw_bd : ∀ (q : ℕ) (X : Fin (2 * q + 1) → Matrix (Fin r) (Fin r) A),
      HasMellinBound (fun t ↦
        rawJloCochain (evenMatrixAmplify E r) (matrixHilbertBasis b r) (matrixEigenval lam r)
          t q X) := fun q X ↦
    hasMellinBound_congr (fun t ht ↦ by
      have ht0 : 0 < t := (Set.mem_Ioc.mp ht).1
      rw [rawJloCochain_evenMatrixAmplify E b lam hfin hs₀ hsumm r ht0 q X]
      exact Finset.sum_congr rfl fun idx _ ↦
        (rawJloCochain_eq_jloCochain E hreg b lam heig hfin hs₀ hsumm ht0 q _).symm)
      (hterm_bd q X)
  have h0_bd := hterm_raw_bd 0 (fun _ ↦ e)
  have h0_res := hterm_res 0 (fun _ ↦ e)
  have hhi_bd : HasMellinBound (fun t ↦
      ∑ q ∈ Finset.Icc 1 M,
        ((-1 : ℂ) ^ q * (((2 * q).factorial : ℂ) / (q.factorial : ℂ))) *
          rawJloCochain (evenMatrixAmplify E r) (matrixHilbertBasis b r) (matrixEigenval lam r)
            t q (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e)) :=
    hasMellinBound_finsetSum (Finset.Icc 1 M) fun q _ ↦
      hasMellinBound_const_mul _ (hterm_raw_bd q _)
  have hhi_res : HasMellinResidue (fun t ↦
      ∑ q ∈ Finset.Icc 1 M,
        ((-1 : ℂ) ^ q * (((2 * q).factorial : ℂ) / (q.factorial : ℂ))) *
          rawJloCochain (evenMatrixAmplify E r) (matrixHilbertBasis b r) (matrixEigenval lam r)
            t q (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e))
      (∑ q ∈ Finset.Icc 1 M,
        ((-1 : ℂ) ^ q * (((2 * q).factorial : ℂ) / (q.factorial : ℂ))) *
          matrixTraceExtend
            (φ (evenPeriodicDeg q) : (Fin (2 * q + 1) → A) →ₘₗ[ℂ] ℂ) r
            (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e)) :=
    hasMellinResidue_finsetSum (s := Finset.Icc 1 M)
      (r := fun q ↦ ((-1 : ℂ) ^ q * (((2 * q).factorial : ℂ) / (q.factorial : ℂ))) *
        matrixTraceExtend
          (φ (evenPeriodicDeg q) : (Fin (2 * q + 1) → A) →ₘₗ[ℂ] ℂ) r
          (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e))
      (fun q _ ↦ hasMellinBound_const_mul _ (hterm_raw_bd q _))
      (fun q _ ↦ hasMellinResidue_const_mul _
        (hterm_res q (Fin.cons (e - (2⁻¹ : ℂ) • 1) fun _ ↦ e)))
  exact hasMellinResidue_add h0_bd hhi_bd h0_res hhi_res

end RawJloBracket

end ConnesMoscovici
end TauCeti
end
