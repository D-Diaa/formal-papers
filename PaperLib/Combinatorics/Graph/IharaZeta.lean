/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.EdgeZeta
public import PaperLib.Combinatorics.ChipFiring.GraphJacobian.Basic
public import PaperLib.Combinatorics.SimpleGraph.HarmonicCover.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Bass--Hashimoto Three-Term Determinant Formula and Northshield's Class-Number Formula

This module establishes the Bass--Hashimoto three-term determinant identity in `ℤ[X]` and over
`ℂ` and proves Northshield's class-number formula at `s = 1` relating the leading Taylor
coefficient of the Ihara zeta reciprocal `ζ_Γ(s)⁻¹` to the Jacobian (critical) group order
`|Jac(Γ)|` on universe-polymorphic Serre graphs (`TauCeti.SerreGraph`).

## Main declarations

* `TauCeti.SerreGraph.bassMatrixDetPoly`, `TauCeti.SerreGraph.bassMatrixDetPoly_eq`: the
  three-term vertex-space determinant polynomial `det (I - X A + X^2 (Q - I)) ∈ ℤ[X]`.
* `TauCeti.SerreGraph.iharaZetaInvPoly_bass`, `TauCeti.SerreGraph.iharaZetaInvPoly_bass_finite`,
  `TauCeti.SerreGraph.iharaZetaInv_bass`: the Bass--Hashimoto three-term determinant identity in
  `Polynomial ℤ` and over `ℂ`.
* `TauCeti.SerreGraph.iharaZetaInvPoly_taylor_coeff_lt_genus`,
  `TauCeti.SerreGraph.iharaZetaInvPoly_taylor_coeff_genus`,
  `TauCeti.SerreGraph.iharaZetaInv_isBigO_sub_one`: Northshield's vanishing order and exact
  class-number formula at `s = 1`.
* `TauCeti.SerreGraph.rose_unit_ihara_witness`, `TauCeti.SerreGraph.thetaGraph_ihara_witness`:
  concrete non-vacuity witnesses on the 1-loop bouquet `rose Unit` (`g = 1`) and the 3-edge theta
  graph `thetaGraph` (`g = 2`, `|Jac| = 3`, Taylor coefficient `-12`).
-/

public section

open scoped Matrix

universe u v

namespace TauCeti.SerreGraph

open PaperLib.SerreGraph

/-! ### Bass--Hashimoto Three-Term Determinant Formula -/

section BassHashimoto

private lemma det_one_sub_X_revMatrix (Γ : SerreGraph.{u, v}) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] :
    (1 - (Polynomial.X : Polynomial ℤ) •
      Matrix.of (fun e f : Γ.E ↦ if f = Γ.rev e then (1 : Polynomial ℤ) else 0)).det =
      (1 - Polynomial.X ^ 2) ^ Fintype.card Γ.Edge := by
  classical
  let M : Matrix Γ.E Γ.E (Polynomial ℤ) :=
    1 - (Polynomial.X : Polynomial ℤ) •
      Matrix.of (fun e f : Γ.E ↦ if f = Γ.rev e then (1 : Polynomial ℤ) else 0)
  let rep : Γ.Edge → Γ.E := fun q ↦ Classical.choose (Γ.edge_surjective q)
  have hrep : ∀ q, Γ.edge (rep q) = q := fun q ↦ Classical.choose_spec (Γ.edge_surjective q)
  let eqv : Bool × Γ.Edge ≃ Γ.E := Equiv.ofBijective
    (fun bq ↦ if bq.1 then rep bq.2 else Γ.rev (rep bq.2))
    ⟨fun ⟨b₁, q₁⟩ ⟨b₂, q₂⟩ h ↦ by
      have hq : q₁ = q₂ := by
        have hed := congrArg Γ.edge h
        cases b₁ <;> cases b₂ <;> simpa [Γ.edge_rev, hrep] using hed
      subst hq; cases b₁ <;> cases b₂
      · rfl
      · dsimp at h; exact False.elim (Γ.rev_ne (rep q₁) h)
      · dsimp at h; exact False.elim (Γ.rev_ne (rep q₁) h.symm)
      · rfl,
    fun e ↦ by
      rcases (Γ.edge_eq_iff (rep (Γ.edge e)) e).mp (hrep (Γ.edge e)) with h | h
      · exact ⟨(true, Γ.edge e), h⟩
      · exact ⟨(false, Γ.edge e), (congrArg Γ.rev h).trans (Γ.rev_rev e)⟩⟩
  have heqv_apply : ∀ (b : Bool) (q : Γ.Edge),
      eqv (b, q) = if b then rep q else Γ.rev (rep q) := fun _ _ ↦ rfl
  have hrev_eqv : ∀ (b : Bool) (q : Γ.Edge), Γ.rev (eqv (b, q)) = eqv (!b, q) := fun b q ↦ by
    rw [heqv_apply, heqv_apply]
    cases b <;> simp [Γ.rev_rev]
  have hsub : M.submatrix eqv eqv = Matrix.blockDiagonal (fun _ : Γ.Edge ↦
      (Matrix.of fun b₁ b₂ : Bool ↦ if b₁ = b₂ then (1 : Polynomial ℤ) else -Polynomial.X)) := by
    apply Matrix.ext; rintro ⟨b₁, q₁⟩ ⟨b₂, q₂⟩
    dsimp [M, Matrix.blockDiagonal, Matrix.blockDiag_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp only [↓reduceIte]
      cases b₁ <;> cases b₂
      · simp [(Γ.rev_ne _).symm]
      · have hne : eqv (false, q₁) ≠ eqv (true, q₁) := fun h ↦ by
          have := eqv.injective h; simp at this
        rw [Matrix.one_apply_ne hne, zero_sub, hrev_eqv]; simp
      · have hne : eqv (true, q₁) ≠ eqv (false, q₁) := fun h ↦ by
          have := eqv.injective h; simp at this
        rw [Matrix.one_apply_ne hne, zero_sub, hrev_eqv]; simp
      · simp [(Γ.rev_ne _).symm]
    · simp only [hq, ↓reduceIte]
      have hne1 : eqv (b₁, q₁) ≠ eqv (b₂, q₂) := fun h ↦
        hq (congrArg Prod.snd (eqv.injective h))
      have hne2 : eqv (b₂, q₂) ≠ Γ.rev (eqv (b₁, q₁)) := by
        rw [hrev_eqv]; exact fun h ↦ hq (congrArg Prod.snd (eqv.injective h)).symm
      rw [Matrix.one_apply_ne hne1]; simp [hne2]
  have hdet2 : (Matrix.of fun b₁ b₂ : Bool ↦
      if b₁ = b₂ then (1 : Polynomial ℤ) else -Polynomial.X).det = 1 - Polynomial.X ^ 2 := by
    let e2 : Fin 2 ≃ Bool :=
      { toFun := fun i ↦ i.1 == 1, invFun := fun b ↦ if b then 1 else 0
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl }
    rw [← Matrix.det_submatrix_equiv_self e2, Matrix.det_fin_two]; simp [e2]; ring
  calc M.det = (M.submatrix eqv eqv).det := (Matrix.det_submatrix_equiv_self eqv M).symm
    _ = ∏ _ : Γ.Edge, (1 - Polynomial.X ^ 2) := by
        rw [hsub, Matrix.det_blockDiagonal]; simp [hdet2]
    _ = (1 - Polynomial.X ^ 2) ^ Fintype.card Γ.Edge := by simp

/-- The three-term Ihara determinant polynomial
`det (I - X A + X^2 (Q - I)) ∈ ℤ[X]` of a finite Serre graph `Γ`. -/
noncomputable def bassMatrixDetPoly (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E] :
    Polynomial ℤ := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  exact (1 - (Polynomial.X : Polynomial ℤ) • (adjMatrixInt Γ).map Polynomial.C +
    (Polynomial.X ^ 2 : Polynomial ℤ) • ((valencyMatrixInt Γ).map Polynomial.C - 1)).det

/-- Explicit determinant formula for `TauCeti.SerreGraph.bassMatrixDetPoly` when `Γ.V` carries
`Fintype` and `DecidableEq` instances. -/
theorem bassMatrixDetPoly_eq (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    [Finite Γ.E] :
    Γ.bassMatrixDetPoly =
      (1 - (Polynomial.X : Polynomial ℤ) • (adjMatrixInt Γ).map Polynomial.C +
        (Polynomial.X ^ 2 : Polynomial ℤ) • ((valencyMatrixInt Γ).map Polynomial.C - 1)).det := by
  classical
  dsimp only [bassMatrixDetPoly]; rw [Subsingleton.elim (Fintype.ofFinite Γ.V) ‹Fintype Γ.V›]
  congr 1; apply Matrix.ext; intro u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases huv : u = v <;> simp [huv]

/-- **Bass--Hashimoto Three-Term Determinant Formula (`ℤ[X]` form)**: for any finite Serre graph
`Γ`, in `Polynomial ℤ` we have
`(1 - X^2)^{|V|} det(I - X W_1) = (1 - X^2)^{|Edge|} det(I - X A + X^2 (Q - I))`. -/
theorem iharaZetaInvPoly_bass (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    [Finite Γ.E] :
    (1 - Polynomial.X ^ 2) ^ Nat.card Γ.V * Γ.iharaZetaInvPoly =
      (1 - Polynomial.X ^ 2) ^ Nat.card Γ.Edge *
        (1 - (Polynomial.X : Polynomial ℤ) • (adjMatrixInt Γ).map Polynomial.C +
          (Polynomial.X ^ 2 : Polynomial ℤ) •
            ((valencyMatrixInt Γ).map Polynomial.C - 1)).det := by
  classical
  have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  let _ : Fintype Γ.Edge := Fintype.ofFinite Γ.Edge
  rw [Nat.card_eq_fintype_card (α := Γ.V), Nat.card_eq_fintype_card (α := Γ.Edge)]
  let φ : Polynomial ℤ →+* FractionRing (Polynomial ℤ) :=
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  have hφ_inj : Function.Injective φ :=
    IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  let S : Matrix Γ.V Γ.E (Polynomial ℤ) := Matrix.of fun v e ↦ if Γ.src e = v then 1 else 0
  let T : Matrix Γ.V Γ.E (Polynomial ℤ) := Matrix.of fun v e ↦ if Γ.tgt e = v then 1 else 0
  let J : Matrix Γ.E Γ.E (Polynomial ℤ) := Matrix.of fun e f ↦ if f = Γ.rev e then 1 else 0
  let W₁ : Matrix Γ.E Γ.E (Polynomial ℤ) := Matrix.of fun e f ↦
    if Γ.tgt e = Γ.src f ∧ f ≠ Γ.rev e then 1 else 0
  have hihara_eq : Γ.iharaZetaInvPoly = (1 - (Polynomial.X : Polynomial ℤ) • W₁).det := by
    rw [Γ.iharaZetaInvPoly_def, Γ.edgeZetaInv_eq]
    congr 1; apply Matrix.ext; intro e f
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      hashimotoMatrix_apply, W₁, Matrix.of_apply]
    split_ifs <;> ring
  have hWJ : W₁ + J = Tᵀ * S := by
    apply Matrix.ext; intro e f
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, W₁, J, T, S,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (Γ.tgt e) (fun v _ hv ↦ by simp [hv.symm]) (by simp)]
    by_cases hrev : f = Γ.rev e
    · subst hrev; rw [Γ.src_rev]; simp
    · by_cases ht : Γ.tgt e = Γ.src f
      · simp [hrev, ht]
      · have hts : Γ.src f ≠ Γ.tgt e := fun h ↦ ht h.symm
        simp [hrev, ht, hts]
  have hJJ : J * J = 1 := by
    apply Matrix.ext; intro e f
    simp only [Matrix.mul_apply, Matrix.one_apply, J, Matrix.of_apply]
    rw [Finset.sum_eq_single (Γ.rev e) (fun g _ hg ↦ by simp [hg]) (by simp)]
    simp only [↓reduceIte, one_mul, Γ.rev_rev]
    by_cases hf : e = f
    · subst hf; simp
    · have hfe : f ≠ e := Ne.symm hf
      simp [hf, hfe]
  have hST : S * Tᵀ = (adjMatrixInt Γ).map Polynomial.C := by
    apply Matrix.ext; intro u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S, T, Matrix.of_apply, Matrix.map_apply,
      adjMatrixInt_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilter : (∑ e : Γ.E, (if Γ.src e = u then (1 : Polynomial ℤ) else 0) *
        (if Γ.tgt e = v then 1 else 0)) =
        ∑ e : Γ.E, if Γ.src e = u ∧ Γ.tgt e = v then (1 : Polynomial ℤ) else 0 :=
      Finset.sum_congr rfl fun e _ ↦ by
        by_cases hs : Γ.src e = u <;> by_cases ht : Γ.tgt e = v <;> simp [hs, ht]
    rw [hfilter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Polynomial.C_eq_natCast]
  have hSJ : S * J = T := by
    apply Matrix.ext; intro v f
    simp only [Matrix.mul_apply, S, J, T, Matrix.of_apply]
    rw [Finset.sum_eq_single (Γ.rev f)
      (fun e _ he ↦ by simp [show f ≠ Γ.rev e from fun h ↦ he (by rw [h, Γ.rev_rev])]) (by simp)]
    simp [Γ.rev_rev, Γ.src_rev]
  have hSJT : S * J * Tᵀ = (valencyMatrixInt Γ).map Polynomial.C := by
    rw [hSJ]; apply Matrix.ext; intro u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T, Matrix.of_apply, Matrix.map_apply]
    by_cases huv : u = v
    · subst huv; rw [valencyMatrixInt_apply_self, Nat.card_eq_fintype_card]
      have hfilter : (∑ e : Γ.E, (if Γ.tgt e = u then (1 : Polynomial ℤ) else 0) *
          (if Γ.tgt e = u then 1 else 0)) =
          ∑ e : Γ.E, if Γ.tgt e = u then (1 : Polynomial ℤ) else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by by_cases ht : Γ.tgt e = u <;> simp [ht]
      rw [hfilter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_tgt : (Finset.univ.filter (fun e : Γ.E ↦ Γ.tgt e = u)).card =
          Fintype.card {e : Γ.E // Γ.src e = u} := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun e ↦ ⟨Γ.rev e.1, by rw [Γ.src_rev]; exact e.2⟩
            invFun := fun e ↦ ⟨Γ.rev e.1, by rw [Γ.tgt_rev]; exact e.2⟩
            left_inv := fun e ↦ Subtype.ext (Γ.rev_rev e.1)
            right_inv := fun e ↦ Subtype.ext (Γ.rev_rev e.1) }
      rw [hcard_tgt, Polynomial.C_eq_natCast]
    · rw [valencyMatrixInt_apply_of_ne Γ huv, map_zero]
      exact Finset.sum_eq_zero fun e _ ↦ by by_cases ht : Γ.tgt e = u <;> simp [ht, huv]
  have hprod_E : (1 - (Polynomial.X : Polynomial ℤ) • W₁) *
      (1 - (Polynomial.X : Polynomial ℤ) • J) =
      ((1 : Polynomial ℤ) - Polynomial.X ^ 2) • (1 : Matrix Γ.E Γ.E (Polynomial ℤ)) -
        ((Polynomial.X : Polynomial ℤ) • Tᵀ) *
          (S * (1 - (Polynomial.X : Polynomial ℤ) • J)) := by
    have hJ1 : J * (1 - (Polynomial.X : Polynomial ℤ) • J) =
        J - (Polynomial.X : Polynomial ℤ) • 1 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hJJ]
    have h2 : W₁ * (1 - (Polynomial.X : Polynomial ℤ) • J) =
        Tᵀ * (S * (1 - (Polynomial.X : Polynomial ℤ) • J)) - J +
          (Polynomial.X : Polynomial ℤ) • 1 := by
      rw [eq_sub_of_add_eq hWJ, Matrix.sub_mul, Matrix.mul_assoc, hJ1]; abel
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h2]
    apply Matrix.ext; intro e f
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.smul_mul, smul_eq_mul]
    ring
  have hprod_V : ((1 : Polynomial ℤ) - Polynomial.X ^ 2) • (1 : Matrix Γ.V Γ.V (Polynomial ℤ)) -
      (S * (1 - (Polynomial.X : Polynomial ℤ) • J)) *
        ((Polynomial.X : Polynomial ℤ) • Tᵀ) =
      1 - (Polynomial.X : Polynomial ℤ) • (adjMatrixInt Γ).map Polynomial.C +
        (Polynomial.X ^ 2 : Polynomial ℤ) • ((valencyMatrixInt Γ).map Polynomial.C - 1) := by
    have hmul : (S * (1 - (Polynomial.X : Polynomial ℤ) • J)) *
        ((Polynomial.X : Polynomial ℤ) • Tᵀ) =
        (Polynomial.X : Polynomial ℤ) • (S * Tᵀ) -
          (Polynomial.X ^ 2 : Polynomial ℤ) • (S * J * Tᵀ) := by
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
        Matrix.smul_mul, smul_sub, smul_smul, sq]
    rw [hmul, hST, hSJT]; apply Matrix.ext; intro u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  have hc_ne : ((1 : Polynomial ℤ) - Polynomial.X ^ 2) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval (0 : ℤ)) h0; simp at this
  let cK : FractionRing (Polynomial ℤ) := φ ((1 : Polynomial ℤ) - Polynomial.X ^ 2)
  have hcK_ne : cK ≠ 0 := fun h0 ↦ hc_ne (hφ_inj (h0.trans (map_zero φ).symm))
  apply hφ_inj; simp only [map_mul, map_pow]
  change cK ^ Fintype.card Γ.V * φ Γ.iharaZetaInvPoly =
    cK ^ Fintype.card Γ.Edge * φ (1 - (Polynomial.X : Polynomial ℤ) •
      (adjMatrixInt Γ).map Polynomial.C +
      (Polynomial.X ^ 2 : Polynomial ℤ) • ((valencyMatrixInt Γ).map Polynomial.C - 1)).det
  have hlhs_K : cK ^ Fintype.card Γ.Edge * φ Γ.iharaZetaInvPoly =
      φ ((1 - (Polynomial.X : Polynomial ℤ) • W₁) *
        (1 - (Polynomial.X : Polynomial ℤ) • J)).det := by
    rw [Matrix.det_mul, map_mul, det_one_sub_X_revMatrix Γ, map_pow, hihara_eq, mul_comm]
  let A_K : Matrix Γ.E Γ.V (FractionRing (Polynomial ℤ)) :=
    cK⁻¹ • (((Polynomial.X : Polynomial ℤ) • Tᵀ).map φ)
  let B_K : Matrix Γ.V Γ.E (FractionRing (Polynomial ℤ)) :=
    (S * (1 - (Polynomial.X : Polynomial ℤ) • J)).map φ
  have hmatE_K : φ.mapMatrix ((1 - (Polynomial.X : Polynomial ℤ) • W₁) *
      (1 - (Polynomial.X : Polynomial ℤ) • J)) = cK • (1 - A_K * B_K) := by
    rw [RingHom.mapMatrix_apply, hprod_E]
    have hmul_φ : (((Polynomial.X : Polynomial ℤ) • Tᵀ) *
        (S * (1 - (Polynomial.X : Polynomial ℤ) • J))).map φ =
        ((Polynomial.X : Polynomial ℤ) • Tᵀ).map φ * B_K :=
      Matrix.ext fun i j ↦ RingHom.map_matrix_mul _ _ i j φ
    apply Matrix.ext; intro e f
    have hAB : (A_K * B_K) e f =
        cK⁻¹ * (((Polynomial.X : Polynomial ℤ) • Tᵀ).map φ * B_K) e f := by
      dsimp [A_K]; rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    have hm_ef := congrFun (congrFun hmul_φ e) f
    rw [Matrix.map_apply] at hm_ef
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, map_mul,
      show φ (if e = f then (1 : Polynomial ℤ) else 0) =
        if e = f then (1 : FractionRing (Polynomial ℤ)) else 0 by split_ifs <;> simp,
      hm_ef]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hAB]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hcK_ne, one_mul]
  have hmatV_K :
      φ.mapMatrix (1 - (Polynomial.X : Polynomial ℤ) • (adjMatrixInt Γ).map Polynomial.C +
        (Polynomial.X ^ 2 : Polynomial ℤ) • ((valencyMatrixInt Γ).map Polynomial.C - 1)) =
      cK • (1 - B_K * A_K) := by
    rw [RingHom.mapMatrix_apply, ← hprod_V]
    have hmul_φ : ((S * (1 - (Polynomial.X : Polynomial ℤ) • J)) *
        ((Polynomial.X : Polynomial ℤ) • Tᵀ)).map φ =
        B_K * ((Polynomial.X : Polynomial ℤ) • Tᵀ).map φ :=
      Matrix.ext fun i j ↦ RingHom.map_matrix_mul _ _ i j φ
    apply Matrix.ext; intro u v
    have hBA : (B_K * A_K) u v =
        cK⁻¹ * (B_K * ((Polynomial.X : Polynomial ℤ) • Tᵀ).map φ) u v := by
      dsimp [A_K]; rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    have hm_uv := congrFun (congrFun hmul_φ u) v
    rw [Matrix.map_apply] at hm_uv
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, map_mul,
      show φ (if u = v then (1 : Polynomial ℤ) else 0) =
        if u = v then (1 : FractionRing (Polynomial ℤ)) else 0 by split_ifs <;> simp,
      hm_uv]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hBA]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hcK_ne, one_mul]
  have hcardE2 : Fintype.card Γ.E = 2 * Fintype.card Γ.Edge := by
    have := PaperLib.HarmonicCover.card_E_eq_two_mul_card_edge Γ
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  have hcancel : φ Γ.iharaZetaInvPoly = cK ^ Fintype.card Γ.Edge * (1 - B_K * A_K).det := by
    apply mul_left_cancel₀ (pow_ne_zero (Fintype.card Γ.Edge) hcK_ne)
    rw [hlhs_K, RingHom.map_det φ, hmatE_K, Matrix.det_smul, hcardE2,
      Matrix.det_one_sub_mul_comm A_K B_K, two_mul, pow_add, mul_assoc]
  rw [hcancel, RingHom.map_det φ, hmatV_K, Matrix.det_smul]; ring

/-- `Finite`-assumption version of `iharaZetaInvPoly_bass` via `bassMatrixDetPoly`. -/
theorem iharaZetaInvPoly_bass_finite (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E] :
    (1 - Polynomial.X ^ 2) ^ Nat.card Γ.V * Γ.iharaZetaInvPoly =
      (1 - Polynomial.X ^ 2) ^ Nat.card Γ.Edge * Γ.bassMatrixDetPoly := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  rw [Γ.bassMatrixDetPoly_eq]; exact Γ.iharaZetaInvPoly_bass

/-- **Bass--Hashimoto Three-Term Determinant Formula (`ℂ` form)**: for a connected finite Serre
graph `Γ` and any `s : ℂ` with `(s ≠ 1 ∧ s ≠ -1) ∨ 1 ≤ PaperLib.HarmonicCover.genus Γ`,
`Γ.iharaZetaInv s = (1 - s ^ 2) ^ ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) *`
`det (I - s A + s^2 (Q - I))`. -/
theorem iharaZetaInv_bass (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    [Finite Γ.E] (hConn : Γ.Connected) {s : ℂ}
    (hs : (s ≠ 1 ∧ s ≠ -1) ∨ 1 ≤ PaperLib.HarmonicCover.genus Γ) :
    Γ.iharaZetaInv s =
      (1 - s ^ 2) ^ ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) *
        (1 - s • (adjMatrixInt Γ).map (Int.cast : ℤ → ℂ) +
          s ^ 2 • ((valencyMatrixInt Γ).map (Int.cast : ℤ → ℂ) - 1)).det := by
  have hdet_map : Polynomial.aeval s
      (1 - (Polynomial.X : Polynomial ℤ) • (adjMatrixInt Γ).map Polynomial.C +
        (Polynomial.X ^ 2 : Polynomial ℤ) • ((valencyMatrixInt Γ).map Polynomial.C - 1)).det =
      (1 - s • (adjMatrixInt Γ).map (Int.cast : ℤ → ℂ) +
        s ^ 2 • ((valencyMatrixInt Γ).map (Int.cast : ℤ → ℂ) - 1)).det := by
    rw [AlgHom.map_det (Polynomial.aeval s)]; congr 1; apply Matrix.ext; intro u v
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_sub, map_mul, map_pow,
      Polynomial.aeval_X, eq_intCast]
    split_ifs <;> simp
  have hgen := PaperLib.HarmonicCover.genus_add_card_V_eq Γ hConn
  rcases hs with ⟨hs1, hsm1⟩ | hg1
  · have hbass_eval := congrArg (Polynomial.aeval s) Γ.iharaZetaInvPoly_bass
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] at hbass_eval
    rw [← Γ.iharaZetaInv_eq_aeval_iharaZetaInvPoly s, hdet_map] at hbass_eval
    have h1s2 : 1 - s ^ 2 ≠ 0 := fun h0 ↦ by
      rcases mul_eq_zero.mp (by linear_combination -h0 : (s - 1) * (s + 1) = 0) with h1 | h2
      · exact hs1 (sub_eq_zero.mp h1)
      · exact hsm1 (eq_neg_of_add_eq_zero_left h2)
    apply mul_left_cancel₀ (pow_ne_zero (Nat.card Γ.V) h1s2)
    rw [hbass_eval, ← mul_assoc]; congr 1
    rw [← zpow_natCast (1 - s ^ 2) (Nat.card Γ.V), ← zpow_add₀ h1s2,
      show (Nat.card Γ.V : ℤ) + ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) =
        (Nat.card Γ.Edge : ℤ) by omega,
      zpow_natCast]
  · have hpoly_eq := Γ.iharaZetaInvPoly_bass
    rw [show Nat.card Γ.Edge = Nat.card Γ.V + (PaperLib.HarmonicCover.genus Γ - 1) by omega,
      pow_add, mul_assoc] at hpoly_eq
    have hc_ne : (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ Nat.card Γ.V ≠ 0 :=
      pow_ne_zero _ fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; simp at this
    have hev := congrArg (Polynomial.aeval s) (mul_left_cancel₀ hc_ne hpoly_eq)
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] at hev
    rw [← Γ.iharaZetaInv_eq_aeval_iharaZetaInvPoly s, hdet_map] at hev
    rw [show (1 - s ^ 2) ^ ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) =
        (1 - s ^ 2) ^ (PaperLib.HarmonicCover.genus Γ - 1) by
      rw [show ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) =
          ((PaperLib.HarmonicCover.genus Γ - 1 : ℕ) : ℤ) by omega, zpow_natCast], hev]

end BassHashimoto

/-! ### Northshield's Class-Number Formula at `s = 1` -/

section Northshield

open scoped Graph

private lemma bassMatrixDetPoly_comp_one_add_X_coeffs (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] (hConn : Γ.Connected) :
    (Γ.bassMatrixDetPoly.comp (1 + Polynomial.X)).coeff 0 = 0 ∧
      (Γ.bassMatrixDetPoly.comp (1 + Polynomial.X)).coeff 1 =
        2 * ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) * (Nat.card (JacobianGroup Γ) : ℤ) := by
  classical
  have _ : Finite E(Γ.toGraph) := by
    have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
    rw [edgeSet_toGraph]; exact Set.finite_univ.to_subtype
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  let _ : Fintype V(Γ.toGraph) := Fintype.ofEquiv Γ.V (toGraphVertexEquiv Γ)
  obtain ⟨v₀⟩ := (Γ.connected_iff.mp hConn).1
  let Y : Polynomial ℤ := Polynomial.X
  let L := laplacianMatrix Γ
  let Q := valencyMatrixInt Γ
  let M : Matrix Γ.V Γ.V (Polynomial ℤ) :=
    L.map Polynomial.C + Y • ((L + Q - 2 • (1 : Matrix Γ.V Γ.V ℤ)).map Polynomial.C) +
      (Y ^ 2) • ((Q - 1).map Polynomial.C)
  have hcomp_eq : Γ.bassMatrixDetPoly.comp (1 + Polynomial.X) = M.det := by
    rw [Γ.bassMatrixDetPoly_eq, ← Polynomial.coe_compRingHom_apply, RingHom.map_det]
    congr 1; apply Matrix.ext; intro u w
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Polynomial.coe_compRingHom_apply,
      Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_comp, M, L, Q, Y, laplacianMatrix_apply]
    by_cases huw : u = w <;> simp [huw] <;> ring
  let eqv : {v : Γ.V // v ≠ v₀} ⊕ Unit ≃ Γ.V :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ v₀)
      invFun v := if hv : v = v₀ then Sum.inr () else Sum.inl ⟨v, hv⟩
      left_inv x := by
        rcases x with ⟨v, hv⟩ | ⟨⟩
        · simp [hv]
        · simp
      right_inv v := by by_cases hv : v = v₀ <;> simp [hv] }
  let M₁₁ : Matrix {v : Γ.V // v ≠ v₀} {v : Γ.V // v ≠ v₀} (Polynomial ℤ) :=
    M.submatrix Subtype.val Subtype.val
  let m₁₂ : {v : Γ.V // v ≠ v₀} → Polynomial ℤ := fun x ↦ M x.1 v₀
  let m₂₁ : {v : Γ.V // v ≠ v₀} → Polynomial ℤ := fun y ↦ M v₀ y.1
  let m₂₂ : Polynomial ℤ := M v₀ v₀
  let U : Matrix {v : Γ.V // v ≠ v₀} Unit (Polynomial ℤ) :=
    Matrix.replicateCol Unit (fun _ ↦ (1 : Polynomial ℤ))
  let V : Matrix Unit {v : Γ.V // v ≠ v₀} (Polynomial ℤ) :=
    Matrix.replicateRow Unit (fun _ ↦ (1 : Polynomial ℤ))
  let E_blk : Matrix ({v : Γ.V // v ≠ v₀} ⊕ Unit) ({v : Γ.V // v ≠ v₀} ⊕ Unit) (Polynomial ℤ) :=
    Matrix.fromBlocks 1 0 V 1
  have hM_blk : M.submatrix eqv eqv =
      Matrix.fromBlocks M₁₁ (Matrix.replicateCol Unit m₁₂)
        (Matrix.replicateRow Unit m₂₁) (Matrix.of fun _ _ ↦ m₂₂) := by
    apply Matrix.ext; rintro (x | ⟨⟩) (y | ⟨⟩) <;> rfl
  let u_col : {v : Γ.V // v ≠ v₀} → Polynomial ℤ := fun x ↦ ∑ w : Γ.V, M x.1 w
  let v_row : {v : Γ.V // v ≠ v₀} → Polynomial ℤ := fun y ↦ ∑ u : Γ.V, M u y.1
  let t_tot : Polynomial ℤ := ∑ u : Γ.V, ∑ w : Γ.V, M u w
  have hsum_eqv : ∀ f : Γ.V → Polynomial ℤ,
      (∑ x : {v : Γ.V // v ≠ v₀}, f x.1) + f v₀ = ∑ v : Γ.V, f v := fun f ↦ by
    rw [← eqv.sum_comp, Fintype.sum_sum_type]; simp [eqv]
  have hN_eq : E_blk * M.submatrix eqv eqv * E_blkᵀ =
      Matrix.fromBlocks M₁₁ (Matrix.replicateCol Unit u_col)
        (Matrix.replicateRow Unit v_row) (Matrix.of fun _ _ ↦ t_tot) := by
    have hET : E_blkᵀ = Matrix.fromBlocks 1 U 0 1 := by
      dsimp [E_blk, U, V]; rw [Matrix.fromBlocks_transpose]; simp
    rw [hM_blk, hET, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    apply Matrix.ext; rintro (x | ⟨⟩) (y | ⟨⟩)
    · simp
    · simp [Matrix.mul_apply, U, M₁₁, m₁₂, u_col, hsum_eqv]
    · simpa [Matrix.mul_apply, V, M₁₁, m₂₁, v_row] using hsum_eqv fun u ↦ M u y.1
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Matrix.of_apply, U, V, M₁₁, m₁₂, m₂₁, m₂₂, t_tot,
        Matrix.submatrix_apply, one_mul, mul_one]
      have h1 : ∀ y : {v : Γ.V // v ≠ v₀},
          (∑ x : {v : Γ.V // v ≠ v₀}, M x.1 y.1) + M v₀ y.1 = ∑ u : Γ.V, M u y.1 :=
        fun y ↦ hsum_eqv fun u ↦ M u y.1
      calc (∑ y : {v : Γ.V // v ≠ v₀}, ((∑ x : {v : Γ.V // v ≠ v₀}, M x.1 y.1) + M v₀ y.1)) +
            ((∑ x : {v : Γ.V // v ≠ v₀}, M x.1 v₀) + M v₀ v₀)
          = (∑ y : {v : Γ.V // v ≠ v₀}, ∑ u : Γ.V, M u y.1) + ∑ u : Γ.V, M u v₀ := by
            simp_rw [h1, hsum_eqv fun u ↦ M u v₀]
        _ = ∑ w : Γ.V, ∑ u : Γ.V, M u w := hsum_eqv fun w ↦ ∑ u : Γ.V, M u w
        _ = ∑ u : Γ.V, ∑ w : Γ.V, M u w := Finset.sum_comm
  have hdet_M : M.det = M₁₁.det * t_tot - v_row ⬝ᵥ (M₁₁.adjugate *ᵥ u_col) := by
    have hE1 : E_blk.det = 1 := by rw [Matrix.det_fromBlocks_zero₁₂]; simp
    calc M.det = (M.submatrix eqv eqv).det := (Matrix.det_submatrix_equiv_self eqv M).symm
      _ = (E_blk * M.submatrix eqv eqv * E_blkᵀ).det := by
          simp [Matrix.det_mul, Matrix.det_transpose, hE1]
      _ = M₁₁.det * t_tot - v_row ⬝ᵥ (M₁₁.adjugate *ᵥ u_col) := by
          rw [hN_eq]; exact Matrix.det_fromBlocks_border M₁₁ u_col v_row t_tot
  have hL_row : ∀ u : Γ.V, ∑ w : Γ.V, L u w = 0 := fun u ↦ by
    simpa [L, Matrix.mulVec, dotProduct] using congrFun (laplacianMatrix_mulVec_one Γ) u
  have hL_col : ∀ w : Γ.V, ∑ u : Γ.V, L u w = 0 := sum_laplacianMatrix_col Γ
  have hM_entry : ∀ u w : Γ.V, M u w = Polynomial.C (L u w) +
      Y * Polynomial.C (L u w + Q u w - 2 * if u = w then 1 else 0) +
      Y ^ 2 * Polynomial.C (Q u w - if u = w then 1 else 0) := fun u w ↦ by
    dsimp [M]; by_cases huw : u = w <;> simp [Matrix.one_apply, huw]
  have hM_sum_col : ∀ w : Γ.V, ∑ u : Γ.V, M u w =
      Y * Polynomial.C (Q w w - 2) + Y ^ 2 * Polynomial.C (Q w w - 1) := fun w ↦ by
    simp_rw [hM_entry _ w, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
    have hQw : ∑ u : Γ.V, Q u w = Q w w :=
      Finset.sum_eq_single w (fun u _ hu ↦ valencyMatrixInt_apply_of_ne Γ hu) (by simp)
    have h2w : ∑ u : Γ.V, (L u w + Q u w - 2 * if u = w then (1 : ℤ) else 0) = Q w w - 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hL_col w, hQw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have h3w : ∑ u : Γ.V, (Q u w - if u = w then (1 : ℤ) else 0) = Q w w - 1 := by
      simp [Finset.sum_sub_distrib, hQw]
    rw [hL_col w, h2w, h3w, map_zero, zero_add]
  have hM_sum_row : ∀ u : Γ.V, Y ∣ ∑ w : Γ.V, M u w := fun u ↦ by
    simp_rw [hM_entry u _, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
    rw [hL_row u, map_zero, zero_add]
    exact ⟨Polynomial.C (∑ w : Γ.V, (L u w + Q u w - 2 * if u = w then 1 else 0)) +
      Y * Polynomial.C (∑ w : Γ.V, (Q u w - if u = w then 1 else 0)), by ring⟩
  have ht_tot : t_tot = Y * Polynomial.C (∑ v : Γ.V, (Q v v - 2)) +
      Y ^ 2 * Polynomial.C (∑ v : Γ.V, (Q v v - 1)) := by
    change (∑ u : Γ.V, ∑ w : Γ.V, M u w) = _
    rw [Finset.sum_comm (f := fun u w ↦ M u w)]
    simp_rw [hM_sum_col, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
  have hdot_dvd : Y ^ 2 ∣ v_row ⬝ᵥ (M₁₁.adjugate *ᵥ u_col) := by
    rw [dotProduct]; refine Finset.dvd_sum fun i _ ↦ ?_
    have hv_dvd : Y ∣ v_row i := by
      dsimp [v_row]; rw [hM_sum_col]
      exact ⟨Polynomial.C (Q i.1 i.1 - 2) + Y * Polynomial.C (Q i.1 i.1 - 1), by ring⟩
    have hu_dvd : Y ∣ (M₁₁.adjugate *ᵥ u_col) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hM_sum_row j.1) _
    obtain ⟨a, ha⟩ := hv_dvd; obtain ⟨b, hb⟩ := hu_dvd
    exact ⟨a * b, by rw [ha, hb]; ring⟩
  obtain ⟨rem, hrem⟩ := hdot_dvd
  have hM₁₁_coeff0 : M₁₁.det.coeff 0 = (Nat.card (JacobianGroup Γ) : ℤ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    let L₀ : Matrix {v : Γ.V // v ≠ v₀} {v : Γ.V // v ≠ v₀} ℤ :=
      L.submatrix Subtype.val Subtype.val
    have hmap : (Polynomial.evalRingHom 0).mapMatrix M₁₁ = L₀ := by
      apply Matrix.ext; intro x y
      simp [M₁₁, M, Y, L₀]
    rw [hmap]
    let v₀' : V(Γ.toGraph) := toGraphVertexEquiv Γ v₀
    let eSub : {v : Γ.V // v ≠ v₀} ≃ {w : V(Γ.toGraph) // w ≠ v₀'} :=
      { toFun v := ⟨toGraphVertexEquiv Γ v.1, fun h ↦ v.2 ((toGraphVertexEquiv Γ).injective h)⟩
        invFun w := ⟨(toGraphVertexEquiv Γ).symm w.1,
          fun h ↦ w.2 ((toGraphVertexEquiv Γ).symm.injective (by simp [v₀', h]))⟩
        left_inv v := Subtype.ext ((toGraphVertexEquiv Γ).symm_apply_apply v.1)
        right_inv w := Subtype.ext ((toGraphVertexEquiv Γ).apply_symm_apply w.1) }
    have hL₀ : L₀ = (Γ.toGraph.reducedLaplacian (fun _ ↦ (1 : ℤ)) v₀').submatrix eSub eSub := by
      apply Matrix.ext; intro i j
      simp [L₀, L, eSub, laplacianMatrix_eq_weightedLaplacian_toGraph Γ]
    rw [hL₀, Matrix.det_submatrix_equiv_self eSub, Γ.toGraph.det_reducedLaplacian_one v₀',
      ← natCard_jacobianGroup_eq_spanningTreeCount Γ hConn]
  have hsum_val :
      ∑ v : Γ.V, (Q v v - 2) = 2 * ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) := by
    have hQ_val : ∀ v : Γ.V, Q v v = (PaperLib.HarmonicCover.valency Γ v : ℤ) := fun v ↦ by
      dsimp [Q]
      rw [valencyMatrixInt_apply_self, PaperLib.HarmonicCover.valency_def,
        PaperLib.HarmonicCover.tangentSet_def]
      rfl
    simp_rw [hQ_val, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hhand := PaperLib.HarmonicCover.sum_valency_eq_two_mul_card_edge Γ
    rw [finsum_eq_sum_of_fintype] at hhand
    have hgen := PaperLib.HarmonicCover.genus_add_card_V_eq Γ hConn
    rw [Nat.card_eq_fintype_card (α := Γ.V)] at hgen
    have hcast :
        (∑ v : Γ.V, (PaperLib.HarmonicCover.valency Γ v : ℤ)) =
          2 * (Nat.card Γ.Edge : ℤ) := by
      exact_mod_cast hhand
    omega
  have hcoeff0_Y2 : ∀ q : Polynomial ℤ, (Y ^ 2 * q).coeff 0 = 0 := fun q ↦ by
    dsimp [Y]; rw [sq, mul_assoc, Polynomial.coeff_X_mul_zero]
  have hcoeff1_Y2 : ∀ q : Polynomial ℤ, (Y ^ 2 * q).coeff 1 = 0 := fun q ↦ by
    dsimp [Y]; rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
  rw [hcomp_eq, hdet_M, ht_tot, hrem]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.coeff_sub, hcoeff0_Y2, sub_zero]
    rw [show M₁₁.det * (Y * Polynomial.C (∑ v : Γ.V, (Q v v - 2)) +
        Y ^ 2 * Polynomial.C (∑ v : Γ.V, (Q v v - 1))) =
      Y * (M₁₁.det * (Polynomial.C (∑ v : Γ.V, (Q v v - 2)) +
        Y * Polynomial.C (∑ v : Γ.V, (Q v v - 1)))) by ring]
    exact Polynomial.coeff_X_mul_zero _
  · rw [Polynomial.coeff_sub, hcoeff1_Y2, sub_zero]
    rw [show M₁₁.det * (Y * Polynomial.C (∑ v : Γ.V, (Q v v - 2)) +
        Y ^ 2 * Polynomial.C (∑ v : Γ.V, (Q v v - 1))) =
      Y * (Polynomial.C (∑ v : Γ.V, (Q v v - 2)) * M₁₁.det) +
        Y ^ 2 * (Polynomial.C (∑ v : Γ.V, (Q v v - 1)) * M₁₁.det) by ring,
      Polynomial.coeff_add, hcoeff1_Y2, add_zero]
    dsimp [Y]; rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hsum_val, hM₁₁_coeff0]

private lemma iharaZetaInvPoly_taylor_key_rel (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] (hConn : Γ.Connected) :
    ∃ D : Polynomial ℤ,
      D.coeff 0 = 2 * ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) *
          (Nat.card (JacobianGroup Γ) : ℤ) ∧
        (-(Polynomial.C 2 + Polynomial.X)) * (Γ.iharaZetaInvPoly.comp (1 + Polynomial.X)) =
          Polynomial.X ^ PaperLib.HarmonicCover.genus Γ *
            ((-(Polynomial.C 2 + Polynomial.X)) ^ PaperLib.HarmonicCover.genus Γ * D) := by
  have ⟨hm0, hm1⟩ := Γ.bassMatrixDetPoly_comp_one_add_X_coeffs hConn
  obtain ⟨D, hD⟩ := Polynomial.X_dvd_iff.mpr hm0
  have hD0 : D.coeff 0 =
      2 * ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) * (Nat.card (JacobianGroup Γ) : ℤ) := by
    rwa [hD, Polynomial.coeff_X_mul] at hm1
  have hbass := congrArg (fun p : Polynomial ℤ ↦ p.comp (1 + Polynomial.X))
    Γ.iharaZetaInvPoly_bass_finite
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp] at hbass
  let P := Γ.iharaZetaInvPoly.comp (1 + Polynomial.X)
  let U : Polynomial ℤ := (-Polynomial.X) * (Polynomial.C 2 + Polynomial.X)
  have h1X2 : (1 - (1 + Polynomial.X) ^ 2 : Polynomial ℤ) = U := by
    dsimp [U]; rw [show (Polynomial.C 2 : Polynomial ℤ) = 2 from rfl]; ring
  have _ : Nonempty Γ.V := (Γ.connected_iff.mp hConn).1
  have hVpos : 1 ≤ Nat.card Γ.V := Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')
  have hgen := PaperLib.HarmonicCover.genus_add_card_V_eq Γ hConn
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval (1 : ℤ)) h0; dsimp [U] at this; simp at this
  change (1 - (1 + Polynomial.X) ^ 2) ^ Nat.card Γ.V * P =
    (1 - (1 + Polynomial.X) ^ 2) ^ Nat.card Γ.Edge * (Γ.bassMatrixDetPoly.comp (1 + Polynomial.X))
    at hbass
  rw [h1X2, hD, show Nat.card Γ.V = (Nat.card Γ.V - 1) + 1 by omega,
    show Nat.card Γ.Edge = (Nat.card Γ.V - 1) + PaperLib.HarmonicCover.genus Γ by omega,
    pow_add, pow_one, pow_add,
    mul_assoc (U ^ (Nat.card Γ.V - 1)), mul_assoc (U ^ (Nat.card Γ.V - 1))] at hbass
  have hcancel1 := mul_left_cancel₀ (pow_ne_zero (Nat.card Γ.V - 1) hU_ne) hbass
  have hU_fac : U = Polynomial.X * (-(Polynomial.C 2 + Polynomial.X)) := by dsimp [U]; ring
  refine ⟨D, hD0, mul_left_cancel₀ Polynomial.X_ne_zero ?_⟩
  calc Polynomial.X * ((-(Polynomial.C 2 + Polynomial.X)) * P)
      = U * P := by rw [hU_fac, mul_assoc]
    _ = U ^ PaperLib.HarmonicCover.genus Γ * (Polynomial.X * D) := hcancel1
    _ = Polynomial.X * (Polynomial.X ^ PaperLib.HarmonicCover.genus Γ *
          ((-(Polynomial.C 2 + Polynomial.X)) ^ PaperLib.HarmonicCover.genus Γ * D)) := by
        rw [hU_fac, mul_pow]; ring

/-- **Northshield's Vanishing Order at `s = 1`**: for a connected finite Serre graph `Γ`, the
Taylor expansion `Γ.iharaZetaInvPoly.comp (1 + X)` at `s = 1` vanishes to order at least
`PaperLib.HarmonicCover.genus Γ`, i.e., its `k`-th coefficient is `0` for all
`k < PaperLib.HarmonicCover.genus Γ`. -/
theorem iharaZetaInvPoly_taylor_coeff_lt_genus (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] (hConn : Γ.Connected)
    {k : ℕ} (hk : k < PaperLib.HarmonicCover.genus Γ) :
    (Γ.iharaZetaInvPoly.comp (1 + Polynomial.X)).coeff k = 0 := by
  obtain ⟨D, _, hcancelX⟩ := Γ.iharaZetaInvPoly_taylor_key_rel hConn
  let P := Γ.iharaZetaInvPoly.comp (1 + Polynomial.X)
  change P.coeff k = 0
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have heq_k := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) hcancelX
    change ((-(Polynomial.C 2 + Polynomial.X)) * P).coeff k = _ at heq_k
    have hexp : (-(Polynomial.C 2 + Polynomial.X)) * P =
        Polynomial.C (-2) * P - Polynomial.X * P := by
      rw [map_neg, show (Polynomial.C (2 : ℤ) : Polynomial ℤ) = 2 from rfl]; ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] at heq_k
    simp only [Nat.not_le.mpr hk, ↓reduceIte] at heq_k
    rcases k with _ | k'
    · simp at heq_k; omega
    · have hk'_zero := ih k' (Nat.lt_succ_self k') (Nat.lt_trans (Nat.lt_succ_self k') hk)
      rw [Polynomial.coeff_X_mul, hk'_zero] at heq_k
      omega

/-- **Northshield's Class-Number Formula at `s = 1` (Exact Taylor Coefficient)**: for a connected
finite Serre graph `Γ`, the `PaperLib.HarmonicCover.genus Γ`-th Taylor coefficient of
`Γ.iharaZetaInvPoly` at `s = 1` is `2 ^ g * (-1) ^ (g + 1) * (g - 1) * Nat.card (JacobianGroup Γ)`
where `g = PaperLib.HarmonicCover.genus Γ`. -/
theorem iharaZetaInvPoly_taylor_coeff_genus (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] (hConn : Γ.Connected) :
    (Γ.iharaZetaInvPoly.comp (1 + Polynomial.X)).coeff (PaperLib.HarmonicCover.genus Γ) =
      2 ^ PaperLib.HarmonicCover.genus Γ * (-1) ^ (PaperLib.HarmonicCover.genus Γ + 1) *
        ((PaperLib.HarmonicCover.genus Γ : ℤ) - 1) * (Nat.card (JacobianGroup Γ) : ℤ) := by
  obtain ⟨D, hD0, hcancelX⟩ := Γ.iharaZetaInvPoly_taylor_key_rel hConn
  let P := Γ.iharaZetaInvPoly.comp (1 + Polynomial.X)
  have heq_g :=
    congrArg (fun p : Polynomial ℤ ↦ p.coeff (PaperLib.HarmonicCover.genus Γ)) hcancelX
  change ((-(Polynomial.C 2 + Polynomial.X)) * P).coeff (PaperLib.HarmonicCover.genus Γ) = _
    at heq_g
  have hcoeff_lhs :
      ((-(Polynomial.C 2 + Polynomial.X)) * P).coeff (PaperLib.HarmonicCover.genus Γ) =
        -2 * P.coeff (PaperLib.HarmonicCover.genus Γ) := by
    have hexp : (-(Polynomial.C 2 + Polynomial.X)) * P =
        Polynomial.C (-2) * P - Polynomial.X * P := by
      rw [map_neg, show (Polynomial.C (2 : ℤ) : Polynomial ℤ) = 2 from rfl]; ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases hg : PaperLib.HarmonicCover.genus Γ with _ | g'
    · simp
    · rw [Polynomial.coeff_X_mul]
      have h0 := Γ.iharaZetaInvPoly_taylor_coeff_lt_genus hConn (k := g') (by omega)
      change P.coeff g' = 0 at h0; rw [h0, sub_zero]
  have hcoeff_rhs : (Polynomial.X ^ PaperLib.HarmonicCover.genus Γ *
      ((-(Polynomial.C 2 + Polynomial.X)) ^ PaperLib.HarmonicCover.genus Γ * D)).coeff
        (PaperLib.HarmonicCover.genus Γ) =
      (-2) ^ PaperLib.HarmonicCover.genus Γ * D.coeff 0 := by
    have hshift := Polynomial.coeff_X_pow_mul
      ((-(Polynomial.C 2 + Polynomial.X)) ^ PaperLib.HarmonicCover.genus Γ * D)
      (PaperLib.HarmonicCover.genus Γ) 0
    rw [zero_add] at hshift
    rw [hshift, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero D]; simp
  rw [hcoeff_lhs, hcoeff_rhs, hD0] at heq_g
  apply mul_left_cancel₀ (by decide : (-2 : ℤ) ≠ 0)
  rw [heq_g, pow_succ (-1 : ℤ),
    show (-2 : ℤ) ^ PaperLib.HarmonicCover.genus Γ =
        (-1 : ℤ) ^ PaperLib.HarmonicCover.genus Γ * 2 ^ PaperLib.HarmonicCover.genus Γ by
      rw [← mul_pow]; ring_nf]
  ring

/-- **Northshield's Class-Number Formula at `s = 1` (Complex Asymptotic Form)**: for any connected
finite Serre graph `Γ`, as `s → 1` in `ℂ`,
`Γ.iharaZetaInv s = 2^g (-1)^{g+1} (g - 1) |Jac(Γ)| (s - 1)^g + O((s - 1)^{g + 1})`. -/
theorem iharaZetaInv_isBigO_sub_one (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] (hConn : Γ.Connected) :
    (fun s : ℂ ↦ Γ.iharaZetaInv s -
        2 ^ PaperLib.HarmonicCover.genus Γ * (-1) ^ (PaperLib.HarmonicCover.genus Γ + 1) *
          ((PaperLib.HarmonicCover.genus Γ : ℂ) - 1) *
          (Nat.card (JacobianGroup Γ) : ℂ) * (s - 1) ^ PaperLib.HarmonicCover.genus Γ) =O[nhds 1]
      (fun s : ℂ ↦ (s - 1) ^ (PaperLib.HarmonicCover.genus Γ + 1)) := by
  let P : Polynomial ℤ := Γ.iharaZetaInvPoly.comp (1 + Polynomial.X)
  let M_mon : Polynomial ℤ := Polynomial.X ^ (PaperLib.HarmonicCover.genus Γ + 1)
  let R_rem : Polynomial ℤ := P %ₘ M_mon
  let Q_quot : Polynomial ℤ := P /ₘ M_mon
  have hdiv : R_rem + M_mon * Q_quot = P := Polynomial.modByMonic_add_div P M_mon
  have hrem_eq : R_rem =
      Polynomial.C (P.coeff (PaperLib.HarmonicCover.genus Γ)) *
        Polynomial.X ^ PaperLib.HarmonicCover.genus Γ := by
    ext k
    have hcoeff_div := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) hdiv
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hcoeff_div
    by_cases hk_lt : k < PaperLib.HarmonicCover.genus Γ + 1
    · simp only [Nat.not_le.mpr hk_lt, ↓reduceIte, add_zero] at hcoeff_div
      rw [hcoeff_div, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hlt | rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ (hlt.ne h).elim, mul_zero]
        exact Γ.iharaZetaInvPoly_taylor_coeff_lt_genus hConn hlt
      · simp
    · have hdeg := Polynomial.degree_modByMonic_lt P
        (Polynomial.monic_X_pow (PaperLib.HarmonicCover.genus Γ + 1))
      rw [Polynomial.degree_X_pow] at hdeg
      rw [Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hk_lt))),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [show k ≠ PaperLib.HarmonicCover.genus Γ by omega]
  have hPg : (P.coeff (PaperLib.HarmonicCover.genus Γ) : ℂ) =
      2 ^ PaperLib.HarmonicCover.genus Γ * (-1) ^ (PaperLib.HarmonicCover.genus Γ + 1) *
        ((PaperLib.HarmonicCover.genus Γ : ℂ) - 1) *
        (Nat.card (JacobianGroup Γ) : ℂ) := by
    have hg := Γ.iharaZetaInvPoly_taylor_coeff_genus hConn
    change P.coeff (PaperLib.HarmonicCover.genus Γ) = _ at hg; rw [hg]; push_cast; ring
  have hdiff_eq : ∀ s : ℂ, Γ.iharaZetaInv s -
        2 ^ PaperLib.HarmonicCover.genus Γ * (-1) ^ (PaperLib.HarmonicCover.genus Γ + 1) *
          ((PaperLib.HarmonicCover.genus Γ : ℂ) - 1) *
          (Nat.card (JacobianGroup Γ) : ℂ) * (s - 1) ^ PaperLib.HarmonicCover.genus Γ =
      Polynomial.aeval (s - 1) Q_quot *
        (s - 1) ^ (PaperLib.HarmonicCover.genus Γ + 1) := fun s ↦ by
    have haeval_P : Γ.iharaZetaInv s = Polynomial.aeval (s - 1) P := by
      rw [Γ.iharaZetaInv_eq_aeval_iharaZetaInvPoly s]; dsimp [P]
      rw [Polynomial.aeval_comp]; congr 1; simp
    rw [haeval_P, ← hdiv, map_add, hrem_eq, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, eq_intCast, map_mul, map_pow, Polynomial.aeval_X, ← hPg]
    ring
  simp_rw [hdiff_eq]
  have hcont : ContinuousAt (fun s : ℂ ↦ Polynomial.aeval (s - 1) Q_quot) 1 :=
    ((Polynomial.continuous_aeval Q_quot).comp (continuous_id.sub continuous_const)).continuousAt
  exact (hcont.isBigO.mul
    (Asymptotics.isBigO_refl
      (fun s : ℂ ↦ (s - 1) ^ (PaperLib.HarmonicCover.genus Γ + 1)) (nhds 1))).congr'
    (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall fun _ ↦ one_mul _)

end Northshield

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- A rose on a finite petal type has finitely many darts. -/
local instance instFiniteRoseDartIhara (α : Type*) [Finite α] : Finite (rose α).E :=
  inferInstanceAs (Finite (α × Bool))

/-- Concrete witness on the 1-vertex 1-loop bouquet `rose Unit`: `genus = 1`,
`iharaZetaInvPoly = (1 - X)^2`, its constant Taylor term at `s = 1` vanishes, and its linear
Taylor coefficient at `s = 1` equals `0`, matching `2^1 * (-1)^2 * (1 - 1) * 1 = 0`. -/
theorem rose_unit_ihara_witness :
    PaperLib.HarmonicCover.genus (rose Unit) = 1 ∧
      (rose Unit).iharaZetaInvPoly = (1 - Polynomial.X) ^ 2 ∧
      ((rose Unit).iharaZetaInvPoly.comp (1 + Polynomial.X)).coeff 0 = 0 ∧
      ((rose Unit).iharaZetaInvPoly.comp (1 + Polynomial.X)).coeff 1 = 0 := by
  have hcardE : Nat.card (rose Unit).E = 2 := by
    change Nat.card (Unit × Bool) = 2; rw [Nat.card_eq_fintype_card]; rfl
  have hcardEdge : Nat.card (rose Unit).Edge = 1 := by
    have := PaperLib.HarmonicCover.card_E_eq_two_mul_card_edge (rose Unit); omega
  have hcardV : Nat.card (rose Unit).V = 1 := by
    change Nat.card Unit = 1; rw [Nat.card_eq_fintype_card]; rfl
  have hgen : PaperLib.HarmonicCover.genus (rose Unit) = 1 := by
    rw [PaperLib.HarmonicCover.genus_def, hcardEdge, hcardV]
  have hbass := (rose Unit).iharaZetaInvPoly_bass
  rw [hcardV, hcardEdge] at hbass
  have hc_ne : ((1 : Polynomial ℤ) - Polynomial.X ^ 2) ^ 1 ≠ 0 := by
    rw [pow_one]; exact fun h0 ↦ by have := congrArg (Polynomial.eval (0 : ℤ)) h0; simp at this
  have hpoly : (rose Unit).iharaZetaInvPoly = (1 - Polynomial.X) ^ 2 := by
    rw [mul_left_cancel₀ hc_ne hbass, Matrix.det_unique]
    have ⟨hval, hadj, _⟩ := rose_unit_valency_adj_laplacian
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul]
    change (1 : Polynomial ℤ) - Polynomial.X * Polynomial.C (adjMatrixInt (rose Unit) () ()) +
      Polynomial.X ^ 2 * (Polynomial.C (valencyMatrixInt (rose Unit) () ()) - 1) = _
    rw [hadj, hval, show (Polynomial.C (2 : ℤ) : Polynomial ℤ) = 2 from rfl]; ring
  have h1 := (rose Unit).iharaZetaInvPoly_taylor_coeff_genus (rose_connected Unit)
  rw [hgen] at h1
  exact ⟨hgen, hpoly, (rose Unit).iharaZetaInvPoly_taylor_coeff_lt_genus (rose_connected Unit)
    (by rw [hgen]; decide), by simpa using h1⟩

/-- Concrete witness on the 2-vertex 3-edge `thetaGraph`: `genus = 2`, `|Jac(thetaGraph)| = 3`,
Taylor coefficients at `s = 1` satisfy `coeff 0 = 0`, `coeff 1 = 0`, and `coeff 2 = -12`
(matching `2^2 * (-1)^3 * (2 - 1) * 3 = -12`), and
`thetaGraph.iharaZetaInv s + 12 * (s - 1)^2 = O((s - 1)^3)` near `s = 1`. -/
theorem thetaGraph_ihara_witness :
    PaperLib.HarmonicCover.genus thetaGraph = 2 ∧
      (thetaGraph.iharaZetaInvPoly.comp (1 + Polynomial.X)).coeff 0 = 0 ∧
      (thetaGraph.iharaZetaInvPoly.comp (1 + Polynomial.X)).coeff 1 = 0 ∧
      (thetaGraph.iharaZetaInvPoly.comp (1 + Polynomial.X)).coeff 2 = -12 ∧
      ((fun s : ℂ ↦ thetaGraph.iharaZetaInv s + 12 * (s - 1) ^ 2) =O[nhds 1]
        (fun s : ℂ ↦ (s - 1) ^ 3)) := by
  have hcardEdge : Nat.card thetaGraph.Edge = 3 := by
    rw [Nat.card_congr thetaGraphEdgeEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcardV : Nat.card thetaGraph.V = 2 := by
    change Nat.card Bool = 2; rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hgen : PaperLib.HarmonicCover.genus thetaGraph = 2 := by
    rw [PaperLib.HarmonicCover.genus_def, hcardEdge, hcardV]
  have hjac : Nat.card (JacobianGroup thetaGraph) = 3 := natCard_thetaGraph_jacobianGroup
  have hc2 : (thetaGraph.iharaZetaInvPoly.comp (1 + Polynomial.X)).coeff 2 = -12 := by
    have h := thetaGraph.iharaZetaInvPoly_taylor_coeff_genus thetaGraph_connected
    rw [hgen, hjac] at h; norm_num at h; exact h
  have hbigO : (fun s : ℂ ↦ thetaGraph.iharaZetaInv s + 12 * (s - 1) ^ 2) =O[nhds 1]
      (fun s : ℂ ↦ (s - 1) ^ 3) := by
    have h := thetaGraph.iharaZetaInv_isBigO_sub_one thetaGraph_connected
    rw [hgen, hjac] at h; refine h.congr_left fun s ↦ ?_; push_cast; ring
  exact ⟨hgen,
    thetaGraph.iharaZetaInvPoly_taylor_coeff_lt_genus thetaGraph_connected (by rw [hgen]; decide),
    thetaGraph.iharaZetaInvPoly_taylor_coeff_lt_genus thetaGraph_connected (by rw [hgen]; decide),
    hc2, hbigO⟩

end Witnesses

end TauCeti.SerreGraph
