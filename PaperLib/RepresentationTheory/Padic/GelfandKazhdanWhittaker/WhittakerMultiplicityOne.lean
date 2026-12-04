/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Similarity.Basic
public import PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker.GelfandKazhdanInvolution
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.SmoothHeckeAlgebra
public import PaperLib.RepresentationTheory.PadicGL.Defs
public import PaperLib.RepresentationTheory.SmoothAdmissible.MatrixCoefficient
public import PaperLib.RepresentationTheory.SmoothAdmissible.Schur

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PaperLib.LinearAlgebra.Matrix.Similarity.RationalCanonical

/-!
# Gelfand–Kazhdan Whittaker Multiplicity One and Matrix Transpose Conjugacy

This module develops matrix transpose / Gelfand–Kazhdan conjugacy for `GL_n(F)`, the Schwartz–Hecke
convolution correspondence and smooth contragredient convolution, and the Gelfand–Kazhdan Whittaker
multiplicity-one theorem for irreducible admissible representations of `GL_n(F)` over a
non-Archimedean local field `F`:

* `isSimilar_transpose`, `exists_conj_eq_gkTranspose`, `exists_conj_eq_gkInvolution`: every
  matrix over a field is similar to its transpose (via invariant-factor rational canonical form and
  the anti-triangular Hankel intertwining matrix of a companion block), so every `g : GL (Fin n) F`
  is `GL_n(F)`-conjugate to `gkTranspose g` and `gkInvolution g`.
* `schwartzBruhatEquivSmoothHeckeConv`, `smoothDualConvMap`, `whittakerSpaceDualizeRepEquiv`:
  identification `𝒮(GL_n(F), ℂ) ≃ₗ[ℂ] 𝒞_c^∞(GL_n(F))`, smooth contragredient convolution
  `L_λ : 𝒮(GL_n(F), ℂ) →ₗ[ℂ] Ṽ`, and `#`-duality `Wh_ψ(π^\#) ≃ₗ[ℂ] Wh_{ψ⁻¹}(π)`.
* `whittakerGKDistribution`, `smoothBidualConvMap`,
  `finrank_whittakerSpace_le_one_of_isAdmissible_of_isGeneric_dual`,
  `finrank_whittakerSpace_le_one_of_isAdmissible_of_dualEquiv`: the Gelfand–Kazhdan `(N_n × N_n)`-
  equivariant distribution `B_{λ, μ}`, duality pairing `μ(L_λ f) = λ(R_μ f)` on admissible
  representations, and `dim_ℂ Wh_ψ(π) ≤ 1` for irreducible admissible `π` satisfying `π̃ ≃ π^\#`
  (or admitting a nonzero `(N_n, ψ_n⁻¹)`-Whittaker functional on `π̃`).

All results are proved using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `schwartzBruhatEquivSmoothHeckeConv`: `ℂ`-linear equivalence between
  `SchwartzBruhat (GL (Fin n) F) ℂ` and `SmoothHeckeConv F n`.
* `smoothDualConvMap`, `smoothBidualConvMap`: integrated smooth contragredient and bidual
  convolution maps on `SchwartzBruhat (GL (Fin n) F) ℂ`.
* `whittakerGKDistribution`: `(N_n × N_n, biUnipChar n ψ)`-equivariant Gelfand–Kazhdan
  distribution associated to Whittaker functionals on `π` and `π̃`.

## Main results

* `isSimilar_transpose`, `exists_conj_eq_gkTranspose`, `exists_conj_eq_gkInvolution`: conjugacy
  of `g` with `gkTranspose g` and `gkInvolution g` in `GL_n(F)`.
* `finrank_whittakerSpace_le_one_of_isAdmissible_of_isGeneric_dual`,
  `finrank_whittakerSpace_le_one_of_isAdmissible_of_dualEquiv`: Gelfand–Kazhdan Whittaker
  multiplicity-one theorem (`finrank ℂ (WhittakerSpace ψ π) ≤ 1`).

## References

* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n, K)` where `K` is a local
  field*, in *Lie Groups and their Representations*, Halsted Press, New York, 1975, 95–118.
* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys **31** (1976), no. 3, 1–68.
* J. A. Shalika, *The multiplicity one theorem for `GL_n`*, Ann. of Math. (2) **100** (1974),
  171–193.
-/

public section

open Function Matrix Filter MeasureTheory Polynomial
open PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
open scoped Pointwise Topology

namespace PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker

open scoped PaperLib.ZelevinskyLanglands

universe u

/-! ### 1. Matrix Transpose and Gelfand–Kazhdan Conjugacy in `GL_n(F)` -/

section TransposeConjugacy

private def companionHankelSeq {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) (k : ℕ) : R :=
  if k < d then 0
  else if k = d then 1
  else -∑ r : Fin (d + 1), companionHankelSeq d p (k - d - 1 + r.1) * p.coeff r.1
termination_by k
decreasing_by omega

private lemma companionHankelSeq_of_lt {R : Type*} [CommRing R] (d : ℕ) (p : R[X])
    {k : ℕ} (hk : k < d) : companionHankelSeq d p k = 0 := by
  rw [companionHankelSeq]
  split_ifs
  rfl

private lemma companionHankelSeq_self {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) :
    companionHankelSeq d p d = 1 := by
  rw [companionHankelSeq]
  split_ifs <;> first | rfl | omega

private lemma companionHankelSeq_succ_add {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) (m : ℕ) :
    companionHankelSeq d p (d + 1 + m) =
      -∑ r : Fin (d + 1), companionHankelSeq d p (m + r.1) * p.coeff r.1 := by
  rw [companionHankelSeq]
  split_ifs
  · omega
  · omega
  · congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show d + 1 + m - d - 1 + r.1 = m + r.1 by omega]

private def companionHankelMatrix {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦ companionHankelSeq d p (i.1 + j.1)

private lemma companionHankelMatrix_isUnit_det {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) :
    IsUnit (companionHankelMatrix d p).det := by
  let M := (companionHankelMatrix d p).submatrix (Fin.revPerm : Equiv.Perm (Fin (d + 1))) id
  have htri : M.IsUpperTriangular := by
    intro i j hij
    change companionHankelSeq d p ((Fin.revPerm i).1 + (id j).1) = 0
    have hi : i.1 < d + 1 := i.2
    have hij' : j.1 < i.1 := hij
    simp only [Fin.revPerm_apply, Fin.val_rev, id_eq]
    exact companionHankelSeq_of_lt d p (by omega)
  have hdiag : ∀ i : Fin (d + 1), M i i = 1 := fun i ↦ by
    change companionHankelSeq d p ((Fin.revPerm i).1 + (id i).1) = 1
    have hi : i.1 < d + 1 := i.2
    simp only [Fin.revPerm_apply, Fin.val_rev, id_eq]
    rw [show d + 1 - (i.1 + 1) + i.1 = d by omega, companionHankelSeq_self]
  have hM : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ ↦ hdiag i
  have hperm := Matrix.det_permute (Fin.revPerm : Equiv.Perm (Fin (d + 1)))
    (companionHankelMatrix d p)
  change M.det = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (d + 1))) : ℤ) : R) *
    (companionHankelMatrix d p).det at hperm
  rw [hM] at hperm
  exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm, ← hperm]⟩

private lemma companionHankelMatrix_mul_companion {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) :
    companionHankelMatrix d p * Matrix.companion (d + 1) p =
      (Matrix.companion (d + 1) p)ᵀ * companionHankelMatrix d p := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, companionHankelMatrix, Matrix.of_apply]
  by_cases hi : i.1 + 1 < d + 1 <;> by_cases hj : j.1 + 1 < d + 1
  · have hL : ∑ k : Fin (d + 1),
        companionHankelSeq d p (i.1 + k.1) * Matrix.companion (d + 1) p k j =
        companionHankelSeq d p (i.1 + (j.1 + 1)) := by
      rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
      · simp [Matrix.companion_apply, hj]
      · intro k _ hkj
        have hkne : k.1 ≠ j.1 + 1 := fun h ↦ hkj (Fin.ext h)
        simp [Matrix.companion_apply, hj, hkne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hR : ∑ k : Fin (d + 1),
        Matrix.companion (d + 1) p k i * companionHankelSeq d p (k.1 + j.1) =
        companionHankelSeq d p ((i.1 + 1) + j.1) := by
      rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp [Matrix.companion_apply, hi]
      · intro k _ hki
        have hkne : k.1 ≠ i.1 + 1 := fun h ↦ hki (Fin.ext h)
        simp [Matrix.companion_apply, hi, hkne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hL, hR, add_assoc, add_comm 1 j.1, ← add_assoc]
  · have hjd : j.1 = d := by omega
    have hR : ∑ k : Fin (d + 1),
        Matrix.companion (d + 1) p k i * companionHankelSeq d p (k.1 + j.1) =
        companionHankelSeq d p (d + 1 + i.1) := by
      rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp [Matrix.companion_apply, hi, hjd]; ring_nf
      · intro k _ hki
        have hkne : k.1 ≠ i.1 + 1 := fun h ↦ hki (Fin.ext h)
        simp [Matrix.companion_apply, hi, hkne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hL : ∑ k : Fin (d + 1),
        companionHankelSeq d p (i.1 + k.1) * Matrix.companion (d + 1) p k j =
        -∑ k : Fin (d + 1), companionHankelSeq d p (i.1 + k.1) * p.coeff k.1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.companion_apply, hj]
    rw [hL, hR, companionHankelSeq_succ_add]
  · have hid : i.1 = d := by omega
    have hL : ∑ k : Fin (d + 1),
        companionHankelSeq d p (i.1 + k.1) * Matrix.companion (d + 1) p k j =
        companionHankelSeq d p (d + 1 + j.1) := by
      rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
      · simp [Matrix.companion_apply, hj, hid]; ring_nf
      · intro k _ hkj
        have hkne : k.1 ≠ j.1 + 1 := fun h ↦ hkj (Fin.ext h)
        simp [Matrix.companion_apply, hj, hkne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hR : ∑ k : Fin (d + 1),
        Matrix.companion (d + 1) p k i * companionHankelSeq d p (k.1 + j.1) =
        -∑ k : Fin (d + 1), companionHankelSeq d p (j.1 + k.1) * p.coeff k.1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.companion_apply, hi, add_comm, mul_comm]
    rw [hL, hR, companionHankelSeq_succ_add]
  · have hid : i.1 = d := by omega
    have hjd : j.1 = d := by omega
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.companion_apply, hid, hjd, add_comm, mul_comm]

private lemma isSimilar_companion_transpose {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) :
    Matrix.IsSimilar (Matrix.companion n p) (Matrix.companion n p)ᵀ := by
  cases n with
  | zero =>
    rw [PaperLib.Matrix.isSimilar_iff_exists_mul_eq_mul]
    exact ⟨1, Subsingleton.elim _ _⟩
  | succ d =>
    rw [PaperLib.Matrix.isSimilar_iff_exists_mul_eq_mul]
    let H := companionHankelMatrix d p
    have hH := companionHankelMatrix_isUnit_det d p
    exact ⟨⟨H, H⁻¹, Matrix.mul_nonsing_inv H hH, Matrix.nonsing_inv_mul H hH⟩,
      companionHankelMatrix_mul_companion d p⟩

private lemma reindex_mul {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (e : α ≃ β) (A B : Matrix α α R) :
    A.reindex e e * B.reindex e e = (A * B).reindex e e := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ A (e.symm i) k * B k (e.symm j))

private lemma reindex_one {α β R : Type*} [DecidableEq α] [DecidableEq β] [Zero R] [One R]
    (e : α ≃ β) : (1 : Matrix α α R).reindex e e = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma isSimilar_blockCompanion_transpose {R : Type*} [CommRing R] {r n : ℕ}
    (m : Fin r → ℕ) (d : Fin r → R[X]) (hsum : ∑ s : Fin r, m s = n) :
    Matrix.IsSimilar (PaperLib.Matrix.blockCompanion m d hsum)
      (PaperLib.Matrix.blockCompanion m d hsum)ᵀ := by
  let U : ∀ s : Fin r, GL (Fin (m s)) R := fun s ↦
    Classical.choose ((PaperLib.Matrix.isSimilar_iff_exists_mul_eq_mul).mp
      (isSimilar_companion_transpose (m s) (d s)))
  have hU : ∀ s : Fin r, (U s).val * Matrix.companion (m s) (d s) =
      (Matrix.companion (m s) (d s))ᵀ * (U s).val := fun s ↦
    Classical.choose_spec ((PaperLib.Matrix.isSimilar_iff_exists_mul_eq_mul).mp
      (isSimilar_companion_transpose (m s) (d s)))
  let e : (Σ s : Fin r, Fin (m s)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let Gmat : Matrix (Fin n) (Fin n) R := (Matrix.blockDiagonal' fun s ↦ (U s).val).reindex e e
  let Ginv : Matrix (Fin n) (Fin n) R := (Matrix.blockDiagonal' fun s ↦ (U s).inv).reindex e e
  let G : GL (Fin n) R :=
    ⟨Gmat, Ginv,
      by
        change (Matrix.blockDiagonal' fun s ↦ (U s).val).reindex e e *
            (Matrix.blockDiagonal' fun s ↦ (U s).inv).reindex e e = 1
        rw [reindex_mul, ← Matrix.blockDiagonal'_mul]
        simp_rw [Units.val_inv]
        rw [show (fun k ↦ (1 : Matrix (Fin (m k)) (Fin (m k)) R)) = 1 from rfl,
          Matrix.blockDiagonal'_one, reindex_one],
      by
        change (Matrix.blockDiagonal' fun s ↦ (U s).inv).reindex e e *
            (Matrix.blockDiagonal' fun s ↦ (U s).val).reindex e e = 1
        rw [reindex_mul, ← Matrix.blockDiagonal'_mul]
        simp_rw [Units.inv_val]
        rw [show (fun k ↦ (1 : Matrix (Fin (m k)) (Fin (m k)) R)) = 1 from rfl,
          Matrix.blockDiagonal'_one, reindex_one]⟩
  rw [PaperLib.Matrix.isSimilar_iff_exists_mul_eq_mul]
  refine ⟨G, ?_⟩
  rw [PaperLib.Matrix.blockCompanion_def, Matrix.transpose_reindex]
  change (Matrix.blockDiagonal' fun s ↦ (U s).val).reindex e e *
      (Matrix.blockDiagonal' fun s ↦ Matrix.companion (m s) (d s)).reindex e e =
    (Matrix.blockDiagonal' fun s ↦ Matrix.companion (m s) (d s))ᵀ.reindex e e *
      (Matrix.blockDiagonal' fun s ↦ (U s).val).reindex e e
  rw [reindex_mul, reindex_mul, ← Matrix.blockDiagonal'_mul,
    Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
  congr 1
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst hst
    simp only [Matrix.blockDiagonal'_apply_eq]
    exact congrFun (congrFun (hU s) i) j
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hst]

/-- Over any field `F`, every square matrix `A : Matrix (Fin n) (Fin n) F` is similar to its
transpose `Aᵀ`. -/
theorem isSimilar_transpose {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    Matrix.IsSimilar A Aᵀ := by
  obtain ⟨r, m, d, hsum, _, _, _, _, _, hsim⟩ :=
    PaperLib.Matrix.exists_isSimilar_blockCompanion A
  have hsimT : Matrix.IsSimilar (PaperLib.Matrix.blockCompanion m d hsum)ᵀ Aᵀ := by
    rw [PaperLib.Matrix.isSimilar_iff_exists_mul_eq_mul] at hsim ⊢
    obtain ⟨g, hg⟩ := hsim
    refine ⟨gkTranspose g, ?_⟩
    rw [coe_gkTranspose, ← Matrix.transpose_mul, ← Matrix.transpose_mul, hg]
  exact hsim.trans ((isSimilar_blockCompanion_transpose m d hsum).trans hsimT)

/-- Over any field `F`, every element `g : GL (Fin n) F` is conjugate in `GL (Fin n) F` to
`gkTranspose g`. -/
theorem exists_conj_eq_gkTranspose {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) :
    ∃ x : GL (Fin n) F, x * g * x⁻¹ = gkTranspose g := by
  obtain ⟨x, hx⟩ := (PaperLib.Matrix.isSimilar_iff_exists_mul_eq_mul).mp (isSimilar_transpose g.val)
  refine ⟨x, Units.ext ?_⟩
  change x.val * g.val * x.inv = g.valᵀ
  rw [hx, Matrix.mul_assoc, x.val_inv, Matrix.mul_one]

/-- Over any field `F`, every element `g : GL (Fin n) F` is conjugate in `GL (Fin n) F` to
`gkInvolution g`. -/
theorem exists_conj_eq_gkInvolution {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) :
    ∃ x : GL (Fin n) F, x * g * x⁻¹ = gkInvolution g := by
  obtain ⟨x, hx⟩ := exists_conj_eq_gkTranspose g
  refine ⟨PadicGL.antiDiagUnit F n * x, ?_⟩
  rw [_root_.mul_inv_rev, PadicGL.antiDiagUnit_inv]
  calc (PadicGL.antiDiagUnit F n * x) * g * (x⁻¹ * PadicGL.antiDiagUnit F n)
      = PadicGL.antiDiagUnit F n * (x * g * x⁻¹) * PadicGL.antiDiagUnit F n := by group
    _ = gkInvolution g := by rw [hx, gkInvolution_def]

end TransposeConjugacy

/-! ### 2. Schwartz–Hecke Convolution, Translations, and `#`-Duality -/

section SchwartzHeckeAndDualConv

/-- Every `SchwartzBruhat` function on a nonarchimedean locally compact Hausdorff group is
bi-invariant under some compact open subgroup. -/
theorem exists_compact_openSubgroup_biinvariant {H : Type*} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] (φ : SchwartzBruhat H ℂ) :
    ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
      ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ x : H, φ (k₁ * x * k₂) = φ x := by
  obtain ⟨K₁, hK₁c, hK₁⟩ := exists_compact_openSubgroup_left_invariant φ
  let φinv : SchwartzBruhat H ℂ := SchwartzBruhat.compHomeomorph (Homeomorph.inv H) φ
  obtain ⟨K₂, _, hK₂⟩ := exists_compact_openSubgroup_left_invariant φinv
  let K : OpenSubgroup H := K₁ ⊓ K₂
  refine ⟨K, hK₁c.of_isClosed_subset K.isClosed Set.inter_subset_left, fun k₁ hk₁ k₂ hk₂ x ↦ ?_⟩
  have h1 : φ (k₁ * (x * k₂)) = φ (x * k₂) := hK₁ k₁ hk₁.1 (x * k₂)
  have h2 : φ (x * k₂) = φ x := by
    have hinv := hK₂ k₂⁻¹ (K₂.inv_mem hk₂.2) x⁻¹
    simpa [φinv, _root_.mul_inv_rev] using hinv
  simpa only [mul_assoc] using h1.trans h2

section GLHeckeConv

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

/-- Linear embedding `SchwartzBruhat (GL (Fin n) F) ℂ →ₗ[ℂ] SmoothHeckeConv F n`. -/
@[expose] noncomputable def schwartzBruhatToSmoothHecke :
    SchwartzBruhat (GL (Fin n) F) ℂ →ₗ[ℂ] SmoothHeckeConv F n where
  toFun f :=
    ⟨f,
      let _ := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
      let _ := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
      let _ := nonarchimedeanGroup_gl F n
      exists_compact_openSubgroup_biinvariant f,
      f.hasCompactSupport⟩
  map_add' _ _ := SmoothHeckeConv.ext fun _ ↦ rfl
  map_smul' _ _ := SmoothHeckeConv.ext fun _ ↦ rfl

@[simp]
lemma coe_schwartzBruhatToSmoothHecke (f : SchwartzBruhat (GL (Fin n) F) ℂ) :
    (schwartzBruhatToSmoothHecke f : GL (Fin n) F → ℂ) = f := rfl

/-- Canonical `ℂ`-linear equivalence `SchwartzBruhat (GL (Fin n) F) ℂ ≃ₗ[ℂ] SmoothHeckeConv F n`.
-/
@[expose] noncomputable def schwartzBruhatEquivSmoothHeckeConv :
    SchwartzBruhat (GL (Fin n) F) ℂ ≃ₗ[ℂ] SmoothHeckeConv F n where
  toLinearMap := schwartzBruhatToSmoothHecke
  invFun f :=
    { toFun := f
      isLocallyConstant' := by
        rw [IsLocallyConstant.iff_exists_open]
        intro x
        obtain ⟨K, _, hK⟩ := f.exists_compact_open_biinvariant
        refine ⟨(Homeomorph.mulLeft x) '' (K : Set (GL (Fin n) F)),
          (Homeomorph.mulLeft x).isOpenMap _ K.isOpen, ⟨1, K.one_mem, mul_one x⟩, ?_⟩
        rintro _ ⟨k, hk, rfl⟩
        change f (x * k) = f x
        simpa only [one_mul] using hK 1 K.one_mem k hk x
      hasCompactSupport' := f.hasCompactSupport }
  left_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv _ := SmoothHeckeConv.ext fun _ ↦ rfl

@[simp]
lemma schwartzBruhatEquivSmoothHeckeConv_apply (f : SchwartzBruhat (GL (Fin n) F) ℂ) :
    schwartzBruhatEquivSmoothHeckeConv f = schwartzBruhatToSmoothHecke f := by
  dsimp only [schwartzBruhatEquivSmoothHeckeConv]
  exact SmoothHeckeConv.ext fun _ ↦ rfl

lemma isLocallyConstant_rep_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (v : V) :
    IsLocallyConstant (fun g : GL (Fin n) F ↦ ρ g v) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  obtain ⟨U, hU⟩ := Representation.isSmooth_iff.mp hρ v
  refine ⟨(Homeomorph.mulLeft g) '' (U : Set (GL (Fin n) F)),
    (Homeomorph.mulLeft g).isOpenMap _ U.isOpen, ⟨1, U.one_mem, mul_one g⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  change ρ (g * u) v = ρ g v
  rw [map_mul, mul_apply_eq_comp, hU u hu]

lemma linear_apply_smoothConvAction_eq_integral {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth)
    (ξ : V →ₗ[ℂ] ℂ) (f : SchwartzBruhat (GL (Fin n) F) ℂ) (v : V) :
    ξ (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v) =
      @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
        (fun g ↦ f g * ξ (ρ g v)) := by
  classical
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  obtain ⟨K₁, _, hK₁⟩ := exists_compact_openSubgroup_biinvariant f
  obtain ⟨U, hU⟩ := Representation.isSmooth_iff.mp hρ v
  obtain ⟨K, hKc, hK_sub⟩ := Representation.exists_compact_openSubgroup_subset
    ((K₁.isOpen.inter U.isOpen).mem_nhds ⟨K₁.one_mem, U.one_mem⟩)
  have hfR : ∀ g : GL (Fin n) F, ∀ k ∈ K, f (g * k) = f g := fun g k hk ↦ by
    simpa using hK₁ 1 K₁.one_mem k (hK_sub hk).1 g
  have hvK : ∀ k ∈ K, ρ k v = v := fun k hk ↦ hU k (hK_sub hk).2
  have hSupp_fin : {q : GL (Fin n) F ⧸ K.toSubgroup | f q.out ≠ 0}.Finite := by
    obtain ⟨t, _, ht_fin, ht_cov⟩ := f.isCompact_tsupport.elim_finite_subcover_image
      (fun g _ ↦ (Homeomorph.mulLeft g).isOpenMap _ K.isOpen)
      fun g hg ↦ Set.mem_biUnion hg ⟨1, K.one_mem, by simp⟩
    refine (ht_fin.image (QuotientGroup.mk : GL (Fin n) F → _)).subset fun q hq ↦ ?_
    obtain ⟨g, hg, k, hk, hkq⟩ := Set.mem_iUnion₂.mp (ht_cov (subset_tsupport _ hq))
    refine ⟨g, hg, ?_⟩
    have hkq' : g * k = q.out := hkq
    rw [← QuotientGroup.out_eq' q]
    exact QuotientGroup.eq.mpr (by rw [← hkq', inv_mul_cancel_left]; exact hk)
  let S : Finset (GL (Fin n) F ⧸ K.toSubgroup) := hSupp_fin.toFinset
  have hS : ∀ q : GL (Fin n) F ⧸ K.toSubgroup, f q.out ≠ 0 → q ∈ S :=
    fun q hq ↦ hSupp_fin.mem_toFinset.mpr hq
  rw [smoothConvAction_eq_sum ρ hρ (schwartzBruhatToSmoothHecke f) v K hKc hfR hvK S hS,
    map_sum]
  have hInt := integral_glHaarMeasure_of_right_coset_finset (F := F) K hKc Quotient.out
    QuotientGroup.mk (fun q g ↦ by
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, eq_comm]
      exact ⟨fun h ↦ (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr h),
        fun h ↦ QuotientGroup.eq.mp ((QuotientGroup.out_eq' q).trans h)⟩)
    (fun g ↦ f g * ξ (ρ g v))
    (fun g k hk ↦ by
      rw [hfR g k hk, map_mul, mul_apply_eq_comp, hvK k hk])
    S (fun g hg ↦ hS (QuotientGroup.mk g) (by
      have hmk : g⁻¹ * (QuotientGroup.mk g : GL (Fin n) F ⧸ K.toSubgroup).out ∈ K :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
      rw [show (QuotientGroup.mk g : GL (Fin n) F ⧸ K.toSubgroup).out =
        g * (g⁻¹ * (QuotientGroup.mk g : GL (Fin n) F ⧸ K.toSubgroup).out) by group,
        hfR g _ hmk]
      exact fun h0 ↦ hg (mul_eq_zero_of_left h0 _)))
  rw [hInt]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [map_smul, smul_eq_mul, coe_schwartzBruhatToSmoothHecke]

lemma integrable_schwartzBruhat_mul_linear_rep {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (ξ : V →ₗ[ℂ] ℂ)
    (f : SchwartzBruhat (GL (Fin n) F) ℂ) (v : V) :
    Continuous (fun g : GL (Fin n) F ↦ f g * ξ (ρ g v)) ∧
      HasCompactSupport (fun g : GL (Fin n) F ↦ f g * ξ (ρ g v)) :=
  ⟨f.continuous.mul (((isLocallyConstant_rep_apply ρ hρ v).comp ξ).continuous),
    f.hasCompactSupport.mul_right⟩

/-- Left translation `L_g f (x) = f (g⁻¹ * x)` on `SchwartzBruhat (GL (Fin n) F) ℂ`. -/
@[expose] def glLeftTranslate (g : GL (Fin n) F) :
    SchwartzBruhat (GL (Fin n) F) ℂ ≃ₗ[ℂ] SchwartzBruhat (GL (Fin n) F) ℂ :=
  SchwartzBruhat.compHomeomorph (Homeomorph.mulLeft g⁻¹)

@[simp]
lemma glLeftTranslate_apply (g : GL (Fin n) F) (f : SchwartzBruhat (GL (Fin n) F) ℂ)
    (x : GL (Fin n) F) : glLeftTranslate g f x = f (g⁻¹ * x) := rfl

/-- Right translation `R_g f (x) = f (x * g)` on `SchwartzBruhat (GL (Fin n) F) ℂ`. -/
@[expose] def glRightTranslate (g : GL (Fin n) F) :
    SchwartzBruhat (GL (Fin n) F) ℂ ≃ₗ[ℂ] SchwartzBruhat (GL (Fin n) F) ℂ :=
  SchwartzBruhat.compHomeomorph (Homeomorph.mulRight g)

@[simp]
lemma glRightTranslate_apply (g : GL (Fin n) F) (f : SchwartzBruhat (GL (Fin n) F) ℂ)
    (x : GL (Fin n) F) : glRightTranslate g f x = f (x * g) := rfl

/-- Inversion `f^∨ (x) = f (x⁻¹)` on `SchwartzBruhat (GL (Fin n) F) ℂ`. -/
@[expose] def glInvSchwartz :
    SchwartzBruhat (GL (Fin n) F) ℂ ≃ₗ[ℂ] SchwartzBruhat (GL (Fin n) F) ℂ :=
  SchwartzBruhat.compHomeomorph (Homeomorph.inv (GL (Fin n) F))

@[simp]
lemma glInvSchwartz_apply (f : SchwartzBruhat (GL (Fin n) F) ℂ) (x : GL (Fin n) F) :
    (glInvSchwartz (F := F) (n := n) f) x = f x⁻¹ := rfl

lemma smoothConvAction_glLeftTranslate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth)
    (g : GL (Fin n) F) (f : SchwartzBruhat (GL (Fin n) F) ℂ) (v : V) :
    smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke (glLeftTranslate g f)) v =
      ρ g (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v) := by
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  by_contra hne
  obtain ⟨φ, hφ⟩ := hρ.exists_smoothDual_apply_ne_zero (sub_ne_zero.mpr hne)
  apply hφ
  rw [map_sub, linear_apply_smoothConvAction_eq_integral ρ hρ (φ : Module.Dual ℂ V)]
  have hR : (φ : Module.Dual ℂ V)
      (ρ g (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v)) =
      @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
        (fun x ↦ f x * (φ : Module.Dual ℂ V) (ρ (g * x) v)) := by
    change ((φ : Module.Dual ℂ V).comp (ρ g))
      (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v) = _
    rw [linear_apply_smoothConvAction_eq_integral ρ hρ ((φ : Module.Dual ℂ V).comp (ρ g))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [map_mul, mul_apply_eq_comp]
  rw [hR]
  have hmul : @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
      (fun x ↦ glLeftTranslate g f x * (φ : Module.Dual ℂ V) (ρ x v)) =
      @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
        (fun x ↦ f x * (φ : Module.Dual ℂ V) (ρ (g * x) v)) := by
    conv_rhs =>
      rw [← integral_glHaarMeasure_mul_left (F := F) n
        (fun x ↦ f x * (φ : Module.Dual ℂ V) (ρ (g * x) v)) g⁻¹]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [glLeftTranslate_apply]
  exact sub_eq_zero.mpr hmul

lemma smoothConvAction_glRightTranslate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth)
    (g : GL (Fin n) F) (f : SchwartzBruhat (GL (Fin n) F) ℂ) (v : V) :
    smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke (glRightTranslate g f)) v =
      smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) (ρ g⁻¹ v) := by
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  by_contra hne
  obtain ⟨φ, hφ⟩ := hρ.exists_smoothDual_apply_ne_zero (sub_ne_zero.mpr hne)
  apply hφ
  rw [map_sub, linear_apply_smoothConvAction_eq_integral ρ hρ (φ : Module.Dual ℂ V),
    linear_apply_smoothConvAction_eq_integral ρ hρ (φ : Module.Dual ℂ V)]
  have ⟨hc, hsupp⟩ :=
    integrable_schwartzBruhat_mul_linear_rep ρ hρ (φ : Module.Dual ℂ V) f (ρ g⁻¹ v)
  have hmul : @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
      (fun x ↦ glRightTranslate g f x * (φ : Module.Dual ℂ V) (ρ x v)) =
      @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
        (fun x ↦ f x * (φ : Module.Dual ℂ V) (ρ x (ρ g⁻¹ v))) := by
    rw [← integral_glHaarMeasure_mul_right (F := F) n hc hsupp g]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [glRightTranslate_apply, map_mul, mul_apply_eq_comp]
  exact sub_eq_zero.mpr hmul

/-- Smooth contragredient integrated convolution `L_λ : 𝒮(GL_n(F), ℂ) →ₗ[ℂ] Ṽ` associated to any
linear functional `λ : V →ₗ[ℂ] ℂ` on a smooth representation `(ρ, V)`. -/
@[expose] noncomputable def smoothDualConvMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (lam : V →ₗ[ℂ] ℂ) :
    SchwartzBruhat (GL (Fin n) F) ℂ →ₗ[ℂ] ρ.dual.smoothSubmodule where
  toFun f :=
    ⟨{ toFun v := lam (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v)
       map_add' _ _ := by rw [map_add, map_add]
       map_smul' _ _ := by rw [map_smul, map_smul, RingHom.id_apply] },
     by
       have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
       have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
       have := nonarchimedeanGroup_gl F n
       obtain ⟨K, _, hK⟩ := exists_compact_openSubgroup_biinvariant f
       refine ⟨K, fun k hk ↦ LinearMap.ext fun v ↦ ?_⟩
       change lam (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) (ρ k⁻¹ v)) =
         lam (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v)
       rw [← smoothConvAction_glRightTranslate ρ hρ k f v]
       have heq : glRightTranslate k f = f := DFunLike.ext _ _ fun x ↦ by
         simpa [glRightTranslate_apply] using hK 1 K.one_mem k hk x
       rw [heq]⟩
  map_add' f₁ f₂ := Subtype.ext <| LinearMap.ext fun v ↦ by
    change lam (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke (f₁ + f₂)) v) =
      lam (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f₁) v) +
        lam (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f₂) v)
    rw [map_add, map_add, LinearMap.add_apply, map_add]
  map_smul' c f := Subtype.ext <| LinearMap.ext fun v ↦ by
    change lam (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke (c • f)) v) =
      c * lam (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v)
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]

@[simp]
lemma smoothDualConvMap_apply_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (lam : V →ₗ[ℂ] ℂ)
    (f : SchwartzBruhat (GL (Fin n) F) ℂ) (v : V) :
    ((smoothDualConvMap ρ hρ lam f : ρ.dual.smoothSubmodule) : Module.Dual ℂ V) v =
      lam (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v) := rfl

lemma smoothDualConvMap_glRightTranslate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (lam : V →ₗ[ℂ] ℂ)
    (g : GL (Fin n) F) (f : SchwartzBruhat (GL (Fin n) F) ℂ) :
    smoothDualConvMap ρ hρ lam (glRightTranslate g f) =
      ρ.smoothDual g (smoothDualConvMap ρ hρ lam f) :=
  Subtype.ext <| LinearMap.ext fun v ↦ by
    rw [Representation.smoothDual_apply_apply, smoothDualConvMap_apply_apply,
      smoothDualConvMap_apply_apply, smoothConvAction_glRightTranslate]

lemma smoothDualConvMap_glLeftTranslate_of_whittaker {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : ρ.IsSmooth) {ψ : AddChar F ℂ}
    (lam : PadicGL.WhittakerSpace ψ ρ) (u : AutomorphicForm.maxUnipotentSubgroup F n)
    (f : SchwartzBruhat (GL (Fin n) F) ℂ) :
    smoothDualConvMap ρ hρ lam.toLinearMap (glLeftTranslate u.1 f) =
      PadicGL.genericUnipotentChar F n ψ u • smoothDualConvMap ρ hρ lam.toLinearMap f :=
  Subtype.ext <| LinearMap.ext fun v ↦ by
    rw [SetLike.val_smul, LinearMap.smul_apply, smul_eq_mul, smoothDualConvMap_apply_apply,
      smoothDualConvMap_apply_apply, smoothConvAction_glLeftTranslate]
    have h := LinearMap.congr_fun (lam.isIntertwining' u)
      (smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v)
    simpa [PadicGL.charRep_apply, smul_eq_mul] using h

lemma smoothDualConvMap_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : ρ.IsSmooth) {lam : V →ₗ[ℂ] ℂ}
    (hlam : lam ≠ 0) : smoothDualConvMap ρ hρ lam ≠ 0 := by
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  obtain ⟨v, hv⟩ : ∃ v : V, lam v ≠ 0 := by
    by_contra h0; push Not at h0; exact hlam (LinearMap.ext h0)
  obtain ⟨U, hU⟩ := Representation.isSmooth_iff.mp hρ v
  obtain ⟨K, hKc, hKU⟩ := Representation.exists_compact_openSubgroup_subset
    (U.isOpen.mem_nhds U.one_mem)
  let f : SchwartzBruhat (GL (Fin n) F) ℂ :=
    SchwartzBruhat.compactOpenIndicator (K : Set (GL (Fin n) F)) hKc K.isOpen (1 : ℂ)
  have hfR : ∀ g : GL (Fin n) F, ∀ k ∈ K, f (g * k) = f g := fun g k hk ↦ by
    by_cases hg : g ∈ (K : Set (GL (Fin n) F))
    · have hgk : g * k ∈ (K : Set (GL (Fin n) F)) := K.mul_mem hg hk
      simp [f, hg, hgk]
    · have hgk : g * k ∉ (K : Set (GL (Fin n) F)) := fun h ↦ hg (by
        simpa [mul_inv_cancel_right] using K.mul_mem h (K.inv_mem hk))
      simp [f, hg, hgk]
  have hvK : ∀ k ∈ K, ρ k v = v := fun k hk ↦ hU k (hKU hk)
  let q1 : GL (Fin n) F ⧸ K.toSubgroup := QuotientGroup.mk 1
  let S : Finset (GL (Fin n) F ⧸ K.toSubgroup) := {q1}
  have hS : ∀ q : GL (Fin n) F ⧸ K.toSubgroup, f q.out ≠ 0 → q ∈ S := fun q hq ↦ by
    rw [Finset.mem_singleton]
    by_contra hq1
    have hnot : q.out ∉ (K : Set (GL (Fin n) F)) := fun hk ↦ hq1 <| by
      rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq.mpr (by simpa using K.inv_mem hk)
    exact hq (SchwartzBruhat.compactOpenIndicator_apply_of_notMem hKc K.isOpen (1 : ℂ) hnot)
  have hsum := smoothConvAction_eq_sum ρ hρ (schwartzBruhatToSmoothHecke f) v K hKc hfR hvK S hS
  have h1out : q1.out ∈ K := by
    have hq : QuotientGroup.mk q1.out = q1 := QuotientGroup.out_eq' q1
    simpa [q1] using (QuotientGroup.eq.mp hq.symm)
  have hact : smoothConvAction F n ρ hρ (schwartzBruhatToSmoothHecke f) v =
      ((glHaarMeasure F n (K : Set (GL (Fin n) F))).toReal : ℂ) • v := by
    rw [hsum, Finset.sum_singleton]
    simp only [coe_schwartzBruhatToSmoothHecke, f,
      SchwartzBruhat.compactOpenIndicator_apply_of_mem hKc K.isOpen (1 : ℂ) h1out,
      hvK _ h1out, one_smul]
  have hvol : (glHaarMeasure F n (K : Set (GL (Fin n) F))).toReal ≠ 0 := by
    let _ : MeasurableSpace (GL (Fin n) F) := borel _
    have := isHaarMeasure_glHaarMeasure F n
    exact (ENNReal.toReal_pos (K.isOpen.measure_pos _ ⟨1, K.one_mem⟩).ne'
      hKc.measure_lt_top.ne).ne'
  intro hzero
  have h0 := congrArg (fun M : SchwartzBruhat (GL (Fin n) F) ℂ →ₗ[ℂ] ρ.dual.smoothSubmodule ↦
    ((M f : ρ.dual.smoothSubmodule) : Module.Dual ℂ V) v) hzero
  rw [smoothDualConvMap_apply_apply, hact, map_smul, smul_eq_mul, LinearMap.zero_apply,
    ZeroMemClass.coe_zero, LinearMap.zero_apply] at h0
  rcases mul_eq_zero.mp h0 with hvol0 | hv0
  · exact hvol (Complex.ofReal_eq_zero.mp hvol0)
  · exact hv hv0

/-- Canonical `ℂ`-linear equivalence `WhittakerSpace ψ (dualizeRep π) ≃ₗ[ℂ] WhittakerSpace ψ⁻¹ π`.
-/
@[expose] def whittakerSpaceDualizeRepEquiv {R : Type*} [CommRing R] {r : ℕ} (ψ : AddChar R ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin r) R) V) :
    PadicGL.WhittakerSpace ψ (PadicGL.dualizeRep π) ≃ₗ[ℂ]
      PadicGL.WhittakerSpace ψ⁻¹ π where
  toFun ell :=
    { toLinearMap := ell.toLinearMap
      isIntertwining' u := LinearMap.ext fun v ↦ by
        have h := LinearMap.congr_fun
          (ell.isIntertwining' (gkDualUnip R r u)) v
        have h1 : PadicGL.dualizeRep π (gkDualUnip R r u).1 = π u.1 := by
          simp [PadicGL.dualizeRep_apply, coe_gkDualUnip,
            PadicGL.antiDiagInvTranspose_involutive]
        have h2 : PadicGL.genericUnipotentChar R r ψ (gkDualUnip R r u) =
            PadicGL.genericUnipotentChar R r ψ⁻¹ u := by
          change ψ (AutomorphicForm.superdiagSum (PadicGL.antiDiagInvTranspose u.1).val) =
            ψ⁻¹ (AutomorphicForm.superdiagSum u.1.val)
          rw [PadicGL.genericUnipotentChar_antiDiagInvTranspose ψ u.2, AddChar.inv_apply,
            AddChar.map_neg_eq_inv]
        simpa [PadicGL.charRep_apply, h1, h2] using h }
  invFun ell :=
    { toLinearMap := ell.toLinearMap
      isIntertwining' u := LinearMap.ext fun v ↦ by
        have h := LinearMap.congr_fun
          (ell.isIntertwining' (gkDualUnip R r u)) v
        have h1 : PadicGL.dualizeRep π u.1 = π (gkDualUnip R r u).1 := by
          simp [PadicGL.dualizeRep_apply, coe_gkDualUnip]
        have h2 : PadicGL.genericUnipotentChar R r ψ⁻¹ (gkDualUnip R r u) =
            PadicGL.genericUnipotentChar R r ψ u := by
          change ψ⁻¹ (AutomorphicForm.superdiagSum (PadicGL.antiDiagInvTranspose u.1).val) =
            ψ (AutomorphicForm.superdiagSum u.1.val)
          rw [AddChar.inv_apply, AddChar.map_neg_eq_inv,
            PadicGL.genericUnipotentChar_antiDiagInvTranspose ψ u.2, inv_inv]
        simpa [PadicGL.charRep_apply, h1, h2] using h }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end GLHeckeConv

end SchwartzHeckeAndDualConv

/-! ### 3. Gelfand–Kazhdan Whittaker Multiplicity One -/

section WhittakerMultiplicityOne

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

/-- The Gelfand–Kazhdan `(N_n × N_n, biUnipChar n ψ)`-equivariant distribution
`B_{λ, μ}(f) = μ (smoothDualConvMap ρ hρ λ f)` on `GL (Fin n) F`. -/
@[expose] noncomputable def whittakerGKDistribution {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : ρ.IsSmooth) {ψ : AddChar F ℂ}
    (lam : PadicGL.WhittakerSpace ψ ρ) (mu : PadicGL.WhittakerSpace ψ⁻¹ ρ.smoothDual) :
    Distribution (GL (Fin n) F) ℂ where
  toFun f := mu (smoothDualConvMap ρ hρ lam.toLinearMap f)
  map_add' f₁ f₂ := by rw [map_add, map_add]
  map_smul' c f := by rw [map_smul, map_smul, RingHom.id_apply]

@[simp]
lemma whittakerGKDistribution_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : ρ.IsSmooth) {ψ : AddChar F ℂ}
    (lam : PadicGL.WhittakerSpace ψ ρ) (mu : PadicGL.WhittakerSpace ψ⁻¹ ρ.smoothDual)
    (f : SchwartzBruhat (GL (Fin n) F) ℂ) :
    whittakerGKDistribution hρ lam mu f =
      mu (smoothDualConvMap ρ hρ lam.toLinearMap f) := rfl

theorem isEquivariant_whittakerGKDistribution {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : ρ.IsSmooth) {ψ : AddChar F ℂ}
    (lam : PadicGL.WhittakerSpace ψ ρ) (mu : PadicGL.WhittakerSpace ψ⁻¹ ρ.smoothDual) :
    @Distribution.IsEquivariant (GL (Fin n) F) ℂ _ _
      (AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n) _
      (biUnipMulAction F n) (biUnipContinuousConstSMul F n) (biUnipChar n ψ)
      (whittakerGKDistribution hρ lam mu) := by
  rintro ⟨u₁, u₂⟩ f
  have hpull : @Distribution.smulPullback (GL (Fin n) F) ℂ _ _
      (AutomorphicForm.maxUnipotentSubgroup F n × AutomorphicForm.maxUnipotentSubgroup F n) _
      (biUnipMulAction F n) (biUnipContinuousConstSMul F n) (u₁, u₂) f =
      glLeftTranslate u₁.1 (glRightTranslate u₂.1 f) :=
    DFunLike.ext _ _ fun x ↦ by
      congr 1
  rw [whittakerGKDistribution_apply, hpull, smoothDualConvMap_glLeftTranslate_of_whittaker hρ lam,
    map_smul, smoothDualConvMap_glRightTranslate, smul_eq_mul]
  have hmu := LinearMap.congr_fun (mu.isIntertwining' u₂)
    (smoothDualConvMap ρ hρ lam.toLinearMap f)
  change (PadicGL.genericUnipotentChar F n ψ u₁) *
      mu (ρ.smoothDual u₂.1 (smoothDualConvMap ρ hρ lam.toLinearMap f)) =
    (biUnipChar n ψ (u₁, u₂) : ℂ) * mu (smoothDualConvMap ρ hρ lam.toLinearMap f)
  have hmu' : mu (ρ.smoothDual u₂.1 (smoothDualConvMap ρ hρ lam.toLinearMap f)) =
      PadicGL.genericUnipotentChar F n ψ⁻¹ u₂ • mu (smoothDualConvMap ρ hρ lam.toLinearMap f) := by
    simpa [PadicGL.charRep_apply] using hmu
  rw [hmu', smul_eq_mul, biUnipChar_apply, Units.val_mul, Units.val_inv_eq_inv_val,
    coe_genericUnipotentCharUnit, coe_genericUnipotentCharUnit]
  have hinv : PadicGL.genericUnipotentChar F n ψ⁻¹ u₂ =
      (PadicGL.genericUnipotentChar F n ψ u₂)⁻¹ := by
    rw [PadicGL.genericUnipotentChar_apply, PadicGL.genericUnipotentChar_apply,
      AddChar.inv_apply, AddChar.map_neg_eq_inv]
  rw [hinv]; ring

/-- Dual-pairing convolution map `R_μ : 𝒮(GL_n(F), ℂ) →ₗ[ℂ] V` defined via `smoothBidualEquiv`
for an admissible representation `(ρ, V)`. -/
@[expose] noncomputable def smoothBidualConvMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hadm : ρ.IsAdmissible)
    (mu : ρ.dual.smoothSubmodule →ₗ[ℂ] ℂ) :
    SchwartzBruhat (GL (Fin n) F) ℂ →ₗ[ℂ] V where
  toFun f :=
    let _ := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
    let _ := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
    let _ := nonarchimedeanGroup_gl F n
    (ρ.smoothBidualEquiv hadm).symm
      (smoothDualConvMap ρ.smoothDual ρ.isSmooth_smoothDual mu (glInvSchwartz f))
  map_add' _ _ := by
    have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
    have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
    have := nonarchimedeanGroup_gl F n
    rw [map_add, map_add, map_add]
  map_smul' _ _ := by
    have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
    have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
    have := nonarchimedeanGroup_gl F n
    rw [map_smul, map_smul, map_smul, RingHom.id_apply]

@[simp]
lemma smoothBidualConvMap_apply_dual {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hadm : ρ.IsAdmissible)
    (mu : ρ.dual.smoothSubmodule →ₗ[ℂ] ℂ) (f : SchwartzBruhat (GL (Fin n) F) ℂ)
    (φ : ρ.dual.smoothSubmodule) :
    (φ : Module.Dual ℂ V) (smoothBidualConvMap hadm mu f) =
      mu (smoothConvAction F n ρ.smoothDual ρ.isSmooth_smoothDual
        (schwartzBruhatToSmoothHecke (glInvSchwartz f)) φ) := by
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  have h1 : (ρ.smoothBidualEquiv hadm) (smoothBidualConvMap hadm mu f) =
      smoothDualConvMap ρ.smoothDual ρ.isSmooth_smoothDual mu (glInvSchwartz f) :=
    (ρ.smoothBidualEquiv hadm).apply_symm_apply _
  have h2 := congrArg (fun ξ : ρ.smoothDual.dual.smoothSubmodule ↦
    (ξ : Module.Dual ℂ ρ.dual.smoothSubmodule) φ) h1
  simpa [Representation.smoothBidualEquiv_apply, Representation.smoothEval_apply_apply,
    smoothDualConvMap_apply_apply] using h2

lemma smoothBidualConvMap_glLeftTranslate {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hadm : ρ.IsAdmissible)
    (mu : ρ.dual.smoothSubmodule →ₗ[ℂ] ℂ) (g : GL (Fin n) F)
    (f : SchwartzBruhat (GL (Fin n) F) ℂ) :
    smoothBidualConvMap hadm mu (glLeftTranslate g f) = ρ g (smoothBidualConvMap hadm mu f) := by
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  by_contra hne
  obtain ⟨φ, hφ⟩ := hadm.isSmooth.exists_smoothDual_apply_ne_zero (sub_ne_zero.mpr hne)
  apply hφ
  rw [map_sub, smoothBidualConvMap_apply_dual]
  have hR : (φ : Module.Dual ℂ V) (ρ g (smoothBidualConvMap hadm mu f)) =
      (ρ.smoothDual g⁻¹ φ : Module.Dual ℂ V) (smoothBidualConvMap hadm mu f) := by
    rw [Representation.smoothDual_apply_apply, inv_inv]
  rw [hR, smoothBidualConvMap_apply_dual]
  have hinv : glInvSchwartz (glLeftTranslate g f) = glRightTranslate g (glInvSchwartz f) :=
    DFunLike.ext _ _ fun x ↦ by
      simp [glInvSchwartz_apply, glLeftTranslate_apply, glRightTranslate_apply]
  rw [hinv, smoothConvAction_glRightTranslate ρ.smoothDual ρ.isSmooth_smoothDual g _ φ, sub_self]

lemma smoothBidualConvMap_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hadm : ρ.IsAdmissible)
    {mu : ρ.dual.smoothSubmodule →ₗ[ℂ] ℂ} (hmu : mu ≠ 0) :
    smoothBidualConvMap hadm mu ≠ 0 := by
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  obtain ⟨f, hf⟩ : ∃ f : SchwartzBruhat (GL (Fin n) F) ℂ,
      smoothDualConvMap ρ.smoothDual ρ.isSmooth_smoothDual mu f ≠ 0 := by
    by_contra h0; push Not at h0
    exact smoothDualConvMap_ne_zero ρ.isSmooth_smoothDual hmu (LinearMap.ext h0)
  intro hzero
  apply hf
  have h1 := congrArg (fun M : SchwartzBruhat (GL (Fin n) F) ℂ →ₗ[ℂ] V ↦
    (ρ.smoothBidualEquiv hadm) (M (glInvSchwartz f))) hzero
  have hinv : glInvSchwartz (glInvSchwartz f) = f := DFunLike.ext _ _ fun x ↦ by simp
  simpa [smoothBidualConvMap, hinv] using h1

lemma whittakerGKDistribution_eq_apply_bidualConv {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hadm : ρ.IsAdmissible) {ψ : AddChar F ℂ}
    (lam : PadicGL.WhittakerSpace ψ ρ) (mu : PadicGL.WhittakerSpace ψ⁻¹ ρ.smoothDual)
    (f : SchwartzBruhat (GL (Fin n) F) ℂ) :
    whittakerGKDistribution hadm.isSmooth lam mu f =
      lam (smoothBidualConvMap hadm mu.toLinearMap f) := by
  classical
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  obtain ⟨K, hKc, hK⟩ := exists_compact_openSubgroup_biinvariant f
  have hfK : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ x : GL (Fin n) F, f (k₁ * x * k₂) = f x := hK
  have hL_inv : smoothDualConvMap ρ hadm.isSmooth lam.toLinearMap f ∈
      Representation.invariants (ρ.smoothDual.comp K.toSubgroup.subtype) := by
    intro ⟨k, hk⟩
    apply Subtype.ext; apply LinearMap.ext; intro v
    change ((smoothDualConvMap ρ hadm.isSmooth lam.toLinearMap f : ρ.dual.smoothSubmodule) :
        Module.Dual ℂ V) (ρ k⁻¹ v) =
      ((smoothDualConvMap ρ hadm.isSmooth lam.toLinearMap f : ρ.dual.smoothSubmodule) :
        Module.Dual ℂ V) v
    rw [smoothDualConvMap_apply_apply, smoothDualConvMap_apply_apply,
      ← smoothConvAction_glRightTranslate ρ hadm.isSmooth k f v]
    have heq : glRightTranslate k f = f := DFunLike.ext _ _ fun x ↦ by
      simpa [glRightTranslate_apply] using hfK 1 K.one_mem k hk x
    rw [heq]
  have hR_inv : smoothBidualConvMap hadm mu.toLinearMap f ∈
      Representation.invariants (ρ.comp K.toSubgroup.subtype) := by
    intro ⟨k, hk⟩
    change ρ k (smoothBidualConvMap hadm mu.toLinearMap f) = _
    rw [← smoothBidualConvMap_glLeftTranslate hadm mu.toLinearMap k f]
    have heq : glLeftTranslate k f = f := DFunLike.ext _ _ fun x ↦ by
      simpa [glLeftTranslate_apply] using hfK k⁻¹ (K.inv_mem hk) 1 K.one_mem x
    rw [heq]
  have : FiniteDimensional ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype)) :=
    hadm.finite_invariants K hKc
  let VK := Representation.invariants (ρ.comp K.toSubgroup.subtype)
  let b := Module.Basis.ofVectorSpace ℂ VK
  let ι := Module.Basis.ofVectorSpaceIndex ℂ VK
  let eK := (Representation.smoothDualInvariantsEquiv hadm.isSmooth K hKc).symm
  let φ : ι → ρ.dual.smoothSubmodule := fun i ↦ (eK (b.coord i)).1
  have hξ_expand : ∀ ξ : Representation.invariants (V := ρ.dual.smoothSubmodule)
      (ρ.smoothDual.comp K.toSubgroup.subtype),
      ξ.1 = ∑ i : ι, ((ξ.1 : Module.Dual ℂ V) (b i).1) • φ i := by
    intro ξ
    let η := Representation.smoothDualInvariantsEquiv hadm.isSmooth K hKc ξ
    have hη : η = ∑ i : ι, (η (b i)) • b.coord i := by
      ext w
      rw [LinearMap.sum_apply]
      conv_lhs => rw [← b.sum_repr w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.smul_apply, smul_eq_mul, b.coord_apply, map_smul, smul_eq_mul, mul_comm]
    have hξ' : ξ = ∑ i : ι, (η (b i)) • eK (b.coord i) := by
      have hmap := congrArg eK hη
      rw [LinearEquiv.symm_apply_apply, map_sum] at hmap
      simp_rw [map_smul] at hmap
      exact hmap
    simpa [η, φ] using congrArg Subtype.val hξ'
  have hw_expand : ∀ w : VK, w.1 = ∑ i : ι, ((φ i : Module.Dual ℂ V) w.1) • (b i).1 := by
    intro w
    have hw : w = ∑ i : ι, ((φ i : Module.Dual ℂ V) w.1) • b i := by
      conv_lhs => rw [← b.sum_repr w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [← b.coord_apply i w]
      conv_lhs =>
        rw [← (Representation.smoothDualInvariantsEquiv hadm.isSmooth K hKc).apply_symm_apply
          (b.coord i), Representation.smoothDualInvariantsEquiv_apply]
    simpa using congrArg Subtype.val hw
  have hLHS : whittakerGKDistribution hadm.isSmooth lam mu f =
      ∑ i : ι, (((smoothDualConvMap ρ hadm.isSmooth lam.toLinearMap f : ρ.dual.smoothSubmodule) :
        Module.Dual ℂ V) (b i).1) * mu (φ i) := by
    rw [whittakerGKDistribution_apply]
    have h1 : (smoothDualConvMap ρ hadm.isSmooth lam.toLinearMap f : ρ.dual.smoothSubmodule) =
        ∑ i : ι, (((smoothDualConvMap ρ hadm.isSmooth lam.toLinearMap f :
          ρ.dual.smoothSubmodule) : Module.Dual ℂ V) (b i).1) • φ i :=
      hξ_expand ⟨smoothDualConvMap ρ hadm.isSmooth lam.toLinearMap f, hL_inv⟩
    change mu (smoothDualConvMap ρ hadm.isSmooth lam.toLinearMap f) = _
    conv_lhs => rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hDual_eq : ∀ (i j : ι),
      ((smoothConvAction F n ρ.smoothDual ρ.isSmooth_smoothDual
        (schwartzBruhatToSmoothHecke (glInvSchwartz f)) (φ j) : ρ.dual.smoothSubmodule) :
          Module.Dual ℂ V) (b i).1 =
        (φ j : Module.Dual ℂ V) (smoothConvAction F n ρ hadm.isSmooth
          (schwartzBruhatToSmoothHecke f) (b i).1) := by
    intro i j
    have hI1 := linear_apply_smoothConvAction_eq_integral ρ.smoothDual ρ.isSmooth_smoothDual
      ((Module.Dual.eval ℂ V (b i).1).comp ρ.dual.smoothSubmodule.subtype)
      (glInvSchwartz f) (φ j)
    have hI2 := linear_apply_smoothConvAction_eq_integral ρ hadm.isSmooth
      (φ j : Module.Dual ℂ V) f (b i).1
    change ((Module.Dual.eval ℂ V (b i).1).comp ρ.dual.smoothSubmodule.subtype)
      (smoothConvAction F n ρ.smoothDual ρ.isSmooth_smoothDual
        (schwartzBruhatToSmoothHecke (glInvSchwartz f)) (φ j)) =
      (φ j : Module.Dual ℂ V) (smoothConvAction F n ρ hadm.isSmooth
        (schwartzBruhatToSmoothHecke f) (b i).1)
    rw [hI1, hI2]
    have ⟨hc, hsupp⟩ := integrable_schwartzBruhat_mul_linear_rep ρ hadm.isSmooth
      (φ j : Module.Dual ℂ V) f (b i).1
    rw [← integral_glHaarMeasure_inv (F := F) n hc hsupp]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [glInvSchwartz_apply, Representation.smoothDual_apply_apply]
  have hR_eq : smoothBidualConvMap hadm mu.toLinearMap f =
      ∑ i : ι, mu (φ i) • smoothConvAction F n ρ hadm.isSmooth
        (schwartzBruhatToSmoothHecke f) (b i).1 := by
    have h1 : smoothBidualConvMap hadm mu.toLinearMap f =
        ∑ i : ι, ((φ i : Module.Dual ℂ V) (smoothBidualConvMap hadm mu.toLinearMap f)) •
          (b i).1 :=
      hw_expand ⟨smoothBidualConvMap hadm mu.toLinearMap f, hR_inv⟩
    rw [h1]
    have hConv_inv : ∀ i : ι, smoothConvAction F n ρ hadm.isSmooth
        (schwartzBruhatToSmoothHecke f) (b i).1 ∈ VK := fun i ↦ by
      intro ⟨k, hk⟩
      change ρ k (smoothConvAction F n ρ hadm.isSmooth
        (schwartzBruhatToSmoothHecke f) (b i).1) = _
      rw [← smoothConvAction_glLeftTranslate]
      have heq : glLeftTranslate k f = f := DFunLike.ext _ _ fun x ↦ by
        simpa [glLeftTranslate_apply] using hfK k⁻¹ (K.inv_mem hk) 1 K.one_mem x
      rw [heq]
    let W := ∑ i : ι, mu (φ i) •
      (⟨smoothConvAction F n ρ hadm.isSmooth (schwartzBruhatToSmoothHecke f) (b i).1,
        hConv_inv i⟩ : VK)
    have hW_val : W.1 = ∑ i : ι, mu (φ i) • smoothConvAction F n ρ hadm.isSmooth
        (schwartzBruhatToSmoothHecke f) (b i).1 := by
      simp [W]
    conv_rhs => rw [← hW_val, hw_expand W]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [smoothBidualConvMap_apply_dual, hW_val, map_sum]
    have hS_exp := hξ_expand
      ⟨smoothConvAction F n ρ.smoothDual ρ.isSmooth_smoothDual
        (schwartzBruhatToSmoothHecke (glInvSchwartz f)) (φ j),
        by
          intro ⟨k, hk⟩
          apply Subtype.ext; apply LinearMap.ext; intro v
          change ((smoothConvAction F n ρ.smoothDual ρ.isSmooth_smoothDual
              (schwartzBruhatToSmoothHecke (glInvSchwartz f)) (φ j) : ρ.dual.smoothSubmodule) :
                Module.Dual ℂ V) (ρ k⁻¹ v) = _
          have hk_inv : ρ.smoothDual k
              (smoothConvAction F n ρ.smoothDual ρ.isSmooth_smoothDual
                (schwartzBruhatToSmoothHecke (glInvSchwartz f)) (φ j)) =
              smoothConvAction F n ρ.smoothDual ρ.isSmooth_smoothDual
                (schwartzBruhatToSmoothHecke (glInvSchwartz f)) (φ j) := by
            rw [← smoothConvAction_glLeftTranslate]
            have heq : glLeftTranslate k (glInvSchwartz f) = glInvSchwartz f :=
              DFunLike.ext _ _ fun x ↦ by
                simpa [glLeftTranslate_apply, glInvSchwartz_apply, _root_.mul_inv_rev] using
                  hfK 1 K.one_mem k hk x⁻¹
            rw [heq]
          exact congrArg (fun ξ : ρ.dual.smoothSubmodule ↦ (ξ : Module.Dual ℂ V) v) hk_inv⟩
    have hS_val : (smoothConvAction F n ρ.smoothDual ρ.isSmooth_smoothDual
        (schwartzBruhatToSmoothHecke (glInvSchwartz f)) (φ j)) =
        ∑ i : ι, ((smoothConvAction F n ρ.smoothDual ρ.isSmooth_smoothDual
          (schwartzBruhatToSmoothHecke (glInvSchwartz f)) (φ j) : ρ.dual.smoothSubmodule) :
            Module.Dual ℂ V) (b i).1 • φ i := hS_exp
    rw [hS_val, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, map_smul, smul_eq_mul, hDual_eq i j, mul_comm]; rfl
  rw [hLHS, hR_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, smoothDualConvMap_apply_apply, mul_comm]; rfl

private theorem exists_injective_intertwiningMap_to_complex {G V W : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [SecondCountableTopology G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible] [σ.IsIrreducible] :
    ∃ φ : Representation.IntertwiningMap ρ σ →ₗ[ℂ] ℂ, Function.Injective φ := by
  have : Uncountable ℂ := Function.Embedding.uncountable ⟨Complex.ofReal, Complex.ofReal_injective⟩
  by_cases hne : ∃ T : Representation.IntertwiningMap ρ σ, T ≠ 0
  · obtain ⟨T₀, hT₀⟩ := hne
    have hT₀_bij : Function.Bijective T₀ := by
      refine ⟨?_, ?_⟩
      · change Function.Injective T₀.toLinearMap
        rw [← LinearMap.ker_eq_bot]
        rcases IsSimpleOrder.eq_bot_or_eq_top T₀.ker with hbot | htop
        · exact congrArg Subrepresentation.toSubmodule hbot
        · exfalso; apply hT₀; ext v
          have hv : v ∈ T₀.ker.toSubmodule := by
            rw [congrArg Subrepresentation.toSubmodule htop]; trivial
          exact LinearMap.mem_ker.mp hv
      · change Function.Surjective T₀.toLinearMap
        rw [← LinearMap.range_eq_top]
        rcases IsSimpleOrder.eq_bot_or_eq_top T₀.range with hbot | htop
        · exfalso; apply hT₀; ext v
          have hv : T₀ v ∈ T₀.range.toSubmodule := LinearMap.mem_range_self T₀.toLinearMap v
          rw [congrArg Subrepresentation.toSubmodule hbot] at hv
          exact (Submodule.mem_bot ℂ).mp hv
        · exact congrArg Subrepresentation.toSubmodule htop
    let e₀ : ρ.Equiv σ := T₀.ofBijective hT₀_bij
    have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_uncountable hρ
    let linEquiv : ℂ ≃ₗ[ℂ] Representation.IntertwiningMap ρ σ :=
      { toFun c := c • T₀
        invFun T := (Equiv.ofBijective _ hbij).symm (e₀.symm.toIntertwiningMap.comp T)
        map_add' _ _ := add_smul _ _ T₀
        map_smul' _ _ := by simp [smul_smul]
        left_inv c := by
          apply hbij.1
          change Equiv.ofBijective (algebraMap ℂ (Representation.IntertwiningMap ρ ρ)) hbij
            ((Equiv.ofBijective (algebraMap ℂ (Representation.IntertwiningMap ρ ρ)) hbij).symm _) =
            _
          rw [(Equiv.ofBijective (algebraMap ℂ (Representation.IntertwiningMap ρ ρ))
            hbij).apply_symm_apply]
          ext v
          change e₀.symm (c • T₀ v) = c • v
          rw [map_smul]; exact congrArg (c • ·) (e₀.symm_apply_apply v)
        right_inv T := by
          have hc : algebraMap ℂ (Representation.IntertwiningMap ρ ρ)
              ((Equiv.ofBijective _ hbij).symm (e₀.symm.toIntertwiningMap.comp T)) =
              e₀.symm.toIntertwiningMap.comp T :=
            (Equiv.ofBijective (algebraMap ℂ (Representation.IntertwiningMap ρ ρ))
              hbij).apply_symm_apply _
          ext v
          have hv := congrArg (fun M : Representation.IntertwiningMap ρ ρ ↦ T₀ (M v)) hc
          change T₀ ((Equiv.ofBijective _ hbij).symm (e₀.symm.toIntertwiningMap.comp T) • v) =
            T₀ (e₀.symm (T v)) at hv
          rw [map_smul] at hv
          change ((Equiv.ofBijective _ hbij).symm (e₀.symm.toIntertwiningMap.comp T)) • T₀ v =
            T v
          rw [hv]
          exact e₀.apply_symm_apply (T v) }
    exact ⟨linEquiv.symm.toLinearMap, linEquiv.symm.injective⟩
  · push Not at hne
    exact ⟨0, fun x y _ ↦ (hne x).trans (hne y).symm⟩

/-- **Gelfand–Kazhdan Whittaker Multiplicity-One Theorem (Generic Smooth-Dual Form)**:
let `F` be a non-Archimedean local field, `ψ : AddChar F ℂ` a continuous nontrivial additive
character, and `(π, V)` an irreducible admissible `ℂ`-representation of `GL (Fin n) F`. If
`π.smoothDual` is `ψ⁻¹`-generic (`PadicGL.IsGeneric ψ⁻¹ π.smoothDual`), then
`PadicGL.WhittakerSpace ψ π` is finite-dimensional of dimension at most `1`. -/
theorem finrank_whittakerSpace_le_one_of_isAdmissible_of_isGeneric_dual
    (ψ : AddChar F ℂ) (hψ_cont : Continuous ψ) (hψ_ne : ∃ a : F, ψ a ≠ 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin n) F) V} (hadm : π.IsAdmissible) [π.IsIrreducible]
    (hdual_gen : PadicGL.IsGeneric ψ⁻¹ π.smoothDual) :
    Module.Finite ℂ (PadicGL.WhittakerSpace ψ π) ∧
      Module.finrank ℂ (PadicGL.WhittakerSpace ψ π) ≤ 1 := by
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  obtain ⟨mu, hmu⟩ := nontrivial_iff_exists_ne (0 : PadicGL.WhittakerSpace ψ⁻¹ π.smoothDual) |>.mp
    hdual_gen
  have hmu_lin : mu.toLinearMap ≠ 0 := fun h ↦ hmu (Representation.IntertwiningMap.ext h)
  have hR_ne : smoothBidualConvMap hadm mu.toLinearMap ≠ 0 :=
    smoothBidualConvMap_ne_zero hadm hmu_lin
  have hR_surj : Function.Surjective (smoothBidualConvMap hadm mu.toLinearMap) := by
    let W : Subrepresentation π :=
      { toSubmodule := LinearMap.range (smoothBidualConvMap hadm mu.toLinearMap)
        apply_mem_toSubmodule g _ := by
          rintro ⟨f, rfl⟩
          exact ⟨glLeftTranslate g f, smoothBidualConvMap_glLeftTranslate hadm mu.toLinearMap g f⟩ }
    rcases IsSimpleOrder.eq_bot_or_eq_top W with hbot | htop
    · exfalso; apply hR_ne; ext f
      have hf : smoothBidualConvMap hadm mu.toLinearMap f ∈ W.toSubmodule :=
        LinearMap.mem_range_self _ f
      rw [congrArg Subrepresentation.toSubmodule hbot] at hf
      exact (Submodule.mem_bot ℂ).mp hf
    · rw [← LinearMap.range_eq_top]
      exact congrArg Subrepresentation.toSubmodule htop
  have hdual_irr : π.smoothDual.IsIrreducible :=
    (Representation.IsAdmissible.isIrreducible_smoothDual_iff hadm).mpr inferInstance
  have hdual_gk_irr : (PadicGL.dualizeRep π.smoothDual).IsIrreducible :=
    (PadicGL.isIrreducible_dualizeRep_iff π.smoothDual).mpr hdual_irr
  have hker_sub : ∀ lam : PadicGL.WhittakerSpace ψ π,
      LinearMap.ker (smoothBidualConvMap hadm mu.toLinearMap) ≤
        LinearMap.ker ((smoothDualConvMap π hadm.isSmooth lam.toLinearMap).comp
          (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n)).toLinearMap) := by
    intro lam f hf
    rw [LinearMap.mem_ker] at hf ⊢
    let Lf := smoothDualConvMap π hadm.isSmooth lam.toLinearMap
      (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) f)
    have horb : ∀ g : GL (Fin n) F, mu ((PadicGL.dualizeRep π.smoothDual) g Lf) = 0 := by
      intro g
      have hcomm : glRightTranslate (PadicGL.antiDiagInvTranspose g)
          (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) f) =
          SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) (glLeftTranslate g f) := by
        refine DFunLike.ext _ _ fun x ↦ ?_
        change f (gkInvolution (x * PadicGL.antiDiagInvTranspose g)) =
          f (g⁻¹ * gkInvolution x)
        rw [gkInvolution_mul, ← gkInvolution_inv, gkInvolution_involutive]
      change mu (π.smoothDual (PadicGL.antiDiagInvTranspose g) Lf) = 0
      rw [← smoothDualConvMap_glRightTranslate, hcomm]
      have hgk := congrArg (fun T : Distribution (GL (Fin n) F) ℂ ↦ T (glLeftTranslate g f))
        (biEquivariant_gkInvolution_eq n ψ hψ_cont hψ_ne
          (whittakerGKDistribution hadm.isSmooth lam mu)
          (isEquivariant_whittakerGKDistribution hadm.isSmooth lam mu))
      change whittakerGKDistribution hadm.isSmooth lam mu
          (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) (glLeftTranslate g f)) =
        whittakerGKDistribution hadm.isSmooth lam mu (glLeftTranslate g f) at hgk
      rw [whittakerGKDistribution_apply] at hgk
      rw [hgk, whittakerGKDistribution_eq_apply_bidualConv hadm lam mu,
        smoothBidualConvMap_glLeftTranslate, hf, map_zero, map_zero]
    let Ksub : Subrepresentation (PadicGL.dualizeRep π.smoothDual) :=
      { toSubmodule :=
          { carrier := {φ : π.dual.smoothSubmodule |
              ∀ g : GL (Fin n) F, mu ((PadicGL.dualizeRep π.smoothDual) g φ) = 0}
            add_mem' {φ₁ φ₂} h₁ h₂ g := by
              rw [map_add, map_add, h₁ g, h₂ g, add_zero]
            zero_mem' g := by rw [map_zero, map_zero]
            smul_mem' c φ h g := by
              rw [map_smul, map_smul, h g, smul_zero] }
        apply_mem_toSubmodule g φ hφ x := by
          rw [← mul_apply_eq_comp, ← map_mul]
          exact hφ (x * g) }
    have hK_ne_top : Ksub ≠ ⊤ := by
      intro htop
      obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : π.dual.smoothSubmodule, mu φ₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hmu_lin (LinearMap.ext h0)
      have hmem : φ₀ ∈ Ksub.toSubmodule := by
        rw [congrArg Subrepresentation.toSubmodule htop]; trivial
      have h1 := hmem 1
      rw [map_one] at h1
      exact hφ₀ h1
    have hK_bot : Ksub = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top Ksub).resolve_right hK_ne_top
    have hLf_mem : Lf ∈ Ksub.toSubmodule := horb
    rw [congrArg Subrepresentation.toSubmodule hK_bot] at hLf_mem
    exact (Submodule.mem_bot ℂ).mp hLf_mem
  let qEquiv := (LinearMap.quotKerEquivOfSurjective
    (smoothBidualConvMap hadm mu.toLinearMap) hR_surj).symm
  have hq : ∀ x : SchwartzBruhat (GL (Fin n) F) ℂ,
      qEquiv (smoothBidualConvMap hadm mu.toLinearMap x) = Submodule.Quotient.mk x := fun x ↦ by
    apply (LinearMap.quotKerEquivOfSurjective
      (smoothBidualConvMap hadm mu.toLinearMap) hR_surj).injective
    rw [LinearEquiv.apply_symm_apply]; rfl
  let F_map (lam : PadicGL.WhittakerSpace ψ π) : V →ₗ[ℂ] π.dual.smoothSubmodule :=
    (Submodule.liftQ _ ((smoothDualConvMap π hadm.isSmooth lam.toLinearMap).comp
      (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n)).toLinearMap)
      (hker_sub lam)).comp qEquiv.toLinearMap
  have hF_apply : ∀ (lam : PadicGL.WhittakerSpace ψ π) (f : SchwartzBruhat (GL (Fin n) F) ℂ),
      F_map lam (smoothBidualConvMap hadm mu.toLinearMap f) =
        smoothDualConvMap π hadm.isSmooth lam.toLinearMap
          (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) f) := fun lam f ↦ by
    simp only [F_map, LinearMap.comp_apply, LinearEquiv.coe_coe, hq, Submodule.liftQ_apply]
  let toDualInt : PadicGL.WhittakerSpace ψ π →ₗ[ℂ]
      Representation.IntertwiningMap π (PadicGL.dualizeRep π.smoothDual) :=
    { toFun lam :=
        { toLinearMap := F_map lam
          isIntertwining' g := LinearMap.ext fun v ↦ by
            obtain ⟨f, rfl⟩ := hR_surj v
            have hcomm :
                SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) (glLeftTranslate g f) =
                glRightTranslate (PadicGL.antiDiagInvTranspose g)
                  (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) f) := by
              refine DFunLike.ext _ _ fun x ↦ ?_
              change f (g⁻¹ * gkInvolution x) =
                f (gkInvolution (x * PadicGL.antiDiagInvTranspose g))
              rw [gkInvolution_mul, ← gkInvolution_inv, gkInvolution_involutive]
            change F_map lam (π g (smoothBidualConvMap hadm mu.toLinearMap f)) =
              π.smoothDual (PadicGL.antiDiagInvTranspose g)
                (F_map lam (smoothBidualConvMap hadm mu.toLinearMap f))
            rw [← smoothBidualConvMap_glLeftTranslate hadm mu.toLinearMap g f,
              hF_apply, hF_apply, hcomm, smoothDualConvMap_glRightTranslate] }
      map_add' lam₁ lam₂ := Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦ by
        obtain ⟨f, rfl⟩ := hR_surj v
        change F_map (lam₁ + lam₂) (smoothBidualConvMap hadm mu.toLinearMap f) =
          F_map lam₁ (smoothBidualConvMap hadm mu.toLinearMap f) +
            F_map lam₂ (smoothBidualConvMap hadm mu.toLinearMap f)
        rw [hF_apply, hF_apply, hF_apply]
        apply Subtype.ext; apply LinearMap.ext; intro w
        simp [smoothDualConvMap_apply_apply]
      map_smul' c lam := Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦ by
        obtain ⟨f, rfl⟩ := hR_surj v
        change F_map (c • lam) (smoothBidualConvMap hadm mu.toLinearMap f) =
          c • F_map lam (smoothBidualConvMap hadm mu.toLinearMap f)
        rw [hF_apply, hF_apply]
        apply Subtype.ext; apply LinearMap.ext; intro w
        simp [smoothDualConvMap_apply_apply] }
  have hinj : Function.Injective toDualInt := by
    rw [injective_iff_map_eq_zero]
    intro lam hzero
    by_contra hne
    have hlam_lin : lam.toLinearMap ≠ 0 := fun h ↦ hne (Representation.IntertwiningMap.ext h)
    apply smoothDualConvMap_ne_zero hadm.isSmooth hlam_lin
    apply LinearMap.ext; intro f
    have h1 := congrArg
      (fun M : Representation.IntertwiningMap π (PadicGL.dualizeRep π.smoothDual) ↦
        M (smoothBidualConvMap hadm mu.toLinearMap
          (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) f))) hzero
    change F_map lam (smoothBidualConvMap hadm mu.toLinearMap
      (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) f)) = 0 at h1
    have hinv : SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n)
        (SchwartzBruhat.compHomeomorph (gkInvolutionHomeo F n) f) = f :=
      DFunLike.ext _ _ fun x ↦ by
        change f (gkInvolution (gkInvolution x)) = f x
        rw [gkInvolution_involutive]
    rwa [hF_apply, hinv] at h1
  obtain ⟨φ, hφ⟩ := exists_injective_intertwiningMap_to_complex (ρ := π)
    (σ := PadicGL.dualizeRep π.smoothDual) hadm.isSmooth
  have hcomp : Function.Injective (φ.comp toDualInt) := hφ.comp hinj
  exact ⟨Module.Finite.of_injective (φ.comp toDualInt) hcomp,
    (LinearMap.finrank_le_finrank_of_injective hcomp).trans
      (by rw [Module.finrank_self])⟩

/-- **Gelfand–Kazhdan Whittaker Multiplicity-One Theorem (`π̃ ≃ π^\#` Form)**:
let `F` be a non-Archimedean local field, `ψ : AddChar F ℂ` a continuous nontrivial additive
character, and `(π, V)` an irreducible admissible `ℂ`-representation of `GL (Fin n) F` satisfying
the Gelfand–Kazhdan contragredient duality `π.smoothDual ≃ PadicGL.dualizeRep π`. Then
`PadicGL.WhittakerSpace ψ π` is finite-dimensional of dimension at most `1`. -/
theorem finrank_whittakerSpace_le_one_of_isAdmissible_of_dualEquiv
    (ψ : AddChar F ℂ) (hψ_cont : Continuous ψ) (hψ_ne : ∃ a : F, ψ a ≠ 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin n) F) V} (hadm : π.IsAdmissible) [π.IsIrreducible]
    (hdual : Nonempty (π.smoothDual.Equiv (PadicGL.dualizeRep π))) :
    Module.Finite ℂ (PadicGL.WhittakerSpace ψ π) ∧
      Module.finrank ℂ (PadicGL.WhittakerSpace ψ π) ≤ 1 := by
  by_cases hgen : PadicGL.IsGeneric ψ π
  · obtain ⟨e⟩ := hdual
    have hdual_gen : PadicGL.IsGeneric ψ⁻¹ π.smoothDual := by
      rw [PadicGL.isGeneric_congr ψ⁻¹ e, PadicGL.isGeneric_iff]
      have heqv := (whittakerSpaceDualizeRepEquiv ψ⁻¹ π).symm.toEquiv.nontrivial_congr
      rw [inv_inv] at heqv
      exact heqv.mp (PadicGL.isGeneric_iff ψ π |>.mp hgen)
    exact finrank_whittakerSpace_le_one_of_isAdmissible_of_isGeneric_dual ψ hψ_cont hψ_ne
      hadm hdual_gen
  · rw [PadicGL.isGeneric_iff, not_nontrivial_iff_subsingleton] at hgen
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; norm_num⟩

private example {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ) (hψ_cont : Continuous ψ)
    (hψ_ne : ∃ a : F, ψ a ≠ 1) :
    let π := PadicGL.charRep (1 : GL (Fin 1) F →* ℂ)
    Module.Finite ℂ (PadicGL.WhittakerSpace ψ π) ∧
      Module.finrank ℂ (PadicGL.WhittakerSpace ψ π) = 1 := by
  let π := PadicGL.charRep (1 : GL (Fin 1) F →* ℂ)
  have hsm : π.IsSmooth := Representation.isSmooth_iff.mpr fun _ ↦ ⟨⊤, fun _ _ ↦ by simp [π]⟩
  have hadm : π.IsAdmissible := Representation.isAdmissible_of_finite hsm
  have _ : π.IsIrreducible := by
    have : IsSimpleOrder (Submodule ℂ ℂ) :=
      ⟨fun S ↦ by
        by_cases h : (1 : ℂ) ∈ S
        · right; rw [eq_top_iff]; intro z _; simpa using S.smul_mem z h
        · left; rw [eq_bot_iff]; intro z hz
          by_contra hz0
          exact h (by simpa [smul_eq_mul, inv_mul_cancel₀ hz0] using S.smul_mem z⁻¹ hz)⟩
    exact OrderIso.isSimpleOrder_iff
      { toFun := Subrepresentation.toSubmodule
        invFun S := ⟨S, fun _ _ hv ↦ by simpa [π] using hv⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_rel_iff' := Iff.rfl } |>.mpr inferInstance
  have unip_eq_one : ∀ u : AutomorphicForm.maxUnipotentSubgroup F 1, u.1 = 1 := fun u ↦ by
    apply Units.ext; ext i j; fin_cases i; fin_cases j; exact u.2.1 0 0 rfl
  have hdual_gen : PadicGL.IsGeneric ψ⁻¹ π.smoothDual := by
    rw [PadicGL.isGeneric_iff]
    let e0 : π.dual.smoothSubmodule :=
      ⟨LinearMap.id, ⟨⊤, fun g _ ↦ LinearMap.ext fun z ↦ by
        rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
          LinearMap.id_apply, LinearMap.id_apply]
        dsimp only [π]
        rw [PadicGL.charRep_apply, MonoidHom.one_apply, one_mul]⟩⟩
    let mu : PadicGL.WhittakerSpace ψ⁻¹ π.smoothDual :=
      { toLinearMap := (Module.Dual.eval ℂ ℂ 1).comp
          (Submodule.subtype π.dual.smoothSubmodule)
        isIntertwining' u := LinearMap.ext fun φ ↦ by
          have hu := unip_eq_one u
          have hch : PadicGL.genericUnipotentChar F 1 ψ⁻¹ u = 1 := by
            have : u = 1 := Subtype.ext hu
            rw [this, map_one]
          simp [hu, hch] }
    have hmu0 : mu ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun M : PadicGL.WhittakerSpace ψ⁻¹ π.smoothDual ↦ M e0) h0
      simp [mu, e0] at h1
    exact ⟨⟨mu, 0, hmu0⟩⟩
  have hle := (finrank_whittakerSpace_le_one_of_isAdmissible_of_isGeneric_dual ψ hψ_cont hψ_ne
    hadm hdual_gen).2
  have hfin := (finrank_whittakerSpace_le_one_of_isAdmissible_of_isGeneric_dual ψ hψ_cont hψ_ne
    hadm hdual_gen).1
  have hgen : PadicGL.IsGeneric ψ π := by
    rw [PadicGL.isGeneric_iff]
    let lam : PadicGL.WhittakerSpace ψ π :=
      { toLinearMap := LinearMap.id
        isIntertwining' u := LinearMap.ext fun c ↦ by
          have hu := unip_eq_one u
          have hch : PadicGL.genericUnipotentChar F 1 ψ u = 1 := by
            have : u = 1 := Subtype.ext hu
            rw [this, map_one]
          simp [hu, hch] }
    exact ⟨⟨lam, 0, fun h0 ↦ one_ne_zero (congrArg (fun M : PadicGL.WhittakerSpace ψ π ↦ M 1) h0)⟩⟩
  have hpos : 0 < Module.finrank ℂ (PadicGL.WhittakerSpace ψ π) := by
    let _ := (PadicGL.isGeneric_iff ψ π).mp hgen
    exact Module.finrank_pos
  exact ⟨hfin, Nat.le_antisymm hle hpos⟩

end WhittakerMultiplicityOne

end PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker
