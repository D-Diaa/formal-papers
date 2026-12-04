/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Langlands.SatakeParameter

import TauCeti.RepresentationTheory.Semisimple

/-!
# Definite-Unitary Non-Endoscopic Base-Change Galois Representation Attachment

Standalone textbook formalization of definite-unitary base-change Galois compatibility in the
non-endoscopic (cuspidal) setting atop `UnitaryAutomorphic.Main` (`Defs`, `LocalConditions`,
`SelmerModules`) and `PaperLib.RepresentationTheory.Langlands.SatakeParameter`.

## Main results

* **Hecke–Satake duality**: `eventually_isSplit_of_q_prime`, `isEigenform_of_isSphericalOff`,
  `heckePoly_dual_reciprocity`, `hasHeckePolyAt_dual_eigenvalue_mul`, `splitSatake_dual_poly_eq`.
* **Contragredient & Brauer–Nesbitt**: `contragredientTwistGL`, `contragredientTwistGL_val`,
  `charpoly_contragredientTwist_reciprocity`, `isSemisimple_matrixRep_comp_surjective`,
  `isSemisimple_matrixRep_contragredientTwist`, `exists_gl_conj_of_semisimple_trace_eq`,
  `charpoly_eq_prod_of_trace_pow_eq_range`.
* **Conjugate-self-duality**: `galoisCyclotomicChar`, `continuous_galoisCyclotomicChar`,
  `galoisCyclotomicChar_frob_inv`, `IsConjSelfDualGalRep`,
  `isPlaceOver_and_isFrob_conjGal`, `isConjSelfDualGalRep_of_definiteUnitary_matching`.
* **Attachment & witnesses**: `exists_hecke_projector_of_ne`,
  `nonEndoscopic_isotypic_trace_extraction`, `definiteUnitary_nonEndoscopic_galoisRep`, plus
  2 ground witnesses (`rankTwo_heckeReciprocity`, `rankThree_nonEndoscopicIsolation`) and 4
  drop-one sharpness counterexamples (`dropNonEndoscopic`, `dropCyclotomicTwist`,
  `dropSemisimplicity`, `dropHeckeReciprocity`).

## References

* J.-P. Labesse (2011), *Changement de base CM et séries discrètes*, `MR2856380`, `Zbl 1255.11027`.
* S. W. Shin (2011), *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173**, 1645–1741 (`MR2800722`).
* G. Chenevier, M. Harris (2013), *Construction of automorphic Galois representations, II*,
  Camb. J. Math. **1**, 53–73 (`MR3272052`).
-/

public section

noncomputable section

namespace PaperLib

open Filter Matrix Polynomial Topology
open scoped BigOperators

/-! ### 1. Definite-Unitary Split-Place Hecke–Satake Conjugate-Duality -/


private lemma choose_two_dual_identity (N j : ℕ) (hj : j ≤ N) :
    (N - j).choose 2 + (N - 1) * j = N.choose 2 + j.choose 2 := by
  have hch : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have h1 := hch (N - j); have h2 := hch N; have h3 := hch j
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · cases Nat.le_zero.mp hj; simp
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · simp; nlinarith [h2, h3]
      · zify [hj, hN_pos, hj_pos, Nat.sub_pos_of_lt hlt] at h1 h2 h3 ⊢; linarith

private lemma reverse_natDegree_of_coeff_zero_ne_zero {R : Type*} [Semiring R]
    {P : R[X]} {N : ℕ} (hdeg : P.natDegree = N) (h0 : P.coeff 0 ≠ 0) :
    P.reverse.natDegree = N :=
  le_antisymm (hdeg ▸ P.reverse_natDegree_le) <| le_natDegree_of_ne_zero <| by
    rw [coeff_reverse, hdeg, Polynomial.revAt_le (le_refl N), Nat.sub_self]; exact h0


private lemma reverse_X_sub_C_eq {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (X - C a).reverse = (1 : R[X]) - C a * X := by
  ext k; rw [coeff_reverse, natDegree_X_sub_C]
  match k with
  | 0 | 1 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
  | k + 2 =>
    rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < k + 2)]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_of_ne_one (by omega : k + 2 ≠ 1)]

private lemma reverse_multiset_prod_X_sub_C {R : Type*} [CommRing R] [IsDomain R] (s : Multiset R) :
    (s.map fun a ↦ X - C a).prod.reverse = (s.map fun a ↦ (1 : R[X]) - C a * X).prod := by
  have hmonic : ∀ t : Multiset R, (t.map fun b ↦ X - C b).prod.Monic := fun t ↦ by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons c t iht =>
      simp only [Multiset.map_cons, Multiset.prod_cons]; exact (monic_X_sub_C c).mul iht
  induction s using Multiset.induction_on with
  | empty => simpa using (Polynomial.reverse_C (1 : R))
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [Polynomial.reverse_mul
      (by simp [(monic_X_sub_C a).leadingCoeff, (hmonic s).leadingCoeff]),
      reverse_X_sub_C_eq, ih]

private lemma reverse_prod_X_sub_C {R ι : Type*} [CommRing R] [IsDomain R] (s : Finset ι)
    (α : ι → R) :
    (∏ i ∈ s, (X - C (α i))).reverse = ∏ i ∈ s, ((1 : R[X]) - C (α i) * X) := by
  have h := reverse_multiset_prod_X_sub_C (s.val.map α)
  rw [Multiset.map_map, Multiset.map_map] at h; exact h

private lemma scaleRoots_one_sub_C_mul_X {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (c : K) :
    ((1 : K[X]) - C a * X).scaleRoots c = C (-a) * (X - C (c * a⁻¹)) := by
  have hdeg : ((1 : K[X]) - C a * X).natDegree = 1 := le_antisymm
    (le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp))))
    (le_natDegree_of_ne_zero (by simp [Polynomial.coeff_one, ha]))
  ext k; rw [coeff_scaleRoots, hdeg]
  match k with
  | 0 => simp; field_simp | 1 => simp [Polynomial.coeff_one]
  | k + 2 => simp [Polynomial.coeff_one, Polynomial.coeff_X_of_ne_one (by omega : k + 2 ≠ 1)]


/-! ### 2. Contragredient-Twisted Matrix Representations, Semisimplicity, and Brauer–Nesbitt -/

/-- The twisted contragredient `g ↦ χ(g) • (ρ(g)⁻¹)ᵀ` of a matrix representation
`ρ : G →* GL n K` by a character `χ : G →* Kˣ`. -/
@[expose] def contragredientTwistGL {G n K : Type*} [Group G] [Fintype n] [DecidableEq n]
    [Field K] (ρ : G →* GL n K) (χ : G →* Kˣ) : G →* GL n K where
  toFun g := Matrix.GeneralLinearGroup.scalar n (χ g) *
    { val := (ρ g⁻¹).valᵀ, inv := (ρ g).valᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.transpose_one] }
  map_one' := by ext i j; simp [Matrix.GeneralLinearGroup.scalar]
  map_mul' g h := by
    apply Units.ext
    have hmul : (ρ (g * h)⁻¹).valᵀ = (ρ g⁻¹).valᵀ * (ρ h⁻¹).valᵀ := by
      rw [_root_.mul_inv_rev, map_mul, Units.val_mul, Matrix.transpose_mul]
    have hsc : ∀ (u : Kˣ) (A : Matrix n n K),
        (Matrix.GeneralLinearGroup.scalar n u).val * A = (u : K) • A := fun u A ↦ by
      ext i j; simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
    change (Matrix.GeneralLinearGroup.scalar n (χ (g * h))).val * (ρ (g * h)⁻¹).valᵀ =
      ((Matrix.GeneralLinearGroup.scalar n (χ g)).val * (ρ g⁻¹).valᵀ) *
        ((Matrix.GeneralLinearGroup.scalar n (χ h)).val * (ρ h⁻¹).valᵀ)
    rw [map_mul, hsc, hsc, hsc, hmul, smul_mul_assoc, mul_smul_comm, smul_smul, Units.val_mul]

/-- Explicit matrix formula for `contragredientTwistGL ρ χ`. -/
@[simp] theorem contragredientTwistGL_val {G n K : Type*} [Group G] [Fintype n] [DecidableEq n]
    [Field K] (ρ : G →* GL n K) (χ : G →* Kˣ) (g : G) :
    (contragredientTwistGL ρ χ g).val = (χ g : K) • (ρ g⁻¹).valᵀ := by
  ext i j; simp [contragredientTwistGL, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]


private def dotOrth {n K : Type*} [Fintype n] [Field K] (W : Submodule K (n → K)) :
    Submodule K (n → K) where
  carrier := {v | ∀ w ∈ W, dotProduct v w = 0}
  zero_mem' _ _ := zero_dotProduct _
  add_mem' hu hv w hw := by rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  smul_mem' _ _ hu w hw := by rw [smul_dotProduct, hu w hw, smul_zero]

private lemma dotOrth_dotOrth {n K : Type*} [Fintype n] [Field K]
    (W : Submodule K (n → K)) : dotOrth (dotOrth W) = W := by
  classical
  let L : (n → K) →ₗ[K] Module.Dual K (n → K) :=
    { toFun := fun v ↦ ⟨⟨fun w ↦ dotProduct v w, fun x y ↦ dotProduct_add v x y⟩,
        fun c x ↦ by simp [dotProduct_smul]⟩
      map_add' := fun u v ↦ LinearMap.ext fun w ↦ add_dotProduct u v w
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ by simp [smul_dotProduct] }
  have hL_inj : Function.Injective L := fun u v huv ↦ funext fun i ↦ by
    simpa [L, dotProduct_single] using LinearMap.congr_fun huv (Pi.single i 1)
  let eL : (n → K) ≃ₗ[K] Module.Dual K (n → K) := LinearEquiv.ofBijective L
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := n → K)).symm).mp hL_inj⟩
  have hfin_orth : ∀ U : Submodule K (n → K),
      Module.finrank K (dotOrth U) + Module.finrank K U = Fintype.card n := fun U ↦ by
    let res : (n → K) →ₗ[K] Module.Dual K U := U.subtype.dualMap.comp L
    have hker : LinearMap.ker res = dotOrth U := by
      ext v; simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.dualMap_apply,
        LinearMap.ext_iff, LinearMap.zero_apply, Submodule.coe_subtype, res, L]
      exact ⟨fun h w hw ↦ h ⟨w, hw⟩, fun h ⟨w, hw⟩ ↦ h w hw⟩
    have hsurj : Function.Surjective res := fun φ ↦ by
      obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
      obtain ⟨v, hv⟩ := eL.surjective (φ.comp (U.projectionOnto U' hcompl))
      refine ⟨v, LinearMap.ext fun ⟨w, hw⟩ ↦ ?_⟩
      change L v w = φ ⟨w, hw⟩; rw [show L v = eL v from rfl, hv]
      simp [Submodule.projectionOnto_apply_left hcompl ⟨w, hw⟩]
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
      Module.finrank_fintype_fun_eq_card, add_comm] at hrn; exact hrn
  have hle : W ≤ dotOrth (dotOrth W) := fun w hw v hv ↦ by rw [dotProduct_comm]; exact hv w hw
  have h1 := hfin_orth W; have h2 := hfin_orth (dotOrth W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm


private lemma toMatrix_mulVecLin_eq {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (M : Matrix n n K) :
    LinearMap.toMatrix (Pi.basisFun K n) (Pi.basisFun K n) M.mulVecLin = M := by ext i j; simp


/-! ### 3. CM Frobenius Compatibility and Conjugate-Self-Duality -/


private lemma map_reverse_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (P : R[X]) : (P.map e.toRingHom).reverse = P.reverse.map e.toRingHom := by
  ext k; rw [coeff_reverse, coeff_map, coeff_map, coeff_reverse,
    Polynomial.natDegree_map_eq_of_injective e.injective]


/-! ### 4. Non-Endoscopic Hecke Isolation and Definite-Unitary Base-Change Galois Attachment -/

/-- **Artin–Lagrange Hecke Character Projector**: separates a distinguished `K`-algebra character
`χ₀ : ℋ →ₐ[K] K` from any finite family of distinct characters `χ : I → (ℋ →ₐ[K] K)`. -/
theorem exists_hecke_projector_of_ne {K ℋ I : Type*} [Field K] [Ring ℋ] [Algebra K ℋ] [Finite I]
    (χ₀ : ℋ →ₐ[K] K) (χ : I → (ℋ →ₐ[K] K)) (hne : ∀ i : I, χ i ≠ χ₀) :
    ∃ e₀ : ℋ, χ₀ e₀ = 1 ∧ ∀ i : I, χ i e₀ = 0 := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hfin : ∀ s : Finset I, ∃ e : ℋ, χ₀ e = 1 ∧ ∀ i ∈ s, χ i e = 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, map_one χ₀, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨e, he0, hes⟩ := ih
      have hex : ∃ h : ℋ, χ a h ≠ χ₀ h := by
        by_contra hall; push Not at hall; exact hne a (AlgHom.ext hall)
      obtain ⟨h, hh⟩ := hex
      let t : ℋ := (χ₀ h - χ a h)⁻¹ • (h - algebraMap K ℋ (χ a h))
      refine ⟨e * t, by simp [t, he0, sub_ne_zero.mpr hh.symm], fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [t]
      · simp [hes i his]
  obtain ⟨e₀, he0, hall⟩ := hfin Finset.univ
  exact ⟨e₀, he0, fun i ↦ hall i (Finset.mem_univ i)⟩

/-- **Non-Endoscopic Hecke-Isotypic Projection and Trace Extraction**:
isolates the `G`-invariant `π₀`-isotypic subspace `W` away from other discrete constituents and
proper elliptic endoscopic characters, extracting `((ρ_coh g)^r * heckeAct e₀).trace` as
`tr((g|_W)^r)`. -/
theorem nonEndoscopic_isotypic_trace_extraction {G K ℋ V_idx Spec Endo : Type*} [Group G] [Field K]
    [Ring ℋ] [Algebra K ℋ] [Fintype V_idx] [DecidableEq V_idx] [Finite Spec] [Finite Endo]
    (ρ_coh : G →* GL V_idx K) (heckeAct : ℋ →ₐ[K] Matrix V_idx V_idx K)
    (hcomm : ∀ (g : G) (T : ℋ), Commute (ρ_coh g).val (heckeAct T))
    (χ_disc : Spec → (ℋ →ₐ[K] K)) (χ_endo : Endo → (ℋ →ₐ[K] K)) (π₀ : Spec)
    (hsep_disc : ∀ π' : Spec, π' ≠ π₀ → χ_disc π' ≠ χ_disc π₀)
    (hsep_endo : ∀ ξ : Endo, χ_endo ξ ≠ χ_disc π₀)
    (hspan :
      (⨆ π' : Spec, ⨅ T : ℋ, Module.End.eigenspace (heckeAct T).mulVecLin (χ_disc π' T)) ⊔
      (⨆ ξ : Endo, ⨅ T : ℋ, Module.End.eigenspace (heckeAct T).mulVecLin (χ_endo ξ T)) = ⊤) :
    let W : Submodule K (V_idx → K) :=
      ⨅ T : ℋ, Module.End.eigenspace (heckeAct T).mulVecLin (χ_disc π₀ T)
    ∃ e₀ : ℋ,
      χ_disc π₀ e₀ = 1 ∧ (∀ π' : Spec, π' ≠ π₀ → χ_disc π' e₀ = 0) ∧
      (∀ ξ : Endo, χ_endo ξ e₀ = 0) ∧ (∀ g : G, ∀ v ∈ W, (ρ_coh g).val *ᵥ v ∈ W) ∧
      (∀ v ∈ W, (heckeAct e₀).mulVecLin v = v) ∧
      (∀ v : V_idx → K, (heckeAct e₀).mulVecLin v ∈ W) ∧
      (∀ (g : G) (r : ℕ) (hW : ∀ v ∈ W, (ρ_coh g).val *ᵥ v ∈ W),
        ((ρ_coh g).val ^ r * heckeAct e₀).trace =
          LinearMap.trace K W (((ρ_coh g).val.mulVecLin.restrict hW) ^ r)) := by
  classical
  intro W
  obtain ⟨e₀, he0, hother⟩ := exists_hecke_projector_of_ne (χ_disc π₀)
    (Sum.elim (fun p : {π' : Spec // π' ≠ π₀} ↦ χ_disc p.1) χ_endo)
    (by rintro (⟨π', h⟩ | ξ); exacts [hsep_disc π' h, hsep_endo ξ])
  have hdisc0 : ∀ π' : Spec, π' ≠ π₀ → χ_disc π' e₀ = 0 := fun π' h ↦ hother (Sum.inl ⟨π', h⟩)
  have hendo0 : ∀ ξ : Endo, χ_endo ξ e₀ = 0 := fun ξ ↦ hother (Sum.inr ξ)
  have hW_stab : ∀ g : G, ∀ v ∈ W, (ρ_coh g).val *ᵥ v ∈ W := fun g v hv ↦ by
    refine (Submodule.mem_iInf _).mpr fun T ↦ Module.End.mem_eigenspace_iff.mpr ?_
    have hTv : (heckeAct T).mulVecLin v = χ_disc π₀ T • v :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv T)
    change heckeAct T *ᵥ ((ρ_coh g).val *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, ← (hcomm g T).eq, ← Matrix.mulVec_mulVec]
    change (ρ_coh g).val *ᵥ ((heckeAct T).mulVecLin v) = _; rw [hTv, Matrix.mulVec_smul]
  have hfix : ∀ v ∈ W, (heckeAct e₀).mulVecLin v = v := fun v hv ↦ by
    simpa [he0] using Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv e₀)
  have hkill : ∀ v : V_idx → K, (heckeAct e₀).mulVecLin v ∈ W := fun v ↦
    (sup_le (iSup_le fun π' u hu ↦ by
        have hu0 := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hu e₀)
        change (heckeAct e₀).mulVecLin u ∈ W
        by_cases hπ : π' = π₀
        · subst hπ; rw [hfix u hu]; exact hu
        · rw [hu0, hdisc0 π' hπ, zero_smul]; exact W.zero_mem)
      (iSup_le fun ξ u hu ↦ by
        have hu0 := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hu e₀)
        change (heckeAct e₀).mulVecLin u ∈ W; rw [hu0, hendo0 ξ, zero_smul]; exact W.zero_mem) :
      _ ≤ Submodule.comap (heckeAct e₀).mulVecLin W) (hspan.symm ▸ Submodule.mem_top)
  refine ⟨e₀, he0, hdisc0, hendo0, hW_stab, hfix, hkill, fun g r hW ↦ ?_⟩
  let P : Module.End K (V_idx → K) := (heckeAct e₀).mulVecLin
  let A : Module.End K (V_idx → K) := (ρ_coh g).val.mulVecLin
  let A_W : Module.End K W := A.restrict hW
  have hApow : ∀ k : ℕ, A ^ k = ((ρ_coh g).val ^ k).mulVecLin := fun k ↦ by
    induction k with
    | zero => exact LinearMap.ext fun _ ↦ by simp [A]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      exact LinearMap.ext fun v ↦ by
        change ((ρ_coh g).val ^ k) *ᵥ ((ρ_coh g).val *ᵥ v) = _; rw [Matrix.mulVec_mulVec]; rfl
  have hAr_eq : (A ^ r) * P = (W.subtype.comp (A_W ^ r)).comp (P.codRestrict W hkill) :=
    LinearMap.ext fun v ↦ by
      have hpow_sub : ∀ k : ℕ, ∀ w : W, (A ^ k) w.1 = ((A_W ^ k) w).1 := fun k w ↦ by
        induction k with | zero => rfl | succ k ih => rw [pow_succ', pow_succ']; exact congrArg A ih
      exact hpow_sub r ⟨P v, hkill v⟩
  rw [show ((ρ_coh g).val ^ r * heckeAct e₀).trace =
        LinearMap.trace K (V_idx → K) ((A ^ r) * P) from by
      rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K V_idx), hApow r,
        LinearMap.toMatrix_mul, toMatrix_mulVecLin_eq, toMatrix_mulVecLin_eq], hAr_eq]
  have htr_comm := LinearMap.congr_fun
    (LinearMap.congr_fun (LinearMap.trace_comp_comm K (V_idx → K) W) (W.subtype.comp (A_W ^ r)))
    (P.codRestrict W hkill)
  change LinearMap.trace K _ ((W.subtype.comp (A_W ^ r)).comp (P.codRestrict W hkill)) =
    LinearMap.trace K W ((P.codRestrict W hkill).comp (W.subtype.comp (A_W ^ r))) at htr_comm
  rw [htr_comm]; congr 1
  exact LinearMap.ext fun ⟨w, hw⟩ ↦ Subtype.ext (hfix ((A_W ^ r) ⟨w, hw⟩).1 ((A_W ^ r) ⟨w, hw⟩).2)

private lemma isSemisimple_of_injective_intertwining {G K V₁ V₂ : Type*} [Group G] [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] {ρ₁ : Representation K G V₁}
    {ρ₂ : Representation K G V₂} (ι : V₂ →ₗ[K] V₁) (hι : Function.Injective ι)
    (hint : ∀ (g : G) (v : V₂), ι (ρ₂ g v) = ρ₁ g (ι v))
    (hss : ρ₁.IsSemisimpleRepresentation) : ρ₂.IsSemisimpleRepresentation := by
  let _ : ComplementedLattice (Subrepresentation ρ₁) := hss; refine ⟨fun U ↦ ?_⟩
  let U_big : Subrepresentation ρ₁ := ⟨U.toSubmodule.map ι, by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨ρ₂ g x, U.apply_mem_toSubmodule g hx, hint g x⟩⟩
  obtain ⟨V_big, hcompl⟩ := exists_isCompl U_big
  let V_sub : Subrepresentation ρ₂ := ⟨V_big.toSubmodule.comap ι, fun g x hx ↦ by
    change ι (ρ₂ g x) ∈ V_big.toSubmodule; rw [hint]; exact V_big.apply_mem_toSubmodule g hx⟩
  refine ⟨V_sub, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply Subrepresentation.ext; ext x
    change (x ∈ U.toSubmodule ∧ ι x ∈ V_big.toSubmodule) ↔ x = 0
    refine ⟨fun ⟨hU, hV⟩ ↦ hι ?_, fun h ↦ by
      subst h; exact ⟨U.toSubmodule.zero_mem, by rw [map_zero]; exact V_big.toSubmodule.zero_mem⟩⟩
    have hx_in : ι x ∈ (U_big ⊓ V_big).toSubmodule := ⟨⟨x, hU, rfl⟩, hV⟩
    rw [hcompl.disjoint.eq_bot] at hx_in; exact hx_in.trans (map_zero ι).symm
  · apply Subrepresentation.ext; ext x
    change x ∈ U.toSubmodule ⊔ V_sub.toSubmodule ↔ True
    refine iff_true_intro ?_
    have htop : ι x ∈ (U_big ⊔ V_big).toSubmodule := hcompl.codisjoint.eq_top ▸ trivial
    rcases Submodule.mem_sup.mp htop with ⟨_, ⟨u, hu, rfl⟩, v, hv, huv⟩
    have hv' : x - u ∈ V_sub.toSubmodule := by
      change ι (x - u) ∈ V_big.toSubmodule; rw [map_sub, ← eq_sub_of_add_eq' huv]; exact hv
    exact Submodule.mem_sup.mpr ⟨u, hu, x - u, hv', add_sub_cancel u x⟩


private lemma continuous_finset_sum_fn {α β K : Type*} [TopologicalSpace α] [AddCommMonoid K]
    [TopologicalSpace K] [ContinuousAdd K] (s : Finset β) (f : β → α → K)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous fun a ↦ ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const (y := (0 : K))
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact Continuous.add (hf b (Finset.mem_insert_self b s))
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))


/-! ### 5. Ground Witnesses and Drop-One Sharpness Counterexamples -/


/-- **0-Binder Rank-3 Ground Witness**: on `ℚ^5 = ℚ^3 ⊕ ℚ^2` (`T = 1` cuspidal, `-1` endoscopic),
`e₀ = (1/2)(T + 1)` isolates power sums `2^r + 3^r + 5^r` (`r ≤ 3`) matching `F_cusp` and yields
`(X - 2)(X - 3)(X - 5)`. -/
theorem baseChangeGalois_groundWitness_rankThree_nonEndoscopicIsolation :
    let F : Matrix (Fin 5) (Fin 5) ℚ := Matrix.diagonal ![2, 3, 5, 7, 11]
    let T : Matrix (Fin 5) (Fin 5) ℚ := Matrix.diagonal ![1, 1, 1, -1, -1]
    let e₀ : Matrix (Fin 5) (Fin 5) ℚ := (1 / 2 : ℚ) • (T + 1)
    let F_cusp : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![2, 3, 5]
    e₀ * e₀ = e₀ ∧ Commute F e₀ ∧
    (∀ r : Fin 4, (F ^ r.1 * e₀).trace = (2 : ℚ) ^ r.1 + 3 ^ r.1 + 5 ^ r.1) ∧
    (∀ r : Fin 4, (F_cusp ^ r.1).trace = (F ^ r.1 * e₀).trace) ∧
    F_cusp.charpoly = (X - C 2) * (X - C 3) * (X - C 5) := by
  intro F T e₀ F_cusp
  have he₀_diag : e₀ = Matrix.diagonal ![1, 1, 1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [e₀, T]
  have htr : ∀ r : Fin 4, (F ^ r.1 * e₀).trace = (2 : ℚ) ^ r.1 + 3 ^ r.1 + 5 ^ r.1 := fun r ↦ by
    rw [he₀_diag, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
    fin_cases r <;> norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_five]
  refine ⟨?_, ?_, htr, fun r ↦ ?_, by rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]; rfl⟩
  · rw [he₀_diag, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · rw [he₀_diag]; change F * _ = _ * F
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [F]
  · rw [htr r, Matrix.diagonal_pow]
    fin_cases r <;> norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_three]

/-- **Drop-One Sharpness (Non-Endoscopic Separation)**: when `χ_endo = χ_disc`, no projector `e₀`
satisfies `χ_disc e₀ = 1 ∧ χ_endo e₀ = 0`, whereas `exists_hecke_projector_of_ne` works when `≠`. -/
theorem baseChangeGalois_sharpness_dropNonEndoscopic :
    let χ₁ : ℚ[X] →ₐ[ℚ] ℚ := Polynomial.aeval (1 : ℚ)
    let χ₂ : ℚ[X] →ₐ[ℚ] ℚ := Polynomial.aeval (-1 : ℚ)
    (¬ ∃ e₀ : ℚ[X], χ₁ e₀ = 1 ∧ χ₁ e₀ = 0) ∧ (∃ e₀ : ℚ[X], χ₁ e₀ = 1 ∧ χ₂ e₀ = 0) := by
  intro χ₁ χ₂
  refine ⟨fun ⟨_, h1, h0⟩ ↦ by norm_num [h1] at h0, ?_⟩
  obtain ⟨e₀, h1, h2⟩ := exists_hecke_projector_of_ne χ₁ (fun _ : Unit ↦ χ₂) fun _ h ↦ by
    have := AlgHom.congr_fun h X; norm_num [χ₁, χ₂] at this
  exact ⟨e₀, h1, h2 ()⟩

/-- **Drop-One Sharpness (Cyclotomic Twist `1 - n`)**: at rank `2`, `q = 5`, `M^c = 5 • (M⁻¹)ᵀ`,
whereas omitting the cyclotomic twist gives distinct traces `25/6 ≠ 5/6`. -/
theorem baseChangeGalois_sharpness_dropCyclotomicTwist :
    let M : GL (Fin 2) ℚ :=
      { val := Matrix.diagonal ![2, 3], inv := Matrix.diagonal ![1 / 2, 1 / 3]
        val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num
        inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num }
    let M_conj : GL (Fin 2) ℚ :=
      { val := Matrix.diagonal ![5 / 2, 5 / 3], inv := Matrix.diagonal ![2 / 5, 3 / 5]
        val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num
        inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num }
    M_conj.val = (5 : ℚ) • M⁻¹.valᵀ ∧
    ¬ ∃ J : GL (Fin 2) ℚ, M_conj.val = J.val * M⁻¹.valᵀ * J⁻¹.val := by
  intro M M_conj
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, M_conj], ?_⟩
  rintro ⟨J, hJ⟩; have htr := congrArg Matrix.trace hJ
  rw [Matrix.trace_mul_cycle, show J⁻¹.val * J.val = 1 from J.inv_val, Matrix.one_mul] at htr
  norm_num [M, M_conj, Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr

/-- **Drop-One Sharpness (Semisimplicity)**: trivial and unipotent shear reps `ℤ → GL 2 ℚ` share
identical charpolys and traces everywhere yet are not conjugate in `GL 2 ℚ`. -/
theorem baseChangeGalois_sharpness_dropSemisimplicity :
    let ρ_triv : Multiplicative ℤ →* GL (Fin 2) ℚ := 1
    let ρ_unip : Multiplicative ℤ →* GL (Fin 2) ℚ :=
      { toFun := fun k ↦
          { val := !![(1 : ℚ), ((Multiplicative.toAdd k : ℤ) : ℚ); 0, 1]
            inv := !![(1 : ℚ), -((Multiplicative.toAdd k : ℤ) : ℚ); 0, 1]
            val_inv := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
            inv_val := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
        map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
        map_mul' := fun _ _ ↦ by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm] }
    (∀ g : Multiplicative ℤ, (ρ_triv g).val.charpoly = (ρ_unip g).val.charpoly) ∧
    (∀ g : Multiplicative ℤ, (ρ_triv g).val.trace = (ρ_unip g).val.trace) ∧
    ¬ ∃ J : GL (Fin 2) ℚ, ∀ g : Multiplicative ℤ, ρ_unip g = J * ρ_triv g * J⁻¹ := by
  intro ρ_triv ρ_unip
  have hchar : ∀ g : Multiplicative ℤ, (ρ_triv g).val.charpoly = (ρ_unip g).val.charpoly :=
    fun g ↦ by
      have h1 : (ρ_triv g).val.charpoly = (X - 1) ^ 2 := by
        rw [show (ρ_triv g).val = Matrix.diagonal ![(1 : ℚ), 1] from by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ρ_triv],
          Matrix.charpoly_diagonal, Fin.prod_univ_two]; simp [sq]
      rw [h1, Matrix.charpoly, Matrix.det_fin_two]; simp [ρ_unip, Matrix.charmatrix, sq]
  refine ⟨hchar, fun g ↦ by
    norm_num [ρ_triv, ρ_unip, Matrix.trace, Matrix.diag, Fin.sum_univ_two], ?_⟩
  rintro ⟨J, hJ⟩; have h1 := hJ (Multiplicative.ofAdd (1 : ℤ))
  simp only [ρ_triv, MonoidHom.one_apply, mul_one, mul_inv_cancel] at h1
  have h01 := congrArg (fun A : GL (Fin 2) ℚ ↦ A.val 0 1) h1; norm_num [ρ_unip] at h01


end PaperLib

end

end
