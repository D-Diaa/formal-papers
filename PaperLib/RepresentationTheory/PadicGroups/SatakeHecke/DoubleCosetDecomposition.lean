module

public import PaperLib.RepresentationTheory.PadicGroups.SatakeHecke.IwasawaSubgroups
public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.LinearAlgebra.Matrix.Divisibility
public import TauCeti.LinearAlgebra.Matrix.InvariantFactor
public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic

import TauCeti.Algebra.BigOperators.Fin

/-!
# Cartan Double-Coset Decomposition and Coweight Dominance

For a discrete valuation ring `𝒪` with fraction field `F` and uniformizer `ϖ`, this module
establishes the coweight dominance partial order on `Fin n → ℤ`, the all-rank Cartan decomposition
`GL_n(F) = ⨆_{λ antitone} K_n ϖ^λ K_n`, and the Cauchy–Binet dominance bound on double-coset
products under standard Lean axioms.

## Main declarations

* `SphericalHecke.gl_isUnit_det`
* `SphericalHecke.CoweightDominates`, `SphericalHecke.coweightDominates_iff_dominates_rev`
* `SphericalHecke.existsUnique_antitone_mem_doubleCoset`, `SphericalHecke.cartanWeight`,
  `SphericalHecke.cartanWeight_spec`, `SphericalHecke.cartanWeight_eq_iff`
* `SphericalHecke.coweightDominates_of_mem_mul_doubleCoset`,
  `SphericalHecke.nonneg_of_mem_mul_doubleCoset`
* `SphericalHecke.padicTwo_cartan_doubleCoset_ne`,
  `SphericalHecke.padicThree_cartan_doubleCoset_ne`
-/

@[expose] public section

noncomputable section

open Finset Pointwise

namespace SphericalHecke

/-- The underlying matrix of any element in `GL (Fin n) R` has unit determinant. -/
theorem gl_isUnit_det {R : Type*} [CommRing R] {n : ℕ} (k : GL (Fin n) R) :
    IsUnit (k : Matrix (Fin n) (Fin n) R).det :=
  IsUnit.of_mul_eq_one ((k⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).det
    (by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one])

private def permGL (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) R where
  val := Matrix.of fun i j ↦ if j = σ i then 1 else 0
  inv := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  val_inv := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · intro b _ hb
      have hne : i ≠ σ b := by
        intro h
        apply hb
        rw [h, σ.symm_apply_apply]
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (σ.symm i)))

private theorem permGL_mem_integralGL (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permGL F σ ∈ integralGL 𝒪 F n := by
  refine ⟨permGL 𝒪 σ, Units.ext ?_⟩
  ext i j
  simp [permGL]

private theorem permGL_conj_uniformizerDiag {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    permGL F σ * uniformizerDiag F hϖ μ * (permGL F σ)⁻¹ = uniformizerDiag F hϖ (μ ∘ σ) := by
  apply Units.ext
  ext i j
  change ((permGL F σ).val * (uniformizerDiag F hϖ μ).val * (permGL F σ).inv) i j =
    (uniformizerDiag F hϖ (μ ∘ σ)).val i j
  rw [Matrix.mul_apply]
  simp only [permGL, Matrix.of_apply, Matrix.mul_apply, uniformizerDiag_def, TauCeti.diagGL_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hσ : σ i ≠ σ j := σ.injective.ne hij
        simp [hij, hσ]
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (σ i)))
  · intro b _ hb
    simp [hb]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (σ j)))

/-- Coweight dominance order `μ ⊴ λ` on `Fin n → ℤ`: equal total sum and prefix sums bounded above
by those of `λ`. -/
def CoweightDominates {n : ℕ} (μ lam : Fin n → ℤ) : Prop :=
  (∑ i : Fin n, μ i = ∑ i : Fin n, lam i) ∧
    ∀ (r : ℕ) (hr : r ≤ n),
      ∑ j : Fin r, μ (Fin.castLE hr j) ≤ ∑ j : Fin r, lam (Fin.castLE hr j)

/-- Reflexivity of `CoweightDominates`. -/
@[scoped simp]
theorem CoweightDominates.refl {n : ℕ} (μ : Fin n → ℤ) : CoweightDominates μ μ :=
  ⟨rfl, fun _ _ ↦ le_rfl⟩

/-- Transitivity of `CoweightDominates`. -/
theorem CoweightDominates.trans {n : ℕ} {μ ν lam : Fin n → ℤ}
    (h₁ : CoweightDominates μ ν) (h₂ : CoweightDominates ν lam) :
    CoweightDominates μ lam :=
  ⟨h₁.1.trans h₂.1, fun r hr ↦ (h₁.2 r hr).trans (h₂.2 r hr)⟩

/-- Antisymmetry of `CoweightDominates`. -/
theorem CoweightDominates.antisymm {n : ℕ} {μ lam : Fin n → ℤ}
    (h₁ : CoweightDominates μ lam) (h₂ : CoweightDominates lam μ) :
    μ = lam :=
  Fin.eq_of_forall_sum_castLE_eq fun r hr ↦ (h₁.2 r hr).antisymm (h₂.2 r hr)

/-- Addition compatibility of `CoweightDominates`. -/
theorem CoweightDominates.add {n : ℕ} {μ₁ lam₁ μ₂ lam₂ : Fin n → ℤ}
    (h₁ : CoweightDominates μ₁ lam₁) (h₂ : CoweightDominates μ₂ lam₂) :
    CoweightDominates (μ₁ + μ₂) (lam₁ + lam₂) := by
  refine ⟨?_, fun r hr ↦ ?_⟩
  · simp [Finset.sum_add_distrib, h₁.1, h₂.1]
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact add_le_add (h₁.2 r hr) (h₂.2 r hr)

/-- Equivalence between `CoweightDominates` on nonnegative integer tuples and `TauCeti.Dominates`
on their reversed `ℕ`-tuples. -/
theorem coweightDominates_iff_dominates_rev {n : ℕ} {α β : Fin n → ℕ} :
    CoweightDominates (fun i ↦ (β i : ℤ)) (fun i ↦ (α i : ℤ)) ↔
      TauCeti.Dominates (α ∘ Fin.rev) (β ∘ Fin.rev) := by
  rw [TauCeti.dominates_def]
  have hsum_rev : ∀ f : Fin n → ℕ, ∑ i : Fin n, f (Fin.rev i) = ∑ i : Fin n, f i :=
    fun f ↦ Equiv.sum_comp Fin.revPerm f
  have hsplit : ∀ (f : Fin n → ℕ) (r : ℕ) (hr : r ≤ n),
      (∑ j : Fin r, f (Fin.castLE hr j)) +
        (∑ j : Fin (n - r), f (Fin.rev (Fin.castLE (Nat.sub_le n r) j))) =
      ∑ i : Fin n, f i := by
    intro f r hr
    let s₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < r)
    let s₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < r)
    have hpart : ∑ i ∈ s₁, f i + ∑ i ∈ s₂, f i = ∑ i : Fin n, f i :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < r) f
    have hs₁ : ∑ j : Fin r, f (Fin.castLE hr j) = ∑ i ∈ s₁, f i := by
      refine Finset.sum_bij (fun j _ ↦ Fin.castLE hr j) ?_ ?_ ?_ ?_
      · intro j _
        simp [s₁]
      · intro j₁ _ j₂ _ h
        exact Fin.castLE_injective hr h
      · intro i hi
        have hir : i.val < r := (Finset.mem_filter.mp hi).2
        let j₀ : Fin r := ⟨i.val, hir⟩
        exact ⟨j₀, Finset.mem_univ j₀, Fin.ext rfl⟩
      · intro _ _
        rfl
    have hs₂ : ∑ j : Fin (n - r), f (Fin.rev (Fin.castLE (Nat.sub_le n r) j)) =
        ∑ i ∈ s₂, f i := by
      refine Finset.sum_bij (fun j _ ↦ Fin.rev (Fin.castLE (Nat.sub_le n r) j)) ?_ ?_ ?_ ?_
      · intro j _
        simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev,
          Fin.val_castLE]
        omega
      · intro j₁ _ j₂ _ h
        exact Fin.castLE_injective (Nat.sub_le n r) (Fin.rev_injective h)
      · intro i hi
        have hir : r ≤ i.val := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
        have hj_lt : n - 1 - i.val < n - r := by omega
        let j₀ : Fin (n - r) := ⟨n - 1 - i.val, hj_lt⟩
        refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
        apply Fin.ext
        simp only [j₀, Fin.val_rev, Fin.val_castLE]
        omega
      · intro _ _
        rfl
    rw [hs₁, hs₂, hpart]
  constructor
  · rintro ⟨htot, hpref⟩
    have htot_nat : ∑ i : Fin n, β i = ∑ i : Fin n, α i := by
      have hcast : ((∑ i : Fin n, β i : ℕ) : ℤ) = ((∑ i : Fin n, α i : ℕ) : ℤ) := by
        simpa using htot
      exact Nat.cast_inj.mp hcast
    refine ⟨?_, fun s hs ↦ ?_⟩
    · simp only [Function.comp_apply, hsum_rev, htot_nat]
    · have hr : n - s ≤ n := Nat.sub_le n s
      have hss : n - (n - s) = s := Nat.sub_sub_self hs
      have hle_z := hpref (n - s) hr
      have hle_nat :
          ∑ j : Fin (n - s), β (Fin.castLE hr j) ≤
            ∑ j : Fin (n - s), α (Fin.castLE hr j) := by
        have hcast :
            ((∑ j : Fin (n - s), β (Fin.castLE hr j) : ℕ) : ℤ) ≤
              ((∑ j : Fin (n - s), α (Fin.castLE hr j) : ℕ) : ℤ) := by
          simpa using hle_z
        exact Nat.cast_le.mp hcast
      have hα := hsplit α (n - s) hr
      have hβ := hsplit β (n - s) hr
      have hcast_eq : ∀ f : Fin n → ℕ,
          ∑ j : Fin (n - (n - s)), f (Fin.rev (Fin.castLE (Nat.sub_le n (n - s)) j)) =
          ∑ j : Fin s, f (Fin.rev (Fin.castLE hs j)) := by
        intro f
        refine Finset.sum_bij
          (fun j _ ↦ (⟨j.val, Nat.lt_of_lt_of_eq j.isLt hss⟩ : Fin s))
          (fun j _ ↦ Finset.mem_univ (⟨j.val, Nat.lt_of_lt_of_eq j.isLt hss⟩ : Fin s))
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦
            let j₀ : Fin (n - (n - s)) := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hss.symm⟩
            ⟨j₀, Finset.mem_univ j₀, Fin.ext rfl⟩)
          (fun j _ ↦ congrArg f (Fin.ext rfl))
      rw [hcast_eq α] at hα
      rw [hcast_eq β] at hβ
      simp only [Function.comp_apply]
      omega
  · rintro ⟨htot_rev, hpref_rev⟩
    have htot_nat : ∑ i : Fin n, β i = ∑ i : Fin n, α i := by
      simpa only [Function.comp_apply, hsum_rev] using htot_rev
    refine ⟨?_, fun r hr ↦ ?_⟩
    · have hcast : ((∑ i : Fin n, β i : ℕ) : ℤ) = ((∑ i : Fin n, α i : ℕ) : ℤ) :=
        congrArg Nat.cast htot_nat
      simpa using hcast
    · have hs : n - r ≤ n := Nat.sub_le n r
      have hle_rev := hpref_rev (n - r) hs
      simp only [Function.comp_apply] at hle_rev
      have hα := hsplit α r hr
      have hβ := hsplit β r hr
      have hle_nat : ∑ j : Fin r, β (Fin.castLE hr j) ≤ ∑ j : Fin r, α (Fin.castLE hr j) := by
        omega
      have hcast :
          ((∑ j : Fin r, β (Fin.castLE hr j) : ℕ) : ℤ) ≤
            ((∑ j : Fin r, α (Fin.castLE hr j) : ℕ) : ℤ) :=
        Nat.cast_le.mpr hle_nat
      simpa using hcast

/-- Existence half of the all-rank Cartan decomposition `GL_n(F) = ⋃_{λ antitone} K_n ϖ^λ K_n`. -/
theorem exists_antitone_mem_doubleCoset {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) :
    ∃ lam : Fin n → ℤ, Antitone lam ∧ g ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) := by
  obtain ⟨m, A, hA⟩ := exists_pow_uniformizer_smul_integral hϖ (g : Matrix (Fin n) (Fin n) F)
  obtain ⟨L, Q, s, hL, hQ, hs_dvd, hLAQ⟩ :=
    Matrix.exists_smith_normal_form_of_isDiscreteValuationRing A
  have hϖF : algebraMap 𝒪 F (ϖ ^ m) ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)).mpr
      (pow_ne_zero m hϖ.ne_zero)
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hdetA : (A.map (algebraMap 𝒪 F)).det = algebraMap 𝒪 F A.det :=
      (RingHom.map_det (algebraMap 𝒪 F) A).symm
    rw [h0, map_zero, ← hA, Matrix.det_smul, Fintype.card_fin] at hdetA
    exact mul_ne_zero (pow_ne_zero n hϖF) (Matrix.GeneralLinearGroup.det g).ne_zero hdetA
  have hs_ne : ∀ i : Fin n, s i ≠ 0 := by
    intro i hi
    have hdiag_det : (Matrix.diagonal s).det = 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [← hLAQ, Matrix.det_mul, Matrix.det_mul] at hdiag_det
    have hLA_ne : (L.det * A.det) * Q.det ≠ 0 :=
      mul_ne_zero (mul_ne_zero hL.ne_zero hAdet) hQ.ne_zero
    exact hLA_ne hdiag_det
  have hs_fac : ∀ i : Fin n, ∃ (a : ℕ) (u : 𝒪ˣ), s i = (u : 𝒪) * ϖ ^ a :=
    fun i ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hs_ne i) hϖ
  let a : Fin n → ℕ := fun i ↦ Classical.choose (hs_fac i)
  let u : Fin n → 𝒪ˣ := fun i ↦ Classical.choose (Classical.choose_spec (hs_fac i))
  have ha_mono : Monotone a := by
    intro i j hij
    have hd := hs_dvd hij
    have hv := (IsDiscreteValuationRing.addVal_le_iff_dvd).mpr hd
    have hval_eq : ∀ idx : Fin n, IsDiscreteValuationRing.addVal 𝒪 (s idx) = a idx := by
      intro idx
      have hspec := Classical.choose_spec (Classical.choose_spec (hs_fac idx))
      rw [hspec, (IsDiscreteValuationRing.addVal 𝒪).map_mul,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit (u idx), zero_add,
        (IsDiscreteValuationRing.addVal 𝒪).map_pow,
        IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
    rw [hval_eq i, hval_eq j] at hv
    exact Nat.cast_le.mp hv
  let lam : Fin n → ℤ := fun i ↦ (a (Fin.rev i) : ℤ) - m
  have hlam_anti : Antitone lam := by
    intro i j hij
    simp only [lam]
    have hale : a (Fin.rev j) ≤ a (Fin.rev i) :=
      ha_mono ((Fin.rev_le_rev (i := j) (j := i)).mpr hij)
    omega
  let L_gl : GL (Fin n) 𝒪 := Matrix.nonsingInvUnit L hL
  let Q_gl : GL (Fin n) 𝒪 := Matrix.nonsingInvUnit Q hQ
  let U_gl : GL (Fin n) 𝒪 := TauCeti.diagGL u
  let L_F : GL (Fin n) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L_gl
  let Q_F : GL (Fin n) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q_gl
  let U_F : GL (Fin n) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) U_gl
  let w₀ : GL (Fin n) F := permGL F Fin.revPerm
  refine ⟨lam, hlam_anti, DoubleCoset.mem_doubleCoset.mpr ?_⟩
  refine ⟨L_F⁻¹ * U_F * w₀, ?_, w₀⁻¹ * Q_F⁻¹, ?_, ?_⟩
  · exact (integralGL 𝒪 F n).mul_mem
      ((integralGL 𝒪 F n).mul_mem ((integralGL 𝒪 F n).inv_mem ⟨L_gl, rfl⟩) ⟨U_gl, rfl⟩)
      (permGL_mem_integralGL 𝒪 F Fin.revPerm)
  · exact (integralGL 𝒪 F n).mul_mem
      ((integralGL 𝒪 F n).inv_mem (permGL_mem_integralGL 𝒪 F Fin.revPerm))
      ((integralGL 𝒪 F n).inv_mem ⟨Q_gl, rfl⟩)
  · have hw_conj : w₀ * uniformizerDiag F hϖ lam * w₀⁻¹ =
        uniformizerDiag F hϖ (fun i ↦ (a i : ℤ) - m) := by
      have hc := permGL_conj_uniformizerDiag F hϖ Fin.revPerm lam
      simpa [w₀, lam, Function.comp_def] using hc
    have hmul_assoc :
        (L_F⁻¹ * U_F * w₀) * uniformizerDiag F hϖ lam * (w₀⁻¹ * Q_F⁻¹) =
          L_F⁻¹ * (U_F * uniformizerDiag F hϖ (fun i ↦ (a i : ℤ) - m)) * Q_F⁻¹ := by
      calc
        (L_F⁻¹ * U_F * w₀) * uniformizerDiag F hϖ lam * (w₀⁻¹ * Q_F⁻¹)
          = L_F⁻¹ * (U_F * (w₀ * uniformizerDiag F hϖ lam * w₀⁻¹)) * Q_F⁻¹ := by
            simp [mul_assoc]
        _ = L_F⁻¹ * (U_F * uniformizerDiag F hϖ (fun i ↦ (a i : ℤ) - m)) * Q_F⁻¹ := by
            rw [hw_conj]
    rw [hmul_assoc]
    have hLAQ_F : L_F * (g * uniformizerDiag F hϖ (fun _ ↦ (m : ℤ))) * Q_F =
        U_F * uniformizerDiag F hϖ (fun i ↦ (a i : ℤ)) := by
      apply Units.ext
      have hmap_LAQ : (L * A * Q).map (algebraMap 𝒪 F) =
          (Matrix.diagonal s).map (algebraMap 𝒪 F) :=
        congrArg (fun M ↦ M.map (algebraMap 𝒪 F)) hLAQ
      have hA_diag : A.map (algebraMap 𝒪 F) =
          ((g * uniformizerDiag F hϖ (fun _ ↦ (m : ℤ)) : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) := by
        rw [← hA]
        have hdiag_m :
            ((uniformizerDiag F hϖ (fun _ : Fin n ↦ (m : ℤ))) : Matrix (Fin n) (Fin n) F) =
              Matrix.diagonal (fun _ ↦ (algebraMap 𝒪 F ϖ) ^ m) := by
          rw [uniformizerDiag_def, TauCeti.diagGL_coe]
          congr 1
        rw [Units.val_mul, hdiag_m]
        ext i j
        simp [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
      have hlhs : (L * A * Q).map (algebraMap 𝒪 F) =
          ((L_F * (g * uniformizerDiag F hϖ (fun _ ↦ (m : ℤ))) * Q_F : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) := by
        rw [matrix_map_mul, matrix_map_mul, hA_diag]
        rfl
      have hrhs : (Matrix.diagonal s).map (algebraMap 𝒪 F) =
          ((U_F * uniformizerDiag F hϖ (fun i ↦ (a i : ℤ)) : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) := by
        have hU_mat :
            (U_F : Matrix (Fin n) (Fin n) F) =
              Matrix.diagonal (fun i ↦ algebraMap 𝒪 F (u i)) := by
          ext x y
          rw [Matrix.GeneralLinearGroup.val_map_apply, TauCeti.diagGL_coe]
          by_cases hxy : x = y
          · subst hxy
            simp
          · simp [hxy]
        have hD_mat :
            (uniformizerDiag F hϖ (fun i ↦ (a i : ℤ)) : Matrix (Fin n) (Fin n) F) =
              Matrix.diagonal (fun i ↦ (algebraMap 𝒪 F ϖ) ^ a i) := by
          rw [uniformizerDiag_def, TauCeti.diagGL_coe]
          congr 1
        rw [Units.val_mul, hU_mat, hD_mat, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          have hspec : s i = (u i : 𝒪) * ϖ ^ a i :=
            Classical.choose_spec (Classical.choose_spec (hs_fac i))
          simp only [Matrix.map_apply, Matrix.diagonal_apply_eq]
          rw [hspec, map_mul, map_pow]
        · simp only [Matrix.map_apply, Matrix.diagonal_apply_ne _ hij, map_zero]
      exact hlhs.symm.trans (hmap_LAQ.trans hrhs)
    have hshift :
        uniformizerDiag F hϖ (fun i ↦ (a i : ℤ) - m) =
          uniformizerDiag F hϖ (fun i ↦ (a i : ℤ)) *
            (uniformizerDiag F hϖ (fun _ ↦ (m : ℤ)))⁻¹ := by
      rw [uniformizerDiag_neg, ← uniformizerDiag_add]
      congr 1
    rw [hshift]
    have hcomm_raw := uniformizerDiag_const_mul_comm F hϖ (-(m : ℤ)) Q_F⁻¹
    have hneg_m :
        uniformizerDiag F hϖ (fun _ : Fin n ↦ -(m : ℤ)) =
          (uniformizerDiag F hϖ (fun _ ↦ (m : ℤ)))⁻¹ :=
      (uniformizerDiag_neg F hϖ (fun _ : Fin n ↦ (m : ℤ))).symm
    rw [hneg_m] at hcomm_raw
    calc
      g = L_F⁻¹ * (L_F * (g * uniformizerDiag F hϖ (fun _ ↦ (m : ℤ))) * Q_F) * Q_F⁻¹ *
            (uniformizerDiag F hϖ (fun _ ↦ (m : ℤ)))⁻¹ := by
          simp [mul_assoc]
      _ = L_F⁻¹ * (U_F * uniformizerDiag F hϖ (fun i ↦ (a i : ℤ))) * Q_F⁻¹ *
            (uniformizerDiag F hϖ (fun _ ↦ (m : ℤ)))⁻¹ := by
          rw [hLAQ_F]
      _ = L_F⁻¹ * (U_F * (uniformizerDiag F hϖ (fun i ↦ (a i : ℤ)) *
            (uniformizerDiag F hϖ (fun _ ↦ (m : ℤ)))⁻¹)) * Q_F⁻¹ := by
          simp only [mul_assoc]
          rw [← hcomm_raw]

/-- Uniqueness half of the all-rank Cartan decomposition: two antitone coweights with equal
`GL_n(𝒪)`-double cosets coincide. -/
theorem eq_of_antitone_doubleCoset_eq {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} {lam ν : Fin n → ℤ}
    (hlam : Antitone lam) (hν : Antitone ν)
    (hmem : uniformizerDiag F hϖ lam ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ ν)) :
    lam = ν := by
  by_cases hn : n = 0
  · subst hn
    exact Subsingleton.elim lam ν
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  let M : ℕ := Int.toNat (max 0 (max (-lam lastIdx) (-ν lastIdx)))
  have hlam_nonneg : ∀ i : Fin n, 0 ≤ lam i + M := by
    intro i
    have h_idx : i ≤ lastIdx :=
      (Fin.le_iff_val_le_val (a := i) (b := lastIdx)).mpr (Nat.le_sub_one_of_lt i.isLt)
    have hle : lam lastIdx ≤ lam i := hlam h_idx
    have hm1 : -lam lastIdx ≤ max (-lam lastIdx) (-ν lastIdx) := le_max_left _ _
    have hm2 : max (-lam lastIdx) (-ν lastIdx) ≤ max 0 (max (-lam lastIdx) (-ν lastIdx)) :=
      le_max_right _ _
    omega
  have hν_nonneg : ∀ i : Fin n, 0 ≤ ν i + M := by
    intro i
    have h_idx : i ≤ lastIdx :=
      (Fin.le_iff_val_le_val (a := i) (b := lastIdx)).mpr (Nat.le_sub_one_of_lt i.isLt)
    have hle : ν lastIdx ≤ ν i := hν h_idx
    have hm1 : -ν lastIdx ≤ max (-lam lastIdx) (-ν lastIdx) := le_max_right _ _
    have hm2 : max (-lam lastIdx) (-ν lastIdx) ≤ max 0 (max (-lam lastIdx) (-ν lastIdx)) :=
      le_max_right _ _
    omega
  let a : Fin n → ℕ := fun i ↦ (lam (Fin.rev i) + M).toNat
  let b : Fin n → ℕ := fun i ↦ (ν (Fin.rev i) + M).toNat
  have ha_mono : Monotone a := by
    intro i j hij
    have hrev : lam (Fin.rev i) ≤ lam (Fin.rev j) :=
      hlam ((Fin.rev_le_rev (i := j) (j := i)).mpr hij)
    have hi0 := hlam_nonneg (Fin.rev i)
    have hj0 := hlam_nonneg (Fin.rev j)
    dsimp only [a]
    omega
  have hb_mono : Monotone b := by
    intro i j hij
    have hrev : ν (Fin.rev i) ≤ ν (Fin.rev j) :=
      hν ((Fin.rev_le_rev (i := j) (j := i)).mpr hij)
    have hi0 := hν_nonneg (Fin.rev i)
    have hj0 := hν_nonneg (Fin.rev j)
    dsimp only [b]
    omega
  obtain ⟨k₁, ⟨L_gl, rfl⟩, k₂, ⟨Q_gl, rfl⟩, hkq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  let w₀ : GL (Fin n) 𝒪 := permGL 𝒪 Fin.revPerm
  let L' : GL (Fin n) 𝒪 := w₀ * L_gl * w₀⁻¹
  let Q' : GL (Fin n) 𝒪 := w₀ * Q_gl * w₀⁻¹
  have hmat_eq :
      (L' : Matrix (Fin n) (Fin n) 𝒪) * Matrix.diagonal (fun i ↦ ϖ ^ b i) *
        (Q' : Matrix (Fin n) (Fin n) 𝒪) =
      Matrix.diagonal (fun i ↦ ϖ ^ a i) := by
    apply Matrix.map_injective (f := algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)
    dsimp only
    have hshift :
        permGL F Fin.revPerm *
          ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L_gl * uniformizerDiag F hϖ ν *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q_gl) *
            uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ =
        permGL F Fin.revPerm *
          (uniformizerDiag F hϖ lam * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ :=
      congrArg (fun g ↦
        permGL F Fin.revPerm * (g * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹) hkq.symm
    have hcommQ := uniformizerDiag_const_mul_comm F hϖ (M : ℤ)
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q_gl)
    have hlhs_F :
        permGL F Fin.revPerm *
          (uniformizerDiag F hϖ lam * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ =
        uniformizerDiag F hϖ (fun i ↦ (a i : ℤ)) := by
      rw [← uniformizerDiag_add, permGL_conj_uniformizerDiag]
      congr 1
      funext i
      have hi := Int.toNat_of_nonneg (hlam_nonneg (Fin.rev i))
      simpa [a] using hi.symm
    have hrhs_F :
        permGL F Fin.revPerm *
          ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L_gl * uniformizerDiag F hϖ ν *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q_gl) *
            uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ =
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L' *
          uniformizerDiag F hϖ (fun i ↦ (b i : ℤ)) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q' := by
      have hνM :
          permGL F Fin.revPerm *
            (uniformizerDiag F hϖ ν * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
            (permGL F Fin.revPerm)⁻¹ =
          uniformizerDiag F hϖ (fun i ↦ (b i : ℤ)) := by
        rw [← uniformizerDiag_add, permGL_conj_uniformizerDiag]
        congr 1
        funext i
        have hi := Int.toNat_of_nonneg (hν_nonneg (Fin.rev i))
        simpa [b] using hi.symm
      have hw_map : ∀ k : GL (Fin n) 𝒪,
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (w₀ * k * w₀⁻¹) =
          permGL F Fin.revPerm * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k *
            (permGL F Fin.revPerm)⁻¹ := by
        intro k
        apply Units.ext
        ext i j
        simp [w₀, permGL, Matrix.mul_apply]
      rw [hw_map L_gl, hw_map Q_gl, ← hνM]
      simp only [mul_assoc]
      rw [← mul_assoc (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q_gl), ← hcommQ]
      simp [mul_assoc]
    rw [hrhs_F, hlhs_F] at hshift
    have hval := congrArg Units.val hshift
    have hdiag_map : ∀ c : Fin n → ℕ,
        (Matrix.diagonal fun i ↦ ϖ ^ c i).map (algebraMap 𝒪 F) =
          (uniformizerDiag F hϖ (fun i ↦ (c i : ℤ)) : Matrix (Fin n) (Fin n) F) := by
      intro c
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [uniformizerDiag_def, val_uniformizerUnit]
      · simp [uniformizerDiag_def, hij]
    rw [matrix_map_mul, matrix_map_mul, hdiag_map b, hdiag_map a]
    exact hval
  have hab : a = b := by
    apply Fin.eq_of_forall_sum_castLE_eq
    intro k hk
    have hdvd_a : ∀ ⦃i j : Fin n⦄, i ≤ j → (ϖ ^ a i : 𝒪) ∣ ϖ ^ a j :=
      fun _ _ hij ↦ pow_dvd_pow ϖ (ha_mono hij)
    have hdvd_b : ∀ ⦃i j : Fin n⦄, i ≤ j → (ϖ ^ b i : 𝒪) ∣ ϖ ^ b j :=
      fun _ _ hij ↦ pow_dvd_pow ϖ (hb_mono hij)
    have hv_nonneg : ∀ x : 𝒪, 0 ≤ IsDiscreteValuationRing.addVal 𝒪 x :=
      fun _ ↦ bot_le
    obtain ⟨f, g_sub, hfg⟩ :=
      Matrix.exists_valuation_det_submatrix_eq_prefixSum_of_mul_mul_eq_diagonal
        hv_nonneg (gl_isUnit_det L') (gl_isUnit_det Q') hdvd_a hmat_eq hk
    have hle1 :=
      Matrix.prefixSum_le_valuation_det_submatrix_of_mul_mul_eq_diagonal
        hv_nonneg (by simp) (by simp) hdvd_b
        (by simp : (1 : Matrix (Fin n) (Fin n) 𝒪) *
          Matrix.diagonal (fun i ↦ ϖ ^ b i) * 1 = Matrix.diagonal (fun i ↦ ϖ ^ b i))
        hk f g_sub
    rw [hfg] at hle1
    obtain ⟨f', g_sub', hfg'⟩ :=
      Matrix.exists_valuation_det_submatrix_eq_prefixSum_of_mul_mul_eq_diagonal
        hv_nonneg (by simp) (by simp) hdvd_b
        (by simp : (1 : Matrix (Fin n) (Fin n) 𝒪) *
          Matrix.diagonal (fun i ↦ ϖ ^ b i) * 1 = Matrix.diagonal (fun i ↦ ϖ ^ b i))
        hk
    have hle2 :=
      Matrix.prefixSum_le_valuation_det_submatrix_of_mul_mul_eq_diagonal
        hv_nonneg (gl_isUnit_det L') (gl_isUnit_det Q') hdvd_a hmat_eq hk f' g_sub'
    rw [hfg'] at hle2
    have hpref_eq := le_antisymm hle1 hle2
    have hval_pow : ∀ c : Fin n → ℕ,
        TauCeti.prefixSum k (fun i ↦ IsDiscreteValuationRing.addVal 𝒪 (ϖ ^ c i)) =
          ((∑ j : Fin k, c (Fin.castLE hk j) : ℕ) : ℕ∞) := by
      intro c
      rw [← (IsDiscreteValuationRing.addVal 𝒪).map_prod_castLE hk]
      have hmap : ∀ s : Finset (Fin k),
          IsDiscreteValuationRing.addVal 𝒪 (∏ j ∈ s, ϖ ^ c (Fin.castLE hk j)) =
            ∑ j ∈ s, ((c (Fin.castLE hk j) : ℕ) : ℕ∞) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ihs =>
          rw [Finset.prod_insert hx, Finset.sum_insert hx,
            (IsDiscreteValuationRing.addVal 𝒪).map_mul, ihs,
            (IsDiscreteValuationRing.addVal 𝒪).map_pow,
            IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
      simpa using hmap Finset.univ
    rw [hval_pow b, hval_pow a] at hpref_eq
    exact (Nat.cast_inj.mp hpref_eq).symm
  funext i
  have hi := congrFun hab (Fin.rev i)
  have hlam_i := Int.toNat_of_nonneg (hlam_nonneg i)
  have hν_i := Int.toNat_of_nonneg (hν_nonneg i)
  simp only [a, b, Fin.rev_rev] at hi
  omega

/-- Full all-rank Cartan decomposition with uniqueness of the antitone coweight `λ`. -/
theorem existsUnique_antitone_mem_doubleCoset {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) :
    ∃! lam : Fin n → ℤ, Antitone lam ∧ g ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) := by
  obtain ⟨lam, hlam, hmem⟩ := exists_antitone_mem_doubleCoset (𝒪 := 𝒪) (F := F) hϖ g
  refine ⟨lam, ⟨hlam, hmem⟩, fun ν ⟨hν, hmem_ν⟩ ↦ ?_⟩
  have hdc_eq :
      glDoubleCoset 𝒪 F (uniformizerDiag F hϖ ν) =
        glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) :=
    DoubleCoset.eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨g, hmem_ν, hmem⟩)
  apply (eq_of_antitone_doubleCoset_eq (F := F) hϖ hlam hν ?_).symm
  rw [hdc_eq]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

/-- Canonical Cartan coweight `cartanWeight F hϖ g : Fin n → ℤ` of an element `g : GL (Fin n) F`. -/
def cartanWeight {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) : Fin n → ℤ :=
  Classical.choose (existsUnique_antitone_mem_doubleCoset hϖ g)

/-- Specification of `cartanWeight`: it is antitone and `g ∈ K_n ϖ^(cartanWeight F hϖ g) K_n`. -/
theorem cartanWeight_spec {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) :
    Antitone (cartanWeight F hϖ g) ∧
      g ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ (cartanWeight F hϖ g)) :=
  (Classical.choose_spec (existsUnique_antitone_mem_doubleCoset hϖ g)).1

/-- Uniqueness of `cartanWeight` on double cosets. -/
theorem cartanWeight_eq_iff {𝒪 : Type*} (F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) {lam : Fin n → ℤ}
    (hlam : Antitone lam) :
    cartanWeight F hϖ g = lam ↔ g ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) := by
  constructor
  · rintro rfl
    exact (cartanWeight_spec F hϖ g).2
  · intro hmem
    exact ((Classical.choose_spec (existsUnique_antitone_mem_doubleCoset hϖ g)).2 lam
      ⟨hlam, hmem⟩).symm

/-- Dominance bound on products of Cartan double cosets: if `x ∈ K_n ϖ^α K_n`,
`y ∈ K_n ϖ^β K_n`, and `x * y ∈ K_n ϖ^γ K_n` for antitone `α, β, γ`, then `γ ⊴ α + β`. -/
theorem coweightDominates_of_mem_mul_doubleCoset {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} {α β γ : Fin n → ℤ}
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ)
    {x y : GL (Fin n) F}
    (hx : x ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ α))
    (hy : y ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ β))
    (hxy : x * y ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ γ)) :
    CoweightDominates γ (α + β) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨by simp, fun r hr ↦ by
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
      simp⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  let M : ℕ := Int.toNat (max 0 (max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx))))
  have hα_nonneg : ∀ i : Fin n, 0 ≤ α i + M := by
    intro i
    have h_idx : i ≤ lastIdx :=
      (Fin.le_iff_val_le_val (a := i) (b := lastIdx)).mpr (Nat.le_sub_one_of_lt i.isLt)
    have hle := hα h_idx
    have hm1 : -α lastIdx ≤ max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx)) := le_max_left _ _
    have hm2 : max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx)) ≤
        max 0 (max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx))) := le_max_right _ _
    omega
  have hβ_nonneg : ∀ i : Fin n, 0 ≤ β i + M := by
    intro i
    have h_idx : i ≤ lastIdx :=
      (Fin.le_iff_val_le_val (a := i) (b := lastIdx)).mpr (Nat.le_sub_one_of_lt i.isLt)
    have hle := hβ h_idx
    have hm0 : -β lastIdx ≤ max (-β lastIdx) (-γ lastIdx) := le_max_left _ _
    have hm1 : max (-β lastIdx) (-γ lastIdx) ≤
        max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx)) := le_max_right _ _
    have hm2 : max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx)) ≤
        max 0 (max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx))) := le_max_right _ _
    omega
  have hγ_nonneg : ∀ i : Fin n, 0 ≤ γ i + 2 * (M : ℤ) := by
    intro i
    have h_idx : i ≤ lastIdx :=
      (Fin.le_iff_val_le_val (a := i) (b := lastIdx)).mpr (Nat.le_sub_one_of_lt i.isLt)
    have hle := hγ h_idx
    have hm0 : -γ lastIdx ≤ max (-β lastIdx) (-γ lastIdx) := le_max_right _ _
    have hm1 : max (-β lastIdx) (-γ lastIdx) ≤
        max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx)) := le_max_right _ _
    have hm2 : max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx)) ≤
        max 0 (max (-α lastIdx) (max (-β lastIdx) (-γ lastIdx))) := le_max_right _ _
    omega
  let a : Fin n → ℕ := fun i ↦ (α i + M).toNat
  let b : Fin n → ℕ := fun i ↦ (β i + M).toNat
  let c : Fin n → ℕ := fun i ↦ (γ i + 2 * (M : ℤ)).toNat
  have ha_mono : Monotone (a ∘ Fin.rev) := by
    intro i j hij
    have hrev := hα ((Fin.rev_le_rev (i := j) (j := i)).mpr hij)
    have hi0 := hα_nonneg (Fin.rev i)
    have hj0 := hα_nonneg (Fin.rev j)
    simp only [Function.comp_apply, a]
    omega
  have hb_mono : Monotone (b ∘ Fin.rev) := by
    intro i j hij
    have hrev := hβ ((Fin.rev_le_rev (i := j) (j := i)).mpr hij)
    have hi0 := hβ_nonneg (Fin.rev i)
    have hj0 := hβ_nonneg (Fin.rev j)
    simp only [Function.comp_apply, b]
    omega
  obtain ⟨kx₁, ⟨Lx₁, rfl⟩, kx₂, ⟨Qx₁, rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  obtain ⟨ky₁, ⟨Ly₁, rfl⟩, ky₂, ⟨Qy₁, rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  obtain ⟨kz₁, ⟨Lz₁, rfl⟩, kz₂, ⟨Qz₁, rfl⟩, hxyz⟩ := DoubleCoset.mem_doubleCoset.mp hxy
  let w₀ : GL (Fin n) 𝒪 := permGL 𝒪 Fin.revPerm
  let P_gl : GL (Fin n) 𝒪 := w₀ * Lz₁⁻¹ * Lx₁ * w₀⁻¹
  let Q_gl : GL (Fin n) 𝒪 := w₀ * Qx₁ * Ly₁ * w₀⁻¹
  let S_gl : GL (Fin n) 𝒪 := w₀ * Qy₁ * Qz₁⁻¹ * w₀⁻¹
  have hprod_O :
      (P_gl : Matrix (Fin n) (Fin n) 𝒪) * Matrix.diagonal (fun i ↦ ϖ ^ a (Fin.rev i)) *
        (Q_gl : Matrix (Fin n) (Fin n) 𝒪) * Matrix.diagonal (fun i ↦ ϖ ^ b (Fin.rev i)) *
        (S_gl : Matrix (Fin n) (Fin n) 𝒪) =
      Matrix.diagonal (fun i ↦ ϖ ^ c (Fin.rev i)) := by
    apply Matrix.map_injective (f := algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)
    dsimp only
    have hiso :
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Lz₁⁻¹ * Lx₁) * uniformizerDiag F hϖ α *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qx₁ * Ly₁) * uniformizerDiag F hϖ β *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qy₁ * Qz₁⁻¹) =
        uniformizerDiag F hϖ γ := by
      have hiso_mid :
          (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Lz₁)⁻¹ *
            ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Lx₁ * uniformizerDiag F hϖ α *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Qx₁) *
              (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Ly₁ * uniformizerDiag F hϖ β *
                Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Qy₁)) *
            (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Qz₁)⁻¹ =
          uniformizerDiag F hϖ γ := by
        rw [hxyz]
        simp [mul_assoc]
      simpa [map_mul, map_inv, mul_assoc] using hiso_mid
    have hshift :
        permGL F Fin.revPerm *
          ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Lz₁⁻¹ * Lx₁) * uniformizerDiag F hϖ α *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qx₁ * Ly₁) * uniformizerDiag F hϖ β *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qy₁ * Qz₁⁻¹)) *
            uniformizerDiag F hϖ (fun _ ↦ (M : ℤ)) * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ =
        permGL F Fin.revPerm *
          (uniformizerDiag F hϖ γ * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ)) *
            uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ :=
      congrArg (fun g ↦
        permGL F Fin.revPerm *
          (g * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ)) * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹) hiso
    have hw_map : ∀ k : GL (Fin n) 𝒪,
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (w₀ * k * w₀⁻¹) =
        permGL F Fin.revPerm * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k *
          (permGL F Fin.revPerm)⁻¹ := by
      intro k
      apply Units.ext
      ext i j
      simp [w₀, permGL, Matrix.mul_apply]
    have hcomm1 := uniformizerDiag_const_mul_comm F hϖ (M : ℤ)
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qx₁ * Ly₁) * uniformizerDiag F hϖ β *
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qy₁ * Qz₁⁻¹))
    have hcomm2 := uniformizerDiag_const_mul_comm F hϖ (M : ℤ)
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qy₁ * Qz₁⁻¹))
    have hαM :
        permGL F Fin.revPerm *
          (uniformizerDiag F hϖ α * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ =
        uniformizerDiag F hϖ (fun i ↦ (a (Fin.rev i) : ℤ)) := by
      rw [← uniformizerDiag_add, permGL_conj_uniformizerDiag]
      congr 1
      funext i
      have hi := Int.toNat_of_nonneg (hα_nonneg (Fin.rev i))
      simpa [a] using hi.symm
    have hβM :
        permGL F Fin.revPerm *
          (uniformizerDiag F hϖ β * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ =
        uniformizerDiag F hϖ (fun i ↦ (b (Fin.rev i) : ℤ)) := by
      rw [← uniformizerDiag_add, permGL_conj_uniformizerDiag]
      congr 1
      funext i
      have hi := Int.toNat_of_nonneg (hβ_nonneg (Fin.rev i))
      simpa [b] using hi.symm
    have hγM :
        permGL F Fin.revPerm *
          (uniformizerDiag F hϖ γ * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ)) *
            uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ =
        uniformizerDiag F hϖ (fun i ↦ (c (Fin.rev i) : ℤ)) := by
      rw [mul_assoc (uniformizerDiag F hϖ γ), ← uniformizerDiag_add, ← uniformizerDiag_add,
        permGL_conj_uniformizerDiag]
      congr 1
      funext i
      have hi := Int.toNat_of_nonneg (hγ_nonneg (Fin.rev i))
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [Fin.revPerm_apply]
      have h2M : γ (Fin.rev i) + ((M : ℤ) + (M : ℤ)) = γ (Fin.rev i) + 2 * (M : ℤ) := by
        ring
      rw [h2M]
      exact hi.symm
    have hlhs_F :
        permGL F Fin.revPerm *
          ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Lz₁⁻¹ * Lx₁) * uniformizerDiag F hϖ α *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qx₁ * Ly₁) * uniformizerDiag F hϖ β *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qy₁ * Qz₁⁻¹)) *
            uniformizerDiag F hϖ (fun _ ↦ (M : ℤ)) * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) *
          (permGL F Fin.revPerm)⁻¹ =
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) P_gl *
          uniformizerDiag F hϖ (fun i ↦ (a (Fin.rev i) : ℤ)) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q_gl *
          uniformizerDiag F hϖ (fun i ↦ (b (Fin.rev i) : ℤ)) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) S_gl := by
      rw [show P_gl = w₀ * (Lz₁⁻¹ * Lx₁) * w₀⁻¹ by simp [P_gl, mul_assoc],
        show Q_gl = w₀ * (Qx₁ * Ly₁) * w₀⁻¹ by simp [Q_gl, mul_assoc],
        show S_gl = w₀ * (Qy₁ * Qz₁⁻¹) * w₀⁻¹ by simp [S_gl, mul_assoc],
        hw_map, hw_map, hw_map, ← hαM, ← hβM]
      let xA := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Lz₁⁻¹ * Lx₁)
      let xB := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qx₁ * Ly₁)
      let xC := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (Qy₁ * Qz₁⁻¹)
      let dα := uniformizerDiag F hϖ α
      let dβ := uniformizerDiag F hϖ β
      let zM : GL (Fin n) F := uniformizerDiag F hϖ (fun _ : Fin n ↦ (M : ℤ))
      have hrearr :
          (xA * dα * xB * dβ * xC) * zM * zM =
            xA * (dα * zM) * xB * (dβ * zM) * xC := by
        have hc1 : zM * (xB * dβ * xC) = (xB * dβ * xC) * zM := hcomm1
        have hc2 : zM * xC = xC * zM := hcomm2
        have step1 : (xA * dα * xB * dβ * xC) * zM = xA * dα * ((xB * dβ * xC) * zM) := by
          simp [mul_assoc]
        have step2 : xA * dα * (zM * (xB * dβ * xC)) * zM =
            xA * (dα * zM) * xB * dβ * (xC * zM) := by
          simp [mul_assoc]
        have step3 : xA * (dα * zM) * xB * dβ * (zM * xC) =
            xA * (dα * zM) * xB * (dβ * zM) * xC := by
          simp [mul_assoc]
        rw [step1, ← hc1, step2, ← hc2, step3]
      rw [hrearr]
      simp [xA, xB, xC, dα, dβ, zM, mul_assoc]
    rw [hlhs_F, hγM] at hshift
    have hval := congrArg Units.val hshift
    have hdiag_map : ∀ d : Fin n → ℕ,
        (Matrix.diagonal fun i ↦ ϖ ^ d i).map (algebraMap 𝒪 F) =
          (uniformizerDiag F hϖ (fun i ↦ (d i : ℤ)) : Matrix (Fin n) (Fin n) F) := by
      intro d
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [uniformizerDiag_def, val_uniformizerUnit]
      · simp [uniformizerDiag_def, hij]
    rw [matrix_map_mul, matrix_map_mul, matrix_map_mul, matrix_map_mul,
      hdiag_map, hdiag_map, hdiag_map]
    exact hval
  have hc_i : ∀ i : Fin n, (c i : ℤ) = γ i + 2 * (M : ℤ) :=
    fun i ↦ Int.toNat_of_nonneg (hγ_nonneg i)
  have ha_i : ∀ i : Fin n, (a i : ℤ) = α i + M :=
    fun i ↦ Int.toNat_of_nonneg (hα_nonneg i)
  have hb_i : ∀ i : Fin n, (b i : ℤ) = β i + M :=
    fun i ↦ Int.toNat_of_nonneg (hβ_nonneg i)
  have hab_i : ∀ i : Fin n, ((a + b) i : ℤ) = (α + β) i + 2 * (M : ℤ) := by
    intro i
    change ((a i + b i : ℕ) : ℤ) = α i + β i + 2 * (M : ℤ)
    rw [Nat.cast_add, ha_i i, hb_i i]
    ring
  have hdom_rev : TauCeti.Dominates ((a + b) ∘ Fin.rev) (c ∘ Fin.rev) := by
    rw [TauCeti.dominates_def]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · have hdet_x : dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det
          (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Lx₁ * uniformizerDiag F hϖ α *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Qx₁)) = ∑ i, α i := by
        rw [map_mul, map_mul, dvrValuation_mul, dvrValuation_mul,
          dvrValuation_det_eq_zero_of_mem_integralGL ⟨Lx₁, rfl⟩,
          dvrValuation_det_eq_zero_of_mem_integralGL ⟨Qx₁, rfl⟩,
          dvrValuation_det_uniformizerDiag, zero_add, add_zero]
      have hdet_y : dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det
          (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Ly₁ * uniformizerDiag F hϖ β *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Qy₁)) = ∑ i, β i := by
        rw [map_mul, map_mul, dvrValuation_mul, dvrValuation_mul,
          dvrValuation_det_eq_zero_of_mem_integralGL ⟨Ly₁, rfl⟩,
          dvrValuation_det_eq_zero_of_mem_integralGL ⟨Qy₁, rfl⟩,
          dvrValuation_det_uniformizerDiag, zero_add, add_zero]
      have hdet_z : dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det
          (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Lz₁ * uniformizerDiag F hϖ γ *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Qz₁)) = ∑ i, γ i := by
        rw [map_mul, map_mul, dvrValuation_mul, dvrValuation_mul,
          dvrValuation_det_eq_zero_of_mem_integralGL ⟨Lz₁, rfl⟩,
          dvrValuation_det_eq_zero_of_mem_integralGL ⟨Qz₁, rfl⟩,
          dvrValuation_det_uniformizerDiag, zero_add, add_zero]
      have hsum_z : ∑ i, γ i = ∑ i, α i + ∑ i, β i := by
        rw [← hdet_z, ← hxyz, map_mul, dvrValuation_mul, hdet_x, hdet_y]
      have hsum_rev_c := Equiv.sum_comp Fin.revPerm c
      have hsum_rev_ab := Equiv.sum_comp Fin.revPerm (a + b)
      have hc_sum : ((∑ i : Fin n, c i : ℕ) : ℤ) = ((∑ i : Fin n, (a + b) i : ℕ) : ℤ) := by
        have hlhs_sum : ((∑ i : Fin n, c i : ℕ) : ℤ) = ∑ i : Fin n, (γ i + 2 * (M : ℤ)) := by
          push_cast
          exact Finset.sum_congr rfl fun i _ ↦ hc_i i
        have hrhs_sum : ((∑ i : Fin n, (a + b) i : ℕ) : ℤ) =
            ∑ i : Fin n, ((α + β) i + 2 * (M : ℤ)) := by
          push_cast
          exact Finset.sum_congr rfl fun i _ ↦ hab_i i
        rw [hlhs_sum, hrhs_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_z]
        simp [Pi.add_apply, Finset.sum_add_distrib]
      have hnat_eq : ∑ i : Fin n, c i = ∑ i : Fin n, (a + b) i :=
        Nat.cast_inj.mp hc_sum
      exact hsum_rev_c.trans (hnat_eq.trans hsum_rev_ab.symm)
    · have hdvd_a : ∀ ⦃i j : Fin n⦄, i ≤ j → (ϖ ^ a (Fin.rev i) : 𝒪) ∣ ϖ ^ a (Fin.rev j) :=
        fun _ _ hij ↦ pow_dvd_pow ϖ (ha_mono hij)
      have hdvd_b : ∀ ⦃i j : Fin n⦄, i ≤ j → (ϖ ^ b (Fin.rev i) : 𝒪) ∣ ϖ ^ b (Fin.rev j) :=
        fun _ _ hij ↦ pow_dvd_pow ϖ (hb_mono hij)
      have hdvd_prod :=
        Matrix.prod_castLE_mul_prod_castLE_dvd_of_mul_diagonal_mul_diagonal_mul_eq
          hdvd_a hdvd_b
          (P_gl : Matrix (Fin n) (Fin n) 𝒪)
          (Q_gl : Matrix (Fin n) (Fin n) 𝒪)
          (S_gl : Matrix (Fin n) (Fin n) 𝒪)
          hprod_O hk
      have hv_le := (IsDiscreteValuationRing.addVal_le_iff_dvd).mpr hdvd_prod
      have hv_prod : ∀ d : Fin n → ℕ,
          IsDiscreteValuationRing.addVal 𝒪 (∏ j : Fin k, ϖ ^ d (Fin.rev (Fin.castLE hk j))) =
            ((∑ j : Fin k, d (Fin.rev (Fin.castLE hk j)) : ℕ) : ℕ∞) := by
        intro d
        have hmap : ∀ s : Finset (Fin k),
            IsDiscreteValuationRing.addVal 𝒪
              (∏ j ∈ s, ϖ ^ d (Fin.rev (Fin.castLE hk j))) =
            ∑ j ∈ s, ((d (Fin.rev (Fin.castLE hk j)) : ℕ) : ℕ∞) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ihs =>
            rw [Finset.prod_insert hx, Finset.sum_insert hx,
              (IsDiscreteValuationRing.addVal 𝒪).map_mul, ihs,
              (IsDiscreteValuationRing.addVal 𝒪).map_pow,
              IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
        simpa using hmap Finset.univ
      rw [(IsDiscreteValuationRing.addVal 𝒪).map_mul, hv_prod a, hv_prod b, hv_prod c,
        ← Nat.cast_add] at hv_le
      simpa [Function.comp_apply, Finset.sum_add_distrib] using Nat.cast_le.mp hv_le
  have hdom_z :
      CoweightDominates (fun i ↦ (c i : ℤ)) (fun i ↦ ((a + b) i : ℤ)) :=
    coweightDominates_iff_dominates_rev.mpr hdom_rev
  refine ⟨?_, fun r hr ↦ ?_⟩
  · have h1 := hdom_z.1
    simp only [hc_i, hab_i, Finset.sum_add_distrib] at h1
    linarith
  · have h2 := hdom_z.2 r hr
    simp only [hc_i, hab_i, Finset.sum_add_distrib] at h2
    linarith

/-- If `x ∈ K_n ϖ^α K_n`, `y ∈ K_n ϖ^β K_n`, and `x * y ∈ K_n ϖ^γ K_n` with `0 ≤ α` and `0 ≤ β`,
then `0 ≤ γ`. -/
theorem nonneg_of_mem_mul_doubleCoset {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} {α β γ : Fin n → ℤ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    {x y : GL (Fin n) F}
    (hx : x ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ α))
    (hy : y ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ β))
    (hxy : x * y ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ γ)) :
    ∀ i : Fin n, 0 ≤ γ i := by
  have hint_diag : ∀ δ : Fin n → ℤ, (∀ i, 0 ≤ δ i) →
      ∃ D : Matrix (Fin n) (Fin n) 𝒪,
        D.map (algebraMap 𝒪 F) = (uniformizerDiag F hϖ δ : Matrix (Fin n) (Fin n) F) := by
    intro δ hδ
    refine ⟨Matrix.diagonal (fun i ↦ ϖ ^ (δ i).toNat), ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      have hi := Int.toNat_of_nonneg (hδ i)
      simp [uniformizerDiag_def, val_uniformizerUnit, ← zpow_natCast, hi]
    · simp [uniformizerDiag_def, hij]
  obtain ⟨Dα, hDα⟩ := hint_diag α hα
  obtain ⟨Dβ, hDβ⟩ := hint_diag β hβ
  obtain ⟨kx₁, ⟨Lx₁, rfl⟩, kx₂, ⟨Qx₁, rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  obtain ⟨ky₁, ⟨Ly₁, rfl⟩, ky₂, ⟨Qy₁, rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  obtain ⟨kz₁, ⟨Lz₁, rfl⟩, kz₂, ⟨Qz₁, rfl⟩, hxyz⟩ := DoubleCoset.mem_doubleCoset.mp hxy
  let M_int : Matrix (Fin n) (Fin n) 𝒪 :=
    ((Lz₁⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) *
      (Lx₁ : Matrix (Fin n) (Fin n) 𝒪) * Dα *
      (Qx₁ : Matrix (Fin n) (Fin n) 𝒪) * (Ly₁ : Matrix (Fin n) (Fin n) 𝒪) * Dβ *
      (Qy₁ : Matrix (Fin n) (Fin n) 𝒪) *
      ((Qz₁⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪)
  have hM_map : M_int.map (algebraMap 𝒪 F) =
      (uniformizerDiag F hϖ γ : Matrix (Fin n) (Fin n) F) := by
    have hiso :
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Lz₁⁻¹ *
          (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Lx₁ * uniformizerDiag F hϖ α *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Qx₁ *
            (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Ly₁ * uniformizerDiag F hϖ β *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Qy₁)) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Qz₁⁻¹ =
        uniformizerDiag F hϖ γ := by
      rw [hxyz, map_inv, map_inv]
      simp [mul_assoc]
    have hval := congrArg Units.val hiso.symm
    rw [hval]
    simp only [M_int, matrix_map_mul, hDα, hDβ, Units.val_mul, Matrix.mul_assoc]
    rfl
  intro i
  have hii := congrFun (congrFun hM_map i) i
  have hmem : ((uniformizerUnit F hϖ ^ γ i : Fˣ) : F) ∈ Set.range (algebraMap 𝒪 F) := by
    refine ⟨M_int i i, ?_⟩
    simpa [uniformizerDiag_def] using hii
  have hval := (nonneg_dvrValuation_iff_mem_range (uniformizerUnit F hϖ ^ γ i)).mpr hmem
  rwa [dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one] at hval

/-- General `p`-adic rank-`2` Cartan and dominance ground check: for any prime `p`,
`CoweightDominates (fun _ : Fin 2 ↦ 1) (fun i : Fin 2 ↦ if i.val = 0 then 2 else 0)` holds and
`GL_2(ℤ_[p])` is disjoint from the `p`-adic miniscule double coset in `GL_2(ℚ_[p])`. -/
theorem padicPrime_cartan_doubleCoset_ne (p : ℕ) [Fact p.Prime] :
    CoweightDominates (fun _ : Fin 2 ↦ (1 : ℤ))
      (fun i : Fin 2 ↦ if i.val = 0 then 2 else 0) ∧
      glDoubleCoset ℤ_[p] ℚ_[p] (1 : GL (Fin 2) ℚ_[p]) ≠
      glDoubleCoset ℤ_[p] ℚ_[p]
        (uniformizerDiag ℚ_[p] (PadicInt.irreducible_p (p := p))
          (fun i : Fin 2 ↦ if i.val = 0 then 1 else 0)) := by
  refine ⟨⟨by decide, fun r hr ↦ ?_⟩, ?_⟩
  · interval_cases r
    · simp
    · simp
    · simp
  · intro heq
    let hϖ := PadicInt.irreducible_p (p := p)
    let ω₁ : Fin 2 → ℤ := fun i ↦ if i.val = 0 then 1 else 0
    have hanti₁ : Antitone ω₁ := by
      intro i j hij
      have hv : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hij
      dsimp only [ω₁]
      by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · simp [hi, hj]
        · simp [hi, hj]
      · have hj : ¬ j.val = 0 := by omega
        simp [hi, hj]
    have hanti₀ : Antitone (0 : Fin 2 → ℤ) := fun _ _ _ ↦ le_rfl
    have hmem : uniformizerDiag ℚ_[p] hϖ 0 ∈
        glDoubleCoset ℤ_[p] ℚ_[p] (uniformizerDiag ℚ_[p] hϖ ω₁) := by
      rw [uniformizerDiag_zero, ← heq]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    have h01 := eq_of_antitone_doubleCoset_eq hϖ hanti₀ hanti₁ hmem
    have h0 := congrFun h01 0
    simp [ω₁] at h0

/-- Concrete `2`-adic rank-`2` Cartan and dominance ground check (`q = 2`, `(1, 1) ⊴ (2, 0)`). -/
theorem padicTwo_cartan_doubleCoset_ne :
    CoweightDominates (fun _ : Fin 2 ↦ (1 : ℤ))
      (fun i : Fin 2 ↦ if i.val = 0 then 2 else 0) ∧
      glDoubleCoset ℤ_[2] ℚ_[2] (1 : GL (Fin 2) ℚ_[2]) ≠
      glDoubleCoset ℤ_[2] ℚ_[2]
        (uniformizerDiag ℚ_[2] (@PadicInt.irreducible_p 2 ⟨Nat.prime_two⟩)
          (fun i : Fin 2 ↦ if i.val = 0 then 1 else 0)) :=
  @padicPrime_cartan_doubleCoset_ne 2 ⟨Nat.prime_two⟩

/-- Concrete `3`-adic rank-`2` Cartan and dominance ground check (`q = 3`, `(2, 1) ⊴ (3, 0)`). -/
theorem padicThree_cartan_doubleCoset_ne :
    CoweightDominates (fun i : Fin 2 ↦ if i.val = 0 then (2 : ℤ) else 1)
      (fun i : Fin 2 ↦ if i.val = 0 then 3 else 0) ∧
      glDoubleCoset ℤ_[3] ℚ_[3] (1 : GL (Fin 2) ℚ_[3]) ≠
      glDoubleCoset ℤ_[3] ℚ_[3]
        (uniformizerDiag ℚ_[3] (@PadicInt.irreducible_p 3 ⟨Nat.prime_three⟩)
          (fun i : Fin 2 ↦ if i.val = 0 then 1 else 0)) := by
  refine ⟨⟨by decide, fun r hr ↦ ?_⟩, (@padicPrime_cartan_doubleCoset_ne 3 ⟨Nat.prime_three⟩).2⟩
  interval_cases r
  · simp
  · simp
  · simp

end SphericalHecke
