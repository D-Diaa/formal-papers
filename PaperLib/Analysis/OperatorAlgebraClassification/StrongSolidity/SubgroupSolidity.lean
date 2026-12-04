module

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.CentralState

/-!
# Subgroup Inheritance of Strong Solidity

If $\iota : H \hookrightarrow G$ is an injective group homomorphism and the group von Neumann
algebra $L(G)$ is strongly solid, then $L(H)$ is strongly solid
(`VonNeumannAlgebra.isStronglySolid_of_injective_hom`).

Proof via right-coset amplification: choosing coset representatives gives an equivalence
$C \times H \simeq G$ inducing a unitary $U : \ell^2(C, \ell^2(H)) \simeq \ell^2(G)$ under which
$\lambda_H(h) \otimes 1$ conjugates to $\lambda_G(\iota(h))$. Working over an abstract Hilbert
space amplification $U : \ell^2(C, E) \simeq K$, the amplified von Neumann algebra
$\{U(T \otimes 1)U^* : T \in A\}''$ equals $\{U(T \otimes 1)U^* : T \in A\}$, preserves diffuseness
and injectivity in both directions, and maps $\mathcal{N}_{L(H)}(Q)$ into
$\mathcal{N}_{L(G)}(Q \otimes 1)$.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal BigOperators
open TauCeti

namespace VonNeumannAlgebra

section AbstractAmplification

variable {C E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private lemma memℓp_single [DecidableEq C] (c : C) (x : E) :
    Memℓp (Pi.single c x : C → E) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  refine summable_of_ne_finset_zero (s := {c}) fun c' hc' ↦ ?_
  have hne : c' ≠ c := by simpa using hc'
  simp [Pi.single_eq_of_ne hne]

private noncomputable def coordIncl [DecidableEq C] (c : C) :
    E →L[ℂ] lp (fun _ : C ↦ E) 2 :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun x ↦ ⟨Pi.single c x, memℓp_single c x⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun c' ↦ by
        change (Pi.single c (x + y) : C → E) c' =
          (Pi.single c x : C → E) c' + (Pi.single c y : C → E) c'
        rw [Pi.single_add]; rfl)
      map_smul' := fun r x ↦ Subtype.ext (funext fun c' ↦ by
        change (Pi.single c (r • x) : C → E) c' = r • (Pi.single c x : C → E) c'
        rw [Pi.single_smul]; rfl)
      norm_map' := fun x ↦ by
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        let g : lp (fun _ : C ↦ E) 2 := ⟨Pi.single c x, memℓp_single c x⟩
        change ‖g‖ = ‖x‖
        have hg := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
        rw [h2] at hg
        have htsum : ∑' c' : C, ‖g c'‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
          rw [tsum_eq_single c]
          · change ‖(Pi.single c x : C → E) c‖ ^ (2 : ℝ) = _; simp
          · intro c' hne; change ‖(Pi.single c x : C → E) c'‖ ^ (2 : ℝ) = 0
            simp [Pi.single_eq_of_ne hne]
        have hsq : ‖g‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) := by
          rw [← Real.rpow_two, hg, htsum, Real.rpow_two]
        exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg x)).mp hsq }

omit [CompleteSpace E] in
private lemma coordIncl_apply [DecidableEq C] (c : C) (x : E) (c' : C) :
    coordIncl c x c' = (Pi.single c x : C → E) c' := rfl

private noncomputable def coordProj [DecidableEq C] (c : C) :
    lp (fun _ : C ↦ E) 2 →L[ℂ] E :=
  (coordIncl c).adjoint

private lemma coordProj_apply [DecidableEq C] (c : C) (f : lp (fun _ : C ↦ E) 2) :
    coordProj c f = f c := by
  apply ext_inner_left ℂ; intro x
  rw [coordProj, ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum]
  rw [tsum_eq_single c]
  · rw [coordIncl_apply]; simp
  · intro c' hne; rw [coordIncl_apply]; simp [Pi.single_eq_of_ne hne]

private lemma coordProj_comp_coordIncl [DecidableEq C] (c₁ c₂ : C) (x : E) :
    coordProj c₁ (coordIncl c₂ x) = if c₁ = c₂ then x else 0 := by
  rw [coordProj_apply, coordIncl_apply]
  by_cases h : c₁ = c₂
  · subst h; simp
  · simp [h]

private lemma coordProj_diagLpOp [DecidableEq C] (c : C) (T : E →L[ℂ] E)
    (f : lp (fun _ : C ↦ E) 2) :
    coordProj c (diagLpOp (ι := C) T f) = T (coordProj c f) := by
  rw [coordProj_apply, coordProj_apply, diagLpOp_apply]

omit [CompleteSpace E] in
private lemma diagLpOp_coordIncl [DecidableEq C] (c : C) (T : E →L[ℂ] E) (x : E) :
    diagLpOp (ι := C) T (coordIncl c x) = coordIncl c (T x) := by
  refine Subtype.ext (funext fun c' ↦ ?_)
  rw [diagLpOp_apply, coordIncl_apply, coordIncl_apply]
  by_cases h : c' = c
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private noncomputable def ampOp (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (T : E →L[ℂ] E) :
    K →L[ℂ] K :=
  (U.toLinearIsometry.toContinuousLinearMap.comp (diagLpOp (ι := C) T)).comp
    U.symm.toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace E] [CompleteSpace K] in
private lemma ampOp_apply (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (T : E →L[ℂ] E) (ξ : K) :
    ampOp U T ξ = U (diagLpOp (ι := C) T (U.symm ξ)) := rfl

private noncomputable def matEntry [DecidableEq C] (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K)
    (S : K →L[ℂ] K) (c₁ c₂ : C) : E →L[ℂ] E :=
  ((coordProj c₁).comp (U.symm.toLinearIsometry.toContinuousLinearMap.comp S)).comp
    (U.toLinearIsometry.toContinuousLinearMap.comp (coordIncl c₂))

omit [CompleteSpace K] in
private lemma matEntry_apply [DecidableEq C] (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K)
    (S : K →L[ℂ] K) (c₁ c₂ : C) (x : E) :
    matEntry U S c₁ c₂ x = coordProj c₁ (U.symm (S (U (coordIncl c₂ x)))) := rfl

private noncomputable def elemMat [DecidableEq C] (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K)
    (c₁ c₂ : C) (B : E →L[ℂ] E) : K →L[ℂ] K :=
  (U.toLinearIsometry.toContinuousLinearMap.comp ((coordIncl c₁).comp B)).comp
    ((coordProj c₂).comp U.symm.toLinearIsometry.toContinuousLinearMap)

omit [CompleteSpace K] in
private lemma elemMat_apply [DecidableEq C] (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K)
    (c₁ c₂ : C) (B : E →L[ℂ] E) (ξ : K) :
    elemMat U c₁ c₂ B ξ = U (coordIncl c₁ (B (coordProj c₂ (U.symm ξ)))) := rfl

omit [CompleteSpace E] [CompleteSpace K] in
private lemma ampOp_mul (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (T₁ T₂ : E →L[ℂ] E) :
    ampOp U (T₁ * T₂) = ampOp U T₁ * ampOp U T₂ := by
  ext1 ξ
  rw [mul_apply_eq_comp, ampOp_apply, ampOp_apply, ampOp_apply, U.symm_apply_apply, diagLpOp_mul]
  rfl

omit [CompleteSpace E] [CompleteSpace K] in
private lemma ampOp_one (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) :
    ampOp U (1 : E →L[ℂ] E) = 1 := by
  ext1 ξ
  rw [ampOp_apply, one_apply_eq_self, diagLpOp_one, one_apply_eq_self, U.apply_symm_apply]

omit [CompleteSpace E] [CompleteSpace K] in
private lemma ampOp_add (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (T₁ T₂ : E →L[ℂ] E) :
    ampOp U (T₁ + T₂) = ampOp U T₁ + ampOp U T₂ := by
  ext1 ξ
  rw [add_apply, ampOp_apply, ampOp_apply, ampOp_apply, diagLpOp_add, add_apply, map_add]

omit [CompleteSpace E] [CompleteSpace K] in
private lemma ampOp_smul (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (r : ℂ) (T : E →L[ℂ] E) :
    ampOp U (r • T) = r • ampOp U T := by
  ext1 ξ
  rw [smul_apply, ampOp_apply, ampOp_apply, diagLpOp_smul, smul_apply, map_smul]

omit [CompleteSpace E] [CompleteSpace K] in
private lemma ampOp_zero (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) :
    ampOp U (0 : E →L[ℂ] E) = 0 := by
  have h := ampOp_smul U 0 (0 : E →L[ℂ] E)
  simpa using h

private lemma ampOp_star (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (T : E →L[ℂ] E) :
    ampOp U (star T) = star (ampOp U T) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint (ampOp U T), ContinuousLinearMap.adjoint_inner_right,
    ampOp_apply, ampOp_apply, ← U.symm.inner_map_map η, ← U.symm.inner_map_map _ ξ,
    U.symm_apply_apply, U.symm_apply_apply,
    ← diagLpOp_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace K] in
private lemma ampOp_injective [Nonempty C]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) : Function.Injective (ampOp U) := by
  let _ : DecidableEq C := Classical.decEq C
  obtain ⟨c₀⟩ := ‹Nonempty C›
  intro T₁ T₂ h
  ext1 x
  have h1 := DFunLike.congr_fun h (U (coordIncl c₀ x))
  have h2 := congrArg (fun z ↦ coordProj c₀ (U.symm z)) h1
  simp only [ampOp_apply, U.symm_apply_apply, diagLpOp_coordIncl,
    coordProj_comp_coordIncl, ↓reduceIte] at h2
  exact h2

omit [CompleteSpace K] in
private lemma ampOp_nonneg_iff [Nonempty C]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (T : E →L[ℂ] E) :
    0 ≤ ampOp U T ↔ 0 ≤ T := by
  let _ : DecidableEq C := Classical.decEq C
  constructor
  · intro hT
    obtain ⟨c₀⟩ := ‹Nonempty C›
    have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · have hsym := hp.isSymmetric (U (coordIncl c₀ x)) (U (coordIncl c₀ y))
      change ⟪ampOp U T (U (coordIncl c₀ x)), U (coordIncl c₀ y)⟫_ℂ =
        ⟪U (coordIncl c₀ x), ampOp U T (U (coordIncl c₀ y))⟫_ℂ at hsym
      simp only [ampOp_apply, U.symm_apply_apply, U.inner_map_map, diagLpOp_coordIncl] at hsym
      rw [← ContinuousLinearMap.adjoint_inner_right, ← coordProj,
        coordProj_comp_coordIncl, ← ContinuousLinearMap.adjoint_inner_left, ← coordProj,
        coordProj_comp_coordIncl] at hsym
      change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
      simpa only [↓reduceIte] using hsym
    · have hnn := hp.inner_nonneg_left (U (coordIncl c₀ x))
      change 0 ≤ ⟪ampOp U T (U (coordIncl c₀ x)), U (coordIncl c₀ x)⟫_ℂ at hnn
      simp only [ampOp_apply, U.symm_apply_apply, U.inner_map_map, diagLpOp_coordIncl] at hnn
      rw [← ContinuousLinearMap.adjoint_inner_right, ← coordProj,
        coordProj_comp_coordIncl] at hnn
      change 0 ≤ ⟪T x, x⟫_ℂ
      simpa only [↓reduceIte] using hnn
  · intro hT
    have hD := diagLpOp_nonneg (ι := C) hT
    have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hD
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪ampOp U T x, y⟫_ℂ = ⟪x, ampOp U T y⟫_ℂ
      rw [ampOp_apply, ampOp_apply, ← U.symm.inner_map_map _ y, ← U.symm.inner_map_map x,
        U.symm_apply_apply, U.symm_apply_apply]
      exact hp.isSymmetric _ _
    · change 0 ≤ ⟪ampOp U T x, x⟫_ℂ
      rw [ampOp_apply, ← U.symm.inner_map_map _ x, U.symm_apply_apply]
      exact hp.inner_nonneg_left _

omit [CompleteSpace K] in
private lemma inner_coord_eq [DecidableEq C] (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K)
    (c : C) (x : E) (z : K) :
    ⟪x, U.symm z c⟫_ℂ = ⟪U (coordIncl c x), z⟫_ℂ := by
  rw [← coordProj_apply c (U.symm z), coordProj, ContinuousLinearMap.adjoint_inner_right,
    ← U.inner_map_map, U.apply_symm_apply]

private lemma commute_ampOp_iff [DecidableEq C] (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K)
    (S : K →L[ℂ] K) (T : E →L[ℂ] E) :
    S * ampOp U T = ampOp U T * S ↔
      ∀ c₁ c₂ : C, matEntry U S c₁ c₂ * T = T * matEntry U S c₁ c₂ := by
  constructor
  · intro hcomm c₁ c₂; ext1 x
    have h1 := DFunLike.congr_fun hcomm (U (coordIncl c₂ x))
    simp only [mul_apply_eq_comp, ampOp_apply, U.symm_apply_apply, diagLpOp_coordIncl] at h1
    have h2 := congrArg (fun z ↦ coordProj c₁ (U.symm z)) h1
    rw [U.symm_apply_apply, coordProj_diagLpOp] at h2
    exact h2
  · intro hmat; ext1 ξ
    apply U.symm.injective
    refine Subtype.ext (funext fun c₁ ↦ ?_)
    apply ext_inner_left ℂ; intro x
    rw [inner_coord_eq U, inner_coord_eq U, mul_apply_eq_comp, mul_apply_eq_comp]
    have hlhs : ⟪U (coordIncl c₁ x), S (ampOp U T ξ)⟫_ℂ =
        ⟪S.adjoint (U (coordIncl c₁ x)), ampOp U T ξ⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left S (ampOp U T ξ) _).symm
    have hrhs : ⟪U (coordIncl c₁ x), ampOp U T (S ξ)⟫_ℂ =
        ⟪S.adjoint (U (coordIncl c₁ (star T x))), ξ⟫_ℂ := by
      calc ⟪U (coordIncl c₁ x), ampOp U T (S ξ)⟫_ℂ
          = ⟪(ampOp U T).adjoint (U (coordIncl c₁ x)), S ξ⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left (ampOp U T) (S ξ) _).symm
        _ = ⟪ampOp U (star T) (U (coordIncl c₁ x)), S ξ⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, ← ampOp_star]
        _ = ⟪U (coordIncl c₁ (star T x)), S ξ⟫_ℂ := by
              rw [ampOp_apply, U.symm_apply_apply, diagLpOp_coordIncl]
        _ = ⟪S.adjoint (U (coordIncl c₁ (star T x))), ξ⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left S ξ _).symm
    have hvec : (ampOp U T).adjoint (S.adjoint (U (coordIncl c₁ x))) =
        S.adjoint (U (coordIncl c₁ (star T x))) := by
      apply U.symm.injective
      refine Subtype.ext (funext fun c₂ ↦ ?_)
      apply ext_inner_left ℂ; intro y
      rw [inner_coord_eq U, inner_coord_eq U]
      calc ⟪U (coordIncl c₂ y), (ampOp U T).adjoint (S.adjoint (U (coordIncl c₁ x)))⟫_ℂ
          = ⟪ampOp U T (U (coordIncl c₂ y)), S.adjoint (U (coordIncl c₁ x))⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_right (ampOp U T) _ _
        _ = ⟪S (ampOp U T (U (coordIncl c₂ y))), U (coordIncl c₁ x)⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_right S _ _
        _ = ⟪matEntry U S c₁ c₂ (T y), x⟫_ℂ := by
              rw [ampOp_apply, U.symm_apply_apply, diagLpOp_coordIncl, ← U.symm.inner_map_map,
                U.symm_apply_apply, ← ContinuousLinearMap.adjoint_inner_left, ← coordProj]
              rfl
        _ = ⟪T (matEntry U S c₁ c₂ y), x⟫_ℂ := by
              have hc := DFunLike.congr_fun (hmat c₁ c₂) y
              simp only [mul_apply_eq_comp] at hc; rw [hc]
        _ = ⟪matEntry U S c₁ c₂ y, star T x⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪S (U (coordIncl c₂ y)), U (coordIncl c₁ (star T x))⟫_ℂ := by
              rw [matEntry_apply, coordProj, ContinuousLinearMap.adjoint_inner_left,
                ← U.inner_map_map, U.apply_symm_apply]
        _ = ⟪U (coordIncl c₂ y), S.adjoint (U (coordIncl c₁ (star T x)))⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right S _ _).symm
    rw [hlhs, hrhs, ← hvec, ContinuousLinearMap.adjoint_inner_left (ampOp U T)]

private lemma ampOp_mem_bicommutant_iff [Nonempty C]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (A : VonNeumannAlgebra E) (X : K →L[ℂ] K) :
    X ∈ adjoin (ampOp U '' (A : Set _)) ↔ ∃ T ∈ A, X = ampOp U T := by
  let _ : DecidableEq C := Classical.decEq C
  constructor
  · intro hX
    have helem_comm : ∀ (c₁ c₂ : C) (B : E →L[ℂ] E),
        B ∈ A.commutant → elemMat U c₁ c₂ B ∈ (adjoin (ampOp U '' (A : Set _))).commutant := by
      intro c₁ c₂ B hB
      have hcomm_one : ∀ T ∈ A, elemMat U c₁ c₂ B * ampOp U T = ampOp U T * elemMat U c₁ c₂ B := by
        intro T hT
        rw [commute_ampOp_iff]
        intro d₁ d₂
        have hmat_elem : matEntry U (elemMat U c₁ c₂ B) d₁ d₂ =
            if d₁ = c₁ ∧ d₂ = c₂ then B else 0 := by
          ext1 x
          rw [matEntry_apply, elemMat_apply, U.symm_apply_apply, U.symm_apply_apply,
            coordProj_comp_coordIncl, coordProj_comp_coordIncl]
          by_cases h1 : d₁ = c₁ <;> by_cases h2 : c₂ = d₂ <;> simp [h1, h2, eq_comm]
        rw [hmat_elem]
        split_ifs
        · exact (mem_commutant_iff.mp hB T hT).symm
        · simp
      rw [← SetLike.mem_coe, coe_commutant_adjoin, Set.mem_centralizer_iff]
      rintro x (⟨T, hT, rfl⟩ | hst)
      · exact (hcomm_one T hT).symm
      · obtain ⟨T, hT, hTeq⟩ := hst
        have hx : x = ampOp U (star T) := by
          rw [← star_star x, ← hTeq, ← ampOp_star]
        rw [hx]
        exact (hcomm_one (star T) (star_mem hT)).symm
    have hX_comm_elem : ∀ (c₁ c₂ : C) (B : E →L[ℂ] E),
        B ∈ A.commutant → X * elemMat U c₁ c₂ B = elemMat U c₁ c₂ B * X := fun c₁ c₂ B hB ↦
      mem_commutant_iff.mp (helem_comm c₁ c₂ B hB) X hX
    have hmat_X : ∀ c₁ c₂ d₁ d₂ : C, ∀ B ∈ A.commutant,
        matEntry U X d₁ c₁ * B * (if c₂ = d₂ then 1 else 0) =
          (if d₁ = c₁ then 1 else 0) * B * matEntry U X c₂ d₂ := by
      intro c₁ c₂ d₁ d₂ B hB
      ext1 x
      have h1 := DFunLike.congr_fun (hX_comm_elem c₁ c₂ B hB) (U (coordIncl d₂ x))
      have h2 := congrArg (fun z ↦ coordProj d₁ (U.symm z)) h1
      simp only [mul_apply_eq_comp, elemMat_apply, U.symm_apply_apply,
        coordProj_comp_coordIncl] at h2
      by_cases hcd : c₂ = d₂ <;> by_cases hdc : d₁ = c₁ <;>
        simp only [hcd, hdc, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul,
          mul_apply_eq_comp, matEntry_apply, map_zero, zero_apply] at h2 ⊢ <;>
        exact h2
    obtain ⟨c₀⟩ := ‹Nonempty C›
    let T := matEntry U X c₀ c₀
    have hT_A : T ∈ A := by
      rw [← commutant_commutant A, mem_commutant_iff]
      intro B hB
      have h := hmat_X c₀ c₀ c₀ c₀ B hB
      simp only [↓reduceIte, mul_one, one_mul] at h
      exact h.symm
    have hX_off : ∀ d₁ d₂ : C, d₁ ≠ d₂ → matEntry U X d₁ d₂ = 0 := fun d₁ d₂ hne ↦ by
      have h := hmat_X d₂ d₂ d₁ d₂ 1 (one_mem A.commutant)
      simp only [↓reduceIte, hne, mul_one, zero_mul] at h
      exact h
    have hX_diag : ∀ d : C, matEntry U X d d = T := fun d ↦ by
      have h := hmat_X d c₀ d c₀ 1 (one_mem A.commutant)
      simp only [↓reduceIte, mul_one, one_mul] at h
      exact h
    refine ⟨T, hT_A, ?_⟩
    ext1 ξ
    apply U.symm.injective
    refine Subtype.ext (funext fun d₁ ↦ ?_)
    apply ext_inner_left ℂ; intro x
    rw [inner_coord_eq U, inner_coord_eq U]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left]
    suffices hvec : X.adjoint (U (coordIncl d₁ x)) = (ampOp U T).adjoint (U (coordIncl d₁ x)) by
      rw [hvec]
    apply U.symm.injective
    refine Subtype.ext (funext fun d₂ ↦ ?_)
    apply ext_inner_left ℂ; intro y
    rw [inner_coord_eq U, inner_coord_eq U,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ampOp_apply, U.symm_apply_apply, diagLpOp_coordIncl,
      ← U.symm.inner_map_map (X _), U.symm_apply_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ← coordProj,
      U.inner_map_map, ← ContinuousLinearMap.adjoint_inner_left, ← coordProj,
      coordProj_comp_coordIncl]
    change ⟪matEntry U X d₁ d₂ y, x⟫_ℂ = _
    by_cases h12 : d₁ = d₂
    · subst h12; simp [hX_diag]
    · simp [h12, hX_off d₁ d₂ h12]
  · rintro ⟨T, hT, rfl⟩
    exact subset_adjoin _ ⟨T, hT, rfl⟩

private lemma ampVN_le_of_subset (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K)
    (S : Set (E →L[ℂ] E)) (M : VonNeumannAlgebra K) (hSM : ∀ T ∈ S, ampOp U T ∈ M) :
    adjoin (ampOp U '' (adjoin S : Set _)) ≤ M := by
  let _ : DecidableEq C := Classical.decEq C
  rw [adjoin_le_iff]
  rintro _ ⟨T, hT, rfl⟩
  change ampOp U T ∈ M
  rw [← commutant_commutant M, mem_commutant_iff]
  intro R hR
  rw [commute_ampOp_iff]
  intro c₁ c₂
  have hmat_comm : matEntry U R c₁ c₂ ∈ (adjoin S).commutant := by
    rw [← SetLike.mem_coe, coe_commutant_adjoin, Set.mem_centralizer_iff]
    rintro s (hs | hs)
    · exact ((commute_ampOp_iff U R s).mp
        (mem_commutant_iff.mp hR (ampOp U s) (hSM s hs)).symm c₁ c₂).symm
    · have hst : ampOp U s ∈ M := by
        rw [← star_star s, ampOp_star]
        exact star_mem (hSM (star s) hs)
      exact ((commute_ampOp_iff U R s).mp
        (mem_commutant_iff.mp hR (ampOp U s) hst).symm c₁ c₂).symm
  exact (mem_commutant_iff.mp hmat_comm T hT).symm

private lemma ampOp_isDiffuse [Nonempty C]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) {Q : VonNeumannAlgebra E}
    (hQdiff : StarProjection.IsDiffuse Q) :
    StarProjection.IsDiffuse (adjoin (ampOp U '' (Q : Set _))) := by
  have hinj := ampOp_injective U
  let QG := adjoin (ampOp U '' (Q : Set _))
  intro pG hpG
  obtain ⟨p, hpQ, hp_eq⟩ := (ampOp_mem_bicommutant_iff U Q pG.1).mp pG.2
  apply hQdiff ⟨p, hpQ⟩
  refine ⟨fun h0 ↦ hpG.ne_zero (Subtype.ext (by
      have hp0 : p = 0 := congrArg Subtype.val h0
      rw [hp_eq, hp0]; exact ampOp_zero U)),
    ⟨Subtype.ext (hinj (by
      change ampOp U (p * p) = ampOp U p
      rw [ampOp_mul, ← hp_eq]
      exact congrArg Subtype.val hpG.isStarProjection.isIdempotentElem.eq)),
     Subtype.ext (hinj (by
      change ampOp U (star p) = ampOp U p
      rw [ampOp_star, ← hp_eq]
      exact congrArg Subtype.val hpG.isStarProjection.isSelfAdjoint))⟩,
    fun q hq hqp ↦ ?_⟩
  let qG : QG := ⟨ampOp U q.1, subset_adjoin _ ⟨q.1, q.2, rfl⟩⟩
  have hqG_proj : IsStarProjection qG :=
    ⟨Subtype.ext (by
        have hq2 : q.1 * q.1 = q.1 := congrArg Subtype.val hq.isIdempotentElem.eq
        change ampOp U q.1 * ampOp U q.1 = ampOp U q.1
        rw [← ampOp_mul, hq2]),
     Subtype.ext (by
        have hqs : star q.1 = q.1 := congrArg Subtype.val hq.isSelfAdjoint
        change star (ampOp U q.1) = ampOp U q.1
        rw [← ampOp_star, hqs])⟩
  have hqG_le : StarProjection.ProjLe qG pG := by
    rw [StarProjection.projLe_iff]; apply Subtype.ext
    have hqm : q.1 * p = q.1 := congrArg Subtype.val hqp.mul_eq
    change ampOp U q.1 * pG.1 = ampOp U q.1
    rw [hp_eq, ← ampOp_mul, hqm]
  rcases hpG.eq_zero_or_eq_of_projLe hqG_proj hqG_le with h0 | heq
  · left; apply Subtype.ext; apply hinj
    exact (congrArg Subtype.val h0).trans (ampOp_zero U).symm
  · right; apply Subtype.ext; apply hinj
    exact (congrArg Subtype.val heq).trans hp_eq

private lemma ampOp_isInjective_of [Nonempty C]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) {Q : VonNeumannAlgebra E}
    (hQinj : Q.IsInjective) :
    (adjoin (ampOp U '' (Q : Set _))).IsInjective := by
  let _ : DecidableEq C := Classical.decEq C
  obtain ⟨c₀⟩ := ‹Nonempty C›
  let QG := adjoin (ampOp U '' (Q : Set _))
  obtain ⟨E₀, hE_pos, hE_one, hE_l, hE_r⟩ := exists_expectation_of_isInjective hQinj
  let EG : (K →L[ℂ] K) →ₗ[ℂ] QG :=
    { toFun := fun S ↦ ⟨ampOp U (E₀ (matEntry U S c₀ c₀)).1,
        subset_adjoin _ ⟨(E₀ (matEntry U S c₀ c₀)).1, (E₀ _).2, rfl⟩⟩
      map_add' := fun S₁ S₂ ↦ Subtype.ext <| by
        have hm : matEntry U (S₁ + S₂) c₀ c₀ =
            matEntry U S₁ c₀ c₀ + matEntry U S₂ c₀ c₀ := by
          ext1 x; simp [matEntry_apply, add_apply, map_add]
        change ampOp U (E₀ (matEntry U (S₁ + S₂) c₀ c₀)).1 =
          ampOp U (E₀ (matEntry U S₁ c₀ c₀)).1 + ampOp U (E₀ (matEntry U S₂ c₀ c₀)).1
        rw [hm, map_add, ← ampOp_add]; rfl
      map_smul' := fun r S ↦ Subtype.ext <| by
        have hm : matEntry U (r • S) c₀ c₀ = r • matEntry U S c₀ c₀ := by
          ext1 x; simp [matEntry_apply, smul_apply, map_smul]
        change ampOp U (E₀ (matEntry U (r • S) c₀ c₀)).1 =
          r • ampOp U (E₀ (matEntry U S c₀ c₀)).1
        rw [hm, map_smul, ← ampOp_smul]; rfl }
  refine isInjective_of_expectation EG ?_ ?_ ?_ ?_
  · intro S hS
    change 0 ≤ ampOp U (E₀ (matEntry U S c₀ c₀)).1
    rw [ampOp_nonneg_iff]
    refine hE_pos _ ?_
    have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hS
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪matEntry U S c₀ c₀ x, y⟫_ℂ = ⟪x, matEntry U S c₀ c₀ y⟫_ℂ
      rw [matEntry_apply, matEntry_apply]
      rw [coordProj, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right,
        ← U.inner_map_map _ (coordIncl c₀ y), ← U.inner_map_map (coordIncl c₀ x),
        U.apply_symm_apply, U.apply_symm_apply]
      exact hp.isSymmetric _ _
    · change 0 ≤ ⟪matEntry U S c₀ c₀ x, x⟫_ℂ
      rw [matEntry_apply]
      rw [coordProj, ContinuousLinearMap.adjoint_inner_left,
        ← U.inner_map_map _ (coordIncl c₀ x), U.apply_symm_apply]
      exact hp.inner_nonneg_left _
  · apply Subtype.ext
    have hm1 : matEntry U 1 c₀ c₀ = 1 := by
      ext1 x
      rw [matEntry_apply, one_apply_eq_self, one_apply_eq_self, U.symm_apply_apply,
        coordProj_comp_coordIncl]
      simp only [↓reduceIte]
    change ampOp U (E₀ (matEntry U 1 c₀ c₀)).1 = 1
    rw [hm1, hE_one]; exact ampOp_one U
  · intro aG S
    obtain ⟨a, haQ, ha_eq⟩ := (ampOp_mem_bicommutant_iff U Q aG.1).mp aG.2
    apply Subtype.ext
    have hml : matEntry U (aG.1 * S) c₀ c₀ = a * matEntry U S c₀ c₀ := by
      ext1 x
      rw [matEntry_apply, mul_apply_eq_comp, mul_apply_eq_comp, ha_eq, ampOp_apply,
        U.symm_apply_apply, coordProj_diagLpOp]; rfl
    change ampOp U (E₀ (matEntry U (aG.1 * S) c₀ c₀)).1 =
      aG.1 * ampOp U (E₀ (matEntry U S c₀ c₀)).1
    rw [hml, hE_l ⟨a, haQ⟩, ha_eq, ← ampOp_mul]; rfl
  · intro S aG
    obtain ⟨a, haQ, ha_eq⟩ := (ampOp_mem_bicommutant_iff U Q aG.1).mp aG.2
    apply Subtype.ext
    have hmr : matEntry U (S * aG.1) c₀ c₀ = matEntry U S c₀ c₀ * a := by
      ext1 x
      rw [matEntry_apply, mul_apply_eq_comp, mul_apply_eq_comp, ha_eq, ampOp_apply,
        U.symm_apply_apply, diagLpOp_coordIncl]; rfl
    change ampOp U (E₀ (matEntry U (S * aG.1) c₀ c₀)).1 =
      ampOp U (E₀ (matEntry U S c₀ c₀)).1 * aG.1
    rw [hmr, hE_r _ ⟨a, haQ⟩, ha_eq, ← ampOp_mul]; rfl

private lemma isInjective_of_ampOp_isInjective [Nonempty C]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) {A : VonNeumannAlgebra E}
    (hAG : (adjoin (ampOp U '' (A : Set _))).IsInjective) : A.IsInjective := by
  have hinj := ampOp_injective U
  obtain ⟨EG, hEG_pos, hEG_one, hEG_l, hEG_r⟩ := exists_expectation_of_isInjective hAG
  have hinv_ex : ∀ T, ∃ y : A, ampOp U y.1 = (EG (ampOp U T)).1 := fun T ↦ by
    obtain ⟨y, hy, heq⟩ := (ampOp_mem_bicommutant_iff U A (EG (ampOp U T)).1).mp (EG _).2
    exact ⟨⟨y, hy⟩, heq.symm⟩
  let EA_fun (T : E →L[ℂ] E) : A := (hinv_ex T).choose
  have hEA_spec (T) : ampOp U (EA_fun T).1 = (EG (ampOp U T)).1 := (hinv_ex T).choose_spec
  let EA : (E →L[ℂ] E) →ₗ[ℂ] A :=
    { toFun := EA_fun
      map_add' := fun T₁ T₂ ↦ Subtype.ext <| hinj <| by
        rw [hEA_spec, ampOp_add, map_add]
        change (EG (ampOp U T₁)).1 + (EG (ampOp U T₂)).1 =
          ampOp U ((EA_fun T₁).1 + (EA_fun T₂).1)
        rw [ampOp_add, hEA_spec, hEA_spec]
      map_smul' := fun r T ↦ Subtype.ext <| hinj <| by
        rw [hEA_spec, ampOp_smul, map_smul]
        change r • (EG (ampOp U T)).1 = ampOp U (r • (EA_fun T).1)
        rw [ampOp_smul, hEA_spec] }
  refine isInjective_of_expectation EA ?_ ?_ ?_ ?_
  · intro T hT
    change 0 ≤ (EA_fun T).1
    rw [← ampOp_nonneg_iff U, hEA_spec]
    exact hEG_pos _ ((ampOp_nonneg_iff U T).mpr hT)
  · apply Subtype.ext; apply hinj
    change ampOp U (EA_fun 1).1 = ampOp U 1
    rw [hEA_spec, ampOp_one, hEG_one]; rfl
  · intro a T
    apply Subtype.ext; apply hinj
    change ampOp U (EA_fun (a.1 * T)).1 = ampOp U (a.1 * (EA_fun T).1)
    rw [hEA_spec, ampOp_mul, ampOp_mul, hEA_spec]
    exact congrArg Subtype.val
      (hEG_l ⟨ampOp U a.1, subset_adjoin _ ⟨a.1, a.2, rfl⟩⟩ (ampOp U T))
  · intro T a
    apply Subtype.ext; apply hinj
    change ampOp U (EA_fun (T * a.1)).1 = ampOp U ((EA_fun T).1 * a.1)
    rw [hEA_spec, ampOp_mul, ampOp_mul, hEA_spec]
    exact congrArg Subtype.val
      (hEG_r (ampOp U T) ⟨ampOp U a.1, subset_adjoin _ ⟨a.1, a.2, rfl⟩⟩)

end AbstractAmplification

section CosetInheritance

variable {G H : Type*} [Group G] [Group H]

private def cosetSetoid (ι : H →* G) : Setoid G where
  r g₁ g₂ := ∃ h : H, ι h * g₂ = g₁
  iseqv :=
    ⟨fun _ ↦ ⟨1, by rw [map_one, one_mul]⟩,
     fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by
       rw [← hh, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩,
     fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₁ * h₂, by rw [map_mul, mul_assoc, hh₂, hh₁]⟩⟩

private noncomputable def cosetEquiv (ι : H →* G) (hι : Function.Injective ι) :
    Quotient (cosetSetoid ι) × H ≃ G :=
  let r := cosetSetoid ι
  { toFun := fun p ↦ ι p.2 * Quotient.out p.1
    invFun := fun g ↦
      let c := Quotient.mk r g
      have hrel : r.r g (Quotient.out c) := Quotient.exact (Quotient.out_eq c).symm
      (c, hrel.choose)
    left_inv := fun ⟨c, h⟩ ↦ by
      dsimp only
      have hmk : Quotient.mk r (ι h * Quotient.out c) = c := by
        calc Quotient.mk r (ι h * Quotient.out c)
            = Quotient.mk r (Quotient.out c) := Quotient.sound ⟨h, rfl⟩
          _ = c := Quotient.out_eq c
      refine Prod.ext hmk ?_
      have hrel : r.r (ι h * Quotient.out c)
          (Quotient.out (Quotient.mk r (ι h * Quotient.out c))) :=
        Quotient.exact (Quotient.out_eq _).symm
      let h' := hrel.choose
      have heq : ι h' * Quotient.out (Quotient.mk r (ι h * Quotient.out c)) =
          ι h * Quotient.out c := hrel.choose_spec
      rw [hmk] at heq
      exact hι (mul_right_cancel heq)
    right_inv := fun g ↦ by
      dsimp only
      have hrel : r.r g (Quotient.out (Quotient.mk r g)) :=
        Quotient.exact (Quotient.out_eq (Quotient.mk r g)).symm
      exact hrel.choose_spec }

private lemma cosetEquiv_mul (ι : H →* G) (hι : Function.Injective ι)
    (h₁ h₂ : H) (c : Quotient (cosetSetoid ι)) :
    cosetEquiv ι hι (c, h₁ * h₂) = ι h₁ * cosetEquiv ι hι (c, h₂) := by
  simp only [cosetEquiv, Equiv.coe_fn_mk, map_mul, mul_assoc]

omit [Group G] [Group H] in
private lemma memℓp_cosetUnitary_to {C : Type*} (e : C × H ≃ G)
    (f : lp (fun _ : C ↦ lp (fun _ : H ↦ ℂ) 2) 2) :
    Memℓp (fun g : G ↦ f (e.symm g).1 (e.symm g).2) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hprod : Summable (fun p : C × H ↦ ‖f p.1 p.2‖ ^ (2 : ℝ)) := by
    rw [summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine ⟨fun c ↦ ?_, ?_⟩
    · simpa [h2] using (lp.memℓp (f c)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    · have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [h2] at hf
      convert hf using 1; funext c
      have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f c)
      rw [h2] at hc; exact hc.symm
  refine (e.summable_iff (f := fun g : G ↦ ‖f (e.symm g).1 (e.symm g).2‖ ^ (2 : ℝ))).mp ?_
  refine hprod.congr fun p ↦ ?_
  change ‖f p.1 p.2‖ ^ (2 : ℝ) = ‖f (e.symm (e p)).1 (e.symm (e p)).2‖ ^ (2 : ℝ)
  rw [e.symm_apply_apply]

omit [Group G] [Group H] in
private lemma memℓp_cosetUnitary_inv_row {C : Type*} (e : C × H ≃ G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) (c : C) :
    Memℓp (fun h : H ↦ ξ (e (c, h))) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hξ : Summable (fun p : C × H ↦ ‖ξ (e p)‖ ^ (2 : ℝ)) := by
    have h0 := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [h2] at h0
    exact (e.summable_iff (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ))).mpr h0
  exact ((summable_prod_of_nonneg (fun _ : C × H ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hξ).1 c

omit [Group G] [Group H] in
private lemma memℓp_cosetUnitary_inv {C : Type*} (e : C × H ≃ G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) :
    Memℓp (fun c : C ↦ (⟨fun h ↦ ξ (e (c, h)), memℓp_cosetUnitary_inv_row e ξ c⟩ :
      lp (fun _ : H ↦ ℂ) 2)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hξ : Summable (fun p : C × H ↦ ‖ξ (e p)‖ ^ (2 : ℝ)) := by
    have h0 := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [h2] at h0
    exact (e.summable_iff (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ))).mpr h0
  have h2nd :=
    ((summable_prod_of_nonneg (fun _ : C × H ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hξ).2
  convert h2nd using 1; funext c
  have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (⟨fun h ↦ ξ (e (c, h)), memℓp_cosetUnitary_inv_row e ξ c⟩ : lp (fun _ : H ↦ ℂ) 2)
  rw [h2] at hc; exact hc

omit [Group G] [Group H] in
private noncomputable def cosetUnitary {C : Type*} (e : C × H ≃ G) :
    lp (fun _ : C ↦ lp (fun _ : H ↦ ℂ) 2) 2 ≃ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  { toFun := fun f ↦ ⟨fun g ↦ f (e.symm g).1 (e.symm g).2, memℓp_cosetUnitary_to e f⟩
    invFun := fun ξ ↦
      ⟨fun c ↦ ⟨fun h ↦ ξ (e (c, h)), memℓp_cosetUnitary_inv_row e ξ c⟩,
        memℓp_cosetUnitary_inv e ξ⟩
    left_inv := fun f ↦ Subtype.ext (funext fun c ↦ Subtype.ext (funext fun h ↦ by
      change f (e.symm (e (c, h))).1 (e.symm (e (c, h))).2 = f c h
      rw [e.symm_apply_apply]))
    right_inv := fun ξ ↦ Subtype.ext (funext fun g ↦ by
      change ξ (e ((e.symm g).1, (e.symm g).2)) = ξ g
      rw [Prod.mk.eta, e.apply_symm_apply])
    map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
    map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
    norm_map' := fun f ↦ by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      let g : lp (fun _ : G ↦ ℂ) 2 :=
        ⟨fun g ↦ f (e.symm g).1 (e.symm g).2, memℓp_cosetUnitary_to e f⟩
      change ‖g‖ = ‖f‖
      have hg_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
      have hf_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
      rw [h2] at hg_sum hf_sum
      have hrow : ∀ c : C, Summable (fun h : H ↦ ‖f c h‖ ^ (2 : ℝ)) := fun c ↦ by
        simpa [h2] using (lp.memℓp (f c)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have htsum_eq : ∑' x : G, ‖g x‖ ^ (2 : ℝ) = ∑' c : C, ‖f c‖ ^ (2 : ℝ) := by
        rw [← e.tsum_eq]
        have hfun : (fun p : C × H ↦ ‖g (e p)‖ ^ (2 : ℝ)) =
            fun p : C × H ↦ ‖f p.1 p.2‖ ^ (2 : ℝ) := by
          funext p; change ‖f (e.symm (e p)).1 (e.symm (e p)).2‖ ^ (2 : ℝ) = _
          rw [e.symm_apply_apply]
        rw [hfun]
        have hsp : Summable (fun p : C × H ↦ ‖f p.1 p.2‖ ^ (2 : ℝ)) := by
          rw [summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
          refine ⟨hrow, ?_⟩
          have hf' := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          rw [h2] at hf'
          convert hf' using 1; funext c
          have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f c)
          rw [h2] at hc; exact hc.symm
        rw [hsp.tsum_prod' hrow]
        congr 1; funext c
        have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f c)
        rw [h2] at hc; exact hc.symm
      have hsq : ‖g‖ ^ (2 : ℕ) = ‖f‖ ^ (2 : ℕ) := by
        rw [← Real.rpow_two, hg_sum, htsum_eq, ← hf_sum, Real.rpow_two]
      exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)).mp hsq }

private lemma ampOp_leftRegularCLM (ι : H →* G) (hι : Function.Injective ι) (h : H) :
    ampOp (cosetUnitary (cosetEquiv ι hι)) (leftRegularCLM H h) = leftRegularCLM G (ι h) := by
  let e := cosetEquiv ι hι
  ext1 ξ
  refine Subtype.ext (funext fun g ↦ ?_)
  change (diagLpOp (leftRegularCLM H h) ((cosetUnitary e).symm ξ))
      (e.symm g).1 (e.symm g).2 = leftRegularCLM G (ι h) ξ g
  rw [diagLpOp_apply]
  let p := e.symm g
  have hgp : e p = g := e.apply_symm_apply g
  rw [leftRegularCLM_apply, leftRegularCLM_apply]
  change ξ (e (p.1, h⁻¹ * p.2)) = ξ ((ι h)⁻¹ * g)
  rw [← hgp, show p = (p.1, p.2) from rfl, cosetEquiv_mul ι hι h⁻¹ p.2 p.1, map_inv]

/-- **Subgroup inheritance of strong solidity:** if $\iota : H \hookrightarrow G$ is an injective
group homomorphism and $L(G)$ is strongly solid, then $L(H)$ is strongly solid. -/
theorem isStronglySolid_of_injective_hom (ι : H →* G) (hι : Function.Injective ι)
    (hG : (groupVonNeumannAlgebra G).IsStronglySolid) :
    (groupVonNeumannAlgebra H).IsStronglySolid := by
  let C := Quotient (cosetSetoid ι)
  let _ : Nonempty C := ⟨Quotient.mk (cosetSetoid ι) (1 : G)⟩
  let U := cosetUnitary (cosetEquiv ι hι)
  have hLH_le : adjoin (ampOp U '' (groupVonNeumannAlgebra H : Set _)) ≤
      groupVonNeumannAlgebra G := by
    refine ampVN_le_of_subset U (Set.range (leftRegularCLM H))
      (groupVonNeumannAlgebra G) ?_
    rintro _ ⟨h, rfl⟩
    rw [ampOp_leftRegularCLM ι hι h]
    exact leftRegularCLM_mem_groupVonNeumannAlgebra (ι h)
  intro Q hQM hQdiff hQinj
  let QG := adjoin (ampOp U '' (Q : Set _))
  have hQG_le : QG ≤ groupVonNeumannAlgebra G := by
    refine le_trans ?_ hLH_le
    rw [adjoin_le_iff]
    rintro _ ⟨T, hT, rfl⟩
    exact subset_adjoin _ ⟨T, hQM hT, rfl⟩
  have hNG_inj : (normalizerVonNeumannAlgebra (groupVonNeumannAlgebra G) QG).IsInjective :=
    hG QG hQG_le (ampOp_isDiffuse U hQdiff) (ampOp_isInjective_of U hQinj)
  let NH := normalizerVonNeumannAlgebra (groupVonNeumannAlgebra H) Q
  let NHG := adjoin (ampOp U '' (NH : Set _))
  have hNHG_le_NG : NHG ≤ normalizerVonNeumannAlgebra (groupVonNeumannAlgebra G) QG := by
    refine ampVN_le_of_subset U (unitaryNormalizer (groupVonNeumannAlgebra H) Q)
      (normalizerVonNeumannAlgebra (groupVonNeumannAlgebra G) QG) ?_
    intro u hu
    refine subset_adjoin _ ?_
    rw [mem_unitaryNormalizer_iff]
    have hu_LG : ampOp U u ∈ groupVonNeumannAlgebra G :=
      hLH_le (subset_adjoin _ ⟨u, hu.1, rfl⟩)
    have hu_unit : ampOp U u ∈
        unitary (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) := by
      rw [Unitary.mem_iff, ← ampOp_star, ← ampOp_mul, ← ampOp_mul]
      exact ⟨by rw [(Unitary.mem_iff.mp hu.2.1).1]; exact ampOp_one U,
        by rw [(Unitary.mem_iff.mp hu.2.1).2]; exact ampOp_one U⟩
    refine ⟨hu_LG, hu_unit, fun x hx ↦ ?_⟩
    obtain ⟨t, htQ, rfl⟩ := (ampOp_mem_bicommutant_iff U Q x).mp hx
    refine ⟨?_, ?_⟩
    · rw [← ampOp_star, ← ampOp_mul, ← ampOp_mul]
      exact subset_adjoin _ ⟨u * t * star u, (hu.2.2 t htQ).1, rfl⟩
    · rw [← ampOp_star, ← ampOp_mul, ← ampOp_mul]
      exact subset_adjoin _ ⟨star u * t * u, (hu.2.2 t htQ).2, rfl⟩
  have hNHG_inj : NHG.IsInjective :=
    isInjective_of_le_groupVonNeumannAlgebra hNHG_le_NG
      (normalizerVonNeumannAlgebra_le (groupVonNeumannAlgebra G) QG) hNG_inj
  exact isInjective_of_ampOp_isInjective U hNHG_inj

end CosetInheritance

end VonNeumannAlgebra
