/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompleteDimOne
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LocalHypersurfaceChain

/-!
# Elimination of Stalling Degree-1 Tails in Complete Polyhedron Chains

This module eliminates stalling degree-1 rational translation tails in infinite
`FullPolyhedronStep` chains over complete 3-dimensional regular local rings (`2 ≤ m`):

- `no_infinite_fullPolyhedron_chain`: given an infinite sequence of complete
  `PreparedPolyhedronState m` (`2 ≤ m`) linked by `FullPolyhedronStep` transitions with
  infinitely many point blowups, no prime `m`-th power dividing `f_k`, and no height-2
  equimultiple prime at point blowups, `fullPolyhedronChain_eventually_stalling_deg_one`
  isolates a tail of pure `curveU`, `pointU`, and degree-1 `pointUTranslate` steps with
  constant `leftmostBNat`. An inductive `𝔪`-adic Cauchy shift `V₀ = v₀ + ∑ αₙ u₀^(n+1)`
  straightens the entire tail into an untranslated `PermissiblePolyhedronStep` chain
  (`curveU` + `pointU`), contradicting `no_infinite_permissible_polyhedron_chain`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

section PolyhedronHelpers

variable {S : Type u} [CommRing S]

/-- For a monic polynomial `Q` whose reduction mod `𝔪` has degree 1, `Q = X + C (Q.coeff 0)`. -/
private lemma monic_eq_X_add_C_of_map_natDegree_eq_one [IsLocalRing S]
    {Q : Polynomial S} (hQ : Q.Monic) (hdeg : (Q.map (residue S)).natDegree = 1) :
    Q = Polynomial.X + Polynomial.C (Q.coeff 0) := by
  have hQ_deg : Q.natDegree = 1 := by
    have h1 := hQ.natDegree_map (residue S)
    omega
  ext n; rcases n with _ | _ | n
  · simp
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
    have hl : Q.coeff 1 = Q.leadingCoeff := by rw [← hQ_deg]; rfl
    rw [hl, hQ.leadingCoeff]
  · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- If `initialForm f = C c * X 2 ^ m` with `c ≠ 0`, then `taylorCoeff f (0, 0, m) ≠ 0`. -/
theorem taylorCoeff_zpow_ne_zero_of_initialForm [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m)
    {c : ResidueField S} (hc : c ≠ 0)
    (hinit : initialForm hdim hspan m hf = C c * X 2 ^ m) :
    taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0 := by
  have h1 := coeff_weightedInitialForm hdim hspan zero_lt_one zero_lt_one m
    (by rwa [weightedIdeal_one_one_eq_pow, hspan]) (Finsupp.single 2 m)
  rw [weightedInitialForm_one_one_eq_initialForm hdim hspan hf, hinit] at h1
  have hwt : monomialWeight 1 1 (Finsupp.single 2 m) = (m : ℚ) := by
    rw [monomialWeight_def]; simp
  simp only [hwt, ↓reduceIte] at h1
  have hc_eq : (C c * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff
      (Finsupp.single 2 m) = c := by
    rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp
  rw [hc_eq] at h1; exact h1 ▸ hc

/-- Swapping `u` and `v` preserves `taylorCoeff f (0, 0, m) ≠ 0`. -/
theorem taylorCoeff_zpow_ne_zero_swap_uv [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m : ℕ} {f : S}
    (hf : f ∈ maximalIdeal S ^ m)
    (hreg : taylorCoeff hdim (span_swap_uv hspan) f (Finsupp.single 2 m) ≠ 0) :
    taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0 := by
  have h1 := weightedInitialForm_swap_uv hdim hspan zero_lt_one zero_lt_one (m : ℚ)
    (by rwa [weightedIdeal_one_one_eq_pow, hspan])
    (by rwa [weightedIdeal_one_one_eq_pow, span_swap_uv hspan])
  intro h0; apply hreg
  have hpt_z : (weightedInitialForm hdim (span_swap_uv hspan) zero_lt_one zero_lt_one (m : ℚ)
      (by rwa [weightedIdeal_one_one_eq_pow, span_swap_uv hspan])).coeff (Finsupp.single 2 m) =
      (weightedInitialForm hdim hspan zero_lt_one zero_lt_one (m : ℚ)
        (by rwa [weightedIdeal_one_one_eq_pow, hspan])).coeff (Finsupp.single 2 m) := by
    rw [h1]
    have hmap : ∀ (e : Fin 3 ≃ Fin 3), e 2 = 2 →
        (rename e (weightedInitialForm hdim hspan zero_lt_one zero_lt_one (m : ℚ)
          (by rwa [weightedIdeal_one_one_eq_pow, hspan]))).coeff (Finsupp.single 2 m) =
          (weightedInitialForm hdim hspan zero_lt_one zero_lt_one (m : ℚ)
            (by rwa [weightedIdeal_one_one_eq_pow, hspan])).coeff (Finsupp.single 2 m) := by
      intro e he
      have hdom_e : Finsupp.mapDomain e (Finsupp.single 2 m) = Finsupp.single 2 m := by
        rw [Finsupp.mapDomain_single, he]
      conv_lhs => rw [← hdom_e]
      exact coeff_rename_mapDomain e e.injective _ _
    exact hmap _ rfl
  have hmw1 : monomialWeight (1 : ℚ) 1 (Finsupp.single (2 : Fin 3) m) = (m : ℚ) := by
    rw [monomialWeight_def]; simp
  rw [coeff_weightedInitialForm, coeff_weightedInitialForm] at hpt_z
  simp only [hmw1, ↓reduceIte, h0] at hpt_z
  exact hpt_z

/-- Curve blowup along `V(u, z)` preserves nonemptiness of `polyhedronPoints`. -/
theorem curveBlowup_u_nonempty_polyhedronPoints {S' : Type u} [CommRing S']
    [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hperm : f ∈ Ideal.span ({u, z} : Set S) ^ m) (hf_eq : φ f = u' ^ m * f')
    (hne : (polyhedronPoints hdim hspan f m).Nonempty) :
    (polyhedronPoints hdim' hspan' f' m).Nonempty := by
  refine Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
  have htop : deltaInv hdim' hspan' f' m = ⊤ := (deltaInv_eq_top_iff hdim' hspan' f' m).mpr hemp
  have hδ := curveBlowup_deltaInv_add_one hdim hdim' hspan hspan' φ hφu hφv hφz hperm hf_eq
  rw [htop, WithTop.top_add] at hδ
  exact (Set.nonempty_iff_ne_empty.mp hne) ((deltaInv_eq_top_iff hdim hspan f m).mp hδ.symm)

/-- Curve blowup along `V(u, z)` preserves `taylorCoeff f (0, 0, m) ≠ 0`. -/
theorem curveBlowup_u_taylorCoeff_zpow_ne_zero {S' : Type u} [CommRing S']
    [IsRegularLocalRing S] [IsRegularLocalRing S']
    (hdim : ringKrullDim S = 3) (hdim' : ringKrullDim S' = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {u' v' z' : S'} (hspan' : Ideal.span {u', v', z'} = maximalIdeal S')
    (φ : S →+* S') [IsLocalHom φ] {m : ℕ}
    (hφu : φ u = u') (hφv : φ v = v') (hφz : φ z = u' * z')
    {f : S} {f' : S'} (hperm : f ∈ Ideal.span ({u, z} : Set S) ^ m)
    (hf' : f' ∈ maximalIdeal S' ^ m) (hf_eq : φ f = u' ^ m * f')
    (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0) :
    taylorCoeff hdim' hspan' f' (Finsupp.single 2 m) ≠ 0 := by
  have hdom : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 →
      m ≤ s 0 + 0 * s 1 + s 2 := by
    intro s hcs; simp only [zero_mul, add_zero]
    by_cases hs2 : s 2 < m
    · have hge1 : (1 : ℚ) ≤ (projPoint m s).1 :=
        (permissible_curve_iff_polyhedronPoints hdim hspan f m).mp hperm _ ⟨s, hs2, hcs, rfl⟩
      rw [projPoint_fst_eq] at hge1
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs2)
      have h1 : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) := by rwa [le_div_iff₀ hden, one_mul] at hge1
      have h2 : (m : ℚ) ≤ ((s 0 + s 2 : ℕ) : ℚ) := by push_cast; linarith
      exact Nat.cast_le.mp h2
    · omega
  have hf_w : f ∈ weightedIdeal u v z ((1 : ℚ) / (1 + 1))
      (((0 : ℕ) * (1 : ℚ) + 1) / (1 + 1)) m := by
    have h1δ' : (1 : WithTop ℚ) ≤ deltaInv hdim' hspan' f' m :=
      (le_deltaInv_iff_mem_weightedIdeal hdim' hspan' f' m zero_lt_one).mpr
        (by simpa [weightedIdeal_one_one_eq_pow, hspan'] using hf')
    have hδ := curveBlowup_deltaInv_add_one hdim hdim' hspan hspan' φ hφu hφv hφz hperm hf_eq
    have h2δ : ((2 : ℚ) : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
      rw [← hδ]
      have h2eq : ((2 : ℚ) : WithTop ℚ) = (1 : WithTop ℚ) + 1 := by norm_num
      rw [h2eq]; exact add_le_add h1δ' le_rfl
    have hfw :=
      (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m (by norm_num : (0 : ℚ) < 2)).mp h2δ
    have hα : ((1 : ℚ) / (1 + 1)) = (2 : ℚ)⁻¹ := by norm_num
    have hβ : (((0 : ℕ) * (1 : ℚ) + 1) / (1 + 1)) = (2 : ℚ)⁻¹ := by norm_num
    rw [hα, hβ]; exact hfw
  rw [blowup_taylorCoeff_zpow hdim hdim' hspan hspan' φ 0 m hφu (by simpa using hφv) hφz hf_eq
    hdom hf_w hf']
  intro h0; exact hreg ((ResidueField.map φ).injective (by rwa [map_zero]))

/-- If `z₁ - z ∈ 𝔪 ^ 2` and `initialForm (u, v, z) f = C c * X 2 ^ m`, then
`initialForm (u, v, z₁) f = C c * X 2 ^ m`. -/
theorem initialForm_eq_of_z_sub_mem_sq [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z₁ : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan₁ : Ideal.span {u, v, z₁} = maximalIdeal S)
    {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m)
    {c : ResidueField S} (hinit : initialForm hdim hspan m hf = C c * X 2 ^ m)
    (hsub : z₁ - z ∈ maximalIdeal S ^ 2) :
    initialForm hdim hspan₁ m hf = C c * X 2 ^ m := by
  let c_lift : S := residueSection S c
  let P : MvPolynomial (Fin 3) S := C c_lift * X 2 ^ m
  have hP_hom : P.IsHomogeneous m := by
    simpa using (isHomogeneous_C (Fin 3) c_lift).mul ((isHomogeneous_X S (2 : Fin 3)).pow m)
  have hP_map : MvPolynomial.map (residue S) P = C c * X 2 ^ m := by
    simp [P, c_lift, residue_residueSection]
  have hf_sub : f - c_lift * z ^ m ∈ maximalIdeal S ^ (m + 1) := by
    have h1 := sub_eval_lift_mem_pow_succ hdim hspan hf hP_hom (hP_map.trans hinit.symm)
    simpa [P] using h1
  have hz_pow_sub : ∀ n : ℕ, z₁ ^ n - z ^ n ∈ maximalIdeal S ^ (n + 1) := fun n ↦ by
    have hzm : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    have hz1m : z₁ ∈ maximalIdeal S := hspan₁ ▸ Ideal.subset_span (by simp)
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show z₁ ^ (k + 1) - z ^ (k + 1) = (z₁ - z) * z₁ ^ k + z * (z₁ ^ k - z ^ k) by ring]
      refine add_mem ?_ ?_
      · rw [show k + 1 + 1 = 2 + k by omega, pow_add]
        exact Ideal.mul_mem_mul hsub (Ideal.pow_mem_pow hz1m k)
      · rw [show k + 1 + 1 = 1 + (k + 1) by omega, pow_add, pow_one]
        exact Ideal.mul_mem_mul hzm ih
  have hf_sub₁ : f - eval (paramTuple u v z₁) P ∈ maximalIdeal S ^ (m + 1) := by
    have hev : eval (paramTuple u v z₁) P = c_lift * z₁ ^ m := by simp [P]
    rw [hev, show f - c_lift * z₁ ^ m = (f - c_lift * z ^ m) - c_lift * (z₁ ^ m - z ^ m) by ring]
    exact sub_mem hf_sub (Ideal.mul_mem_left _ _ (hz_pow_sub m))
  rw [← hP_map]
  exact initialForm_eq_of_sub_eval_mem hdim hspan₁ hf hP_hom hf_sub₁

/-- Replacing `(u, v, z)` by `(u, V, z)` preserves `initialForm = C c * X 2 ^ m`. -/
theorem initialForm_eq_of_v_replace [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v V z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspanV : Ideal.span {u, V, z} = maximalIdeal S)
    {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m)
    {c : ResidueField S} (hinit : initialForm hdim hspan m hf = C c * X 2 ^ m) :
    initialForm hdim hspanV m hf = C c * X 2 ^ m := by
  let c_lift : S := residueSection S c
  let P : MvPolynomial (Fin 3) S := C c_lift * X 2 ^ m
  have hP_hom : P.IsHomogeneous m := by
    simpa using (isHomogeneous_C (Fin 3) c_lift).mul ((isHomogeneous_X S (2 : Fin 3)).pow m)
  have hP_map : MvPolynomial.map (residue S) P = C c * X 2 ^ m := by
    simp [P, c_lift, residue_residueSection]
  have hf_sub : f - eval (paramTuple u V z) P ∈ maximalIdeal S ^ (m + 1) := by
    have h1 := sub_eval_lift_mem_pow_succ hdim hspan hf hP_hom (hP_map.trans hinit.symm)
    simpa [P] using h1
  rw [← hP_map]
  exact initialForm_eq_of_sub_eval_mem hdim hspanV hf hP_hom hf_sub

/-- If `z₁` and `z₂` both give `initialForm = C c * X 2 ^ m` (`c ≠ 0`) with the same `(u, v)`,
then writing `z₁ = α * u + β * v + γ * z₂`, we have `α, β ∈ 𝔪` and `IsUnit γ`. -/
private lemma coeff_mem_maximalIdeal_of_same_X2_initialForm [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z₁ z₂ : S}
    (hspan₁ : Ideal.span {u, v, z₁} = maximalIdeal S)
    (hspan₂ : Ideal.span {u, v, z₂} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) {f : S} (hf : f ∈ maximalIdeal S ^ m)
    {c₁ c₂ : ResidueField S} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hinit₁ : initialForm hdim hspan₁ m hf = C c₁ * X 2 ^ m)
    (hinit₂ : initialForm hdim hspan₂ m hf = C c₂ * X 2 ^ m)
    {α β γ : S} (hz_eq : z₁ = α * u + β * v + γ * z₂) :
    α ∈ maximalIdeal S ∧ β ∈ maximalIdeal S ∧ IsUnit γ := by
  let c₁_lift : S := residueSection S c₁
  let P₁ : MvPolynomial (Fin 3) S := C c₁_lift * X 2 ^ m
  have hP₁_hom : P₁.IsHomogeneous m := by
    simpa using (isHomogeneous_C (Fin 3) c₁_lift).mul ((isHomogeneous_X S (2 : Fin 3)).pow m)
  have hP₁_map : MvPolynomial.map (residue S) P₁ = C c₁ * X 2 ^ m := by
    simp [P₁, c₁_lift, residue_residueSection]
  have hsub₁ := sub_eval_lift_mem_pow_succ hdim hspan₁ hf hP₁_hom (hP₁_map.trans hinit₁.symm)
  let L_S : MvPolynomial (Fin 3) S := C α * X 0 + C β * X 1 + C γ * X 2
  let Q : MvPolynomial (Fin 3) S := C c₁_lift * L_S ^ m
  have hL_hom : L_S.IsHomogeneous 1 :=
    ((isHomogeneous_C (Fin 3) α).mul (isHomogeneous_X S 0)).add
      ((isHomogeneous_C (Fin 3) β).mul (isHomogeneous_X S 1)) |>.add
      ((isHomogeneous_C (Fin 3) γ).mul (isHomogeneous_X S 2))
  have hQ_hom : Q.IsHomogeneous m := by
    simpa using (isHomogeneous_C (Fin 3) c₁_lift).mul (hL_hom.pow m)
  have hQ_ev : eval (paramTuple u v z₂) Q = eval (paramTuple u v z₁) P₁ := by
    simp only [Q, P₁, L_S, map_mul, map_add, map_pow, eval_C, eval_X, paramTuple_zero,
      paramTuple_one, paramTuple_two, hz_eq]
  have hQ_init : initialForm hdim hspan₂ m hf = MvPolynomial.map (residue S) Q :=
    initialForm_eq_of_sub_eval_mem hdim hspan₂ hf hQ_hom (hQ_ev.symm ▸ hsub₁)
  rw [hinit₂] at hQ_init
  let a := residue S α; let b := residue S β; let g := residue S γ
  have hpoly : C c₂ * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
      C c₁ * (C a * X 0 + C b * X 1 + C g * X 2) ^ m := by
    simpa [Q, L_S, c₁_lift, residue_residueSection, a, b, g] using hQ_init
  have hg0 : g ≠ 0 := fun hg_z ↦ by
    have h0 : c₂ = 0 := by
      simpa [hg_z, zero_pow (by omega : m ≠ 0)] using
        congrArg (MvPolynomial.eval ![0, 0, (1 : ResidueField S)]) hpoly
    exact hc₂ h0
  have ha0 : a = 0 := by
    by_contra ha_nz
    have h0 : c₁ * a ^ m = 0 := by
      simpa [zero_pow (by omega : m ≠ 0)] using
        (congrArg (MvPolynomial.eval ![(1 : ResidueField S), 0, 0]) hpoly).symm
    exact mul_ne_zero hc₁ (pow_ne_zero m ha_nz) h0
  have hb0 : b = 0 := by
    by_contra hb_nz
    have h0 : c₁ * b ^ m = 0 := by
      simpa [zero_pow (by omega : m ≠ 0)] using
        (congrArg (MvPolynomial.eval ![0, (1 : ResidueField S), 0]) hpoly).symm
    exact mul_ne_zero hc₁ (pow_ne_zero m hb_nz) h0
  refine ⟨(residue_eq_zero_iff _).mp ha0, (residue_eq_zero_iff _).mp hb0, ?_⟩
  rw [← notMem_maximalIdeal]; intro hgm; exact hg0 ((residue_eq_zero_iff _).mpr hgm)

/-- `f ∉ ⟨u, z⟩ ^ m` implies `leftmostA < 1`. -/
theorem leftmostA_lt_one_of_notMem_span_pow [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m : ℕ} (hnot : f ∉ Ideal.span ({u, z} : Set S) ^ m) :
    leftmostA hdim hspan f m < 1 :=
  lt_of_not_ge fun h ↦ hnot ((one_le_leftmostA_iff_mem_span_pow hdim hspan f m).mp h)

/-- `f ∉ ⟨v, z⟩ ^ m` implies `bottomB < 1`. -/
theorem bottomB_lt_one_of_notMem_span_pow [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m : ℕ} (hnot : f ∉ Ideal.span ({v, z} : Set S) ^ m) :
    bottomB hdim hspan f m < 1 :=
  leftmostA_lt_one_of_notMem_span_pow hdim (span_swap_uv hspan) hnot

/-- Nonemptiness of `polyhedronPoints` follows from `deltaInv ≠ ⊤`. -/
theorem nonempty_polyhedronPoints_of_deltaInv_ne_top [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m : ℕ} (hne : deltaInv hdim hspan f m ≠ ⊤) :
    (polyhedronPoints hdim hspan f m).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun he ↦ hne ((deltaInv_eq_top_iff hdim hspan f m).mpr he)

/-- `¬ w ^ m ∣ U * f` whenever `IsUnit U` and `¬ w ^ m ∣ f`. -/
theorem not_prime_pow_dvd_unit_mul {R : Type*} [CommRing R] {m : ℕ} {U f : R}
    (hU : IsUnit U) (hpow : ∀ w : R, Prime w → ¬ w ^ m ∣ f) :
    ∀ w : R, Prime w → ¬ w ^ m ∣ U * f := by
  intro w hw ⟨q, hq⟩
  refine hpow w hw ⟨↑hU.unit⁻¹ * q, ?_⟩
  calc f = ↑hU.unit⁻¹ * (U * f) := by
        rw [← mul_assoc, Units.inv_mul_of_eq hU.unit_spec, one_mul]
    _ = ↑hU.unit⁻¹ * (w ^ m * q) := by rw [hq]
    _ = w ^ m * (↑hU.unit⁻¹ * q) := by ring

end PolyhedronHelpers

section StallingTailElimination

/-- Tail step restricted to the three cases compatible with constant `leftmostBNat`:
`curveU`, `pointU`, or degree-1 `pointUTranslate`. -/
private inductive TailStep {m : ℕ} (hm : 1 ≤ m) (s s' : PreparedPolyhedronState.{u} m) :
    Type (u + 1)
  | curveU (φ : s.ring →+* s'.ring) (hloc : IsLocalHom φ)
      (hsurj : Function.Surjective (@ResidueField.map s.ring s'.ring _ _ _ _ φ hloc))
      (hφu : φ s.u = s'.u) (hφv : φ s.v = s'.v) (hφz : φ s.z = s'.u * s'.z)
      (hperm : s.f ∈ Ideal.span ({s.u, s.z} : Set s.ring) ^ m)
      (hf_eq : φ s.f = s'.u ^ m * s'.f) : TailStep hm s s'
  | pointTrans (φ : s.ring →+* s'.ring) (hloc : IsLocalHom φ)
      (hsurj : Function.Surjective (@ResidueField.map s.ring s'.ring _ _ _ _ φ hloc))
      (z' : s'.ring) (hspan' : Ideal.span {s'.u, s'.v, z'} = maximalIdeal s'.ring)
      (c₀ : s.ring)
      (hφu : φ s.u = s'.u) (hφv : φ s.v = s'.u * (s'.v - φ c₀)) (hφz : φ s.z = s'.u * z')
      (hf_eq : φ s.f = s'.u ^ m * s'.f) : TailStep hm s s'

private def TailStep.hom {m : ℕ} {hm : 1 ≤ m} {s s' : PreparedPolyhedronState.{u} m} :
    TailStep hm s s' → (s.ring →+* s'.ring)
  | .curveU φ .. => φ
  | .pointTrans φ .. => φ

/-- Whether a `FullPolyhedronStep` is a point blowup (`pointU`, `pointV`, or `pointUTranslate`). -/
def FullPolyhedronStep.isPoint {m : ℕ} {hm : 1 ≤ m} {s s' : PreparedPolyhedronState.{u} m} :
    FullPolyhedronStep hm s s' → Prop
  | .curveU .. | .curveV .. => False
  | .pointU .. | .pointV .. | .pointUTranslate .. => True

private lemma TailStep.isLocalHom {m : ℕ} {hm : 1 ≤ m} {s s' : PreparedPolyhedronState.{u} m}
    (t : TailStep hm s s') : IsLocalHom t.hom :=
  match t with
  | .curveU _ hloc .. => hloc
  | .pointTrans _ hloc .. => hloc

private lemma TailStep.surj {m : ℕ} {hm : 1 ≤ m} {s s' : PreparedPolyhedronState.{u} m}
    (t : TailStep hm s s') :
    Function.Surjective (@ResidueField.map s.ring s'.ring _ _ _ _ t.hom t.isLocalHom) :=
  match t with
  | .curveU _ _ hsurj .. => hsurj
  | .pointTrans _ _ hsurj .. => hsurj

private lemma TailStep.map_u {m : ℕ} {hm : 1 ≤ m} {s s' : PreparedPolyhedronState.{u} m}
    (t : TailStep hm s s') : t.hom s.u = s'.u :=
  match t with
  | .curveU _ _ _ hφu .. => hφu
  | .pointTrans _ _ _ _ _ _ hφu .. => hφu

private def TailStep.isPoint {m : ℕ} {hm : 1 ≤ m} {s s' : PreparedPolyhedronState.{u} m} :
    TailStep hm s s' → Bool
  | .curveU .. => false
  | .pointTrans .. => true

/-- Any `FullPolyhedronStep` preserving `leftmostBNat` reduces to a `TailStep`. -/
private noncomputable def tailStepOfConstLeftmostB {m : ℕ} {hm : 1 ≤ m}
    {s s' : PreparedPolyhedronState.{u} m}
    (hstep : FullPolyhedronStep hm s s')
    (hconst : leftmostBNat s'.hdim s'.hspan s'.f m = leftmostBNat s.hdim s.hspan s.f m) :
    TailStep hm s s' :=
  match hstep with
  | .curveU _ _ φ hloc hsurj hφu hφv hφz hperm hf_eq =>
      TailStep.curveU φ hloc hsurj hφu hφv hφz hperm hf_eq
  | .curveV _ _ φ hloc hsurj hφu hφv hφz hperm hf_eq =>
      False.elim <| by
        have _ : IsLocalHom φ := hloc
        have h := curveBlowup_v_leftmostVertex s.hdim s'.hdim s.hspan s'.hspan φ
          hφu hφv hφz hperm hf_eq
        obtain ⟨a, b, _, _, _, hB, _, _, _⟩ := exists_leftmostVertex s.hdim s.hspan s.f m s.hne
        obtain ⟨a', b', _, _, _, hB', _, _, _⟩ :=
          exists_leftmostVertex s'.hdim s'.hspan s'.f m s'.hne
        have hb : b' + 1 = b := WithTop.coe_injective (by
          have h1 := h.2.1; rw [hB', hB] at h1; simpa [WithTop.coe_add] using h1)
        have hNb := leftmostBNat_cast_eq s.hdim s.hspan s.f m s.hne hB
        have hNb' := leftmostBNat_cast_eq s'.hdim s'.hspan s'.f m s'.hne hB'
        have hfac : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hlt : leftmostBNat s'.hdim s'.hspan s'.f m < leftmostBNat s.hdim s.hspan s.f m :=
          Nat.cast_lt.mp (by rw [hNb', hNb]; nlinarith)
        omega
  | .pointU _ _ φ hloc hsurj z' hspan' hφu hφv hφz hf_eq _ _ =>
      TailStep.pointTrans φ hloc hsurj z' hspan' 0 hφu (by simpa using hφv) hφz hf_eq
  | .pointV _ _ φ hloc hsurj z' hspan' hφu hφv hφz hf_eq hleft_lt1 hsub_Δ =>
      False.elim <| by
        have _ : IsLocalHom φ := hloc
        have h := pointBlowup_v_prepared_drop s.hdim s'.hdim s.hspan hspan' s'.hspan φ hsurj hm
          hφu hφv hφz s.hf_m s'.hf_m hf_eq s.hprep s.hreg hsub_Δ
        obtain ⟨a, b, _, _, hA, hB, _, _, _⟩ := exists_leftmostVertex s.hdim s.hspan s.f m s.hne
        obtain ⟨a', b', _, _, _, hB', _, _, _⟩ :=
          exists_leftmostVertex s'.hdim s'.hspan s'.f m s'.hne
        have ha_lt1 : a < 1 := WithTop.coe_lt_coe.mp (by rwa [hA] at hleft_lt1)
        have hb : b' + 1 = a + b := WithTop.coe_injective (by
          have h1 := (h.2 hleft_lt1).2; rw [hB', hA, hB] at h1; simpa [WithTop.coe_add] using h1)
        have hNb := leftmostBNat_cast_eq s.hdim s.hspan s.f m s.hne hB
        have hNb' := leftmostBNat_cast_eq s'.hdim s'.hspan s'.f m s'.hne hB'
        have hfac : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hlt : leftmostBNat s'.hdim s'.hspan s'.f m < leftmostBNat s.hdim s.hspan s.f m :=
          Nat.cast_lt.mp (by rw [hNb', hNb]; nlinarith)
        omega
  | .pointUTranslate _ _ φ hloc z' w' hspan' hres_gen Q hQ_monic hq_irr hφu hφv hφz hv'_eq hf_eq
      hleft_lt1 hsub_Δ => by
      have _ : IsLocalHom φ := hloc
      have hdeg_le1 : (Q.map (residue s.ring)).natDegree ≤ 1 := by
        by_contra h2; push Not at h2
        have hlt := (pointBlowup_u_translate_prepared_leftmostB_le s.hdim s'.hdim s.hspan hspan'
          s'.hspan φ hres_gen hm hQ_monic hq_irr hφu hφv hφz hv'_eq s.hf_m s'.hf_m hf_eq s.hprep
          s.hreg s.hinit hleft_lt1 hsub_Δ).2.2.2.2 h2 |>.2
        omega
      have hdeg_pos : 1 ≤ (Q.map (residue s.ring)).natDegree :=
        Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hq_irr.not_isUnit
          ((Polynomial.eq_one_of_monic_natDegree_zero (hQ_monic.map (residue s.ring)) h0) ▸
            isUnit_one)
      have hdeg1 : (Q.map (residue s.ring)).natDegree = 1 := le_antisymm hdeg_le1 hdeg_pos
      have hQ_eq := monic_eq_X_add_C_of_map_natDegree_eq_one hQ_monic hdeg1
      have hv'_simp : s'.v = w' + φ (Q.coeff 0) := by
        rw [hv'_eq, hQ_eq]; simp
      have hφv' : φ s.v = s'.u * (s'.v - φ (Q.coeff 0)) := by
        rw [hφv, hv'_simp, add_sub_cancel_right]
      have hsurj : Function.Surjective (@ResidueField.map s.ring s'.ring _ _ _ _ φ hloc) := by
        intro y
        obtain ⟨h, hy⟩ := hres_gen y
        have hw'_res : residue s'.ring w' =
            -ResidueField.map φ (residue s.ring (Q.coeff 0)) := by
          have hv'0 : residue s'.ring s'.v = 0 :=
            (residue_eq_zero_iff _).mpr (s'.hspan ▸ Ideal.subset_span (by simp))
          rw [hv'_simp, map_add, ← ResidueField.map_residue φ] at hv'0
          exact eq_neg_of_add_eq_zero_left hv'0
        refine ⟨h.eval (-residue s.ring (Q.coeff 0)), ?_⟩
        rw [← hy, hw'_res, Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, map_neg]
        simp
      exact TailStep.pointTrans φ hloc hsurj z' hspan' (Q.coeff 0) hφu hφv' hφz hf_eq

/-- Step 1 of stalling-tail elimination: construct the formal power-series shifted coordinate
`V k` in `(S k).ring` transforming by `V k ↦ V (k + 1)` on `curveU` steps and `V k ↦ u' * V (k + 1)`
on `pointTrans` steps, with `V k - (S k).v ∈ Ideal.span {(S k).u}`. -/
private lemma exists_formal_shift_tail_v {m : ℕ} {hm1 : 1 ≤ m}
    (S : ℕ → PreparedPolyhedronState.{u} m)
    [IsAdicComplete (maximalIdeal (S 0).ring) (S 0).ring]
    (ts : ∀ k, TailStep hm1 (S k) (S (k + 1)))
    (hinf_pt_ts : ∀ K : ℕ, ∃ k ≥ K, (ts k).isPoint = true) :
    ∃ V : ∀ k, (S k).ring,
      (∀ k, ∃ w : (S k).ring, V k = (S k).v + (S k).u * w) ∧
      (∀ k, (ts k).isPoint = false → (ts k).hom (V k) = V (k + 1)) ∧
      (∀ k, (ts k).isPoint = true → (ts k).hom (V k) = (S (k + 1)).u * V (k + 1)) := by
  classical
  let Φ : ∀ k, (S 0).ring →+* (S k).ring :=
    Nat.rec (RingHom.id _) fun k prev ↦ (ts k).hom.comp prev
  have hΦ_loc : ∀ k, IsLocalHom (Φ k) := fun k ↦ by
    induction k with
    | zero => change IsLocalHom (RingHom.id _); exact inferInstance
    | succ k ih =>
      have _ : IsLocalHom (Φ k) := ih
      have _ : IsLocalHom (ts k).hom := (ts k).isLocalHom
      exact inferInstance
  have hΦ_surj : ∀ k, Function.Surjective (@ResidueField.map _ _ _ _ _ _ (Φ k) (hΦ_loc k)) := by
    intro k
    induction k with
    | zero =>
      intro y
      refine ⟨y, ?_⟩
      obtain ⟨r, rfl⟩ := residue_surjective y
      rw [ResidueField.map_residue]; rfl
    | succ k ih =>
      intro y
      obtain ⟨y₁, rfl⟩ := (ts k).surj y
      obtain ⟨y₀, rfl⟩ := ih y₁
      refine ⟨y₀, ?_⟩
      obtain ⟨r, rfl⟩ := residue_surjective y₀
      rw [@ResidueField.map_residue _ _ _ _ _ _ (Φ (k + 1)) (hΦ_loc (k + 1)),
        @ResidueField.map_residue _ _ _ _ _ _ (Φ k) (hΦ_loc k),
        @ResidueField.map_residue _ _ _ _ _ _ (ts k).hom (ts k).isLocalHom]
      rfl
  have hΦ_u : ∀ k, Φ k (S 0).u = (S k).u := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => change (ts k).hom (Φ k (S 0).u) = (S (k + 1)).u; rw [ih, (ts k).map_u]
  let e : ℕ → ℕ := Nat.rec 0 fun k prev ↦ if (ts k).isPoint then prev + 1 else prev
  have he_succ : ∀ k, e (k + 1) = if (ts k).isPoint then e k + 1 else e k := fun _ ↦ rfl
  have he_mono : ∀ {a b}, a ≤ b → e a ≤ e b := fun {a b} hab ↦ by
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have := ih (Nat.lt_succ_iff.mp hlt)
        rw [he_succ]; split_ifs <;> omega
  let StepTy (k : ℕ) := { p : (S 0).ring × (S k).ring //
      Φ k ((S 0).v + p.1) = (S k).u ^ e k * ((S k).v - (S k).u * p.2) }
  let stepNext : ∀ k (prev : StepTy k), { nxt : StepTy (k + 1) //
      (¬ (ts k).isPoint = true → nxt.1.1 = prev.1.1) ∧
      ((ts k).isPoint = true →
        ∃ α : (S 0).ring, nxt.1.1 = prev.1.1 + α * (S 0).u ^ (e k + 1)) } := fun k prev ↦ by
    rcases prev with ⟨⟨Sk, rk⟩, hinv⟩
    cases htk : ts k with
    | curveU φ hloc hsurj hφu hφv hφz _ _ =>
      have he_eq : e (k + 1) = e k := by simp [he_succ, htk, TailStep.isPoint]
      refine ⟨⟨(Sk, φ rk), ?_⟩, ⟨fun _ ↦ rfl, fun h ↦ by simp [TailStep.isPoint] at h⟩⟩
      change (ts k).hom (Φ k ((S 0).v + Sk)) =
        (S (k + 1)).u ^ e (k + 1) * ((S (k + 1)).v - (S (k + 1)).u * φ rk)
      rw [hinv, htk, he_eq]
      change φ ((S k).u ^ e k * ((S k).v - (S k).u * rk)) = _
      rw [map_mul, map_pow, map_sub, map_mul, hφu, hφv]
    | pointTrans φ hloc hsurj z' hspan' c₀ hφu hφv hφz _ =>
      have _ : IsLocalHom (Φ k) := hΦ_loc k
      have _ : IsLocalHom φ := hloc
      have he_eq : e (k + 1) = e k + 1 := by simp [he_succ, htk, TailStep.isPoint]
      let α_res := (hΦ_surj k (residue (S k).ring (c₀ + rk))).choose
      have hα_res : ResidueField.map (Φ k) α_res = residue (S k).ring (c₀ + rk) :=
        (hΦ_surj k (residue (S k).ring (c₀ + rk))).choose_spec
      let αk : (S 0).ring := residueSection (S 0).ring α_res
      have hdiff_m : (c₀ + rk) - Φ k αk ∈ maximalIdeal (S k).ring := by
        rw [← residue_eq_zero_iff, map_sub, ← ResidueField.map_residue (Φ k),
          show residue (S 0).ring αk = α_res from residue_residueSection _, hα_res, sub_self]
      have hφ_m_le : (maximalIdeal (S k).ring).map φ ≤
          Ideal.span ({(S (k + 1)).u} : Set _) := by
        rw [← (S k).hspan, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨t, (rfl | rfl | rfl), rfl⟩
        · rw [hφu]; exact Ideal.subset_span rfl
        · rw [hφv]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        · rw [hφz]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hφ_diff : φ ((c₀ + rk) - Φ k αk) ∈ Ideal.span ({(S (k + 1)).u} : Set _) :=
        hφ_m_le (Ideal.mem_map_of_mem φ hdiff_m)
      let rk' := (Ideal.mem_span_singleton.mp hφ_diff).choose
      have hrk' : φ ((c₀ + rk) - Φ k αk) = (S (k + 1)).u * rk' :=
        (Ideal.mem_span_singleton.mp hφ_diff).choose_spec
      refine ⟨⟨(Sk + αk * (S 0).u ^ (e k + 1), rk'), ?_⟩,
        ⟨fun h ↦ absurd (by simp [TailStep.isPoint]) h, fun _ ↦ ⟨αk, rfl⟩⟩⟩
      change (ts k).hom (Φ k ((S 0).v + (Sk + αk * (S 0).u ^ (e k + 1)))) =
        (S (k + 1)).u ^ e (k + 1) * ((S (k + 1)).v - (S (k + 1)).u * rk')
      rw [← add_assoc, map_add, hinv, map_mul, map_pow, hΦ_u k, htk, he_eq]
      change φ ((S k).u ^ e k * ((S k).v - (S k).u * rk) +
          Φ k αk * (S k).u ^ (e k + 1)) = _
      have hcalc : φ ((S k).u ^ e k * ((S k).v - (S k).u * rk) +
          Φ k αk * (S k).u ^ (e k + 1)) =
          (S (k + 1)).u ^ (e k + 1) * ((S (k + 1)).v - φ ((c₀ + rk) - Φ k αk)) := by
        rw [map_add, map_mul, map_pow, map_sub, map_mul, map_mul, map_pow, hφu, hφv,
          map_sub, map_add, pow_succ]
        ring
      rw [hcalc, hrk']
  let stepData : ∀ k, StepTy k := Nat.rec ⟨(0, 0), by simp [Φ, e]⟩ fun k prev ↦ (stepNext k prev).1
  let Sk : ℕ → (S 0).ring := fun k ↦ (stepData k).1.1
  let rk : ∀ k, (S k).ring := fun k ↦ (stepData k).1.2
  have hex_at : ∀ n : ℕ, ∃ k : ℕ, e k = n ∧ (ts k).isPoint = true := fun n ↦ by
    induction n with
    | zero =>
      have hne : ∃ k, (ts k).isPoint = true := by
        obtain ⟨k, _, hk⟩ := hinf_pt_ts 0; exact ⟨k, hk⟩
      let k₀ := Nat.find hne
      have hk₀ : (ts k₀).isPoint = true := Nat.find_spec hne
      have he0 : ∀ j ≤ k₀, e j = 0 := fun j hj ↦ by
        induction j with
        | zero => rfl
        | succ j ih =>
          have hnot : ¬ (ts j).isPoint = true := Nat.find_min hne (by omega)
          rw [he_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]; exact ih (by omega)
      exact ⟨k₀, he0 k₀ le_rfl, hk₀⟩
    | succ n ih =>
      obtain ⟨k₁, he₁, hk₁⟩ := ih
      have hne : ∃ k, k₁ < k ∧ (ts k).isPoint = true := by
        obtain ⟨k, hk_ge, hk⟩ := hinf_pt_ts (k₁ + 1); exact ⟨k, by omega, hk⟩
      let k₂ := Nat.find hne
      have hk₂ : k₁ < k₂ ∧ (ts k₂).isPoint = true := Nat.find_spec hne
      have he_eq : ∀ j, k₁ + 1 ≤ j → j ≤ k₂ → e j = n + 1 := fun j h1 h2 ↦ by
        induction j with
        | zero => omega
        | succ j ihj =>
          rcases eq_or_lt_of_le
              (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt h1 (Nat.lt_succ_self _))) with
            h0 | hlt
          · have hj : j = k₁ := by omega
            subst hj; simp only [he_succ, hk₁, ↓reduceIte, he₁]
          · have hnot : ¬ (k₁ < j ∧ (ts j).isPoint = true) := Nat.find_min hne (by omega)
            have hnot_pt : ¬ (ts j).isPoint = true := fun hp ↦ hnot ⟨by omega, hp⟩
            rw [he_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_pt)]
            exact ihj (by omega) (by omega)
      exact ⟨k₂, he_eq k₂ (by omega) le_rfl, hk₂.2⟩
  have hstep_diff : ∀ k : ℕ,
      (¬ (ts k).isPoint = true → Sk (k + 1) = Sk k) ∧
      ((ts k).isPoint = true →
        ∃ α : (S 0).ring, Sk (k + 1) = Sk k + α * (S 0).u ^ (e k + 1)) := fun k ↦
    (stepNext k (stepData k)).2
  let αSeq : ℕ → (S 0).ring := fun n ↦
    ((hstep_diff (hex_at n).choose).2 (hex_at n).choose_spec.2).choose
  have hαSeq_spec : ∀ n : ℕ,
      Sk ((hex_at n).choose + 1) = Sk (hex_at n).choose + αSeq n * (S 0).u ^ (n + 1) := fun n ↦ by
    have h1 : Sk ((hex_at n).choose + 1) =
        Sk (hex_at n).choose + αSeq n * (S 0).u ^ (e (hex_at n).choose + 1) :=
      ((hstep_diff (hex_at n).choose).2 (hex_at n).choose_spec.2).choose_spec
    rw [(hex_at n).choose_spec.1] at h1
    exact h1
  have hSk_sum : ∀ k : ℕ,
      Sk k = ∑ n ∈ Finset.range (e k), αSeq n * (S 0).u ^ (n + 1) := by
    intro k
    induction k with
    | zero => simp [Sk, stepData, e]
    | succ k ih =>
      by_cases hpt : (ts k).isPoint = true
      · have he1 : e (k + 1) = e k + 1 := by simp only [he_succ, hpt, ↓reduceIte]
        have hk_eq : k = (hex_at (e k)).choose := by
          let k' := (hex_at (e k)).choose
          have hk'_e : e k' = e k := (hex_at (e k)).choose_spec.1
          have hk'_pt : (ts k').isPoint = true := (hex_at (e k)).choose_spec.2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : e (k + 1) ≤ e k' := he_mono hlt
            rw [he1, hk'_e] at this; omega
          · have : e (k' + 1) ≤ e k := he_mono hgt
            simp only [he_succ, hk'_pt, ↓reduceIte, hk'_e] at this; omega
        rw [he1, Finset.sum_range_succ, ← ih]
        have hspec := hαSeq_spec (e k)
        rwa [← hk_eq] at hspec
      · have he0 : e (k + 1) = e k := by
          rw [he_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hpt)]
        rw [he0, ← ih]
        exact (hstep_diff k).1 hpt
  have hu0_m : (S 0).u ∈ maximalIdeal (S 0).ring := (S 0).hspan ▸ Ideal.subset_span (by simp)
  obtain ⟨L_ser, hL_spec⟩ := exists_cauchy_power_series hu0_m αSeq
  let V₀ : (S 0).ring := (S 0).v + L_ser
  let tail : ℕ → (S 0).ring := fun k ↦ (hL_spec (e k)).choose
  have hV₀_eq : ∀ k : ℕ,
      V₀ = (S 0).v + Sk k + (S 0).u ^ (e k + 1) * tail k := fun k ↦ by
    have h1 : L_ser = ∑ j ∈ Finset.range (e k), αSeq j * (S 0).u ^ (j + 1) +
        (S 0).u ^ (e k + 1) * tail k := (hL_spec (e k)).choose_spec
    rw [← hSk_sum k] at h1
    dsimp only [V₀]; rw [h1, add_assoc]
  let V : ∀ k, (S k).ring := fun k ↦
    (S k).v - (S k).u * rk k + (S k).u * Φ k (tail k)
  have hΦ_V₀ : ∀ k, Φ k V₀ = (S k).u ^ e k * V k := fun k ↦ by
    rw [hV₀_eq k, map_add, (stepData k).2, map_mul, map_pow, hΦ_u k, pow_succ]
    dsimp only [V, rk]; ring
  have hu_ne0 : ∀ k, (S k).u ≠ 0 := fun k ↦ by
    have hsp_rot : Ideal.span ({(S k).v, (S k).z, (S k).u} : Set (S k).ring) =
        maximalIdeal (S k).ring := by
      rw [← (S k).hspan]; congr 1; ext t; simp; tauto
    exact (prime_param_of_span_eq_maximalIdeal (S k).hdim hsp_rot).ne_zero
  refine ⟨V, fun k ↦ ⟨Φ k (tail k) - rk k, by dsimp only [V]; ring⟩, fun k hno ↦ ?_, fun k hpt ↦ ?_⟩
  · have he_eq : e (k + 1) = e k := by rw [he_succ, hno]; rfl
    apply mul_left_cancel₀ (pow_ne_zero (e k) (hu_ne0 (k + 1)))
    have h1 := hΦ_V₀ (k + 1)
    change (ts k).hom (Φ k V₀) = (S (k + 1)).u ^ e (k + 1) * V (k + 1) at h1
    rw [hΦ_V₀ k, map_mul, map_pow, (ts k).map_u, he_eq] at h1
    exact h1
  · have he_eq : e (k + 1) = e k + 1 := by simp only [he_succ, hpt, ↓reduceIte]
    apply mul_left_cancel₀ (pow_ne_zero (e k) (hu_ne0 (k + 1)))
    have h1 := hΦ_V₀ (k + 1)
    change (ts k).hom (Φ k V₀) = (S (k + 1)).u ^ e (k + 1) * V (k + 1) at h1
    rw [hΦ_V₀ k, map_mul, map_pow, (ts k).map_u, he_eq, pow_succ, mul_assoc] at h1
    exact h1

private lemma finrank_directrix_C_mul_X2_pow {k : Type*} [Field k] {c : k} (hc : c ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank k (directrix (C c * (X (2 : Fin 3) : MvPolynomial (Fin 3) k) ^ m)) = 1 := by
  let W : Submodule k (Fin 3 → k) := Submodule.span k ({![(0 : k), 0, 1]} : Set (Fin 3 → k))
  have hle : directrix (C c * (X (2 : Fin 3) : MvPolynomial (Fin 3) k) ^ m) ≤ W := by
    rw [← mem_adjoin_linForm_iff]
    let A := Algebra.adjoin k (lipLinF '' (W : Set (Fin 3 → k)))
    have hX2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) k) ∈ A := by
      have hlin : lipLinF ![(0 : k), 0, 1] = X (2 : Fin 3) := by
        change ∑ i : Fin 3, C (![(0 : k), 0, 1] i) * X i = X (2 : Fin 3)
        simp [Fin.sum_univ_three]
      rw [← hlin]
      exact Algebra.subset_adjoin ⟨![(0 : k), 0, 1], Submodule.subset_span rfl, rfl⟩
    have hC : C c ∈ A := by rw [← algebraMap_eq]; exact A.algebraMap_mem c
    exact A.mul_mem hC (A.pow_mem hX2 m)
  have hfinW : Module.finrank k W = 1 := by
    rw [finrank_span_singleton]
    intro h; have := congrFun h 2; simp at this
  have hfin_le : Module.finrank k
      (directrix (C c * (X (2 : Fin 3) : MvPolynomial (Fin 3) k) ^ m)) ≤ 1 :=
    (Submodule.finrank_mono hle).trans_eq hfinW
  have hne_bot : directrix (C c * (X (2 : Fin 3) : MvPolynomial (Fin 3) k) ^ m) ≠ ⊥ := by
    intro hbot
    have hmem := (mem_adjoin_linForm_iff (C c * (X (2 : Fin 3) : MvPolynomial (Fin 3) k) ^ m)
      (⊥ : Submodule k (Fin 3 → k))).mpr (hbot ▸ le_rfl)
    have hle_bot : Algebra.adjoin k (lipLinF '' ((⊥ : Submodule k (Fin 3 → k)) : Set _)) ≤
        (⊥ : Subalgebra k (MvPolynomial (Fin 3) k)) := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨L, hL, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot] at hL
      have h0 : lipLinF L = 0 := by
        change ∑ i : Fin 3, C (L i) * X i = 0; simp [hL]
      rw [h0]; exact Subalgebra.zero_mem _
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hle_bot hmem)
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 3) k ↦ p.coeff (Finsupp.single 2 m)) ha
    have hne0 : (Finsupp.single (2 : Fin 3) m) ≠ 0 := by
      intro h; have := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 2) h; simp at this; omega
    simp only [algebraMap_eq, coeff_C, hne0.symm, ↓reduceIte, C_mul_X_pow_eq_monomial,
      coeff_monomial] at hcoeff
    exact hc hcoeff.symm
  have hfin_ne0 : Module.finrank k
      (directrix (C c * (X (2 : Fin 3) : MvPolynomial (Fin 3) k) ^ m)) ≠ 0 :=
    fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)
  omega

/-- Step 2 of stalling-tail elimination: given the formal shift `V k` along `S`, re-prepare `z`
along `(u_k, V_k)` to build an infinite `PermissiblePolyhedronStep` chain (`curveU` + `pointU`
only), contradicting `no_infinite_permissible_polyhedron_chain`. -/
private lemma no_infinite_shifted_tail_chain {m : ℕ} (hm : 2 ≤ m)
    (S : ℕ → PreparedPolyhedronState.{u} m)
    [∀ k, IsAdicComplete (maximalIdeal (S k).ring) (S k).ring]
    (hc0 : ∀ k, (S k).initCoeff ≠ 0)
    (hpow : ∀ k (w : (S k).ring), Prime w → ¬ w ^ m ∣ (S k).f)
    (ts : ∀ k, TailStep (by omega : 1 ≤ m) (S k) (S (k + 1)))
    (V : ∀ k, (S k).ring)
    (hV_shift : ∀ k, ∃ w : (S k).ring, V k = (S k).v + (S k).u * w)
    (hV_map_curve : ∀ k, (ts k).isPoint = false → (ts k).hom (V k) = V (k + 1))
    (hV_map_point : ∀ k, (ts k).isPoint = true → (ts k).hom (V k) = (S (k + 1)).u * V (k + 1))
    (hnoCurve_ts : ∀ k, (ts k).isPoint = true →
      ∀ (q : Ideal (S k).ring) [q.IsPrime], q.height = 2 → (S k).f ∉ q ^ m) :
    False := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hspanV_of : ∀ k (z₀ : (S k).ring),
      Ideal.span ({(S k).u, (S k).v, z₀} : Set (S k).ring) = maximalIdeal (S k).ring →
      Ideal.span ({(S k).u, V k, z₀} : Set (S k).ring) = maximalIdeal (S k).ring := by
    intro k z₀ hsp
    obtain ⟨w, hw⟩ := hV_shift k
    rw [← hsp]; apply le_antisymm <;> rw [Ideal.span_le]
    · rintro x (rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · rw [hw]
        exact add_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
    · rintro x (rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · have : (S k).v = V k - (S k).u * w := by rw [hw]; ring
        rw [this]
        exact sub_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
  have hspanV : ∀ k, Ideal.span ({(S k).u, V k, (S k).z} : Set (S k).ring) =
      maximalIdeal (S k).ring := fun k ↦ hspanV_of k (S k).z (S k).hspan
  let PState (k : ℕ) := { p : (S k).ring × (ResidueField (S k).ring) //
    ∃ (hsp : Ideal.span ({(S k).u, V k, p.1} : Set (S k).ring) = maximalIdeal (S k).ring),
      p.2 ≠ 0 ∧
      initialForm (S k).hdim hsp m (S k).hf_m = C p.2 * X 2 ^ m ∧
      IsHironakaPrepared (S k).hdim hsp (S k).f m ∧
      (polyhedronPoints (S k).hdim hsp (S k).f m).Nonempty }
  have hbase_ex : Nonempty (PState 0) := by
    have hinitV0 := initialForm_eq_of_v_replace (S 0).hdim (S 0).hspan (hspanV 0) (S 0).hf_m
      (S 0).hinit
    have h1lt := one_lt_deltaInv_of_initialForm_X2 (S 0).hdim (hspanV 0) (S 0).hf_m hinitV0
    obtain ⟨Z₀, hspZ₀, _, _, _, _, hδ_ne, hprep₀, hsq₀⟩ :=
      exists_hironakaPrepared (S 0).hdim (hspanV 0) hm (S 0).hf_m (hpow 0)
        (N₀ := 0) (fun _ _ ↦ Nat.zero_le _)
    have hinitZ₀ := initialForm_eq_of_z_sub_mem_sq (S 0).hdim (hspanV 0) hspZ₀ (S 0).hf_m
      hinitV0 (hsq₀ h1lt)
    exact ⟨⟨(Z₀, (S 0).initCoeff), hspZ₀, hc0 0, hinitZ₀, hprep₀,
      nonempty_polyhedronPoints_of_deltaInv_ne_top (S 0).hdim hspZ₀ hδ_ne⟩⟩
  let hbase : PState 0 := Classical.choice hbase_ex
  let mkPS : ∀ j, PState j → PolyhedronState.{u} m := fun j q ↦
    { ring := (S j).ring, hdim := (S j).hdim, u := (S j).u, v := V j, z := q.1.1,
      hspan := q.2.choose, f := (S j).f, hf_m := (S j).hf_m,
      hreg := taylorCoeff_zpow_ne_zero_of_initialForm (S j).hdim q.2.choose (S j).hf_m
        q.2.choose_spec.1 q.2.choose_spec.2.1,
      hprep := q.2.choose_spec.2.2.1, hne := q.2.choose_spec.2.2.2 }
  have hstep_rec : ∀ (k : ℕ) (st : PState k),
      ∃ (st' : PState (k + 1)), PermissiblePolyhedronStep hm1 (mkPS k st) (mkPS (k + 1) st') := by
    intro k st
    obtain ⟨hspZ, hcZ, hinitZ, hprepZ, hneZ⟩ := st.2
    have hinitVk := initialForm_eq_of_v_replace (S k).hdim (S k).hspan (hspanV k) (S k).hf_m
      (S k).hinit
    have hZk_m : st.1.1 ∈ Ideal.span ({(S k).u, V k, (S k).z} : Set (S k).ring) :=
      (le_of_eq (hspZ.trans (hspanV k).symm)) (Ideal.subset_span (by simp))
    obtain ⟨α, β, γ, hZk_eq⟩ := mem_span_triple_iff.mp hZk_m
    obtain ⟨hα_m, _, hγ_u⟩ := coeff_mem_maximalIdeal_of_same_X2_initialForm (S k).hdim
      hspZ (hspanV k) hm1 (S k).hf_m hcZ (hc0 k) hinitZ hinitVk hZk_eq.symm
    cases htk : ts k with
    | curveU φ hloc hsurj hφu hφv hφz hperm hf_eq =>
      have _ : IsLocalHom φ := hloc
      have hV_eq : φ (V k) = V (k + 1) := by
        simpa [htk, TailStep.hom] using hV_map_curve k (by simp [htk, TailStep.isPoint])
      have huz_eq : Ideal.span ({(S k).u, (S k).z} : Set (S k).ring) =
          Ideal.span ({(S k).u, st.1.1} : Set (S k).ring) :=
        span_uz_eq_of_isHironakaPrepared_mem_pow (S k).hdim hspZ (hspanV k) hm1 (S k).hf_m
          hcZ hinitZ hprepZ hperm
      have hZk_in : st.1.1 ∈ Ideal.span ({(S k).u, (S k).z} : Set (S k).ring) :=
        huz_eq.symm ▸ Ideal.subset_span (by simp)
      obtain ⟨α', γ', hZk_uz⟩ := Ideal.mem_span_pair.mp hZk_in
      obtain ⟨hα'_m, -, hγ'_u⟩ := coeff_mem_maximalIdeal_of_same_X2_initialForm (S k).hdim
        hspZ (hspanV k) hm1 (S k).hf_m hcZ (hc0 k) hinitZ hinitVk
        (by rw [← hZk_uz]; ring : st.1.1 = α' * (S k).u + 0 * V k + γ' * (S k).z)
      let Z' : (S (k + 1)).ring := φ α' + φ γ' * (S (k + 1)).z
      have hφZ : φ st.1.1 = (S (k + 1)).u * Z' := by
        rw [← hZk_uz, map_add, map_mul, map_mul, hφu, hφz]; dsimp only [Z']; ring
      have hα'_in : φ α' ∈ Ideal.span ({(S (k + 1)).u, V (k + 1)} : Set _) := by
        rw [← hspanV k] at hα'_m
        obtain ⟨r₁, r₂, r₃, hr⟩ := mem_span_triple_iff.mp hα'_m
        rw [← hr, map_add, map_add, map_mul, map_mul, map_mul, hφu, hV_eq, hφz]
        refine add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))) ?_
        rw [show φ r₃ * ((S (k + 1)).u * (S (k + 1)).z) =
          (φ r₃ * (S (k + 1)).z) * (S (k + 1)).u by ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have hspZ' : Ideal.span ({(S (k + 1)).u, V (k + 1), Z'} : Set _) =
          maximalIdeal (S (k + 1)).ring := by
        rw [← hspanV (k + 1)]; apply le_antisymm <;> rw [Ideal.span_le]
        · rintro x (rfl | rfl | rfl)
          · exact Ideal.subset_span (by simp)
          · exact Ideal.subset_span (by simp)
          · dsimp only [Z']
            exact add_mem
              (Ideal.span_mono (by intro t ht; rcases ht with rfl | rfl <;> simp) hα'_in)
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        · rintro x (rfl | rfl | rfl)
          · exact Ideal.subset_span (by simp)
          · exact Ideal.subset_span (by simp)
          · have hγ'u : IsUnit (φ γ') := hγ'_u.map φ
            have : (S (k + 1)).z = ↑hγ'u.unit⁻¹ * (Z' - φ α') := by
              dsimp only [Z']
              rw [add_sub_cancel_left, ← mul_assoc, Units.inv_mul_of_eq hγ'u.unit_spec, one_mul]
            rw [this]
            exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span (by simp))
              (Ideal.span_mono (by intro t ht; rcases ht with rfl | rfl <;> simp) hα'_in))
      have hpermZ : (S k).f ∈ Ideal.span ({(S k).u, st.1.1} : Set (S k).ring) ^ m :=
        huz_eq ▸ hperm
      have hprepZ' := curveBlowup_u_isHironakaPrepared (S k).hdim (S (k + 1)).hdim hspZ hspZ' φ
        hsurj hφu hV_eq hφZ hpermZ hf_eq hprepZ
      have hneZ' := curveBlowup_u_nonempty_polyhedronPoints (S k).hdim (S (k + 1)).hdim hspZ hspZ' φ
        hφu hV_eq hφZ hpermZ hf_eq hneZ
      have hregZ := taylorCoeff_zpow_ne_zero_of_initialForm (S k).hdim hspZ (S k).hf_m hcZ hinitZ
      have hregZ' : taylorCoeff (S (k + 1)).hdim hspZ' (S (k + 1)).f (Finsupp.single 2 m) ≠ 0 :=
        curveBlowup_u_taylorCoeff_zpow_ne_zero (S k).hdim (S (k + 1)).hdim hspZ hspZ' φ
          hφu hV_eq hφZ hpermZ (S (k + 1)).hf_m hf_eq hregZ
      have hdir1' : Module.finrank (ResidueField (S (k + 1)).ring)
          (directrix (initialForm (S (k + 1)).hdim hspZ' m (S (k + 1)).hf_m)) = 1 := by
        rw [finrank_directrix_initialForm_eq_of_span_eq (S (k + 1)).hdim hspZ' (S (k + 1)).hspan
          (S (k + 1)).hf_m, (S (k + 1)).hinit]
        exact finrank_directrix_C_mul_X2_pow (hc0 (k + 1)) hm1
      obtain ⟨c', hc', hinitZ'⟩ := initialForm_eq_X2_of_finrank_one_of_not_diagSolv
        (S (k + 1)).hdim hspZ' hm1 (S (k + 1)).hf_m hregZ' hdir1' hprepZ'.1
      let st' : PState (k + 1) := ⟨(Z', c'), hspZ', hc', hinitZ', hprepZ', hneZ'⟩
      refine ⟨st', ?_⟩
      exact PermissiblePolyhedronStep.curveU _ _ φ hsurj hφu hV_eq hφZ hpermZ hf_eq
    | pointTrans φ hloc hsurj z' hspan' c₀ hφu hφv hφz hf_eq =>
      have _ : IsLocalHom φ := hloc
      have hV_eq : φ (V k) = (S (k + 1)).u * V (k + 1) := by
        simpa [htk, TailStep.hom] using hV_map_point k (by simp [htk, TailStep.isPoint])
      have hφ_m_le : (maximalIdeal (S k).ring).map φ ≤
          Ideal.span ({(S (k + 1)).u} : Set _) := by
        rw [← (S k).hspan, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨t, (rfl | rfl | rfl), rfl⟩
        · rw [hφu]; exact Ideal.subset_span rfl
        · rw [hφv]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        · rw [hφz]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      obtain ⟨α₁, hα₁⟩ := Ideal.mem_span_singleton.mp (hφ_m_le (Ideal.mem_map_of_mem φ hα_m))
      let Z' : (S (k + 1)).ring := (S (k + 1)).u * α₁ + φ β * V (k + 1) + φ γ * z'
      have hφZ : φ st.1.1 = (S (k + 1)).u * Z' := by
        rw [← hZk_eq, map_add, map_add, map_mul, map_mul, map_mul, hφu, hV_eq, hφz, hα₁]
        dsimp only [Z']; ring
      have hspanV' : Ideal.span ({(S (k + 1)).u, V (k + 1), z'} : Set _) =
          maximalIdeal (S (k + 1)).ring := hspanV_of (k + 1) z' hspan'
      have hspZ' : Ideal.span ({(S (k + 1)).u, V (k + 1), Z'} : Set _) =
          maximalIdeal (S (k + 1)).ring := by
        rw [← hspanV']; apply le_antisymm <;> rw [Ideal.span_le]
        · rintro x (hx | hx | hx)
          · rw [hx]; exact Ideal.subset_span (by simp)
          · rw [hx]; exact Ideal.subset_span (by simp)
          · rw [Set.mem_singleton_iff] at hx; rw [hx]; dsimp only [Z']
            exact add_mem (add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        · rintro x (hx | hx | hx)
          · rw [hx]; exact Ideal.subset_span (by simp)
          · rw [hx]; exact Ideal.subset_span (by simp)
          · rw [Set.mem_singleton_iff] at hx; rw [hx]
            have hγu : IsUnit (φ γ) := hγ_u.map φ
            have : z' = ↑hγu.unit⁻¹ * (Z' - (S (k + 1)).u * α₁ - φ β * V (k + 1)) := by
              dsimp only [Z']
              rw [show (S (k + 1)).u * α₁ + φ β * V (k + 1) + φ γ * z' -
                (S (k + 1)).u * α₁ - φ β * V (k + 1) = φ γ * z' by ring,
                ← mul_assoc, Units.inv_mul_of_eq hγu.unit_spec, one_mul]
            rw [this]
            exact Ideal.mul_mem_left _ _ (sub_mem (sub_mem (Ideal.subset_span (by simp))
              (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      obtain ⟨Z'', hspZ'', _, _, hsub_Δ, _, hδ_ne, hprep'', _⟩ :=
        exists_hironakaPrepared (S (k + 1)).hdim hspZ' hm (S (k + 1)).hf_m (hpow (k + 1))
          (N₀ := 0) (fun _ _ ↦ Nat.zero_le _)
      have hne'' := nonempty_polyhedronPoints_of_deltaInv_ne_top (S (k + 1)).hdim hspZ'' hδ_ne
      have hregZ' : taylorCoeff (S (k + 1)).hdim hspZ' (S (k + 1)).f (Finsupp.single 2 m) ≠ 0 :=
        translate_taylorCoeff_zpow_ne_zero (S k).hdim (S (k + 1)).hdim hspZ hspZ' φ
          hφu hV_eq hφZ (S k).hf_m (S (k + 1)).hf_m hf_eq hcZ hinitZ
      have hregZ'' :
          taylorCoeff (S (k + 1)).hdim hspZ'' (S (k + 1)).f (Finsupp.single 2 m) ≠ 0 :=
        taylorCoeff_zpow_ne_zero_of_param_change (S (k + 1)).hdim hspZ' hspZ''
          (S (k + 1)).hf_m hregZ'
      have hdir1' : Module.finrank (ResidueField (S (k + 1)).ring)
          (directrix (initialForm (S (k + 1)).hdim hspZ'' m (S (k + 1)).hf_m)) = 1 := by
        rw [finrank_directrix_initialForm_eq_of_span_eq (S (k + 1)).hdim hspZ'' (S (k + 1)).hspan
          (S (k + 1)).hf_m, (S (k + 1)).hinit]
        exact finrank_directrix_C_mul_X2_pow (hc0 (k + 1)) hm1
      obtain ⟨c', hc', hinitZ''⟩ := initialForm_eq_X2_of_finrank_one_of_not_diagSolv
        (S (k + 1)).hdim hspZ'' hm1 (S (k + 1)).hf_m hregZ'' hdir1' hprep''.1
      have hbot_lt1 : bottomB (S k).hdim hspZ (S k).f m < 1 := by
        obtain ⟨hprime_vz, hht_vz⟩ := isPrime_and_height_span_pair (S k).hdim hspZ
        have _ : (Ideal.span ({V k, st.1.1} : Set (S k).ring)).IsPrime := hprime_vz
        have hnot_mem : (S k).f ∉ Ideal.span ({V k, st.1.1} : Set (S k).ring) ^ m :=
          hnoCurve_ts k (by simp [htk, TailStep.isPoint]) _ hht_vz
        exact bottomB_lt_one_of_notMem_span_pow (S k).hdim hspZ hnot_mem
      let st' : PState (k + 1) := ⟨(Z'', c'), hspZ'', hc', hinitZ'', hprep'', hne''⟩
      refine ⟨st', ?_⟩
      exact PermissiblePolyhedronStep.pointU _ _ φ hsurj Z' hspZ' hφu hV_eq hφZ hf_eq
        hbot_lt1 hsub_Δ
  let chain : ∀ k, PState k := Nat.rec hbase fun k prev ↦ (hstep_rec k prev).choose
  exact no_infinite_permissible_polyhedron_chain hm1 (fun k ↦ mkPS k (chain k)) fun k ↦
    (hstep_rec k (chain k)).choose_spec

/-- **Elimination of Stalling Degree-1 Tails in Complete `FullPolyhedronStep` Chains**:
no infinite sequence of complete `PreparedPolyhedronState m` (`2 ≤ m`) linked by
`FullPolyhedronStep` transitions can exist when point steps occur infinitely often, no prime
`m`-th power divides `(seq k).f`, and no height-2 prime `q` satisfies `(seq k).f ∈ q^m` at point
steps. -/
theorem no_infinite_fullPolyhedron_chain {m : ℕ} (hm : 2 ≤ m)
    (seq : ℕ → PreparedPolyhedronState.{u} m)
    [∀ k, IsAdicComplete (maximalIdeal (seq k).ring) (seq k).ring]
    (hc0 : ∀ k, (seq k).initCoeff ≠ 0)
    (hpow : ∀ k (w : (seq k).ring), Prime w → ¬ w ^ m ∣ (seq k).f)
    (hsteps : ∀ k : ℕ, FullPolyhedronStep (by omega : 1 ≤ m) (seq k) (seq (k + 1)))
    (hinf_pt : ∀ N : ℕ, ∃ k ≥ N, (hsteps k).isPoint)
    (hnoCurve_pt : ∀ k : ℕ, (hsteps k).isPoint →
      ∀ (q : Ideal (seq k).ring) [q.IsPrime], q.height = 2 → (seq k).f ∉ q ^ m) :
    False := by
  classical
  have hm1 : 1 ≤ m := by omega
  obtain ⟨N, hconst, _⟩ := fullPolyhedronChain_eventually_stalling_deg_one hm1 seq hsteps
  let S : ℕ → PreparedPolyhedronState.{u} m := fun k ↦ seq (N + k)
  let _ : ∀ k, IsAdicComplete (maximalIdeal (S k).ring) (S k).ring := fun k ↦ inferInstance
  let ts : ∀ k, TailStep hm1 (S k) (S (k + 1)) := fun k ↦
    tailStepOfConstLeftmostB (hsteps (N + k)) (hconst (N + k) (Nat.le_add_right N k))
  have hgen_pt_mp : ∀ {s s' : PreparedPolyhedronState.{u} m} (h : FullPolyhedronStep hm1 s s')
      (hc : leftmostBNat s'.hdim s'.hspan s'.f m = leftmostBNat s.hdim s.hspan s.f m),
      h.isPoint → (tailStepOfConstLeftmostB h hc).isPoint = true := by
    intro s s' h hc hpt
    cases h with
    | curveU => exact False.elim hpt
    | curveV => exact False.elim hpt
    | pointU => rfl
    | pointV φ hloc hsurj z' hspan' hφu hφv hφz hf_eq hleft_lt1 hsub_Δ =>
      exfalso
      have _ : IsLocalHom φ := hloc
      have h1 := pointBlowup_v_prepared_drop s.hdim s'.hdim s.hspan hspan' s'.hspan φ hsurj hm1
        hφu hφv hφz s.hf_m s'.hf_m hf_eq s.hprep s.hreg hsub_Δ
      obtain ⟨a, b, _, _, hA, hB, _, _, _⟩ := exists_leftmostVertex s.hdim s.hspan s.f m s.hne
      obtain ⟨a', b', _, _, _, hB', _, _, _⟩ :=
        exists_leftmostVertex s'.hdim s'.hspan s'.f m s'.hne
      have ha_lt1 : a < 1 := WithTop.coe_lt_coe.mp (by rwa [hA] at hleft_lt1)
      have hb : b' + 1 = a + b := WithTop.coe_injective (by
        have h2 := (h1.2 hleft_lt1).2; rw [hB', hA, hB] at h2; simpa [WithTop.coe_add] using h2)
      have hNb := leftmostBNat_cast_eq s.hdim s.hspan s.f m s.hne hB
      have hNb' := leftmostBNat_cast_eq s'.hdim s'.hspan s'.f m s'.hne hB'
      have hfac : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hlt : leftmostBNat s'.hdim s'.hspan s'.f m < leftmostBNat s.hdim s.hspan s.f m :=
        Nat.cast_lt.mp (by rw [hNb', hNb]; nlinarith)
      omega
    | pointUTranslate => rfl
  have hgen_pt_mpr : ∀ {s s' : PreparedPolyhedronState.{u} m} (h : FullPolyhedronStep hm1 s s')
      (hc : leftmostBNat s'.hdim s'.hspan s'.f m = leftmostBNat s.hdim s.hspan s.f m),
      (tailStepOfConstLeftmostB h hc).isPoint = true → h.isPoint := by
    intro s s' h hc hpt
    cases h with
    | curveU => exact Bool.false_ne_true hpt
    | curveV φ hloc hsurj hφu hφv hφz hperm hf_eq =>
      have _ : IsLocalHom φ := hloc
      have h1 := curveBlowup_v_leftmostVertex s.hdim s'.hdim s.hspan s'.hspan φ
        hφu hφv hφz hperm hf_eq
      obtain ⟨a, b, _, _, _, hB, _, _, _⟩ := exists_leftmostVertex s.hdim s.hspan s.f m s.hne
      obtain ⟨a', b', _, _, _, hB', _, _, _⟩ :=
        exists_leftmostVertex s'.hdim s'.hspan s'.f m s'.hne
      have hb : b' + 1 = b := WithTop.coe_injective (by
        have h2 := h1.2.1; rw [hB', hB] at h2; simpa [WithTop.coe_add] using h2)
      have hNb := leftmostBNat_cast_eq s.hdim s.hspan s.f m s.hne hB
      have hNb' := leftmostBNat_cast_eq s'.hdim s'.hspan s'.f m s'.hne hB'
      have hfac : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hlt : leftmostBNat s'.hdim s'.hspan s'.f m < leftmostBNat s.hdim s.hspan s.f m :=
        Nat.cast_lt.mp (by rw [hNb', hNb]; nlinarith)
      omega
    | pointU => trivial
    | pointV => trivial
    | pointUTranslate => trivial
  have hinf_pt_ts : ∀ K : ℕ, ∃ k ≥ K, (ts k).isPoint = true := fun K ↦ by
    obtain ⟨j, hj, hj_pt⟩ := hinf_pt (N + K)
    refine ⟨j - N, by omega, ?_⟩
    have hj_eq : N + (j - N) = j := by omega
    have hpt' : (hsteps (N + (j - N))).isPoint := by rwa [hj_eq]
    exact hgen_pt_mp (hsteps (N + (j - N))) (hconst (N + (j - N)) (Nat.le_add_right N (j - N))) hpt'
  have hnoCurve_ts : ∀ k, (ts k).isPoint = true →
      ∀ (q : Ideal (S k).ring) [q.IsPrime], q.height = 2 → (S k).f ∉ q ^ m := by
    intro k hk q hqp hqh
    have hpt := hgen_pt_mpr (hsteps (N + k)) (hconst (N + k) (Nat.le_add_right N k)) hk
    exact hnoCurve_pt (N + k) hpt q hqh
  obtain ⟨V, hV_shift, hV_curve, hV_point⟩ := exists_formal_shift_tail_v S ts hinf_pt_ts
  exact no_infinite_shifted_tail_chain hm S (fun k ↦ hc0 (N + k)) (fun k ↦ hpow (N + k)) ts
    V hV_shift hV_curve hV_point hnoCurve_ts

end StallingTailElimination

end AlgebraicGeometry
